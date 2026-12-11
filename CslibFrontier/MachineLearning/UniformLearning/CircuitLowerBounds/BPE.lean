/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
public import CslibFrontier.Computability.Complexity.Classes.SharpP.MetricOracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.BPP.Oracle
import CslibFrontier.Computability.Complexity.Classes.Promise.Time.Verifier
import CslibFrontier.Computability.Complexity.Classes.Toda
import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded-error probabilistic exponential and quasipolynomial time (`BPE`, `BPEXP`, `BPQP`)

This module defines the bounded-error probabilistic classes `BPE`, `BPEXP`, and `BPQP` on native
fair-coin multi-tape machines (`Cslib.Complexity.BPTIME`), mirroring `E` and `EXP` in
`CslibFrontier.Computability.Complexity.Classes.EXP`, together with the structural bridges used
by the Fortnow–Klivans / Oliveira–Santhanam learning-to-lower-bounds suite:

* `Cslib.Complexity.BPE`: bounded-error probabilistic linear-exponential time
  `⋃ k, BPTIME enc (2 ^ (k * n))`.
* `Cslib.Complexity.BPEXP`: bounded-error probabilistic exponential time
  `⋃ k, BPTIME enc (2 ^ n ^ k)` [FortnowKlivans2009].
* `Cslib.Complexity.BPQP`: bounded-error probabilistic quasipolynomial time
  `⋃ k, BPTIME enc (2 ^ (k * (⌊log₂(n + 2)⌋ + 1) ^ k))`, with the shared verifier clock-combination
  bound `Cslib.Complexity.exists_quasipolyBound_clock_le`.
* `Cslib.Complexity.DTIME_subset_BPTIME`, `E_subset_BPE`, `EXP_subset_BPEXP`, `BPP_subset_BPQP`,
  `BPQP_subset_BPE`, `BPP_subset_BPE`, `BPE_subset_BPEXP`.
* `Cslib.Complexity.mem_BPTIME_of_verifier`, `Cslib.Complexity.exists_verifier_of_mem_BPTIME`:
  verifier characterization of `BPTIME` lifted from `PromiseBPTIME`.
* `Cslib.Complexity.computableInO_unary_two_pow_of_polyTime`: unary `2 ^ ν a` without an
  ambient `2 ^ |a|` overhead, for quasipolynomial and subexponential clocks.
* `Cslib.Complexity.mem_BPE_of_expPad_mem_BPP`, `Cslib.Complexity.mem_BPEXP_of_expPad_mem_BPQP`:
  unpadding exponential-length inputs from `BPP` to `BPE` and from `BPQP` to `BPEXP`.
* `Cslib.Complexity.mem_BPQP_of_computableInPolyTimeWithOracle`: simulating a polynomial-time
  oracle computation with an oracle in `BPQP` stays inside `BPQP`.
* `Cslib.Complexity.PH_subset_BPP_of_bitGraph_zeroOnePermanent_mem_BPP`,
  `Cslib.Complexity.PH_subset_BPQP_of_bitGraph_zeroOnePermanent_mem_BPQP`:
  Toda + Valiant collapse of `PH` into `BPP` (resp. `BPQP`) once the 0/1 permanent lies in
  `BPP` (resp. `BPQP`).

## References

* [L. Fortnow, A. R. Klivans, *Efficient learning algorithms yield circuit lower bounds*]
  [FortnowKlivans2009]
* [I. C. Oliveira, R. Santhanam, *Conspiracies between learning algorithms, circuit lower bounds,
  and pseudorandomness*][OliveiraSanthanam2017]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Complexity

open Filter Finset _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
  _root_.Turing.MultiTapePTM
open scoped ENNReal

variable {α : Type*} {enc : α ↪ List Bool} {A : Set α}

/-! ### Definitions and basic inclusions -/

/-- Bounded-error probabilistic linear-exponential time: problems decidable with bounded error
within time `O(2 ^ (k * n))` for some `k` on encoded inputs of length `n`. -/
def BPE (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k, BPTIME enc fun n => 2 ^ (k * n)

theorem mem_BPE_iff : A ∈ BPE enc ↔ ∃ k, A ∈ BPTIME enc fun n => 2 ^ (k * n) :=
  Set.mem_iUnion

/-- Bounded-error probabilistic exponential time: problems decidable with bounded error within time
`O(2 ^ n ^ k)` for some `k` on encoded inputs of length `n` [FortnowKlivans2009]. -/
def BPEXP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k, BPTIME enc fun n => 2 ^ n ^ k

theorem mem_BPEXP_iff : A ∈ BPEXP enc ↔ ∃ k, A ∈ BPTIME enc fun n => 2 ^ n ^ k :=
  Set.mem_iUnion

/-- Quasipolynomial time schedule `2 ^ (k * (⌊log₂(n + 2)⌋ + 1) ^ k)`. This is the 1-parameter
diagonal witness family (`a = p = k`) for `Cslib.QuasipolynomiallyBounded` (which quantifies
`∃ a p, ∀ n, f n ≤ 2 ^ (a * (⌊log₂(n + 2)⌋ + 1) ^ p)` and is dominated by `k = max a p`), so that
`BPQP` is a single `⋃ k` union mirroring `BPE`/`BPEXP` and learners receive a concrete computable
clock schedule. -/
def quasipolyBound (k n : ℕ) : ℕ :=
  2 ^ (k * (Nat.log 2 (n + 2) + 1) ^ k)

/-- Quasipolynomial clock-combination bound: if, with `L = ⌊log₂(n + 2)⌋ + 1`, the coin exponent
`ν` satisfies `ν ≤ K * B ^ K * L ^ K` and the coin length `ℓ` satisfies
`ℓ ≤ 2 ^ (a + d * L) * 2 ^ ν`, then there is a single schedule exponent `Kout` (depending only on
`K`, `B`, `a`, `d`, `Dℓ`, and `D`) such that
`n + Cℓ * (n + 2 ^ ν + 1) ^ Dℓ + c * (2 * n + 1 + ℓ + 1) ^ D ≤ (1 + Cℓ + c) * quasipolyBound Kout n`
for all `n`, `ν`, `ℓ`, `Cℓ`, `c`. -/
theorem exists_quasipolyBound_clock_le (K B a d Dℓ D : ℕ) :
    ∃ Kout : ℕ, ∀ (n ν ℓ Cℓ c : ℕ),
      let L := Nat.log 2 (n + 2) + 1
      ν ≤ K * B ^ K * L ^ K →
      ℓ ≤ 2 ^ (a + d * L) * 2 ^ ν →
      n + Cℓ * (n + 2 ^ ν + 1) ^ Dℓ + c * (2 * n + 1 + ℓ + 1) ^ D ≤
        (1 + Cℓ + c) * quasipolyBound Kout n := by
  let Dmax := max Dℓ D
  let c₀ := a + 4
  let E_const := (Dmax + 1) * (K * B ^ K + (d + 4) + c₀)
  refine ⟨max (K + 1) (E_const + 1), fun n ν ℓ Cℓ c hν hℓ => ?_⟩
  set Kout := max (K + 1) (E_const + 1)
  set L := Nat.log 2 (n + 2) + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hn_le_2L : n + 2 ≤ 2 ^ L := (Nat.lt_pow_succ_log_self (by norm_num) (n + 2)).le
  set exp1 := K * B ^ K * L ^ K + (d + 4) * L + c₀
  have hL_le_dL : L ≤ (d + 4) * L := Nat.le_mul_of_pos_left L (by omega)
  have hdL_le : d * L ≤ (d + 4) * L := Nat.mul_le_mul_right L (by omega)
  have hexp1 : 1 ≤ exp1 := by dsimp only [exp1, c₀]; omega
  have hbase1 : n + 2 ^ ν + 1 ≤ 2 ^ exp1 := by
    have h1 : n + 1 ≤ 2 ^ L := by omega
    have h2 : 2 ^ L ≤ 2 ^ (exp1 - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by dsimp only [exp1, c₀]; omega)
    have h3 : 2 ^ ν ≤ 2 ^ (exp1 - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by dsimp only [exp1, c₀]; omega)
    calc n + 2 ^ ν + 1 = (n + 1) + 2 ^ ν := by ring
      _ ≤ 2 ^ (exp1 - 1) + 2 ^ (exp1 - 1) := Nat.add_le_add (h1.trans h2) h3
      _ = 2 ^ exp1 := by rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hexp1]
  have hbase2 : 2 * n + 1 + ℓ + 1 ≤ 2 ^ exp1 := by
    have hℓ_pow : ℓ ≤ 2 ^ (exp1 - 1) :=
      hℓ.trans ((pow_add 2 (a + d * L) ν).symm.le.trans
        (Nat.pow_le_pow_right (by norm_num) (by dsimp only [exp1, c₀]; omega)))
    have h2n_pow : 2 * n + 2 ≤ 2 ^ (exp1 - 1) := by
      have h1 : 2 * n + 2 ≤ 2 * 2 ^ L := by omega
      rw [← pow_succ'] at h1
      exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by dsimp only [exp1, c₀]; omega))
    calc 2 * n + 1 + ℓ + 1 = (2 * n + 2) + ℓ := by ring
      _ ≤ 2 ^ (exp1 - 1) + 2 ^ (exp1 - 1) := Nat.add_le_add h2n_pow hℓ_pow
      _ = 2 ^ exp1 := by rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hexp1]
  have hexp1_mul : (Dmax + 1) * exp1 ≤ Kout * L ^ Kout := by
    have hLK : L ^ K ≤ L ^ Kout := Nat.pow_le_pow_right hL1 (by omega)
    have hL1K : L ≤ L ^ Kout := Nat.le_self_pow (by omega) L
    have h1LK : 1 ≤ L ^ Kout := Nat.one_le_pow _ _ hL1
    have h1 : K * B ^ K * L ^ K ≤ K * B ^ K * L ^ Kout := Nat.mul_le_mul_left _ hLK
    have h2 : (d + 4) * L ≤ (d + 4) * L ^ Kout := Nat.mul_le_mul_left _ hL1K
    have h3 : c₀ ≤ c₀ * L ^ Kout := Nat.le_mul_of_pos_right c₀ h1LK
    have hexp_le : exp1 ≤ (K * B ^ K + (d + 4) + c₀) * L ^ Kout := by
      calc exp1 = K * B ^ K * L ^ K + (d + 4) * L + c₀ := rfl
        _ ≤ K * B ^ K * L ^ Kout + (d + 4) * L ^ Kout + c₀ * L ^ Kout := by omega
        _ = (K * B ^ K + (d + 4) + c₀) * L ^ Kout := by ring
    calc (Dmax + 1) * exp1 ≤ (Dmax + 1) * ((K * B ^ K + (d + 4) + c₀) * L ^ Kout) :=
          Nat.mul_le_mul_left _ hexp_le
      _ = E_const * L ^ Kout := by dsimp only [E_const]; ring
      _ ≤ Kout * L ^ Kout := Nat.mul_le_mul_right _ (by omega)
  have hDmax_exp : Dmax * exp1 ≤ Kout * L ^ Kout :=
    (Nat.mul_le_mul_right exp1 (Nat.le_succ Dmax)).trans hexp1_mul
  have hpow_q : (2 ^ exp1) ^ Dmax ≤ quasipolyBound Kout n := by
    rw [← pow_mul, mul_comm]; exact Nat.pow_le_pow_right (by norm_num) hDmax_exp
  have hexp1_le : exp1 ≤ Kout * L ^ Kout :=
    (Nat.le_mul_of_pos_left exp1 (Nat.succ_pos Dmax)).trans hexp1_mul
  have h1_le : n ≤ quasipolyBound Kout n :=
    ((Nat.le_add_right n (2 ^ ν)).trans (Nat.le_succ _)).trans
      (hbase1.trans (Nat.pow_le_pow_right (by norm_num) hexp1_le))
  have h2_le : (n + 2 ^ ν + 1) ^ Dℓ ≤ quasipolyBound Kout n :=
    (Nat.pow_le_pow_left hbase1 Dℓ).trans
      ((Nat.pow_le_pow_right Nat.one_le_two_pow (le_max_left Dℓ D)).trans hpow_q)
  have h3_le : (2 * n + 1 + ℓ + 1) ^ D ≤ quasipolyBound Kout n :=
    (Nat.pow_le_pow_left hbase2 D).trans
      ((Nat.pow_le_pow_right Nat.one_le_two_pow (le_max_right Dℓ D)).trans hpow_q)
  have hCℓ_le : Cℓ * (n + 2 ^ ν + 1) ^ Dℓ ≤ Cℓ * quasipolyBound Kout n :=
    Nat.mul_le_mul_left Cℓ h2_le
  have hc_le : c * (2 * n + 1 + ℓ + 1) ^ D ≤ c * quasipolyBound Kout n :=
    Nat.mul_le_mul_left c h3_le
  calc n + Cℓ * (n + 2 ^ ν + 1) ^ Dℓ + c * (2 * n + 1 + ℓ + 1) ^ D
      ≤ quasipolyBound Kout n + Cℓ * quasipolyBound Kout n + c * quasipolyBound Kout n := by omega
    _ = (1 + Cℓ + c) * quasipolyBound Kout n := by ring

/-- Bounded-error probabilistic quasipolynomial time: problems decidable with bounded error within
time `O(2 ^ (k * (⌊log₂(n + 2)⌋ + 1) ^ k))` for some `k` on encoded inputs of length `n`. -/
def BPQP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k, BPTIME enc (quasipolyBound k)

theorem mem_BPQP_iff : A ∈ BPQP enc ↔ ∃ k, A ∈ BPTIME enc (quasipolyBound k) :=
  Set.mem_iUnion

/-- Every deterministic time class lies inside the corresponding bounded-error probabilistic time
class via `MultiTapePTM.ofDeterministic`. -/
theorem DTIME_subset_BPTIME {t : ℕ → ℕ} : DTIME enc t ⊆ BPTIME enc t := by
  rintro A ⟨c₁, c₂, s, hA⟩
  obtain ⟨f, ⟨k, State, hfinite, tm, htm⟩, hf⟩ := decidableInTimeAndSpace_iff.mp hA
  refine ⟨c₁, c₂, k, State, hfinite, MultiTapePTM.ofDeterministic tm, fun a => ?_⟩
  obtain ⟨⟨u, hhalt, hout⟩, htime, -⟩ := htm a
  have hstate : (tm.runFrom (tm.initCfg (enc a)) (c₁ * t (enc a).length + c₂)).state = none :=
    MultiTapeTM.runsInTime_iff_halted.mp htime
  have hout' : (tm.runFrom (tm.initCfg (enc a)) (c₁ * t (enc a).length + c₂)).output =
      encBool (f a) := by
    rcases le_total u (c₁ * t (enc a).length + c₂) with hle | hle
    · rw [tm.runFrom_eq_of_halt (tm.initCfg (enc a)) hle hhalt]; exact hout
    · rw [← hout, tm.runFrom_eq_of_halt (tm.initCfg (enc a)) hle hstate]
  constructor
  · intro final hfinal
    rw [MultiTapePTM.eval_runClosedConfigFrom_ofDeterministic, PMF.mem_support_pure_iff] at hfinal
    exact hfinal ▸ hstate
  · rw [MultiTapePTM.eval_runClosed_ofDeterministic]
    change 2 / 3 ≤ (PMF.pure (tm.runFrom (tm.initCfg (enc a)) (c₁ * t (enc a).length + c₂)).output)
      [MultiTapeTM.indicator A a]
    rw [hout']
    have hind : encBool (f a) = [MultiTapeTM.indicator A a] := by
      rw [encBool_apply, List.cons.injEq]
      refine ⟨?_, rfl⟩
      by_cases ha : a ∈ A
      · simp only [MultiTapeTM.indicator, ha, ↓reduceIte]
        exact (hf a).mp ha
      · simp only [MultiTapeTM.indicator, ha, ↓reduceIte]
        cases hfa : f a
        · rfl
        · exact absurd ((hf a).mpr hfa) ha
    rw [hind, PMF.pure_apply_self]
    rw [ENNReal.div_le_iff_le_mul (.inl (by norm_num)) (.inl (by norm_num))]
    norm_num

/-- `E ⊆ BPE`. -/
theorem E_subset_BPE : E enc ⊆ BPE enc := fun _ hA =>
  let ⟨k, hk⟩ := mem_E_iff.mp hA
  mem_BPE_iff.mpr ⟨k, DTIME_subset_BPTIME hk⟩

/-- `EXP ⊆ BPEXP`. -/
theorem EXP_subset_BPEXP : EXP enc ⊆ BPEXP enc := fun _ hA =>
  let ⟨k, hk⟩ := mem_EXP_iff.mp hA
  mem_BPEXP_iff.mpr ⟨k, DTIME_subset_BPTIME hk⟩

/-- `BPP ⊆ BPQP`. -/
theorem BPP_subset_BPQP {α : Type} {enc : α ↪ List Bool} : BPP enc ⊆ BPQP enc := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_BPP_iff_exists_mem_BPTIME.mp hA
  refine mem_BPQP_iff.mpr ⟨max k 1, BPTIME_mono (fun n => ?_) hk⟩
  have hn : n ≤ 2 ^ (Nat.log 2 (n + 2) + 1) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n + 2)
    omega
  have h1 : 1 ≤ max k 1 := le_max_right k 1
  have hpow : n ^ k ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ (max k 1) :=
    (Nat.pow_le_pow_left hn k).trans
      (Nat.pow_le_pow_right Nat.one_le_two_pow (le_max_left k 1))
  rw [← pow_mul, mul_comm] at hpow
  refine hpow.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  exact Nat.mul_le_mul_left (max k 1) (Nat.le_self_pow (by omega) _)

/-- Every polylogarithmic function `k * (⌊log₂(n + 2)⌋ + 1) ^ k` is eventually `≤ n`. -/
theorem eventually_polylog_le (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, k * (Nat.log 2 (n + 2) + 1) ^ k ≤ n := by
  have hpoly : PolynomiallyBounded (fun m => k * (m + 2) ^ k + 2) := by fun_prop
  obtain ⟨M, hM⟩ := eventually_atTop.mp hpoly.eventually_lt_two_pow
  filter_upwards [eventually_ge_atTop (2 ^ M)] with n hn
  have hlog : M ≤ Nat.log 2 (n + 2) :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by omega)
  have hlt := hM (Nat.log 2 (n + 2)) hlog
  have hpow : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have hmono : k * (Nat.log 2 (n + 2) + 1) ^ k ≤ k * (Nat.log 2 (n + 2) + 2) ^ k :=
    Nat.mul_le_mul_left k (Nat.pow_le_pow_left (by omega) k)
  omega

/-- `BPQP ⊆ BPE`. -/
theorem BPQP_subset_BPE : BPQP enc ⊆ BPE enc := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_BPQP_iff.mp hA
  refine mem_BPE_iff.mpr ⟨1, BPTIME_mono_of_eventually_le ?_ hk⟩
  filter_upwards [eventually_polylog_le k] with n hn
  unfold quasipolyBound
  simpa only [one_mul] using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hn

/-- `BPP ⊆ BPE`. -/
theorem BPP_subset_BPE {α : Type} {enc : α ↪ List Bool} : BPP enc ⊆ BPE enc :=
  BPP_subset_BPQP.trans BPQP_subset_BPE

/-- `BPE ⊆ BPEXP`. -/
theorem BPE_subset_BPEXP : BPE enc ⊆ BPEXP enc := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_BPE_iff.mp hA
  refine mem_BPEXP_iff.mpr ⟨2, BPTIME_mono_of_eventually_le ?_ hk⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  exact Nat.pow_le_pow_right (by norm_num) (by rw [sq]; exact Nat.mul_le_mul_right n hn)

/-! ### Verifier characterization of `BPTIME` and overhead-free `2 ^ ν` -/

/-- Sample-and-verify membership criterion for `BPTIME`, lifted directly from
`mem_PromiseBPTIME_of_verifier`. -/
theorem mem_BPTIME_of_verifier {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {V : α × List Bool → Bool} {ℓ : α → ℕ} {t : ℕ → ℕ}
    {Tℓ Sℓ : α → ℕ} {T S : α × List Bool → ℕ} {C : ℕ}
    (hℓ : ComputableInO ℓ enc encUnary Tℓ Sℓ)
    (hV : ComputableInO V (encProd enc encBits) encBool T S)
    (ht : ∀ a w, w.length = ℓ a → (enc a).length + Tℓ a + T (a, w) ≤ C * t (enc a).length + C)
    (hyes : ∀ a ∈ A, 2 * 2 ^ ℓ a ≤ 3 * acceptCount V a (ℓ a))
    (hno : ∀ a ∉ A, 2 * 2 ^ ℓ a ≤ 3 * acceptCount (fun p => !V p) a (ℓ a)) :
    A ∈ BPTIME enc t :=
  ofSet_mem_PromiseBPTIME.mp (mem_PromiseBPTIME_of_verifier hℓ hV ht hyes hno)

/-- Linear-time coin-replay verifier extracted from `BPTIME`, lifted directly from
`exists_verifier_of_mem_PromiseBPTIME`. -/
theorem exists_verifier_of_mem_BPTIME {α : Type} {enc : α ↪ List Bool} {A : Set α} {t : ℕ → ℕ}
    (hA : A ∈ BPTIME enc t) :
    ∃ (V : α × List Bool → Bool) (c : ℕ),
      ComputableInO V (encProd enc encBits) encBool (fun p => (encProd enc encBits p).length)
        (fun p => (encProd enc encBits p).length) ∧
      ∀ a L, c * t (enc a).length + c ≤ L →
        (a ∈ A → 2 * 2 ^ L ≤ 3 * acceptCount V a L) ∧
        (a ∉ A → 2 * 2 ^ L ≤ 3 * acceptCount (fun p => !V p) a L) :=
  exists_verifier_of_mem_PromiseBPTIME (ofSet_mem_PromiseBPTIME.mpr hA)

/-- Unary `2 ^ ν a` for a polynomial-time unary exponent `ν`, keeping the polynomial cost of `ν`
instead of absorbing it into `2 ^ |enc a|`. This supports quasipolynomial and subexponential
clocks. -/
theorem computableInO_unary_two_pow_of_polyTime {α : Type} {enc : α ↪ List Bool} {ν : α → ℕ}
    (hν : ComputableInPolyTime ν enc encUnary) :
    ∃ C d : ℕ, ComputableInO (fun a => 2 ^ ν a) enc encUnary
      (fun a => C * ((enc a).length + 1) ^ d + (ν a + 1) * 2 ^ ν a)
      (fun a => C * ((enc a).length + 1) ^ d + 2 ^ ν a) := by
  obtain ⟨Tν, Sν, hTν, hSν, hνO⟩ := hν.exists_computableInO
  obtain ⟨c₁, d₁, h₁⟩ := hTν.exists_le
  obtain ⟨c₂, d₂, h₂⟩ := hSν.exists_le
  refine ⟨c₁ + c₂, max d₁ d₂,
    (ComputableInO.unary_two_pow.comp hνO).mono_le (fun a => ?_) (fun a => ?_)⟩
  · have hp : ((enc a).length + 1) ^ d₁ ≤ ((enc a).length + 1) ^ max d₁ d₂ :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d₁ d₂)
    have hle := (h₁ a).trans (Nat.mul_le_mul_left c₁ hp)
    have : c₁ * ((enc a).length + 1) ^ max d₁ d₂ ≤
        (c₁ + c₂) * ((enc a).length + 1) ^ max d₁ d₂ :=
      Nat.mul_le_mul_right _ (Nat.le_add_right c₁ c₂)
    omega
  · have hp : ((enc a).length + 1) ^ d₂ ≤ ((enc a).length + 1) ^ max d₁ d₂ :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d₁ d₂)
    have hle := (h₂ a).trans (Nat.mul_le_mul_left c₂ hp)
    have : c₂ * ((enc a).length + 1) ^ max d₁ d₂ ≤
        (c₁ + c₂) * ((enc a).length + 1) ^ max d₁ d₂ :=
      Nat.mul_le_mul_right _ (Nat.le_add_left c₂ c₁)
    omega

/-- Composing a polynomial-time function `f (a, 2 ^ ν a)` with overhead-free `2 ^ ν a`:
time and space are polynomial in `|enc a| + 2 ^ ν a`, without an ambient `2 ^ |enc a|` factor. -/
theorem computableInO_pad_of_polyTime {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α × ℕ → β} {ν : α → ℕ}
    (hf : ComputableInPolyTime f (encProd encIn encUnary) encOut)
    (hν : ComputableInPolyTime ν encIn encUnary) :
    ∃ C D : ℕ, ComputableInO (fun a => f (a, 2 ^ ν a)) encIn encOut
      (fun a => C * ((encIn a).length + 2 ^ ν a + 1) ^ D)
      (fun a => C * ((encIn a).length + 2 ^ ν a + 1) ^ D) := by
  obtain ⟨cν, dν, hpow⟩ := computableInO_unary_two_pow_of_polyTime hν
  obtain ⟨Tf, Sf, hTf, hSf, hfO⟩ := hf.exists_computableInO
  obtain ⟨c₁, d₁, h₁⟩ := hTf.exists_le
  obtain ⟨c₂, d₂, h₂⟩ := hSf.exists_le
  have hpair := (ComputableInO.of_eq (f := fun a : α => a) (encMid := encIn) fun _ => rfl).prod
    hpow
  have hcomp := hfO.comp hpair
  set D := max (dν + 2) (max d₁ d₂ + 2)
  have hD2 : 2 ≤ D := by omega
  have hbound (a : α) :
      ((encIn a).length + (cν * ((encIn a).length + 1) ^ dν + (ν a + 1) * 2 ^ ν a)) +
          max (Tf (a, 2 ^ ν a)) (Sf (a, 2 ^ ν a)) ≤
        (2 + cν + (c₁ + c₂) * 4 ^ D) * ((encIn a).length + 2 ^ ν a + 1) ^ D := by
    set M := (encIn a).length + 2 ^ ν a + 1
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have hL_le : (encIn a).length + 1 ≤ M := by
      dsimp only [M]; exact Nat.add_le_add_right (Nat.le_add_right _ _) 1
    have h2_le : 2 ^ ν a ≤ M := by
      dsimp only [M]; exact (Nat.le_add_left _ _).trans (Nat.le_succ _)
    have hν_le : ν a + 1 ≤ 2 ^ ν a := Nat.lt_two_pow_self
    have hprod_le : (ν a + 1) * 2 ^ ν a ≤ M ^ D :=
      (Nat.mul_le_mul (hν_le.trans h2_le) h2_le).trans
        (by rw [← sq]; exact Nat.pow_le_pow_right hM1 hD2)
    have hpow_dν : ((encIn a).length + 1) ^ dν ≤ M ^ D :=
      (Nat.pow_le_pow_left hL_le dν).trans (Nat.pow_le_pow_right hM1 (by omega))
    have hlen_pair : (encProd encIn encUnary (a, 2 ^ ν a)).length + 1 ≤ 4 * M := by
      simp only [length_encProd, encUnary_apply, List.length_replicate, M]
      omega
    have hT_le : Tf (a, 2 ^ ν a) ≤ c₁ * 4 ^ D * M ^ D := by
      refine (h₁ (a, 2 ^ ν a)).trans ?_
      have hp : ((encProd encIn encUnary (a, 2 ^ ν a)).length + 1) ^ d₁ ≤ (4 * M) ^ D :=
        (Nat.pow_le_pow_left hlen_pair d₁).trans (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.mul_pow] at hp
      exact (Nat.mul_le_mul_left c₁ hp).trans_eq (by ring)
    have hS_le : Sf (a, 2 ^ ν a) ≤ c₂ * 4 ^ D * M ^ D := by
      refine (h₂ (a, 2 ^ ν a)).trans ?_
      have hp : ((encProd encIn encUnary (a, 2 ^ ν a)).length + 1) ^ d₂ ≤ (4 * M) ^ D :=
        (Nat.pow_le_pow_left hlen_pair d₂).trans (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.mul_pow] at hp
      exact (Nat.mul_le_mul_left c₂ hp).trans_eq (by ring)
    have hmax_le : max (Tf (a, 2 ^ ν a)) (Sf (a, 2 ^ ν a)) ≤ (c₁ + c₂) * 4 ^ D * M ^ D := by
      rw [max_le_iff]
      constructor
      · exact hT_le.trans (by nlinarith)
      · exact hS_le.trans (by nlinarith)
    have hlin : (encIn a).length ≤ M ^ D :=
      (by omega : (encIn a).length ≤ M).trans (Nat.le_self_pow (by omega) M)
    have hcν_le : cν * ((encIn a).length + 1) ^ dν ≤ cν * M ^ D :=
      Nat.mul_le_mul_left cν hpow_dν
    nlinarith
  refine ⟨2 + cν + (c₁ + c₂) * 4 ^ D, D, hcomp.mono_le (fun a => ?_) (fun a => ?_)⟩
  · have hb := hbound a
    have := le_max_left (Tf (a, 2 ^ ν a)) (Sf (a, 2 ^ ν a))
    omega
  · have hb := hbound a
    have h1 : 2 ^ ν a ≤ (ν a + 1) * 2 ^ ν a := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have := le_max_right (Tf (a, 2 ^ ν a)) (Sf (a, 2 ^ ν a))
    omega

/-! ### Exponential unpadding (`BPP → BPE` and `BPQP → BPEXP`) -/

/-- The exponentially padded language of `L`: words `w` with `2 ^ |unframe w| ≤ |w|` and
`unframe w ∈ L`. -/
def expPadded (L : Set (List Bool)) : Set (List Bool) :=
  {w | 2 ^ (undelimit w).length ≤ w.length ∧ undelimit w ∈ L}

/-- Canonical exponential padding `frame x ++ 1 ^ (2 ^ |x|)`. -/
def expPadWord (x : List Bool) : List Bool :=
  delimit x ++ List.replicate (2 ^ x.length) true

theorem expPadWord_mem_expPadded_iff (L : Set (List Bool)) (x : List Bool) :
    expPadWord x ∈ expPadded L ↔ x ∈ L := by
  simp only [expPadded, expPadWord, Set.mem_ofPred_eq, undelimit_delimit_append, List.length_append,
    length_delimit, List.length_replicate]
  exact and_iff_right (by omega)

theorem length_expPadWord (x : List Bool) :
    (expPadWord x).length = 2 * x.length + 1 + 2 ^ x.length := by
  simp only [expPadWord, List.length_append, length_delimit, List.length_replicate]

section ExpUnpad


private theorem exists_computableInO_expPad_verifier {V : List Bool × List Bool → Bool}
    (hV : ComputableInO V (encProd encBits encBits) encBool
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length)) :
    ∃ CV DV : ℕ, ComputableInO (fun p : List Bool × List Bool => V (expPadWord p.1, p.2))
      (encProd encBits encBits) encBool
      (fun p => CV * 2 ^ (DV * p.1.length) * ((encProd encBits encBits p).length + 1) ^ DV)
      (fun p => CV * 2 ^ (DV * p.1.length) * ((encProd encBits encBits p).length + 1) ^ DV) := by
  have hV_pt : ComputableInPolyTime V (encProd encBits encBits) encBool :=
    hV.computableInPolyTime
      (PolyBounded.of_forall_le 1 1 fun _ => by simp)
      (PolyBounded.of_forall_le 1 1 fun _ => by simp)
  have hV_pad_pt : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ => V (delimit q.1.1 ++ List.replicate q.2 true, q.1.2))
      (encProd (encProd encBits encBits) encUnary) encBool := by
    have hf1 : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × ℕ => delimit q.1.1)
        (encProd (encProd encBits encBits) encUnary) encBits :=
      (ComputableInPolyTime.bitsFrame encBits).comp
        ((ComputableInPolyTime.fst encBits encBits).comp (ComputableInPolyTime.fst _ _))
    have hf2 : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × ℕ => List.replicate q.2 true)
        (encProd (encProd encBits encBits) encUnary) encBits :=
      (ComputableInPolyTime.bitsReplicate true).comp (ComputableInPolyTime.snd _ _)
    have hw : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × ℕ => q.1.2)
        (encProd (encProd encBits encBits) encUnary) encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp (ComputableInPolyTime.fst _ _)
    exact hV_pt.comp ((hf1.bitsAppend hf2).prod hw)
  exact hV_pad_pt.exists_computableInO_pad
    (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encBits))

/-- **Exponential unpadding (`BPP → BPE`):** if `expPadded L ∈ BPP`, then `L ∈ BPE`. -/
theorem mem_BPE_of_expPad_mem_BPP {L : Set (List Bool)} (hpad : expPadded L ∈ BPP encBits) :
    L ∈ BPE encBits := by
  obtain ⟨k, hk⟩ := mem_BPP_iff_exists_mem_BPTIME.mp hpad
  obtain ⟨V, c, hV, hVdec⟩ := exists_verifier_of_mem_BPTIME hk
  let ℓ : List Bool → ℕ := fun x => c * (2 * x.length + 1 + 2 ^ x.length) ^ k + c
  have hℓ_poly : ComputableInPolyTime
      (fun p : List Bool × ℕ => c * (2 * p.1.length + 1 + p.2) ^ k + c)
      (encProd encBits encUnary) encUnary := by
    have hlen : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.length)
        (encProd encBits encUnary) encUnary :=
      ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encUnary)
    have hp : ComputableInPolyTime (fun p : List Bool × ℕ => p.2)
        (encProd encBits encUnary) encUnary :=
      ComputableInPolyTime.snd encBits encUnary
    have hbase : ComputableInPolyTime (fun p : List Bool × ℕ => 2 * p.1.length + 1 + p.2)
        (encProd encBits encUnary) encUnary := by fun_prop
    have hpow : ComputableInPolyTime (fun p : List Bool × ℕ => (2 * p.1.length + 1 + p.2) ^ k)
        (encProd encBits encUnary) encUnary :=
      ((ComputableInPolyTime.unary_eval (Polynomial.X ^ k)).comp hbase).of_enc_eq fun p => by simp
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const c) hpow)
      (ComputableInPolyTime.const c)
  obtain ⟨Cℓ, Dℓ, hℓO⟩ := hℓ_poly.exists_computableInO_pad ComputableInPolyTime.length_bits
  obtain ⟨CV, DV, hV'⟩ := exists_computableInO_expPad_verifier hV
  set M := max (2 * Dℓ) (max (DV * (k + 4) + 2) (2 * k + 4))
  set Ctot := 1 + Cℓ + CV * (4 * c * 4 ^ k + 4 * c + 10) ^ DV + 1
  refine mem_BPE_iff.mpr ⟨M, mem_BPTIME_of_verifier (ℓ := ℓ) (C := Ctot) hℓO hV'
    (fun x w hw => ?_) (fun x hx => ?_) (fun x hx => ?_)⟩
  · have h2n : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
    have h1M : 2 ^ (2 * Dℓ * x.length) ≤ 2 ^ (M * x.length) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right x.length (le_max_left _ _))
    have h2M : 2 ^ ((DV * (k + 4) + 2) * x.length) ≤ 2 ^ (M * x.length) :=
      Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul_right x.length ((le_max_left _ _).trans (le_max_right _ _)))
    have h3M : 2 ^ ((2 * k + 4) * x.length) ≤ 2 ^ (M * x.length) :=
      Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul_right x.length ((le_max_right _ _).trans (le_max_right _ _)))
    have hℓ_time : Cℓ * 2 ^ (Dℓ * x.length) * (x.length + 1) ^ Dℓ ≤ Cℓ * 2 ^ (M * x.length) := by
      calc Cℓ * 2 ^ (Dℓ * x.length) * (x.length + 1) ^ Dℓ
          ≤ Cℓ * 2 ^ (Dℓ * x.length) * (2 ^ x.length) ^ Dℓ := by
            gcongr
            exact Nat.lt_two_pow_self
        _ = Cℓ * 2 ^ (2 * Dℓ * x.length) := by ring
        _ ≤ Cℓ * 2 ^ (M * x.length) := Nat.mul_le_mul_left _ h1M
    have hℓ_le : ℓ x ≤ c * 4 ^ k * 2 ^ (k * x.length) + c := by
      change c * (2 * x.length + 1 + 2 ^ x.length) ^ k + c ≤ _
      have hb : 2 * x.length + 1 + 2 ^ x.length ≤ 4 * 2 ^ x.length := by
        have : x.length + 1 ≤ 2 ^ x.length := Nat.lt_two_pow_self
        omega
      have hp : (2 * x.length + 1 + 2 ^ x.length) ^ k ≤ 4 ^ k * 2 ^ (k * x.length) := by
        calc (2 * x.length + 1 + 2 ^ x.length) ^ k ≤ (4 * 2 ^ x.length) ^ k :=
              Nat.pow_le_pow_left hb k
          _ = 4 ^ k * (2 ^ x.length) ^ k := Nat.mul_pow _ _ _
          _ = 4 ^ k * 2 ^ (k * x.length) := by rw [← pow_mul, mul_comm x.length k]
      have := Nat.mul_le_mul_left c hp
      linarith
    have h1kn : 1 ≤ 2 ^ (k * x.length) := Nat.one_le_two_pow
    have hpair_le : (encProd encBits encBits (x, w)).length + 1 ≤
        (4 * c * 4 ^ k + 4 * c + 10) * 2 ^ ((k + 2) * x.length) := by
      simp only [length_encProd, encBits_apply, hw]
      have hx2 : x.length + 1 ≤ 2 ^ x.length := Nat.lt_two_pow_self
      have h2k : 2 ^ (k * x.length) ≤ 2 ^ ((k + 2) * x.length) :=
        Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      have h21 : 2 ^ x.length ≤ 2 ^ ((k + 2) * x.length) :=
        Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      have h1_le : 1 ≤ 2 ^ ((k + 2) * x.length) := Nat.one_le_two_pow
      have hℓ_b : ℓ x ≤ (c * 4 ^ k + c) * 2 ^ ((k + 2) * x.length) := by
        have h1 : c * 4 ^ k * 2 ^ (k * x.length) ≤ c * 4 ^ k * 2 ^ ((k + 2) * x.length) :=
          Nat.mul_le_mul_left _ h2k
        have h2 : c ≤ c * 2 ^ ((k + 2) * x.length) := Nat.le_mul_of_pos_right c h1_le
        calc ℓ x ≤ c * 4 ^ k * 2 ^ (k * x.length) + c := hℓ_le
          _ ≤ c * 4 ^ k * 2 ^ ((k + 2) * x.length) + c * 2 ^ ((k + 2) * x.length) :=
            Nat.add_le_add h1 h2
          _ = (c * 4 ^ k + c) * 2 ^ ((k + 2) * x.length) := by ring
      have h2x : 2 * x.length + 2 ≤ 10 * 2 ^ ((k + 2) * x.length) := by omega
      have hc4 : (c * 4 ^ k + c) * 2 ^ ((k + 2) * x.length) ≤
          (4 * c * 4 ^ k + 4 * c) * 2 ^ ((k + 2) * x.length) :=
        Nat.mul_le_mul_right _ (by nlinarith)
      calc 2 * x.length + 1 + ℓ x + 1 = (2 * x.length + 2) + ℓ x := by ring
        _ ≤ 10 * 2 ^ ((k + 2) * x.length) + (4 * c * 4 ^ k + 4 * c) * 2 ^ ((k + 2) * x.length) :=
          Nat.add_le_add h2x (hℓ_b.trans hc4)
        _ = (4 * c * 4 ^ k + 4 * c + 10) * 2 ^ ((k + 2) * x.length) := by ring
    have hV_time : CV * 2 ^ (DV * x.length) * ((encProd encBits encBits (x, w)).length + 1) ^ DV ≤
        CV * (4 * c * 4 ^ k + 4 * c + 10) ^ DV * 2 ^ (M * x.length) := by
      have hp : ((encProd encBits encBits (x, w)).length + 1) ^ DV ≤
          (4 * c * 4 ^ k + 4 * c + 10) ^ DV * 2 ^ (DV * (k + 2) * x.length) := by
        calc ((encProd encBits encBits (x, w)).length + 1) ^ DV
            ≤ ((4 * c * 4 ^ k + 4 * c + 10) * 2 ^ ((k + 2) * x.length)) ^ DV :=
              Nat.pow_le_pow_left hpair_le DV
          _ = (4 * c * 4 ^ k + 4 * c + 10) ^ DV * (2 ^ ((k + 2) * x.length)) ^ DV :=
              Nat.mul_pow _ _ _
          _ = (4 * c * 4 ^ k + 4 * c + 10) ^ DV * 2 ^ (DV * (k + 2) * x.length) := by
              rw [← pow_mul]; congr 2; ring
      have hpow_comb :
          2 ^ (DV * x.length) * 2 ^ (DV * (k + 2) * x.length) ≤ 2 ^ (M * x.length) := by
        rw [← pow_add]
        refine (Nat.pow_le_pow_right (by norm_num) ?_).trans h2M
        have : DV * x.length + DV * (k + 2) * x.length = (DV * (k + 3)) * x.length := by ring
        rw [this]
        exact Nat.mul_le_mul_right x.length (by nlinarith)
      calc CV * 2 ^ (DV * x.length) * ((encProd encBits encBits (x, w)).length + 1) ^ DV
          ≤ CV * 2 ^ (DV * x.length) *
              ((4 * c * 4 ^ k + 4 * c + 10) ^ DV * 2 ^ (DV * (k + 2) * x.length)) :=
            Nat.mul_le_mul_left _ hp
        _ = CV * (4 * c * 4 ^ k + 4 * c + 10) ^ DV *
              (2 ^ (DV * x.length) * 2 ^ (DV * (k + 2) * x.length)) := by ring
        _ ≤ CV * (4 * c * 4 ^ k + 4 * c + 10) ^ DV * 2 ^ (M * x.length) :=
            Nat.mul_le_mul_left _ hpow_comb
    have hxn : x.length ≤ 2 ^ (M * x.length) :=
      Nat.lt_two_pow_self.le.trans
        ((Nat.pow_le_pow_right (by norm_num)
          (by nlinarith : x.length ≤ (2 * k + 4) * x.length)).trans h3M)
    simp only [encBits_apply]
    calc x.length + Cℓ * 2 ^ (Dℓ * x.length) * (x.length + 1) ^ Dℓ +
          CV * 2 ^ (DV * x.length) * ((encProd encBits encBits (x, w)).length + 1) ^ DV
        ≤ 2 ^ (M * x.length) + Cℓ * 2 ^ (M * x.length) +
          CV * (4 * c * 4 ^ k + 4 * c + 10) ^ DV * 2 ^ (M * x.length) := by omega
      _ = (1 + Cℓ + CV * (4 * c * 4 ^ k + 4 * c + 10) ^ DV) * 2 ^ (M * x.length) := by ring
      _ ≤ Ctot * 2 ^ (M * x.length) + Ctot := by
          dsimp only [Ctot]
          exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_add_right _ _)
  · have hmem : expPadWord x ∈ expPadded L := (expPadWord_mem_expPadded_iff L x).mpr hx
    have hL : c * (encBits (expPadWord x)).length ^ k + c ≤ ℓ x := by
      simp only [ℓ, encBits_apply, length_expPadWord, le_refl]
    exact ((hVdec (expPadWord x) (ℓ x) hL).1 hmem).trans_eq
      (congrArg (3 * ·) (congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)))
  · have hmem : expPadWord x ∉ expPadded L := fun h => hx ((expPadWord_mem_expPadded_iff L x).mp h)
    have hL : c * (encBits (expPadWord x)).length ^ k + c ≤ ℓ x := by
      simp only [ℓ, encBits_apply, length_expPadWord, le_refl]
    exact ((hVdec (expPadWord x) (ℓ x) hL).2 hmem).trans_eq
      (congrArg (3 * ·) (congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)))

/-- **Exponential unpadding (`BPQP → BPEXP`):** if `expPadded L ∈ BPQP`, then `L ∈ BPEXP`. -/
theorem mem_BPEXP_of_expPad_mem_BPQP {L : Set (List Bool)} (hpad : expPadded L ∈ BPQP encBits) :
    L ∈ BPEXP encBits := by
  obtain ⟨K, hK⟩ := mem_BPQP_iff.mp hpad
  obtain ⟨V, c, hV, hVdec⟩ := exists_verifier_of_mem_BPTIME hK
  let ν : List Bool → ℕ := fun x => K * (x.length + 4) ^ K
  have hν_poly : ComputableInPolyTime ν encBits encUnary := by
    have hbase : ComputableInPolyTime (fun x : List Bool => x.length + 4) encBits encUnary := by
      fun_prop
    have hpow : ComputableInPolyTime (fun x : List Bool => (x.length + 4) ^ K) encBits encUnary :=
      ((ComputableInPolyTime.unary_eval (Polynomial.X ^ K)).comp hbase).of_enc_eq fun x => by simp
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const K) hpow
  let ℓ : List Bool → ℕ := fun x => c * 2 ^ ν x + c
  have hℓ_inner : ComputableInPolyTime (fun p : List Bool × ℕ => c * p.2 + c)
      (encProd encBits encUnary) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const c)
        (ComputableInPolyTime.snd encBits encUnary))
      (ComputableInPolyTime.const c)
  obtain ⟨Cℓ, Dℓ, hℓO⟩ := computableInO_pad_of_polyTime hℓ_inner hν_poly
  obtain ⟨CV, DV, hV'⟩ := exists_computableInO_expPad_verifier hV
  have hlog_pad (x : List Bool) : Nat.log 2 ((expPadWord x).length + 2) + 1 ≤ x.length + 4 := by
    have hlt : (expPadWord x).length + 2 < 2 ^ (x.length + 3) := by
      rw [length_expPadWord, pow_add]
      have : x.length + 1 ≤ 2 ^ x.length := Nat.lt_two_pow_self
      norm_num
      omega
    have hlog : Nat.log 2 ((expPadWord x).length + 2) < x.length + 3 :=
      (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).2 hlt
    omega
  have hquasipoly_le (x : List Bool) : quasipolyBound K (expPadWord x).length ≤ 2 ^ ν x := by
    unfold quasipolyBound
    exact Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (hlog_pad x) K))
  let tExp : ℕ → ℕ := fun n =>
    (1 + Cℓ * 4 ^ Dℓ + CV * (2 * c + 4) ^ DV) *
      2 ^ (max (Dℓ * (K * (n + 4) ^ K + n + 1))
        (DV * (K * (n + 4) ^ K + 2 * n + 2) + n + 4))
  have hmem_tExp : L ∈ BPTIME encBits tExp := by
    refine mem_BPTIME_of_verifier (ℓ := ℓ) (C := 1) hℓO hV'
      (fun x w hw => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · set E := max (Dℓ * (K * (x.length + 4) ^ K + x.length + 1))
        (DV * (K * (x.length + 4) ^ K + 2 * x.length + 2) + x.length + 4)
      have h1E : 1 ≤ 2 ^ E := Nat.one_le_two_pow
      have hE_Dℓ : Dℓ * (K * (x.length + 4) ^ K + x.length + 1) ≤ E := le_max_left _ _
      have hE_DV : DV * (K * (x.length + 4) ^ K + 2 * x.length + 2) + x.length + 4 ≤ E :=
        le_max_right _ _
      have hℓ_time : Cℓ * (x.length + 2 ^ ν x + 1) ^ Dℓ ≤ Cℓ * 4 ^ Dℓ * 2 ^ E := by
        have hsum : x.length + 2 ^ ν x + 1 ≤ 4 * 2 ^ (ν x + x.length) := by
          have hn1 : x.length + 1 ≤ 2 ^ x.length := Nat.lt_two_pow_self
          have h1 : 2 ^ x.length ≤ 2 ^ (ν x + x.length) :=
            Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
          have h2 : 2 ^ ν x ≤ 2 ^ (ν x + x.length) :=
            Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
          omega
        have hp : (x.length + 2 ^ ν x + 1) ^ Dℓ ≤ 4 ^ Dℓ * 2 ^ (Dℓ * (ν x + x.length)) := by
          calc (x.length + 2 ^ ν x + 1) ^ Dℓ ≤ (4 * 2 ^ (ν x + x.length)) ^ Dℓ :=
                Nat.pow_le_pow_left hsum Dℓ
            _ = 4 ^ Dℓ * (2 ^ (ν x + x.length)) ^ Dℓ := Nat.mul_pow _ _ _
            _ = 4 ^ Dℓ * 2 ^ (Dℓ * (ν x + x.length)) := by
                rw [← pow_mul, mul_comm (ν x + x.length) Dℓ]
        have hpow_le : 2 ^ (Dℓ * (ν x + x.length)) ≤ 2 ^ E :=
          Nat.pow_le_pow_right (by norm_num)
            ((Nat.mul_le_mul_left Dℓ (by dsimp only [ν]; omega)).trans hE_Dℓ)
        calc Cℓ * (x.length + 2 ^ ν x + 1) ^ Dℓ
            ≤ Cℓ * (4 ^ Dℓ * 2 ^ (Dℓ * (ν x + x.length))) := Nat.mul_le_mul_left Cℓ hp
          _ ≤ Cℓ * (4 ^ Dℓ * 2 ^ E) := Nat.mul_le_mul_left Cℓ (Nat.mul_le_mul_left _ hpow_le)
          _ = Cℓ * 4 ^ Dℓ * 2 ^ E := by ring
      have hpair_le : (encProd encBits encBits (x, w)).length + 1 ≤
          (2 * c + 4) * 2 ^ (ν x + x.length) := by
        simp only [length_encProd, encBits_apply, hw]
        have hn1 : x.length + 1 ≤ 2 ^ x.length := Nat.lt_two_pow_self
        have h1 : 2 ^ x.length ≤ 2 ^ (ν x + x.length) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
        have h2 : 2 ^ ν x ≤ 2 ^ (ν x + x.length) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
        have h1_pow : 1 ≤ 2 ^ (ν x + x.length) := Nat.one_le_two_pow
        have hℓ_b : ℓ x ≤ 2 * c * 2 ^ (ν x + x.length) := by
          change c * 2 ^ ν x + c ≤ _
          have hc1 : c * 2 ^ ν x ≤ c * 2 ^ (ν x + x.length) := Nat.mul_le_mul_left c h2
          have hc2 : c ≤ c * 2 ^ (ν x + x.length) := Nat.le_mul_of_pos_right c h1_pow
          linarith
        have h2x : 2 * x.length + 2 ≤ 4 * 2 ^ (ν x + x.length) := by omega
        calc 2 * x.length + 1 + ℓ x + 1 = (2 * x.length + 2) + ℓ x := by ring
          _ ≤ 4 * 2 ^ (ν x + x.length) + 2 * c * 2 ^ (ν x + x.length) := Nat.add_le_add h2x hℓ_b
          _ = (2 * c + 4) * 2 ^ (ν x + x.length) := by ring
      have hV_time : CV * 2 ^ (DV * x.length) * ((encProd encBits encBits (x, w)).length + 1) ^ DV ≤
          CV * (2 * c + 4) ^ DV * 2 ^ E := by
        have hp : ((encProd encBits encBits (x, w)).length + 1) ^ DV ≤
            (2 * c + 4) ^ DV * 2 ^ (DV * (ν x + x.length)) := by
          calc ((encProd encBits encBits (x, w)).length + 1) ^ DV
              ≤ ((2 * c + 4) * 2 ^ (ν x + x.length)) ^ DV := Nat.pow_le_pow_left hpair_le DV
            _ = (2 * c + 4) ^ DV * (2 ^ (ν x + x.length)) ^ DV := Nat.mul_pow _ _ _
            _ = (2 * c + 4) ^ DV * 2 ^ (DV * (ν x + x.length)) := by
                rw [← pow_mul, mul_comm (ν x + x.length) DV]
        have hpow_comb : 2 ^ (DV * x.length) * 2 ^ (DV * (ν x + x.length)) ≤ 2 ^ E := by
          rw [← pow_add]
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have h1 : DV * x.length + DV * (ν x + x.length) = DV * (ν x + 2 * x.length) := by ring
          rw [h1]
          have h2 : ν x + 2 * x.length ≤ K * (x.length + 4) ^ K + 2 * x.length + 2 := by
            dsimp only [ν]; omega
          exact (Nat.mul_le_mul_left DV h2).trans (by omega)
        calc CV * 2 ^ (DV * x.length) * ((encProd encBits encBits (x, w)).length + 1) ^ DV
            ≤ CV * 2 ^ (DV * x.length) * ((2 * c + 4) ^ DV * 2 ^ (DV * (ν x + x.length))) :=
              Nat.mul_le_mul_left _ hp
          _ = CV * (2 * c + 4) ^ DV * (2 ^ (DV * x.length) * 2 ^ (DV * (ν x + x.length))) := by
              ring
          _ ≤ CV * (2 * c + 4) ^ DV * 2 ^ E := Nat.mul_le_mul_left _ hpow_comb
      have hn_le : x.length ≤ 2 ^ E :=
        Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp only [encBits_apply, one_mul, tExp]
      calc x.length + Cℓ * (x.length + 2 ^ ν x + 1) ^ Dℓ +
            CV * 2 ^ (DV * x.length) * ((encProd encBits encBits (x, w)).length + 1) ^ DV
          ≤ 2 ^ E + Cℓ * 4 ^ Dℓ * 2 ^ E + CV * (2 * c + 4) ^ DV * 2 ^ E := by omega
        _ = (1 + Cℓ * 4 ^ Dℓ + CV * (2 * c + 4) ^ DV) * 2 ^ E := by ring
        _ ≤ (1 + Cℓ * 4 ^ Dℓ + CV * (2 * c + 4) ^ DV) * 2 ^ E + 1 := Nat.le_succ _
    · have hmem : expPadWord x ∈ expPadded L := (expPadWord_mem_expPadded_iff L x).mpr hx
      have hL : c * quasipolyBound K (encBits (expPadWord x)).length + c ≤ ℓ x := by
        simp only [ℓ, encBits_apply]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left c (hquasipoly_le x)) c
      exact ((hVdec (expPadWord x) (ℓ x) hL).1 hmem).trans_eq
        (congrArg (3 * ·) (congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)))
    · have hmem : expPadWord x ∉ expPadded L :=
        fun h => hx ((expPadWord_mem_expPadded_iff L x).mp h)
      have hL : c * quasipolyBound K (encBits (expPadWord x)).length + c ≤ ℓ x := by
        simp only [ℓ, encBits_apply]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left c (hquasipoly_le x)) c
      exact ((hVdec (expPadWord x) (ℓ x) hL).2 hmem).trans_eq
        (congrArg (3 * ·) (congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)))
  have hexp_poly : PolynomiallyBounded (fun n =>
      max (Dℓ * (K * (n + 4) ^ K + n + 1))
        (DV * (K * (n + 4) ^ K + 2 * n + 2) + n + 4)) := by
    refine (show PolynomiallyBounded
      (fun n => Dℓ * (K * (n + 4) ^ K + n + 1) +
        (DV * (K * (n + 4) ^ K + 2 * n + 2) + n + 4)) by fun_prop).mono_of_le fun n =>
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  obtain ⟨kExp, hkExp⟩ := hexp_poly
  refine mem_BPEXP_iff.mpr ⟨kExp, BPTIME_mono_of_eventually_le ?_ (BPTIME_mono_of_le_mul_add
    (C := 1 + Cℓ * 4 ^ Dℓ + CV * (2 * c + 4) ^ DV)
    (t₂ := fun n => 2 ^ max (Dℓ * (K * (n + 4) ^ K + n + 1))
      (DV * (K * (n + 4) ^ K + 2 * n + 2) + n + 4))
    (fun n => Nat.le_add_right _ _) hmem_tExp)⟩
  filter_upwards [hkExp] with n hn
  exact Nat.pow_le_pow_right (by norm_num) hn

end ExpUnpad

/-! ### Simulating polynomial-time oracle computations with a `BPQP` oracle -/

/-- Amplified oracle simulation for a `BPQP` oracle verifier `VA`, reading `2 * R` majority blocks
of width `M` from `s`. -/
private def simOracleBPQP (VA : List Bool × List Bool → Bool)
    (par : (ℕ × ℕ) × List Bool) (q : List Bool) : Bool :=
  decide (par.1.1 < (List.range (2 * par.1.1)).countP fun j =>
    VA (q, BitString.listRow par.1.2 j par.2))

section BPQPSim


private theorem computableInPolyTime_simOracleBPQP {VA : List Bool × List Bool → Bool}
    (hVA : ComputableInPolyTime VA (encProd encBits encBits) encBool) :
    ComputableInPolyTime
      (fun z : ((ℕ × ℕ) × List Bool) × List Bool => simOracleBPQP VA z.1 z.2)
      (encProd (encProd (encProd encUnary encUnary) encBits) encBits) encBool := by
  let ePar := encProd (encProd encUnary encUnary) encBits
  let eIn := encProd ePar encBits
  have hR : ComputableInPolyTime (fun z : ((ℕ × ℕ) × List Bool) × List Bool => z.1.1.1)
      eIn encUnary :=
    ((ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)
  have hM : ComputableInPolyTime (fun z : ((ℕ × ℕ) × List Bool) × List Bool => z.1.1.2)
      eIn encUnary :=
    ((ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)
  have h2R : ComputableInPolyTime (fun z : ((ℕ × ℕ) × List Bool) × List Bool => 2 * z.1.1.1)
      eIn encUnary := by fun_prop
  have hrange : ComputableInPolyTime
      (fun z : ((ℕ × ℕ) × List Bool) × List Bool => List.range (2 * z.1.1.1))
      eIn (encList encUnary) := by fun_prop
  have htest : ComputableInPolyTime
      (fun u : (((ℕ × ℕ) × List Bool) × List Bool) × ℕ =>
        VA (u.1.2, BitString.listRow u.1.1.1.2 u.2 u.1.1.2))
      (encProd eIn encUnary) encBool := by
    have hq : ComputableInPolyTime
        (fun u : (((ℕ × ℕ) × List Bool) × List Bool) × ℕ => u.1.2)
        (encProd eIn encUnary) encBits :=
      (ComputableInPolyTime.snd ePar encBits).comp (ComputableInPolyTime.fst _ _)
    have hs : ComputableInPolyTime
        (fun u : (((ℕ × ℕ) × List Bool) × List Bool) × ℕ => u.1.1.2)
        (encProd eIn encUnary) encBits :=
      ((ComputableInPolyTime.snd (encProd encUnary encUnary) encBits).comp
        (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)
    have hrow : ComputableInPolyTime
        (fun u : (((ℕ × ℕ) × List Bool) × List Bool) × ℕ =>
          BitString.listRow u.1.1.1.2 u.2 u.1.1.2)
        (encProd eIn encUnary) encBits :=
      ComputableInPolyTime.bitsRowWithInput (hM.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) hs
    exact hVA.comp (hq.prod hrow)
  exact ComputableInPolyTime.unary_lt' hR
    (ComputableInPolyTime.countPWithInput (encA := encUnary) hrange htest)

private def simVerifierBPQP {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (Tpoly : Polynomial ℕ) (VA : List Bool × List Bool → Bool) (x : List Bool × List Bool) :
    Bool :=
  let N := Tpoly.eval x.1.length
  let R := 6 * (N + 4)
  let M := x.2.length / (2 * R)
  let step := machine.answerStep fun q => [simOracleBPQP VA ((R, M), x.2) q.2]
  let init := FiniteConfig.init machine.initial x.1
  (step^[N] init).tapes.output.headD false

private theorem computableInPolyTime_simVerifierBPQP {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (Tpoly : Polynomial ℕ)
    {VA : List Bool × List Bool → Bool}
    (hVA : ComputableInPolyTime VA (encProd encBits encBits) encBool) :
    ComputableInPolyTime (simVerifierBPQP machine Tpoly VA) (encProd encBits encBits) encBool := by
  let ePar := encProd (encProd encUnary encUnary) encBits
  have hgSim := computableInPolyTime_simOracleBPQP hVA
  let stepSim : ((ℕ × ℕ) × List Bool) → FiniteConfig k Bool (Fin m) Unit →
      FiniteConfig k Bool (Fin m) Unit :=
    fun par cfg => machine.answerStep (fun q => [simOracleBPQP VA par q.2]) cfg
  have hstepSim : ComputableInPolyTime
      (fun u : ((ℕ × ℕ) × List Bool) × FiniteConfig k Bool (Fin m) Unit => stepSim u.1 u.2)
      (encProd ePar encFiniteConfig) encFiniteConfig := by
    refine (ComputableInPolyTime.ite (encC := encBool)
      ((ComputableInPolyTime.of_finite Option.isSome).comp
        (machine.pendingQuery_pt.comp (ComputableInPolyTime.snd _ _)))
      (machine.receiveBit_pt.comp ((ComputableInPolyTime.snd _ _).prod
        (hgSim.comp ((ComputableInPolyTime.fst _ _).prod
          (machine.pendingRequest_pt.comp (ComputableInPolyTime.snd _ _))))))
      (machine.localStep_pt.comp (ComputableInPolyTime.snd _ _))).of_enc_eq fun u => ?_
    exact congrArg encFiniteConfig
      (machine.answerStep_bit (fun q => simOracleBPQP VA u.1 q) u.2)
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Fin m) (Oracle := Unit)
  have hxlen : ComputableInPolyTime (fun x : List Bool × List Bool => x.1.length)
      (encProd encBits encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst _ _)
  have hslen : ComputableInPolyTime (fun x : List Bool × List Bool => x.2.length)
      (encProd encBits encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd _ _)
  have hN : ComputableInPolyTime (fun x : List Bool × List Bool => Tpoly.eval x.1.length)
      (encProd encBits encBits) encUnary :=
    (ComputableInPolyTime.unary_eval Tpoly).comp hxlen
  have hR : ComputableInPolyTime
      (fun x : List Bool × List Bool => 6 * (Tpoly.eval x.1.length + 4))
      (encProd encBits encBits) encUnary := by fun_prop
  have hM : ComputableInPolyTime
      (fun x : List Bool × List Bool => x.2.length / (2 * (6 * (Tpoly.eval x.1.length + 4))))
      (encProd encBits encBits) encUnary := by
    have hdiv := ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.unary_to_binary.comp hslen)
      (ComputableInPolyTime.unary_to_binary.comp (show ComputableInPolyTime
        (fun x : List Bool × List Bool => 2 * (6 * (Tpoly.eval x.1.length + 4)))
        (encProd encBits encBits) encUnary by fun_prop))
    exact (ComputableInPolyTime.binary_min_unary' hslen hdiv).of_enc_eq fun x =>
      congrArg encUnary (Nat.min_eq_right (Nat.div_le_self _ _)).symm
  have hpar : ComputableInPolyTime
      (fun x : List Bool × List Bool =>
        ((6 * (Tpoly.eval x.1.length + 4),
          x.2.length / (2 * (6 * (Tpoly.eval x.1.length + 4)))), x.2))
      (encProd encBits encBits) ePar :=
    (hR.prod hM).prod (ComputableInPolyTime.snd _ _)
  have hinit : ComputableInPolyTime
      (fun x : List Bool × List Bool =>
        FiniteConfig.init (k := k) (Oracle := Unit) machine.initial x.1)
      (encProd encBits encBits) encFiniteConfig :=
    ComputableInPolyTime.finiteConfig_init (ComputableInPolyTime.fst _ _) machine.initial
  let Bpoly : Polynomial ℕ := Polynomial.C cf * (Polynomial.X + Tpoly + 2)
  have hB : PolyBounded (fun x : List Bool × List Bool => (encProd encBits encBits x).length)
      (fun x : List Bool × List Bool => Bpoly.eval (encProd encBits encBits x).length) :=
    ((ComputableInPolyTime.unary_eval Bpoly).comp
      (ComputableInPolyTime.encoding_length (encProd encBits encBits))).polyBounded
  have hiter := ComputableInPolyTime.iterateWith hpar hN hinit hstepSim hB fun x i hi => by
    have hsb := machine.spaceBound_iterate_answerStep
      (fun q => simOracleBPQP VA ((6 * (Tpoly.eval x.1.length + 4),
        x.2.length / (2 * (6 * (Tpoly.eval x.1.length + 4)))), x.2) q) x.1 i
    have hlen_le : x.1.length ≤ (encProd encBits encBits x).length := by
      simp only [length_encProd, encBits_apply]; omega
    have hT_le : Tpoly.eval x.1.length ≤ Tpoly.eval (encProd encBits encBits x).length :=
      Polynomial.monotone_eval Tpoly hlen_le
    refine (hcf _ _ _ _ hsb).trans ?_
    simp only [Bpoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    exact Nat.mul_le_mul_left cf (by omega)
  have hout : ComputableInPolyTime
      (fun cfg : FiniteConfig k Bool (Fin m) Unit => cfg.tapes.output.headD false)
      encFiniteConfig encBool := by fun_prop
  exact hout.comp hiter

/-- **Simulating a polynomial-time oracle computation with a `BPQP` oracle stays in `BPQP`.**
Mirror of Zachos's `BPP^BPP = BPP` simulation (`BPPWithOracle_eq_BPP`) at quasipolynomial time. -/
theorem mem_BPQP_of_computableInPolyTimeWithOracle {A : Set (List Bool)}
    (hA : A ∈ BPQP encBits) {f : List Bool → Bool}
    (hf : ComputableInPolyTimeWithOracle A f encBits encBool) :
    {x : List Bool | f x = true} ∈ BPQP encBits := by
  classical
  obtain ⟨K, hAK⟩ := mem_BPQP_iff.mp hA
  obtain ⟨VA, cA, hVA_O, hVA_dec⟩ := exists_verifier_of_mem_BPTIME hAK
  have hVA_pt : ComputableInPolyTime VA (encProd encBits encBits) encBool :=
    hVA_O.computableInPolyTime
      (PolyBounded.of_forall_le 1 1 fun _ => by simp)
      (PolyBounded.of_forall_le 1 1 fun _ => by simp)
  obtain ⟨program, hcert, hprogram⟩ := hf
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  let Tpoly : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  let Wsim : List Bool × List Bool → Bool := simVerifierBPQP machine Tpoly VA
  have hWsim : ComputableInPolyTime Wsim (encProd encBits encBits) encBool :=
    computableInPolyTime_simVerifierBPQP machine Tpoly hVA_pt
  obtain ⟨TW, SW, hTW, -, hWsim_O⟩ := hWsim.exists_computableInO
  obtain ⟨cW, dW, hTW_le⟩ := hTW.exists_le
  -- Uniform coin length per query `M(n) = cA * 2 ^ ν(n) + cA`, total `ℓ(n) = 2 * R(n) * M(n)`
  let ν : List Bool → ℕ := fun x => K * (Nat.log 2 (Tpoly.eval x.length + 2) + 1) ^ K
  have hν_poly : ComputableInPolyTime ν encBits encUnary := by
    have hT : ComputableInPolyTime (fun x : List Bool => Tpoly.eval x.length + 2)
        encBits encUnary := by
      have h1 : ComputableInPolyTime (fun x : List Bool => Tpoly.eval x.length) encBits encUnary :=
        (ComputableInPolyTime.unary_eval Tpoly).comp ComputableInPolyTime.length_bits
      fun_prop
    have hlog : ComputableInPolyTime
        (fun x : List Bool => Nat.log 2 (Tpoly.eval x.length + 2) + 1) encBits encUnary := by
      have h1 : ComputableInPolyTime (fun x : List Bool => Nat.log 2 (Tpoly.eval x.length + 2))
          encBits encUnary :=
        ComputableInPolyTime.binary_log_two.comp (ComputableInPolyTime.unary_to_binary.comp hT)
      fun_prop
    have hpow : ComputableInPolyTime
        (fun x : List Bool => (Nat.log 2 (Tpoly.eval x.length + 2) + 1) ^ K) encBits encUnary :=
      ((ComputableInPolyTime.unary_eval (Polynomial.X ^ K)).comp hlog).of_enc_eq fun x => by simp
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const K) hpow
  let ℓ : List Bool → ℕ := fun x =>
    2 * (6 * (Tpoly.eval x.length + 4)) * (cA * 2 ^ ν x + cA)
  have hℓ_inner : ComputableInPolyTime
      (fun p : List Bool × ℕ => 2 * (6 * (Tpoly.eval p.1.length + 4)) * (cA * p.2 + cA))
      (encProd encBits encUnary) encUnary := by
    have hT : ComputableInPolyTime (fun p : List Bool × ℕ => Tpoly.eval p.1.length)
        (encProd encBits encUnary) encUnary :=
      (ComputableInPolyTime.unary_eval Tpoly).comp
        (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encUnary))
    have hp : ComputableInPolyTime (fun p : List Bool × ℕ => p.2)
        (encProd encBits encUnary) encUnary :=
      ComputableInPolyTime.snd encBits encUnary
    fun_prop
  obtain ⟨Cℓ, Dℓ, hℓO⟩ := computableInO_pad_of_polyTime hℓ_inner hν_poly
  -- Accuracy: for every `x`, `Wsim (x, s) = f x` on at least `15/16` (hence `≥ 2/3`) of `s`
  have hmatch (x : List Bool) :
      15 * 2 ^ ℓ x ≤
        16 * (univ.filter fun s : BitString (ℓ x) => Wsim (x, List.ofFn s) = f x).card := by
    set n := x.length
    set N := Tpoly.eval n
    set R := 6 * (N + 4)
    set M := cA * 2 ^ ν x + cA
    have hℓ_eq : ℓ x = 2 * R * M := rfl
    have h2R_pos : 0 < 2 * R := by omega
    have hdiv_eq : (2 * R * M) / (2 * R) = M := Nat.mul_div_right M h2R_pos
    let gA : List Bool → Bool := fun w => decide (w ∈ A)
    let init := FiniteConfig.init (k := k) (Oracle := Unit) machine.initial x
    have htrue_out :
        ((machine.answerStep (fun q => [gA q.2]))^[N] init).tapes.output.headD false = f x := by
      have hr := hrun x (languageOracle A)
      have hclock : c * (x.length + 1) ^ d = N := by
        simp only [N, Tpoly, n, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      simp only [encBits_apply] at hr
      rw [hprogram x, machine.interpret_run_pure_false, hclock] at hr
      have hlo : languageOracle A = fun q : Unit × List Bool => [gA q.2] := by
        funext ⟨_, w⟩; rfl
      rw [hlo] at hr
      have := congrArg (fun l => l.headD false) hr
      simpa only [encBool_apply, List.headD_cons] using this
    have hWsim_eq (s : BitString (ℓ x)) :
        Wsim (x, List.ofFn s) =
          ((machine.answerStep (fun q => [simOracleBPQP VA ((R, M), List.ofFn s) q.2]))^[N]
            init).tapes.output.headD false := by
      have hdiv' : (List.ofFn s).length / (2 * R) = M := by
        rw [List.length_ofFn, hℓ_eq, hdiv_eq]
      unfold Wsim simVerifierBPQP
      change ((machine.answerStep (fun q =>
          [simOracleBPQP VA ((R, (List.ofFn s).length / (2 * R)), List.ofFn s) q.2]))^[N]
        init).tapes.output.headD false = _
      rw [hdiv']
    -- Per-query error bound for any `q` with `q.length ≤ N`
    have hq_err (q : List Bool) (hq : q.length ≤ N) :
        2 ^ (N + 4) * (univ.filter fun s : BitString (ℓ x) =>
          simOracleBPQP VA ((R, M), List.ofFn s) q = !gA q).card ≤ 2 ^ ℓ x := by
      have hM_ge : cA * quasipolyBound K q.length + cA ≤ M := by
        refine Nat.add_le_add_right (Nat.mul_le_mul_left cA ?_) cA
        have hq' : q.length + 2 ≤ Tpoly.eval x.length + 2 := by dsimp only [N, n] at hq; omega
        exact Nat.pow_le_pow_right (by norm_num)
          (Nat.mul_le_mul_left K (Nat.pow_le_pow_left
            (Nat.add_le_add_right (Nat.log_mono_right hq') 1) K))
      have hgood_single : 2 * 2 ^ M ≤
          3 * (univ.filter fun u : BitString M => VA (q, List.ofFn u) = gA q).card := by
        by_cases hqA : q ∈ A
        · simpa only [gA, decide_eq_true hqA, acceptCount] using (hVA_dec q M hM_ge).1 hqA
        · have hno := (hVA_dec q M hM_ge).2 hqA
          simpa only [gA, decide_eq_false hqA, acceptCount, Bool.not_eq_true'] using hno
      have hmaj := BitString.two_pow_mul_card_filter_card_filter_block_le (m := M) (e := N + 4)
        (R := R) rfl (fun u : BitString M => VA (q, List.ofFn u) = gA q) hgood_single
      rw [hℓ_eq]
      refine (Nat.mul_le_mul_left _ (card_le_card fun s hs => ?_)).trans hmaj
      simp only [mem_filter, mem_univ, true_and] at hs ⊢
      have hcount :
          (List.range (2 * R)).countP (fun j => VA (q, BitString.listRow M j (List.ofFn s))) =
            (univ.filter fun j : Fin (2 * R) =>
              VA (q, List.ofFn (BitString.block s j)) = true).card := by
        rw [List.countP_range_eq_card_filter]
        refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
        rw [BitString.listRow_eq_ofFn (count := 2 * R) M j (List.ofFn s), BitString.ofList_ofFn]
      have hsim_eq : simOracleBPQP VA ((R, M), List.ofFn s) q =
          decide (R < (univ.filter fun j : Fin (2 * R) =>
            VA (q, List.ofFn (BitString.block s j)) = true).card) := by
        simpa only [simOracleBPQP] using congrArg (fun t => decide (R < t)) hcount
      rw [hsim_eq] at hs
      cases hb : gA q
      · rw [hb, Bool.not_false, decide_eq_true_iff] at hs
        have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * R))))
          (fun j => VA (q, List.ofFn (BitString.block s j)) = true)
        have hflip :
            (univ.filter fun j : Fin (2 * R) =>
              ¬VA (q, List.ofFn (BitString.block s j)) = true) =
            (univ.filter fun j : Fin (2 * R) =>
              VA (q, List.ofFn (BitString.block s j)) = false) := by
          ext j; simp only [mem_filter, mem_univ, true_and, Bool.not_eq_true]
        rw [hflip, card_univ, Fintype.card_fin] at hpart
        omega
      · rw [hb, Bool.not_true, decide_eq_false_iff_not, not_lt] at hs
        exact hs
    let qAt (i : Fin N) : List Bool :=
      machine.pendingRequest ((machine.answerStep (fun q => [gA q.2]))^[i.val] init)
    have hqAt_len (i : Fin N) : (qAt i).length ≤ N :=
      (machine.length_pendingRequest_le (machine.spaceBound_iterate_answerStep gA _ i.val)).trans
        i.isLt.le
    have hbad_sub :
        (univ.filter fun s : BitString (ℓ x) => ¬Wsim (x, List.ofFn s) = f x) ⊆
          univ.biUnion fun i : Fin N =>
            univ.filter fun s : BitString (ℓ x) =>
              simOracleBPQP VA ((R, M), List.ofFn s) (qAt i) = !gA (qAt i) := by
      intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs
      by_contra hall
      simp only [mem_biUnion, mem_univ, mem_filter, true_and, not_exists] at hall
      have hagree : ∀ i < N,
          simOracleBPQP VA ((R, M), List.ofFn s)
            (machine.pendingRequest ((machine.answerStep (fun q => [gA q.2]))^[i] init)) =
          gA (machine.pendingRequest ((machine.answerStep (fun q => [gA q.2]))^[i] init)) := by
        intro i hi
        have hi' := hall ⟨i, hi⟩
        cases hb : gA (qAt ⟨i, hi⟩) <;>
          cases hv : simOracleBPQP VA ((R, M), List.ofFn s) (qAt ⟨i, hi⟩) <;> simp_all [qAt]
      have hcfg :
          (machine.answerStep (fun q => [simOracleBPQP VA ((R, M), List.ofFn s) q.2]))^[N] init =
            (machine.answerStep (fun q => [gA q.2]))^[N] init := by
        suffices ∀ n ≤ N,
            (machine.answerStep (fun q => [simOracleBPQP VA ((R, M), List.ofFn s) q.2]))^[n] init =
              (machine.answerStep (fun q => [gA q.2]))^[n] init from this N le_rfl
        intro n hn
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le hn),
            machine.answerStep_bit, machine.answerStep_bit, hagree n hn]
      exact hs <| by
        rw [hWsim_eq s]
        exact (congrArg (fun c => c.tapes.output.headD false) hcfg).trans htrue_out
    have hunion :
        2 ^ (N + 4) * (univ.filter fun s : BitString (ℓ x) => ¬Wsim (x, List.ofFn s) = f x).card ≤
          2 ^ N * 2 ^ ℓ x := by
      calc 2 ^ (N + 4) * (univ.filter fun s : BitString (ℓ x) => ¬Wsim (x, List.ofFn s) = f x).card
          ≤ 2 ^ (N + 4) * ∑ i : Fin N,
              (univ.filter fun s : BitString (ℓ x) =>
                simOracleBPQP VA ((R, M), List.ofFn s) (qAt i) = !gA (qAt i)).card :=
            Nat.mul_le_mul_left _ ((card_le_card hbad_sub).trans card_biUnion_le)
        _ = ∑ i : Fin N, 2 ^ (N + 4) *
              (univ.filter fun s : BitString (ℓ x) =>
                simOracleBPQP VA ((R, M), List.ofFn s) (qAt i) = !gA (qAt i)).card := mul_sum ..
        _ ≤ ∑ _i : Fin N, 2 ^ ℓ x := sum_le_sum fun i _ => hq_err (qAt i) (hqAt_len i)
        _ = N * 2 ^ ℓ x := by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ 2 ^ N * 2 ^ ℓ x := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    have h16 :
        16 * (univ.filter fun s : BitString (ℓ x) => ¬Wsim (x, List.ofFn s) = f x).card ≤
          2 ^ ℓ x := by
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos N)
      calc 2 ^ N * (16 * (univ.filter fun s : BitString (ℓ x) =>
              ¬Wsim (x, List.ofFn s) = f x).card)
          = 2 ^ (N + 4) * (univ.filter fun s : BitString (ℓ x) =>
              ¬Wsim (x, List.ofFn s) = f x).card := by rw [pow_add]; ring
        _ ≤ 2 ^ N * 2 ^ ℓ x := hunion
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (BitString (ℓ x))))
      (fun s => Wsim (x, List.ofFn s) = f x)
    rw [card_univ, BitString.card] at hsum
    omega
  -- Quasipolynomial time bound
  have hlogT : ∃ B : ℕ, ∀ n : ℕ,
      Nat.log 2 (Tpoly.eval n + 2) + 1 ≤ B * (Nat.log 2 (n + 2) + 1) := by
    have hTle (n : ℕ) : Tpoly.eval n + 2 ≤ (c + 2) * (n + 2) ^ d := by
      simp only [Tpoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      have h1 : (n + 1) ^ d ≤ (n + 2) ^ d := Nat.pow_le_pow_left (by omega) d
      have h2 : 1 ≤ (n + 2) ^ d := Nat.one_le_pow _ _ (by omega)
      nlinarith
    refine ⟨Nat.log 2 (c + 2) + 2 + d, fun n => ?_⟩
    have hlt : (c + 2) * (n + 2) ^ d <
        2 ^ (Nat.log 2 (c + 2) + 1 + d * (Nat.log 2 (n + 2) + 1)) := by
      have hc2 : c + 2 < 2 ^ (Nat.log 2 (c + 2) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) (c + 2)
      have hn2 : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) (n + 2)
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simpa only [pow_zero, mul_one, zero_mul, add_zero] using hc2
      · calc (c + 2) * (n + 2) ^ d
            < 2 ^ (Nat.log 2 (c + 2) + 1) * (2 ^ (Nat.log 2 (n + 2) + 1)) ^ d :=
              Nat.mul_lt_mul'' hc2 (Nat.pow_lt_pow_left hn2 (by omega))
          _ = 2 ^ (Nat.log 2 (c + 2) + 1 + d * (Nat.log 2 (n + 2) + 1)) := by
              rw [← pow_mul, mul_comm _ d, ← pow_add]
    have hlog_lt : Nat.log 2 (Tpoly.eval n + 2) <
        Nat.log 2 (c + 2) + 1 + d * (Nat.log 2 (n + 2) + 1) :=
      (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).2 ((hTle n).trans_lt hlt)
    have hL1 : 1 ≤ Nat.log 2 (n + 2) + 1 := Nat.succ_pos _
    nlinarith
  obtain ⟨B, hB⟩ := hlogT
  set a := Nat.log 2 (12 * (c + 4) * (2 * cA + 1) + 8) + 1
  obtain ⟨Kout, hKout⟩ := exists_quasipolyBound_clock_le K B a d Dℓ dW
  have hℓ_bound (x : List Bool) :
      x.length + Cℓ * (x.length + 2 ^ ν x + 1) ^ Dℓ +
          cW * (2 * x.length + 1 + ℓ x + 1) ^ dW ≤
        (1 + Cℓ + cW) * quasipolyBound Kout x.length := by
    set n := x.length
    set L := Nat.log 2 (n + 2) + 1
    have hn_le_2L : n + 2 ≤ 2 ^ L := (Nat.lt_pow_succ_log_self (by norm_num) (n + 2)).le
    have hν_le : ν x ≤ K * B ^ K * L ^ K := by
      dsimp only [ν]
      calc K * (Nat.log 2 (Tpoly.eval n + 2) + 1) ^ K
          ≤ K * (B * L) ^ K := Nat.mul_le_mul_left K (Nat.pow_le_pow_left (hB n) K)
        _ = K * B ^ K * L ^ K := by rw [Nat.mul_pow]; ring
    have hT_le_pow : 12 * (Tpoly.eval n + 4) * (2 * cA + 1) ≤ 2 ^ (a + d * L) := by
      have h1 : Tpoly.eval n + 4 ≤ (c + 4) * (n + 2) ^ d := by
        simp only [Tpoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        have : (n + 1) ^ d ≤ (n + 2) ^ d := Nat.pow_le_pow_left (by omega) d
        have : 1 ≤ (n + 2) ^ d := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have h2 : 12 * (c + 4) * (2 * cA + 1) ≤ 2 ^ a := by
        have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (12 * (c + 4) * (2 * cA + 1) + 8)
        dsimp only [a]; omega
      have h3 : (n + 2) ^ d ≤ 2 ^ (d * L) := by
        calc (n + 2) ^ d ≤ (2 ^ L) ^ d := Nat.pow_le_pow_left hn_le_2L d
          _ = 2 ^ (d * L) := by rw [← pow_mul, mul_comm]
      calc 12 * (Tpoly.eval n + 4) * (2 * cA + 1)
          ≤ (12 * (c + 4) * (2 * cA + 1)) * (n + 2) ^ d := by nlinarith
        _ ≤ 2 ^ a * 2 ^ (d * L) := Nat.mul_le_mul h2 h3
        _ = 2 ^ (a + d * L) := (pow_add ..).symm
    have hℓ_le : ℓ x ≤ 2 ^ (a + d * L) * 2 ^ ν x := by
      have h2ν1 : 1 ≤ 2 ^ ν x := Nat.one_le_two_pow
      have hmul : cA * 2 ^ ν x + cA ≤ (2 * cA + 1) * 2 ^ ν x := by nlinarith
      calc ℓ x = 12 * (Tpoly.eval n + 4) * (cA * 2 ^ ν x + cA) := by dsimp only [ℓ]; ring
        _ ≤ 12 * (Tpoly.eval n + 4) * ((2 * cA + 1) * 2 ^ ν x) := Nat.mul_le_mul_left _ hmul
        _ = 12 * (Tpoly.eval n + 4) * (2 * cA + 1) * 2 ^ ν x := by ring
        _ ≤ 2 ^ (a + d * L) * 2 ^ ν x := Nat.mul_le_mul_right _ hT_le_pow
    exact hKout n (ν x) (ℓ x) Cℓ cW hν_le hℓ_le
  refine mem_BPQP_iff.mpr ⟨Kout, mem_BPTIME_of_verifier (ℓ := ℓ) (C := 1 + Cℓ + cW) hℓO hWsim_O
    (fun x w hw => ?_) (fun x hx => ?_) (fun x hx => ?_)⟩
  · have hTWx := hTW_le (x, w)
    simp only [length_encProd, encBits_apply, hw] at hTWx
    have hb := hℓ_bound x
    simp only [encBits_apply]
    omega
  · have hm := hmatch x
    simp only [Set.mem_ofPred_eq] at hx
    rw [hx] at hm
    change 2 * 2 ^ ℓ x ≤
      3 * (univ.filter fun s : BitString (ℓ x) => Wsim (x, List.ofFn s) = true).card
    omega
  · have hm := hmatch x
    simp only [Set.mem_ofPred_eq, Bool.not_eq_true] at hx
    rw [hx] at hm
    change 2 * 2 ^ ℓ x ≤
      3 * (univ.filter fun s : BitString (ℓ x) => !Wsim (x, List.ofFn s) = true).card
    have hcard :
        (univ.filter fun s : BitString (ℓ x) => !Wsim (x, List.ofFn s) = true).card =
        (univ.filter fun s : BitString (ℓ x) => Wsim (x, List.ofFn s) = false).card :=
      congrArg Finset.card (Finset.filter_congr fun s _ => by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.not_eq_true])
    rw [hcard]
    omega

end BPQPSim

/-! ### Toda + Valiant collapse of `PH` from `ZeroOnePermanent` in `BPP` or `BPQP` -/

/-- Every language in `PH` is decided by a polynomial-time function with oracle access to the bit
graph of `ZeroOnePermanent`, combining Toda's theorem (`PH ⊆ BP·⊕P`, one `#P` bit) and Valiant's
`#P`-completeness of `ZeroOnePermanent`. -/
theorem exists_computableInPolyTimeWithOracle_perm_of_mem_PH {L : Set (List Bool)}
    (hL : L ∈ PH encBits) :
    ∃ f : List Bool → Bool,
      ComputableInPolyTimeWithOracle (bitGraph encBoolTable ZeroOnePermanent) f encBits encBool ∧
      ∀ x, f x = true ↔ x ∈ L := by
  obtain ⟨g, hgSharp, p, hgp⟩ :=
    exists_SharpP_testBit_of_mem_BPOp_ParityP (PH_subset_BPOp_ParityP hL)
  have hgOracle :
      ComputableInPolyTimeWithOracle (bitGraph encBoolTable ZeroOnePermanent) g encBits encNat :=
    zeroOnePermanent_computableInPolyTimeWithOracle hgSharp
  have hp_pt : ComputableInPolyTime (fun x : List Bool => p.eval x.length) encBits encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.unary_eval p).comp ComputableInPolyTime.length_bits)
  have hbit_pt : ComputableInPolyTime (fun q : ℕ × ℕ => q.1.testBit q.2)
      (encProd encNat encNat) encBool := by
    have hshift : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 >>> q.2)
        (encProd encNat encNat) encNat := ComputableInPolyTime.binary_shiftRight
    have hmod := ComputableInPolyTime.binary_mod' hshift (ComputableInPolyTime.const 2)
    refine (ComputableInPolyTime.decide_eq' hmod
      (ComputableInPolyTime.const 1)).of_enc_eq fun q => ?_
    congr 1
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  have hfOracle : ComputableInPolyTimeWithOracle (bitGraph encBoolTable ZeroOnePermanent)
      (fun x : List Bool => (g x).testBit (p.eval x.length)) encBits encBool :=
    (hgOracle.prod (hp_pt.computableInPolyTimeWithOracle _)).map hbit_pt
  exact ⟨fun x => (g x).testBit (p.eval x.length), hfOracle, fun x => (hgp x).symm⟩

/-- **Toda + Valiant collapse to `BPP`:** if the bit graph of `ZeroOnePermanent` is in `BPP`, then
`PH ⊆ BPP`. -/
theorem PH_subset_BPP_of_bitGraph_zeroOnePermanent_mem_BPP
    (hperm : bitGraph encBoolTable ZeroOnePermanent ∈ BPP encBits) :
    PH encBits ⊆ BPP encBits := by
  intro L hL
  obtain ⟨f, hf, hL_eq⟩ := exists_computableInPolyTimeWithOracle_perm_of_mem_PH hL
  have hBPPOracle : L ∈ BPPWithOracle (bitGraph encBoolTable ZeroOnePermanent) encBits := by
    refine ⟨0, fun p => f p.1,
      hf.preprocess (ComputableInPolyTime.fst encBits encBits), fun x => ?_⟩
    constructor
    · intro hx
      have hfx : f x = true := (hL_eq x).mpr hx
      change 2 * 2 ^ (Polynomial.eval x.length 0) ≤
        3 * (univ.filter fun _ : Fin (Polynomial.eval x.length 0) → Bool => f x = true).card
      simp only [Polynomial.eval_zero, pow_zero, hfx, Finset.filter_true, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      norm_num
    · intro hx
      have hfx : f x = false := Bool.eq_false_iff.mpr fun h => hx ((hL_eq x).mp h)
      change 2 * 2 ^ (Polynomial.eval x.length 0) ≤
        3 * (univ.filter fun _ : Fin (Polynomial.eval x.length 0) → Bool => f x = false).card
      simp only [Polynomial.eval_zero, pow_zero, hfx, Finset.filter_true, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      norm_num
  rwa [BPPWithOracle_eq_BPP hperm encBits] at hBPPOracle

/-- **Toda + Valiant collapse to `BPQP`:** if the bit graph of `ZeroOnePermanent` is in `BPQP`,
then `PH ⊆ BPQP`. -/
theorem PH_subset_BPQP_of_bitGraph_zeroOnePermanent_mem_BPQP
    (hperm : bitGraph encBoolTable ZeroOnePermanent ∈ BPQP encBits) :
    PH encBits ⊆ BPQP encBits := by
  intro L hL
  obtain ⟨f, hf, hL_eq⟩ := exists_computableInPolyTimeWithOracle_perm_of_mem_PH hL
  have hmem := mem_BPQP_of_computableInPolyTimeWithOracle hperm hf
  have hset : {x : List Bool | f x = true} = L := Set.ext hL_eq
  rwa [hset] at hmem

end Cslib.Complexity
