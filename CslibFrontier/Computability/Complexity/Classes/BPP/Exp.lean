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
public import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Exp
import CslibFrontier.Computability.Complexity.Classes.BPP.Internal.OracleSim
import CslibFrontier.Computability.Complexity.Classes.BPP.Oracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Promise.Time.Verifier
import CslibFrontier.Computability.Complexity.Classes.Toda
import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded-error probabilistic exponential and quasipolynomial time (`BPE`, `BPEXP`, `BPQP`)

This module defines the bounded-error probabilistic classes `BPE`, `BPEXP`, and `BPQP` on native
fair-coin multi-tape machines (`Cslib.Complexity.BPTIME`), mirroring `E` and `EXP` in
`CslibFrontier.Computability.Complexity.Classes.EXP` and `MAEXP` in
`CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Exp`.

## Main definitions

* `Cslib.Complexity.BPE`: bounded-error probabilistic linear-exponential time
  `⋃ k, BPTIME enc (2 ^ (k * n))`.
* `Cslib.Complexity.BPEXP`: bounded-error probabilistic exponential time
  `⋃ k, BPTIME enc (2 ^ n ^ k)` [FortnowKlivans2009].
* `Cslib.Complexity.BPQP`: bounded-error probabilistic quasipolynomial time
  `⋃ k, BPTIME enc (Cslib.quasipolyBound k)`.
* `Cslib.Complexity.expPadded`: exponentially padded language
  `{w | 2 ^ (undelimit w).length ≤ w.length ∧ undelimit w ∈ L}`.

## Main results

* `Cslib.Complexity.DTIME_subset_BPTIME`, `Cslib.Complexity.E_subset_BPE`,
  `Cslib.Complexity.EXP_subset_BPEXP`, `Cslib.Complexity.BPP_subset_BPQP`,
  `Cslib.Complexity.BPQP_subset_BPE`, `Cslib.Complexity.BPP_subset_BPE`,
  `Cslib.Complexity.BPE_subset_BPEXP`: standard inclusions.
* `Cslib.Complexity.mem_BPTIME_of_verifier`, `Cslib.Complexity.exists_verifier_of_mem_BPTIME`:
  verifier characterization of `BPTIME` lifted from `PromiseBPTIME`.
* `Cslib.Complexity.mem_BPE_of_expPad_mem_BPP`, `Cslib.Complexity.mem_BPEXP_of_expPad_mem_BPQP`:
  unpadding exponential-length inputs from `BPP` to `BPE` and from `BPQP` to `BPEXP`.
* `Cslib.Complexity.mem_BPQP_of_computableInPolyTimeWithOracle`: `P^{BPQP} ⊆ BPQP` on `encBits`,
  simulating a deterministic polynomial-time oracle computation with a `BPQP` oracle inside `BPQP`.
* `Cslib.Complexity.exists_computableInPolyTimeWithOracle_perm_of_mem_PH`,
  `Cslib.Complexity.PH_subset_BPP_of_bitGraph_zeroOnePermanent_mem_BPP`,
  `Cslib.Complexity.PH_subset_BPQP_of_bitGraph_zeroOnePermanent_mem_BPQP`:
  Toda + Valiant reduction from `PH` to the bit graph of `ZeroOnePermanent`, collapsing `PH` into
  `BPP` (resp. `BPQP`) once the 0/1 permanent lies in `BPP` (resp. `BPQP`).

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
  obtain ⟨Kout, hKout⟩ := (QuasipolynomiallyBounded.of_polynomiallyBounded
    (f := fun n => n ^ k) (by fun_prop)).exists_le_quasipolyBound
  exact mem_BPQP_iff.mpr ⟨Kout, BPTIME_mono hKout hk⟩

/-- `BPQP ⊆ BPE`. -/
theorem BPQP_subset_BPE : BPQP enc ⊆ BPE enc := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_BPQP_iff.mp hA
  refine mem_BPE_iff.mpr ⟨1, BPTIME_mono_of_eventually_le ?_ hk⟩
  have hqb : QuasipolynomiallyBounded (quasipolyBound k) := ⟨k, k, fun _ => le_rfl⟩
  filter_upwards [QuasipolynomiallyBounded.eventually_le_two_pow_nthRoot hqb Nat.one_pos] with n hn
  refine hn.trans (Nat.pow_le_pow_right Nat.one_lt_two.le ?_)
  simpa only [one_mul, pow_one] using
    (Nat.pow_nthRoot_le_iff.2 (Or.inl one_ne_zero) : (Nat.nthRoot 1 n) ^ 1 ≤ n)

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

/-! ### Verifier characterization of `BPTIME` -/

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

/-! ### Exponential unpadding (`BPP → BPE` and `BPQP → BPEXP`) -/

/-- The exponentially padded language of `L`: words `w` with `2 ^ |undelimit w| ≤ |w|` and
`undelimit w ∈ L`. -/
def expPadded (L : Set (List Bool)) : Set (List Bool) :=
  {w | 2 ^ (undelimit w).length ≤ w.length ∧ undelimit w ∈ L}

section ExpUnpad

private theorem expPadWord_one_eq (x : List Bool) :
    ArthurMerlin.expPadWord 1 x = delimit x ++ List.replicate (2 ^ x.length) true := by
  simp only [ArthurMerlin.expPadWord, ArthurMerlin.padWordWith, ArthurMerlin.expPadEnc,
    encProd_apply, encBits_apply, encUnary_apply, pow_one]

private theorem expPadWord_one_mem_expPadded_iff (L : Set (List Bool)) (x : List Bool) :
    ArthurMerlin.expPadWord 1 x ∈ expPadded L ↔ x ∈ L := by
  simp only [expPadded, expPadWord_one_eq, Set.mem_ofPred_eq, undelimit_delimit_append,
    List.length_append, length_delimit, List.length_replicate]
  exact and_iff_right (by omega)

private theorem length_expPadWord_one (x : List Bool) :
    (ArthurMerlin.expPadWord 1 x).length = 2 * x.length + 1 + 2 ^ x.length := by
  simpa only [pow_one] using ArthurMerlin.length_expPadWord 1 x

private theorem exists_computableInO_expPad_verifier {V : List Bool × List Bool → Bool}
    (hV : ComputableInO V (encProd encBits encBits) encBool
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length)) :
    ∃ CV DV : ℕ,
      ComputableInO (fun p : List Bool × List Bool => V (ArthurMerlin.expPadWord 1 p.1, p.2))
        (encProd encBits encBits) encBool
        (fun p => CV * 2 ^ (DV * p.1.length) * ((encProd encBits encBits p).length + 1) ^ DV)
        (fun p => CV * 2 ^ (DV * p.1.length) * ((encProd encBits encBits p).length + 1) ^ DV) := by
  have _ : ComputableInPolyTime V (encProd encBits encBits) encBool :=
    hV.computableInPolyTime
      (PolyBounded.of_forall_le 1 1 fun _ => by simp)
      (PolyBounded.of_forall_le 1 1 fun _ => by simp)
  have hV_pad_pt : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ => V (delimit q.1.1 ++ List.replicate q.2 true, q.1.2))
      (encProd (encProd encBits encBits) encUnary) encBool := by
    have _ : ComputableInPolyTime delimit encBits encBits :=
      ComputableInPolyTime.bitsFrame encBits
    realize_ppt
  obtain ⟨CV, DV, hO⟩ := hV_pad_pt.exists_computableInO_pad
    (ν := fun p : List Bool × List Bool => p.1.length) (by realize_ppt)
  refine ⟨CV, DV, ?_⟩
  have hfun : (fun p : List Bool × List Bool => V (ArthurMerlin.expPadWord 1 p.1, p.2)) =
      fun p => V (delimit p.1 ++ List.replicate (2 ^ p.1.length) true, p.2) :=
    funext fun p => by rw [expPadWord_one_eq]
  rwa [hfun]

/-- Shared exponential-unpadding time bound: if `n ≤ e n` and `ℓ n ≤ A * 2 ^ (B * e n)`, then
`n + Cℓ * 2 ^ (Dℓ * e n) * (n + 1) ^ Dℓ + CV * 2 ^ (DV * n) * (2 * n + 1 + ℓ n + 1) ^ DV`
is absorbed into `Ctot * 2 ^ (M * e n) + Ctot`. -/
private theorem exists_exp_unpad_time_bound {e ℓ : ℕ → ℕ} {A B Cℓ Dℓ CV DV : ℕ}
    (hn_le : ∀ n, n ≤ e n) (hℓ : ∀ n, ℓ n ≤ A * 2 ^ (B * e n)) :
    ∃ M Ctot : ℕ, ∀ n,
      n + Cℓ * 2 ^ (Dℓ * e n) * (n + 1) ^ Dℓ +
          CV * 2 ^ (DV * n) * (2 * n + 1 + ℓ n + 1) ^ DV ≤
        Ctot * 2 ^ (M * e n) + Ctot := by
  set M := max (2 * Dℓ) (max (DV * (B + 2) + 1) 1)
  refine ⟨M, 1 + Cℓ + CV * (A + 4) ^ DV, fun n => ?_⟩
  have hn2 : n + 1 ≤ 2 ^ e n :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (hn_le n))
  have h2e : 2 ^ e n ≤ 2 ^ ((B + 1) * e n) := Nat.pow_le_pow_right two_pos (by nlinarith)
  have h1 : Cℓ * 2 ^ (Dℓ * e n) * (n + 1) ^ Dℓ ≤ Cℓ * 2 ^ (M * e n) :=
    calc Cℓ * 2 ^ (Dℓ * e n) * (n + 1) ^ Dℓ
        ≤ Cℓ * 2 ^ (Dℓ * e n) * (2 ^ e n) ^ Dℓ := by gcongr
      _ = Cℓ * 2 ^ (2 * Dℓ * e n) := by
            rw [← pow_mul, mul_comm (e n), mul_assoc, ← pow_add]; congr 2; ring
      _ ≤ Cℓ * 2 ^ (M * e n) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos
              (Nat.mul_le_mul_right _ (le_max_left _ _)))
  have hpair : 2 * n + 1 + ℓ n + 1 ≤ (A + 4) * 2 ^ ((B + 1) * e n) := by
    have h2 : ℓ n ≤ A * 2 ^ ((B + 1) * e n) :=
      (hℓ n).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_right two_pos (by nlinarith)))
    linarith
  have h2 : CV * 2 ^ (DV * n) * (2 * n + 1 + ℓ n + 1) ^ DV ≤
      CV * (A + 4) ^ DV * 2 ^ (M * e n) := by
    have hp : (2 * n + 1 + ℓ n + 1) ^ DV ≤ (A + 4) ^ DV * 2 ^ (DV * (B + 1) * e n) :=
      (Nat.pow_le_pow_left hpair DV).trans_eq (by rw [Nat.mul_pow, ← pow_mul]; congr 2; ring)
    have hpow : 2 ^ (DV * n) * 2 ^ (DV * (B + 1) * e n) ≤ 2 ^ (M * e n) := by
      rw [← pow_add]
      refine Nat.pow_le_pow_right two_pos ?_
      have hM : DV * (B + 2) + 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have := hn_le n
      nlinarith
    calc CV * 2 ^ (DV * n) * (2 * n + 1 + ℓ n + 1) ^ DV
        ≤ CV * 2 ^ (DV * n) * ((A + 4) ^ DV * 2 ^ (DV * (B + 1) * e n)) :=
          Nat.mul_le_mul_left _ hp
      _ = CV * (A + 4) ^ DV * (2 ^ (DV * n) * 2 ^ (DV * (B + 1) * e n)) := by ring
      _ ≤ CV * (A + 4) ^ DV * 2 ^ (M * e n) := Nat.mul_le_mul_left _ hpow
  have hxn : n ≤ 2 ^ (M * e n) :=
    (Nat.le_succ n).trans (hn2.trans (Nat.pow_le_pow_right two_pos
      (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le Nat.zero_lt_one
        ((le_max_right _ _).trans (le_max_right _ _))))))
  have hsum : n + Cℓ * 2 ^ (Dℓ * e n) * (n + 1) ^ Dℓ +
      CV * 2 ^ (DV * n) * (2 * n + 1 + ℓ n + 1) ^ DV ≤
      (1 + Cℓ + CV * (A + 4) ^ DV) * 2 ^ (M * e n) := by linarith
  exact hsum.trans (Nat.le_add_right _ _)

/-- **Exponential unpadding (`BPP → BPE`):** if `expPadded L ∈ BPP`, then `L ∈ BPE`. -/
theorem mem_BPE_of_expPad_mem_BPP {L : Set (List Bool)} (hpad : expPadded L ∈ BPP encBits) :
    L ∈ BPE encBits := by
  obtain ⟨k, hk⟩ := mem_BPP_iff_exists_mem_BPTIME.mp hpad
  obtain ⟨V, c, hV, hVdec⟩ := exists_verifier_of_mem_BPTIME hk
  let ℓ : List Bool → ℕ := fun x => c * (2 * x.length + 1 + 2 ^ x.length) ^ k + c
  have hℓ_poly : ComputableInPolyTime
      (fun p : List Bool × ℕ => c * (2 * p.1.length + 1 + p.2) ^ k + c)
      (encProd encBits encUnary) encUnary := by
    have _ : ComputableInPolyTime (fun m : ℕ => m ^ k) encUnary encUnary :=
      ComputableInPolyTime.unary_pow k
    realize_ppt
  obtain ⟨Cℓ, Dℓ, hℓO⟩ := hℓ_poly.exists_computableInO_pad ComputableInPolyTime.length_bits
  obtain ⟨CV, DV, hV'⟩ := exists_computableInO_expPad_verifier hV
  have hℓ_le (n : ℕ) : c * (2 * n + 1 + 2 ^ n) ^ k + c ≤ (c * 4 ^ k + c) * 2 ^ (k * n) := by
    have hn2 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    have hp : (2 * n + 1 + 2 ^ n) ^ k ≤ 4 ^ k * 2 ^ (k * n) :=
      (Nat.pow_le_pow_left (by omega : 2 * n + 1 + 2 ^ n ≤ 4 * 2 ^ n) k).trans_eq
        (by rw [Nat.mul_pow, ← pow_mul, mul_comm n k])
    have h1 : 1 ≤ 2 ^ (k * n) := Nat.one_le_two_pow
    nlinarith
  obtain ⟨M, Ctot, hbound⟩ := exists_exp_unpad_time_bound (e := id) (Cℓ := Cℓ) (Dℓ := Dℓ)
    (CV := CV) (DV := DV) (fun _ => le_rfl) hℓ_le
  have hL (x : List Bool) : c * (encBits (ArthurMerlin.expPadWord 1 x)).length ^ k + c ≤ ℓ x := by
    simp only [ℓ, encBits_apply, length_expPadWord_one, le_refl]
  refine mem_BPE_iff.mpr ⟨M, mem_BPTIME_of_verifier (ℓ := ℓ) (C := Ctot) hℓO hV'
    (fun x w hw => ?_)
    (fun x hx => (hVdec _ (ℓ x) (hL x)).1 ((expPadWord_one_mem_expPadded_iff L x).mpr hx))
    (fun x hx => (hVdec _ (ℓ x) (hL x)).2 (fun h =>
      hx ((expPadWord_one_mem_expPadded_iff L x).mp h)))⟩
  have hlen : (encProd encBits encBits (x, w)).length + 1 = 2 * x.length + 1 + ℓ x + 1 := by
    enc_len [hw]
  rw [hlen]
  exact hbound x.length

/-- **Exponential unpadding (`BPQP → BPEXP`):** if `expPadded L ∈ BPQP`, then `L ∈ BPEXP`. -/
theorem mem_BPEXP_of_expPad_mem_BPQP {L : Set (List Bool)} (hpad : expPadded L ∈ BPQP encBits) :
    L ∈ BPEXP encBits := by
  obtain ⟨K, hK⟩ := mem_BPQP_iff.mp hpad
  obtain ⟨V, c, hV, hVdec⟩ := exists_verifier_of_mem_BPTIME hK
  let ν : List Bool → ℕ := fun x => K * (x.length + 4) ^ K
  have hν_poly : ComputableInPolyTime ν encBits encUnary := by
    have _ : ComputableInPolyTime (fun m : ℕ => m ^ K) encUnary encUnary :=
      ComputableInPolyTime.unary_pow K
    realize_ppt [ν]
  let ℓ : List Bool → ℕ := fun x => c * 2 ^ ν x + c
  obtain ⟨Cℓ, Dℓ, hℓO⟩ := (by realize_ppt : ComputableInPolyTime
    (fun p : List Bool × ℕ => c * p.2 + c)
    (encProd encBits encUnary) encUnary).exists_computableInO_pad hν_poly
  obtain ⟨CV, DV, hV'⟩ := exists_computableInO_expPad_verifier hV
  let e : ℕ → ℕ := fun n => K * (n + 4) ^ K + n
  have hℓ_le (n : ℕ) : c * 2 ^ (K * (n + 4) ^ K) + c ≤ (2 * c) * 2 ^ (1 * e n) := by
    rw [one_mul]
    have h1 : 1 ≤ 2 ^ e n := Nat.one_le_two_pow
    have h2 : 2 ^ (K * (n + 4) ^ K) ≤ 2 ^ e n := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
    nlinarith
  obtain ⟨M, Ctot, hbound⟩ := exists_exp_unpad_time_bound (e := e) (Cℓ := Cℓ) (Dℓ := Dℓ)
    (CV := CV) (DV := DV) (fun n => Nat.le_add_left n _) hℓ_le
  have hL (x : List Bool) :
      c * quasipolyBound K (encBits (ArthurMerlin.expPadWord 1 x)).length + c ≤ ℓ x := by
    have hlt : (ArthurMerlin.expPadWord 1 x).length + 2 < 2 ^ (x.length + 3) := by
      rw [length_expPadWord_one, pow_add]
      have : x.length + 1 ≤ 2 ^ x.length := Nat.lt_two_pow_self
      norm_num; omega
    have hlog := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).2 hlt
    simp only [encBits_apply]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) K)))) c
  have hmem_tExp : L ∈ BPTIME encBits (fun n => 2 ^ (M * e n)) := by
    refine mem_BPTIME_of_verifier (ℓ := ℓ) (C := Ctot) hℓO hV' (fun x w hw => ?_)
      (fun x hx => (hVdec _ (ℓ x) (hL x)).1 ((expPadWord_one_mem_expPadded_iff L x).mpr hx))
      (fun x hx => (hVdec _ (ℓ x) (hL x)).2 (fun h =>
        hx ((expPadWord_one_mem_expPadded_iff L x).mp h)))
    have hlen : (encProd encBits encBits (x, w)).length + 1 = 2 * x.length + 1 + ℓ x + 1 := by
      enc_len [hw]
    have hνe : 2 ^ (Dℓ * ν x) ≤ 2 ^ (Dℓ * e x.length) :=
      Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left Dℓ (Nat.le_add_right _ _))
    rw [hlen]
    exact (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left Cℓ hνe)) _) _).trans (hbound x.length)
  obtain ⟨kExp, hkExp⟩ := (show PolynomiallyBounded (fun n => M * e n) by dsimp only [e]; fun_prop)
  refine mem_BPEXP_iff.mpr ⟨kExp, BPTIME_mono_of_eventually_le ?_ hmem_tExp⟩
  filter_upwards [hkExp] with n hn
  exact Nat.pow_le_pow_right two_pos hn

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
  realize_ppt [simOracleBPQP]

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
  let stepSim : ((ℕ × ℕ) × List Bool) → FiniteConfig k Bool (Fin m) Unit →
      FiniteConfig k Bool (Fin m) Unit :=
    fun par cfg => machine.answerStep (fun q => [simOracleBPQP VA par q.2]) cfg
  have hstepSim : ComputableInPolyTime
      (fun u : ((ℕ × ℕ) × List Bool) × FiniteConfig k Bool (Fin m) Unit => stepSim u.1 u.2)
      (encProd ePar encFiniteConfig) encFiniteConfig :=
    BPP.Internal.computableInPolyTime_answerStep_bit machine
      (computableInPolyTime_simOracleBPQP hVA)
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Fin m) (Oracle := Unit)
  have hM : ComputableInPolyTime
      (fun x : List Bool × List Bool => x.2.length / (2 * (6 * (Tpoly.eval x.1.length + 4))))
      (encProd encBits encBits) encUnary := by
    have hdiv : ComputableInPolyTime
        (fun x : List Bool × List Bool => x.2.length / (2 * (6 * (Tpoly.eval x.1.length + 4))))
        (encProd encBits encBits) encNat := by realize_ppt
    exact (ComputableInPolyTime.binary_min_unary' (by realize_ppt) hdiv).of_enc_eq fun x =>
      congrArg encUnary (Nat.min_eq_right (Nat.div_le_self _ _)).symm
  let Bpoly : Polynomial ℕ := Polynomial.C cf * (Polynomial.X + Tpoly + 2)
  have hB : PolyBounded (fun x : List Bool × List Bool => (encProd encBits encBits x).length)
      (fun x : List Bool × List Bool => Bpoly.eval (encProd encBits encBits x).length) :=
    (by realize_ppt : ComputableInPolyTime
      (fun x : List Bool × List Bool => Bpoly.eval (encProd encBits encBits x).length)
      (encProd encBits encBits) encUnary).polyBounded
  have hiter := ComputableInPolyTime.iterateWith
    (par := fun x : List Bool × List Bool =>
      ((6 * (Tpoly.eval x.1.length + 4),
        x.2.length / (2 * (6 * (Tpoly.eval x.1.length + 4)))), x.2))
    (count := fun x : List Bool × List Bool => Tpoly.eval x.1.length)
    (by realize_ppt) (by realize_ppt)
    (ComputableInPolyTime.finiteConfig_init
      (ComputableInPolyTime.fst encBits encBits) machine.initial) hstepSim hB
    fun x i hi => by
      have hsb := machine.spaceBound_iterate_answerStep
        (fun q => simOracleBPQP VA ((6 * (Tpoly.eval x.1.length + 4),
          x.2.length / (2 * (6 * (Tpoly.eval x.1.length + 4)))), x.2) q) x.1 i
      have hlen_le : x.1.length ≤ (encProd encBits encBits x).length := by enc_len
      have hT_le : Tpoly.eval x.1.length ≤ Tpoly.eval (encProd encBits encBits x).length :=
        Polynomial.monotone_eval Tpoly hlen_le
      refine (hcf _ _ _ _ hsb).trans ?_
      simp only [Bpoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_ofNat]
      exact Nat.mul_le_mul_left cf (by omega)
  exact (by realize_ppt : ComputableInPolyTime
    (fun cfg : FiniteConfig k Bool (Fin m) Unit => cfg.tapes.output.headD false)
    encFiniteConfig encBool).comp hiter

open Classical in
/-- Single-query majority amplification bound for `simOracleBPQP`: errs with probability at most
`2 ^ -(N + 4)` on every query `q` of length `≤ N`. -/
private theorem simOracleBPQP_err_bound {A : Set (List Bool)} {VA : List Bool × List Bool → Bool}
    {K cA N M : ℕ}
    (hVA_dec : ∀ q L, cA * quasipolyBound K q.length + cA ≤ L →
      (q ∈ A → 2 * 2 ^ L ≤ 3 * acceptCount VA q L) ∧
      (q ∉ A → 2 * 2 ^ L ≤ 3 * acceptCount (fun p => !VA p) q L))
    (hM_ge : cA * quasipolyBound K N + cA ≤ M) (q : List Bool) (hq : q.length ≤ N) :
    let R := 6 * (N + 4)
    2 ^ (N + 4) * (univ.filter fun s : BitString (2 * R * M) =>
      simOracleBPQP VA ((R, M), List.ofFn s) q = !decide (q ∈ A)).card ≤ 2 ^ (2 * R * M) := by
  intro R
  have hM_q : cA * quasipolyBound K q.length + cA ≤ M :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left cA (quasipolyBound_mono K hq)) cA).trans hM_ge
  have hgood_single : 2 * 2 ^ M ≤
      3 * (univ.filter fun u : BitString M => VA (q, List.ofFn u) = decide (q ∈ A)).card := by
    by_cases hqA : q ∈ A
    · simpa only [decide_eq_true hqA, acceptCount] using (hVA_dec q M hM_q).1 hqA
    · simpa only [decide_eq_false hqA, acceptCount, Bool.not_eq_true'] using
        (hVA_dec q M hM_q).2 hqA
  convert BPP.Internal.majorityListRows_error_bound (e := N + 4) (R := R) (M := M)
    (f := fun w => VA (q, w)) (target := decide (q ∈ A)) rfl
    (by convert hgood_single) using 4
  rfl

/-- Quasipolynomial clock domination for the `BPQP`-oracle simulation verifier. -/
private theorem exists_bpqp_sim_clock (K cA c d Cℓ Dℓ cW dW : ℕ) :
    ∃ Kout : ℕ, ∀ n : ℕ,
      let N := c * (n + 1) ^ d
      let ν := K * (Nat.log 2 (N + 2) + 1) ^ K
      let ℓ := 2 * (6 * (N + 4)) * (cA * 2 ^ ν + cA)
      n + Cℓ * 2 ^ (Dℓ * ν) * (n + 1) ^ Dℓ + cW * (2 * n + 1 + ℓ + 1) ^ dW ≤
        quasipolyBound Kout n := by
  have h2ν : QuasipolynomiallyBounded
      (fun n => 2 ^ (K * (Nat.log 2 (c * (n + 1) ^ d + 2) + 1) ^ K)) :=
    QuasipolynomiallyBounded.comp (f := quasipolyBound K) (g := fun n => c * (n + 1) ^ d)
      ⟨K, K, fun _ => le_rfl⟩ (.of_polynomiallyBounded (by fun_prop))
  have h2Dν : QuasipolynomiallyBounded
      (fun n => 2 ^ (Dℓ * (K * (Nat.log 2 (c * (n + 1) ^ d + 2) + 1) ^ K))) :=
    (h2ν.pow Dℓ).of_le fun n => by rw [← pow_mul, mul_comm _ Dℓ]
  have hℓ : QuasipolynomiallyBounded
      (fun n => 2 * (6 * (c * (n + 1) ^ d + 4)) *
        (cA * 2 ^ (K * (Nat.log 2 (c * (n + 1) ^ d + 2) + 1) ^ K) + cA)) :=
    (QuasipolynomiallyBounded.of_polynomiallyBounded (by fun_prop)).mul
      (((QuasipolynomiallyBounded.const cA).mul h2ν).add (.const cA))
  have h1 : QuasipolynomiallyBounded
      (fun n => Cℓ * 2 ^ (Dℓ * (K * (Nat.log 2 (c * (n + 1) ^ d + 2) + 1) ^ K)) * (n + 1) ^ Dℓ) :=
    ((QuasipolynomiallyBounded.const Cℓ).mul h2Dν).mul (.of_polynomiallyBounded (by fun_prop))
  have h2 : QuasipolynomiallyBounded
      (fun n => cW * (2 * n + 1 +
        2 * (6 * (c * (n + 1) ^ d + 4)) *
          (cA * 2 ^ (K * (Nat.log 2 (c * (n + 1) ^ d + 2) + 1) ^ K) + cA) + 1) ^ dW) :=
    (QuasipolynomiallyBounded.const cW).mul
      ((((QuasipolynomiallyBounded.of_polynomiallyBounded (by fun_prop)).add hℓ).add
        (.const 1)).pow dW)
  exact (((QuasipolynomiallyBounded.of_polynomiallyBounded (by fun_prop)).add h1).add
    h2).exists_le_quasipolyBound

/-- **`P^{BPQP} ⊆ BPQP` on `encBits`**: simulating a deterministic polynomial-time oracle
computation with a `BPQP` oracle stays inside `BPQP`, using majority amplification and the shared
Zachos replay bound (`BPP.Internal.answerStep_sim_match_bound`). -/
theorem mem_BPQP_of_computableInPolyTimeWithOracle {A : Set (List Bool)}
    (hA : A ∈ BPQP encBits) {f : List Bool → Bool}
    (hf : ComputableInPolyTimeWithOracle A f encBits encBool) :
    {x : List Bool | f x = true} ∈ BPQP encBits := by
  classical
  obtain ⟨K, hAK⟩ := mem_BPQP_iff.mp hA
  obtain ⟨VA, cA, hVA_O, hVA_dec⟩ := exists_verifier_of_mem_BPTIME hAK
  have hlin : PolyBounded (fun p : List Bool × List Bool => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length) :=
    PolyBounded.of_forall_le 1 1 fun _ => by simp
  obtain ⟨program, hcert, hprogram⟩ := hf
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  let Tpoly : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  have hTpoly_eval (n : ℕ) : Tpoly.eval n = c * (n + 1) ^ d := by simp [Tpoly]
  obtain ⟨TW, SW, hTW, -, hWsim_O⟩ :=
    (computableInPolyTime_simVerifierBPQP machine Tpoly
      (hVA_O.computableInPolyTime hlin hlin)).exists_computableInO
  obtain ⟨cW, dW, hTW_le⟩ := hTW.exists_le
  let ν : List Bool → ℕ := fun x => K * (Nat.log 2 (Tpoly.eval x.length + 2) + 1) ^ K
  have hν_poly : ComputableInPolyTime ν encBits encUnary := by
    have _ : ComputableInPolyTime (fun m : ℕ => m ^ K) encUnary encUnary := .unary_pow K
    have _ : ComputableInPolyTime (fun m : ℕ => Nat.log 2 m) encUnary encUnary :=
      ComputableInPolyTime.binary_log_two.comp .unary_to_binary
    realize_ppt [ν]
  let ℓ : List Bool → ℕ := fun x => 2 * (6 * (Tpoly.eval x.length + 4)) * (cA * 2 ^ ν x + cA)
  obtain ⟨Cℓ, Dℓ, hℓO⟩ := (by realize_ppt : ComputableInPolyTime
    (fun p : List Bool × ℕ => 2 * (6 * (Tpoly.eval p.1.length + 4)) * (cA * p.2 + cA))
    (encProd encBits encUnary) encUnary).exists_computableInO_pad hν_poly
  obtain ⟨Kout, hKout⟩ := exists_bpqp_sim_clock K cA c d Cℓ Dℓ cW dW
  have hmatch (x : List Bool) :
      15 * 2 ^ ℓ x ≤ 16 * (univ.filter fun s : BitString (ℓ x) =>
        simVerifierBPQP machine Tpoly VA (x, List.ofFn s) = f x).card := by
    have htrue_out :
        ((machine.answerStep fun q => [decide (q.2 ∈ A)])^[Tpoly.eval x.length]
          (FiniteConfig.init machine.initial x)).tapes.output.headD false = f x := by
      have hr := hrun x (languageOracle A)
      simp only [encBits_apply] at hr
      rw [hprogram x, machine.interpret_run_pure_false, ← hTpoly_eval x.length,
        show languageOracle A = fun q : Unit × List Bool => [decide (q.2 ∈ A)] from
          funext fun ⟨_, _⟩ => rfl] at hr
      simpa only [encBool_apply, List.headD_cons] using congrArg (fun l => l.headD false) hr
    convert BPP.Internal.answerStep_sim_match_bound machine x (fun w => decide (w ∈ A))
      (fun s q => simOracleBPQP VA ((6 * (Tpoly.eval x.length + 4), cA * 2 ^ ν x + cA),
        List.ofFn s) q)
      (fun s => simVerifierBPQP machine Tpoly VA (x, List.ofFn s))
      (fun s => by
        simp only [simVerifierBPQP, List.length_ofFn,
          Nat.mul_div_cancel_left (cA * 2 ^ ν x + cA)
            (show 0 < 2 * (6 * (Tpoly.eval x.length + 4)) by omega)])
      htrue_out (simOracleBPQP_err_bound hVA_dec le_rfl) using 2
  refine mem_BPQP_iff.mpr ⟨Kout, mem_BPTIME_of_verifier (ℓ := ℓ) (C := 1) hℓO hWsim_O
    (fun x w hw => ?_) (fun x hx => ?_) (fun x hx => ?_)⟩
  · have hTWx := hTW_le (x, w)
    have hlen : (encProd encBits encBits (x, w)).length + 1 = 2 * x.length + 1 + ℓ x + 1 := by
      enc_len [hw]
    have hb := hKout x.length
    rw [hlen] at hTWx
    simp only [← hTpoly_eval x.length] at hb
    dsimp only [ν, ℓ] at hTWx ⊢
    simp only [encBits_apply]
    omega
  · have hm := hmatch x
    rw [Set.mem_ofPred_eq.mp hx] at hm
    have hcard : acceptCount (simVerifierBPQP machine Tpoly VA) x (ℓ x) =
        (univ.filter fun s : BitString (ℓ x) =>
          simVerifierBPQP machine Tpoly VA (x, List.ofFn s) = true).card :=
      congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
    omega
  · have hm := hmatch x
    rw [Bool.eq_false_iff.mpr hx] at hm
    have hcard : acceptCount (fun p => !simVerifierBPQP machine Tpoly VA p) x (ℓ x) =
        (univ.filter fun s : BitString (ℓ x) =>
          simVerifierBPQP machine Tpoly VA (x, List.ofFn s) = false).card :=
      congrArg Finset.card (Finset.filter_congr fun _ _ => by simp)
    omega

end BPQPSim

/-! ### Toda + Valiant collapses (`PH ⊆ BPP` and `PH ⊆ BPQP` from Permanent membership) -/

/-- Every language in `PH` is polynomial-time Turing reducible to the bit graph of
`ZeroOnePermanent`, combining Toda's theorem (`PH ⊆ BP·⊕P`, one `#P` bit) and Valiant's
`#P`-completeness of `ZeroOnePermanent`. -/
theorem exists_computableInPolyTimeWithOracle_perm_of_mem_PH {L : Set (List Bool)}
    (hL : L ∈ PH encBits) :
    ∃ f : List Bool → Bool,
      ComputableInPolyTimeWithOracle (bitGraph encBoolTable ZeroOnePermanent) f encBits encBool ∧
      ∀ x, f x = true ↔ x ∈ L := by
  obtain ⟨g, hgSharp, p, hgp⟩ :=
    exists_SharpP_testBit_of_mem_BPOp_ParityP (PH_subset_BPOp_ParityP hL)
  have hgOracle : ComputableInPolyTimeWithOracle (bitGraph encBoolTable ZeroOnePermanent) g
      encBits encNat :=
    zeroOnePermanent_computableInPolyTimeWithOracle hgSharp
  have hp_pt : ComputableInPolyTime (fun x : List Bool => p.eval x.length) encBits encUnary := by
    realize_ppt
  have hbit_pt : ComputableInPolyTime (fun q : ℕ × ℕ => q.1.testBit q.2)
      (encProd encNat encUnary) encBool :=
    ComputableInPolyTime.binary_testBit (ComputableInPolyTime.fst encNat encUnary)
      (ComputableInPolyTime.snd encNat encUnary)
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
  exact (BPPWithOracle_eq_BPP hperm encBits) ▸
    PWithOracle_subset_BPPWithOracle _ encBits ⟨f, hf, fun x => (hL_eq x).symm⟩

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
