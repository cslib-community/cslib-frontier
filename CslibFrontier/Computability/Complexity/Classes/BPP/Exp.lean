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
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Exp
import CslibFrontier.Computability.Complexity.Classes.BPP.Oracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Promise.Time.Verifier
import CslibFrontier.Computability.Complexity.Classes.Toda
import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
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
* `Cslib.Complexity.quasipolyBound`, `Cslib.Complexity.BPQP`: concrete 1-parameter quasipolynomial
  clock schedule `2 ^ (k * (⌊log₂(n + 2)⌋ + 1) ^ k)` and bounded-error probabilistic
  quasipolynomial time `⋃ k, BPTIME enc (quasipolyBound k)`.
* `Cslib.Complexity.expPadded`: exponentially padded language
  `{w | 2 ^ (undelimit w).length ≤ w.length ∧ undelimit w ∈ L}`.

## Main results

* `Cslib.Complexity.DTIME_subset_BPTIME`, `Cslib.Complexity.E_subset_BPE`,
  `Cslib.Complexity.EXP_subset_BPEXP`, `Cslib.Complexity.BPP_subset_BPQP`,
  `Cslib.Complexity.BPQP_subset_BPE`, `Cslib.Complexity.BPP_subset_BPE`,
  `Cslib.Complexity.BPE_subset_BPEXP`: standard inclusions.
* `Cslib.Complexity.mem_BPTIME_of_verifier`, `Cslib.Complexity.exists_verifier_of_mem_BPTIME`:
  verifier characterization of `BPTIME` lifted from `PromiseBPTIME`.
* `Cslib.Complexity.computableInO_pad_of_polyTime`: polynomial time in `|enc a| + 2 ^ ν a` for
  `f (a, 2 ^ ν a)`, via `Turing.MultiTapeTM.ComputableInPolyTime.exists_computableInO_pad`.
* `Cslib.Complexity.mem_BPE_of_expPad_mem_BPP`, `Cslib.Complexity.mem_BPEXP_of_expPad_mem_BPQP`:
  unpadding exponential-length inputs from `BPP` to `BPE` and from `BPQP` to `BPEXP`.
* `Cslib.Complexity.mem_BPQP_of_computableInPolyTimeWithOracle`: simulating a polynomial-time
  oracle computation with a `BPQP` oracle stays inside `BPQP`.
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

/-- Every `QuasipolynomiallyBounded` function is pointwise bounded by `quasipolyBound Kout`. -/
private theorem exists_le_quasipolyBound {f : ℕ → ℕ} (hf : QuasipolynomiallyBounded f) :
    ∃ Kout : ℕ, ∀ n : ℕ, f n ≤ quasipolyBound Kout n := by
  obtain ⟨a, p, ha⟩ := hf
  refine ⟨max a p, fun n => (ha n).trans (Nat.pow_le_pow_right Nat.one_lt_two.le ?_)⟩
  exact Nat.mul_le_mul (le_max_left a p)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right a p))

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
  obtain ⟨Kout, hKout⟩ := exists_le_quasipolyBound (f := fun n => n ^ k)
    (.of_polynomiallyBounded (by fun_prop))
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

/-- Composing a polynomial-time function `f (a, 2 ^ ν a)` with `2 ^ ν a` runs in time and space
polynomial in `|enc a| + 2 ^ ν a`, derived directly from
`ComputableInPolyTime.exists_computableInO_pad`. -/
theorem computableInO_pad_of_polyTime {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α × ℕ → β} {ν : α → ℕ}
    (hf : ComputableInPolyTime f (encProd encIn encUnary) encOut)
    (hν : ComputableInPolyTime ν encIn encUnary) :
    ∃ C D : ℕ, ComputableInO (fun a => f (a, 2 ^ ν a)) encIn encOut
      (fun a => C * ((encIn a).length + 2 ^ ν a + 1) ^ D)
      (fun a => C * ((encIn a).length + 2 ^ ν a + 1) ^ D) := by
  obtain ⟨C, D, hO⟩ := hf.exists_computableInO_pad hν
  have hle (a : α) : C * 2 ^ (D * ν a) * ((encIn a).length + 1) ^ D ≤
      C * ((encIn a).length + 2 ^ ν a + 1) ^ (2 * D) := by
    have hsq : 2 ^ ν a * ((encIn a).length + 1) ≤ ((encIn a).length + 2 ^ ν a + 1) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul
        ((Nat.le_add_left _ _).trans (Nat.le_succ _))
        (Nat.add_le_add_right (Nat.le_add_right _ _) 1)
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left C ?_
    calc 2 ^ (D * ν a) * ((encIn a).length + 1) ^ D
        = (2 ^ ν a * ((encIn a).length + 1)) ^ D := by
            rw [Nat.mul_pow, ← pow_mul, mul_comm (ν a) D]
      _ ≤ (((encIn a).length + 2 ^ ν a + 1) ^ 2) ^ D := Nat.pow_le_pow_left hsq D
      _ = ((encIn a).length + 2 ^ ν a + 1) ^ (2 * D) := by rw [← pow_mul]
  exact ⟨C, 2 * D, hO.mono_le hle hle⟩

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

/-- Arithmetic step for `mem_BPE_of_expPad_mem_BPP`: dominates input length, coin-length runtime,
and padded-verifier runtime by `Ctot * 2 ^ (M * n) + Ctot`. -/
private theorem bpe_unpad_time_le (c k Cℓ Dℓ CV DV n : ℕ) :
    let ℓ := c * (2 * n + 1 + 2 ^ n) ^ k + c
    let M := max (2 * Dℓ) (max (DV * (k + 4) + 2) (2 * k + 4))
    let Ctot := 1 + Cℓ + CV * (4 * c * 4 ^ k + 4 * c + 10) ^ DV + 1
    n + Cℓ * 2 ^ (Dℓ * n) * (n + 1) ^ Dℓ +
        CV * 2 ^ (DV * n) * (2 * n + 1 + ℓ + 1) ^ DV ≤
      Ctot * 2 ^ (M * n) + Ctot := by
  intro ℓ M Ctot
  have hn2 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h1M : 2 ^ (2 * Dℓ * n) ≤ 2 ^ (M * n) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right n (le_max_left _ _))
  have h2M : 2 ^ ((DV * (k + 4) + 2) * n) ≤ 2 ^ (M * n) :=
    Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_right n ((le_max_left _ _).trans (le_max_right _ _)))
  have h3M : 2 ^ ((2 * k + 4) * n) ≤ 2 ^ (M * n) :=
    Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_right n ((le_max_right _ _).trans (le_max_right _ _)))
  have hℓ_time : Cℓ * 2 ^ (Dℓ * n) * (n + 1) ^ Dℓ ≤ Cℓ * 2 ^ (M * n) :=
    calc Cℓ * 2 ^ (Dℓ * n) * (n + 1) ^ Dℓ
        ≤ Cℓ * 2 ^ (Dℓ * n) * (2 ^ n) ^ Dℓ := by gcongr
      _ = Cℓ * 2 ^ (2 * Dℓ * n) := by ring
      _ ≤ Cℓ * 2 ^ (M * n) := Nat.mul_le_mul_left _ h1M
  have hℓ_le : ℓ ≤ (c * 4 ^ k + c) * 2 ^ ((k + 2) * n) := by
    have hp : (2 * n + 1 + 2 ^ n) ^ k ≤ 4 ^ k * 2 ^ (k * n) := by
      calc (2 * n + 1 + 2 ^ n) ^ k ≤ (4 * 2 ^ n) ^ k := Nat.pow_le_pow_left (by omega) k
        _ = 4 ^ k * 2 ^ (k * n) := by rw [Nat.mul_pow, ← pow_mul, mul_comm n k]
    have h2k : 2 ^ (k * n) ≤ 2 ^ ((k + 2) * n) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have h1 : 1 ≤ 2 ^ ((k + 2) * n) := Nat.one_le_two_pow
    have hc1 : c * (2 * n + 1 + 2 ^ n) ^ k ≤ c * 4 ^ k * 2 ^ ((k + 2) * n) :=
      ((Nat.mul_le_mul_left c hp).trans_eq (Nat.mul_assoc _ _ _).symm).trans
        (Nat.mul_le_mul_left _ h2k)
    have hc2 : c ≤ c * 2 ^ ((k + 2) * n) := Nat.le_mul_of_pos_right c h1
    dsimp only [ℓ]; linarith
  have hpair_le : 2 * n + 1 + ℓ + 1 ≤ (4 * c * 4 ^ k + 4 * c + 10) * 2 ^ ((k + 2) * n) := by
    have h21 : 2 ^ n ≤ 2 ^ ((k + 2) * n) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have hc4 : (c * 4 ^ k + c) * 2 ^ ((k + 2) * n) ≤
        (4 * c * 4 ^ k + 4 * c) * 2 ^ ((k + 2) * n) := Nat.mul_le_mul_right _ (by nlinarith)
    have h2n : 2 * n + 2 ≤ 10 * 2 ^ ((k + 2) * n) := by omega
    linarith
  have hV_time : CV * 2 ^ (DV * n) * (2 * n + 1 + ℓ + 1) ^ DV ≤
      CV * (4 * c * 4 ^ k + 4 * c + 10) ^ DV * 2 ^ (M * n) := by
    have hp : (2 * n + 1 + ℓ + 1) ^ DV ≤
        (4 * c * 4 ^ k + 4 * c + 10) ^ DV * 2 ^ (DV * (k + 2) * n) :=
      (Nat.pow_le_pow_left hpair_le DV).trans_eq (by rw [Nat.mul_pow, ← pow_mul]; congr 2; ring)
    have hpow_comb : 2 ^ (DV * n) * 2 ^ (DV * (k + 2) * n) ≤ 2 ^ (M * n) := by
      rw [← pow_add]
      refine (Nat.pow_le_pow_right (by norm_num) ?_).trans h2M
      have : DV * n + DV * (k + 2) * n = DV * (k + 3) * n := by ring
      rw [this]; exact Nat.mul_le_mul_right n (by nlinarith)
    calc CV * 2 ^ (DV * n) * (2 * n + 1 + ℓ + 1) ^ DV
        ≤ CV * 2 ^ (DV * n) * ((4 * c * 4 ^ k + 4 * c + 10) ^ DV * 2 ^ (DV * (k + 2) * n)) :=
          Nat.mul_le_mul_left _ hp
      _ = CV * (4 * c * 4 ^ k + 4 * c + 10) ^ DV *
            (2 ^ (DV * n) * 2 ^ (DV * (k + 2) * n)) := by ring
      _ ≤ CV * (4 * c * 4 ^ k + 4 * c + 10) ^ DV * 2 ^ (M * n) :=
          Nat.mul_le_mul_left _ hpow_comb
  have hxn : n ≤ 2 ^ (M * n) :=
    Nat.lt_two_pow_self.le.trans
      ((Nat.pow_le_pow_right (by norm_num) (by nlinarith : n ≤ (2 * k + 4) * n)).trans h3M)
  calc n + Cℓ * 2 ^ (Dℓ * n) * (n + 1) ^ Dℓ + CV * 2 ^ (DV * n) * (2 * n + 1 + ℓ + 1) ^ DV
      ≤ (1 + Cℓ + CV * (4 * c * 4 ^ k + 4 * c + 10) ^ DV) * 2 ^ (M * n) := by linarith
    _ ≤ Ctot * 2 ^ (M * n) + Ctot := by
        dsimp only [Ctot]
        exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_add_right _ _)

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
  refine mem_BPE_iff.mpr ⟨max (2 * Dℓ) (max (DV * (k + 4) + 2) (2 * k + 4)),
    mem_BPTIME_of_verifier (ℓ := ℓ) (C := 1 + Cℓ + CV * (4 * c * 4 ^ k + 4 * c + 10) ^ DV + 1)
      hℓO hV' (fun x w hw => ?_) (fun x hx => ?_) (fun x hx => ?_)⟩
  · have hlen : (encProd encBits encBits (x, w)).length + 1 = 2 * x.length + 1 + ℓ x + 1 := by
      enc_len [hw]
    rw [hlen]
    exact bpe_unpad_time_le c k Cℓ Dℓ CV DV x.length
  · have hL : c * (encBits (ArthurMerlin.expPadWord 1 x)).length ^ k + c ≤ ℓ x := by
      simp only [ℓ, encBits_apply, length_expPadWord_one, le_refl]
    exact (hVdec _ (ℓ x) hL).1 ((expPadWord_one_mem_expPadded_iff L x).mpr hx)
  · have hL : c * (encBits (ArthurMerlin.expPadWord 1 x)).length ^ k + c ≤ ℓ x := by
      simp only [ℓ, encBits_apply, length_expPadWord_one, le_refl]
    exact (hVdec _ (ℓ x) hL).2 (fun h => hx ((expPadWord_one_mem_expPadded_iff L x).mp h))

/-- Arithmetic step for `mem_BPEXP_of_expPad_mem_BPQP`. -/
private theorem bpexp_unpad_time_le (c K Cℓ Dℓ CV DV n : ℕ) :
    let ν := K * (n + 4) ^ K
    let ℓ := c * 2 ^ ν + c
    let E := max (Dℓ * (ν + n + 1)) (DV * (ν + 2 * n + 2) + n + 4)
    n + Cℓ * (n + 2 ^ ν + 1) ^ Dℓ + CV * 2 ^ (DV * n) * (2 * n + 1 + ℓ + 1) ^ DV ≤
      (1 + Cℓ * 4 ^ Dℓ + CV * (2 * c + 4) ^ DV) * 2 ^ E + 1 := by
  intro ν ℓ E
  have hn1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h1 : 2 ^ n ≤ 2 ^ (ν + n) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
  have h2 : 2 ^ ν ≤ 2 ^ (ν + n) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
  have h1_pow : 1 ≤ 2 ^ (ν + n) := Nat.one_le_two_pow
  have hE_Dℓ : Dℓ * (ν + n + 1) ≤ E := le_max_left _ _
  have hE_DV : DV * (ν + 2 * n + 2) + n + 4 ≤ E := le_max_right _ _
  have hℓ_time : Cℓ * (n + 2 ^ ν + 1) ^ Dℓ ≤ Cℓ * 4 ^ Dℓ * 2 ^ E := by
    have hp : (n + 2 ^ ν + 1) ^ Dℓ ≤ 4 ^ Dℓ * 2 ^ (Dℓ * (ν + n)) :=
      (Nat.pow_le_pow_left (by omega : n + 2 ^ ν + 1 ≤ 4 * 2 ^ (ν + n)) Dℓ).trans_eq
        (by rw [Nat.mul_pow, ← pow_mul, mul_comm (ν + n) Dℓ])
    have hpow_le : 2 ^ (Dℓ * (ν + n)) ≤ 2 ^ E :=
      Nat.pow_le_pow_right (by norm_num) ((Nat.mul_le_mul_left Dℓ (by omega)).trans hE_Dℓ)
    calc Cℓ * (n + 2 ^ ν + 1) ^ Dℓ ≤ Cℓ * (4 ^ Dℓ * 2 ^ (Dℓ * (ν + n))) := Nat.mul_le_mul_left Cℓ hp
      _ ≤ Cℓ * (4 ^ Dℓ * 2 ^ E) := Nat.mul_le_mul_left Cℓ (Nat.mul_le_mul_left _ hpow_le)
      _ = Cℓ * 4 ^ Dℓ * 2 ^ E := by ring
  have hpair_le : 2 * n + 1 + ℓ + 1 ≤ (2 * c + 4) * 2 ^ (ν + n) := by
    have hc1 : c * 2 ^ ν ≤ c * 2 ^ (ν + n) := Nat.mul_le_mul_left c h2
    have hc2 : c ≤ c * 2 ^ (ν + n) := Nat.le_mul_of_pos_right c h1_pow
    have h2n : 2 * n + 2 ≤ 4 * 2 ^ (ν + n) := by omega
    dsimp only [ℓ]; linarith
  have hV_time : CV * 2 ^ (DV * n) * (2 * n + 1 + ℓ + 1) ^ DV ≤
      CV * (2 * c + 4) ^ DV * 2 ^ E := by
    have hp : (2 * n + 1 + ℓ + 1) ^ DV ≤ (2 * c + 4) ^ DV * 2 ^ (DV * (ν + n)) :=
      (Nat.pow_le_pow_left hpair_le DV).trans_eq
        (by rw [Nat.mul_pow, ← pow_mul, mul_comm (ν + n) DV])
    have hpow_comb : 2 ^ (DV * n) * 2 ^ (DV * (ν + n)) ≤ 2 ^ E := by
      rw [← pow_add]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have : DV * n + DV * (ν + n) = DV * (ν + 2 * n) := by ring
      rw [this]
      exact (Nat.mul_le_mul_left DV (by omega : ν + 2 * n ≤ ν + 2 * n + 2)).trans (by omega)
    calc CV * 2 ^ (DV * n) * (2 * n + 1 + ℓ + 1) ^ DV
        ≤ CV * 2 ^ (DV * n) * ((2 * c + 4) ^ DV * 2 ^ (DV * (ν + n))) := Nat.mul_le_mul_left _ hp
      _ = CV * (2 * c + 4) ^ DV * (2 ^ (DV * n) * 2 ^ (DV * (ν + n))) := by ring
      _ ≤ CV * (2 * c + 4) ^ DV * 2 ^ E := Nat.mul_le_mul_left _ hpow_comb
  have hn_le : n ≤ 2 ^ E :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  linarith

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
  obtain ⟨Cℓ, Dℓ, hℓO⟩ := computableInO_pad_of_polyTime
    (by realize_ppt : ComputableInPolyTime (fun p : List Bool × ℕ => c * p.2 + c)
      (encProd encBits encUnary) encUnary) hν_poly
  obtain ⟨CV, DV, hV'⟩ := exists_computableInO_expPad_verifier hV
  have hquasipoly_le (x : List Bool) :
      quasipolyBound K (ArthurMerlin.expPadWord 1 x).length ≤ 2 ^ ν x := by
    have hlt : (ArthurMerlin.expPadWord 1 x).length + 2 < 2 ^ (x.length + 3) := by
      rw [length_expPadWord_one, pow_add]
      have : x.length + 1 ≤ 2 ^ x.length := Nat.lt_two_pow_self
      norm_num; omega
    have hlog := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).2 hlt
    exact Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) K))
  let E : ℕ → ℕ := fun n =>
    max (Dℓ * (K * (n + 4) ^ K + n + 1)) (DV * (K * (n + 4) ^ K + 2 * n + 2) + n + 4)
  have hmem_tExp : L ∈ BPTIME encBits
      (fun n => (1 + Cℓ * 4 ^ Dℓ + CV * (2 * c + 4) ^ DV) * 2 ^ E n) := by
    refine mem_BPTIME_of_verifier (ℓ := ℓ) (C := 1) hℓO hV'
      (fun x w hw => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · have hlen : (encProd encBits encBits (x, w)).length + 1 = 2 * x.length + 1 + ℓ x + 1 := by
        enc_len [hw]
      rw [hlen]
      simpa only [encBits_apply, one_mul] using bpexp_unpad_time_le c K Cℓ Dℓ CV DV x.length
    · have hL : c * quasipolyBound K (encBits (ArthurMerlin.expPadWord 1 x)).length + c ≤ ℓ x :=
        Nat.add_le_add_right (Nat.mul_le_mul_left c (hquasipoly_le x)) c
      exact (hVdec _ (ℓ x) hL).1 ((expPadWord_one_mem_expPadded_iff L x).mpr hx)
    · have hL : c * quasipolyBound K (encBits (ArthurMerlin.expPadWord 1 x)).length + c ≤ ℓ x :=
        Nat.add_le_add_right (Nat.mul_le_mul_left c (hquasipoly_le x)) c
      exact (hVdec _ (ℓ x) hL).2 (fun h => hx ((expPadWord_one_mem_expPadded_iff L x).mp h))
  have hexp_poly : PolynomiallyBounded E :=
    (show PolynomiallyBounded (fun n => Dℓ * (K * (n + 4) ^ K + n + 1) +
        (DV * (K * (n + 4) ^ K + 2 * n + 2) + n + 4)) by fun_prop).mono_of_le
      fun n => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  obtain ⟨kExp, hkExp⟩ := hexp_poly
  refine mem_BPEXP_iff.mpr ⟨kExp, BPTIME_mono_of_eventually_le ?_ (BPTIME_mono_of_le_mul_add
    (C := 1 + Cℓ * 4 ^ Dℓ + CV * (2 * c + 4) ^ DV) (t₂ := fun n => 2 ^ E n)
    (fun _ => Nat.le_add_right _ _) hmem_tExp)⟩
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
  have _ := computableInPolyTime_simOracleBPQP hVA
  let stepSim : ((ℕ × ℕ) × List Bool) → FiniteConfig k Bool (Fin m) Unit →
      FiniteConfig k Bool (Fin m) Unit :=
    fun par cfg => machine.answerStep (fun q => [simOracleBPQP VA par q.2]) cfg
  have hstepSim : ComputableInPolyTime
      (fun u : ((ℕ × ℕ) × List Bool) × FiniteConfig k Bool (Fin m) Unit => stepSim u.1 u.2)
      (encProd ePar encFiniteConfig) encFiniteConfig := by
    have _ := machine.pendingQuery_pt
    have _ := machine.receiveBit_pt
    have _ := machine.pendingRequest_pt
    have _ := machine.localStep_pt
    have _ : ComputableInPolyTime (Option.isSome (α := Unit × Fin m)) (encFinite _) encBool :=
      .of_finite _
    refine (by realize_ppt : ComputableInPolyTime
      (fun u : ((ℕ × ℕ) × List Bool) × FiniteConfig k Bool (Fin m) Unit =>
        if (machine.pendingQuery u.2).isSome then
          machine.receiveBit (u.2, simOracleBPQP VA u.1 (machine.pendingRequest u.2))
        else machine.localStep u.2)
      (encProd ePar encFiniteConfig) encFiniteConfig).of_enc_eq fun u =>
        congrArg encFiniteConfig
          (machine.answerStep_bit (fun q => simOracleBPQP VA u.1 q) u.2)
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
  have hM_q : cA * quasipolyBound K q.length + cA ≤ M := by
    refine (Nat.add_le_add_right (Nat.mul_le_mul_left cA ?_) cA).trans hM_ge
    exact Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_left K (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1) K))
  have hgood_single : 2 * 2 ^ M ≤
      3 * (univ.filter fun u : BitString M => VA (q, List.ofFn u) = decide (q ∈ A)).card := by
    by_cases hqA : q ∈ A
    · simpa only [decide_eq_true hqA, acceptCount] using (hVA_dec q M hM_q).1 hqA
    · simpa only [decide_eq_false hqA, acceptCount, Bool.not_eq_true'] using
        (hVA_dec q M hM_q).2 hqA
  have hmaj := BitString.two_pow_mul_card_filter_card_filter_block_le (m := M) (e := N + 4)
    (R := R) rfl (fun u : BitString M => VA (q, List.ofFn u) = decide (q ∈ A)) hgood_single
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
  cases hb : decide (q ∈ A)
  · rw [hb, Bool.not_false, decide_eq_true_iff] at hs
    have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * R))))
      (fun j => VA (q, List.ofFn (BitString.block s j)) = true)
    have hflip :
        (univ.filter fun j : Fin (2 * R) => ¬VA (q, List.ofFn (BitString.block s j)) = true) =
        (univ.filter fun j : Fin (2 * R) => VA (q, List.ofFn (BitString.block s j)) = false) := by
      ext j; simp only [mem_filter, mem_univ, true_and, Bool.not_eq_true]
    rw [hflip, card_univ, Fintype.card_fin] at hpart
    omega
  · rw [hb, Bool.not_true, decide_eq_false_iff_not, not_lt] at hs
    exact hs

open Classical in
/-- Union bound over `N = Tpoly.eval |x|` oracle queries: `simVerifierBPQP` matches the true
`A`-oracle output on at least `15 / 16` of coin strings of length `2 * R * M`. -/
private theorem simVerifierBPQP_match_bound {A : Set (List Bool)} {k m K cA : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) {Tpoly : Polynomial ℕ}
    {VA : List Bool × List Bool → Bool}
    (hVA_dec : ∀ q L, cA * quasipolyBound K q.length + cA ≤ L →
      (q ∈ A → 2 * 2 ^ L ≤ 3 * acceptCount VA q L) ∧
      (q ∉ A → 2 * 2 ^ L ≤ 3 * acceptCount (fun p => !VA p) q L))
    {x : List Bool} {M : ℕ} {out : Bool}
    (hM_ge : cA * quasipolyBound K (Tpoly.eval x.length) + cA ≤ M)
    (htrue_out :
      ((machine.answerStep fun q => [decide (q.2 ∈ A)])^[Tpoly.eval x.length]
        (FiniteConfig.init machine.initial x)).tapes.output.headD false = out) :
    let R := 6 * (Tpoly.eval x.length + 4)
    15 * 2 ^ (2 * R * M) ≤
      16 * (univ.filter fun s : BitString (2 * R * M) =>
        simVerifierBPQP machine Tpoly VA (x, List.ofFn s) = out).card := by
  intro R
  set N := Tpoly.eval x.length
  let gA : List Bool → Bool := fun w => decide (w ∈ A)
  let init := FiniteConfig.init (k := k) (Oracle := Unit) machine.initial x
  let qAt (i : Fin N) : List Bool :=
    machine.pendingRequest ((machine.answerStep fun q => [gA q.2])^[i.val] init)
  have hbad_sub :
      (univ.filter fun s : BitString (2 * R * M) =>
        ¬simVerifierBPQP machine Tpoly VA (x, List.ofFn s) = out) ⊆
        univ.biUnion fun i : Fin N =>
          univ.filter fun s : BitString (2 * R * M) =>
            simOracleBPQP VA ((R, M), List.ofFn s) (qAt i) = !gA (qAt i) := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    by_contra hall
    simp only [mem_biUnion, mem_univ, mem_filter, true_and, not_exists] at hall
    have hagree : ∀ i < N,
        simOracleBPQP VA ((R, M), List.ofFn s)
          (machine.pendingRequest ((machine.answerStep fun q => [gA q.2])^[i] init)) =
        gA (machine.pendingRequest ((machine.answerStep fun q => [gA q.2])^[i] init)) := by
      intro i hi
      have hi' := hall ⟨i, hi⟩
      cases hb : gA (qAt ⟨i, hi⟩) <;>
        cases hv : simOracleBPQP VA ((R, M), List.ofFn s) (qAt ⟨i, hi⟩) <;> simp_all [qAt]
    have hcfg :
        (machine.answerStep fun q => [simOracleBPQP VA ((R, M), List.ofFn s) q.2])^[N] init =
          (machine.answerStep fun q => [gA q.2])^[N] init := by
      suffices ∀ n ≤ N,
          (machine.answerStep fun q => [simOracleBPQP VA ((R, M), List.ofFn s) q.2])^[n] init =
            (machine.answerStep fun q => [gA q.2])^[n] init from this N le_rfl
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le hn),
          machine.answerStep_bit, machine.answerStep_bit, hagree n hn]
    have hdiv : (List.ofFn s).length / (2 * R) = M := by
      rw [List.length_ofFn, Nat.mul_div_right M (by omega)]
    exact hs <| by
      change ((machine.answerStep fun q =>
        [simOracleBPQP VA ((R, (List.ofFn s).length / (2 * R)), List.ofFn s) q.2])^[N]
          init).tapes.output.headD false = out
      rw [hdiv]
      exact (congrArg (fun c => c.tapes.output.headD false) hcfg).trans htrue_out
  have hunion :
      2 ^ (N + 4) * (univ.filter fun s : BitString (2 * R * M) =>
          ¬simVerifierBPQP machine Tpoly VA (x, List.ofFn s) = out).card ≤
        2 ^ N * 2 ^ (2 * R * M) :=
    calc 2 ^ (N + 4) * _
        ≤ 2 ^ (N + 4) * ∑ i : Fin N,
            (univ.filter fun s : BitString (2 * R * M) =>
              simOracleBPQP VA ((R, M), List.ofFn s) (qAt i) = !gA (qAt i)).card :=
          Nat.mul_le_mul_left _ ((card_le_card hbad_sub).trans card_biUnion_le)
      _ = ∑ i : Fin N, 2 ^ (N + 4) *
            (univ.filter fun s : BitString (2 * R * M) =>
              simOracleBPQP VA ((R, M), List.ofFn s) (qAt i) = !gA (qAt i)).card := mul_sum ..
      _ ≤ ∑ _i : Fin N, 2 ^ (2 * R * M) := sum_le_sum fun i _ =>
          simOracleBPQP_err_bound hVA_dec hM_ge (qAt i)
            ((machine.length_pendingRequest_le
              (machine.spaceBound_iterate_answerStep gA _ i.val)).trans i.isLt.le)
      _ = N * 2 ^ (2 * R * M) := by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ 2 ^ N * 2 ^ (2 * R * M) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have h16 : 16 * (univ.filter fun s : BitString (2 * R * M) =>
      ¬simVerifierBPQP machine Tpoly VA (x, List.ofFn s) = out).card ≤ 2 ^ (2 * R * M) :=
    Nat.le_of_mul_le_mul_left (by
      calc 2 ^ N * (16 * _) = 2 ^ (N + 4) * _ := by rw [pow_add]; ring
        _ ≤ 2 ^ N * 2 ^ (2 * R * M) := hunion) (Nat.two_pow_pos N)
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (BitString (2 * R * M))))
    (fun s => simVerifierBPQP machine Tpoly VA (x, List.ofFn s) = out)
  rw [card_univ, BitString.card] at hsum
  omega

/-- Quasipolynomial clock domination for the `BPQP`-oracle simulation verifier. -/
private theorem exists_bpqp_sim_clock (K cA c d Cℓ Dℓ cW dW : ℕ) :
    ∃ Kout : ℕ, ∀ n : ℕ,
      let N := c * (n + 1) ^ d
      let ν := K * (Nat.log 2 (N + 2) + 1) ^ K
      let ℓ := 2 * (6 * (N + 4)) * (cA * 2 ^ ν + cA)
      n + Cℓ * (n + 2 ^ ν + 1) ^ Dℓ + cW * (2 * n + 1 + ℓ + 1) ^ dW ≤
        quasipolyBound Kout n := by
  have hqbK : QuasipolynomiallyBounded (quasipolyBound K) := ⟨K, K, fun _ => le_rfl⟩
  have h2ν : QuasipolynomiallyBounded
      (fun n => 2 ^ (K * (Nat.log 2 (c * (n + 1) ^ d + 2) + 1) ^ K)) :=
    QuasipolynomiallyBounded.comp (f := quasipolyBound K) (g := fun n => c * (n + 1) ^ d)
      hqbK (.of_polynomiallyBounded (by fun_prop))
  have hℓ : QuasipolynomiallyBounded
      (fun n => 2 * (6 * (c * (n + 1) ^ d + 4)) *
        (cA * 2 ^ (K * (Nat.log 2 (c * (n + 1) ^ d + 2) + 1) ^ K) + cA)) :=
    QuasipolynomiallyBounded.mul (.of_polynomiallyBounded (by fun_prop))
      (QuasipolynomiallyBounded.add (QuasipolynomiallyBounded.mul (.const cA) h2ν) (.const cA))
  have hid : QuasipolynomiallyBounded (fun n => n) := .of_polynomiallyBounded (by fun_prop)
  have h1 : QuasipolynomiallyBounded
      (fun n => Cℓ * (n + 2 ^ (K * (Nat.log 2 (c * (n + 1) ^ d + 2) + 1) ^ K) + 1) ^ Dℓ) :=
    QuasipolynomiallyBounded.mul (.const Cℓ)
      (QuasipolynomiallyBounded.pow (QuasipolynomiallyBounded.add
        (QuasipolynomiallyBounded.add hid h2ν) (.const 1)) Dℓ)
  have h2 : QuasipolynomiallyBounded
      (fun n => cW * (2 * n + 1 +
        2 * (6 * (c * (n + 1) ^ d + 4)) *
          (cA * 2 ^ (K * (Nat.log 2 (c * (n + 1) ^ d + 2) + 1) ^ K) + cA) + 1) ^ dW) :=
    QuasipolynomiallyBounded.mul (.const cW)
      (QuasipolynomiallyBounded.pow (QuasipolynomiallyBounded.add
        (QuasipolynomiallyBounded.add (.of_polynomiallyBounded (by fun_prop)) hℓ) (.const 1)) dW)
  exact exists_le_quasipolyBound (QuasipolynomiallyBounded.add
    (QuasipolynomiallyBounded.add hid h1) h2)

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
  have hTpoly_eval (n : ℕ) : Tpoly.eval n = c * (n + 1) ^ d := by
    simp [Tpoly]
  obtain ⟨TW, SW, hTW, -, hWsim_O⟩ :=
    (computableInPolyTime_simVerifierBPQP machine Tpoly hVA_pt).exists_computableInO
  obtain ⟨cW, dW, hTW_le⟩ := hTW.exists_le
  let ν : List Bool → ℕ := fun x => K * (Nat.log 2 (Tpoly.eval x.length + 2) + 1) ^ K
  have hν_poly : ComputableInPolyTime ν encBits encUnary := by
    have _ : ComputableInPolyTime (fun m : ℕ => m ^ K) encUnary encUnary :=
      ComputableInPolyTime.unary_pow K
    have _ : ComputableInPolyTime (fun m : ℕ => Nat.log 2 m) encUnary encUnary :=
      ComputableInPolyTime.binary_log_two.comp ComputableInPolyTime.unary_to_binary
    realize_ppt [ν]
  let ℓ : List Bool → ℕ := fun x => 2 * (6 * (Tpoly.eval x.length + 4)) * (cA * 2 ^ ν x + cA)
  obtain ⟨Cℓ, Dℓ, hℓO⟩ := computableInO_pad_of_polyTime
    (by realize_ppt : ComputableInPolyTime
      (fun p : List Bool × ℕ => 2 * (6 * (Tpoly.eval p.1.length + 4)) * (cA * p.2 + cA))
      (encProd encBits encUnary) encUnary) hν_poly
  obtain ⟨Kout, hKout⟩ := exists_bpqp_sim_clock K cA c d Cℓ Dℓ cW dW
  have hmatch (x : List Bool) :
      15 * 2 ^ ℓ x ≤ 16 * (univ.filter fun s : BitString (ℓ x) =>
        simVerifierBPQP machine Tpoly VA (x, List.ofFn s) = f x).card := by
    have htrue_out :
        ((machine.answerStep fun q => [decide (q.2 ∈ A)])^[Tpoly.eval x.length]
          (FiniteConfig.init machine.initial x)).tapes.output.headD false = f x := by
      have hr := hrun x (languageOracle A)
      simp only [encBits_apply] at hr
      rw [hprogram x, machine.interpret_run_pure_false, ← hTpoly_eval x.length] at hr
      have hlo : languageOracle A = fun q : Unit × List Bool => [decide (q.2 ∈ A)] :=
        funext fun ⟨_, _⟩ => rfl
      rw [hlo] at hr
      simpa only [encBool_apply, List.headD_cons] using congrArg (fun l => l.headD false) hr
    exact simVerifierBPQP_match_bound machine hVA_dec le_rfl htrue_out
  refine mem_BPQP_iff.mpr ⟨Kout, mem_BPTIME_of_verifier (ℓ := ℓ) (C := 1) hℓO hWsim_O
    (fun x w hw => ?_) (fun x hx => ?_) (fun x hx => ?_)⟩
  · have hTWx := hTW_le (x, w)
    have hlen : (encProd encBits encBits (x, w)).length + 1 = 2 * x.length + 1 + ℓ x + 1 := by
      enc_len [hw]
    rw [hlen] at hTWx
    have hb := hKout x.length
    simp only [← hTpoly_eval x.length] at hb
    dsimp only [ν, ℓ] at hTWx ⊢
    simp only [encBits_apply]
    omega
  · have hm := hmatch x
    simp only [Set.mem_ofPred_eq] at hx
    rw [hx] at hm
    change 2 * 2 ^ ℓ x ≤ 3 * (univ.filter fun s : BitString (ℓ x) =>
      simVerifierBPQP machine Tpoly VA (x, List.ofFn s) = true).card
    omega
  · have hm := hmatch x
    simp only [Set.mem_ofPred_eq, Bool.not_eq_true] at hx
    rw [hx] at hm
    change 2 * 2 ^ ℓ x ≤ 3 * (univ.filter fun s : BitString (ℓ x) =>
      (!simVerifierBPQP machine Tpoly VA (x, List.ofFn s)) = true).card
    have hcard :
        (univ.filter fun s : BitString (ℓ x) =>
          (!simVerifierBPQP machine Tpoly VA (x, List.ofFn s)) = true).card =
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
  have hp_pt : ComputableInPolyTime (fun x : List Bool => p.eval x.length) encBits encNat := by
    realize_ppt
  have hbit_pt : ComputableInPolyTime (fun q : ℕ × ℕ => q.1.testBit q.2)
      (encProd encNat encNat) encBool := by
    have _ : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 >>> q.2)
        (encProd encNat encNat) encNat := ComputableInPolyTime.binary_shiftRight
    refine (by realize_ppt : ComputableInPolyTime
      (fun q : ℕ × ℕ => decide ((q.1 >>> q.2) % 2 = 1)) (encProd encNat encNat) encBool).of_enc_eq
      fun q => ?_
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
