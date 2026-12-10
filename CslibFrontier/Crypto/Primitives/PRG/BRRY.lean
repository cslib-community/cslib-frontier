/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.Regular
public import CslibFrontier.Computability.PolyTime.BitString.SmallBias
public import CslibFrontier.Crypto.Primitives.PRG.Nisan
public import CslibFrontier.Foundations.Combinatorics.Expander.Cayley
public import CslibFrontier.Probability.SmallBias.Powering
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Nat.Log
import CslibFrontier.Crypto.Primitives.PRG.Deterministic
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Variance
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The BRRY / KNP pseudorandom generator for regular and permutation ROBPs

This module formalizes the Braverman–Rao–Raz–Yehudayoff [BRRY2014] and
Koucký–Nimbhorkar–Pudlák [KNP2011] pseudorandom generator for regular and permutation read-once
branching programs (`ReadOnceProgram.IsRegular` and `ReadOnceProgram.IsPermutation` in
`CslibFrontier.Computability.BranchingProgram.Regular`), using a self-contained computable
recursive Cayley-expander instantiation built directly on
`Cslib.BitString.poweringWord` over `Cslib.BinaryField.fieldTable`
(Alon–Goldreich–Håstad–Peralta powering) and `Cslib.RotationMap.cubeCayley`.

## Construction and seed length

At recursion depth `k` with expansion parameter `p`, `brryGenerator k p` maps a binary seed of
length `seedLen p k` bits to `2 ^ k` bits:
* Base `k = 0`: `seedLen p 0 = 1`, outputting a single uniform bit (`error = 0`).
* Step `j → j + 1`: `seedLen p (j + 1) = seedLen p j + 2 * (p + Nat.clog 2 (seedLen p j + 1) + 1)`,
  taking an independent small-bias step `e` in the Boolean cube Cayley expander on
  `BitString (seedLen p j)` with spectral expansion `λ ≤ 2 ^ (-p)` and concatenating
  `brryMap p j x` with `brryMap p j (x + cayleyStepMap e)`.

Solving the recurrence gives `seedLen p k ≤ 1 + k * (2 * p + 10 + 6 * Nat.clog 2 (p + k + 2))`.
Choosing `p = brryParam k w d := d + 3 * Nat.clog 2 (w + 1) + Nat.clog 2 (k + 1)` achieves error
at most `2 ^ (-d)` against all width-`w` regular (and permutation) read-once branching programs
on `n = 2 ^ k` bits, with seed length:
* General (`seedLen_brryParam_le`):
  `seedLen (brryParam k w d) k ≤`
  `1 + k * (8 * d + 24 * Nat.clog 2 (w + 1) + 14 * Nat.clog 2 (k + 2) + 10)`,
  i.e., `O((log w + log(1/ε) + log log n) * log n)`.
* Constant width `w` and constant (or `1 / poly(log n)`) error `ε = 2 ^ (-d)` (including
  read-once `S_5` permutation programs, the read-once specialization of width-5 permutation
  programs): `O(log n * log log n)` seed bits, exponentially improving over Nisan's `O(log² n)`
  seed length (`CslibFrontier.Crypto.Primitives.PRG.Nisan.Bits`).

## Proof overview & provenance

* **Literature theorems (`[BRRY2014]`, `[KNP2011]`):** The recursive INW-style error induction with
  weight-potential bound (`totalWeight P ≤ w² / 2`) yields error at most
  `√w * k * 2 ^ (-p) * (totalWeight P / 2) ≤ √w * w² * k / (4 * 2 ^ p)`.
  Unlike a naive tensor-square induction (`P ⊗ P`, which fails regularity on non-invertible
  collisions), the proof uses the pointwise backward-telescoping deviation bound
  `abs_detRun_sub_avgRun_le` directly inside the Cayley expander mixing lemma
  (`RotationMap.sq_expect_mul_walk_pow_sub_le`), avoiding any amplification from lower recursion
  levels.
* **Explicit instantiation details:** Each expander step is instantiated computably (with zero
  `Classical.choose`) via `BitString.poweringWord` over `BinaryField.fieldTable` and
  `RotationMap.cubeCayley`, using `BitString.poweringWord_eq` and `BitString.isSmallBias_powering`
  for the bias bound. All security theorems below are **distributional PRG security bounds**
  (`Generator.Secure`) on the computable generator `brryGenerator` and make no claim about uniform
  logspace or `MultiTapeTM` evaluation complexity (matching
  `CslibFrontier.Crypto.Primitives.PRG.INW`).

## Main definitions

* `Cslib.Crypto.PRG.IsRegularReadOnceTest`, `Cslib.Crypto.PRG.IsPermReadOnceTest`: admissible test
  classes for regular and permutation read-once branching programs of width `w`.
* `Cslib.Crypto.PRG.BRRY.seedLen`, `Cslib.Crypto.PRG.BRRY.brryParam`: explicit bit-length and
  expansion-parameter schedules.
* `Cslib.Crypto.PRG.BRRY.cayleyStepMap`, `Cslib.Crypto.PRG.BRRY.brryMap`,
  `Cslib.Crypto.PRG.BRRY.brryGenerator`: the computable AGHP-powering Cayley step map and
  recursive BRRY generator (with spec lemmas `brryGenerator_apply`, `brryGenerator_zero`,
  `brryGenerator_succ`).

## Main results

* `Cslib.Crypto.PRG.BRRY.seedLen_le`, `Cslib.Crypto.PRG.BRRY.seedLen_brryParam_le`: explicit
  `O((log w + log(1/ε) + log log n) * log n)` seed-length bounds (`O(log n * log log n)` at
  constant width and constant / `1 / poly(log n)` error).
* `Cslib.Crypto.PRG.BRRY.abs_dens_eval_brryGenerator_sub_le_weight`: weight-parametric error bound
  for any width-`w` read-once branching program.
* `Cslib.Crypto.PRG.BRRY.abs_dens_eval_brryGenerator_sub_le`: BRRY error bound
  `√w * w² * k / (4 * 2 ^ p)` for regular ROBPs.
* `Cslib.Crypto.PRG.BRRY.secure_brryGenerator_regular`,
  `Cslib.Crypto.PRG.BRRY.secure_brryGenerator_regular_of_brryParam`,
  `Cslib.Crypto.PRG.BRRY.secure_brryGenerator_permutation_of_brryParam`: `Generator.Secure`
  certificates for regular and permutation ROBPs.

## References

* [M. Braverman, A. Rao, R. Raz, A. Yehudayoff, *Pseudorandom Generators for Regular Branching
  Programs*, SIAM J. Comput. 43(3), 973–986][BRRY2014]
* [M. Koucký, P. Nimbhorkar, P. Pudlák, *Pseudorandom Generators for Group Products*,
  STOC 2011, 263–272][KNP2011]
-/

public section

namespace Cslib.Crypto.PRG

open Cslib.BitString Cslib.BranchingPrograms Cslib.Probability Cslib.RotationMap Finset
open scoped BigOperators NNReal

/-! ### Admissible regular and permutation read-once test classes -/

/-- Tests on `BitString L` computed by regular read-once branching programs of width `w`
[BRRY2014]. -/
@[expose] def IsRegularReadOnceTest {L : ℕ} (w : ℕ)
    (adversary : Adversary (BitString L)) : Prop :=
  ∃ P : ReadOnceProgram L (Fin w) Bool, P.IsRegular ∧ adversary = fun x => PMF.pure (P.eval x)

/-- Tests on `BitString L` computed by permutation read-once branching programs of width `w`
[KNP2011]. -/
@[expose] def IsPermReadOnceTest {L : ℕ} (w : ℕ)
    (adversary : Adversary (BitString L)) : Prop :=
  ∃ P : ReadOnceProgram L (Fin w) Bool, P.IsPermutation ∧
    adversary = fun x => PMF.pure (P.eval x)

/-- Every permutation read-once test is a regular read-once test. -/
theorem IsPermReadOnceTest.isRegularReadOnceTest {L w : ℕ} {adv : Adversary (BitString L)}
    (h : IsPermReadOnceTest w adv) : IsRegularReadOnceTest w adv :=
  let ⟨P, hperm, hEq⟩ := h
  ⟨P, hperm.isRegular, hEq⟩

/-- Every regular read-once test is a read-once test. -/
theorem IsRegularReadOnceTest.isReadOnceTest {L w : ℕ} {adv : Adversary (BitString L)}
    (h : IsRegularReadOnceTest w adv) : IsReadOnceTest w adv :=
  let ⟨P, _, hEq⟩ := h
  ⟨P, hEq⟩

namespace BRRY

/-! ### Section 1: Seed-length schedule and Cayley small-bias expander step -/

/-- Half the bit length of the small-bias powering seed used at state seed size `s` and expansion
parameter `p`: `m = p + ⌈log₂(s + 1)⌉ + 1 ≥ 1`. -/
@[expose] def stepHalfBits (s p : ℕ) : ℕ :=
  p + Nat.clog 2 (s + 1) + 1

/-- Exact seed bit length of `brryGenerator k p`: starts at `1` bit (`k = 0`) and adds
`2 * stepHalfBits (seedLen p j) p` expander-step bits at each recursion level `j`. -/
@[expose] def seedLen (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => seedLen p j + 2 * stepHalfBits (seedLen p j) p

/-- Expansion parameter achieving error `≤ 2 ^ (-d)` for length `2 ^ k` and width `w`. -/
@[expose] def brryParam (k w d : ℕ) : ℕ :=
  d + 3 * Nat.clog 2 (w + 1) + Nat.clog 2 (k + 1)

private lemma two_mul_add_twelve_le_two_pow (p : ℕ) : 2 * p + 12 ≤ 2 ^ (2 * p + 4) := by
  induction p with
  | zero => decide
  | succ p ih =>
    have hpow : 2 ^ (2 * (p + 1) + 4) = 4 * 2 ^ (2 * p + 4) := by
      rw [show 2 * (p + 1) + 4 = (2 * p + 4) + 2 by omega, pow_add]; ring
    omega

private lemma sq_succ_add_one_le_two_pow (j : ℕ) : (j + 1) ^ 2 + 1 ≤ 2 ^ (2 * j + 2) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hpow : 2 ^ (2 * (j + 1) + 2) = 4 * 2 ^ (2 * j + 2) := by
      rw [show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by omega, pow_add]; ring
    nlinarith

private lemma seedLen_le_quad (p j : ℕ) : seedLen p j ≤ (2 * p + 12) * (j + 1) ^ 2 := by
  induction j with
  | zero => simp [seedLen]
  | succ j ih =>
    have hpow : seedLen p j + 1 ≤ 2 ^ (2 * p + 2 * j + 6) := by
      have h1 : seedLen p j + 1 ≤ (2 * p + 12) * ((j + 1) ^ 2 + 1) := by nlinarith
      have h2 := Nat.mul_le_mul (two_mul_add_twelve_le_two_pow p) (sq_succ_add_one_le_two_pow j)
      rw [← pow_add, show 2 * p + 4 + (2 * j + 2) = 2 * p + 2 * j + 6 by omega] at h2
      exact h1.trans h2
    have hclog : Nat.clog 2 (seedLen p j + 1) ≤ 2 * p + 2 * j + 6 :=
      (Nat.clog_le_iff_le_pow one_lt_two).2 hpow
    simp only [seedLen, stepHalfBits]
    nlinarith

private lemma clog_seedLen_succ_le {p j k : ℕ} (hj : j ≤ k) :
    Nat.clog 2 (seedLen p j + 1) ≤ 4 + 3 * Nat.clog 2 (p + k + 2) := by
  refine (Nat.clog_le_iff_le_pow one_lt_two).2 ?_
  set c := Nat.clog 2 (p + k + 2)
  have hc : p + k + 2 ≤ 2 ^ c := Nat.le_pow_clog one_lt_two _
  have hj1 : (j + 1) ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h1 : seedLen p j + 1 ≤ (2 * p + 12) * (k + 1) ^ 2 + 1 :=
    Nat.add_le_add_right ((seedLen_le_quad p j).trans (Nat.mul_le_mul_left _ hj1)) 1
  have h2 : (2 * p + 12) * (k + 1) ^ 2 + 1 ≤ 16 * (p + k + 2) ^ 3 := by
    have ha : 2 * p + 12 ≤ 12 * (p + k + 2) := by omega
    have hb : (k + 1) ^ 2 ≤ (p + k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hmul := Nat.mul_le_mul ha hb
    have hpos : 1 ≤ (p + k + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have h3 : 16 * (p + k + 2) ^ 3 ≤ 2 ^ (4 + 3 * c) := by
    rw [pow_add, pow_mul]
    have hcube : (p + k + 2) ^ 3 ≤ (2 ^ c) ^ 3 := Nat.pow_le_pow_left hc 3
    have hcomm : (2 ^ c) ^ 3 = (2 ^ 3) ^ c := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hcomm] at hcube
    have : 2 ^ 4 = 16 := by decide
    nlinarith
  exact h1.trans (h2.trans h3)

/-- Explicit upper bound on the BRRY seed length at depth `k` and expansion parameter `p`:
`seedLen p k ≤ 1 + k * (2 * p + 10 + 6 * ⌈log₂(p + k + 2)⌉)`. -/
theorem seedLen_le (k p : ℕ) :
    seedLen p k ≤ 1 + k * (2 * p + 10 + 6 * Nat.clog 2 (p + k + 2)) := by
  suffices ∀ j ≤ k, seedLen p j ≤ 1 + j * (2 * p + 10 + 6 * Nat.clog 2 (p + k + 2)) from
    this k le_rfl
  intro j
  induction j with
  | zero => intro _; simp [seedLen]
  | succ j ih =>
    intro hj
    have hih := ih (by omega)
    have hclog := clog_seedLen_succ_le (p := p) (by omega : j ≤ k)
    simp only [seedLen, stepHalfBits]
    nlinarith

/-- **BRRY / KNP explicit seed-length bound** [BRRY2014], [KNP2011]:
for length `n = 2 ^ k`, width `w`, and target error `2 ^ (-d)`, the seed length is at most
`1 + k * (8 * d + 24 * ⌈log₂(w + 1)⌉ + 14 * ⌈log₂(k + 2)⌉ + 10)` — i.e.,
`O((log w + log(1/ε) + log log n) * log n)`, specializing to `O(log n * log log n)` for constant
width `w` and constant (or `1 / poly(log n)`) error `ε`. -/
theorem seedLen_brryParam_le (k w d : ℕ) :
    seedLen (brryParam k w d) k ≤
      1 + k * (8 * d + 24 * Nat.clog 2 (w + 1) + 14 * Nat.clog 2 (k + 2) + 10) := by
  set p := brryParam k w d
  have hclog_pk : Nat.clog 2 (p + k + 2) ≤ p + Nat.clog 2 (k + 2) := by
    refine (Nat.clog_le_iff_le_pow one_lt_two).2 ?_
    rw [pow_add]
    have h1 : p + k + 2 ≤ (p + 1) * (k + 2) := by nlinarith
    have h2 := Nat.mul_le_mul (Nat.lt_two_pow_self (n := p)) (Nat.le_pow_clog one_lt_two (k + 2))
    exact h1.trans h2
  have hk_mono : Nat.clog 2 (k + 1) ≤ Nat.clog 2 (k + 2) := Nat.clog_mono_right 2 (by omega)
  have hbase := seedLen_le k p
  have hlin : 2 * p + 10 + 6 * Nat.clog 2 (p + k + 2) ≤
      8 * d + 24 * Nat.clog 2 (w + 1) + 14 * Nat.clog 2 (k + 2) + 10 := by
    have hp_def : p = d + 3 * Nat.clog 2 (w + 1) + Nat.clog 2 (k + 1) := rfl
    omega
  exact hbase.trans (Nat.add_le_add_left (Nat.mul_le_mul_left k hlin) 1)

/-- Computable small-bias Cayley step map on `BitString s`, evaluating the AGHP powering
construction (`BitString.poweringWord`) over the explicit binary field multiplication table
`BinaryField.fieldTable (stepHalfBits s p)`. -/
@[expose] def cayleyStepMap (s p : ℕ) :
    BitString (2 * stepHalfBits s p) → BitString s :=
  let m := stepHalfBits s p
  fun e =>
    let x : BitString m := fun i => e ⟨i.val, by omega⟩
    let y : BitString m := fun i => e ⟨m + i.val, by omega⟩
    BitString.ofList s (BitString.poweringWord (BinaryField.fieldTable m) s
      (List.ofFn x) (List.ofFn y))

/-- Under uniform seeds, `cayleyStepMap s p` is `2 ^ (-p)`-biased. -/
theorem isSmallBias_cayleyStepMap (s p : ℕ) :
    IsSmallBias (((2 : ℝ) ^ p)⁻¹) ((PMF.uniformOfFintype _).map (cayleyStepMap s p)) := by
  let m := stepHalfBits s p
  have hm : m ≠ 0 := Nat.succ_ne_zero _
  let ePair : BitString m × BitString m ≃ BitString (2 * m) :=
    { toFun := fun pr i =>
        if h : i.val < m then pr.1 ⟨i.val, h⟩ else pr.2 ⟨i.val - m, by omega⟩
      invFun := fun e => (fun i => e ⟨i.val, by omega⟩, fun i => e ⟨m + i.val, by omega⟩)
      left_inv := fun pr => by
        ext i
        · simp [i.isLt]
        · have hlt : ¬ m + i.val < m := by omega
          simp [hlt]
      right_inv := fun e => by
        ext i
        by_cases h : i.val < m
        · simp [h]
        · have hadd : m + (i.val - m) = i.val := by omega
          simp [h, hadd] }
  let eAll : BinaryField m × BinaryField m ≃ BitString (2 * m) :=
    (Equiv.prodCongr (BinaryField.equivBits hm).toEquiv (BinaryField.equivBits hm).toEquiv).trans
      ePair
  have hpow := isSmallBias_powering (BinaryField.equivBits hm) (n := s)
  have hbound : ((s - 1 : ℕ) / Fintype.card (BinaryField m) : ℝ) ≤ ((2 : ℝ) ^ p)⁻¹ := by
    rw [BinaryField.card hm]
    have hs_le : ((s - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (s + 1) := by
      have h1 : s - 1 ≤ s + 1 := by omega
      have h2 : s + 1 ≤ 2 ^ Nat.clog 2 (s + 1) := Nat.le_pow_clog one_lt_two _
      exact_mod_cast h1.trans h2
    have hden : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ p * (2 : ℝ) ^ Nat.clog 2 (s + 1) * 2 := by
      push_cast
      simp only [m, stepHalfBits, pow_add, pow_one]
    rw [hden, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) p]
  intro S hS
  have h := hpow.mono hbound S hS
  rw [bias_uniformOfFintype_map] at h ⊢
  have he := Fintype.expect_equiv eAll
    (fun pr => chi ℝ S (powering (BinaryField.equivBits hm) s pr))
    (fun e => chi ℝ S (cayleyStepMap s p e))
    (fun pr => by
      have h1 : (fun i : Fin m => eAll pr ⟨i.val, by omega⟩) = BinaryField.equivBits hm pr.1 := by
        funext i
        simp [eAll, ePair, i.isLt]
      have h2 : (fun i : Fin m => eAll pr ⟨m + i.val, by omega⟩) =
          BinaryField.equivBits hm pr.2 := by
        funext i
        have hlt : ¬ m + i.val < m := by omega
        simp [eAll, ePair, hlt]
      have hstep : cayleyStepMap s p (eAll pr) =
          BitString.ofList s (BitString.poweringWord (BinaryField.fieldTable m) s
            (List.ofFn (BinaryField.equivBits hm pr.1))
            (List.ofFn (BinaryField.equivBits hm pr.2))) := by
        change BitString.ofList s (BitString.poweringWord (BinaryField.fieldTable m) s
          (List.ofFn fun i : Fin m => eAll pr ⟨i.val, by omega⟩)
          (List.ofFn fun i : Fin m => eAll pr ⟨m + i.val, by omega⟩)) = _
        rw [h1, h2]
      rw [hstep, poweringWord_eq hm]
      simp)
  rwa [he] at h

/-- Cayley expander mixing estimate for `cayleyStepMap s p`: the correlation of `f x` and
`g (x + cayleyStepMap s p e)` differs from `(𝔼 f) * (𝔼 g)` by at most
`2 ^ (-p) * √(𝔼 f²) * √(𝔼 g²)`. -/
private theorem abs_expect_mul_cayleyStepMap_sub_le (s p : ℕ) (f g : BitString s → ℝ) :
    |(𝔼 x : BitString s, 𝔼 e : BitString (2 * stepHalfBits s p),
        f x * g (x + cayleyStepMap s p e)) -
      (𝔼 x : BitString s, f x) * (𝔼 y : BitString s, g y)| ≤
      ((2 : ℝ) ^ p)⁻¹ * √(𝔼 x : BitString s, f x ^ 2) * √(𝔼 y : BitString s, g y ^ 2) := by
  set d := 2 ^ (2 * stepHalfBits s p)
  have : NeZero d := ⟨pow_ne_zero _ two_ne_zero⟩
  let eFin : Fin d ≃ BitString (2 * stepHalfBits s p) := (BitString.equivFin _).symm
  let gen : Fin d → BitString s := cayleyStepMap s p ∘ eFin
  let G : RotationMap (BitString s) (Fin d) := RotationMap.cubeCayley gen
  have hsb : IsSmallBias (((2 : ℝ) ^ p)⁻¹) ((PMF.uniformOfFintype (Fin d)).map gen) := by
    intro S hS
    have heq : bias ((PMF.uniformOfFintype (Fin d)).map gen) S =
        bias ((PMF.uniformOfFintype (BitString (2 * stepHalfBits s p))).map
          (cayleyStepMap s p)) S := by
      rw [bias_uniformOfFintype_map, bias_uniformOfFintype_map]
      exact Fintype.expect_equiv eFin
        (fun i => chi ℝ S (gen i)) (fun e => chi ℝ S (cayleyStepMap s p e)) fun _ => rfl
    rw [heq]
    exact isSmallBias_cayleyStepMap s p S hS
  have hlam : G.spectralExpansion ≤ ((2 : ℝ) ^ p)⁻¹ :=
    RotationMap.spectralExpansion_cubeCayley_le gen (by positivity) hsb
  have hwalk (x : BitString s) :
      (𝔼 e : BitString (2 * stepHalfBits s p), f x * g (x + cayleyStepMap s p e)) =
        f x * (G.walk ^ 1) g x := by
    rw [pow_one, RotationMap.walk_apply, Finset.mul_expect]
    exact (Fintype.expect_equiv eFin
      (fun i => f x * g (G.neighbor x i))
      (fun e => f x * g (x + cayleyStepMap s p e)) fun _ => rfl).symm
  simp_rw [hwalk]
  have hmix := G.sq_expect_mul_walk_pow_sub_le 1 f g
  rw [mul_one] at hmix
  have hvar_f_nonneg : 0 ≤ (𝔼 x : BitString s, f x ^ 2) - (𝔼 x : BitString s, f x) ^ 2 := by
    rw [← Fintype.expect_sub_expect_sq]
    exact Finset.expect_nonneg fun _ _ => sq_nonneg _
  have hvar_g_nonneg : 0 ≤ (𝔼 y : BitString s, g y ^ 2) - (𝔼 y : BitString s, g y) ^ 2 := by
    rw [← Fintype.expect_sub_expect_sq]
    exact Finset.expect_nonneg fun _ _ => sq_nonneg _
  have hvar_f_le : (𝔼 x : BitString s, f x ^ 2) - (𝔼 x : BitString s, f x) ^ 2 ≤
      𝔼 x : BitString s, f x ^ 2 := sub_le_self _ (sq_nonneg _)
  have hvar_g_le : (𝔼 y : BitString s, g y ^ 2) - (𝔼 y : BitString s, g y) ^ 2 ≤
      𝔼 y : BitString s, g y ^ 2 := sub_le_self _ (sq_nonneg _)
  have hlam_sq : G.spectralExpansion ^ 2 ≤ (((2 : ℝ) ^ p)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (RotationMap.spectralExpansion_nonneg G) hlam 2
  have hsq :
      ((𝔼 x : BitString s, f x * (G.walk ^ 1) g x) -
        (𝔼 x : BitString s, f x) * (𝔼 y : BitString s, g y)) ^ 2 ≤
      (((2 : ℝ) ^ p)⁻¹ * √(𝔼 x : BitString s, f x ^ 2) * √(𝔼 y : BitString s, g y ^ 2)) ^ 2 := by
    have hEf : 0 ≤ 𝔼 x : BitString s, f x ^ 2 := Finset.expect_nonneg fun _ _ => sq_nonneg _
    have hEg : 0 ≤ 𝔼 y : BitString s, g y ^ 2 := Finset.expect_nonneg fun _ _ => sq_nonneg _
    rw [mul_pow, mul_pow, Real.sq_sqrt hEf, Real.sq_sqrt hEg]
    refine hmix.trans ?_
    exact mul_le_mul (mul_le_mul hlam_sq hvar_f_le hvar_f_nonneg (sq_nonneg _))
      hvar_g_le hvar_g_nonneg (mul_nonneg (sq_nonneg _) hEf)
  exact abs_le_of_sq_le_sq hsq (by positivity)

/-! ### Section 2: Recursive BRRY generator definition -/

/-- Computable recursive BRRY output map at depth `j` and expansion parameter `p`, mapping
`seedLen p j` seed bits to `2 ^ j` output bits. -/
@[expose] def brryMap (p : ℕ) :
    (j : ℕ) → BitString (seedLen p j) → BitString (2 ^ j)
  | 0, z => fun _ => z ⟨0, Nat.zero_lt_one⟩
  | j + 1, z =>
    let split := (Fin.appendEquiv (seedLen p j) (2 * stepHalfBits (seedLen p j) p)).symm z
    let x := split.1
    let e := split.2
    fun i =>
      Fin.append (brryMap p j x) (brryMap p j (x + cayleyStepMap (seedLen p j) p e))
        (i.cast (by rw [pow_succ, mul_two]))

/-- **The BRRY / KNP pseudorandom generator** (`depth k`, expansion parameter `p`): computably
stretches `seedLen p k` uniform seed bits into `2 ^ k` pseudorandom bits [BRRY2014], [KNP2011]. -/
@[expose] def brryGenerator (k p : ℕ) :
    Generator (BitString (seedLen p k)) (BitString (2 ^ k)) :=
  ⟨brryMap p k⟩

@[simp] theorem brryGenerator_apply (k p : ℕ) (z : BitString (seedLen p k)) :
    brryGenerator k p z = brryMap p k z :=
  rfl

/-- Base-case specification of `brryGenerator` at depth `0`: outputs the single seed bit. -/
theorem brryGenerator_zero (p : ℕ) (z : BitString (seedLen p 0)) :
    brryGenerator 0 p z = fun _ => z ⟨0, Nat.zero_lt_one⟩ :=
  rfl

/-- Recursive specification of `brryGenerator` on a concatenated seed `Fin.append x e`. -/
theorem brryGenerator_succ (j p : ℕ) (x : BitString (seedLen p j))
    (e : BitString (2 * stepHalfBits (seedLen p j) p)) :
    brryGenerator (j + 1) p (Fin.append x e) =
      fun i =>
        Fin.append (brryGenerator j p x)
          (brryGenerator j p (x + cayleyStepMap (seedLen p j) p e))
          (i.cast (by rw [pow_succ, mul_two])) := by
  dsimp only [brryGenerator, Generator.coe_mk, brryMap]
  have hinv :
      (Fin.appendEquiv (seedLen p j) (2 * stepHalfBits (seedLen p j) p)).symm
        (Fin.append x e) = (x, e) :=
    (Fin.appendEquiv (seedLen p j) (2 * stepHalfBits (seedLen p j) p)).symm_apply_apply (x, e)
  rw [hinv]

/-! ### Section 3: Inductive error bound via pointwise backward telescoping -/

private noncomputable def genExp {w : ℕ} (p : ℕ) (δ : ℕ → Fin w → Bool → Fin w)
    (t j : ℕ) (μ q : Fin w → ℝ) : ℝ :=
  ∑ u : Fin w, μ u * 𝔼 z : BitString (seedLen p j), q (Regular.detRun δ t (brryMap p j z) u)

private noncomputable def uniExp {w : ℕ} (δ : ℕ → Fin w → Bool → Fin w)
    (t j : ℕ) (μ q : Fin w → ℝ) : ℝ :=
  ∑ u : Fin w, μ u * Regular.avgRun δ t (2 ^ j) q u

private lemma detRun_cast_append {w n m : ℕ} (δ : ℕ → Fin w → Bool → Fin w) (t : ℕ)
    (y₁ y₂ : BitString m) (h : n = m + m) (v : Fin w) :
    Regular.detRun δ t (fun i : Fin n => Fin.append y₁ y₂ (i.cast h)) v =
      Regular.detRun δ (t + m) y₂ (Regular.detRun δ t y₁ v) := by
  have heq : (List.ofFn fun i : Fin n => Fin.append y₁ y₂ (i.cast h)) =
      List.ofFn (Fin.append y₁ y₂) := by
    rw [List.ofFn_congr h]
    simp only [Fin.cast_cast, Fin.cast_eq_self]
  rw [Regular.detRun_eq_foldlIdx, heq, ← Regular.detRun_eq_foldlIdx, Regular.detRun_append]

private lemma sum_sqrt_le_sqrt_card {w : ℕ} {ν : Fin w → ℝ}
    (hν0 : ∀ v, 0 ≤ ν v) (hν1 : ∑ v : Fin w, ν v = 1) :
    ∑ v : Fin w, √(ν v) ≤ √(w : ℝ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun _ : Fin w => (1 : ℝ)) (fun v => √(ν v))
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
  have hsq : ∑ v : Fin w, √(ν v) ^ 2 = 1 := by
    rw [Finset.sum_congr rfl fun v _ => Real.sq_sqrt (hν0 v), hν1]
  rw [hsq, mul_one] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- One-step BRRY seed split: running `detRun` on `brryMap p (j + 1)` averages over the left
seed `x` and Cayley step `e`, splitting at layer `t + 2 ^ j`. -/
private theorem expect_detRun_brryMap_succ {w : ℕ} (p : ℕ) (δ : ℕ → Fin w → Bool → Fin w)
    (j t : ℕ) (q : Fin w → ℝ) (u : Fin w) :
    (𝔼 z : BitString (seedLen p (j + 1)), q (Regular.detRun δ t (brryMap p (j + 1) z) u)) =
      𝔼 x : BitString (seedLen p j), 𝔼 e : BitString (2 * stepHalfBits (seedLen p j) p),
        q (Regular.detRun δ (t + 2 ^ j)
          (brryMap p j (x + cayleyStepMap (seedLen p j) p e))
          (Regular.detRun δ t (brryMap p j x) u)) := by
  set s := seedLen p j
  set dBits := 2 * stepHalfBits s p
  let eApp : BitString s × BitString dBits ≃ BitString (seedLen p (j + 1)) :=
    Fin.appendEquiv s dBits
  rw [← Fintype.expect_equiv eApp
      (fun pr => q (Regular.detRun δ t (brryMap p (j + 1) (eApp pr)) u)) _ fun _ => rfl,
    Fintype.expect_prod_type]
  refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun e _ => ?_
  have hstep : brryMap p (j + 1) (eApp (x, e)) =
      fun i => Fin.append (brryMap p j x) (brryMap p j (x + cayleyStepMap s p e))
        (i.cast (by rw [pow_succ, mul_two])) := by
    have hinv :
        (Fin.appendEquiv (seedLen p j) (2 * stepHalfBits (seedLen p j) p)).symm
          (eApp (x, e)) = (x, e) :=
      (Fin.appendEquiv (seedLen p j) (2 * stepHalfBits (seedLen p j) p)).symm_apply_apply (x, e)
    dsimp only [brryMap]
    rw [hinv]
  rw [hstep]
  exact congrArg q (detRun_cast_append δ t (brryMap p j x)
    (brryMap p j (x + cayleyStepMap s p e)) (by rw [pow_succ, mul_two]) u)

/-- Recursive expectation split for `genExp` at depth `j + 1` into the left-half `genExp` against
`qMid = avgRun δ (t + 2 ^ j) (2 ^ j) q` plus the Cayley-step cross-correlation sum. -/
private theorem genExp_succ_decomp {w : ℕ} (p : ℕ) (δ : ℕ → Fin w → Bool → Fin w)
    (j t : ℕ) (μ q : Fin w → ℝ) :
    let s := seedLen p j
    let dBits := 2 * stepHalfBits s p
    let t' := t + 2 ^ j
    let qMid : Fin w → ℝ := Regular.avgRun δ t' (2 ^ j) q
    let f : Fin w → BitString s → ℝ := fun v x =>
      ∑ u : Fin w, μ u * (if Regular.detRun δ t (brryMap p j x) u = v then 1 else 0)
    let g : Fin w → BitString s → ℝ := fun v y =>
      q (Regular.detRun δ t' (brryMap p j y) v) - qMid v
    genExp p δ t (j + 1) μ q =
      genExp p δ t j μ qMid +
      ∑ v : Fin w, 𝔼 x : BitString s, 𝔼 e : BitString dBits,
        f v x * g v (x + cayleyStepMap s p e) := by
  intro s dBits t' qMid f g
  let ν : Fin w → ℝ := fun v => 𝔼 x : BitString s, f v x
  have hterm1 : genExp p δ t j μ qMid = ∑ v : Fin w, ν v * qMid v := by
    simp only [genExp, ν, f, Finset.expect_sum_comm, Finset.sum_mul, Finset.mul_expect]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [Finset.expect_mul]
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun x _ => ?_
    have hpoint :
        ∑ v : Fin w,
          μ u * (if Regular.detRun δ t (brryMap p j x) u = v then (1 : ℝ) else 0) * qMid v =
        μ u * qMid (Regular.detRun δ t (brryMap p j x) u) := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
    rw [hpoint]
  rw [genExp]
  simp_rw [expect_detRun_brryMap_succ]
  have hsum_in :
      (∑ u : Fin w, μ u * 𝔼 x : BitString s, 𝔼 e : BitString dBits,
          q (Regular.detRun δ t' (brryMap p j (x + cayleyStepMap s p e))
            (Regular.detRun δ t (brryMap p j x) u))) =
      ∑ v : Fin w, 𝔼 x : BitString s, 𝔼 e : BitString dBits,
          f v x * q (Regular.detRun δ t' (brryMap p j (x + cayleyStepMap s p e)) v) := by
    simp_rw [Finset.mul_expect]
    rw [← Finset.expect_sum_comm]
    simp_rw [← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun e _ => ?_
    simp only [f, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [mul_assoc, ite_mul, one_mul, zero_mul]
    rw [← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left (mem_univ _)]
  rw [hsum_in, hterm1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hconst : ν v * qMid v =
      𝔼 x : BitString s, 𝔼 e : BitString dBits, f v x * qMid v := by
    simp only [ν, Finset.expect_mul, Fintype.expect_const]
  symm
  rw [hconst, ← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun e _ => ?_
  simp only [g]
  ring

/-- Cayley-expander mixing bound summed across `w` intermediate states using pointwise `L^∞`
control on `g` and Cauchy–Schwarz on the state marginals `ν v = 𝔼 x, f v x`. -/
private theorem abs_sum_cayley_mixing_le {w : ℕ} (s p : ℕ)
    (f g : Fin w → BitString s → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf0 : ∀ v x, 0 ≤ f v x) (hf1 : ∀ v x, f v x ≤ 1)
    (hν1 : ∑ v : Fin w, 𝔼 x : BitString s, f v x = 1)
    (hg : ∀ v y, |g v y| ≤ B) :
    |∑ v : Fin w,
        ((𝔼 x : BitString s, 𝔼 e : BitString (2 * stepHalfBits s p),
            f v x * g v (x + cayleyStepMap s p e)) -
          (𝔼 x : BitString s, f v x) * (𝔼 y : BitString s, g v y))| ≤
      √(w : ℝ) * ((2 : ℝ) ^ p)⁻¹ * B := by
  let ν : Fin w → ℝ := fun v => 𝔼 x : BitString s, f v x
  have hν0 (v : Fin w) : 0 ≤ ν v := Finset.expect_nonneg fun x _ => hf0 v x
  have hsqrt_g (v : Fin w) : √(𝔼 y : BitString s, g v y ^ 2) ≤ B := by
    have hsq : 𝔼 y : BitString s, g v y ^ 2 ≤ B ^ 2 := by
      calc 𝔼 y : BitString s, g v y ^ 2
          ≤ 𝔼 _ : BitString s, B ^ 2 :=
            Finset.expect_le_expect fun y _ => by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hg v y) 2
        _ = B ^ 2 := Fintype.expect_const _
    exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq hB])
  have hsqrt_f (v : Fin w) : √(𝔼 x : BitString s, f v x ^ 2) ≤ √(ν v) := by
    refine Real.sqrt_le_sqrt (Finset.expect_le_expect fun x _ => ?_)
    have h0 := hf0 v x
    have h1 := hf1 v x
    nlinarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ v : Fin w,
          |(𝔼 x : BitString s, 𝔼 e : BitString (2 * stepHalfBits s p),
              f v x * g v (x + cayleyStepMap s p e)) -
            (𝔼 x : BitString s, f v x) * (𝔼 y : BitString s, g v y)|
      ≤ ∑ v : Fin w,
          ((2 : ℝ) ^ p)⁻¹ * √(𝔼 x : BitString s, f v x ^ 2) *
            √(𝔼 y : BitString s, g v y ^ 2) :=
        Finset.sum_le_sum fun v _ => abs_expect_mul_cayleyStepMap_sub_le s p (f v) (g v)
    _ ≤ ∑ v : Fin w, ((2 : ℝ) ^ p)⁻¹ * √(ν v) * B := by
        refine Finset.sum_le_sum fun v _ => ?_
        have h1 := hsqrt_f v
        have h2 := hsqrt_g v
        have hEf : 0 ≤ √(𝔼 x : BitString s, f v x ^ 2) := Real.sqrt_nonneg _
        have hEg : 0 ≤ √(𝔼 y : BitString s, g v y ^ 2) := Real.sqrt_nonneg _
        gcongr
    _ = (∑ v : Fin w, √(ν v)) * (((2 : ℝ) ^ p)⁻¹ * B) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => by ring
    _ ≤ √(w : ℝ) * (((2 : ℝ) ^ p)⁻¹ * B) := by
        gcongr
        exact sum_sqrt_le_sqrt_card hν0 hν1
    _ = √(w : ℝ) * ((2 : ℝ) ^ p)⁻¹ * B := by ring

/-- At depth `0`, `brryMap p 0` is the identity on 1-bit strings, so `genExp` equals `uniExp`. -/
private theorem genExp_zero_eq_uniExp {w : ℕ} (p : ℕ) (δ : ℕ → Fin w → Bool → Fin w)
    (t : ℕ) (μ q : Fin w → ℝ) :
    genExp p δ t 0 μ q = uniExp δ t 0 μ q := by
  have h0 (u : Fin w) :
      (𝔼 z : BitString (seedLen p 0), q (Regular.detRun δ t (brryMap p 0 z) u)) =
        Regular.avgRun δ t (2 ^ 0) q u := by
    have heq : (fun z : BitString 1 => q (Regular.detRun δ t (brryMap p 0 z) u)) =
        (fun z : BitString 1 => q (Regular.detRun δ t z u)) := by
      funext z
      congr 2
      funext i
      have hi : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.isLt)
      subst hi
      rfl
    change (𝔼 z : BitString 1, q (Regular.detRun δ t (brryMap p 0 z) u)) =
      Regular.avgRun δ t 1 q u
    rw [heq, Regular.expect_detRun_eq_avgRun]
  simp only [genExp, uniExp, h0]

/-- Core BRRY recursion induction: for ANY transition function `δ`, start layer `t`, depth `j`,
start probability distribution `μ`, and terminal payoff vector `q`,
`|genExp p δ t j μ q - uniExp δ t j μ q| ≤ √w * j * 2 ^ (-p) * (sliceWeight δ t (2 ^ j) q / 2)`. -/
private theorem abs_genExp_sub_uniExp_le {w : ℕ} (p : ℕ) (δ : ℕ → Fin w → Bool → Fin w) :
    ∀ (j t : ℕ) (μ q : Fin w → ℝ),
      (∀ u, 0 ≤ μ u) → (∑ u : Fin w, μ u = 1) →
      |genExp p δ t j μ q - uniExp δ t j μ q| ≤
        √(w : ℝ) * (j : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (Regular.sliceWeight δ t (2 ^ j) q / 2)
  | 0, t, μ, q, _, _ => by
    simp only [genExp_zero_eq_uniExp, sub_self, abs_zero, Nat.cast_zero, mul_zero, zero_mul,
      le_refl]
  | j + 1, t, μ, q, hμ0, hμ1 => by
    set s := seedLen p j
    set dBits := 2 * stepHalfBits s p
    set t' := t + 2 ^ j
    let qMid : Fin w → ℝ := Regular.avgRun δ t' (2 ^ j) q
    let f : Fin w → BitString s → ℝ := fun v x =>
      ∑ u : Fin w, μ u * (if Regular.detRun δ t (brryMap p j x) u = v then 1 else 0)
    let ν : Fin w → ℝ := fun v => 𝔼 x : BitString s, f v x
    let g : Fin w → BitString s → ℝ := fun v y =>
      q (Regular.detRun δ t' (brryMap p j y) v) - qMid v
    have hf0 (v : Fin w) (x : BitString s) : 0 ≤ f v x :=
      Finset.sum_nonneg fun u _ => mul_nonneg (hμ0 u) (by split_ifs <;> norm_num)
    have hf_sum (x : BitString s) : ∑ v : Fin w, f v x = 1 := by
      simp only [f]
      rw [Finset.sum_comm]
      have hinner (u : Fin w) :
          ∑ v : Fin w, μ u * (if Regular.detRun δ t (brryMap p j x) u = v then (1 : ℝ) else 0) =
            μ u := by
        rw [← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left (mem_univ _), mul_one]
      simp_rw [hinner, hμ1]
    have hf1 (v : Fin w) (x : BitString s) : f v x ≤ 1 :=
      (Finset.single_le_sum (f := fun v' => f v' x) (fun v' _ => hf0 v' x) (mem_univ v)).trans_eq
        (hf_sum x)
    have hν0 (v : Fin w) : 0 ≤ ν v := Finset.expect_nonneg fun x _ => hf0 v x
    have hν1 : ∑ v : Fin w, ν v = 1 := by
      simp only [ν]
      rw [← Finset.expect_sum_comm]
      simp_rw [hf_sum]
      exact Fintype.expect_const 1
    have hgen_split := genExp_succ_decomp p δ j t μ q
    have huni_split : uniExp δ t (j + 1) μ q = uniExp δ t j μ qMid := by
      simp only [uniExp, qMid]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by rw [pow_succ, mul_two], Regular.avgRun_add]
    have hright_eq :
        (∑ v : Fin w, ν v * 𝔼 y : BitString s, g v y) =
          genExp p δ t' j ν q - uniExp δ t' j ν q := by
      simp only [g, genExp, uniExp, qMid, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.expect_sub_distrib, Fintype.expect_const, mul_sub]
    have hdecomp :
        genExp p δ t (j + 1) μ q - uniExp δ t (j + 1) μ q =
          (genExp p δ t j μ qMid - uniExp δ t j μ qMid) +
          (genExp p δ t' j ν q - uniExp δ t' j ν q) +
          ∑ v : Fin w,
            ((𝔼 x : BitString s, 𝔼 e : BitString dBits,
                f v x * g v (x + cayleyStepMap s p e)) -
              (𝔼 x : BitString s, f v x) * (𝔼 y : BitString s, g v y)) := by
      rw [hgen_split, huni_split, ← hright_eq]
      simp only [ν, Finset.sum_sub_distrib]
      ring
    have hT1 := abs_genExp_sub_uniExp_le p δ j t μ qMid hμ0 hμ1
    have hT2 := abs_genExp_sub_uniExp_le p δ j t' ν q hν0 hν1
    set WR := Regular.sliceWeight δ t' (2 ^ j) q
    have hWR_nonneg : 0 ≤ WR := Regular.sliceWeight_nonneg _ _ _ _
    have hT3 := abs_sum_cayley_mixing_le s p f g (WR / 2) (by positivity) hf0 hf1 hν1
      fun v y => Regular.abs_detRun_sub_avgRun_le δ (2 ^ j) t' (brryMap p j y) q v
    have hW_add :
        Regular.sliceWeight δ t (2 ^ (j + 1)) q =
          Regular.sliceWeight δ t (2 ^ j) qMid + WR := by
      rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by rw [pow_succ, mul_two], Regular.sliceWeight_add]
    have hWR_le : WR ≤ Regular.sliceWeight δ t (2 ^ (j + 1)) q := by
      linarith [Regular.sliceWeight_nonneg δ t (2 ^ j) qMid]
    have hT3' : √(w : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (WR / 2) ≤
        √(w : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (Regular.sliceWeight δ t (2 ^ (j + 1)) q / 2) := by
      gcongr
    have htri :
        |genExp p δ t (j + 1) μ q - uniExp δ t (j + 1) μ q| ≤
          |genExp p δ t j μ qMid - uniExp δ t j μ qMid| +
          |genExp p δ t' j ν q - uniExp δ t' j ν q| +
          |∑ v : Fin w,
              ((𝔼 x : BitString s, 𝔼 e : BitString dBits,
                  f v x * g v (x + cayleyStepMap s p e)) -
                (𝔼 x : BitString s, f v x) * (𝔼 y : BitString s, g v y))| := by
      rw [hdecomp]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hsum12 :
        √(w : ℝ) * (j : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (Regular.sliceWeight δ t (2 ^ j) qMid / 2) +
        √(w : ℝ) * (j : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (WR / 2) =
        √(w : ℝ) * (j : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (Regular.sliceWeight δ t (2 ^ (j + 1)) q / 2) := by
      rw [hW_add]
      ring
    rw [Nat.cast_succ]
    nlinarith

/-! ### Section 4: Headline BRRY & KNP PRG theorems -/

/-- **Weight-parametric BRRY error bound**: for ANY width-`w` read-once branching program `P` on
`2 ^ k` bits, `brryGenerator k p` fools `P` with error at most
`√w * k * 2 ^ (-p) * (totalWeight P / 2)`. -/
theorem abs_dens_eval_brryGenerator_sub_le_weight {k p w : ℕ}
    (P : ReadOnceProgram (2 ^ k) (Fin w) Bool) :
    |(dens {z : BitString (seedLen p k) | P.eval (brryGenerator k p z) = true} : ℝ) -
      dens {y : BitString (2 ^ k) | P.eval y = true}| ≤
      √(w : ℝ) * (k : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (Regular.totalWeight P / 2) := by
  let μ : Fin w → ℝ := fun u => if u = P.start then 1 else 0
  let q : Fin w → ℝ := fun s => if P.accept s then 1 else 0
  have hμ0 (u : Fin w) : 0 ≤ μ u := by dsimp [μ]; split_ifs <;> norm_num
  have hμ1 : ∑ u : Fin w, μ u = 1 := by simp [μ]
  have hgen : genExp p P.stepAt 0 k μ q =
      (dens {z : BitString (seedLen p k) | P.eval (brryGenerator k p z) = true} : ℝ) := by
    simp only [genExp, μ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte,
      q, brryGenerator, Regular.detRun_stepAt_eq_finalState]
    exact Fintype.expect_boole (𝕜 := ℝ)
      (fun z : BitString (seedLen p k) => P.eval (brryMap p k z) = true)
  have huni : uniExp P.stepAt 0 k μ q =
      (dens {y : BitString (2 ^ k) | P.eval y = true} : ℝ) := by
    simp only [uniExp, μ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte,
      q]
    have hval := Regular.valAt_zero_start P
    simp only [Regular.valAt, Nat.sub_zero] at hval
    exact hval
  rw [← hgen, ← huni]
  exact abs_genExp_sub_uniExp_le p P.stepAt k 0 μ q hμ0 hμ1

/-- **Distributional BRRY (2014) error bound** on the computable generator `brryGenerator`
(distributional scope only; makes no claim about uniform logspace or `MultiTapeTM` evaluation
complexity): for every regular read-once branching program `P` of width `w` on `2 ^ k`
bits, `brryGenerator k p` fools `P` with error at most `√w * w² * k / (4 * 2 ^ p)`. -/
theorem abs_dens_eval_brryGenerator_sub_le {k p w : ℕ}
    {P : ReadOnceProgram (2 ^ k) (Fin w) Bool} (hreg : P.IsRegular) :
    |(dens {z : BitString (seedLen p k) | P.eval (brryGenerator k p z) = true} : ℝ) -
      dens {y : BitString (2 ^ k) | P.eval y = true}| ≤
      √(w : ℝ) * (w : ℝ) ^ 2 * (k : ℝ) / (4 * (2 : ℝ) ^ p) := by
  refine (abs_dens_eval_brryGenerator_sub_le_weight P).trans ?_
  have hwt := Regular.totalWeight_le_half_sq hreg
  calc √(w : ℝ) * (k : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (Regular.totalWeight P / 2)
      ≤ √(w : ℝ) * (k : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (((w : ℝ) ^ 2 / 2) / 2) := by gcongr
    _ = √(w : ℝ) * (w : ℝ) ^ 2 * (k : ℝ) / (4 * (2 : ℝ) ^ p) := by ring

/-- Distributional PRG security bound for the computable generator `brryGenerator k p` against
width-`w` regular read-once branching programs (distributional scope only; makes no claim about
uniform logspace or `MultiTapeTM` evaluation complexity). -/
theorem secure_brryGenerator_regular (k p w : ℕ) :
    (brryGenerator k p).Secure (IsRegularReadOnceTest w)
      (NNReal.sqrt w * w ^ 2 * k / (4 * 2 ^ p)) := by
  rintro _ ⟨P, hreg, rfl⟩
  rw [Generator.advantage, Generator.toReal_realExperiment_pure,
    Generator.toReal_idealExperiment_pure]
  have h := abs_dens_eval_brryGenerator_sub_le (k := k) (p := p) hreg
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast, Real.coe_sqrt]
  exact_mod_cast h

/-- **Distributional BRRY (2014) parameterized security bound** on the computable generator
`brryGenerator` (distributional scope only; makes no claim about uniform logspace or `MultiTapeTM`
evaluation complexity): at expansion parameter `brryParam k w d`,
`brryGenerator` is `(2 ^ d)⁻¹`-secure against all width-`w` regular read-once branching programs
on `2 ^ k` bits, with seed length
`O((log w + d + log k) * k) = O((log w + log(1/ε) + log log n) * log n)`
(`seedLen_brryParam_le`). -/
theorem secure_brryGenerator_regular_of_brryParam (k w d : ℕ) :
    (brryGenerator k (brryParam k w d)).Secure (IsRegularReadOnceTest w) ((2 ^ d)⁻¹) := by
  refine fun A hA => (secure_brryGenerator_regular k (brryParam k w d) w A hA).trans ?_
  have hreal :
      √(w : ℝ) * (w : ℝ) ^ 2 * (k : ℝ) / (4 * (2 : ℝ) ^ brryParam k w d) ≤
        ((2 : ℝ) ^ d)⁻¹ := by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · have hsqrt_le : √(w : ℝ) ≤ (w : ℝ) :=
        (Real.sqrt_le_sqrt
          (by cast_nlinarith [Nat.pos_of_ne_zero hw] : (w : ℝ) ≤ (w : ℝ) ^ 2)).trans
          (by rw [Real.sqrt_sq (by positivity)])
      have h1 : √(w : ℝ) * (w : ℝ) ^ 2 ≤ (w : ℝ) ^ 3 :=
        (mul_le_mul_of_nonneg_right hsqrt_le (sq_nonneg _)).trans_eq (by ring)
      have hw_pow : (w : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (w + 1) := by
        exact_mod_cast (Nat.le_succ w).trans (Nat.le_pow_clog one_lt_two (w + 1))
      have hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (k + 1) := by
        exact_mod_cast (Nat.le_succ k).trans (Nat.le_pow_clog one_lt_two (k + 1))
      have hnum : √(w : ℝ) * (w : ℝ) ^ 2 * (k : ℝ) ≤
          (2 : ℝ) ^ (3 * Nat.clog 2 (w + 1)) * (2 : ℝ) ^ Nat.clog 2 (k + 1) := by
        have h2 : (w : ℝ) ^ 3 ≤ ((2 : ℝ) ^ Nat.clog 2 (w + 1)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hw_pow 3
        have h3 : ((2 : ℝ) ^ Nat.clog 2 (w + 1)) ^ 3 = (2 : ℝ) ^ (3 * Nat.clog 2 (w + 1)) := by
          rw [← pow_mul, mul_comm]
        calc √(w : ℝ) * (w : ℝ) ^ 2 * (k : ℝ)
            ≤ (w : ℝ) ^ 3 * (k : ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ (2 : ℝ) ^ (3 * Nat.clog 2 (w + 1)) * (2 : ℝ) ^ Nat.clog 2 (k + 1) := by
              rw [← h3]
              exact mul_le_mul h2 hk_pow (by positivity) (by positivity)
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hden : (2 : ℝ) ^ brryParam k w d =
          (2 : ℝ) ^ d * (2 : ℝ) ^ (3 * Nat.clog 2 (w + 1)) * (2 : ℝ) ^ Nat.clog 2 (k + 1) := by
        simp only [brryParam, pow_add]
      rw [hden]
      have hmul := mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d)
      have hpos :
          (0 : ℝ) ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ (3 * Nat.clog 2 (w + 1)) *
            (2 : ℝ) ^ Nat.clog 2 (k + 1) := by positivity
      linarith
  have hnn : (NNReal.sqrt w * w ^ 2 * k / (4 * 2 ^ brryParam k w d) : ℝ≥0) ≤ (2 ^ d)⁻¹ := by
    rw [← NNReal.coe_le_coe]
    simpa only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat,
      NNReal.coe_natCast, Real.coe_sqrt, NNReal.coe_inv] using hreal
  exact_mod_cast hnn

/-- **Distributional KNP (2011) permutation ROBP specialization** on the computable generator
`brryGenerator` (distributional scope only; makes no claim about uniform logspace or `MultiTapeTM`
evaluation complexity) [KNP2011]: `brryGenerator k (brryParam k w d)`
is `(2 ^ d)⁻¹`-secure against all width-`w` permutation read-once branching programs on `2 ^ k`
bits (including read-once `S_5` permutation programs at `w = 5`, the read-once specialization of
width-5 permutation programs), with seed length `O((log w + d + log k) * k)`. -/
theorem secure_brryGenerator_permutation_of_brryParam (k w d : ℕ) :
    (brryGenerator k (brryParam k w d)).Secure (IsPermReadOnceTest w) ((2 ^ d)⁻¹) :=
  fun _ hA => secure_brryGenerator_regular_of_brryParam k w d _ hA.isRegularReadOnceTest

end BRRY

end Cslib.Crypto.PRG
