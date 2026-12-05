/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.CTRMode
public import CslibFrontier.Crypto.Computational.Encryption.CTRMode.Uniform
public import CslibFrontier.Crypto.Computational.Encryption.SymmetricCPA
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Concrete
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Languages.Probabilistic.QueryCount

/-!
# Concrete security bounds for Counter (CTR) mode

This module establishes concrete finite security bounds and caller-parameterized `PRFWithin`
transfers for Counter (CTR) mode over pseudorandom functions ([BonehShoup2023], Attack Game 4.2,
Definition 4.2, and Theorem 5.3; [KatzLindell2020], Theorem 3.33), reusing
`CslibFrontier/Crypto/Computational/Encryption/CTRMode.lean`,
`CslibFrontier/Crypto/Computational/Encryption/CTRMode/Uniform.lean`, and
`CslibFrontier/Crypto/Computational/PseudorandomFunction/Concrete.lean`.

## Model scope and resource accounting

1. **Fixed-width block-mode CTR (`CslibFrontier/Crypto/Computational/Encryption/CTRMode.lean`):**
   Reusing `ctrCpaGame` and `advantage_ctrCpaGame_randomFunction_le`, proves unconditional
   information-theoretic `Game.IndistinguishableWithin` bounds against uniform random functions
   with explicit birthday term `2 * (K ^ 2 / 2 ^ n)`.
2. **Word-level CTR (`CslibFrontier/Crypto/Computational/Encryption/CTRMode/Uniform.lean`):** Given
   `Game.WithinTimeAndQueries Encoding.encBool` at `(t, q)` for the target CPA adversary,
   `ComputesOracleInTimeOn.queriesSatisfy_length_le` bounds every CPA query payload length by `t`,
   removing the external `L ≤ 2 ^ n` hypothesis from `advantage_ctrWordCPAGame_le`
   (`2 * (q * t) ^ 2 / 2 ^ n`) and giving an honest concrete inequality against the constructed
   reducer `ctrToPrfDistinguisher`'s actual PRF advantages. Because `ctrToPrfDistinguisher` wraps
   the private handler in `CslibFrontier/Crypto/Computational/Encryption/IVStream/Reduction.lean`
   (which provides only asymptotic `IsOraclePPT` realization) and per-parameter
   `WithinTimeAndQueries` without finite-control size permits finite-table PRF distinguishers with
   constant positive gap, this module states concrete PRF transfers only over a caller-supplied
   `(Within, mapRes)` preserving `ctrToPrfDistinguisher`; uniform `SymmetricINDCPAOn` is already
   proved directly in `CslibFrontier/Crypto/Computational/Encryption/CTRMode/Uniform.lean`
   (`PseudorandomFunction.indcpa_ctrWordEncrypt`).

## Main results

* `Cslib.Crypto.ctrCpaGame_randomFunction_indistinguishableWithin` and
  `Cslib.Crypto.ctrCpaGame_ctrModCounter_randomFunction_indistinguishableWithin`: concrete `(K, ε)`
  information-theoretic `Game.IndistinguishableWithin` bounds for block-mode `ctrCpaGame` over
  uniform random functions.
* `Cslib.Crypto.ctrWordCPAGame_advantage_le_of_queriesSatisfy` and
  `Cslib.Crypto.ctrWordCPAGame_advantage_le_of_withinTimeAndQueries`: concrete `(q, L)` and
  `(t, q)` reduction inequalities bounding word-level CTR advantage by the constructed PRF reducers'
  actual advantages plus the birthday collision term.
* `Cslib.Crypto.PRFWithin.ctrWordCPAGame_indistinguishableWithin_of_reduction_le`: concrete
  transfer against any caller-supplied `PRFWithin` instance preserving `ctrToPrfDistinguisher`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Chapter 4 (Attack Game 4.2 and Definition 4.2, pp. 132–133) and Section 5.4.2 (Theorem 5.3,
  p. 191).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 3.6.3 (Theorem 3.33, p. 93).
-/

public section

namespace Cslib.Crypto

open Cslib.Probability
open scoped NNReal

/-!
### Section 1: Information-Theoretic `(K, ε)` Bounds for Block-Mode CTR

Block-mode CTR bounds from `CslibFrontier/Crypto/Computational/Encryption/CTRMode.lean`.
-/

/-- Information-theoretic concrete `Game.IndistinguishableWithin` bound `2 * (K ^ 2 / 2 ^ n)` for
block-mode CTR instantiated with a uniform random function. -/
theorem ctrCpaGame_randomFunction_indistinguishableWithin {n ℓ : ℕ}
    (counter : BitString n → ℕ → BitString n)
    (hintra : ∀ iv i j, i < ℓ → j < ℓ → i ≠ j → counter iv i ≠ counter iv j)
    (hiv : ∀ i < ℓ, Function.Injective fun iv => counter iv i) :
    Game.IndistinguishableWithin
      (fun adversary _ => ctrCpaGame counter (fun f => f) ℓ false adversary)
      (fun adversary _ => ctrCpaGame counter (fun f => f) ℓ true adversary)
      (fun _ K adversary => OracleComp.IsCostBounded (blockModeCost ℓ) adversary K)
      (fun _ K => 2 * ((K : NNReal) ^ 2 / 2 ^ n)) := by
  intro _ K adversary hcost
  refine NNReal.coe_le_coe.mp ?_
  have hrhs : ((2 * ((K : NNReal) ^ 2 / 2 ^ n) : NNReal) : ℝ) = 2 * ((K : ℝ) ^ 2 / 2 ^ n) := by
    push_cast
    rfl
  rw [hrhs]
  exact advantage_ctrCpaGame_randomFunction_le counter ℓ hcost hintra hiv

/-- Information-theoretic concrete `Game.IndistinguishableWithin` bound `2 * (K ^ 2 / 2 ^ n)` for
`ctrModCounter` instantiated with a uniform random function when `ℓ ≤ 2 ^ n`. -/
theorem ctrCpaGame_ctrModCounter_randomFunction_indistinguishableWithin {n ℓ : ℕ} (hℓ : ℓ ≤ 2 ^ n) :
    Game.IndistinguishableWithin
      (fun adversary _ => ctrCpaGame (@ctrModCounter n) (fun f => f) ℓ false adversary)
      (fun adversary _ => ctrCpaGame (@ctrModCounter n) (fun f => f) ℓ true adversary)
      (fun _ K adversary => OracleComp.IsCostBounded (blockModeCost ℓ) adversary K)
      (fun _ K => 2 * ((K : NNReal) ^ 2 / 2 ^ n)) :=
  ctrCpaGame_randomFunction_indistinguishableWithin ctrModCounter
    (ctrModCounter_injOn hℓ) (fun i _ => ctrModCounter_injective_left i)

/-!
### Section 2: Concrete `(q, L)` and `(t, q)` Bounds for Word-Level CTR

Word-level CTR bounds from `CslibFrontier/Crypto/Computational/Encryption/CTRMode/Uniform.lean`.
-/

private theorem two_mul_sq_div_two_pow_ge_one {n q L : ℕ} (hq : 1 ≤ q) (hL : 2 ^ n < L) :
    (1 : ℝ) ≤ 2 * ((q : ℝ) * L) ^ 2 / 2 ^ n := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hLR : (2 : ℝ) ^ n ≤ L := by exact_mod_cast hL.le
  have hprod : (2 : ℝ) ^ n ≤ (q : ℝ) * L := by
    calc
      (2 : ℝ) ^ n = 1 * (2 : ℝ) ^ n := (one_mul _).symm
      _ ≤ (q : ℝ) * L := mul_le_mul hqR hLR (by positivity) (by positivity)
  have hsq : (2 : ℝ) ^ n * (2 : ℝ) ^ n ≤ ((q : ℝ) * L) ^ 2 := by
    simpa [sq] using mul_le_mul hprod hprod (by positivity) (by positivity)
  have hdiv : (2 : ℝ) ^ n ≤ ((q : ℝ) * L) ^ 2 / 2 ^ n :=
    (le_div_iff₀ hpow_pos).mpr hsq
  calc
    (1 : ℝ) ≤ 2 * (2 : ℝ) ^ n := by linarith
    _ ≤ 2 * (((q : ℝ) * L) ^ 2 / 2 ^ n) := by gcongr
    _ = 2 * ((q : ℝ) * L) ^ 2 / 2 ^ n := by ring

/-- Concrete `(q, L)` reduction bound for word-level CTR (`ctrWordEncrypt`) without an external
`L ≤ 2 ^ n` restriction: either `q = 0` (making zero oracle calls, proved via
`OracleComp.IsCostBounded.of_le`), `L ≤ 2 ^ n` (using `advantage_ctrWordCPAGame_le`), or
`2 ^ n < L` with `1 ≤ q` (where the birthday term exceeds `1`, already bounding
`Game.advantage ≤ 1`). -/
theorem ctrWordCPAGame_advantage_le_of_queriesSatisfy
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : OracleDistinguisher) {n q L : ℕ}
    (hq : ProbOracleComp.IsQueryBounded (adversary n []) q)
    (hL : ProbOracleComp.QueriesSatisfy (fun request => request.2.length ≤ L) (adversary n [])) :
    Game.advantage
      (symmetricCPAGameOn blockPairValid BitString.sampleList (ctrWordEncrypt family)
          adversary false n).eval
      (symmetricCPAGameOn blockPairValid BitString.sampleList (ctrWordEncrypt family)
          adversary true n).eval ≤
      Game.advantage
        (prfRealGame id family (ctrToPrfDistinguisher adversary false) n).eval
        (prfIdealGame id id (ctrToPrfDistinguisher adversary false) n).eval +
      Game.advantage
        (prfRealGame id family (ctrToPrfDistinguisher adversary true) n).eval
        (prfIdealGame id id (ctrToPrfDistinguisher adversary true) n).eval +
      2 * ((q : NNReal) * L) ^ 2 / 2 ^ n := by
  refine NNReal.coe_le_coe.mp ?_
  have hrhs :
      ((Game.advantage
            (prfRealGame id family (ctrToPrfDistinguisher adversary false) n).eval
            (prfIdealGame id id (ctrToPrfDistinguisher adversary false) n).eval +
          Game.advantage
            (prfRealGame id family (ctrToPrfDistinguisher adversary true) n).eval
            (prfIdealGame id id (ctrToPrfDistinguisher adversary true) n).eval +
          2 * ((q : NNReal) * L) ^ 2 / 2 ^ n : NNReal) : ℝ) =
        (Game.advantage
            (prfRealGame id family (ctrToPrfDistinguisher adversary false) n).eval
            (prfIdealGame id id (ctrToPrfDistinguisher adversary false) n).eval : ℝ) +
          (Game.advantage
            (prfRealGame id family (ctrToPrfDistinguisher adversary true) n).eval
            (prfIdealGame id id (ctrToPrfDistinguisher adversary true) n).eval : ℝ) +
          2 * ((q : ℝ) * L) ^ 2 / 2 ^ n := by
    push_cast
    rfl
  rw [hrhs]
  by_cases hq0 : q = 0
  · subst hq0
    have hL0 : ProbOracleComp.QueriesSatisfy (fun request => request.2.length ≤ 0)
        (adversary n []) := by
      classical
      exact OracleComp.IsCostBounded.of_le hq fun q => match q with
        | Sum.inl _ => by
          rw [Sum.elim_inl, Sum.elim_inl, ite_eq_left trivial]
        | Sum.inr req => by
          rw [Sum.elim_inr, Sum.elim_inr]
          by_cases h : req.2.length ≤ 0
          · rw [ite_eq_left h]
            exact Nat.zero_le 1
          · rw [ite_eq_right h]
    have hbound := advantage_ctrWordCPAGame_le hlen adversary hq hL0 (Nat.zero_le (2 ^ n))
    simpa using hbound
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
    by_cases hLn : L ≤ 2 ^ n
    · exact advantage_ctrWordCPAGame_le hlen adversary hq hL hLn
    · have hgt : 2 ^ n < L := Nat.lt_of_not_le hLn
      have hcoll : (1 : ℝ) ≤ 2 * ((q : ℝ) * L) ^ 2 / 2 ^ n :=
        two_mul_sq_div_two_pow_ge_one hq1 hgt
      have hadv1 :
          (Game.advantage
            (symmetricCPAGameOn blockPairValid BitString.sampleList (ctrWordEncrypt family)
                adversary false n).eval
            (symmetricCPAGameOn blockPairValid BitString.sampleList (ctrWordEncrypt family)
                adversary true n).eval : ℝ) ≤ 1 := by
        exact_mod_cast Game.advantage_le_one _ _
      have hprf0 : (0 : ℝ) ≤
          Game.advantage
            (prfRealGame id family (ctrToPrfDistinguisher adversary false) n).eval
            (prfIdealGame id id (ctrToPrfDistinguisher adversary false) n).eval :=
        NNReal.coe_nonneg _
      have hprf1 : (0 : ℝ) ≤
          Game.advantage
            (prfRealGame id family (ctrToPrfDistinguisher adversary true) n).eval
            (prfIdealGame id id (ctrToPrfDistinguisher adversary true) n).eval :=
        NNReal.coe_nonneg _
      linarith

/-- Concrete `(t, q)` reduction inequality for word-level CTR (`ctrWordEncrypt`) when the target CPA
adversary satisfies `Game.WithinTimeAndQueries Encoding.encBool`: running time `t` bounds every
query payload length via `ComputesOracleInTimeOn.queriesSatisfy_length_le`, yielding advantage
at most the constructed PRF reducers' advantages plus birthday collision error
`2 * (q * t) ^ 2 / 2 ^ n`. -/
theorem ctrWordCPAGame_advantage_le_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : OracleDistinguisher) {n t q : ℕ}
    (hwithin : Game.WithinTimeAndQueries Encoding.encBool n (t, q) adversary) :
    Game.advantage
      (symmetricCPAGameOn blockPairValid BitString.sampleList (ctrWordEncrypt family)
          adversary false n).eval
      (symmetricCPAGameOn blockPairValid BitString.sampleList (ctrWordEncrypt family)
          adversary true n).eval ≤
      Game.advantage
        (prfRealGame id family (ctrToPrfDistinguisher adversary false) n).eval
        (prfIdealGame id id (ctrToPrfDistinguisher adversary false) n).eval +
      Game.advantage
        (prfRealGame id family (ctrToPrfDistinguisher adversary true) n).eval
        (prfIdealGame id id (ctrToPrfDistinguisher adversary true) n).eval +
      2 * ((q : NNReal) * t) ^ 2 / 2 ^ n := by
  obtain ⟨T, hTn, hcomp⟩ := Game.withinOracleTime_iff.mp hwithin.1
  have hqlen : ProbOracleComp.QueriesSatisfy (fun request => request.2.length ≤ t)
      (adversary n []) := by
    have hT := hcomp.queriesSatisfy_length_le (n, ([] : List Bool))
    refine hT.mono fun request hreq => ?_
    change request.2.length ≤ T n ([] : List Bool).length at hreq
    exact hreq.trans (by simpa using hTn)
  exact ctrWordCPAGame_advantage_le_of_queriesSatisfy hlen adversary hwithin.2 hqlen

/-- Step / helper: concrete `Game.IndistinguishableWithin` transfer for word-level CTR
(`ctrWordEncrypt`) against any caller-supplied `PRFWithin` instance over `(Within, mapRes)`
preserving `ctrToPrfDistinguisher`, given explicit query count `q` and payload length cap `L`. -/
theorem PRFWithin.ctrWordCPAGame_indistinguishableWithin_of_reduction_le
    {PRFResource CPAResource : Type*}
    {family : List Bool → List Bool → List Bool}
    {Within : ℕ → PRFResource → OracleDistinguisher → Prop}
    {CPAWithin : ℕ → CPAResource → OracleDistinguisher → Prop}
    (mapRes : ℕ → CPAResource → PRFResource)
    (q L : ℕ → CPAResource → ℕ)
    {ε_prf : ℕ → PRFResource → NNReal}
    (hprf : PRFWithin id id family Within ε_prf)
    (hq : ∀ n r adversary, CPAWithin n r adversary →
      ProbOracleComp.IsQueryBounded (adversary n []) (q n r))
    (hL : ∀ n r adversary, CPAWithin n r adversary →
      ProbOracleComp.QueriesSatisfy (fun request => request.2.length ≤ L n r) (adversary n []))
    (hwithin : ∀ n r adversary (b : Bool), CPAWithin n r adversary →
      Within n (mapRes n r) (ctrToPrfDistinguisher adversary b)) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        (symmetricCPAGameOn blockPairValid BitString.sampleList (ctrWordEncrypt family)
          adversary false n).eval)
      (fun adversary n =>
        (symmetricCPAGameOn blockPairValid BitString.sampleList (ctrWordEncrypt family)
          adversary true n).eval)
      CPAWithin
      (fun n r =>
        2 * ε_prf n (mapRes n r) + 2 * ((q n r : NNReal) * (L n r : NNReal)) ^ 2 / 2 ^ n) := by
  intro n r adversary hA
  have hbase := ctrWordCPAGame_advantage_le_of_queriesSatisfy hprf.length_eq adversary
    (hq n r adversary hA) (hL n r adversary hA)
  have hprf' : ∀ b : Bool,
      Game.advantage
        (prfRealGame id family (ctrToPrfDistinguisher adversary b) n).eval
        (prfIdealGame id id (ctrToPrfDistinguisher adversary b) n).eval ≤
        ε_prf n (mapRes n r) :=
    fun b => hprf.secure n (mapRes n r) (ctrToPrfDistinguisher adversary b)
      (hwithin n r adversary b hA)
  refine le_trans hbase ?_
  refine (add_le_add (add_le_add (hprf' false) (hprf' true)) le_rfl).trans_eq ?_
  dsimp only
  ring

end Cslib.Crypto
