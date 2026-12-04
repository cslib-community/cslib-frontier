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
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Concrete `(t, q, ε)` security of Counter (CTR) mode

This file establishes concrete security bounds and concrete-to-asymptotic recovery for Counter
(CTR) mode over pseudorandom functions ([BonehShoup2023], Attack Game 4.2, Definition 4.2, and
Theorem 5.3; [KatzLindell2020], Theorem 3.33), reusing `CTRMode.lean` and `CTRMode/Uniform.lean`
without modification.

Because `CTRMode.lean` and `CTRMode/Uniform.lean` expose two complementary formalizations of CTR
mode, this module provides concrete bounds at both levels:
1. **Concrete PRF assumption (`Cslib.Crypto.PRFWithin`):** Replaces asymptotic `IsOraclePPT`
   security in `PseudorandomFunctionOver` with `Game.IndistinguishableWithin`, recovering
   `PseudorandomFunctionOver` and `PseudorandomFunction` via
   `Game.IndistinguishableWithin.indistinguishable` and
   `Game.Indistinguishable.of_timeAndQueryBounded`
   for `Game.WithinTimeAndQueries Encoding.encBool`.
2. **Fixed-width block-mode CTR (`CTRMode.lean`):** Reusing `ctrCpaGame`, `ctrReduction`, and
   `isQueryBounded_ctrReduction`, proves unconditional `Game.IndistinguishableWithin` reductions to
   query-bounded finite-type PRF security (`Game.WithinQueries`) and uniform random functions, with
   explicit birthday term `2 * (K ^ 2 / 2 ^ n)`.
3. **Word-level CTR (`CTRMode/Uniform.lean`):** Given `Game.WithinTimeAndQueries Encoding.encBool`
   at `(t, q)`, `ComputesOracleInTimeOn.queriesSatisfy_length_le` bounds every CPA query payload
   length by `t`, removing the external `L ≤ 2 ^ n` hypothesis from `advantage_ctrWordCPAGame_le`
   (`2 * (q * t) ^ 2 / 2 ^ n`). Because `ctrToPrfDistinguisher` relies on the private handler and
   asymptotic `IsOraclePPT` simulation theorem `isOraclePPT_ctrToPrfDistinguisher` in
   `IVStream/Reduction.lean`, the reduction's own PRF advantage is connected to `PRFWithin` via
   existential polynomially bounded `(T_prf, Q_prf)` schedules, while recovering full asymptotic
   `SymmetricINDCPAOn` for `ctrWordEncrypt`.

## Main definitions

* `Cslib.Crypto.PRFWithin`: concrete `(Within, ε)` pseudorandom function assumption matching
  `PseudorandomFunctionOver` ([BonehShoup2023], Attack Game 4.2 and Definition 4.2, pp. 132–133).

## Main results

* `Cslib.Crypto.PRFWithin.pseudorandomFunctionOver`,
  `Cslib.Crypto.PRFWithin.pseudorandomFunctionOver_of_timeAndQueryBounded`,
  `Cslib.Crypto.PRFWithin.pseudorandomFunction_of_timeAndQueryBounded`: concrete-to-asymptotic
  recovery of `PseudorandomFunctionOver` and `PseudorandomFunction`.
* `Cslib.Crypto.ctrCpaGame_indistinguishableWithin`,
  `Cslib.Crypto.ctrCpaGame_ctrModCounter_indistinguishableWithin`,
  `Cslib.Crypto.ctrCpaGame_randomFunction_indistinguishableWithin`,
  `Cslib.Crypto.ctrCpaGame_ctrModCounter_randomFunction_indistinguishableWithin`: concrete `(K, ε)`
  `Game.IndistinguishableWithin` bounds for block-mode `ctrCpaGame`.
* `Cslib.Crypto.ctrWordCPAGame_advantage_le_of_withinTimeAndQueries`: concrete `(t, q)` reduction
  bound `2 * (q * t) ^ 2 / 2 ^ n` for `ctrWordEncrypt` under `Game.WithinTimeAndQueries`.
* `Cslib.Crypto.PRFWithin.ctrWordCPAGame_advantage_le_of_isOraclePPT`: word-level concrete `(t, q)`
  bound combined with `PRFWithin` over `Game.WithinTimeAndQueries` for `IsOraclePPT` adversaries.
* `Cslib.Crypto.PRFWithin.indcpa_ctrWordEncrypt`,
  `Cslib.Crypto.PRFWithin.indcpa_ctrWordEncrypt_of_timeAndQueryBounded`: concrete-to-asymptotic
  recovery of `SymmetricINDCPAOn` for `ctrWordEncrypt`.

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

/-! ### Section 1: Concrete PRF Assumption and Asymptotic Recovery -/

/-- Concrete PRF security over input length `inLen` and output length `outLen` against
adversaries satisfying `Within n r`, with distinguishing advantage bounded by `ε n r`
([BonehShoup2023], Attack Game 4.2 and Definition 4.2, pp. 132–133).

Matches `PseudorandomFunctionOver` while replacing the asymptotic `Game.Indistinguishable`
condition with `Game.IndistinguishableWithin` over `Within` and `ε`. Like
`PseudorandomFunctionOver`, `polyTime` evaluates `family` asymptotically in polynomial time,
while `Within` and `ε` capture concrete adversary resource bounds. -/
structure PRFWithin {Resource : Type*} (inLen outLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (Within : ℕ → Resource → OracleDistinguisher → Prop)
    (ε : ℕ → Resource → NNReal) : Prop where
  /-- Deterministic polynomial-time evaluation of the PRF family. -/
  polyTime :
    Turing.MultiTapeTM.ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits
  /-- Output-length preservation for valid input lengths. -/
  length_eq : ∀ key query, query.length = inLen key.length →
    (family key query).length = outLen key.length
  /-- Concrete PRF distinguishing advantage bound against adversaries in `Within`. -/
  secure :
    Game.IndistinguishableWithin
      (fun adversary n => (prfRealGame inLen family adversary n).eval)
      (fun adversary n => (prfIdealGame inLen outLen adversary n).eval)
      Within ε

/-- Concrete PRF security against any polynomial resource class with negligible advantage `ε`
recovers asymptotic `PseudorandomFunctionOver`. -/
theorem PRFWithin.pseudorandomFunctionOver {Resource : Type*} {inLen outLen : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool}
    {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → NNReal}
    (h : PRFWithin inLen outLen family Within ε)
    (PolyResource : (ℕ → Resource) → Prop)
    (hpoly : ∀ adversary, IsOraclePPT Encoding.encBool adversary →
      ∃ r, PolyResource r ∧ ∀ n, Within n (r n) adversary)
    (hneg : ∀ r, PolyResource r → Negligible fun n => ε n (r n)) :
    PseudorandomFunctionOver inLen outLen family :=
  ⟨h.polyTime, h.length_eq,
    Game.IndistinguishableWithin.indistinguishable PolyResource h.secure hpoly hneg⟩

/-- Concrete `(t, q, ε)` PRF security under `Game.WithinTimeAndQueries Encoding.encBool` with
negligible `ε n (T n, Q n)` for all polynomially bounded `(T, Q)` recovers asymptotic
`PseudorandomFunctionOver`. -/
theorem PRFWithin.pseudorandomFunctionOver_of_timeAndQueryBounded {inLen outLen : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool}
    {ε : ℕ → ℕ × ℕ → NNReal}
    (h : PRFWithin inLen outLen family (Game.WithinTimeAndQueries Encoding.encBool) ε)
    (hneg : ∀ T Q, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible fun n => ε n (T n, Q n)) :
    PseudorandomFunctionOver inLen outLen family :=
  ⟨h.polyTime, h.length_eq,
    Game.Indistinguishable.of_timeAndQueryBounded ε h.secure hneg⟩

/-- Length-preserving concrete `(t, q, ε)` PRF security under
`Game.WithinTimeAndQueries Encoding.encBool` recovers asymptotic `PseudorandomFunction`. -/
theorem PRFWithin.pseudorandomFunction_of_timeAndQueryBounded
    {family : List Bool → List Bool → List Bool}
    {ε : ℕ → ℕ × ℕ → NNReal}
    (h : PRFWithin id id family (Game.WithinTimeAndQueries Encoding.encBool) ε)
    (hneg : ∀ T Q, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible fun n => ε n (T n, Q n)) :
    PseudorandomFunction family :=
  h.pseudorandomFunctionOver_of_timeAndQueryBounded hneg

/-! ### Section 2: Concrete `(K, ε)` Bounds for Block-Mode CTR (`CTRMode.lean`) -/

private theorem ctrCpaGame_advantage_nnreal_le {n ℓ : ℕ} {Key : Type} [Fintype Key] [Nonempty Key]
    (counter : BitString n → ℕ → BitString n) (F : Key → BitString n → BitString n)
    {ε : ℕ → ℕ → NNReal}
    (hprf :
      Game.IndistinguishableWithin
        (fun (D : ℕ → List Bool → PRF.Adversary (BitString n) (BitString n)) k =>
          (PRF.realExperiment F (D k [])).eval)
        (fun D k => (PRF.idealExperiment (D k [])).eval)
        Game.WithinQueries ε)
    (hintra : ∀ iv i j, i < ℓ → j < ℓ → i ≠ j → counter iv i ≠ counter iv j)
    (hiv : ∀ i < ℓ, Function.Injective fun iv => counter iv i)
    (k K : ℕ) (adversary : BlockModeAdversary n)
    (hcost : OracleComp.IsCostBounded (blockModeCost ℓ) adversary K) :
    (ctrCpaGame counter F ℓ false adversary).advantage
      (ctrCpaGame counter F ℓ true adversary) ≤ 2 * ε k K + 2 * ((K : NNReal) ^ 2 / 2 ^ n) := by
  have hadv := advantage_ctrCpaGame_le counter F ℓ hcost hintra hiv
  have hfalse :
      PRF.advantage F (ctrReduction counter ℓ false adversary) ≤ ε k K := by
    simpa [PRF.advantage, Game.WithinQueries] using
      hprf k K (fun _ _ => ctrReduction counter ℓ false adversary)
        (isQueryBounded_ctrReduction counter ℓ false hcost)
  have htrue :
      PRF.advantage F (ctrReduction counter ℓ true adversary) ≤ ε k K := by
    simpa [PRF.advantage, Game.WithinQueries] using
      hprf k K (fun _ _ => ctrReduction counter ℓ true adversary)
        (isQueryBounded_ctrReduction counter ℓ true hcost)
  refine NNReal.coe_le_coe.mp ?_
  have hrhs :
      ((2 * ε k K + 2 * ((K : NNReal) ^ 2 / 2 ^ n) : NNReal) : ℝ) =
        2 * (ε k K : ℝ) + 2 * ((K : ℝ) ^ 2 / 2 ^ n) := by
    push_cast
    ring
  rw [hrhs]
  have hfalseR : (PRF.advantage F (ctrReduction counter ℓ false adversary) : ℝ) ≤ ε k K :=
    mod_cast hfalse
  have htrueR : (PRF.advantage F (ctrReduction counter ℓ true adversary) : ℝ) ≤ ε k K :=
    mod_cast htrue
  linarith [hadv, hfalseR, htrueR]

/-- Concrete `(K, ε)` left-or-right CPA security for block-mode CTR (`ctrCpaGame`) over any
counter schedule satisfying within-query distinctness and per-offset IV injectivity, reducing
via `Game.WithinQueries` on `ctrReduction` with birthday error `2 * (K ^ 2 / 2 ^ n)`. -/
theorem ctrCpaGame_indistinguishableWithin {n ℓ : ℕ} {Key : Type} [Fintype Key] [Nonempty Key]
    (counter : BitString n → ℕ → BitString n) (F : Key → BitString n → BitString n)
    {ε : ℕ → ℕ → NNReal}
    (hprf :
      Game.IndistinguishableWithin
        (fun (D : ℕ → List Bool → PRF.Adversary (BitString n) (BitString n)) k =>
          (PRF.realExperiment F (D k [])).eval)
        (fun D k => (PRF.idealExperiment (D k [])).eval)
        Game.WithinQueries ε)
    (hintra : ∀ iv i j, i < ℓ → j < ℓ → i ≠ j → counter iv i ≠ counter iv j)
    (hiv : ∀ i < ℓ, Function.Injective fun iv => counter iv i) :
    Game.IndistinguishableWithin
      (fun adversary _ => ctrCpaGame counter F ℓ false adversary)
      (fun adversary _ => ctrCpaGame counter F ℓ true adversary)
      (fun _ K adversary => OracleComp.IsCostBounded (blockModeCost ℓ) adversary K)
      (fun k K => 2 * ε k K + 2 * ((K : NNReal) ^ 2 / 2 ^ n)) :=
  fun k K adversary hcost =>
    ctrCpaGame_advantage_nnreal_le counter F hprf hintra hiv k K adversary hcost

/-- Concrete `(K, ε)` left-or-right CPA security for block-mode CTR specialized to the canonical
modular counter `ctrModCounter` whenever `ℓ ≤ 2 ^ n`. -/
theorem ctrCpaGame_ctrModCounter_indistinguishableWithin {n ℓ : ℕ} {Key : Type}
    [Fintype Key] [Nonempty Key] (F : Key → BitString n → BitString n)
    {ε : ℕ → ℕ → NNReal} (hℓ : ℓ ≤ 2 ^ n)
    (hprf :
      Game.IndistinguishableWithin
        (fun (D : ℕ → List Bool → PRF.Adversary (BitString n) (BitString n)) k =>
          (PRF.realExperiment F (D k [])).eval)
        (fun D k => (PRF.idealExperiment (D k [])).eval)
        Game.WithinQueries ε) :
    Game.IndistinguishableWithin
      (fun adversary _ => ctrCpaGame ctrModCounter F ℓ false adversary)
      (fun adversary _ => ctrCpaGame ctrModCounter F ℓ true adversary)
      (fun _ K adversary => OracleComp.IsCostBounded (blockModeCost ℓ) adversary K)
      (fun k K => 2 * ε k K + 2 * ((K : NNReal) ^ 2 / 2 ^ n)) :=
  ctrCpaGame_indistinguishableWithin ctrModCounter F hprf
    (ctrModCounter_injOn hℓ) (fun i _ => ctrModCounter_injective_left i)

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

/-! ### Section 3: Concrete `(t, q, ε)` Bounds for Word-Level CTR (`CTRMode/Uniform.lean`) -/

private theorem queriesSatisfy_of_isQueryBounded_zero_aux {Query α : Type} {spec : Query → Type}
    {P : Query → Prop} {p : ProbOracleComp spec α} {m : ℕ}
    (hm : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) p m) (hz : m = 0) :
    ProbOracleComp.QueriesSatisfy P p := by
  classical
  induction hm with
  | pure a _ => exact OracleComp.IsCostBounded.pure a 0
  | liftBind q cont n _ ih =>
      cases q with
      | inl s =>
          simp only [Sum.elim_inl, add_zero] at hz
          have hlb :=
            OracleComp.IsCostBounded.liftBind
              (cost := fun r => if Sum.elim (fun _ => True) P r then 0 else 1)
              (Sum.inl s) cont 0 (fun a => ih a hz)
          simpa [ProbOracleComp.QueriesSatisfy, OracleComp.QueriesSatisfy] using hlb
      | inr req =>
          simp only [Sum.elim_inr] at hz
          omega

private theorem queriesSatisfy_of_isQueryBounded_zero {Query α : Type} {spec : Query → Type}
    {p : ProbOracleComp spec α} (hp : ProbOracleComp.IsQueryBounded p 0) (P : Query → Prop) :
    ProbOracleComp.QueriesSatisfy P p :=
  queriesSatisfy_of_isQueryBounded_zero_aux hp rfl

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
`L ≤ 2 ^ n` restriction: either `q = 0` (making zero oracle calls), `L ≤ 2 ^ n` (using
`advantage_ctrWordCPAGame_le`), or `2 ^ n < L` with `1 ≤ q` (where the birthday term exceeds `2`,
already bounding `Game.advantage ≤ 1`). -/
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
        (adversary n []) :=
      queriesSatisfy_of_isQueryBounded_zero hq _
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

/-- Concrete `(t, q)` reduction bound for word-level CTR (`ctrWordEncrypt`) directly under
`Game.WithinTimeAndQueries Encoding.encBool`: running time `t` bounds every query payload length
via `ComputesOracleInTimeOn.queriesSatisfy_length_le`, giving birthday collision error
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

private theorem exists_polyBounded_withinTimeAndQueries_of_isOraclePPT
    {program : OracleDistinguisher} (hprog : IsOraclePPT Encoding.encBool program) :
    ∃ T Q, PolynomiallyBounded T ∧ PolynomiallyBounded Q ∧
      ∀ n, Game.WithinTimeAndQueries Encoding.encBool n (T n, Q n) program := by
  obtain ⟨t, ⟨bound, hbound_poly, hbound⟩, hcomp⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp hprog
  refine ⟨bound, bound, hbound_poly, hbound_poly, fun n => ?_⟩
  have htn : t n 0 ≤ bound n := by simpa using hbound (n, 0)
  refine ⟨Game.withinOracleTime_iff.mpr ⟨t, htn, hcomp⟩, ?_⟩
  exact (hcomp.isQueryBounded n []).mono (by simpa using htn)

private theorem exists_prfWithin_pair_of_isOraclePPT
    {family : List Bool → List Bool → List Bool} {ε_prf : ℕ → ℕ × ℕ → NNReal}
    (hprf : PRFWithin id id family (Game.WithinTimeAndQueries Encoding.encBool) ε_prf)
    {adversary : OracleDistinguisher} (hadv : IsOraclePPT Encoding.encBool adversary) :
    ∃ T_prf Q_prf : Bool → ℕ → ℕ,
      (∀ b, PolynomiallyBounded (T_prf b)) ∧
      (∀ b, PolynomiallyBounded (Q_prf b)) ∧
      ∀ n b,
        Game.advantage
          (prfRealGame id family (ctrToPrfDistinguisher adversary b) n).eval
          (prfIdealGame id id (ctrToPrfDistinguisher adversary b) n).eval ≤
          ε_prf n (T_prf b n, Q_prf b n) := by
  obtain ⟨Tf, Qf, hTf, hQf, hwf⟩ :=
    exists_polyBounded_withinTimeAndQueries_of_isOraclePPT
      (isOraclePPT_ctrToPrfDistinguisher hadv false)
  obtain ⟨Tt, Qt, hTt, hQt, hwt⟩ :=
    exists_polyBounded_withinTimeAndQueries_of_isOraclePPT
      (isOraclePPT_ctrToPrfDistinguisher hadv true)
  refine ⟨fun b => if b then Tt else Tf, fun b => if b then Qt else Qf, ?_, ?_, ?_⟩
  · intro b; cases b <;> assumption
  · intro b; cases b <;> assumption
  · intro n b
    cases b
    · simpa using hprf.secure n (Tf n, Qf n) (ctrToPrfDistinguisher adversary false) (hwf n)
    · simpa using hprf.secure n (Tt n, Qt n) (ctrToPrfDistinguisher adversary true) (hwt n)

/-- Concrete `(t, q, ε_prf)` CPA bound for word-level CTR combining `Game.WithinTimeAndQueries`
on an `IsOraclePPT` adversary with `PRFWithin` over `Game.WithinTimeAndQueries`.

For each challenge bit `b`, `isOraclePPT_ctrToPrfDistinguisher` guarantees polynomially bounded
time and query schedules `(T_prf b, Q_prf b)` for `ctrToPrfDistinguisher adversary b`, yielding the
concrete security bound
`ε_prf n (T_prf false n, Q_prf false n) + ε_prf n (T_prf true n, Q_prf true n) +`
`2 * (q * t) ^ 2 / 2 ^ n`
for every `(n, t, q)` at which `adversary` satisfies `Game.WithinTimeAndQueries`. -/
theorem PRFWithin.ctrWordCPAGame_advantage_le_of_isOraclePPT
    {family : List Bool → List Bool → List Bool} {ε_prf : ℕ → ℕ × ℕ → NNReal}
    (hprf : PRFWithin id id family (Game.WithinTimeAndQueries Encoding.encBool) ε_prf)
    {adversary : OracleDistinguisher} (hadv : IsOraclePPT Encoding.encBool adversary) :
    ∃ T_prf Q_prf : Bool → ℕ → ℕ,
      (∀ b, PolynomiallyBounded (T_prf b)) ∧
      (∀ b, PolynomiallyBounded (Q_prf b)) ∧
      ∀ n t q, Game.WithinTimeAndQueries Encoding.encBool n (t, q) adversary →
        Game.advantage
          (symmetricCPAGameOn blockPairValid BitString.sampleList (ctrWordEncrypt family)
              adversary false n).eval
          (symmetricCPAGameOn blockPairValid BitString.sampleList (ctrWordEncrypt family)
              adversary true n).eval ≤
          ε_prf n (T_prf false n, Q_prf false n) +
          ε_prf n (T_prf true n, Q_prf true n) +
          2 * ((q : NNReal) * t) ^ 2 / 2 ^ n := by
  obtain ⟨T_prf, Q_prf, hT, hQ, hbound⟩ := exists_prfWithin_pair_of_isOraclePPT hprf hadv
  refine ⟨T_prf, Q_prf, hT, hQ, fun n t q hwithin => ?_⟩
  have hbase :=
    ctrWordCPAGame_advantage_le_of_withinTimeAndQueries hprf.length_eq adversary hwithin
  exact le_trans hbase (add_le_add (add_le_add (hbound n false) (hbound n true)) le_rfl)

/-- Tighter payload-length variant of `PRFWithin.ctrWordCPAGame_advantage_le_of_isOraclePPT`
replacing the generic `t` message-length bound with an explicit per-query payload bound `L`. -/
theorem PRFWithin.ctrWordCPAGame_advantage_le_of_isOraclePPT_length
    {family : List Bool → List Bool → List Bool} {ε_prf : ℕ → ℕ × ℕ → NNReal}
    (hprf : PRFWithin id id family (Game.WithinTimeAndQueries Encoding.encBool) ε_prf)
    {adversary : OracleDistinguisher} (hadv : IsOraclePPT Encoding.encBool adversary) :
    ∃ T_prf Q_prf : Bool → ℕ → ℕ,
      (∀ b, PolynomiallyBounded (T_prf b)) ∧
      (∀ b, PolynomiallyBounded (Q_prf b)) ∧
      ∀ (n q L : ℕ), ProbOracleComp.IsQueryBounded (adversary n []) q →
        ProbOracleComp.QueriesSatisfy (fun request => request.2.length ≤ L) (adversary n []) →
        Game.advantage
          (symmetricCPAGameOn blockPairValid BitString.sampleList (ctrWordEncrypt family)
              adversary false n).eval
          (symmetricCPAGameOn blockPairValid BitString.sampleList (ctrWordEncrypt family)
              adversary true n).eval ≤
          ε_prf n (T_prf false n, Q_prf false n) +
          ε_prf n (T_prf true n, Q_prf true n) +
          2 * ((q : NNReal) * (L : NNReal)) ^ 2 / 2 ^ n := by
  obtain ⟨T_prf, Q_prf, hT, hQ, hbound⟩ := exists_prfWithin_pair_of_isOraclePPT hprf hadv
  refine ⟨T_prf, Q_prf, hT, hQ, fun n q L hq hL => ?_⟩
  have hbase := ctrWordCPAGame_advantage_le_of_queriesSatisfy hprf.length_eq adversary hq hL
  exact le_trans hbase (add_le_add (add_le_add (hbound n false) (hbound n true)) le_rfl)

/-- Concrete-to-asymptotic recovery of word-level `SymmetricINDCPAOn` for `ctrWordEncrypt` from
any `PRFWithin id id` instance whose concrete error `ε` is negligible on all `PolyResource`
schedules. -/
theorem PRFWithin.indcpa_ctrWordEncrypt {Resource : Type*}
    {family : List Bool → List Bool → List Bool}
    {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → NNReal}
    (hprf : PRFWithin id id family Within ε)
    (PolyResource : (ℕ → Resource) → Prop)
    (hpoly : ∀ adversary, IsOraclePPT Encoding.encBool adversary →
      ∃ r, PolyResource r ∧ ∀ n, Within n (r n) adversary)
    (hneg : ∀ r, PolyResource r → Negligible fun n => ε n (r n)) :
    SymmetricINDCPAOn blockPairValid BitString.sampleList (ctrWordEncrypt family) :=
  PseudorandomFunction.indcpa_ctrWordEncrypt
    (hprf.pseudorandomFunctionOver PolyResource hpoly hneg)

/-- Concrete-to-asymptotic recovery of word-level `SymmetricINDCPAOn` for `ctrWordEncrypt` from
`(t, q, ε)` `PRFWithin` security over `Game.WithinTimeAndQueries Encoding.encBool`. -/
theorem PRFWithin.indcpa_ctrWordEncrypt_of_timeAndQueryBounded
    {family : List Bool → List Bool → List Bool}
    {ε : ℕ → ℕ × ℕ → NNReal}
    (hprf : PRFWithin id id family (Game.WithinTimeAndQueries Encoding.encBool) ε)
    (hneg : ∀ T Q, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible fun n => ε n (T n, Q n)) :
    SymmetricINDCPAOn blockPairValid BitString.sampleList (ctrWordEncrypt family) :=
  PseudorandomFunction.indcpa_ctrWordEncrypt
    (hprf.pseudorandomFunction_of_timeAndQueryBounded hneg)

end Cslib.Crypto
