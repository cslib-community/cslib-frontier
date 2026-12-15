/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.PreparePost
public import CslibFrontier.Crypto.Computational.HashChainAuth
public import CslibFrontier.Crypto.Computational.OneWay.Control
public import CslibFrontier.Crypto.Computational.OneWay.IterateCounterexample
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.OneWay.Normalize
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security, finite-control reductions, and separations for hash-chain authentication

Concrete finite-resource bounds, finite-control lifting, sharpness lower bounds, and
`OneWay`-vs-`OneWayPermutation` counterexamples for Lamport / S/KEY hash-chain authentication
(`CslibFrontier.Crypto.Computational.HashChainAuth`, [BonehShoup2023], Section 13.4.1):

1. **Fixed-state S/KEY finite-control reduction (`WithinHashChainStateControl`,
   `exists_withinInversionControl_hashChainStateInverter`,
   `exists_hashChainState_succWithin_of_inversionControl`,
   `hashChainState_of_inversionControlWithin`):**
   adversary-independent finite-control overheads `(kGlue, sGlue, c, d)` lift any
   `WithinHashChainStateControl` budget on a closed `HashChainStateForger` to
   `WithinInversionControl` (`CslibFrontier.Crypto.Computational.OneWay.Control`) on
   `hashChainStateInverter f d s adversary` at `ControlTime.preparePostControlProfile`
   (`CslibFrontier.Computability.Probabilistic.ControlTime.PreparePost`), yielding a
   self-contained concrete `Game.SuccWithin` bound (factor `1`) and asymptotic recovery from
   concrete `WithinInversionControl` security.
2. **Adaptive S/KEY concrete bounds (`succProbability_hashChainAuthGame_le_two_mul`,
   `exists_bound_hashChainAuthGame_of_inversionControlWithin`,
   `hashChainAuth_of_inversionControlWithin`,
   `succProbability_hashChainAuthGame_eq_zero_of_zero`,
   `succProbability_hashChainStateGame_eq_zero_of_le`):** simplifies the dyadic chain-depth factor
   `dyadicSize (d n)` to `2 * d n` (strictly smaller at `d n = 0` and sharper than
   `dyadicSize_le`'s `2 * (d n + 1)`, while `dyadicSize (d n) ≤ 2 * d n` for `1 ≤ d n`),
   instantiates fixed finite-control `WithinInversionControl` bounds for every uniform strict-PPT
   `HashChainForger`, recovers asymptotic `IsOraclePPT` security, and isolates the trivial `= 0`
   regimes at `d n = 0` and `d n ≤ s n`. Direct finite-control lifting of adaptive oracle forgers
   from an oracle `ControlProfile` awaits oracle `ControlTime` (`#5285`).
3. **Universal `2⁻ⁿ` guessing floor, identity breaks, and `OneWay` collapse separations:**
   * `zeroQueryAllFalseForger`: `0`-query `IsOraclePPT` attacker succeeding with probability at
     least `((2 : ℝ≥0) ^ n)⁻¹` for **every** `f` whenever `1 ≤ d n` (and exact `1` at `n = 0`),
     refuting every `Game.SuccWithin` bound below `((2 : ℝ≥0) ^ n₀)⁻¹`.
   * `authAnchorForger` and `stateCurrentForger`: `0`-query exact `= 1` breaks for `f = id`,
     witnessing non-vacuity of `WithinHashChainStateControl` and refuting security without a
     hard transition map.
   * `IterateCounterexample.collapse g` separations: for **every** fixed-output-length map `g`
     (in particular any `OneWay` function normalized by `OneWay.exists_fixedOutputLength`,
     [AroraBarak07], Chapter 10, Exercise 4), `zeroQueryAllFalseForger` wins `hashChainAuthGame`
     with exact probability `1` whenever `2 ≤ d n`, and `stateEndForger` (reading `st.limit -
     st.step` from `st` with `0` schedule assumptions) wins `hashChainStateGame` with exact
     probability `1` whenever `s n + 2 ≤ d n`, proving formally that `OneWay` alone is
     insufficient for S/KEY and `OneWayPermutation` (or cycle/collapse avoidance) is necessary.

## Main definitions

* `Cslib.Crypto.WithinHashChainStateControl`: finite-control predicate for `HashChainStateForger`
  (reusing `Cslib.Crypto.WithinInversionControl` from `OneWay.Control` and
  `Cslib.Probability.ControlTime.preparePostControlProfile` from `ControlTime.PreparePost`).
* `Cslib.Crypto.zeroQueryAllFalseForger`, `Cslib.Crypto.authAnchorForger`,
  `Cslib.Crypto.stateCurrentForger`, `Cslib.Crypto.stateEndForger`: explicit `0`-query sharpness,
  identity, and collapse adversaries.

## Main results

* `Cslib.Crypto.exists_withinInversionControl_hashChainStateInverter`,
  `Cslib.Crypto.exists_hashChainState_succWithin_of_inversionControl`,
  `Cslib.Crypto.hashChainState_of_inversionControlWithin`: concrete factor-`1` finite-control
  reduction and asymptotic recovery for fixed-state `hashChainStateGame`.
* `Cslib.Crypto.succProbability_hashChainAuthGame_le_two_mul`,
  `Cslib.Crypto.exists_bound_hashChainAuthGame_of_inversionControlWithin`,
  `Cslib.Crypto.hashChainAuth_of_inversionControlWithin`: concrete `2 * d n` adaptive bound,
  uniform `IsOraclePPT` profile instantiation, and asymptotic recovery for `hashChainAuthGame`.
* `Cslib.Crypto.inv_two_pow_le_succProbability_hashChainAuthGame`,
  `Cslib.Crypto.not_succWithin_hashChainAuth_of_lt_inv_two_pow`: universal `((2 : ℝ≥0) ^ n)⁻¹`
  `0`-query floor and concrete refutation.
* `Cslib.Crypto.exists_oneWay_not_hashChainAuth_secure`,
  `Cslib.Crypto.exists_oneWay_not_hashChainState_secure`,
  `Cslib.Crypto.not_succWithin_hashChainAuth_collapse_of_lt_one`,
  `Cslib.Crypto.not_succWithin_hashChainState_collapse_of_lt_one`: formal `OneWay` vs
  `OneWayPermutation` separations via `IterateCounterexample.collapse`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 13.4.1
  (Attack Game 13.3, Lemma 13.5, pp. 539–540) and Exercise 14.15 (p. 612).
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft
  2007-01-08][AroraBarak07], Chapter 10, Exercise 4, printed p. 204 (PDF p. 220).
-/

public section

namespace Cslib.Crypto

open Cslib.Crypto.Protocols.HashChainAuth Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Fixed-state S/KEY finite-control reduction and recovery -/

/-- A fixed-state `HashChainStateForger` runs within finite-control profile `B` on
`encHashChainStateIn (n, st)`. -/
abbrev WithinHashChainStateControl (_n : ℕ) (B : ControlProfile)
    (adversary : HashChainStateForger) : Prop :=
  WithinControlProfile encHashChainStateIn encHashChainOut _n B fun p => adversary p.1 p.2

private theorem computableInPolyTime_statePrep {d s : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, ⟨p.2, s p.1, d p.1⟩))
      (encProd encUnary encBits) encHashChainStateIn := by
  realize_ppt

private theorem computableInPolyTime_statePost {f : List Bool → List Bool} {d s : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ word, (f word).length = word.length)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (ℕ × List Bool) =>
        if s q.1.1 < d q.1.1 then f^[q.2.1 - 1] q.2.2 else [])
      (encProd (encProd encUnary encBits) encHashChainOut) encBits := by
  have _ : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (ℕ × List Bool) => f^[q.2.1 - 1] q.2.2)
      (encProd (encProd encUnary encBits) encHashChainOut) encBits :=
    ComputableInPolyTime.iterate_of_bounded_growth (growth := 0) (by realize_ppt)
      (by realize_ppt) hf (fun _ => by simp [hlen])
  realize_ppt

private theorem eval_stateInverter_eq_straightLine (f : List Bool → List Bool) (d s : ℕ → ℕ)
    (adversary : HashChainStateForger) (p : ℕ × List Bool) :
    ProbComp.eval (do
      let y ← adversary p.1 ⟨p.2, s p.1, d p.1⟩
      pure (if s p.1 < d p.1 then f^[y.1 - 1] y.2 else [])) =
      ProbComp.eval (hashChainStateInverter f d s adversary p.1 p.2) := by
  by_cases hlt : s p.1 < d p.1
  · simp [hashChainStateInverter, hlt]
  · simp only [hashChainStateInverter, hlt, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
    exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => rfl

/-- **Finite-control lift of `hashChainStateInverter`.** Fixed reduction overheads
`(kGlue, sGlue, c, dGlue)` depending only on `(f, d, s)` (independent of `n`, `B`, and `adversary`)
lift any `WithinHashChainStateControl` budget on `adversary` to `WithinInversionControl` on
`hashChainStateInverter f d s adversary` at `preparePostControlProfile kGlue sGlue c dGlue B`. -/
theorem exists_withinInversionControl_hashChainStateInverter {f : List Bool → List Bool}
    {d s : ℕ → ℕ} (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ word, (f word).length = word.length)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : HashChainStateForger),
        WithinHashChainStateControl n B adversary →
        WithinInversionControl n (preparePostControlProfile kGlue sGlue c dGlue B)
          (hashChainStateInverter f d s adversary) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, hpp⟩ :=
    exists_withinControlProfile_preparePost
      (computableInPolyTime_statePrep hd hs)
      (computableInPolyTime_statePost hf hlen hd hs)
  exact ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, fun n B adversary hA =>
    (hpp n B (fun p => adversary p.1 p.2) hA).congr
      (eval_stateInverter_eq_straightLine f d s adversary)⟩

/-- **Concrete finite-control fixed-state S/KEY security (`loss = 1`).** Any concrete
`WithinInversionControl` bound `εInv` yields adversary-independent overheads
`(kGlue, sGlue, c, dGlue)` such that every `WithinHashChainStateControl` forger succeeds in
`hashChainStateGame f d s` with probability at most
`εInv n (preparePostControlProfile kGlue sGlue c dGlue B)`. -/
theorem exists_hashChainState_succWithin_of_inversionControl {f : List Bool → List Bool}
    (hfBij : Function.Bijective f) (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ word, (f word).length = word.length)
    {d s : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    {εInv : ℕ → ControlProfile → ℝ≥0}
    (hinv : Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame f adv n))
      WithinInversionControl εInv) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.SuccWithin (fun adversary n => ProbComp.eval (hashChainStateGame f d s adversary n))
        WithinHashChainStateControl
        fun n B => εInv n (preparePostControlProfile kGlue sGlue c dGlue B) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, hmap⟩ :=
    exists_withinInversionControl_hashChainStateInverter hf hlen hd hs
  refine ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, fun n B adversary hA => ?_⟩
  exact (succProbability_hashChainStateGame_le hfBij hlen d s adversary n).trans
    (hinv n _ (hashChainStateInverter f d s adversary) (hmap n B adversary hA))

/-- Recover asymptotic fixed-state S/KEY unforgeability from finite-control
`WithinInversionControl` bounds that are negligible for every polynomially bounded profile. -/
theorem hashChainState_of_inversionControlWithin {f : List Bool → List Bool}
    (hfBij : Function.Bijective f) (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ word, (f word).length = word.length)
    {d s : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    {εInv : ℕ → ControlProfile → ℝ≥0}
    (hinv : Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame f adv n))
      WithinInversionControl εInv)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εInv n B)
    (adversary : HashChainStateForger)
    (hadversary : IsPPTOn encHashChainStateIn encHashChainOut fun p => adversary p.1 p.2) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (hashChainStateGame f d s adversary n)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, -, -, hconc⟩ :=
    exists_hashChainState_succWithin_of_inversionControl hfBij hf hlen hd hs hinv
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hadversary
  exact negligible_of_le (hneg _ (polynomiallyBounded_preparePostSteps hB))
    fun n => hconc n B adversary (hw n)

/-! ### 2. Adaptive S/KEY concrete bounds and parameter degeneracies -/

/-- When the chain length schedule satisfies `d n = 0`, no adaptive forger can win
`hashChainAuthGame` (`0 < skip` conflicts with `0 + skip ≤ 0`). -/
theorem succProbability_hashChainAuthGame_eq_zero_of_zero (f : List Bool → List Bool)
    (d : ℕ → ℕ) (adversary : HashChainForger) {n : ℕ} (hdz : d n = 0) :
    Game.succProbability (ProbComp.eval (hashChainAuthGame f d adversary n)) = 0 := by
  have hzero : ProbComp.eval (hashChainAuthGame f d adversary n) = PMF.pure false := by
    simp only [hashChainAuthGame, hdz, initState, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun seed _ => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨⟨skip, tok⟩, log⟩ _ => ?_
    simp only [verifySkip, Nat.zero_add, Nat.le_zero]
    rcases Nat.eq_zero_or_pos skip with rfl | hpos
    · simp
    · simp [hpos.ne']
  simp [Game.succProbability, hzero]

/-- When `d n ≤ s n`, the fixed-state experiment `hashChainStateGame` succeeds with probability
`0`. -/
theorem succProbability_hashChainStateGame_eq_zero_of_le (f : List Bool → List Bool)
    (d s : ℕ → ℕ) (adversary : HashChainStateForger) {n : ℕ} (hle : d n ≤ s n) :
    Game.succProbability (ProbComp.eval (hashChainStateGame f d s adversary n)) = 0 := by
  have hnot : ¬ s n < d n := not_lt_of_ge hle
  simp [hashChainStateGame, hnot, Game.succProbability]

/-- Explicit `2 * d n` concrete reduction bound for adaptive `hashChainAuthGame` over any
length-preserving bijection `f` (eliminating `dyadicSize` via `2 * 2 ^ Nat.log 2 (d n) ≤ 2 * d n`
for `1 ≤ d n`, and returning `0` when `d n = 0`). -/
theorem succProbability_hashChainAuthGame_le_two_mul {f : List Bool → List Bool}
    (hf : Function.Bijective f) (hlen : ∀ word, (f word).length = word.length)
    (d : ℕ → ℕ) (adversary : HashChainForger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (hashChainAuthGame f d adversary n)) ≤
      (2 * (d n : ℝ≥0)) *
        Game.succProbability
          (ProbComp.eval (inversionGame f (hashChainInverter f d adversary) n)) := by
  by_cases hdz : d n = 0
  · simp [succProbability_hashChainAuthGame_eq_zero_of_zero f d adversary hdz]
  · have hdy : dyadicSize (d n) ≤ 2 * d n := by
      unfold dyadicSize
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hdz)
    calc
      Game.succProbability (ProbComp.eval (hashChainAuthGame f d adversary n)) ≤
          (dyadicSize (d n) : ℝ≥0) *
            Game.succProbability
              (ProbComp.eval (inversionGame f (hashChainInverter f d adversary) n)) :=
        succProbability_hashChainAuthGame_le hf hlen d adversary n
      _ ≤ (2 * (d n : ℝ≥0)) *
            Game.succProbability
              (ProbComp.eval (inversionGame f (hashChainInverter f d adversary) n)) := by
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        exact_mod_cast hdy

/-- Every uniform strict oracle-PPT `HashChainForger` incurs a fixed finite-control profile `B`
with polynomially bounded step schedule such that adaptive `hashChainAuthGame` success at every `n`
is at most `(2 * (d n : ℝ≥0)) * εInv n B` under any `WithinInversionControl` bound `εInv`. -/
theorem exists_bound_hashChainAuthGame_of_inversionControlWithin {f : List Bool → List Bool}
    (hfBij : Function.Bijective f) (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ word, (f word).length = word.length)
    {d : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary encUnary)
    {εInv : ℕ → ControlProfile → ℝ≥0}
    (hinv : Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame f adv n))
      WithinInversionControl εInv)
    (adversary : HashChainForger) (hadversary : IsOraclePPT encHashChainOut adversary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, Game.succProbability (ProbComp.eval (hashChainAuthGame f d adversary n)) ≤
        (2 * (d n : ℝ≥0)) * εInv n B := by
  have hPPT : IsPPT encBits (hashChainInverter f d adversary) :=
    isPPT_hashChainInverter hf hlen hd hadversary
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hPPT
  refine ⟨B, hB, fun n =>
    (succProbability_hashChainAuthGame_le_two_mul hfBij hlen d adversary n).trans
      (mul_le_mul_of_nonneg_left (hinv n B (hashChainInverter f d adversary) (hw n)) zero_le)⟩

/-- Recover asymptotic adaptive S/KEY security (`hashChainAuthGame`) for every uniform
`IsOraclePPT` forger from concrete `WithinInversionControl` bounds that are negligible for every
polynomially bounded step profile. -/
theorem hashChainAuth_of_inversionControlWithin {f : List Bool → List Bool}
    (hfBij : Function.Bijective f) (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ word, (f word).length = word.length)
    {d : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary encUnary)
    {εInv : ℕ → ControlProfile → ℝ≥0}
    (hinv : Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame f adv n))
      WithinInversionControl εInv)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εInv n B)
    (adversary : HashChainForger) (hadversary : IsOraclePPT encHashChainOut adversary) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (hashChainAuthGame f d adversary n)) := by
  obtain ⟨B, hB, hbound⟩ :=
    exists_bound_hashChainAuthGame_of_inversionControlWithin hfBij hf hlen hd hinv adversary
      hadversary
  have _ := hneg B hB
  negligible using hbound

/-! ### 3. Universal guessing floor, identity breaks, and `OneWay` collapse separations -/

/-- `0`-query adaptive forger outputting `(d n, 0^n)`: succeeds whenever `seed = 0^n` (giving
`((2 : ℝ≥0) ^ n)⁻¹` for every `f`) and succeeds with probability `1` against any iterated
collapse map when `2 ≤ d n`. -/
@[expose] def zeroQueryAllFalseForger (d : ℕ → ℕ) : HashChainForger :=
  fun n _ => pure (d n, List.replicate n false)

/-- `zeroQueryAllFalseForger d` is uniform strict oracle-PPT whenever `d` is unary polytime. -/
theorem isOraclePPT_zeroQueryAllFalseForger {d : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary) :
    IsOraclePPT encHashChainOut (zeroQueryAllFalseForger d) := by
  realize_ppt [zeroQueryAllFalseForger]

/-- `zeroQueryAllFalseForger d` issues `0` oracle queries on every anchor input. -/
theorem withinAllQueries_zeroQueryAllFalseForger (d : ℕ → ℕ) (n q : ℕ) :
    Game.WithinAllQueries n q (zeroQueryAllFalseForger d) :=
  fun _ => (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le q)

/-- Universal `0`-query blind-guessing lower bound: for **every** `f : List Bool → List Bool`
(even a `OneWayPermutation`) and every chain length `1 ≤ d n`, `zeroQueryAllFalseForger d` wins
`hashChainAuthGame f d` with probability at least `((2 : ℝ≥0) ^ n)⁻¹`. -/
theorem inv_two_pow_le_succProbability_hashChainAuthGame (f : List Bool → List Bool)
    (d : ℕ → ℕ) {n : ℕ} (hd : 1 ≤ d n) :
    ((2 : ℝ≥0) ^ n)⁻¹ ≤
      Game.succProbability
        (ProbComp.eval (hashChainAuthGame f d (zeroQueryAllFalseForger d) n)) := by
  rw [Game.le_succProbability_iff_le_apply_true, ENNReal.coe_inv (by positivity)]
  simp only [hashChainAuthGame, zeroQueryAllFalseForger, initState, otp, Nat.sub_zero,
    ProbComp.eval_bind, BitString.eval_sampleList, ProbOracleComp.runLogWith,
    ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind,
    ENNReal.coe_pow, ENNReal.coe_ofNat, PMF.bind_apply]
  let z := List.replicate n false
  have hz :
      (BitString.uniformList n) z *
          (PMF.pure
            (verifySkip f ⟨f^[d n] z, 0, d n⟩ (d n) z && hashChainFresh (d n) (d n) [])) true ≤
        ∑' seed, (BitString.uniformList n) seed *
          (PMF.pure
            (verifySkip f ⟨f^[d n] seed, 0, d n⟩ (d n) z && hashChainFresh (d n) (d n) []))
            true :=
    le_tsum (fun seed => (BitString.uniformList n) seed *
      (PMF.pure (verifySkip f ⟨f^[d n] seed, 0, d n⟩ (d n) z &&
        hashChainFresh (d n) (d n) [])) true) z
  have hpos : 0 < d n := by omega
  have hwin :
      (verifySkip f ⟨f^[d n] z, 0, d n⟩ (d n) z && hashChainFresh (d n) (d n) []) = true := by
    simp [verifySkip, hashChainFresh, hpos]
  have huz : (BitString.uniformList n) z = ((2 : ENNReal) ^ n)⁻¹ := by
    simp [z, BitString.uniformList_apply]
  calc
    ((2 : ENNReal) ^ n)⁻¹ = (BitString.uniformList n) z *
        (PMF.pure
          (verifySkip f ⟨f^[d n] z, 0, d n⟩ (d n) z && hashChainFresh (d n) (d n) [])) true := by
      rw [huz, hwin, PMF.pure_apply]
      simp
    _ ≤ _ := hz

/-- Unconditional concrete refutation below `((2 : ℝ≥0) ^ n₀)⁻¹`: whenever `1 ≤ d n₀` and `Within`
admits `zeroQueryAllFalseForger d`, no `Game.SuccWithin` bound can hold with `ε n₀ r₀ <
((2 : ℝ≥0) ^ n₀)⁻¹`. In particular at `n₀ = 0`, `((2 : ℝ≥0) ^ 0)⁻¹ = 1`, so `< 1` bounds need
`1 ≤ n₀`. -/
theorem not_succWithin_hashChainAuth_of_lt_inv_two_pow {Resource : Type*}
    (f : List Bool → List Bool) (d : ℕ → ℕ)
    (Within : ℕ → Resource → HashChainForger → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n₀ : ℕ} {r₀ : Resource} (hd : 1 ≤ d n₀)
    (hWithin : Within n₀ r₀ (zeroQueryAllFalseForger d))
    (hε : ε n₀ r₀ < ((2 : ℝ≥0) ^ n₀)⁻¹) :
    ¬ Game.SuccWithin (fun adv n => ProbComp.eval (hashChainAuthGame f d adv n)) Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀ (zeroQueryAllFalseForger d) hWithin
    (lt_of_lt_of_le hε (inv_two_pow_le_succProbability_hashChainAuthGame f d hd))

/-- `0`-query adaptive forger returning `(1, anchor)`, breaking `hashChainAuthGame id` whenever
`1 ≤ d n`. -/
@[expose] def authAnchorForger : HashChainForger :=
  fun _ anchor => pure (1, anchor)

/-- `authAnchorForger` is uniform strict oracle-PPT. -/
theorem isOraclePPT_authAnchorForger : IsOraclePPT encHashChainOut authAnchorForger := by
  realize_ppt [authAnchorForger]

/-- On `f = id` and `1 ≤ d n`, `authAnchorForger` wins `hashChainAuthGame` with probability `1`. -/
theorem succProbability_hashChainAuthGame_id_eq_one (d : ℕ → ℕ) {n : ℕ} (hd : 1 ≤ d n) :
    Game.succProbability (ProbComp.eval (hashChainAuthGame id d authAnchorForger n)) = 1 := by
  have hgame : ProbComp.eval (hashChainAuthGame id d authAnchorForger n) = PMF.pure true := by
    simp only [hashChainAuthGame, authAnchorForger, initState, otp, Nat.sub_zero,
      ProbComp.eval_bind, BitString.eval_sampleList, ProbOracleComp.runLogWith,
      ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun seed _ => ?_
    simp [verifySkip, hashChainFresh, hd]
  simp [Game.succProbability, hgame]

/-- Asymptotic adaptive S/KEY security fails for `f = id` whenever `1 ≤ d n` frequently. -/
theorem not_hashChainAuth_id {d : ℕ → ℕ} (hd : ∃ᶠ n in Filter.atTop, 1 ≤ d n) :
    ¬ ∀ adversary : HashChainForger, IsOraclePPT encHashChainOut adversary →
      Negligible fun n =>
        Game.succProbability (ProbComp.eval (hashChainAuthGame id d adversary n)) := by
  intro hsec
  exact not_negligible_of_frequently_ge one_ne_zero
    (hd.mono fun _ hn => (succProbability_hashChainAuthGame_id_eq_one d hn).ge)
    (hsec authAnchorForger isOraclePPT_authAnchorForger)

/-- `0`-query fixed-state forger returning `(1, st.current)`, breaking `hashChainStateGame id` and
witnessing non-vacuity of `WithinHashChainStateControl`. -/
@[expose] def stateCurrentForger : HashChainStateForger :=
  fun _ st => pure (1, st.current)

/-- `stateCurrentForger` satisfies `WithinHashChainStateControl` with a single polynomially bounded
finite-control profile across all `n`. -/
theorem exists_withinHashChainStateControl_stateCurrentForger :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinHashChainStateControl n B stateCurrentForger :=
  exists_withinControlProfile_of_isPPTOn (by realize_ppt [stateCurrentForger])

/-- On `f = id` and `s n < d n`, `stateCurrentForger` wins `hashChainStateGame` with probability
`1`. -/
theorem succProbability_hashChainStateGame_id_eq_one (d s : ℕ → ℕ) {n : ℕ} (hs : s n < d n) :
    Game.succProbability (ProbComp.eval (hashChainStateGame id d s stateCurrentForger n)) = 1 := by
  have hle : s n + 1 ≤ d n := hs
  simp [hashChainStateGame, stateCurrentForger, hs, verifySkip, hle, Game.succProbability]

/-- No `Game.SuccWithin` bound strictly below `1` can hold for `hashChainStateGame id d s` whenever
`s n₀ < d n₀` and `Within n₀ r₀` admits `stateCurrentForger`. -/
theorem not_succWithin_hashChainState_id_of_lt_one (d s : ℕ → ℕ) {Resource : Type*}
    (Within : ℕ → Resource → HashChainStateForger → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n₀ : ℕ} {r₀ : Resource} (hs : s n₀ < d n₀)
    (hWithin : Within n₀ r₀ stateCurrentForger) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (fun adv n => ProbComp.eval (hashChainStateGame id d s adv n)) Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀ stateCurrentForger hWithin
    (by simpa [succProbability_hashChainStateGame_id_eq_one d s hs] using hε)

/-- **Adaptive `OneWay` collapse break:** for any fixed-output-length map `g` and `2 ≤ d n`,
`zeroQueryAllFalseForger d` breaks `hashChainAuthGame (IterateCounterexample.collapse g) d` with
probability `1` and `0` oracle queries. -/
theorem succProbability_hashChainAuthGame_collapse_eq_one {g : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ input, (g input).length = length input.length)
    (d : ℕ → ℕ) {n : ℕ} (hd : 2 ≤ d n) :
    Game.succProbability
      (ProbComp.eval (hashChainAuthGame (IterateCounterexample.collapse g) d
        (zeroQueryAllFalseForger d) n)) = 1 := by
  have hpos : 0 < d n := by omega
  have hsub : d n - 2 + 2 = d n := by omega
  have hgame : ProbComp.eval
      (hashChainAuthGame (IterateCounterexample.collapse g) d (zeroQueryAllFalseForger d) n) =
      PMF.pure true := by
    simp only [hashChainAuthGame, zeroQueryAllFalseForger, initState, otp, Nat.sub_zero,
      ProbComp.eval_bind, BitString.eval_sampleList, ProbOracleComp.runLogWith,
      ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun seed hseed => ?_
    have hxn : (List.replicate n false).length = seed.length := by
      rw [List.length_replicate, BitString.length_of_mem_support_uniformList hseed]
    have hcol :
        (IterateCounterexample.collapse g)^[d n] (List.replicate n false) =
          (IterateCounterexample.collapse g)^[d n] seed := by
      simpa only [hsub] using IterateCounterexample.iterate_collapse_eq hlen (d n - 2) hxn
    simp [verifySkip, hashChainFresh, hpos, hcol]
  simp [Game.succProbability, hgame]

/-- Concrete `OneWay` collapse refutation for adaptive S/KEY: whenever `2 ≤ d n₀` and `Within`
admits `zeroQueryAllFalseForger d`, no concrete `Game.SuccWithin` bound strictly below `1` holds
for `hashChainAuthGame (IterateCounterexample.collapse g) d`. -/
theorem not_succWithin_hashChainAuth_collapse_of_lt_one {g : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ input, (g input).length = length input.length)
    (d : ℕ → ℕ) {Resource : Type*} (Within : ℕ → Resource → HashChainForger → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource} (hd : 2 ≤ d n₀)
    (hWithin : Within n₀ r₀ (zeroQueryAllFalseForger d)) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin
      (fun adv n => ProbComp.eval (hashChainAuthGame (IterateCounterexample.collapse g) d adv n))
      Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀ (zeroQueryAllFalseForger d) hWithin
    (by simpa [succProbability_hashChainAuthGame_collapse_eq_one hlen d hd] using hε)

/-- **Formal `OneWay` vs `OneWayPermutation` separation for adaptive S/KEY:** if one-way functions
exist and `2 ≤ d n` frequently (`hdPoly : ComputableInPolyTime d encUnary encUnary`), then some
one-way function `f` has a uniform strict oracle-PPT forger whose `hashChainAuthGame f d` success
probability is non-negligible (constructed via the `0`-query witness `zeroQueryAllFalseForger d`,
which succeeds with probability `1` whenever `2 ≤ d n`). -/
theorem exists_oneWay_not_hashChainAuth_secure (hOWF : ∃ g : List Bool → List Bool, OneWay g)
    {d : ℕ → ℕ} (hdPoly : ComputableInPolyTime d encUnary encUnary)
    (hd : ∃ᶠ n in Filter.atTop, 2 ≤ d n) :
    ∃ f : List Bool → List Bool, OneWay f ∧ ∃ adversary : HashChainForger,
      IsOraclePPT encHashChainOut adversary ∧
        ¬ Negligible fun n =>
          Game.succProbability (ProbComp.eval (hashChainAuthGame f d adversary n)) := by
  obtain ⟨g₀, hg₀⟩ := hOWF
  obtain ⟨g, _, hg, hlen, -⟩ := hg₀.exists_fixedOutputLength
  refine ⟨IterateCounterexample.collapse g, IterateCounterexample.oneWay_collapse hg,
    zeroQueryAllFalseForger d, isOraclePPT_zeroQueryAllFalseForger hdPoly, fun hneg => ?_⟩
  exact not_negligible_of_frequently_ge one_ne_zero
    (hd.mono fun _ hn => (succProbability_hashChainAuthGame_collapse_eq_one hlen d hn).ge)
    hneg

/-- `0`-query fixed-state forger returning `(st.limit - st.step, 0^n)`, breaking
`hashChainStateGame` for iterated collapse functions whenever `s n + 2 ≤ d n`. -/
@[expose] def stateEndForger : HashChainStateForger :=
  fun n st => pure (st.limit - st.step, List.replicate n false)

private theorem isPPTOn_stateEndForger :
    IsPPTOn encHashChainStateIn encHashChainOut fun p => stateEndForger p.1 p.2 := by
  realize_ppt [stateEndForger]

/-- `stateEndForger` satisfies `WithinHashChainStateControl` with a single polynomially bounded
finite-control profile across all `n`. -/
theorem exists_withinHashChainStateControl_stateEndForger :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinHashChainStateControl n B stateEndForger :=
  exists_withinControlProfile_of_isPPTOn isPPTOn_stateEndForger

/-- **Fixed-state `OneWay` collapse break:** for any fixed-output-length map `g` and
`s n + 2 ≤ d n`, `stateEndForger` wins `hashChainStateGame (IterateCounterexample.collapse g)` with
probability `1`. -/
theorem succProbability_hashChainStateGame_collapse_eq_one {g : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ input, (g input).length = length input.length)
    (d s : ℕ → ℕ) {n : ℕ} (hds : s n + 2 ≤ d n) :
    Game.succProbability
      (ProbComp.eval (hashChainStateGame (IterateCounterexample.collapse g) d s
        stateEndForger n)) = 1 := by
  have hlt : s n < d n := by omega
  have hpos : 0 < d n - s n := by omega
  have hle : s n + (d n - s n) ≤ d n := by omega
  have hsub : d n - s n - 2 + 2 = d n - s n := by omega
  have hgame : ProbComp.eval
      (hashChainStateGame (IterateCounterexample.collapse g) d s stateEndForger n) =
      PMF.pure true := by
    simp only [hashChainStateGame, stateEndForger, hlt, ite_true, otp, ProbComp.eval_bind,
      BitString.eval_sampleList, ProbComp.eval_pure, PMF.pure_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun seed hseed => ?_
    have hxn : (List.replicate n false).length = seed.length := by
      rw [List.length_replicate, BitString.length_of_mem_support_uniformList hseed]
    have hcol :
        (IterateCounterexample.collapse g)^[d n - s n] (List.replicate n false) =
          (IterateCounterexample.collapse g)^[d n - s n] seed := by
      simpa only [hsub] using IterateCounterexample.iterate_collapse_eq hlen (d n - s n - 2) hxn
    simp [verifySkip, hpos, hle, hcol]
  simp [Game.succProbability, hgame]

/-- Concrete `OneWay` collapse refutation for fixed-state S/KEY: whenever `s n₀ + 2 ≤ d n₀` and
`Within` admits `stateEndForger`, no concrete `Game.SuccWithin` bound strictly below `1` holds for
`hashChainStateGame (IterateCounterexample.collapse g) d s`. -/
theorem not_succWithin_hashChainState_collapse_of_lt_one {g : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ input, (g input).length = length input.length)
    (d s : ℕ → ℕ) {Resource : Type*} (Within : ℕ → Resource → HashChainStateForger → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource} (hds : s n₀ + 2 ≤ d n₀)
    (hWithin : Within n₀ r₀ stateEndForger) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin
      (fun adv n => ProbComp.eval (hashChainStateGame (IterateCounterexample.collapse g) d s adv n))
      Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀ stateEndForger hWithin
    (by simpa [succProbability_hashChainStateGame_collapse_eq_one hlen d s hds] using hε)

/-- **Formal `OneWay` vs `OneWayPermutation` separation for fixed-state S/KEY:** if one-way
functions exist and `s n + 2 ≤ d n` frequently, then some one-way function `f` has a finite-control
and uniform strict-PPT `HashChainStateForger` whose `hashChainStateGame f d s` success probability
is non-negligible (constructed via the `0`-query witness `stateEndForger`, which succeeds with
probability `1` whenever `s n + 2 ≤ d n`). -/
theorem exists_oneWay_not_hashChainState_secure (hOWF : ∃ g : List Bool → List Bool, OneWay g)
    {d s : ℕ → ℕ} (hds : ∃ᶠ n in Filter.atTop, s n + 2 ≤ d n) :
    ∃ f : List Bool → List Bool, OneWay f ∧ ∃ adversary : HashChainStateForger,
      (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
        ∀ n, WithinHashChainStateControl n B adversary) ∧
      IsPPTOn encHashChainStateIn encHashChainOut (fun p => adversary p.1 p.2) ∧
      ¬ Negligible fun n =>
        Game.succProbability (ProbComp.eval (hashChainStateGame f d s adversary n)) := by
  obtain ⟨g₀, hg₀⟩ := hOWF
  obtain ⟨g, _, hg, hlen, -⟩ := hg₀.exists_fixedOutputLength
  refine ⟨IterateCounterexample.collapse g, IterateCounterexample.oneWay_collapse hg,
    stateEndForger, exists_withinHashChainStateControl_stateEndForger,
    isPPTOn_stateEndForger, fun hneg => ?_⟩
  exact not_negligible_of_frequently_ge one_ne_zero
    (hds.mono fun _ hn => (succProbability_hashChainStateGame_collapse_eq_one hlen d s hn).ge)
    hneg

end Cslib.Crypto
