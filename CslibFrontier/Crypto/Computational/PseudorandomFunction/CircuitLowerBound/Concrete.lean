/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.CircuitLowerBound
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Circuit.Complexity
import CslibFrontier.Computability.Circuit.CriticalPath
import CslibFrontier.Computability.Circuit.InnerSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete security for the Boolean-PRF `2n - 2` circuit lower bound

Resource-indexed concrete counterparts of
`CslibFrontier.Crypto.Computational.PseudorandomFunction.CircuitLowerBound`, using
`Cslib.Crypto.Game.IndistinguishableWithin` and `Cslib.Crypto.Game.SuccWithin` over arbitrary
caller-supplied resource predicates `Within : ℕ → Resource → OracleDistinguisher → Prop`:

* concrete first-bit Boolean-PRF transfer (`booleanPRFRealGame` / `booleanPRFIdealGame` from
  `prfRealGame` / `prfIdealGame` via `firstBitDistinguisher`) together with asymptotic
  recoveries of `BooleanPRF` and `PseudorandomFunction`;
* explicit finite-`n` `B₂`-circuit complexity bounds
  (`prob_complexity_lt_two_mul_sub_two_le_advantage`,
  `prob_complexity_lt_two_mul_sub_two_le_of_indistinguishableWithin`, and support existence at
  fixed `5 ≤ n`) and asymptotic recovery from concrete bounds;
* explicit certified distinguishing attacks (`zeroInputDistinguisher` achieving exact advantage
  `1 / 2` in `1` query, plus exact `succProbability = 1` real-game and `evalBooleanOracle`
  separations via `isolatedVarDistinguisher` and `criticalPathDistinguisher`).

## Main definitions

* `Cslib.Crypto.zeroInputDistinguisher`: one-query Boolean-oracle distinguisher testing `f 0 = b`.

## Main results

* `Cslib.Crypto.advantage_booleanPRFRealGame_prfFirstBitEnsemble`,
  `Cslib.Crypto.indistinguishableWithin_booleanPRF_of_prf`: concrete first-bit PRF transfer.
* `Cslib.Crypto.booleanPRF_of_indistinguishableWithin`,
  `Cslib.Crypto.pseudorandomFunction_of_indistinguishableWithin`,
  `Cslib.Crypto.booleanPRF_prfFirstBitEnsemble_of_indistinguishableWithin`: concrete-to-asymptotic
  recoveries of `BooleanPRF` and `PseudorandomFunction`.
* `Cslib.Crypto.prob_complexity_lt_two_mul_sub_two_le_advantage`,
  `Cslib.Crypto.prob_complexity_lt_two_mul_sub_two_le_of_indistinguishableWithin`,
  `Cslib.Crypto.exists_mem_support_two_mul_sub_two_le_complexity_of_indistinguishableWithin`:
  concrete finite-`n` `2 * n - 2` `B₂` gate lower bounds ([FanLiYang2022], §7.1, Theorem 7.5).
* `Cslib.Crypto.isOraclePPT_zeroInputDistinguisher`,
  `Cslib.Crypto.isQueryBounded_zeroInputDistinguisher`,
  `Cslib.Crypto.advantage_booleanPRFRealGame_zeroInputDistinguisher_eq_half`,
  `Cslib.Crypto.not_indistinguishableWithin_booleanPRF_zeroInput`,
  `Cslib.Crypto.not_indistinguishableWithin_booleanPRF_of_hasIsolatedVar`,
  `Cslib.Crypto.not_indistinguishableWithin_booleanPRF_of_not_disjoint_criticalPath`,
  `Cslib.Crypto.not_succWithin_evalBooleanOracle_of_hasIsolatedVar`,
  `Cslib.Crypto.not_succWithin_evalBooleanOracle_of_not_disjoint_criticalPath`: concrete
  separations against constant, isolated-variable, and critical-path-intersecting ensembles.

## References

* [Z. Fan, J. Li, and T. Yang, *The Exact Complexity of Pseudorandom Functions and the Black-Box
  Natural Proof Barrier for Bootstrapping Results in Computational Complexity*][FanLiYang2022],
  ECCC TR21-125, Revision 1, §§4.2 and 7.1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Chapter 4.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Circuits Circuits.Boolean
open scoped BigOperators ENNReal NNReal

/-! ### Concrete first-bit PRF transfer and asymptotic recovery -/

/-- For `0 < n`, distinguishing `booleanPRFRealGame (prfFirstBitEnsemble family)` from
`booleanPRFIdealGame` with `adversary` has the exact same `Game.advantage` as distinguishing
`prfRealGame id family` from `prfIdealGame id id` with `firstBitDistinguisher adversary`. -/
theorem advantage_booleanPRFRealGame_prfFirstBitEnsemble
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : OracleDistinguisher) {n : ℕ} (hn : 0 < n) :
    Game.advantage (booleanPRFRealGame (prfFirstBitEnsemble family) adversary n)
        (booleanPRFIdealGame adversary n) =
      Game.advantage (ProbComp.eval (prfRealGame id family (firstBitDistinguisher adversary) n))
        (ProbComp.eval (prfIdealGame id id (firstBitDistinguisher adversary) n)) := by
  rw [booleanPRFRealGame_prfFirstBitEnsemble_eq hlen adversary hn,
    booleanPRFIdealGame_eq_prfIdealGame adversary hn]

/-- Concrete word-PRF `(SourceWithin, ε)`-security transfers to concrete first-bit Boolean-PRF
security at all `0 < n`, with trivial bound `1` at `n = 0`. -/
theorem indistinguishableWithin_booleanPRF_of_prf
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {SourceResource TargetResource : Type*}
    {SourceWithin : ℕ → SourceResource → OracleDistinguisher → Prop}
    {TargetWithin : ℕ → TargetResource → OracleDistinguisher → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame id family adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hsub : ∀ n r adversary, 0 < n → TargetWithin n r adversary →
      SourceWithin n (mapRes n r) (firstBitDistinguisher adversary)) :
    Game.IndistinguishableWithin (booleanPRFRealGame (prfFirstBitEnsemble family))
      booleanPRFIdealGame TargetWithin (fun n r => if n = 0 then 1 else ε n (mapRes n r)) := by
  intro n r adversary hw
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [↓reduceIte] using Game.advantage_le_one _ _
  · simp only [hn.ne', ↓reduceIte]
    rw [advantage_booleanPRFRealGame_prfFirstBitEnsemble hlen adversary hn]
    exact hprf n (mapRes n r) (firstBitDistinguisher adversary) (hsub n r adversary hn hw)

/-- Recover asymptotic `BooleanPRF D` from concrete `Game.IndistinguishableWithin` security along
any polynomial-resource family covering `IsOraclePPT encBool`. -/
theorem booleanPRF_of_indistinguishableWithin {D : ∀ n, PMF (BooleanFunction n)} {Resource : Type*}
    {Within : ℕ → Resource → OracleDistinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (PolyResource : (ℕ → Resource) → Prop)
    (hsec : Game.IndistinguishableWithin (booleanPRFRealGame D) booleanPRFIdealGame Within ε)
    (hsched : ∀ adversary, IsOraclePPT encBool adversary →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) adversary)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    BooleanPRF D :=
  Game.IndistinguishableWithin.indistinguishable PolyResource hsec hsched hneg

/-- Recover asymptotic `PseudorandomFunction family` from concrete `Game.IndistinguishableWithin`
security together with `polyTime` and `length_eq`. -/
theorem pseudorandomFunction_of_indistinguishableWithin
    {family : List Bool → List Bool → List Bool} {Resource : Type*}
    {Within : ℕ → Resource → OracleDistinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (PolyResource : (ℕ → Resource) → Prop)
    (hsec : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame id family adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      Within ε)
    (hsched : ∀ adversary, IsOraclePPT encBool adversary →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) adversary)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    PseudorandomFunction family :=
  ⟨hpoly, hlen, Game.IndistinguishableWithin.indistinguishable PolyResource hsec hsched hneg⟩

/-- Recover `BooleanPRF (prfFirstBitEnsemble family)` directly from concrete `prfRealGame` vs
`prfIdealGame` security using `firstBitDistinguisher`. -/
theorem booleanPRF_prfFirstBitEnsemble_of_indistinguishableWithin
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (hsec : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame id family adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      Within ε)
    (hsched : ∀ adversary, IsOraclePPT encBool adversary →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) adversary)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    BooleanPRF (prfFirstBitEnsemble family) := by
  refine booleanPRF_of_indistinguishableWithin PolyResource
    (indistinguishableWithin_booleanPRF_of_prf hlen hsec (fun _ r => r)
      fun _ _ adversary _ hw => hw)
    (fun adversary hadv => hsched (firstBitDistinguisher adversary)
      (isOraclePPT_firstBitDistinguisher hadv))
    fun r hr => negligible_of_eventually_le (hneg r hr) ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  simp only [hn.ne', ↓reduceIte, le_refl]

/-! ### Concrete `2 * n - 2` Boolean-circuit lower-bound transfers -/

/-- Every `n`-bit Boolean function (`2 ≤ n`) of `B₂`-complexity strictly below `2 * n - 2` is
accepted with probability `1` by either `isolatedVarDistinguisher` or
`criticalPathDistinguisher`. -/
theorem succProbability_isolatedVar_or_criticalPath_eq_one {n : ℕ} (hn : 2 ≤ n)
    {f : BooleanFunction n}
    (hlt : complexity (fullInterpretation (k := 2)) (single f) < 2 * n - 2) :
    Game.succProbability (evalBooleanOracle isolatedVarDistinguisher n f) = 1 ∨
      Game.succProbability (evalBooleanOracle criticalPathDistinguisher n f) = 1 := by
  obtain ⟨C₀, hC₀comp, hC₀size⟩ :=
    exists_computes_size_eq_complexity (I := fullInterpretation (k := 2)) (f := single f)
  obtain ⟨C, hnoDead, hCsize, heval, -⟩ := C₀.exists_noDeadGates
  have hcomp : C.Computes fullInterpretation (single f) :=
    Circuit.computes_single_iff.mpr fun z =>
      (congrFun (heval fullInterpretation z) 0).trans (Circuit.computes_single_iff.mp hC₀comp z)
  by_cases hiso : C.HasIsolatedVar
  · exact Or.inl (succProbability_isolatedVarDistinguisher_of_hasIsolatedVar (by omega) hcomp hiso)
  · have hnotDisj :
        ¬ Pairwise fun x y => Disjoint (C.criticalPath x).toFinset (C.criticalPath y).toFinset := by
      intro hdisj
      have hlb := C.two_mul_sub_two_mul_le_size C.fanInAtMost_fullSignature hnoDead hiso hdisj
      omega
    exact Or.inr
      (succProbability_criticalPathDistinguisher_of_not_disjoint_criticalPath hn hcomp hnoDead
        hnotDisj)

/-- The probability that a draw from `D n` has `B₂`-complexity strictly below `2 * n - 2` (`2 ≤ n`)
is at most the sum of the real-game acceptance probabilities of `isolatedVarDistinguisher` and
`criticalPathDistinguisher`. -/
theorem prob_complexity_lt_two_mul_sub_two_le_realGame (D : ∀ n, PMF (BooleanFunction n))
    {n : ℕ} (hn : 2 ≤ n) :
    ((PMF.map
          (fun f => decide (complexity (fullInterpretation (k := 2)) (single f) < 2 * n - 2))
          (D n))
        true).toNNReal ≤
      Game.succProbability (booleanPRFRealGame D isolatedVarDistinguisher n) +
        Game.succProbability (booleanPRFRealGame D criticalPathDistinguisher n) := by
  have hpoint :
      (PMF.map
          (fun f => decide (complexity (fullInterpretation (k := 2)) (single f) < 2 * n - 2))
          (D n))
        true ≤
      booleanPRFRealGame D isolatedVarDistinguisher n true +
        booleanPRFRealGame D criticalPathDistinguisher n true := by
    rw [PMF.map, booleanPRFRealGame, booleanPRFRealGame]
    refine Cslib.Probability.PMF.bind_apply_le_add_on_support (D n) true fun f _ => ?_
    by_cases hlt : complexity (fullInterpretation (k := 2)) (single f) < 2 * n - 2
    · simp only [Function.comp_apply, decide_eq_true hlt, PMF.pure_apply_self]
      rcases succProbability_isolatedVar_or_criticalPath_eq_one hn hlt with hiso | hcrit
      · have h1 : evalBooleanOracle isolatedVarDistinguisher n f true = 1 :=
          (ENNReal.toNNReal_eq_one_iff _).mp hiso
        exact h1 ▸ le_self_add
      · have h1 : evalBooleanOracle criticalPathDistinguisher n f true = 1 :=
          (ENNReal.toNNReal_eq_one_iff _).mp hcrit
        exact h1 ▸ le_add_self
    · simp only [Function.comp_apply, decide_eq_false hlt, PMF.pure_apply, Bool.true_eq_false,
        ↓reduceIte, zero_le]
  refine (ENNReal.toNNReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hpoint).trans_eq ?_
  exact ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- Advantage decomposition of the `2 * n - 2` `B₂`-circuit failure probability (`2 ≤ n`) before
substituting the explicit random-function bounds for `isolatedVarDistinguisher` and
`criticalPathDistinguisher`. -/
theorem prob_complexity_lt_two_mul_sub_two_le_advantage_ideal
    (D : ∀ n, PMF (BooleanFunction n)) {n : ℕ} (hn : 2 ≤ n) :
    ((PMF.map
          (fun f => decide (complexity (fullInterpretation (k := 2)) (single f) < 2 * n - 2))
          (D n))
        true).toNNReal ≤
      Game.advantage (booleanPRFRealGame D isolatedVarDistinguisher n)
          (booleanPRFIdealGame isolatedVarDistinguisher n) +
        Game.advantage (booleanPRFRealGame D criticalPathDistinguisher n)
          (booleanPRFIdealGame criticalPathDistinguisher n) +
        (Game.succProbability (booleanPRFIdealGame isolatedVarDistinguisher n) +
          Game.succProbability (booleanPRFIdealGame criticalPathDistinguisher n)) := by
  have hsplit (d : OracleDistinguisher) :
      Game.succProbability (booleanPRFRealGame D d n) ≤
        Game.advantage (booleanPRFRealGame D d n) (booleanPRFIdealGame d n) +
          Game.succProbability (booleanPRFIdealGame d n) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_add, Game.coe_advantage]
    have := le_abs_self
      ((Game.succProbability (booleanPRFRealGame D d n) : ℝ) -
        (Game.succProbability (booleanPRFIdealGame d n) : ℝ))
    linarith
  calc
    _ ≤ Game.succProbability (booleanPRFRealGame D isolatedVarDistinguisher n) +
          Game.succProbability (booleanPRFRealGame D criticalPathDistinguisher n) :=
        prob_complexity_lt_two_mul_sub_two_le_realGame D hn
    _ ≤ (Game.advantage (booleanPRFRealGame D isolatedVarDistinguisher n)
            (booleanPRFIdealGame isolatedVarDistinguisher n) +
          Game.succProbability (booleanPRFIdealGame isolatedVarDistinguisher n)) +
        (Game.advantage (booleanPRFRealGame D criticalPathDistinguisher n)
            (booleanPRFIdealGame criticalPathDistinguisher n) +
          Game.succProbability (booleanPRFIdealGame criticalPathDistinguisher n)) :=
        add_le_add (hsplit isolatedVarDistinguisher) (hsplit criticalPathDistinguisher)
    _ = _ := by ring

/-- Finite-`n` advantage form of [FanLiYang2022], Theorem 7.5 (`5 ≤ n`): for any `D`, the failure
mass below `2 * n - 2` gates is at most the sum of the distinguishing advantages of
`isolatedVarDistinguisher` and `criticalPathDistinguisher` plus the random-function slack
`n * (1 / 2) ^ n + n ^ 2 * ((1 / 2) ^ n + (7 / 8) ^ n)`. -/
theorem prob_complexity_lt_two_mul_sub_two_le_advantage (D : ∀ n, PMF (BooleanFunction n))
    {n : ℕ} (hn : 5 ≤ n) :
    ((PMF.map
          (fun f => decide (complexity (fullInterpretation (k := 2)) (single f) < 2 * n - 2))
          (D n))
        true).toNNReal ≤
      Game.advantage (booleanPRFRealGame D isolatedVarDistinguisher n)
          (booleanPRFIdealGame isolatedVarDistinguisher n) +
        Game.advantage (booleanPRFRealGame D criticalPathDistinguisher n)
          (booleanPRFIdealGame criticalPathDistinguisher n) +
        ((n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n +
          (n : ℝ≥0) ^ 2 * ((1 / 2 : ℝ≥0) ^ n + (7 / 8 : ℝ≥0) ^ n)) := by
  have hiso := succProbability_booleanPRFIdealGame_isolatedVarDistinguisher_le (n := n) (by omega)
  have hcrit := succProbability_booleanPRFIdealGame_criticalPathDistinguisher_le (n := n) hn
  exact (prob_complexity_lt_two_mul_sub_two_le_advantage_ideal D (by omega)).trans
    (add_le_add le_rfl (add_le_add hiso hcrit))

/-- Concrete `(Within, ε)`-security implies an explicit upper bound on the probability that `D n`
draws a function of `B₂`-complexity strictly below `2 * n - 2` (`5 ≤ n`). -/
theorem prob_complexity_lt_two_mul_sub_two_le_of_indistinguishableWithin
    {D : ∀ n, PMF (BooleanFunction n)} {Resource : Type*}
    {Within : ℕ → Resource → OracleDistinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hsec : Game.IndistinguishableWithin (booleanPRFRealGame D) booleanPRFIdealGame Within ε)
    {n : ℕ} (hn : 5 ≤ n) {r₁ r₂ : Resource}
    (hiso : Within n r₁ isolatedVarDistinguisher)
    (hcrit : Within n r₂ criticalPathDistinguisher) :
    ((PMF.map
          (fun f => decide (complexity (fullInterpretation (k := 2)) (single f) < 2 * n - 2))
          (D n))
        true).toNNReal ≤
      ε n r₁ + ε n r₂ +
        ((n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n +
          (n : ℝ≥0) ^ 2 * ((1 / 2 : ℝ≥0) ^ n + (7 / 8 : ℝ≥0) ^ n)) :=
  (prob_complexity_lt_two_mul_sub_two_le_advantage D hn).trans
    (add_le_add
      (add_le_add (hsec n r₁ isolatedVarDistinguisher hiso)
        (hsec n r₂ criticalPathDistinguisher hcrit))
      le_rfl)

private theorem exists_mem_support_of_pmf_decide_lt_one {α : Type*} (μ : PMF α)
    (P : α → Prop) [DecidablePred P]
    (hlt : ((PMF.map (fun a => decide (P a)) μ) true).toNNReal < 1) :
    ∃ a ∈ μ.support, ¬ P a := by
  by_contra! hall
  have hconst : PMF.map (fun a => decide (P a)) μ = PMF.pure true := by
    rw [PMF.map]
    exact PMF.bind_eq_pure_of_forall_mem_support fun a ha => by
      simp only [Function.comp_apply, decide_eq_true (hall a ha)]
  rw [hconst, PMF.pure_apply_self, ENNReal.toNNReal_one] at hlt
  exact lt_irrefl 1 hlt

/-- If the concrete `B₂`-complexity failure bound at a fixed `5 ≤ n` is strictly less than `1`, then
the support of `D n` already contains a function needing at least `2 * n - 2` gates. -/
theorem exists_mem_support_two_mul_sub_two_le_complexity_of_indistinguishableWithin
    {D : ∀ n, PMF (BooleanFunction n)} {Resource : Type*}
    {Within : ℕ → Resource → OracleDistinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hsec : Game.IndistinguishableWithin (booleanPRFRealGame D) booleanPRFIdealGame Within ε)
    {n : ℕ} (hn : 5 ≤ n) {r₁ r₂ : Resource}
    (hiso : Within n r₁ isolatedVarDistinguisher)
    (hcrit : Within n r₂ criticalPathDistinguisher)
    (hlt : ε n r₁ + ε n r₂ +
      ((n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n +
        (n : ℝ≥0) ^ 2 * ((1 / 2 : ℝ≥0) ^ n + (7 / 8 : ℝ≥0) ^ n)) < 1) :
    ∃ f ∈ (D n).support,
      2 * n - 2 ≤ complexity (fullInterpretation (k := 2)) (single f) := by
  obtain ⟨f, hf, hnot⟩ := exists_mem_support_of_pmf_decide_lt_one (D n)
    (fun f => complexity (fullInterpretation (k := 2)) (single f) < 2 * n - 2)
    ((prob_complexity_lt_two_mul_sub_two_le_of_indistinguishableWithin hsec hn hiso hcrit).trans_lt
      hlt)
  exact ⟨f, hf, Nat.le_of_not_lt hnot⟩

/-- Keyed-PRF concrete `(Within, ε)` bound on first-bit restrictions having `B₂`-complexity strictly
below `2 * n - 2` (`5 ≤ n`). -/
theorem prob_complexity_restriction_lt_two_mul_sub_two_le_of_indistinguishableWithin
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hsec : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame id family adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      Within ε)
    {n : ℕ} (hn : 5 ≤ n) {r₁ r₂ : Resource}
    (hiso : Within n r₁ (firstBitDistinguisher isolatedVarDistinguisher))
    (hcrit : Within n r₂ (firstBitDistinguisher criticalPathDistinguisher)) :
    ((PMF.map
          (fun key =>
            decide
              (complexity (fullInterpretation (k := 2))
                  (single (KabanetsCai.restriction (family key) n n)) < 2 * n - 2))
          (BitString.uniformList n))
        true).toNNReal ≤
      ε n r₁ + ε n r₂ +
        ((n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n +
          (n : ℝ≥0) ^ 2 * ((1 / 2 : ℝ≥0) ^ n + (7 / 8 : ℝ≥0) ^ n)) := by
  have hbound :=
    prob_complexity_lt_two_mul_sub_two_le_advantage (prfFirstBitEnsemble family) hn
  rw [advantage_booleanPRFRealGame_prfFirstBitEnsemble hlen isolatedVarDistinguisher (by omega),
    advantage_booleanPRFRealGame_prfFirstBitEnsemble hlen criticalPathDistinguisher (by omega)]
      at hbound
  have hmain := hbound.trans (add_le_add
    (add_le_add (hsec n r₁ (firstBitDistinguisher isolatedVarDistinguisher) hiso)
      (hsec n r₂ (firstBitDistinguisher criticalPathDistinguisher) hcrit))
    le_rfl)
  simpa only [prfFirstBitEnsemble, PMF.map_comp, Function.comp_def] using hmain

/-- If the concrete keyed-PRF complexity failure bound at a fixed `5 ≤ n` is strictly less than `1`,
there exists an `n`-bit key whose first-bit restriction needs at least `2 * n - 2` gates. -/
theorem exists_key_two_mul_sub_two_le_complexity_of_indistinguishableWithin
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hsec : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame id family adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      Within ε)
    {n : ℕ} (hn : 5 ≤ n) {r₁ r₂ : Resource}
    (hiso : Within n r₁ (firstBitDistinguisher isolatedVarDistinguisher))
    (hcrit : Within n r₂ (firstBitDistinguisher criticalPathDistinguisher))
    (hlt : ε n r₁ + ε n r₂ +
      ((n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n +
        (n : ℝ≥0) ^ 2 * ((1 / 2 : ℝ≥0) ^ n + (7 / 8 : ℝ≥0) ^ n)) < 1) :
    ∃ key : BitString n,
      2 * n - 2 ≤
        complexity (fullInterpretation (k := 2))
          (single (KabanetsCai.restriction (family (List.ofFn key)) n n)) := by
  obtain ⟨raw, hraw, hnot⟩ := exists_mem_support_of_pmf_decide_lt_one (BitString.uniformList n)
    (fun key =>
      complexity (fullInterpretation (k := 2))
        (single (KabanetsCai.restriction (family key) n n)) < 2 * n - 2)
    ((prob_complexity_restriction_lt_two_mul_sub_two_le_of_indistinguishableWithin
      hlen hsec hn hiso hcrit).trans_lt hlt)
  have hlen_raw := BitString.length_of_mem_support_uniformList hraw
  refine ⟨BitString.ofList n raw, ?_⟩
  rw [BitString.ofFn_ofList hlen_raw]
  exact Nat.le_of_not_lt hnot

/-- Concrete-to-asymptotic recovery of `BooleanPRF.negligible_complexity_lt_two_mul_sub_two` from
concrete `(Within, ε)` security along schedules admitting `isolatedVarDistinguisher` and
`criticalPathDistinguisher` with negligible concrete error. -/
theorem negligible_complexity_lt_two_mul_sub_two_of_indistinguishableWithin
    {D : ∀ n, PMF (BooleanFunction n)} {Resource : Type*}
    {Within : ℕ → Resource → OracleDistinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hsec : Game.IndistinguishableWithin (booleanPRFRealGame D) booleanPRFIdealGame Within ε)
    {r₁ r₂ : ℕ → Resource}
    (hiso : ∀ n, Within n (r₁ n) isolatedVarDistinguisher)
    (hcrit : ∀ n, Within n (r₂ n) criticalPathDistinguisher)
    (hneg₁ : Negligible (fun n => ε n (r₁ n)))
    (hneg₂ : Negligible (fun n => ε n (r₂ n))) :
    Negligible fun n =>
      ((PMF.map
          (fun f => decide (complexity (fullInterpretation (k := 2)) (single f) < 2 * n - 2))
          (D n))
        true).toNNReal := by
  have hslack : Negligible fun n =>
      Game.succProbability (booleanPRFIdealGame isolatedVarDistinguisher n) +
        Game.succProbability (booleanPRFIdealGame criticalPathDistinguisher n) :=
    negligible_booleanPRFIdealGame_isolatedVarDistinguisher.add
      negligible_booleanPRFIdealGame_criticalPathDistinguisher
  refine negligible_of_eventually_le ((hneg₁.add hneg₂).add hslack) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  refine (prob_complexity_lt_two_mul_sub_two_le_advantage_ideal D hn).trans ?_
  exact add_le_add
    (add_le_add (hsec n (r₁ n) isolatedVarDistinguisher (hiso n))
      (hsec n (r₂ n) criticalPathDistinguisher (hcrit n)))
    le_rfl

/-! ### Exact concrete distinguishing attacks refuting `IndistinguishableWithin` -/

/-- One-query distinguisher querying the all-zero `n`-bit string `List.replicate n false` and
accepting iff the first answer bit equals `b` (rejecting empty oracle replies). -/
@[expose] def zeroInputDistinguisher (b : Bool) : OracleDistinguisher :=
  fun n _ => (fun ans => ans.headD (!b) == b) <$> KabanetsCai.queryTable [List.replicate n false]

private theorem computableInPolyTime_zeroQuery :
    ComputableInPolyTime (fun p : ℕ × List Bool => [List.replicate p.1 false])
      (encProd encUnary encBits) (encList encBits) :=
  ((ComputableInPolyTime.bitsReplicate false).comp
    (ComputableInPolyTime.fst encUnary encBits)).cons' (.const [])

private theorem computableInPolyTime_checkZero (b : Bool) :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2.headD (!b) == b)
      (encProd (encProd encUnary encBits) encBits) encBool :=
  ((ComputableInPolyTime.headD (encA := encBool) (encL := encBits) (!b)).comp
    (ComputableInPolyTime.snd (encProd encUnary encBits) encBits)).beq (.const b)

/-- `zeroInputDistinguisher b` is a uniform strict oracle-PPT adversary. -/
theorem isOraclePPT_zeroInputDistinguisher (b : Bool) :
    IsOraclePPT encBool (zeroInputDistinguisher b) := by
  have hq := computableInPolyTime_zeroQuery
  have hc := computableInPolyTime_checkZero b
  ppt [zeroInputDistinguisher]

/-- `zeroInputDistinguisher b` makes at most `1` external oracle query on every run. -/
theorem isQueryBounded_zeroInputDistinguisher (b : Bool) (n : ℕ) (aux : List Bool) :
    (zeroInputDistinguisher b n aux).IsQueryBounded 1 := by
  rw [zeroInputDistinguisher, KabanetsCai.queryTable, List.length_singleton]
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
  dsimp only [OracleComp.iterate, KabanetsCai.queryTableStep, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, List.nil_append]
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
  exact ProbOracleComp.IsQueryBounded.query ((), List.replicate n false)

private theorem evalBooleanOracle_zeroInputDistinguisher (b : Bool) (n : ℕ)
    (f : BooleanFunction n) :
    evalBooleanOracle (zeroInputDistinguisher b) n f =
      PMF.pure (decide (f (BitString.ofList n (List.replicate n false)) = b)) := by
  rw [evalBooleanOracle, ProbOracleComp.run, zeroInputDistinguisher, OracleComp.interpret_map,
    KabanetsCai.interpret_queryTable (m := ProbComp) ProbComp.unifFin (booleanOracle n f)
      [List.replicate n false]]
  simp only [map_pure, ProbComp.eval_pure, List.map_cons, List.map_nil, booleanOracle,
    List.length_replicate, ↓reduceIte, List.headD_cons, beq_eq_decide]
  rfl

/-- In the ideal Boolean-PRF game, `zeroInputDistinguisher b` accepts with exact probability
`1 / 2` for every parameter `n : ℕ`. -/
theorem succProbability_booleanPRFIdealGame_zeroInputDistinguisher (b : Bool) (n : ℕ) :
    Game.succProbability (booleanPRFIdealGame (zeroInputDistinguisher b) n) = (1 / 2 : ℝ≥0) := by
  let x₀ := BitString.ofList n (List.replicate n false)
  let flip : BooleanFunction n → BooleanFunction n := fun f => Function.update f x₀ (!f x₀)
  have hflipInv : Function.Involutive flip := fun f => by
    ext x
    by_cases hx : x = x₀
    · subst hx; simp only [flip, Function.update_self, Bool.not_not]
    · simp only [flip, Function.update_of_ne hx]
  have hfun :
      evalBooleanOracle (zeroInputDistinguisher b) n = fun f => PMF.pure (decide (f x₀ = b)) :=
    funext (evalBooleanOracle_zeroInputDistinguisher b n)
  have hid :
      booleanPRFIdealGame (zeroInputDistinguisher b) n =
        (Cslib.Probability.PMF.uniformOfFintype (BooleanFunction n)).map
          (fun f => decide (f x₀ = b)) := by
    rw [booleanPRFIdealGame, hfun]
    rfl
  let e : {f : BooleanFunction n // f x₀ = b} ≃ {f : BooleanFunction n // f x₀ = !b} :=
    ⟨fun f => ⟨flip f.val, by simp only [flip, Function.update_self, f.property]⟩,
     fun g => ⟨flip g.val, by simp only [flip, Function.update_self, g.property, Bool.not_not]⟩,
     fun f => Subtype.ext (hflipInv f.val), fun g => Subtype.ext (hflipInv g.val)⟩
  have hneNot : ∀ f : BooleanFunction n, (¬ f x₀ = b) ↔ f x₀ = !b := by
    intro f; cases b <;> cases h : f x₀ <;> decide
  have hpart : Fintype.card {f : BooleanFunction n // f x₀ = b} +
      Fintype.card {f : BooleanFunction n // f x₀ = !b} = Fintype.card (BooleanFunction n) := by
    have h1 := Finset.card_filter_add_card_filter_not
      (p := fun f : BooleanFunction n => f x₀ = b) (s := Finset.univ)
    rw [Finset.filter_congr (fun f _ => hneNot f), Finset.card_univ] at h1
    simpa only [Fintype.card_subtype] using h1
  have hcard : 2 * Nat.card {f : BooleanFunction n // decide (f x₀ = b) = true} =
      Fintype.card (BooleanFunction n) := by
    have heqb : {f : BooleanFunction n // decide (f x₀ = b) = true} ≃
        {f : BooleanFunction n // f x₀ = b} :=
      Equiv.subtypeEquivRight fun _ => decide_eq_true_iff
    rw [Nat.card_congr heqb, Nat.card_eq_fintype_card, two_mul, ← hpart, ← Fintype.card_congr e]
  have hneNat : Nat.card {f : BooleanFunction n // decide (f x₀ = b) = true} ≠ 0 := by
    have : Nonempty {f : BooleanFunction n // decide (f x₀ = b) = true} :=
      ⟨⟨fun _ => b, decide_eq_true rfl⟩⟩
    exact Nat.card_pos.ne'
  have hne : (Nat.card {f : BooleanFunction n // decide (f x₀ = b) = true} : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr hneNat
  rw [Game.succProbability, hid, Cslib.Probability.PMF.uniformOfFintype_map_apply,
    ENNReal.toNNReal_div, ENNReal.toNNReal_natCast, ENNReal.toNNReal_natCast, ← hcard, Nat.cast_mul,
    Nat.cast_ofNat, mul_comm (2 : ℝ≥0), div_mul_eq_div_div, div_self hne]

/-- Whenever every function in `(D n).support` maps the all-zero `n`-bit string to `b`,
`zeroInputDistinguisher b` achieves exact distinguishing advantage `1 / 2` in `1` query. -/
theorem advantage_booleanPRFRealGame_zeroInputDistinguisher_eq_half
    {D : ∀ n, PMF (BooleanFunction n)} {n : ℕ} (b : Bool)
    (hconst : ∀ f ∈ (D n).support, f (BitString.ofList n (List.replicate n false)) = b) :
    Game.advantage (booleanPRFRealGame D (zeroInputDistinguisher b) n)
        (booleanPRFIdealGame (zeroInputDistinguisher b) n) = (1 / 2 : ℝ≥0) := by
  have hreal : booleanPRFRealGame D (zeroInputDistinguisher b) n = PMF.pure true := by
    rw [booleanPRFRealGame]
    refine PMF.bind_eq_pure_of_forall_mem_support fun f hf => ?_
    rw [evalBooleanOracle_zeroInputDistinguisher, hconst f hf, decide_eq_true rfl]
  have hsreal : Game.succProbability (booleanPRFRealGame D (zeroInputDistinguisher b) n) = 1 := by
    simp only [hreal, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  apply NNReal.coe_injective
  rw [Game.coe_advantage, hsreal, succProbability_booleanPRFIdealGame_zeroInputDistinguisher]
  norm_num

/-- Concrete `1`-query refutation of `Game.IndistinguishableWithin` for any ensemble `D` whose
support evaluates to `b` on `0^n`, whenever `Within n r (zeroInputDistinguisher b)` and
`ε n r < 1 / 2`. -/
theorem not_indistinguishableWithin_booleanPRF_zeroInput
    {D : ∀ n, PMF (BooleanFunction n)} {Resource : Type*}
    {Within : ℕ → Resource → OracleDistinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (b : Bool)
    (hw : Within n r (zeroInputDistinguisher b))
    (hconst : ∀ f ∈ (D n).support, f (BitString.ofList n (List.replicate n false)) = b)
    (hlt : ε n r < (1 / 2 : ℝ≥0)) :
    ¬ Game.IndistinguishableWithin (booleanPRFRealGame D) booleanPRFIdealGame Within ε := by
  intro hsec
  have hle := hsec n r (zeroInputDistinguisher b) hw
  rw [advantage_booleanPRFRealGame_zeroInputDistinguisher_eq_half b hconst] at hle
  exact (not_le_of_gt hlt) hle

private theorem sub_le_advantage_of_succProbability_eq_one {g1 g2 : Game} {q : ℝ≥0}
    (h1 : Game.succProbability g1 = 1) (h2 : Game.succProbability g2 ≤ q) :
    1 - q ≤ Game.advantage g1 g2 := by
  rw [tsub_le_iff_right, ← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_add, Game.coe_advantage]
  have h1' : (Game.succProbability g1 : ℝ) = 1 := by simp only [h1, NNReal.coe_one]
  have h2' : (Game.succProbability g2 : ℝ) ≤ q := NNReal.coe_le_coe.mpr h2
  have := le_abs_self ((Game.succProbability g1 : ℝ) - (Game.succProbability g2 : ℝ))
  linarith

private theorem succProbability_bind_eq_one_of_support {α : Type*} (μ : PMF α) (g : α → Game)
    (h : ∀ a ∈ μ.support, Game.succProbability (g a) = 1) :
    Game.succProbability (μ.bind g) = 1 := by
  rw [Game.succProbability, PMF.bind_apply]
  have hsum : (∑' a : α, μ a * g a true) = ∑' a : α, μ a := by
    refine tsum_congr fun a => ?_
    by_cases ha : μ a = 0
    · simp only [ha, zero_mul]
    · have h1 : g a true = 1 := (ENNReal.toNNReal_eq_one_iff _).mp (h a ha)
      rw [h1, mul_one]
  rw [hsum, μ.tsum_coe, ENNReal.toNNReal_one]

/-- Every ensemble supported on functions with an isolated coordinate (`1 ≤ n`) makes
`isolatedVarDistinguisher` accept with exact probability `1` in `booleanPRFRealGame`. -/
theorem succProbability_booleanPRFRealGame_isolatedVar_eq_one
    {D : ∀ n, PMF (BooleanFunction n)} {n : ℕ} (hn : 1 ≤ n)
    (hiso : ∀ f ∈ (D n).support, ∃ C : Circuit (fullSignature 2 Bool) n 1,
      C.Computes fullInterpretation (single f) ∧ C.HasIsolatedVar) :
    Game.succProbability (booleanPRFRealGame D isolatedVarDistinguisher n) = 1 :=
  succProbability_bind_eq_one_of_support (D n) _ fun f hf => by
    obtain ⟨C, hcomp, hi⟩ := hiso f hf
    exact succProbability_isolatedVarDistinguisher_of_hasIsolatedVar hn hcomp hi

/-- Refute concrete `Game.IndistinguishableWithin` for any ensemble supported on functions with an
isolated variable (`2 ≤ n`), whenever `Within n r isolatedVarDistinguisher` and
`ε n r < 1 - n * (1 / 2) ^ n`. -/
theorem not_indistinguishableWithin_booleanPRF_of_hasIsolatedVar
    {D : ∀ n, PMF (BooleanFunction n)} {Resource : Type*}
    {Within : ℕ → Resource → OracleDistinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} (hn : 2 ≤ n) {r : Resource}
    (hw : Within n r isolatedVarDistinguisher)
    (hiso : ∀ f ∈ (D n).support, ∃ C : Circuit (fullSignature 2 Bool) n 1,
      C.Computes fullInterpretation (single f) ∧ C.HasIsolatedVar)
    (hlt : ε n r < 1 - (n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n) :
    ¬ Game.IndistinguishableWithin
      (booleanPRFRealGame D) booleanPRFIdealGame Within ε := fun hsec =>
  (not_le_of_gt hlt)
    ((sub_le_advantage_of_succProbability_eq_one
      (succProbability_booleanPRFRealGame_isolatedVar_eq_one (by omega) hiso)
      (succProbability_booleanPRFIdealGame_isolatedVarDistinguisher_le hn)).trans
      (hsec n r isolatedVarDistinguisher hw))

/-- Every ensemble supported on functions computed by `NoDeadGates` circuits with non-disjoint
critical paths (`2 ≤ n`) makes `criticalPathDistinguisher` accept with exact probability `1`. -/
theorem succProbability_booleanPRFRealGame_criticalPath_eq_one
    {D : ∀ n, PMF (BooleanFunction n)} {n : ℕ} (hn : 2 ≤ n)
    (hcrit : ∀ f ∈ (D n).support, ∃ C : Circuit (fullSignature 2 Bool) n 1,
      C.Computes fullInterpretation (single f) ∧ C.NoDeadGates ∧
      ¬ Pairwise fun x y => Disjoint (C.criticalPath x).toFinset (C.criticalPath y).toFinset) :
    Game.succProbability (booleanPRFRealGame D criticalPathDistinguisher n) = 1 :=
  succProbability_bind_eq_one_of_support (D n) _ fun f hf => by
    obtain ⟨C, hcomp, hnd, hndisj⟩ := hcrit f hf
    exact succProbability_criticalPathDistinguisher_of_not_disjoint_criticalPath
      hn hcomp hnd hndisj

/-- Refute concrete `Game.IndistinguishableWithin` for any ensemble supported on `NoDeadGates`
circuits with intersecting critical paths (`5 ≤ n`), whenever
`Within n r criticalPathDistinguisher` and `ε n r < 1 - n ^ 2 * ((1 / 2) ^ n + (7 / 8) ^ n)`. -/
theorem not_indistinguishableWithin_booleanPRF_of_not_disjoint_criticalPath
    {D : ∀ n, PMF (BooleanFunction n)} {Resource : Type*}
    {Within : ℕ → Resource → OracleDistinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} (hn : 5 ≤ n) {r : Resource}
    (hw : Within n r criticalPathDistinguisher)
    (hcrit : ∀ f ∈ (D n).support, ∃ C : Circuit (fullSignature 2 Bool) n 1,
      C.Computes fullInterpretation (single f) ∧ C.NoDeadGates ∧
      ¬ Pairwise fun x y => Disjoint (C.criticalPath x).toFinset (C.criticalPath y).toFinset)
    (hlt : ε n r <
      1 - (n : ℝ≥0) ^ 2 * ((1 / 2 : ℝ≥0) ^ n + (7 / 8 : ℝ≥0) ^ n)) :
    ¬ Game.IndistinguishableWithin
      (booleanPRFRealGame D) booleanPRFIdealGame Within ε := fun hsec =>
  (not_le_of_gt hlt)
    ((sub_le_advantage_of_succProbability_eq_one
      (succProbability_booleanPRFRealGame_criticalPath_eq_one (by omega) hcrit)
      (succProbability_booleanPRFIdealGame_criticalPathDistinguisher_le hn)).trans
      (hsec n r criticalPathDistinguisher hw))

/-- Exact `= 1` `Game.SuccWithin` refutation of `evalBooleanOracle` on a function family `f` whose
level-`n` member is computed by a circuit with an isolated coordinate (`1 ≤ n`). -/
theorem not_succWithin_evalBooleanOracle_of_hasIsolatedVar {n : ℕ} (hn : 1 ≤ n)
    {f : ∀ k, BooleanFunction k} {C : Circuit (fullSignature 2 Bool) n 1}
    (hcomp : C.Computes fullInterpretation (single (f n))) (hiso : C.HasIsolatedVar)
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} {r : Resource}
    (hw : Within n r isolatedVarDistinguisher) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (fun adversary k => evalBooleanOracle adversary k (f k)) Within ε := by
  intro hsec
  have hle := hsec n r isolatedVarDistinguisher hw
  rw [succProbability_isolatedVarDistinguisher_of_hasIsolatedVar hn hcomp hiso] at hle
  exact (not_le_of_gt hlt) hle

/-- Exact `= 1` `Game.SuccWithin` refutation of `evalBooleanOracle` on a function family `f` whose
level-`n` member is computed by a `NoDeadGates` circuit with intersecting critical paths
(`2 ≤ n`). -/
theorem not_succWithin_evalBooleanOracle_of_not_disjoint_criticalPath {n : ℕ} (hn : 2 ≤ n)
    {f : ∀ k, BooleanFunction k} {C : Circuit (fullSignature 2 Bool) n 1}
    (hcomp : C.Computes fullInterpretation (single (f n))) (hnoDead : C.NoDeadGates)
    (hnotDisj :
      ¬ Pairwise fun x y => Disjoint (C.criticalPath x).toFinset (C.criticalPath y).toFinset)
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} {r : Resource}
    (hw : Within n r criticalPathDistinguisher) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (fun adversary k => evalBooleanOracle adversary k (f k)) Within ε := by
  intro hsec
  have hle := hsec n r criticalPathDistinguisher hw
  rw [succProbability_criticalPathDistinguisher_of_not_disjoint_criticalPath hn hcomp hnoDead
    hnotDisj] at hle
  exact (not_le_of_gt hlt) hle

end Cslib.Crypto
