/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.CircuitLowerBound
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete security for the Boolean-PRF `2n - 2` circuit lower bound

Resource-indexed concrete counterparts of
`CslibFrontier.Crypto.Computational.PseudorandomFunction.CircuitLowerBound`, using
`Cslib.Crypto.Game.IndistinguishableWithin`:

* **Concrete first-bit PRF transfer**: `indistinguishableWithin_booleanPRF_withinQueries_of_prf`
  transfers any `q`-query `Game.WithinQueries` bound for `prfRealGame id family` to
  `booleanPRFRealGame (prfFirstBitEnsemble family)` using `isQueryBounded_firstBitDistinguisher`
  (wrapping the conditional generic-`Within` step `indistinguishableWithin_booleanPRF_of_prf`). Note
  that `Game.WithinQueries` leaves runtime unbounded, so keyed length-preserving word PRFs with
  `n`-bit keys are only non-trivial for `q ≤ 1`, whereas Boolean ensembles `D` admit unbounded-time
  query-bounded instantiations (such as uniform or `4 * n ^ 3`-wise independent functions).
* **Finite-`n` `B₂`-circuit complexity bounds**: the unconditional advantage inequality
  `prob_complexity_lt_two_mul_sub_two_le_advantage` (`5 ≤ n`), query-bounded lower bounds
  `prob_complexity_lt_two_mul_sub_two_le_withinQueries` and
  `exists_mem_support_two_mul_sub_two_le_complexity_withinQueries` (discharging query counts via
  `isQueryBounded_isolatedVarDistinguisher` and `isQueryBounded_criticalPathDistinguisher`), and
  their conditional generic-`Within` steps. Note that the `criticalPathDistinguisher` ideal-game
  slack `n ^ 2 * ((1 / 2) ^ n + (7 / 8) ^ n)` drops below `1` only for `n ≥ 62` (`≈ 0.976` at
  `n = 62`, compared to `≈ 13.604` at `n = 5`).
* **Exact concrete distinguishing attacks**: `zeroInputDistinguisher` (querying `List.replicate n
  false` once, genuinely rejecting empty oracle replies, and achieving advantage `1 / 2`) together
  with subtraction-free positive additive advantage lower bounds and `Game.WithinQueries`
  refutations via `isolatedVarDistinguisher` (`2 * n ^ 2` queries) and
  `criticalPathDistinguisher` (`4 * n ^ 3` queries, non-trivial for `n ≥ 62`).

## Main definitions

* `Cslib.Crypto.zeroInputDistinguisher`: one-query Boolean-oracle distinguisher testing `f 0 = b`.

## Main results

* `Cslib.Crypto.indistinguishableWithin_booleanPRF_of_prf`,
  `Cslib.Crypto.indistinguishableWithin_booleanPRF_withinQueries_of_prf`: conditional and
  `Game.WithinQueries` first-bit PRF transfers.
* `Cslib.Crypto.prob_complexity_lt_two_mul_sub_two_le_advantage`,
  `Cslib.Crypto.prob_complexity_lt_two_mul_sub_two_le_of_indistinguishableWithin`,
  `Cslib.Crypto.prob_complexity_lt_two_mul_sub_two_le_withinQueries`,
  `Cslib.Crypto.exists_mem_support_two_mul_sub_two_le_complexity_of_indistinguishableWithin`,
  `Cslib.Crypto.exists_mem_support_two_mul_sub_two_le_complexity_withinQueries`: finite-`n`
  `2 * n - 2` `B₂` gate lower bounds ([FanLiYang2022], §7.1, Theorem 7.5; non-vacuous at
  `n ≥ 62`).
* `Cslib.Crypto.isOraclePPT_zeroInputDistinguisher`,
  `Cslib.Crypto.isQueryBounded_zeroInputDistinguisher`,
  `Cslib.Crypto.succProbability_booleanPRFIdealGame_zeroInputDistinguisher`,
  `Cslib.Crypto.advantage_booleanPRFRealGame_zeroInputDistinguisher_eq_half`: exact `1`-query
  zero-input attack.
* `Cslib.Crypto.succProbability_booleanPRFRealGame_isolatedVar_eq_one`,
  `Cslib.Crypto.one_le_advantage_booleanPRFRealGame_isolatedVar_add`,
  `Cslib.Crypto.not_indistinguishableWithin_withinQueries_booleanPRF_of_hasIsolatedVar`,
  `Cslib.Crypto.succProbability_booleanPRFRealGame_criticalPath_eq_one`,
  `Cslib.Crypto.one_le_advantage_booleanPRFRealGame_criticalPath_add`,
  `Cslib.Crypto.not_indistinguishableWithin_withinQueries_booleanPRF_of_not_disjoint_criticalPath`:
  concrete separations against isolated-variable and critical-path-intersecting ensembles.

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

/-! ### Concrete first-bit PRF transfer -/

/-- Conditional step (not an unconditional PRF reduction): given caller-supplied `hsub` showing
that `TargetWithin n r adversary` transfers through `firstBitDistinguisher` to
`SourceWithin n (mapRes n r)`, any `(SourceWithin, ε)`-indistinguishability of `prfRealGame`
against `prfIdealGame` yields `(TargetWithin, if n = 0 then 1 else ε n (mapRes n r))`-security for
`booleanPRFRealGame (prfFirstBitEnsemble family)`. -/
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
  · simp only [hn.ne', ↓reduceIte, booleanPRFRealGame_prfFirstBitEnsemble_eq hlen adversary hn,
      booleanPRFIdealGame_eq_prfIdealGame adversary hn]
    exact hprf n (mapRes n r) (firstBitDistinguisher adversary) (hsub n r adversary hn hw)

/-- Query-bounded concrete first-bit PRF transfer (`Game.WithinQueries`): every `q`-query bound
`ε n q` on `prfRealGame id family` transfers verbatim to
`booleanPRFRealGame (prfFirstBitEnsemble family)` at every `0 < n` (and `1` at `n = 0`) using
`isQueryBounded_firstBitDistinguisher`. -/
theorem indistinguishableWithin_booleanPRF_withinQueries_of_prf
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame id family adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      Game.WithinQueries ε) :
    Game.IndistinguishableWithin (booleanPRFRealGame (prfFirstBitEnsemble family))
      booleanPRFIdealGame Game.WithinQueries (fun n q => if n = 0 then 1 else ε n q) :=
  indistinguishableWithin_booleanPRF_of_prf hlen hprf (fun _ q => q) fun _ _ _ _ hw =>
    isQueryBounded_firstBitDistinguisher hw

/-! ### Finite-`n` `2 * n - 2` `B₂`-circuit lower bounds -/

/-- Unconditional finite-`n` advantage inequality (`5 ≤ n`): for any `D`, the probability of
drawing a function of `B₂`-complexity strictly below `2 * n - 2` is at most the sum of the
distinguishing advantages of `isolatedVarDistinguisher` and `criticalPathDistinguisher` plus the
explicit random-function slack `n * (1 / 2) ^ n + n ^ 2 * ((1 / 2) ^ n + (7 / 8) ^ n)`. The slack
is smaller than `1` only once `n ≥ 62`. -/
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

/-- Conditional step (not the cited [FanLiYang2022] Theorem 7.5 endpoint): given caller-supplied
`Within` membership hypotheses `hiso` and `hcrit` for `isolatedVarDistinguisher` and
`criticalPathDistinguisher`, `(Within, ε)`-security implies the explicit finite-`n` `B₂`-complexity
failure bound (`5 ≤ n`, non-trivial for `n ≥ 62`). -/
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

/-- Query-bounded concrete `B₂`-complexity failure bound (`5 ≤ n`): every
`(Game.WithinQueries, ε)`-indistinguishable Boolean ensemble has failure probability below
`2 * n - 2` gates bounded by
`ε n (2 * n ^ 2) + ε n (4 * n ^ 3) + (n * (1 / 2) ^ n + n ^ 2 * ((1 / 2) ^ n + (7 / 8) ^ n))`
(non-trivial once `n ≥ 62`). -/
theorem prob_complexity_lt_two_mul_sub_two_le_withinQueries
    {D : ∀ n, PMF (BooleanFunction n)} {ε : ℕ → ℕ → ℝ≥0}
    (hsec : Game.IndistinguishableWithin (booleanPRFRealGame D) booleanPRFIdealGame
      Game.WithinQueries ε)
    {n : ℕ} (hn : 5 ≤ n) :
    ((PMF.map
          (fun f => decide (complexity (fullInterpretation (k := 2)) (single f) < 2 * n - 2))
          (D n))
        true).toNNReal ≤
      ε n (2 * n ^ 2) + ε n (4 * n ^ 3) +
        ((n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n +
          (n : ℝ≥0) ^ 2 * ((1 / 2 : ℝ≥0) ^ n + (7 / 8 : ℝ≥0) ^ n)) :=
  prob_complexity_lt_two_mul_sub_two_le_of_indistinguishableWithin hsec hn
    (isQueryBounded_isolatedVarDistinguisher n [])
    (isQueryBounded_criticalPathDistinguisher n [])

/-- Conditional step (not the cited [FanLiYang2022] Theorem 7.5 endpoint): given caller-supplied
`Within` membership hypotheses `hiso` and `hcrit`, if the finite-`n` failure bound (`5 ≤ n`,
requiring `n ≥ 62` to drop below `1`) is strictly less than `1`, then `(D n).support` contains a
function needing at least `2 * n - 2` gates. -/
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
      2 * n - 2 ≤ complexity (fullInterpretation (k := 2)) (single f) :=
  exists_mem_support_two_mul_sub_two_le_complexity_of_lt_one
    ((prob_complexity_lt_two_mul_sub_two_le_of_indistinguishableWithin hsec hn hiso hcrit).trans_lt
      hlt)

/-- Query-bounded concrete `2 * n - 2` `B₂` gate lower bound ([FanLiYang2022], §7.1, Theorem 7.5,
finite `n ≥ 5`; non-vacuous for `n ≥ 62`): if `D` is `(Game.WithinQueries, ε)`-indistinguishable
from uniform and the `(2 * n ^ 2, 4 * n ^ 3)`-query failure bound at `n` is strictly less than
`1`, then `(D n).support` contains a function needing at least `2 * n - 2` gates. -/
theorem exists_mem_support_two_mul_sub_two_le_complexity_withinQueries
    {D : ∀ n, PMF (BooleanFunction n)} {ε : ℕ → ℕ → ℝ≥0}
    (hsec : Game.IndistinguishableWithin (booleanPRFRealGame D) booleanPRFIdealGame
      Game.WithinQueries ε)
    {n : ℕ} (hn : 5 ≤ n)
    (hlt : ε n (2 * n ^ 2) + ε n (4 * n ^ 3) +
      ((n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n +
        (n : ℝ≥0) ^ 2 * ((1 / 2 : ℝ≥0) ^ n + (7 / 8 : ℝ≥0) ^ n)) < 1) :
    ∃ f ∈ (D n).support,
      2 * n - 2 ≤ complexity (fullInterpretation (k := 2)) (single f) :=
  exists_mem_support_two_mul_sub_two_le_complexity_of_indistinguishableWithin hsec hn
    (isQueryBounded_isolatedVarDistinguisher n [])
    (isQueryBounded_criticalPathDistinguisher n []) hlt

/-! ### Exact concrete distinguishing attacks and separations -/

/-- One-query distinguisher querying `List.replicate n false` and accepting iff the oracle returns
a nonempty reply whose first bit equals `b` (rejecting empty oracle replies `[]`). -/
@[expose] def zeroInputDistinguisher (b : Bool) : OracleDistinguisher :=
  fun n _ =>
    (fun reply => reply.headD (!b) == b) <$>
      (List.take 1 <$> ProbOracleComp.query ((), List.replicate n false))

/-- `zeroInputDistinguisher b` is a uniform strict oracle-PPT adversary. -/
theorem isOraclePPT_zeroInputDistinguisher (b : Bool) :
    IsOraclePPT encBool (zeroInputDistinguisher b) := by
  have hq : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 false)
      (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp (ComputableInPolyTime.fst encUnary encBits)
  have hlim : ComputableInPolyTime (fun _ : ℕ × List Bool => 1)
      (encProd encUnary encBits) encUnary :=
    ComputableInPolyTime.const 1
  have hout : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => p.2.headD (!b) == b)
      (encProd (encProd encUnary encBits) encBits) encBool :=
    ((ComputableInPolyTime.headD (encA := encBool) (encL := encBits) (!b)).comp
      (ComputableInPolyTime.snd (encProd encUnary encBits) encBits)).beq (.const b)
  unfold zeroInputDistinguisher
  exact ((IsOraclePPTOn.query_take () hq hlim).map_with hout).isOraclePPT

/-- `zeroInputDistinguisher b` makes at most `1` external oracle query on every run. -/
theorem isQueryBounded_zeroInputDistinguisher (b : Bool) (n : ℕ) (aux : List Bool) :
    (zeroInputDistinguisher b n aux).IsQueryBounded 1 := by
  simpa only [zeroInputDistinguisher, ProbOracleComp.IsQueryBounded,
    OracleComp.isCostBounded_map_iff] using
    ProbOracleComp.IsQueryBounded.query ((), List.replicate n false)

private theorem evalBooleanOracle_zeroInputDistinguisher (b : Bool) (n : ℕ)
    (f : BooleanFunction n) :
    evalBooleanOracle (zeroInputDistinguisher b) n f =
      PMF.pure (decide (f (BitString.ofList n (List.replicate n false)) = b)) := by
  simp only [evalBooleanOracle, ProbOracleComp.run, zeroInputDistinguisher,
    OracleComp.interpret_map, ProbOracleComp.interpret_query, map_pure, booleanOracle,
    List.length_replicate, ↓reduceIte, List.take_succ_cons, List.take_zero, List.headD_cons,
    beq_eq_decide, ProbComp.eval_pure]
  rfl

/-- In the ideal Boolean-PRF game, `zeroInputDistinguisher b` accepts with exact probability
`1 / 2` for every parameter `n : ℕ`. -/
theorem succProbability_booleanPRFIdealGame_zeroInputDistinguisher (b : Bool) (n : ℕ) :
    Game.succProbability (booleanPRFIdealGame (zeroInputDistinguisher b) n) = (1 / 2 : ℝ≥0) := by
  let x₀ := BitString.ofList n (List.replicate n false)
  have hlaw : booleanPRFIdealGame (zeroInputDistinguisher b) n = PMF.uniformOfFintype Bool := by
    rw [booleanPRFIdealGame, show evalBooleanOracle (zeroInputDistinguisher b) n =
        fun f => PMF.pure (decide (f x₀ = b)) from
      funext (evalBooleanOracle_zeroInputDistinguisher b n)]
    change (PMF.uniformOfFintype (BooleanFunction n)).map (fun f => decide (f x₀ = b)) = _
    rw [show (fun f : BooleanFunction n => decide (f x₀ = b)) =
        (fun bit => decide (bit = b)) ∘ (fun f => f x₀) from rfl,
      ← PMF.map_comp, ← PMF.pi_uniformOfFintype, PMF.pi_map_eval]
    cases b
    · rw [show (fun bit => decide (bit = false)) = Bool.not from by funext x; cases x <;> rfl]
      exact PMF.uniformOfFintype_map_equiv Bool.involutive_not.toPerm
    · rw [show (fun bit => decide (bit = true)) = id from by funext x; cases x <;> rfl]
      exact PMF.map_id _
  rw [Game.succProbability, hlaw, PMF.uniformOfFintype_apply]
  norm_num [ENNReal.toNNReal_ofNat]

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

private theorem succProbability_bind_eq_one {α : Type*} (μ : PMF α) (g : α → Game)
    (h : ∀ a ∈ μ.support, Game.succProbability (g a) = 1) :
    Game.succProbability (μ.bind g) = 1 := by
  have h1 : (1 : ℝ≥0∞) ≤ (μ.bind g) true :=
    PMF.le_bind_apply_on_support μ fun a ha =>
      ((ENNReal.toNNReal_eq_one_iff _).mp (h a ha)).ge
  exact le_antisymm (Game.succProbability_le_one _)
    (by simpa only [Game.succProbability, ENNReal.toNNReal_one] using
      ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) h1)

/-- Every ensemble supported on functions with an isolated coordinate (`1 ≤ n`) makes
`isolatedVarDistinguisher` accept with exact probability `1` in `booleanPRFRealGame`. -/
theorem succProbability_booleanPRFRealGame_isolatedVar_eq_one
    {D : ∀ n, PMF (BooleanFunction n)} {n : ℕ} (hn : 1 ≤ n)
    (hiso : ∀ f ∈ (D n).support, ∃ C : Circuit (fullSignature 2 Bool) n 1,
      C.Computes fullInterpretation (single f) ∧ C.HasIsolatedVar) :
    Game.succProbability (booleanPRFRealGame D isolatedVarDistinguisher n) = 1 :=
  succProbability_bind_eq_one (D n) _ fun f hf => by
    obtain ⟨C, hcomp, hi⟩ := hiso f hf
    exact succProbability_isolatedVarDistinguisher_of_hasIsolatedVar hn hcomp hi

private theorem one_le_advantage_add_of_succProbability {g₁ g₂ : Game} {q : ℝ≥0}
    (h1 : Game.succProbability g₁ = 1) (h2 : Game.succProbability g₂ ≤ q) :
    1 ≤ Game.advantage g₁ g₂ + q := by
  calc
    (1 : ℝ≥0) = Game.succProbability g₁ := h1.symm
    _ ≤ Game.succProbability g₂ + Game.advantage g₁ g₂ :=
      Game.succProbability_le_add_of_advantage_le le_rfl
    _ ≤ Game.advantage g₁ g₂ + q := by
      rw [add_comm]
      exact add_le_add le_rfl h2

/-- Subtraction-free advantage lower bound for isolated-variable ensembles (`2 ≤ n`):
`1 ≤ Adv(isolatedVarDistinguisher) + n * (1 / 2) ^ n`. -/
theorem one_le_advantage_booleanPRFRealGame_isolatedVar_add
    {D : ∀ n, PMF (BooleanFunction n)} {n : ℕ} (hn : 2 ≤ n)
    (hiso : ∀ f ∈ (D n).support, ∃ C : Circuit (fullSignature 2 Bool) n 1,
      C.Computes fullInterpretation (single f) ∧ C.HasIsolatedVar) :
    1 ≤ Game.advantage (booleanPRFRealGame D isolatedVarDistinguisher n)
        (booleanPRFIdealGame isolatedVarDistinguisher n) +
      (n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n :=
  one_le_advantage_add_of_succProbability
    (succProbability_booleanPRFRealGame_isolatedVar_eq_one (by omega) hiso)
    (succProbability_booleanPRFIdealGame_isolatedVarDistinguisher_le hn)

/-- Query-bounded refutation of `Game.IndistinguishableWithin _ _ Game.WithinQueries ε` for
any ensemble supported on functions with an isolated coordinate (`2 ≤ n`), under the
subtraction-free budget hypothesis `ε n (2 * n ^ 2) + n * (1 / 2) ^ n < 1`. -/
theorem not_indistinguishableWithin_withinQueries_booleanPRF_of_hasIsolatedVar
    {D : ∀ n, PMF (BooleanFunction n)} {ε : ℕ → ℕ → ℝ≥0} {n : ℕ} (hn : 2 ≤ n)
    (hiso : ∀ f ∈ (D n).support, ∃ C : Circuit (fullSignature 2 Bool) n 1,
      C.Computes fullInterpretation (single f) ∧ C.HasIsolatedVar)
    (hlt : ε n (2 * n ^ 2) + (n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n < 1) :
    ¬ Game.IndistinguishableWithin (booleanPRFRealGame D) booleanPRFIdealGame
      Game.WithinQueries ε := fun hsec =>
  not_le_of_gt hlt ((one_le_advantage_booleanPRFRealGame_isolatedVar_add hn hiso).trans
    (add_le_add (hsec n (2 * n ^ 2) isolatedVarDistinguisher
      (isQueryBounded_isolatedVarDistinguisher n [])) le_rfl))

/-- Every ensemble supported on functions computed by `NoDeadGates` circuits with non-disjoint
critical paths (`2 ≤ n`) makes `criticalPathDistinguisher` accept with exact probability `1`. -/
theorem succProbability_booleanPRFRealGame_criticalPath_eq_one
    {D : ∀ n, PMF (BooleanFunction n)} {n : ℕ} (hn : 2 ≤ n)
    (hcrit : ∀ f ∈ (D n).support, ∃ C : Circuit (fullSignature 2 Bool) n 1,
      C.Computes fullInterpretation (single f) ∧ C.NoDeadGates ∧
      ¬ Pairwise fun x y => Disjoint (C.criticalPath x).toFinset (C.criticalPath y).toFinset) :
    Game.succProbability (booleanPRFRealGame D criticalPathDistinguisher n) = 1 :=
  succProbability_bind_eq_one (D n) _ fun f hf => by
    obtain ⟨C, hcomp, hnd, hndisj⟩ := hcrit f hf
    exact succProbability_criticalPathDistinguisher_of_not_disjoint_criticalPath
      hn hcomp hnd hndisj

/-- Subtraction-free advantage lower bound for critical-path-intersecting ensembles (`5 ≤ n`):
`1 ≤ Adv(criticalPathDistinguisher) + n ^ 2 * ((1 / 2) ^ n + (7 / 8) ^ n)`. -/
theorem one_le_advantage_booleanPRFRealGame_criticalPath_add
    {D : ∀ n, PMF (BooleanFunction n)} {n : ℕ} (hn : 5 ≤ n)
    (hcrit : ∀ f ∈ (D n).support, ∃ C : Circuit (fullSignature 2 Bool) n 1,
      C.Computes fullInterpretation (single f) ∧ C.NoDeadGates ∧
      ¬ Pairwise fun x y => Disjoint (C.criticalPath x).toFinset (C.criticalPath y).toFinset) :
    1 ≤ Game.advantage (booleanPRFRealGame D criticalPathDistinguisher n)
        (booleanPRFIdealGame criticalPathDistinguisher n) +
      (n : ℝ≥0) ^ 2 * ((1 / 2 : ℝ≥0) ^ n + (7 / 8 : ℝ≥0) ^ n) :=
  one_le_advantage_add_of_succProbability
    (succProbability_booleanPRFRealGame_criticalPath_eq_one (by omega) hcrit)
    (succProbability_booleanPRFIdealGame_criticalPathDistinguisher_le hn)

/-- Query-bounded refutation of `Game.IndistinguishableWithin _ _ Game.WithinQueries ε` for
any ensemble supported on `NoDeadGates` circuits with intersecting critical paths (`5 ≤ n`), under
the subtraction-free budget hypothesis `ε n (4 * n ^ 3) + n ^ 2 * ((1 / 2) ^ n + (7 / 8) ^ n) < 1`
(non-trivial once `n ≥ 62`). -/
theorem not_indistinguishableWithin_withinQueries_booleanPRF_of_not_disjoint_criticalPath
    {D : ∀ n, PMF (BooleanFunction n)} {ε : ℕ → ℕ → ℝ≥0} {n : ℕ} (hn : 5 ≤ n)
    (hcrit : ∀ f ∈ (D n).support, ∃ C : Circuit (fullSignature 2 Bool) n 1,
      C.Computes fullInterpretation (single f) ∧ C.NoDeadGates ∧
      ¬ Pairwise fun x y => Disjoint (C.criticalPath x).toFinset (C.criticalPath y).toFinset)
    (hlt : ε n (4 * n ^ 3) +
      (n : ℝ≥0) ^ 2 * ((1 / 2 : ℝ≥0) ^ n + (7 / 8 : ℝ≥0) ^ n) < 1) :
    ¬ Game.IndistinguishableWithin (booleanPRFRealGame D) booleanPRFIdealGame
      Game.WithinQueries ε := fun hsec =>
  not_le_of_gt hlt ((one_le_advantage_booleanPRFRealGame_criticalPath_add hn hcrit).trans
    (add_le_add (hsec n (4 * n ^ 3) criticalPathDistinguisher
      (isQueryBounded_criticalPathDistinguisher n [])) le_rfl))

end Cslib.Crypto
