/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.HVSZK
public import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.Padding
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Complexity.Classes.IP.Guessing
import CslibFrontier.Computability.Complexity.Classes.IP.Repetition
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Statistical Difference is in honest-verifier statistical zero knowledge

Every promise problem polynomial-time many-one reducible to `StatisticalDifference (2 / 3) (1 / 3)`
belongs to `PromiseHVSZK` (`PromiseReducibleToSD_subset_PromiseHVSZK`), after the private-coin
guessing protocol of [SahaiVadhan2003]. In particular, `StatisticalDifference (2 / 3) (1 / 3)`,
every `StatisticalDifference α β` and `GeneralStatisticalDifference α β` with `0 ≤ β < α ^ 2` and
`0 ≤ α ≤ 1`, and every total language in `ReducibleToSD` admit honest-verifier statistical
zero-knowledge interactive proofs.

## Proof idea

Given a polynomial-time reduction `f : α → SDInstance` from `X` to
`StatisticalDifference (2 / 3) (1 / 3)`, the verifier first polarizes `f a` with error parameter
`k = (enc a).length + 3` (`SDInstance.computableInPolyTime_polarize_log`), producing an instance
`g a` at distance at least `1 - 2 ^ (-(|a| + 4))` on yes-instances and at most `2 ^ (-(|a| + 4))`
on no-instances. Polarizing with respect to the *source* input length `|a|` rather than `|f a|`
handles arbitrary polynomial-time reductions, including length-shrinking ones, with no honesty
hypothesis.

The explicit-coin verifier then reads two disjoint slices of length `(g a).inputs + 1` from its
polynomial-length private coin tape (ignoring any trailing padding bits). In each round it reads a
secret bit `b` and a seed `s`, sends `m = C_b(s)` to the prover, and checks that the first bit of
the reply is `b`, stopping early if the first round rejects.

* **Soundness:** Averaging over the uniform coin tape recovers
  `sequentialRepeat 2 (guessingRound ...)`. For an instance of distance `δ`, every prover succeeds
  with probability at most `(1 + δ) / 2` per round. At `δ ≤ ε ≤ 1 / 16`, two rounds accept with
  probability at most `(17 / 32) ^ 2 = 289 / 1024 ≤ 1 / 3`.
* **Honest-verifier simulation and completeness:** The deterministic stateless honest prover answers
  `[true]` when `C₁` puts strictly more mass on `m` than `C₀`, winning each round with probability
  `(1 + δ) / 2` and erring with probability `(1 - δ) / 2`. The strict PPT simulator samples the
  full uniform coin tape `r`, computes both round messages `m₁, m₂` from `(b₁, s₁)` and `(b₂, s₂)`,
  and emits `⟨r, [(m₁, [b₁]), (m₂, [b₂])], true⟩`. The simulated and real views agree whenever the
  honest prover guesses both bits, so a union bound (`CloseTo.bind_of_bad`) bounds their statistical
  distance by `1 - δ ≤ 2 ^ (-(|a| + 4))`. Since the simulated view always has `accepted = true`,
  projecting via `ExplicitCoinVerifier.map_accepted_view` immediately gives completeness at least
  `1 - 2 ^ (-(|a| + 4)) ≥ 15 / 16 ≥ 2 / 3`.

## Scope

This module is an independent library formulation of the membership direction of
`PromiseReducibleToSD = PromiseHVSZK` in the explicit-coin model of `Classes.HVSZK`. The converse
hardness direction (`PromiseHVSZK ⊆ PromiseReducibleToSD`), malicious-verifier `PromiseSZK`/`SZK`,
Entropy Difference, and closure under complement remain open under
[#3205](https://github.com/cslib-community/cslib-frontier/issues/3205).

## Main results

* `Cslib.Complexity.exists_hvszkProtocol_of_mem_PromiseReducibleToSD`: explicit-coin two-round
  protocol with completeness `≥ 1 - (1 / 2) ^ (|a| + 4)`, soundness `≤ 1 / 3`, and strict-PPT
  simulation error `≤ (1 / 2) ^ (|a| + 4)`.
* `Cslib.Complexity.PromiseReducibleToSD_subset_PromiseHVSZK`,
  `Cslib.Complexity.reducibleToSD_subset_HVSZK`: `PromiseReducibleToSD ⊆ PromiseHVSZK` and
  `ReducibleToSD ⊆ HVSZK`.
* `Cslib.Complexity.statisticalDifference_mem_PromiseHVSZK_of_lt_sq`,
  `Cslib.Complexity.statisticalDifference_mem_PromiseHVSZK`: `StatisticalDifference α β` (for
  `0 ≤ β < α ^ 2`, `0 ≤ α ≤ 1`) and `StatisticalDifference (2 / 3) (1 / 3)` lie in `PromiseHVSZK`.
* `Cslib.Complexity.generalStatisticalDifference_mem_PromiseHVSZK`: `GeneralStatisticalDifference`
  lies in `PromiseHVSZK` for all `0 ≤ β < α ^ 2` with `0 ≤ α ≤ 1`.

## References

* [A. Sahai, S. Vadhan, *A Complete Problem for Statistical Zero Knowledge*][SahaiVadhan2003]
-/

public section

namespace Cslib.Complexity

open Cslib.Probability Circuits Circuits.Boolean Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

section TwoRoundGuessing

/-- Select the left (`false`) or right (`true`) circuit of an `SDInstance`. -/
private def pickCircuit (x : SDInstance) (b : Bool) : Circuit signature x.inputs x.outputs :=
  if b then x.right else x.left

/-- The message generated from one coin slice `u = b :: seed` for `x`. -/
private def sliceMsg (x : SDInstance) (u : List Bool) : List Bool :=
  evalCircuitOutputs (if u.headD false then x.right.code else x.left.code) (u.drop 1)

/-- The probabilistic single-round message sampler of `x` for secret bit `b`. -/
private noncomputable def sampleMsg (x : SDInstance) (b : Bool) : ProbComp (List Bool) :=
  (fun s => sliceMsg x (b :: s)) <$> BitString.sampleList x.inputs

/-- The law of `sampleMsg x b` is the output distribution of `pickCircuit x b` as bit lists. -/
private theorem eval_sampleMsg (x : SDInstance) (b : Bool) :
    ProbComp.eval (sampleMsg x b) =
      ((pickCircuit x b).outputDist interpretation).map List.ofFn := by
  rw [sampleMsg, ProbComp.eval_map, BitString.eval_sampleList, BitString.uniformList,
    Circuit.outputDist, PMF.map_comp, PMF.map_comp]
  congr 1 with r : 1
  cases b <;> exact evalCircuitOutputs_code _ r

/-- One explicit-coin guessing round on coin slice `u`: send `sliceMsg x u` and accept when the
first bit of the prover's reply is `u.headD false`. -/
private def roundQuery (x : SDInstance) (u : List Bool) : WordQueryComp Unit Bool :=
  (fun reply => decide (reply = [u.headD false])) <$>
    (List.take 1 <$> OracleComp.query ((), sliceMsg x u))

/-- Two sequential explicit-coin guessing rounds on disjoint slices of `r`, stopping early on the
first rejection. -/
private def twoRoundQuery (x : SDInstance) (r : List Bool) : WordQueryComp Unit Bool :=
  let w := x.inputs + 1
  do
    let ok ← roundQuery x (r.take w)
    if ok then roundQuery x ((r.drop w).take w) else pure false

/-- The simulated view on a full coin tape `r`: both rounds succeed with the verifier's own secret
bits as the prover's replies. -/
private def simViewOn (x : SDInstance) (r : List Bool) : VerifierView :=
  let w := x.inputs + 1
  let u₁ := r.take w
  let u₂ := (r.drop w).take w
  ⟨r, [(sliceMsg x u₁, [u₁.headD false]), (sliceMsg x u₂, [u₂.headD false])], true⟩

/-- Maximum-likelihood guess of which circuit produced `m`. -/
private noncomputable def mlGuess (x : SDInstance) (m : List Bool) : Bool :=
  let y := BitString.ofList x.outputs m
  decide ((x.left.outputDist interpretation y).toReal <
    (x.right.outputDist interpretation y).toReal)

/-- The deterministic stateless maximum-likelihood honest prover for `x`. -/
private noncomputable def mlProver (x : SDInstance) : Prover Unit :=
  Prover.stateless fun q => [mlGuess x q.2]

/-- Single-round soundness: every prover wins `guessingRound (sampleMsg x)` with probability at most
`(1 + x.distance) / 2`. -/
private theorem acceptProb_sampleMsg_le (x : SDInstance) (P : Prover Unit) :
    acceptProb (guessingRound (sampleMsg x)) P ≤ (1 + ENNReal.ofReal x.distance) / 2 := by
  refine acceptProb_guessingRound_le (fun f hf => ?_) P
  set μ := ProbComp.eval (sampleMsg x true)
  set ν := ProbComp.eval (sampleMsg x false)
  have hcl : CloseTo μ ν (ENNReal.ofReal x.distance) := by
    simp only [μ, ν, eval_sampleMsg]
    exact (closeTo_of_dist_le_ofReal (le_refl x.distance)).symm.map List.ofFn
  refine le_trans ?_ (add_le_add le_rfl (closeTo_iff_tsum_tsub_le.mp hcl))
  rw [← tsum_add]
  refine tsum_le_tsum fun m =>
    (mul_le_mul' (le_add_tsub : μ m ≤ ν m + (μ m - ν m)) le_rfl).trans ?_
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right zero_le (hf m))

/-- Single-round completeness: `mlProver x` wins `guessingRound (sampleMsg x)` with probability
exactly `(1 + x.distance) / 2`. -/
private theorem acceptProb_sampleMsg_mlProver (x : SDInstance) :
    (acceptProb (guessingRound (sampleMsg x)) (mlProver x)).toReal = (1 + x.distance) / 2 := by
  rw [acceptProb_guessingRound]
  simp only [eval_sampleMsg, Probability.PMF.tsum_map_mul, tsum_fintype, pickCircuit,
    Bool.false_eq_true, ↓reduceIte, ← Finset.sum_add_distrib]
  have hterm (y : BitString x.outputs) :
      x.left.outputDist interpretation y *
          (mlProver x).guessProb (mlProver x).init (List.ofFn y) false +
        x.right.outputDist interpretation y *
          (mlProver x).guessProb (mlProver x).init (List.ofFn y) true =
        max (x.left.outputDist interpretation y) (x.right.outputDist interpretation y) := by
    have hl : x.left.outputDist interpretation y ≠ ⊤ := PMF.apply_ne_top _ _
    have hr : x.right.outputDist interpretation y ≠ ⊤ := PMF.apply_ne_top _ _
    by_cases h : (x.left.outputDist interpretation y).toReal <
        (x.right.outputDist interpretation y).toReal
    · have hle : x.left.outputDist interpretation y ≤ x.right.outputDist interpretation y :=
        (ENNReal.toReal_le_toReal hl hr).mp h.le
      simp [Prover.guessProb, mlProver, Prover.stateless, mlGuess, BitString.ofList_ofFn, h,
        max_eq_right hle, StateT.run]
    · have hle : x.right.outputDist interpretation y ≤ x.left.outputDist interpretation y :=
        (ENNReal.toReal_le_toReal hr hl).mp (le_of_not_gt h)
      simp [Prover.guessProb, mlProver, Prover.stateless, mlGuess, BitString.ofList_ofFn, h,
        max_eq_left hle, StateT.run]
  simp_rw [hterm]
  rw [SDInstance.distance, ← Probability.PMF.sum_max_toReal]
  ennreal_to_real
  congr 1
  exact Finset.sum_congr rfl fun y _ =>
    ENNReal.toReal_max (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- Averaging `roundQuery x u` over a uniform slice `u` of length `x.inputs + 1` matches
`guessingRound (sampleMsg x)` against every prover and state. -/
private theorem bind_uniformList_roundQuery (x : SDInstance) (P : Prover Unit) (s : P.State) :
    (BitString.uniformList (x.inputs + 1)).bind
        (fun u => P.run (OracleComp.interpret ProbOracleComp.query (roundQuery x u)) s) =
      P.run (guessingRound (sampleMsg x)) s := by
  rw [BitString.uniformList_succ, guessingRound, Prover.run_bind, Prover.run_sample,
    ProbComp.eval_uniform, PMF.bind_map, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  dsimp only [Function.comp_apply]
  rw [PMF.bind_map, Prover.run_bind, Prover.run_sample, sampleMsg, ProbComp.eval_map,
    BitString.eval_sampleList, PMF.bind_map, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun seed => ?_)
  simp only [Function.comp_apply, roundQuery, OracleComp.interpret_map,
    OracleComp.interpret_query, List.headD_cons, bind_pure_comp]
  rfl

/-- Splitting two disjoint prefix slices of width `w` from a uniform tape of length `L ≥ w + w`
yields two independent uniform slices of length `w`. -/
private theorem uniformList_bind_two_slices {β : Type*} {w L : ℕ} (hL : w + w ≤ L)
    (next : List Bool → List Bool → PMF β) :
    (BitString.uniformList L).bind (fun r => next (r.take w) ((r.drop w).take w)) =
      (BitString.uniformList w).bind fun u₁ => (BitString.uniformList w).bind (next u₁) := by
  have h1 : L = w + (L - w) := (Nat.add_sub_of_le (by omega)).symm
  have h2 : L - w = w + (L - w - w) := (Nat.add_sub_of_le (by omega)).symm
  conv_lhs => rw [h1]
  rw [BitString.uniformList_bind_split w (L - w) (fun u₁ rest => next u₁ (rest.take w))]
  refine congrArg (PMF.bind _) (funext fun u₁ => ?_)
  conv_lhs => rw [h2]
  simpa only [PMF.bind_const] using
    BitString.uniformList_bind_split w (L - w - w) (fun u₂ _ => next u₁ u₂)

/-- Averaging `twoRoundQuery x r` over a uniform tape of length `L ≥ 2 * (x.inputs + 1)` has the
same acceptance probability as `sequentialRepeat 2 (guessingRound (sampleMsg x))`. -/
private theorem acceptProb_twoRoundQuery (x : SDInstance) {L : ℕ}
    (hL : x.inputs + 1 + (x.inputs + 1) ≤ L) (P : Prover Unit) :
    acceptProb (do
        let r ← ProbOracleComp.sample (BitString.sampleList L)
        OracleComp.interpret ProbOracleComp.query (twoRoundQuery x r)) P =
      acceptProb (sequentialRepeat 2 (guessingRound (sampleMsg x))) P := by
  simp only [acceptProb, Prover.run_bind, Prover.run_sample, BitString.eval_sampleList,
    PMF.bind_map, Function.comp_def, twoRoundQuery]
  congr 2
  rw [uniformList_bind_two_slices hL (fun u₁ u₂ => P.run (OracleComp.interpret ProbOracleComp.query
    (roundQuery x u₁ >>= fun ok => if ok then roundQuery x u₂ else pure false)) P.init)]
  simp only [OracleComp.interpret_bind, Prover.run_bind, sequentialRepeat]
  rw [← bind_uniformList_roundQuery x P P.init, PMF.bind_bind]
  pmf_swap with u₁ res
  rcases res with ⟨_ | _, s⟩
  · simp [PMF.bind_const]
  · simp only [↓reduceIte, bind_uniformList_roundQuery, Prover.run_bind]
    exact (PMF.bind_pure _).symm.trans
      (congrArg (PMF.bind _) (funext fun (ok₂, _) => by cases ok₂ <;> rfl))

/-- The probability that `mlGuess x` errs on one uniform coin slice is `(1 - x.distance) / 2`. -/
private theorem toOuterMeasure_badSlice (x : SDInstance) :
    (BitString.uniformList (x.inputs + 1)).toOuterMeasure
        {u | mlGuess x (sliceMsg x u) ≠ u.headD false} =
      ENNReal.ofReal ((1 - x.distance) / 2) := by
  have hgood : (BitString.uniformList (x.inputs + 1)).toOuterMeasure
      {u | mlGuess x (sliceMsg x u) = u.headD false} =
      acceptProb (guessingRound (sampleMsg x)) (mlProver x) := by
    rw [← Probability.PMF.map_decide_apply_true, acceptProb, ← bind_uniformList_roundQuery,
      PMF.map_bind, ← PMF.bind_pure_comp]
    refine congrFun (congrArg DFunLike.coe (congrArg (PMF.bind _) (funext fun u => ?_))) true
    simp [roundQuery, mlProver, Prover.stateless, Prover.run_map, StateT.run]
  have hle : acceptProb (guessingRound (sampleMsg x)) (mlProver x) ≤ 1 := PMF.coe_le_one _ _
  have hnn : 0 ≤ (1 - x.distance) / 2 := by linarith [x.distance_le_one]
  change (BitString.uniformList _).toOuterMeasure {u | _ = _}ᶜ = _
  rw [Probability.PMF.toOuterMeasure_compl, hgood]
  ennreal_to_real
  linarith [acceptProb_sampleMsg_mlProver x]

/-- The simulated view on a uniform tape of length `L ≥ 2 * (x.inputs + 1)` is within statistical
distance `1 - x.distance` of the real view of `twoRoundQuery x` against `mlProver x`. -/
private theorem closeTo_simViewOn (x : SDInstance) {L : ℕ}
    (hL : x.inputs + 1 + (x.inputs + 1) ≤ L) :
    CloseTo ((BitString.uniformList L).map (simViewOn x))
      ((BitString.uniformList L).bind fun r =>
        ((OracleComp.interpret (OracleComp.withTranscript (mlProver x).respond)
          (twoRoundQuery x r)).run ((mlProver x).init, [])).map fun (acc, _, tr) =>
            VerifierView.mk r (tr.map fun ⟨(_, m), y⟩ => (m, y)).reverse acc)
      (ENNReal.ofReal (1 - x.distance)) := by
  let w := x.inputs + 1
  let bad₁ : Set (List Bool) := {u | mlGuess x (sliceMsg x u) ≠ u.headD false}
  let bad : Set (List Bool) :=
    (fun r : List Bool => r.take w) ⁻¹' bad₁ ∪ (fun r : List Bool => (r.drop w).take w) ⁻¹' bad₁
  rw [← PMF.bind_pure_comp]
  refine (CloseTo.bind_of_bad (BitString.uniformList L) bad (δ := 0) fun r _ hr => ?_).mono ?_
  · simp only [bad, bad₁, w, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or,
      not_not] at hr
    have hround (u : List Bool) (hu : mlGuess x (sliceMsg x u) = u.headD false)
        (tr : OracleComp.Transcript (fun _ : Unit × List Bool => List Bool)) :
        (OracleComp.interpret (OracleComp.withTranscript (mlProver x).respond)
          (roundQuery x u)).run ((mlProver x).init, tr) =
          PMF.pure (α := Bool × (mlProver x).State ×
              OracleComp.Transcript (fun _ : Unit × List Bool => List Bool))
            (true, (mlProver x).init, ⟨((), sliceMsg x u), [u.headD false]⟩ :: tr) := by
      simp only [roundQuery, OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map]
      change PMF.map _ (PMF.map _ ((OracleComp.withTranscript (mlProver x).respond
        ((), sliceMsg x u)).run ((mlProver x).init, tr))) = _
      simp [OracleComp.withTranscript, mlProver, Prover.stateless, StateT.run, hu]
    rw [Function.comp_apply, twoRoundQuery]
    dsimp only
    rw [OracleComp.interpret_bind, StateT.run_bind, Probability.PMF.monad_bind_eq_bind,
      hround _ hr.1, PMF.pure_bind]
    dsimp only
    rw [ite_eq_left rfl, hround _ hr.2, PMF.pure_map]
    simp [simViewOn]
  · have hslice₂ : (BitString.uniformList L).map (fun r => (r.drop w).take w) =
        BitString.uniformList w := by
      rw [← PMF.bind_pure_comp]
      simpa only [Function.comp_def, PMF.bind_const, PMF.bind_pure] using
        uniformList_bind_two_slices hL (fun _ u₂ => PMF.pure u₂)
    have hnn : 0 ≤ (1 - x.distance) / 2 := by linarith [x.distance_le_one]
    rw [add_zero]
    refine (MeasureTheory.measure_union_le _ _).trans_eq ?_
    rw [← PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_map_apply,
      BitString.uniformList_take (by omega), hslice₂, toOuterMeasure_badSlice,
      ← ENNReal.ofReal_add hnn hnn]
    exact congrArg ENNReal.ofReal (by ring)

/-- Reading the first bit of a polynomial-time bit string (defaulting to `false`) is
polynomial-time. -/
private theorem computableInPolyTime_headD {α : Type} {enc : α ↪ List Bool} {u : α → List Bool}
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => (u a).headD false) enc encBool :=
  (by polytime : ComputableInPolyTime (fun a => decide ((u a).take 1 = [true]))
    enc encBool).of_enc_eq fun a => by
      cases u a with
      | nil => rfl
      | cons b _ => cases b <;> rfl

/-- `sliceMsg` is computable in polynomial time from an `SDInstance` and a coin slice. -/
private theorem computableInPolyTime_sliceMsg {α : Type} {enc : α ↪ List Bool}
    {g : α → SDInstance} {u : α → List Bool}
    (hg : ComputableInPolyTime g enc encSDInstance) (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => sliceMsg (g a) (u a)) enc encBits := by
  have hparts := SDInstance.computableInPolyTime_parts hg
  exact computableInPolyTime_evalCircuitOutputs
    ((computableInPolyTime_headD hu).ite' hparts.snd'.snd' hparts.snd'.fst') (by polytime)

/-- One lifted `roundQuery` is strict oracle PPT from an `SDInstance` and a coin slice. -/
private theorem isOraclePPTOn_roundQuery {α : Type} {enc : α ↪ List Bool}
    {g : α → SDInstance} {u : α → List Bool}
    (hg : ComputableInPolyTime g enc encSDInstance) (hu : ComputableInPolyTime u enc encBits) :
    IsOraclePPTOn enc encBool
      (fun a => OracleComp.interpret ProbOracleComp.query (roundQuery (g a) (u a))) := by
  have hmsg := computableInPolyTime_sliceMsg hg hu
  have hbit : ComputableInPolyTime (fun a => [(u a).headD false]) enc encBits :=
    (computableInPolyTime_headD hu).of_enc_eq fun _ => rfl
  simp only [roundQuery, OracleComp.interpret_map, OracleComp.interpret_query]
  realize_ppt

/-- Both coin slices of width `(g p.1).inputs + 1` are polynomial-time in `(p.1, p.2)`. -/
private theorem computableInPolyTime_slices {α : Type} {enc : α ↪ List Bool}
    {g : α → SDInstance} (hg : ComputableInPolyTime g enc encSDInstance) :
    ComputableInPolyTime (fun p : α × List Bool => p.2.take ((g p.1).inputs + 1))
        (encProd enc encBits) encBits ∧
      ComputableInPolyTime
        (fun p : α × List Bool => (p.2.drop ((g p.1).inputs + 1)).take ((g p.1).inputs + 1))
        (encProd enc encBits) encBits := by
  have hg' : ComputableInPolyTime (fun p : α × List Bool => g p.1)
      (encProd enc encBits) encSDInstance := by polytime
  have hin := (SDInstance.computableInPolyTime_parts hg').fst'.fst'
  constructor
  · polytime
  · polytime

/-- One simulated transcript pair `(sliceMsg, [headD false])` is polynomial-time. -/
private theorem computableInPolyTime_roundEntry {α : Type} {enc : α ↪ List Bool}
    {g : α → SDInstance} {u : α → List Bool}
    (hg : ComputableInPolyTime g enc encSDInstance) (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => (sliceMsg (g a) (u a), [(u a).headD false]))
      enc (encProd encBits encBits) :=
  (computableInPolyTime_sliceMsg hg hu).prod
    ((computableInPolyTime_headD hu).of_enc_eq fun _ => rfl)

/-- `twoRoundQuery` is deterministic oracle polynomial-time when `g` is polynomial-time. -/
private theorem isOraclePolyTimeOn_twoRoundQuery {α : Type} {enc : α ↪ List Bool}
    {g : α → SDInstance} (hg : ComputableInPolyTime g enc encSDInstance) :
    IsOraclePolyTimeOn (encProd enc encBits) encBool
      (fun p => twoRoundQuery (g p.1) p.2) := by
  apply IsOraclePPTOn.isOraclePolyTimeOn
  have hg' : ComputableInPolyTime (fun p : α × List Bool => g p.1)
      (encProd enc encBits) encSDInstance := by polytime
  obtain ⟨hu₁, hu₂⟩ := computableInPolyTime_slices hg
  have hr₁ := isOraclePPTOn_roundQuery hg' hu₁
  have hr₂ := isOraclePPTOn_roundQuery hg' hu₂
  simp only [twoRoundQuery, OracleComp.interpret_bind,
    apply_ite (OracleComp.interpret ProbOracleComp.query), OracleComp.interpret_pure]
  realize_ppt

/-- `simViewOn` is computable in polynomial time when `g` is polynomial-time. -/
private theorem computableInPolyTime_simViewOn {α : Type} {enc : α ↪ List Bool}
    {g : α → SDInstance} (hg : ComputableInPolyTime g enc encSDInstance) :
    ComputableInPolyTime (fun p : α × List Bool => simViewOn (g p.1) p.2)
      (encProd enc encBits) encVerifierView := by
  have hg' : ComputableInPolyTime (fun p : α × List Bool => g p.1)
      (encProd enc encBits) encSDInstance := hg.comp (.fst _ _)
  obtain ⟨hu₁, hu₂⟩ := computableInPolyTime_slices hg
  have he₁ := computableInPolyTime_roundEntry hg' hu₁
  have he₂ := computableInPolyTime_roundEntry hg' hu₂
  exact encVerifierView_mk_polyTime (.snd _ _) (by polytime) (.const true)

/-- Coercing `(1 / 2 : ℝ) ^ n` into `ℝ≥0∞`. -/
private theorem ofReal_half_pow (n : ℕ) :
    ENNReal.ofReal ((1 / 2 : ℝ) ^ n) = (1 / 2 : ℝ≥0∞) ^ n := by
  simp only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat]

end TwoRoundGuessing

/-- Every promise problem in `PromiseReducibleToSD enc` has a two-round explicit-coin interactive
proof with completeness at least `1 - (1 / 2) ^ (|a| + 4)`, soundness error at most `1 / 3` against
all provers, and a uniform strict PPT simulator whose output is within statistical distance
`(1 / 2) ^ (|a| + 4)` of the honest verifier's view on every yes-instance. -/
theorem exists_hvszkProtocol_of_mem_PromiseReducibleToSD {α : Type} {enc : α ↪ List Bool}
    {X : PromiseProblem α} (hX : X ∈ PromiseReducibleToSD enc) :
    ∃ (V : ExplicitCoinVerifier enc) (P : α → Prover Unit) (S : α → ProbComp VerifierView),
      IsPPTOn enc encVerifierView S ∧
      (∀ a ∈ X.yes,
        1 - (1 / 2 : ℝ≥0∞) ^ ((enc a).length + 4) ≤ acceptProb (V.toIP a) (P a)) ∧
      (∀ a ∈ X.no, ∀ P', acceptProb (V.toIP a) P' ≤ 1 / 3) ∧
      (∀ a ∈ X.yes, CloseTo (ProbComp.eval (S a)) (V.view a (P a))
        ((1 / 2 : ℝ≥0∞) ^ ((enc a).length + 4))) := by
  obtain ⟨f, hf, hyes, hno⟩ := hX
  obtain ⟨m, b, -, -, -, hpol⟩ := SDInstance.exists_polarize (α := 2 / 3) (β := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let K : α → ℕ := fun a => (enc a).length + 3
  have hK : ComputableInPolyTime K enc encUnary := by
    have := ComputableInPolyTime.encoding_length enc
    polytime [K]
  let g : α → SDInstance := fun a =>
    (f a).polarize (m * (Nat.log 2 (K a + 1) + 1) - 1) (2 ^ (b * (Nat.log 2 (K a + 1) + 1))) (K a)
  have hg : ComputableInPolyTime g enc encSDInstance :=
    SDInstance.computableInPolyTime_polarize_log m b hf hK
  have hneed : ComputableInPolyTime (fun a => (g a).inputs + 1 + ((g a).inputs + 1))
      enc encUnary := by
    have := (SDInstance.computableInPolyTime_parts hg).fst'.fst'
    polytime
  obtain ⟨p, hp⟩ := hneed.exists_polynomial_eval_length_le Polynomial.X
  have hL (a : α) : (g a).inputs + 1 + ((g a).inputs + 1) ≤ p.eval (enc a).length := by
    simpa only [Polynomial.eval_X, encUnary_apply, List.length_replicate] using hp a
  let V : ExplicitCoinVerifier enc :=
    ⟨p, fun q => twoRoundQuery (g q.1) q.2, isOraclePolyTimeOn_twoRoundQuery hg⟩
  have hplen : ComputableInPolyTime (fun a => p.eval (enc a).length) enc encUnary :=
    (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length enc)
  let S : α → ProbComp VerifierView :=
    fun a => (fun r => simViewOn (g a) r) <$> BitString.sampleList (p.eval (enc a).length)
  have hsim (a : α) (ha : a ∈ X.yes) :
      CloseTo (ProbComp.eval (S a)) (V.view a (mlProver (g a)))
        ((1 / 2 : ℝ≥0∞) ^ ((enc a).length + 4)) := by
    have hd := (hpol (f a) (K a)).1 (mem_yes_statisticalDifference.mp (hyes ha))
    rw [show ProbComp.eval (S a) = (BitString.uniformList _).map (simViewOn (g a)) by
      rw [ProbComp.eval_map, BitString.eval_sampleList]]
    refine (closeTo_simViewOn (g a) (hL a)).mono ?_
    rw [← ofReal_half_pow]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨V, fun a => mlProver (g a), S,
    IsPPTOn.of_seeded hplen (computableInPolyTime_simViewOn hg),
    fun a ha => ?_, fun a ha P' => ?_, hsim⟩
  · have hcl := ((hsim a ha).map VerifierView.accepted) {true}
    have hSacc : (ProbComp.eval (S a)).map VerifierView.accepted = PMF.pure true := by
      simp only [S, ProbComp.eval_map, PMF.map_comp]
      exact PMF.map_const _ true
    rw [hSacc, V.map_accepted_view, PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_apply_singleton, PMF.pure_apply_self] at hcl
    exact tsub_le_iff_right.mpr hcl
  · have hd := (hpol (f a) (K a)).2
      ((mem_no_statisticalDifference (by norm_num : (1 / 3 : ℝ) < 2 / 3)).mp (hno ha))
    have hd16 : (g a).distance ≤ 1 / 16 := hd.trans
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left 4 _)).trans (by norm_num))
    rw [ExplicitCoinVerifier.toIP, acceptProb_twoRoundQuery (g a) (hL a)]
    refine (acceptProb_sequentialRepeat_le (ε := 17 / 32) (fun Q => ?_) 2 P').trans ?_
    · refine (acceptProb_sampleMsg_le (g a) Q).trans ?_
      ennreal_to_real
      linarith [ENNReal.toReal_ofReal (g a).distance_nonneg]
    · ennreal_to_real
      norm_num

/-- **`PromiseReducibleToSD ⊆ PromiseHVSZK`**: every promise problem polynomial-time many-one
reducible to `StatisticalDifference (2 / 3) (1 / 3)` (including via length-shrinking reductions)
admits an honest-verifier statistical zero-knowledge interactive proof. -/
theorem PromiseReducibleToSD_subset_PromiseHVSZK {α : Type} (enc : α ↪ List Bool) :
    PromiseReducibleToSD enc ⊆ PromiseHVSZK enc := by
  intro X hX
  obtain ⟨V, P, S, hS, hc, hs, hsim⟩ := exists_hvszkProtocol_of_mem_PromiseReducibleToSD hX
  refine ⟨V, P, fun a ha => le_trans ?_ (hc a ha), hs, S,
    fun n => (1 / 2 : ℝ≥0) ^ (n + 4), hS,
    (Crypto.negligible_geometric (by norm_num)).shift 4, fun a ha => ?_⟩
  · have hhalf : (1 / 2 : ℝ≥0∞) ≤ 1 := by
      ennreal_to_real
      norm_num
    have hle : (1 / 2 : ℝ≥0∞) ^ ((enc a).length + 4) ≤ (1 / 2 : ℝ≥0∞) ^ 4 :=
      pow_le_pow_of_le_one zero_le hhalf (Nat.le_add_left 4 _)
    refine le_trans ?_ (tsub_le_tsub_left hle 1)
    ennreal_to_real
    norm_num
  · refine (hsim a ha).mono (le_of_eq ?_)
    push_cast
    rfl

/-- **`ReducibleToSD ⊆ HVSZK`**: specializing `PromiseReducibleToSD_subset_PromiseHVSZK` to total
languages. -/
theorem reducibleToSD_subset_HVSZK {α : Type} (enc : α ↪ List Bool) :
    ReducibleToSD enc ⊆ HVSZK enc :=
  fun _ hA => PromiseReducibleToSD_subset_PromiseHVSZK enc hA

/-- `StatisticalDifference α β` lies in `PromiseHVSZK encSDInstance` for all constant thresholds
`0 ≤ β < α ^ 2` with `0 ≤ α ≤ 1`. -/
theorem statisticalDifference_mem_PromiseHVSZK_of_lt_sq {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α ^ 2)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    StatisticalDifference α β ∈ PromiseHVSZK encSDInstance :=
  PromiseReducibleToSD_subset_PromiseHVSZK encSDInstance
    (StatisticalDifference.polyTimeReducible hβ hβα hα hα1
      (by norm_num) (by norm_num) (by norm_num))

/-- **`StatisticalDifference (2 / 3) (1 / 3) ∈ PromiseHVSZK`**. -/
theorem statisticalDifference_mem_PromiseHVSZK :
    StatisticalDifference (2 / 3) (1 / 3) ∈ PromiseHVSZK encSDInstance :=
  PromiseReducibleToSD_subset_PromiseHVSZK encSDInstance (.refl _ _)

/-- `GeneralStatisticalDifference α β` lies in `PromiseHVSZK encGeneralSDInstance` for all constant
thresholds `0 ≤ β < α ^ 2` with `0 ≤ α ≤ 1`. -/
theorem generalStatisticalDifference_mem_PromiseHVSZK {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α ^ 2)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    GeneralStatisticalDifference α β ∈ PromiseHVSZK encGeneralSDInstance :=
  PromiseReducibleToSD_subset_PromiseHVSZK encGeneralSDInstance
    (GeneralStatisticalDifference.mem_PromiseReducibleToSD hβ hβα hα hα1)

end Cslib.Complexity
