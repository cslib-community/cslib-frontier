/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Cascade.ChildRoutingPPT
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Cascade.Hybrid
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.MultiKey
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.PrefixFree
import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.PseudorandomFunction.Cascade.ChildTableLaw
import CslibFrontier.Crypto.Computational.PseudorandomFunction.Cascade.FiniteChildTable
import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.List

/-!
# The single-key PRF game for adjacent cascade hybrids

The cascade reduction routes the client at a chosen depth and forwards one sampled child
channel to the external PRF game. For an aligned prefix-free client, the resulting single-key
advantage, multiplied by the size of the sampled range, is exactly the gap between two
adjacent cascade hybrids.

## Main definitions

* `Cslib.Crypto.cascadeChildDistinguisher`: a word-oracle distinguisher for one adjacent step.
* `Cslib.Crypto.cascadeDistinguisher`: the uniform reduction over depths and channels.

## Main results

* `Cslib.Crypto.advantage_cascadePrefixHybridGame_succ_eq`: exact advantage for an adjacent
  step.
* `Cslib.Crypto.isOraclePPT_cascadeChildDistinguisher`: strict oracle PPT for the explicit
  single-key reduction used in the adjacent step.
* `Cslib.Crypto.isOraclePPT_cascadeDistinguisher`: strict oracle PPT for the uniform reduction.
* `Cslib.Crypto.advantage_cascade_eq_dyadic`: exact advantage identity for the uniform reduction.
* `Cslib.Crypto.advantage_cascade_le_pointwise`: the exact concrete loss in (6.15) at a
  specified security parameter, with a strict oracle-PPT witness.
* `Cslib.Crypto.PseudorandomFunctionOver.prefixFree_cascade`: the asymptotic security
  conclusion of Theorem 6.4.

## References

* [BonehShoup2023], v0.6, Sections 4.6.1 (printed pp. 152–154) and 6.4.2 (printed pp. 229–230),
  for the adjacent-hybrid argument.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

/-- Route at a fixed depth and put the single-key challenge at a fixed child channel. -/
private noncomputable def cascadeChildDistinguisherAt (valid : ℕ → List Bool → Bool)
    (inLen : ℕ → ℕ) (depth count channel : ℕ) (family : List Bool → List Bool → List Bool)
    (adversary : OracleDistinguisher) : OracleDistinguisher := fun n aux =>
  prfMultiReductionWithIndex family n (inLen n) n count channel
    (encodedCascadeChildRouter (valid n) inLen family n depth (adversary n aux))

/-- Route the client at `depth n` and use one external PRF challenge among `count n` child
channels. The selection uses `indexBits n` fair bits and rejects unused indices. -/
@[expose]
noncomputable def cascadeChildDistinguisher (valid : ℕ → List Bool → Bool)
    (inLen depth count indexBits : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (adversary : OracleDistinguisher) : OracleDistinguisher := fun n aux =>
  prfMultiSampledReduction family n (inLen n) n (count n) (indexBits n)
    (encodedCascadeChildRouter (valid n) inLen family n (depth n) (adversary n aux))

private theorem isQueryBounded_encodedCascadeChildRouter
    (valid : List Bool → Bool) (inLen : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (n depth : ℕ) {program : WordOracleComp Unit Bool} {budget : ℕ}
    (h : program.IsQueryBounded budget) :
    (encodedCascadeChildRouter valid inLen family n depth program).IsQueryBounded budget :=
  ProbOracleComp.isCostBounded_simulate (fun _ => ProbOracleComp.IsQueryBounded.query _)
    (isQueryBounded_cascadeChildRouter valid inLen family n depth h)

/-- The adjacent-step reduction runs in strict oracle polynomial time in the security parameter
and auxiliary word. It uses a polynomial-time validity test and base family evaluation, and
polynomial-time unary block widths, cut depths, channel counts and sampling widths. -/
theorem isOraclePPT_cascadeChildDistinguisher
    {valid : ℕ → List Bool → Bool} {inLen depth count indexBits : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool} {adversary : OracleDistinguisher}
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hIn : ComputableInPolyTime inLen encUnary encUnary)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hbits : ComputableInPolyTime indexBits encUnary encUnary)
    (hLen : ∀ key block, block.length = inLen key.length → (family key block).length = key.length)
    (hEval : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hA : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (cascadeChildDistinguisher valid inLen depth count indexBits family
      adversary) :=
  isOraclePPTOn_prfMultiSampledReduction hEval
    ((isOraclePPTOn_encodedCascadeChildRouter hvalid hIn hLen hEval hA).preprocess
      (input := encProd encUnary encBits)
      (prepare := fun p : ℕ × List Bool => (p, depth p.1)) (by polytime))
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)

private theorem isOraclePPT_cascadeChildDistinguisherAt
    {valid : ℕ → List Bool → Bool} {inLen : ℕ → ℕ} (depth count channel : ℕ)
    {family : List Bool → List Bool → List Bool} {adversary : OracleDistinguisher}
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hIn : ComputableInPolyTime inLen encUnary encUnary)
    (hLen : ∀ key block, block.length = inLen key.length → (family key block).length = key.length)
    (hEval : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hA : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (cascadeChildDistinguisherAt valid inLen depth count channel family
      adversary) :=
  isOraclePPTOn_prfMultiReductionWithIndex hEval
    ((isOraclePPTOn_encodedCascadeChildRouter hvalid hIn hLen hEval hA).preprocess
      (input := encProd encUnary encBits)
      (prepare := fun p : ℕ × List Bool => (p, depth)) (by polytime))
    (by polytime) (by polytime) (by polytime) (.const count) (.const channel)

private noncomputable def keyedChildFunctionLaw (family : List Bool → List Bool → List Bool)
    (width n : ℕ) : PMF (BitString width → BitString n) :=
  (PMF.uniformOfFintype (BitString n)).map fun key block =>
    BitString.ofList n (family (List.ofFn key) (List.ofFn block))

private theorem eval_cascadeReduction_games (inLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (reduction : OracleDistinguisher) (n : ℕ)
    (hfixedLen : ∀ key block, key.length = n → block.length = inLen n →
      (family key block).length = n) :
    let run (challenge : BitString (inLen n) → BitString n) :=
      OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
        (fun req : Unit × List Bool => PMF.pure (randomFunctionOracle (inLen n) challenge req.2)))
        (reduction n [])
    ProbComp.eval (prfRealGame inLen family reduction n) =
      (keyedChildFunctionLaw family (inLen n) n).bind run ∧
    ProbComp.eval (prfIdealGame inLen id reduction n) =
      (PMF.uniformOfFintype (BitString (inLen n) → BitString n)).bind run := by
  constructor
  · simp only [prfRealGame, ProbComp.eval_bind, BitString.eval_sampleList, BitString.uniformList,
      ProbOracleComp.eval_run_eq_evalWith, ProbComp.eval_pure, keyedChildFunctionLaw,
      PMF.bind_map, Function.comp_def, randomFunctionOracle_keyed hfixedLen]
  · simp only [prfIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform, id_eq,
      ProbOracleComp.eval_run_eq_evalWith, ProbComp.eval_pure]

/-- On aligned queries within the remaining budget, `cascadeChildRoute` always visits channels in
first-use order (`channel ≤ parents.length < count`) and forwards full `inLen n`-bit blocks, so the
first-use cursor of `cascadeChildFiniteOracle` matches the stateless length-checking oracle. -/
private theorem runWith_cascadeChildFiniteOracle_route {count n depth rem : ℕ}
    (valid : List Bool → Bool) (inLen : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (halign : ∀ query, valid query = true → inLen n ∣ query.length)
    (table : Fin count → BitString (inLen n) → BitString n)
    {program : WordOracleComp Unit Bool} (hbudget : program.IsQueryBounded rem)
    (state : CascadeChildRouterState) (hstate : state.parents.length + rem ≤ count) :
    let routed := (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (fun req s => cascadeChildRoute valid inLen family n depth req.2 s))
      program).run state
    (ProbOracleComp.runWith (cascadeChildFiniteOracle table) routed state.parents.length).map
        Prod.fst =
      OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (fun req : ℕ × List Bool =>
        PMF.pure (if h : req.1 < count then randomFunctionOracle (inLen n) (table ⟨req.1, h⟩) req.2
          else []))) routed := by
  induction hbudget generalizing state with
  | pure a _ =>
    simp [runWith_norm, PMF.pure_map]
  | liftBind q cont m _ ih =>
    rcases q with k | ⟨⟨⟩, query⟩
    · simp only [Sum.elim_inl, add_zero] at hstate
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, OracleComp.evalWith_bind,
        ProbOracleComp.evalWith_sumHandler_unifOracle_sample, PMF.map_bind, PMF.bind_map,
        Function.comp_def]
      exact congrArg _ (funext fun b => ih b state hstate)
    · simp only [Sum.elim_inr] at hstate
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind]
      dsimp only [StateT.run]
      by_cases hv : valid query = true
      · by_cases hcut : depth * inLen n < query.length
        · let parent := query.take (depth * inLen n)
          let ch := state.parents.idxOf parent
          have hchLe : state.parents.idxOf (query.take (depth * inLen n)) ≤ state.parents.length :=
            List.idxOf_le_length
          have hchLt : state.parents.idxOf (query.take (depth * inLen n)) < count := by omega
          have hblen : ((query.drop (depth * inLen n)).take (inLen n)).length = inLen n := by
            obtain ⟨k, hk⟩ := halign query hv
            have hpos : 0 < inLen n := Nat.pos_of_ne_zero fun h0 => by
              rw [h0, zero_mul] at hk; omega
            have hdk : depth < k :=
              (Nat.mul_lt_mul_right hpos).mp (by rwa [hk, Nat.mul_comm (inLen n)] at hcut)
            have hle : (depth + 1) * inLen n ≤ k * inLen n := Nat.mul_le_mul_right _ hdk
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k, ← hk] at hle
            simp only [List.length_take, List.length_drop]; omega
          let nextParents :=
            if ch = state.parents.length then state.parents ++ [parent] else state.parents
          have hnextLen : max state.parents.length (ch + 1) = nextParents.length := by
            dsimp only [nextParents, ch, parent]
            split_ifs <;> simp [List.length_append] <;> omega
          simp only [cascadeChildRoute, hv, hcut, ↓reduceIte, bind_assoc, pure_bind,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, OracleComp.evalWith_bind,
            ProbOracleComp.evalWith_sumHandler_query, cascadeChildFiniteOracle,
            hchLt, hchLe, and_self, ↓reduceDIte, randomFunctionOracle, hblen, PMF.pure_bind]
          change (ProbOracleComp.runWith _ _ (max state.parents.length (ch + 1))).map Prod.fst = _
          rw [hnextLen]
          exact ih _ { state with parents := nextParents } (by
            dsimp only; rw [← hnextLen]; dsimp only [ch, parent]; omega)
        · simp only [cascadeChildRoute, hv, hcut, ↓reduceIte, bind_assoc, pure_bind,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, OracleComp.evalWith_bind,
            ProbOracleComp.evalWith_sumHandler_unifOracle_sample, PMF.map_bind, PMF.bind_map,
            Function.comp_def]
          exact congrArg _ (funext fun p =>
            ih p.1 { state with shortLabels := p.2 } (by dsimp only; omega))
      · simp only [cascadeChildRoute, hv]
        exact ih [] state (by omega)

private theorem runWith_cascadeChildFiniteOracle_eq_encoded {count n depth : ℕ}
    (valid : List Bool → Bool) (inLen : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (halign : ∀ query, valid query = true → inLen n ∣ query.length)
    (table : Fin count → BitString (inLen n) → BitString n)
    {program : WordOracleComp Unit Bool} (hbudget : program.IsQueryBounded count) :
    (ProbOracleComp.runWith (cascadeChildFiniteOracle table)
        (cascadeChildRouter valid inLen family n depth program) 0).map Prod.fst =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun req : Unit × List Bool =>
        let d := decodeMultiKeyRequest req.2
        PMF.pure (if h : d.1 < count then randomFunctionOracle (inLen n) (table ⟨d.1, h⟩) d.2
          else [])))
        (encodedCascadeChildRouter valid inLen family n depth program) := by
  have h := congrArg (PMF.map Prod.fst)
    (runWith_cascadeChildFiniteOracle_route (depth := depth) valid inLen family halign table hbudget
      ⟨[], []⟩ (by simp))
  rw [encodedCascadeChildRouter, ProbOracleComp.interpret_simulate]
  simp only [ProbOracleComp.interpret_query, encCascadeChildRequest,
    show ∀ r, decodeMultiKeyRequest (encProd encUnary encBits r) = r from
      decodeMultiKeyRequest_encode]
  rw [← OracleComp.evalWith_eq_interpret, cascadeChildRouter, ProbOracleComp.runWith_map,
    OracleComp.evalWith_map]
  simpa only [PMF.map_comp, Function.comp_def, Prod.map_fst, List.length_nil] using h

private theorem eval_cascadePrefixHybridGame_eq_polyMulti (valid : ℕ → List Bool → Bool)
    (inLen depth count : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (adversary : OracleDistinguisher) (n : ℕ) (hwidth : 0 < inLen n)
    (halign : ∀ query, valid n query = true → inLen n ∣ query.length)
    (hlength : ∀ key block, block.length = inLen key.length →
      (family key block).length = key.length)
    (hpf : IsPrefixFreeOn (valid n) n (adversary n []))
    (hbudget : (adversary n []).IsQueryBounded (count n)) :
    let routerAdv : OracleDistinguisher := fun m aux =>
      encodedCascadeChildRouter (valid m) inLen family m (depth m) (adversary m aux)
    ProbComp.eval (cascadePrefixHybridGame valid inLen family adversary n (depth n)) =
      ProbComp.eval (prfPolyMultiRealGame inLen count family routerAdv n) ∧
    ProbComp.eval (cascadePrefixHybridGame valid inLen family adversary n (depth n + 1)) =
      ProbComp.eval (prfPolyMultiIdealGame inLen id count routerAdv n) := by
  classical
  let _ := (List.finite_length_le Bool (depth n * inLen n)).fintype
  have hrb := isQueryBounded_cascadeChildRouter (valid n) inLen family n (depth n) hbudget
  have hfixedLen : ∀ key block, key.length = n → block.length = inLen n →
      (family key block).length = n := fun key block hk hb =>
    (hlength key block (by rw [hk, hb])).trans hk
  constructor
  · have hpi : (PMF.uniformOfFintype (BitString (depth n * inLen n) → BitString n)).map
        (fun keys parent block =>
          BitString.ofList n (family (List.ofFn (keys parent)) (List.ofFn block))) =
        PMF.pi (fun _ => keyedChildFunctionLaw family (inLen n) n) := by
      simp only [keyedChildFunctionLaw, PMF.pi_map, PMF.pi_uniformOfFintype]
    rw [eval_cascadePrefixHybridGame_eq_childTables_real valid inLen family adversary n (depth n)
        hwidth halign hlength hpf, hpi,
      ← cascadeChildPrefixGame_eq_childTableGame, ← runWith_cascadeChildRouter_eq_prefixGame,
      runWith_cascadeChildChannelOracle_eq_finite _ hrb, eval_prfPolyMultiRealGame]
    simp only [keyedChildFunctionLaw, PMF.pi_map, PMF.pi_uniformOfFintype, PMF.bind_map,
      Function.comp_def]
    congr 1 with keys : 1
    rw [runWith_cascadeChildFiniteOracle_eq_encoded (valid n) inLen family halign _ hbudget]
    congr 2 with req : 1
    simp only [randomFunctionOracle_keyed hfixedLen]
  · rw [eval_cascadePrefixHybridGame_succ_eq_childTables_ideal valid inLen family adversary n
        (depth n) hwidth halign,
      ← PMF.pi_uniformOfFintype, ← cascadeChildPrefixGame_eq_childTableGame,
      ← runWith_cascadeChildRouter_eq_prefixGame,
      runWith_cascadeChildChannelOracle_eq_finite _ hrb]
    simp only [PMF.pi_uniformOfFintype, prfPolyMultiIdealGame, id_eq, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbOracleComp.eval_run, ProbComp.eval_pure]
    exact congrArg _ (funext fun table =>
      runWith_cascadeChildFiniteOracle_eq_encoded (valid n) inLen family halign table hbudget)

/-- Signed adjacent-hybrid gap for the sampled single-key distinguisher. Keeping the sign
allows further averaging across depths before taking the absolute value. -/
private theorem succProbability_cascadePrefixHybridGame_succ_eq
    (valid : ℕ → List Bool → Bool) (inLen depth count indexBits : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (adversary : OracleDistinguisher) (n : ℕ)
    (hwidth : 0 < inLen n) (halign : ∀ query, valid n query = true → inLen n ∣ query.length)
    (hlength : ∀ key block, block.length = inLen key.length →
      (family key block).length = key.length)
    (hpf : IsPrefixFreeOn (valid n) n (adversary n []))
    (hbudget : (adversary n []).IsQueryBounded (count n))
    (hcapacity : count n ≤ 2 ^ indexBits n) :
    let reduction := cascadeChildDistinguisher valid inLen depth count indexBits family adversary
    (Game.succProbability
      (ProbComp.eval (cascadePrefixHybridGame valid inLen family adversary n (depth n))) : ℝ) -
    Game.succProbability
      (ProbComp.eval (cascadePrefixHybridGame valid inLen family adversary n (depth n + 1))) =
      (↑(2 ^ indexBits n : ℕ) : ℝ) *
        ((Game.succProbability (ProbComp.eval (prfRealGame inLen family reduction n)) : ℝ) -
          Game.succProbability (ProbComp.eval (prfIdealGame inLen id reduction n))) := by
  have hfixedLen : ∀ key block, key.length = n → block.length = inLen n →
      (family key block).length = id n := fun key block hk hb =>
    (hlength key block (by rw [hk, hb])).trans hk
  obtain ⟨hbefore, hafter⟩ := eval_cascadePrefixHybridGame_eq_polyMulti valid inLen depth count
    family adversary n hwidth halign hlength hpf hbudget
  dsimp only at hbefore hafter ⊢
  rw [hbefore, hafter]
  exact succProbability_prfPolyMulti_sub_eq (outLen := id) hfixedLen
    (fun m aux => encodedCascadeChildRouter (valid m) inLen family m (depth m) (adversary m aux))
    indexBits hcapacity

/-- The adjacent cascade advantage equals the single-key advantage times the sampled channel
range, for an aligned prefix-free client whose query bound fits in that range. -/
theorem advantage_cascadePrefixHybridGame_succ_eq
    (valid : ℕ → List Bool → Bool) (inLen depth count indexBits : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (adversary : OracleDistinguisher) (n : ℕ)
    (hwidth : 0 < inLen n) (halign : ∀ query, valid n query = true → inLen n ∣ query.length)
    (hlength : ∀ key block, block.length = inLen key.length →
      (family key block).length = key.length)
    (hpf : IsPrefixFreeOn (valid n) n (adversary n []))
    (hbudget : (adversary n []).IsQueryBounded (count n))
    (hcapacity : count n ≤ 2 ^ indexBits n) :
    let reduction := cascadeChildDistinguisher valid inLen depth count indexBits family adversary
    Game.advantage
      (ProbComp.eval (cascadePrefixHybridGame valid inLen family adversary n (depth n)))
      (ProbComp.eval (cascadePrefixHybridGame valid inLen family adversary n (depth n + 1))) =
      (2 ^ indexBits n : ℕ) * Game.advantage
        (ProbComp.eval (prfRealGame inLen family reduction n))
        (ProbComp.eval (prfIdealGame inLen id reduction n)) := by
  exact Game.advantage_eq_mul_of_sub_eq <| by
    simpa only [NNReal.coe_natCast] using
      succProbability_cascadePrefixHybridGame_succ_eq valid inLen depth count indexBits family
        adversary n hwidth halign hlength hpf hbudget hcapacity

/-- Sample a depth with fair bits, then run the sampled child challenge at that depth.
An unused depth or child index rejects. -/
@[expose]
noncomputable def cascadeDistinguisher (valid : ℕ → List Bool → Bool)
    (inLen hops count : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (adversary : OracleDistinguisher) : OracleDistinguisher := fun n aux => do
  let depth ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (hops n))
  if depth < hops n then
    prfMultiSampledReduction family n (inLen n) n (count n) (Nat.log 2 (count n) + 1)
      (encodedCascadeChildRouter (valid n) inLen family n depth (adversary n aux))
  else pure false

/-- Sampling the depth and child channel preserves the client's external query budget. -/
theorem isQueryBounded_cascadeDistinguisher
    {valid : ℕ → List Bool → Bool} {inLen hops count : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool} {adversary : OracleDistinguisher}
    {n : ℕ} {aux : List Bool} {budget : ℕ}
    (hbudget : (adversary n aux).IsQueryBounded budget) :
    (cascadeDistinguisher valid inLen hops count family adversary n aux).IsQueryBounded budget := by
  unfold cascadeDistinguisher
  refine ((ProbOracleComp.IsQueryBounded.sample _).bind (m := budget) fun depth => ?_).mono
    (by simp)
  split
  · exact isQueryBounded_prfMultiSampledReduction family n (inLen n) n (count n) _
      (isQueryBounded_encodedCascadeChildRouter (valid n) inLen family n depth hbudget)
  · exact .pure _ _

/-- The uniform two-index reduction runs in strict oracle polynomial time. The numerical
functions provide the block width, depth bound and channel budget on unary inputs. -/
theorem isOraclePPT_cascadeDistinguisher
    {valid : ℕ → List Bool → Bool} {inLen hops count : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool} {adversary : OracleDistinguisher}
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hIn : ComputableInPolyTime inLen encUnary encUnary)
    (hhops : ComputableInPolyTime hops encUnary encUnary)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hLen : ∀ key block, block.length = inLen key.length → (family key block).length = key.length)
    (hEval : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hA : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (cascadeDistinguisher valid inLen hops count family adversary) := by
  have hrouter := isOraclePPTOn_encodedCascadeChildRouter hvalid hIn hLen hEval hA
  have hchild := isOraclePPTOn_prfMultiSampledReduction hEval hrouter
    (keyWidth := fun p => p.1.fst) (inWidth := fun p => inLen p.1.fst)
    (outWidth := fun p => p.1.fst) (count := fun p => count p.1.fst)
    (indexBits := fun p => Nat.log 2 (count p.1.fst) + 1)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  exact ((isPPTOn_sampleDyadicIndex (bound := fun p : ℕ × List Bool => hops p.1)
    (by polytime)).isOraclePPTOn (Operation := Unit)).bind_with
    (IsOraclePPTOn.ite (by polytime) hchild
      ((ComputableInPolyTime.const false).isPPTOn.isOraclePPTOn))

/-- The uniform reduction has exact loss equal to the product of its two fair-bit sampling
ranges. Every rejected index contributes the same result on both sides. -/
theorem advantage_cascade_eq_dyadic
    {valid : ℕ → List Bool → Bool} {inLen hops count : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool} {adversary : OracleDistinguisher} (n : ℕ)
    (hwidth : 0 < inLen n) (halign : ∀ query, valid n query = true → inLen n ∣ query.length)
    (hcut : ∀ query, valid n query = true → query.length ≤ hops n * inLen n)
    (hlength : ∀ key block, block.length = inLen key.length →
      (family key block).length = key.length)
    (hpf : IsPrefixFreeOn (valid n) n (adversary n []))
    (hbudget : (adversary n []).IsQueryBounded (count n)) :
    let reduction := cascadeDistinguisher valid inLen hops count family adversary
    Game.advantage
      (ProbComp.eval (prfRealGameOn valid (cascadeFamily inLen family) adversary n))
      (ProbComp.eval (prfIdealGameOn valid id adversary n)) =
    (↑(dyadicSize (hops n) * dyadicSize (count n)) : NNReal) *
      Game.advantage (ProbComp.eval (prfRealGame inLen family reduction n))
        (ProbComp.eval (prfIdealGame inLen id reduction n)) := by
  let reduction := cascadeDistinguisher valid inLen hops count family adversary
  let bits k := Nat.log 2 (count k) + 1
  let atDepth i := cascadeChildDistinguisher valid inLen (fun _ => i) count bits family adversary
  let run (B : OracleDistinguisher) (challenge : BitString (inLen n) → BitString n) :=
    OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
      (fun req : Unit × List Bool => PMF.pure (randomFunctionOracle (inLen n) challenge req.2)))
      (B n [])
  let mix (games : ℕ → Game) :=
    (PMF.uniformOfFintype (Fin (dyadicSize (hops n)))).bind fun i =>
      if i.val < hops n then games i.val else PMF.pure false
  have hmix (source : PMF (BitString (inLen n) → BitString n)) :
      source.bind (run reduction) = mix (fun i => source.bind (run (atDepth i))) := by
    simp only [run, reduction, cascadeDistinguisher, OracleComp.evalWith_bind,
      ProbOracleComp.evalWith_sumHandler_unifOracle_sample, ProbComp.eval_sampleDyadicIndex,
      PMF.bind_map, Function.comp_def, mix]
    rw [PMF.bind_comm source]
    congr 1 with i : 1
    split_ifs
    · rfl
    · simp only [OracleComp.evalWith_pure, PMF.bind_const]
  have hfixedLen (key block : List Bool) (hk : key.length = n) (hb : block.length = inLen n) :
      (family key block).length = n :=
    (hlength key block (by rw [hk, hb])).trans hk
  obtain ⟨hreal, hideal⟩ := eval_cascadeReduction_games inLen family reduction n hfixedLen
  have hrealMix : ProbComp.eval (prfRealGame inLen family reduction n) =
      mix (fun i => ProbComp.eval (prfRealGame inLen family (atDepth i) n)) :=
    hreal.trans ((hmix _).trans (congrArg mix (funext fun i =>
      (eval_cascadeReduction_games inLen family (atDepth i) n hfixedLen).1.symm)))
  have hidealMix : ProbComp.eval (prfIdealGame inLen id reduction n) =
      mix (fun i => ProbComp.eval (prfIdealGame inLen id (atDepth i) n)) :=
    hideal.trans ((hmix _).trans (congrArg mix (funext fun i =>
      (eval_cascadeReduction_games inLen family (atDepth i) n hfixedLen).2.symm)))
  have hsigned := Game.succProbability_hybrid_reduction
    (fun i => ProbComp.eval (cascadePrefixHybridGame valid inLen family adversary n i))
    (fun i => ProbComp.eval (prfRealGame inLen family (atDepth i) n))
    (fun i => ProbComp.eval (prfIdealGame inLen id (atDepth i) n))
    (hops n) (dyadicSize (hops n)) (lt_dyadicSize _).le (dyadicSize (count n) : ℝ)
    (fun i _ => succProbability_cascadePrefixHybridGame_succ_eq valid inLen (fun _ => i)
      count bits family adversary n hwidth halign hlength hpf hbudget (lt_dyadicSize _).le)
  change _ = _ * ((Game.succProbability
    (mix (fun i => ProbComp.eval (prfRealGame inLen family (atDepth i) n))) : ℝ) -
    Game.succProbability (mix (fun i => ProbComp.eval (prfIdealGame inLen id (atDepth i) n))))
    at hsigned
  rw [← hrealMix, ← hidealMix, eval_cascadePrefixHybridGame_zero,
    eval_cascadePrefixHybridGame_eq_ideal family adversary hcut] at hsigned
  exact Game.advantage_eq_mul_of_sub_eq
    (by simpa only [NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_mul] using hsigned)

/-- Boneh–Shoup's prefix-free cascade security, [BonehShoup2023], v0.6, Theorem 6.4
(printed p. 229), on a polynomial-time decidable domain of aligned words with a unary
polynomial-time block cap. The base PRF's key and output widths are both `n` bits. A
single strict fair-coin reduction samples both indices from dyadic ranges whose product
is polynomially bounded. Block width need only be positive eventually. -/
theorem PseudorandomFunctionOver.prefixFree_cascade
    {valid : ℕ → List Bool → Bool} {inLen hops : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOver inLen id family)
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hIn : ComputableInPolyTime inLen encUnary encUnary)
    (hhops : ComputableInPolyTime hops encUnary encUnary)
    (hwidth : ∀ᶠ n in Filter.atTop, 0 < inLen n)
    (halign : ∀ n query, valid n query = true → inLen n ∣ query.length)
    (hcut : ∀ n query, valid n query = true → query.length ≤ hops n * inLen n) :
    PrefixFreePseudorandomFunctionOn valid id (cascadeFamily inLen family) := by
  refine ⟨computableInPolyTime_cascadeFamily hIn hF.length_eq hF.polyTime,
    fun key query _ => length_cascadeFamily hF.length_eq key query, ?_⟩
  intro adversary hA
  obtain ⟨count, hcount, _, hbudget⟩ := hA.1.exists_computable_queryBound
  let reduction := cascadeDistinguisher valid inLen hops count family adversary
  have hppt := isOraclePPT_cascadeDistinguisher hvalid hIn hhops hcount
    hF.length_eq hF.polyTime hA.1
  have _ := hF.secure reduction hppt
  negligible eventually (hwidth.mono fun n hn => by
    have hq : (adversary n []).IsQueryBounded (count n) := by
      simpa only [List.length_nil, Nat.add_zero] using (hbudget n []).1
    exact (advantage_cascade_eq_dyadic n hn (halign n) (hcut n) hF.length_eq (hA.2 n) hq).le)

/-- Pointwise concrete bound of [BonehShoup2023], v0.6, Theorem 6.4, equation (6.15)
(printed p. 229). A prefix-free client with at most `count` queries on aligned words
of at most `hops` blocks has advantage at most `hops * count` times that of some
strict oracle-PPT reduction. The query predicate specifies the domain on bit words.
The witness is instantiated at a maximizing depth and channel for the given parameter. -/
theorem advantage_cascade_le_pointwise
    {valid : ℕ → List Bool → Bool} {inLen : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool} {adversary : OracleDistinguisher}
    (n hops count : ℕ)
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hIn : ComputableInPolyTime inLen encUnary encUnary)
    (hwidth : 0 < inLen n) (halign : ∀ query, valid n query = true → inLen n ∣ query.length)
    (hcut : ∀ query, valid n query = true → query.length ≤ hops * inLen n)
    (hlength : ∀ key block, block.length = inLen key.length →
      (family key block).length = key.length)
    (hEval : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hA : IsOraclePPT encBool adversary)
    (hpf : IsPrefixFreeOn (valid n) n (adversary n []))
    (hbudget : (adversary n []).IsQueryBounded count) :
    ∃ reduction : OracleDistinguisher, IsOraclePPT encBool reduction ∧
      (reduction n []).IsQueryBounded count ∧
      Game.advantage
        (ProbComp.eval (prfRealGameOn valid (cascadeFamily inLen family) adversary n))
        (ProbComp.eval (prfIdealGameOn valid id adversary n)) ≤
      (hops * count : ℕ) * Game.advantage
        (ProbComp.eval (prfRealGame inLen family reduction n))
        (ProbComp.eval (prfIdealGame inLen id reduction n)) := by
  let reduction (p : Fin hops × Fin count) :=
    cascadeChildDistinguisherAt valid inLen p.1.val count p.2.val family adversary
  let advantage (p : Fin hops × Fin count) :=
    Game.advantage (ProbComp.eval (prfRealGame inLen family (reduction p) n))
      (ProbComp.eval (prfIdealGame inLen id (reduction p) n))
  have hfixedLen (key block : List Bool) (hk : key.length = n) (hb : block.length = inLen n) :
      (family key block).length = n :=
    (hlength key block (by rw [hk, hb])).trans hk
  have hbound (ε : NNReal) (hstep : ∀ p, advantage p ≤ ε) :
      Game.advantage
        (ProbComp.eval (prfRealGameOn valid (cascadeFamily inLen family) adversary n))
        (ProbComp.eval (prfIdealGameOn valid id adversary n)) ≤ (hops * count : ℕ) * ε := by
    rw [← eval_cascadePrefixHybridGame_zero, ← eval_cascadePrefixHybridGame_eq_ideal family
      adversary hcut, Nat.cast_mul, mul_assoc]
    refine Game.advantage_hybrid_le
      (fun i => ProbComp.eval (cascadePrefixHybridGame valid inLen family adversary n i))
      hops (count * ε) fun i hi => ?_
    obtain ⟨hbefore, hafter⟩ := eval_cascadePrefixHybridGame_eq_polyMulti valid inLen (fun _ => i)
      (fun _ => count) family adversary n hwidth halign hlength hpf hbudget
    rw [hbefore, hafter]
    refine (advantage_prfPolyMulti_le_sum (outLen := id) (count := fun _ => count) hfixedLen
      (fun m aux => encodedCascadeChildRouter (valid m) inLen family m i (adversary m aux))).trans
      ?_
    calc _ ≤ ∑ _j ∈ Finset.range count, ε :=
          Finset.sum_le_sum fun j hj => hstep (⟨i, hi⟩, ⟨j, Finset.mem_range.mp hj⟩)
      _ = count * ε := by simp [nsmul_eq_mul]
  by_cases hgrid : Nonempty (Fin hops × Fin count)
  · let _ := hgrid
    obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ advantage Finset.univ_nonempty
    refine ⟨reduction p, isOraclePPT_cascadeChildDistinguisherAt p.1 count p.2 hvalid hIn
      hlength hEval hA, ?_, hbound (advantage p) (fun q => hp q (Finset.mem_univ q))⟩
    exact isQueryBounded_prfMultiReductionWithIndex family n (inLen n) n count p.2
      (isQueryBounded_encodedCascadeChildRouter (valid n) inLen family n p.1 hbudget)
  · refine ⟨fun _ _ => pure false, (ComputableInPolyTime.const false).isPPTOn.isOraclePPTOn,
      .pure _ _, ?_⟩
    have hzero := hbound 0 (fun p => (hgrid ⟨p⟩).elim)
    rw [mul_zero] at hzero
    exact hzero.trans zero_le

end Cslib.Crypto
