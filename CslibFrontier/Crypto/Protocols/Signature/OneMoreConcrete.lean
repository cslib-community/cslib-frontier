/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.Signature.OneMore
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Concrete one-more and random-oracle unforgeability bounds

This module proves concrete `Game.SuccWithin` transfers, query-bounded reductions, and tightness
refutations for `Cslib.Crypto.Signature` (`OneMore`) and `Cslib.Crypto.Protocols.ROMSignature`
(`RandomOracle`):

* **Multi-target to single-target reduction (`Cslib.Crypto.Signature.multiTargetToSingleTarget`):**
  For `N` independent uniform targets `Fin N → M`, planting a single uniform challenge at a
  uniform coordinate `iStar : Fin N` via `PMF.uniformOfFintype_bind_bind_adaptiveUpdate` gives
  `N⁻¹ * succProbability (multiTargetExperiment … A) ≤ succProbability (targetExperiment …)` and
  its `Game.SuccWithin` lift `Cslib.Crypto.Signature.multiTarget_succWithin_of_target` (extending
  `multiTarget_singleton` in `OneMore.lean` from `N = 1` to any `NeZero N`).
* **Zero-query and 1-query one-more security (`Cslib.Crypto.Signature.oneMoreGame`):** Any
  `IsQueryBounded 0` `ProbOracleComp` adversary in `oneMoreExperiment S targets 0` reduces cleanly
  to `multiTargetExperiment` (`succProbability_oneMoreExperiment_zero_le_multiTarget`). Conversely,
  for `N = 2` and `budget = 1`, `collisionAttack` establishes
  `not_succWithin_oneMoreGame_of_collisionAttack` whenever `ε n 1 < |M|⁻¹ * p`.
* **Lazy random-oracle guessing (`ROMSignature.succProbability_ufCma0Game_le`):**
  For any `ROMSignature.Scheme` whose verification queries `verPoint pk msg sig` and accepts at
  most `d` digests per query across `(msg, sig)`, every `CallBounded 0 hashes` forger succeeds in
  `ufCma0Game` and `sufCma0Game` with probability at most `((hashes + 1) * d : ℝ≥0) / |Digest|`.
-/

@[expose] public section

namespace Cslib.Crypto.Signature

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

section MultiTarget

variable {PK SK M Sig : Type}

/-- Resampling one coordinate `i` of a uniform `Fin N → M` vector with an independent uniform
`y : M` preserves the joint uniform distribution on `Fin N → M`. -/
theorem uniformOfFintype_update_eq {N : ℕ} [Fintype M] [Nonempty M] (i : Fin N)
    {ε : Type*} (g : (Fin N → M) → M → PMF ε) :
    ((PMF.uniformOfFintype (Fin N → M)).bind fun ys =>
      (PMF.uniformOfFintype M).bind fun y => g (Function.update ys i y) y) =
      (PMF.uniformOfFintype (Fin N → M)).bind fun z => g z (z i) := by
  have hrew : ∀ (ys : Fin N → M) (y : M),
      g (Function.update ys i y) y = g (Function.update ys i y) ((Function.update ys i y) i) :=
    fun ys y => by simp only [Function.update_self]
  simp_rw [hrew]
  exact Cslib.Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate
    (fun _ => i) (fun _ _ => rfl) (fun z => g z (z i))

/-- Plant a single challenge `y : M` at a uniformly sampled slot `iStar : Fin N` inside `N`
independent uniform targets and output `A`'s candidate preimage. -/
noncomputable def multiTargetToSingleTarget {N : ℕ} [NeZero N] [Fintype M] [Nonempty M]
    (A : PK → (Fin N → M) → ProbComp (PreimageClaim N Sig)) (pk : PK) (y : M) : ProbComp Sig := do
  let iStar ← ProbComp.uniform (Fin N)
  let ys ← ProbComp.uniform (Fin N → M)
  let out ← A pk (Function.update ys iStar y)
  pure out.preimage

private theorem inv_card_mul_pure_eq_uniform_bind {N : ℕ} [NeZero N]
    (idx : Fin N) (b : Bool) :
    (N : ℝ≥0∞)⁻¹ * PMF.pure b true =
      ((PMF.uniformOfFintype (Fin N)).bind fun i =>
        PMF.pure (decide (idx = i) && b)) true := by
  rw [PMF.bind_apply, tsum_fintype]
  cases b with
  | false => simp
  | true =>
    have hsingle : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        PMF.uniformOfFintype (Fin N) i * PMF.pure (decide (idx = i) && true) true =
          if idx = i then (N : ℝ≥0∞)⁻¹ else 0 := fun i _ => by
      by_cases hi : idx = i <;> simp [hi, PMF.uniformOfFintype_apply]
    rw [Finset.sum_congr rfl hsingle]
    simp

private theorem inv_card_mul_multiTarget_pk_le {N : ℕ} [NeZero N] [Fintype M] [Nonempty M]
    (S : Scheme PK SK M Sig) (A : PK → (Fin N → M) → ProbComp (PreimageClaim N Sig))
    (pk : PK) :
    (N : ℝ≥0∞)⁻¹ * ((PMF.uniformOfFintype (Fin N → M)).bind fun z =>
        (ProbComp.eval (A pk z)).bind fun out =>
          PMF.pure (S.verify pk (z out.index) out.preimage)) true ≤
      ((PMF.uniformOfFintype (Fin N)).bind fun i =>
        (PMF.uniformOfFintype M).bind fun y =>
          (PMF.uniformOfFintype (Fin N → M)).bind fun ys =>
            (ProbComp.eval (A pk (Function.update ys i y))).bind fun out =>
              PMF.pure (S.verify pk y out.preimage)) true := by
  classical
  have hinner (i : Fin N) :
      ((PMF.uniformOfFintype (Fin N → M)).bind fun z =>
        (ProbComp.eval (A pk z)).bind fun out =>
          PMF.pure (decide (out.index = i) && S.verify pk (z out.index) out.preimage)) true ≤
      ((PMF.uniformOfFintype M).bind fun y =>
        (PMF.uniformOfFintype (Fin N → M)).bind fun ys =>
          (ProbComp.eval (A pk (Function.update ys i y))).bind fun out =>
            PMF.pure (S.verify pk y out.preimage)) true := by
    rw [PMF.bind_comm]
    rw [uniformOfFintype_update_eq i (fun z y =>
      (ProbComp.eval (A pk z)).bind fun out => PMF.pure (S.verify pk y out.preimage))]
    simp only [PMF.bind_apply]
    refine tsum_le_tsum fun z => mul_le_mul' le_rfl (tsum_le_tsum fun out => ?_)
    by_cases hi : out.index = i <;> by_cases hv : S.verify pk (z out.index) out.preimage = true
    · subst hi; simp [hv]
    · simp [hi]
    · simp [hi]
    · simp [hi]
  have hsplit :
      (N : ℝ≥0∞)⁻¹ * ((PMF.uniformOfFintype (Fin N → M)).bind fun z =>
        (ProbComp.eval (A pk z)).bind fun out =>
          PMF.pure (S.verify pk (z out.index) out.preimage)) true =
      ((PMF.uniformOfFintype (Fin N)).bind fun i =>
        (PMF.uniformOfFintype (Fin N → M)).bind fun z =>
          (ProbComp.eval (A pk z)).bind fun out =>
            PMF.pure (decide (out.index = i) && S.verify pk (z out.index) out.preimage))
        true := by
    rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
    calc
      ∑' z, (N : ℝ≥0∞)⁻¹ * (PMF.uniformOfFintype (Fin N → M) z *
          ((ProbComp.eval (A pk z)).bind fun out =>
            PMF.pure (S.verify pk (z out.index) out.preimage)) true)
        = ∑' z, PMF.uniformOfFintype (Fin N → M) z * ((ProbComp.eval (A pk z)).bind fun out =>
            (PMF.uniformOfFintype (Fin N)).bind fun i =>
              PMF.pure (decide (out.index = i) && S.verify pk (z out.index) out.preimage))
            true := by
            refine tsum_congr fun z => ?_
            rw [mul_left_comm, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
            congr 1
            refine tsum_congr fun out => ?_
            rw [mul_left_comm, inv_card_mul_pure_eq_uniform_bind]
      _ = _ := by
            rw [← PMF.bind_apply]
            refine congr_arg (fun p : PMF Bool => p true) ?_
            calc
              ((PMF.uniformOfFintype (Fin N → M)).bind fun z =>
                (ProbComp.eval (A pk z)).bind fun out =>
                  (PMF.uniformOfFintype (Fin N)).bind fun i =>
                    PMF.pure (decide (out.index = i) && S.verify pk (z out.index) out.preimage))
                = (PMF.uniformOfFintype (Fin N → M)).bind fun z =>
                    (PMF.uniformOfFintype (Fin N)).bind fun i =>
                      (ProbComp.eval (A pk z)).bind fun out =>
                        PMF.pure (decide (out.index = i) &&
                          S.verify pk (z out.index) out.preimage) :=
                    congr_arg (PMF.bind (PMF.uniformOfFintype (Fin N → M)))
                      (funext fun z => PMF.bind_comm _ _ _)
              _ = _ := PMF.bind_comm _ _ _
  rw [hsplit, PMF.bind_apply, PMF.bind_apply]
  exact tsum_le_tsum fun i => mul_le_mul' le_rfl (hinner i)

/-- Concrete multi-target to single-target reduction: dividing an `N`-target solver's success
probability by `N` bounds it by the single-target solver `multiTargetToSingleTarget A`. -/
theorem inv_card_mul_succProbability_multiTarget_le_target {N : ℕ} [NeZero N]
    [Fintype M] [Nonempty M] (S : Scheme PK SK M Sig)
    (A : PK → (Fin N → M) → ProbComp (PreimageClaim N Sig)) :
    (N : ℝ≥0)⁻¹ *
        Experiment.succProbability
          (multiTargetExperiment S (fun _ => ProbComp.uniform (Fin N → M)) A) ≤
      Experiment.succProbability
        (targetExperiment S (fun _ => ProbComp.uniform M) (multiTargetToSingleTarget A)) := by
  simp only [Experiment.succProbability, Game.succProbability, targetExperiment,
    multiTargetExperiment, multiTargetToSingleTarget, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.bind_bind]
  rw [← ENNReal.coe_le_coe, ENNReal.coe_mul, ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne N)),
    ENNReal.coe_natCast, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), PMF.bind_apply, PMF.bind_apply,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun keys => ?_
  rw [mul_left_comm]
  refine mul_le_mul' le_rfl ?_
  conv_rhs => arg 1; simp only [PMF.bind_bind, PMF.pure_bind]; rw [PMF.bind_comm]
  exact inv_card_mul_multiTarget_pk_le S A keys.1

/-- Concrete `Game.SuccWithin` multi-target transfer: if `multiTargetToSingleTarget` preserves
admissibility into `WithinTarget` via `mapRes`, any `(WithinTarget, ε)` single-target bound gives
`(WithinMT, N * ε ∘ mapRes)` multi-target security. -/
theorem multiTarget_succWithin_of_target {N : ℕ} [NeZero N] [Fintype M] [Nonempty M]
    (S : Scheme PK SK M Sig) {ResMT ResT : Type*}
    {WithinMT : ℕ → ResMT → (PK → (Fin N → M) → ProbComp (PreimageClaim N Sig)) → Prop}
    {WithinTarget : ℕ → ResT → (PK → M → ProbComp Sig) → Prop}
    {ε : ℕ → ResT → ℝ≥0} (mapRes : ℕ → ResMT → ResT)
    (hclosed : ∀ n r A, WithinMT n r A → WithinTarget n (mapRes n r) (multiTargetToSingleTarget A))
    (hsec : Game.SuccWithin
      (fun A _ => ProbComp.eval (targetExperiment S (fun _ => ProbComp.uniform M) A))
      WithinTarget ε) :
    Game.SuccWithin
      (fun A _ => ProbComp.eval
        (multiTargetExperiment S (fun _ => ProbComp.uniform (Fin N → M)) A))
      WithinMT (fun n r => (N : ℝ≥0) * ε n (mapRes n r)) := by
  intro n r A hw
  have hred := inv_card_mul_succProbability_multiTarget_le_target S A
  have ht := hsec n (mapRes n r) (multiTargetToSingleTarget A) (hclosed n r A hw)
  calc
    Game.succProbability (ProbComp.eval
        (multiTargetExperiment S (fun _ => ProbComp.uniform (Fin N → M)) A))
      = (N : ℝ≥0) * ((N : ℝ≥0)⁻¹ * Experiment.succProbability
          (multiTargetExperiment S (fun _ => ProbComp.uniform (Fin N → M)) A)) := by
          rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_mul]
    _ ≤ (N : ℝ≥0) * ε n (mapRes n r) :=
          mul_le_mul_of_nonneg_left (hred.trans ht) bot_le

end MultiTarget

section OneMoreGame

variable {PK SK M Sig : Type}

/-- `oneMoreExperiment` packaged as a `Game` for `Game.SuccWithin`. -/
noncomputable def oneMoreGame {N : ℕ} (S : Scheme PK SK M Sig) (targets : PK → ProbComp (Fin N → M))
    (budget : ℕ)
    (A : PK → (Fin N → M) → ProbOracleComp (fun _ : M => Sig) (List (PreimageClaim N Sig)))
    (_ : ℕ) : Game :=
  ProbComp.eval (oneMoreExperiment S targets budget A)

/-- Concrete query-budget predicate: on every key and target tuple, `A` makes at most `budget`
signing calls. -/
def WithinOneMoreQueries {N : ℕ} (_ : ℕ) (budget : ℕ)
    (A : PK → (Fin N → M) → ProbOracleComp (fun _ : M => Sig) (List (PreimageClaim N Sig))) :
    Prop :=
  ∀ pk ys, (A pk ys).IsQueryBounded budget

/-- An `IsQueryBounded 0` oracle computation never triggers external queries, so evaluating any
Boolean predicate over `(prog.runLog oracle)` matches running `prog` against any memoryless oracle
`oracle'` with an empty log. -/
theorem eval_map_runLog_of_isQueryBounded_zero {Q R α : Type}
    (prog : ProbOracleComp (fun _ : Q => R) α) (hzero : prog.IsQueryBounded 0)
    (oracle oracle' : Q → ProbComp R) (k : α → List (Q × R) → Bool) :
    (ProbComp.eval (prog.runLog oracle)).map (fun p => k p.1 p.2) =
      (ProbComp.eval (prog.run oracle')).map (fun a => k a []) := by
  induction prog using OracleComp.induction with
  | pure a =>
    simp only [ProbOracleComp.runLog, ProbOracleComp.runState_pure, StateT.run_pure,
      ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_map]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind] at hzero ⊢
    cases q with
    | inl m =>
      have hsub := (OracleComp.IsCostBounded.liftBind_iff).mp hzero
      have hcont : ∀ r, ProbOracleComp.IsQueryBounded (cont r) 0 := fun r => by
        have hr := hsub.2 r
        simpa only [PFunctor.FreeM.bind_eq_bind, pure_bind, Sum.elim_inl, Nat.sub_zero] using hr
      simp only [ProbOracleComp.runLog, ProbOracleComp.runState_bind,
        ProbOracleComp.run_bind, ProbComp.eval_bind, PMF.map_bind]
      have hsample :
          (ProbOracleComp.runState (OracleComp.query (Sum.inl m) :
              ProbOracleComp (fun _ : Q => R) (Fin (m + 1)))
            (fun q log => (fun r => (r, log ++ [(q, r)])) <$> oracle q)).run [] =
            (fun r => (r, [])) <$> ProbComp.unifFin m := by
        simp only [ProbOracleComp.runState, OracleComp.interpret_query, OracleComp.sumHandler,
          StateT.run_lift]
        rfl
      have hsample' :
          ProbOracleComp.run (OracleComp.query (Sum.inl m) :
              ProbOracleComp (fun _ : Q => R) (Fin (m + 1))) oracle' =
            ProbComp.unifFin m := by
        simp only [ProbOracleComp.run, OracleComp.interpret_query, OracleComp.sumHandler]
      rw [StateT.run_bind, hsample, hsample']
      simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.map_bind, PMF.bind_map]
      exact congr_arg (PMF.bind (ProbComp.eval (ProbComp.unifFin m)))
        (funext fun r => ih r (hcont r))
    | inr x =>
      exfalso
      have h1 : 1 ≤ 0 := ((OracleComp.IsCostBounded.liftBind_iff).mp hzero).1
      omega

/-- Convert a `ProbOracleComp` adversary into a pure `ProbComp` single-claim solver by running it
against a dummy pure oracle and reading the head claim. -/
noncomputable def zeroQueryToMultiTarget {N : ℕ} [NeZero N] [Nonempty Sig]
    (A : PK → (Fin N → M) → ProbOracleComp (fun _ : M => Sig) (List (PreimageClaim N Sig)))
    (pk : PK) (ys : Fin N → M) : ProbComp (PreimageClaim N Sig) := do
  match ← (A pk ys).run (fun _ => pure (Classical.arbitrary Sig)) with
  | c :: _ => pure c
  | [] => pure ⟨0, Classical.arbitrary Sig⟩

/-- Every `IsQueryBounded 0` one-more adversary reduces cleanly to `multiTargetExperiment`. -/
theorem succProbability_oneMoreExperiment_zero_le_multiTarget {N : ℕ} [NeZero N] [Nonempty Sig]
    (S : Scheme PK SK M Sig) (targets : PK → ProbComp (Fin N → M))
    (A : PK → (Fin N → M) → ProbOracleComp (fun _ : M => Sig) (List (PreimageClaim N Sig)))
    (hzero : WithinOneMoreQueries 0 0 A) :
    Experiment.succProbability (oneMoreExperiment S targets 0 A) ≤
      Experiment.succProbability (multiTargetExperiment S targets (zeroQueryToMultiTarget A)) := by
  simp only [Experiment.succProbability, Game.succProbability, oneMoreExperiment,
    multiTargetExperiment, zeroQueryToMultiTarget, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun keys => mul_le_mul' le_rfl ?_
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun ys => mul_le_mul' le_rfl ?_
  have hlog := eval_map_runLog_of_isQueryBounded_zero (A keys.1 ys) (hzero keys.1 ys)
    (S.sign keys.2) (fun _ => pure (Classical.arbitrary Sig))
    (fun claims log => oneMoreAccept S keys.1 ys 0 claims log)
  have hlhs :
      ((ProbComp.eval ((A keys.1 ys).runLog (S.sign keys.2))).bind fun x =>
        PMF.pure (oneMoreAccept S keys.1 ys 0 x.1 x.2)) true =
      ((ProbComp.eval ((A keys.1 ys).run (fun _ => pure (Classical.arbitrary Sig)))).bind
        fun claims => PMF.pure (oneMoreAccept S keys.1 ys 0 claims [])) true := by
    exact congr_arg (fun p : PMF Bool => p true) hlog
  conv_rhs => arg 1; rw [PMF.bind_bind]
  rw [hlhs, PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun claims => mul_le_mul' le_rfl ?_
  rcases claims with _ | ⟨c, _ | ⟨d, ds⟩⟩
  · simp [oneMoreAccept]
  · simp [oneMoreAccept]
  · simp [oneMoreAccept]

/-- Concrete `collisionAttack` refutation: against `oneMoreGame S (uniform (Fin 2 → M)) 1`, no
security bound strictly below `|M|⁻¹ * p` holds for `1`-query adversaries when `S` has injective
verification and signing validation probability `p`. -/
theorem not_succWithin_oneMoreGame_of_collisionAttack [Fintype M] [Nonempty M]
    (S : Scheme PK SK M Sig)
    (hfunctional : ∀ pk y z s, S.verify pk y s = true → S.verify pk z s = true → y = z)
    {ε : ℕ → ℕ → ℝ≥0} {n : ℕ}
    (hlt : ε n 1 < (Fintype.card M : ℝ≥0)⁻¹ *
      Experiment.succProbability (signingCorrectnessExperiment S (fun _ => ProbComp.uniform M))) :
    ¬ Game.SuccWithin (oneMoreGame S (fun _ => ProbComp.uniform (Fin 2 → M)) 1)
        WithinOneMoreQueries ε := by
  intro hsec
  have hle := hsec n 1 collisionAttack (fun pk targets => collisionAttack_queryBounded pk targets)
  change Experiment.succProbability
    (oneMoreExperiment S (fun _ => ProbComp.uniform (Fin 2 → M)) 1 collisionAttack) ≤ ε n 1 at hle
  rw [succProbability_collisionAttack_uniform S hfunctional] at hle
  exact not_lt_of_ge hle hlt

end OneMoreGame

end Cslib.Crypto.Signature

namespace Cslib.Crypto.Protocols.ROMSignature

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

open Classical in
private noncomputable def badCacheBool {PK M Sig Query Digest : Type}
    (verPoint : PK → M → Sig → Query) (verCheck : PK → M → Sig → Digest → Bool)
    (pk : PK) : List (Query × Digest) → Bool := fun cache =>
  cache.any fun qc =>
    decide (∃ msg sig, verPoint pk msg sig = qc.1 ∧ verCheck pk msg sig qc.2 = true)

open Classical in
private theorem prob_badCache_oracle_le {PK M Sig Query Digest : Type}
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (verPoint : PK → M → Sig → Query) (verCheck : PK → M → Sig → Digest → Bool)
    (pk : PK) (d : ℕ)
    (hbound : ∀ q,
      (Finset.univ.filter (fun c => ∃ msg sig,
        verPoint pk msg sig = q ∧ verCheck pk msg sig c = true)).card ≤ d)
    (q : Query) (cache : List (Query × Digest)) :
    ((oracle Digest q cache).map (fun p => badCacheBool verPoint verCheck pk p.2)) true ≤
      (if badCacheBool verPoint verCheck pk cache then 1 else 0) +
        (d : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹ := by
  by_cases hbad : badCacheBool verPoint verCheck pk cache = true
  · simp only [hbad, ↓reduceIte]
    exact (PMF.coe_le_one _ true).trans le_self_add
  · have hbadF : badCacheBool verPoint verCheck pk cache = false := Bool.eq_false_iff.mpr hbad
    simp only [hbadF, Bool.false_eq_true, ↓reduceIte, zero_add]
    change (((oracle Digest q).run cache).map (fun p => badCacheBool verPoint verCheck pk p.2))
      true ≤ _
    cases hl : cache.lookup q with
    | some c =>
      rw [run_oracle_of_lookup_eq_some hl, PMF.pure_map, PMF.pure_apply, hbadF]
      simp
    | none =>
      rw [run_oracle_of_lookup_eq_none hl, PMF.map_bind, PMF.bind_apply]
      simp only [PMF.pure_map]
      have hstep : ∀ c : Digest,
          (PMF.pure (badCacheBool verPoint verCheck pk ((q, c) :: cache))) true =
            if (∃ msg sig, verPoint pk msg sig = q ∧ verCheck pk msg sig c = true) then 1
            else 0 := fun c => by
        by_cases hc : ∃ msg sig, verPoint pk msg sig = q ∧ verCheck pk msg sig c = true
        · simp [badCacheBool, hc]
        · have hnot : (cache.any fun qc => decide (∃ msg sig,
              verPoint pk msg sig = qc.1 ∧ verCheck pk msg sig qc.2 = true)) = false := hbadF
          simp [badCacheBool, List.any_cons, hc, hnot]
      calc
        ∑' c, PMF.uniformOfFintype Digest c *
            (PMF.pure (badCacheBool verPoint verCheck pk ((q, c) :: cache))) true
          = (Finset.univ.filter (fun c => ∃ msg sig,
              verPoint pk msg sig = q ∧ verCheck pk msg sig c = true)).card *
                (Fintype.card Digest : ℝ≥0∞)⁻¹ := by
              rw [tsum_fintype]
              simp only [hstep, mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const,
                nsmul_eq_mul, add_zero, PMF.uniformOfFintype_apply]
        _ ≤ (d : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹ :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hbound q)) bot_le

open Classical in
private theorem prob_badCache_handler_le {PK SK M Sig Query Digest α : Type}
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (scheme : Scheme PK SK M Sig Query Digest)
    (verPoint : PK → M → Sig → Query) (verCheck : PK → M → Sig → Digest → Bool)
    (pk : PK) (sk : SK) (d : ℕ)
    (hbound : ∀ q,
      (Finset.univ.filter (fun c => ∃ msg sig,
        verPoint pk msg sig = q ∧ verCheck pk msg sig c = true)).card ≤ d)
    (prog : OracleComp (ForgerSpec M Query Sig Digest) α) (hashes : ℕ)
    (hsign : OracleComp.IsCostBounded signingCost prog 0)
    (hhash : OracleComp.IsCostBounded hashCost prog hashes)
    (cache : List (Query × Digest)) (signed : List M) :
    (((OracleComp.interpret (handler scheme sk) prog).run (cache, signed)).map
        fun r => badCacheBool verPoint verCheck pk r.2.1) true ≤
      (if badCacheBool verPoint verCheck pk cache then 1 else 0) +
        (hashes : ℝ≥0∞) * ((d : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹) := by
  induction prog using OracleComp.induction generalizing hashes cache signed with
  | pure a =>
    simp only [OracleComp.interpret_pure, StateT.run_pure]
    by_cases hbad : badCacheBool verPoint verCheck pk cache = true
    · simp [hbad]
    · simp [hbad]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind] at hsign hhash ⊢
    cases q with
    | inl m =>
      exfalso
      have h1 : 1 ≤ 0 := ((OracleComp.IsCostBounded.liftBind_iff).mp hsign).1
      omega
    | inr x =>
      have hsub := (OracleComp.IsCostBounded.liftBind_iff).mp hhash
      have h1 : 1 ≤ hashes := hsub.1
      have hcontHash : ∀ r, OracleComp.IsCostBounded hashCost (cont r) (hashes - 1) := fun r => by
        have hr := hsub.2 r
        simpa only [PFunctor.FreeM.bind_eq_bind, pure_bind, hashCost] using hr
      have hcontSign : ∀ r, OracleComp.IsCostBounded signingCost (cont r) 0 := fun r => by
        have hr := ((OracleComp.IsCostBounded.liftBind_iff).mp hsign).2 r
        simpa only [PFunctor.FreeM.bind_eq_bind, pure_bind, signingCost] using hr
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
      dsimp only [StateT.run]
      simp only [handler, Bind.bind, Pure.pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
        PMF.bind_apply]
      have hstep_sum :
          ∑' p : Digest × List (Query × Digest), oracle Digest x cache p *
              (if badCacheBool verPoint verCheck pk p.2 then 1 else 0) =
            ((oracle Digest x cache).map
              (fun p => badCacheBool verPoint verCheck pk p.2)) true := by
        rw [PMF.map_apply]
        refine tsum_congr fun p => ?_
        by_cases hp : badCacheBool verPoint verCheck pk p.2 = true <;> simp [hp, eq_comm]
      calc
        ∑' p : Digest × List (Query × Digest), oracle Digest x cache p *
            (((OracleComp.interpret (handler scheme sk) (cont p.1)).run (p.2, signed)).map
              fun r => badCacheBool verPoint verCheck pk r.2.1) true
          ≤ ∑' p : Digest × List (Query × Digest), oracle Digest x cache p *
              ((if badCacheBool verPoint verCheck pk p.2 then 1 else 0) +
                ((hashes - 1 : ℕ) : ℝ≥0∞) * ((d : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹)) :=
            tsum_le_tsum fun p => mul_le_mul' le_rfl (ih p.1 (hashes - 1) (hcontSign p.1)
              (hcontHash p.1) p.2 signed)
        _ = ((oracle Digest x cache).map (fun p => badCacheBool verPoint verCheck pk p.2)) true +
              ((hashes - 1 : ℕ) : ℝ≥0∞) * ((d : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹) := by
            simp_rw [mul_add, CompleteLattice.summable.tsum_add CompleteLattice.summable,
              ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, hstep_sum]
        _ ≤ (if badCacheBool verPoint verCheck pk cache then 1 else 0) +
              (d : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹ +
              ((hashes - 1 : ℕ) : ℝ≥0∞) * ((d : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹) :=
            add_le_add (prob_badCache_oracle_le verPoint verCheck pk d hbound x cache) le_rfl
        _ = (if badCacheBool verPoint verCheck pk cache then 1 else 0) +
              (hashes : ℝ≥0∞) * ((d : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹) := by
            rw [add_assoc, ← one_add_mul,
              show (1 : ℝ≥0∞) + ((hashes - 1 : ℕ) : ℝ≥0∞) = (hashes : ℝ≥0∞) by
                norm_cast; omega]

open Classical in
private theorem prob_verify_le_badCache {PK SK M Sig Query Digest : Type}
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (scheme : Scheme PK SK M Sig Query Digest)
    (verPoint : PK → M → Sig → Query) (verCheck : PK → M → Sig → Digest → Bool)
    (hver : ∀ pk msg sig,
      scheme.verify pk msg sig = verCheck pk msg sig <$> OracleComp.query (verPoint pk msg sig))
    (pk : PK) (d : ℕ)
    (hbound : ∀ q,
      (Finset.univ.filter (fun c => ∃ msg sig,
        verPoint pk msg sig = q ∧ verCheck pk msg sig c = true)).card ≤ d)
    (msg : M) (sig : Sig) (cache : List (Query × Digest)) :
    (((OracleComp.interpret (oracle Digest) (scheme.verify pk msg sig)).run cache).map
        Prod.fst) true ≤
      (if badCacheBool verPoint verCheck pk cache then 1 else 0) +
        (d : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹ := by
  rw [hver pk msg sig, OracleComp.interpret_map, StateT.run_map, OracleComp.interpret_query]
  dsimp only [Functor.map, StateT.map]
  by_cases hbad : badCacheBool verPoint verCheck pk cache = true
  · simp only [hbad, ↓reduceIte]
    exact (PMF.coe_le_one _ true).trans le_self_add
  · have hbadF : badCacheBool verPoint verCheck pk cache = false := Bool.eq_false_iff.mpr hbad
    simp only [hbadF, Bool.false_eq_true, ↓reduceIte, zero_add]
    simp only [Function.comp_def, PMF.map_bind, PMF.pure_map]
    cases hl : cache.lookup (verPoint pk msg sig) with
    | some c =>
      have hmem : (verPoint pk msg sig, c) ∈ cache := by
        have haux : ∀ l : List (Query × Digest),
            l.lookup (verPoint pk msg sig) = some c → (verPoint pk msg sig, c) ∈ l := by
          intro l
          induction l with
          | nil => simp [List.lookup]
          | cons hd tl ih =>
            simp only [List.lookup]
            split <;> intro h
            · cases h
              simp only [beq_iff_eq] at *
              rw [‹verPoint pk msg sig = hd.1›]
              exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih h)
        exact haux cache hl
      have hfalse : verCheck pk msg sig c = false := by
        by_contra htrue
        have hc : verCheck pk msg sig c = true := Bool.eq_true_of_not_eq_false htrue
        have hbadT : badCacheBool verPoint verCheck pk cache = true := by
          simp only [badCacheBool, List.any_eq_true, decide_eq_true_eq]
          exact ⟨(verPoint pk msg sig, c), hmem, msg, sig, rfl, hc⟩
        exact absurd hbadT (by simp [hbadF])
      rw [run_oracle_of_lookup_eq_some hl, PMF.pure_bind, PMF.pure_apply]
      simp [hfalse]
    | none =>
      rw [run_oracle_of_lookup_eq_none hl, PMF.bind_bind]
      simp only [PMF.pure_bind]
      rw [PMF.bind_apply]
      have hfilt : (Finset.univ.filter (fun c => verCheck pk msg sig c = true)).card ≤ d :=
        (Finset.card_le_card fun c hc => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          exact ⟨msg, sig, rfl, hc⟩).trans (hbound (verPoint pk msg sig))
      rw [tsum_fintype]
      calc
        ∑ c : Digest, PMF.uniformOfFintype Digest c * (PMF.pure (verCheck pk msg sig c)) true
          = (Finset.univ.filter (fun c => verCheck pk msg sig c = true)).card *
              (Fintype.card Digest : ℝ≥0∞)⁻¹ := by
              rw [Finset.sum_congr rfl fun c _ => show PMF.uniformOfFintype Digest c *
                  (PMF.pure (verCheck pk msg sig c)) true =
                  if verCheck pk msg sig c = true then
                    (Fintype.card Digest : ℝ≥0∞)⁻¹ else 0 from by
                by_cases hc : verCheck pk msg sig c = true <;>
                  simp [hc, PMF.uniformOfFintype_apply, PMF.pure_apply]]
              simp [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹ :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfilt) bot_le

open Classical in
private theorem prob_ufCma0_coins_le {PK SK M Sig Query Digest : Type}
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (scheme : Scheme PK SK M Sig Query Digest)
    (verPoint : PK → M → Sig → Query) (verCheck : PK → M → Sig → Digest → Bool)
    (hver : ∀ pk msg sig,
      scheme.verify pk msg sig = verCheck pk msg sig <$> OracleComp.query (verPoint pk msg sig))
    (pk : PK) (sk : SK) (d hashes : ℕ)
    (hbound : ∀ q,
      (Finset.univ.filter (fun c => ∃ msg sig,
        verPoint pk msg sig = q ∧ verCheck pk msg sig c = true)).card ≤ d)
    (prog : OracleComp (ForgerSpec M Query Sig Digest) (M × Sig))
    (hsign : OracleComp.IsCostBounded signingCost prog 0)
    (hhash : OracleComp.IsCostBounded hashCost prog hashes) :
    (Interactive.World.eval (world scheme sk)
      (worldRealize scheme pk (liftOracleForger prog)
        (fun verified _ pairs => verified && pairs.isEmpty))) true ≤
      ((hashes + 1 : ℕ) : ℝ≥0∞) * ((d : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹) := by
  rw [eval_world_worldRealize_liftOracleForger]
  have hmap := runWith_world_runLoggedForger_liftOracleForger scheme sk prog []
  have hrew :
      ((ProbOracleComp.runWith (forgerWorldImpl scheme sk)
          (runLoggedForger (liftOracleForger prog)) []).bind fun out =>
        ((OracleComp.interpret (oracle Digest) (scheme.verify pk out.1.1.1 out.1.1.2)).run
          out.2).bind fun verified => PMF.pure (verified.1 && out.1.2.isEmpty)) =
      (((OracleComp.interpret (handler scheme sk) prog).run ([], [])).bind fun x =>
        ((OracleComp.interpret (oracle Digest) (scheme.verify pk x.1.1 x.1.2)).run x.2.1).bind
          fun verified => PMF.pure (verified.1 && x.2.2.isEmpty)) := by
    rw [← hmap, PMF.bind_map]
    refine congr_arg (PMF.bind _) (funext fun ⟨⟨⟨msg, sig⟩, pairs⟩, cache⟩ => ?_)
    simp
  change ((ProbOracleComp.runWith (forgerWorldImpl scheme sk)
    (runLoggedForger (liftOracleForger prog)) []).bind fun out =>
      ((OracleComp.interpret (oracle Digest) (scheme.verify pk out.1.1.1 out.1.1.2)).run
        out.2).bind fun verified => PMF.pure (verified.1 && out.1.2.isEmpty)) true ≤ _
  rw [hrew, PMF.bind_apply]
  calc
    ∑' x, ((OracleComp.interpret (handler scheme sk) prog).run ([], [])) x *
        (((OracleComp.interpret (oracle Digest) (scheme.verify pk x.1.1 x.1.2)).run x.2.1).bind
          fun verified => PMF.pure (verified.1 && x.2.2.isEmpty)) true
      ≤ ∑' x, ((OracleComp.interpret (handler scheme sk) prog).run ([], [])) x *
          (((OracleComp.interpret (oracle Digest) (scheme.verify pk x.1.1 x.1.2)).run
            x.2.1).map Prod.fst) true := by
          refine tsum_le_tsum fun x => mul_le_mul' le_rfl ?_
          rw [PMF.bind_apply, PMF.map_apply]
          refine tsum_le_tsum fun v => ?_
          by_cases hv : v.1 = true <;> by_cases hx : x.2.2 = [] <;> simp [hv, hx]
    _ ≤ ∑' x, ((OracleComp.interpret (handler scheme sk) prog).run ([], [])) x *
          ((if badCacheBool verPoint verCheck pk x.2.1 then 1 else 0) +
            (d : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹) :=
          tsum_le_tsum fun x => mul_le_mul' le_rfl
            (prob_verify_le_badCache scheme verPoint verCheck hver pk d hbound x.1.1 x.1.2 x.2.1)
    _ = (((OracleComp.interpret (handler scheme sk) prog).run ([], [])).map fun r =>
            badCacheBool verPoint verCheck pk r.2.1) true +
          (d : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹ := by
          simp_rw [mul_add, CompleteLattice.summable.tsum_add CompleteLattice.summable,
            ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          congr 1
          rw [PMF.map_apply]
          refine tsum_congr fun x => ?_
          by_cases hx : badCacheBool verPoint verCheck pk x.2.1 = true <;> simp [hx, eq_comm]
    _ ≤ ((if badCacheBool verPoint verCheck pk [] then 1 else 0) +
          (hashes : ℝ≥0∞) * ((d : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹)) +
          (d : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹ :=
          add_le_add (prob_badCache_handler_le scheme verPoint verCheck pk sk d hbound prog
            hashes hsign hhash [] []) le_rfl
    _ = ((hashes + 1 : ℕ) : ℝ≥0∞) * ((d : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹) := by
          have hnil : badCacheBool verPoint verCheck pk [] = false := rfl
          simp only [hnil, Bool.false_eq_true, ↓reduceIte, zero_add, Nat.cast_add, Nat.cast_one,
            add_mul, one_mul]

open Classical in
/-- Concrete lazy random-oracle unforgeability bound in `ROMSignature.ufCma0Game`: if `verify`
makes a single query `verPoint pk msg sig` and accepts at most `d` digests per query across all
`(msg, sig)`, then any `CallBounded 0 hashes` forger succeeds with probability at most
`((hashes + 1) * d : ℝ≥0) / |Digest|`. -/
theorem succProbability_ufCma0Game_le {PK SK M Sig Query Digest : Type}
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (scheme : Scheme PK SK M Sig Query Digest)
    (verPoint : PK → M → Sig → Query) (verCheck : PK → M → Sig → Digest → Bool)
    (hver : ∀ pk msg sig,
      scheme.verify pk msg sig = verCheck pk msg sig <$> OracleComp.query (verPoint pk msg sig))
    (d : ℕ)
    (hbound : ∀ pk q,
      (Finset.univ.filter (fun c => ∃ msg sig,
        verPoint pk msg sig = q ∧ verCheck pk msg sig c = true)).card ≤ d)
    (forger : Forger PK M Sig Query Digest) (hashes : ℕ)
    (hcb : forger.CallBounded 0 hashes) :
    Game.succProbability (ufCma0Game scheme forger) ≤
      (((hashes + 1) * d : ℕ) : ℝ≥0) / Fintype.card Digest := by
  simp only [Game.succProbability, ufCma0Game]
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_div
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), div_eq_mul_inv, ENNReal.coe_natCast,
    ENNReal.coe_natCast]
  simp only [Bind.bind, PMF.bind_apply]
  calc
    ∑' keys, scheme.keyGen keys * ((forger.coins.bind fun s =>
        Interactive.World.eval (world scheme keys.2)
          (worldRealize scheme keys.1 (liftOracleForger (forger.forge keys.1 s))
            (fun verified _ pairs => verified && pairs.isEmpty))) true)
      ≤ ∑' keys, scheme.keyGen keys * ∑' s, forger.coins s *
          (((hashes + 1 : ℕ) : ℝ≥0∞) * ((d : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹)) := by
          refine tsum_le_tsum fun keys => mul_le_mul' le_rfl ?_
          rw [PMF.bind_apply]
          exact tsum_le_tsum fun s => mul_le_mul' le_rfl
            (prob_ufCma0_coins_le scheme verPoint verCheck hver keys.1 keys.2 d hashes
              (hbound keys.1) (forger.forge keys.1 s) (hcb keys.1 s).1 (hcb keys.1 s).2)
    _ = (((hashes + 1) * d : ℕ) : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹ := by
          simp_rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          rw [← mul_assoc, ← Nat.cast_mul]

open Classical in
/-- Concrete lazy random-oracle unforgeability bound in `ROMSignature.sufCma0Game` (via
`sufCma0Game_eq_ufCma0Game`). -/
theorem succProbability_sufCma0Game_le {PK SK M Sig Query Digest : Type}
    [DecidableEq M] [DecidableEq Sig] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (scheme : Scheme PK SK M Sig Query Digest)
    (verPoint : PK → M → Sig → Query) (verCheck : PK → M → Sig → Digest → Bool)
    (hver : ∀ pk msg sig,
      scheme.verify pk msg sig = verCheck pk msg sig <$> OracleComp.query (verPoint pk msg sig))
    (d : ℕ)
    (hbound : ∀ pk q,
      (Finset.univ.filter (fun c => ∃ msg sig,
        verPoint pk msg sig = q ∧ verCheck pk msg sig c = true)).card ≤ d)
    (forger : Forger PK M Sig Query Digest) (hashes : ℕ)
    (hcb : forger.CallBounded 0 hashes) :
    Game.succProbability (sufCma0Game scheme forger) ≤
      (((hashes + 1) * d : ℕ) : ℝ≥0) / Fintype.card Digest := by
  rw [sufCma0Game_eq_ufCma0Game]
  exact succProbability_ufCma0Game_le scheme verPoint verCheck hver d hbound forger hashes hcb

open Classical in
/-- `Game.SuccWithin` packaging for `ROMSignature.ufCma0Game` over `CallBounded 0 hashes`
forgers. -/
theorem succWithin_ufCma0Game {PK SK M Sig Query Digest : Type}
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (scheme : Scheme PK SK M Sig Query Digest)
    (verPoint : PK → M → Sig → Query) (verCheck : PK → M → Sig → Digest → Bool)
    (hver : ∀ pk msg sig,
      scheme.verify pk msg sig = verCheck pk msg sig <$> OracleComp.query (verPoint pk msg sig))
    (d : ℕ)
    (hbound : ∀ pk q,
      (Finset.univ.filter (fun c => ∃ msg sig,
        verPoint pk msg sig = q ∧ verCheck pk msg sig c = true)).card ≤ d) :
    Game.SuccWithin (fun (forger : Forger PK M Sig Query Digest) _ => ufCma0Game scheme forger)
      (fun _ hashes forger => forger.CallBounded 0 hashes)
      (fun _ hashes => (((hashes + 1) * d : ℕ) : ℝ≥0) / Fintype.card Digest) :=
  fun _ hashes forger hcb =>
    succProbability_ufCma0Game_le scheme verPoint verCheck hver d hbound forger hashes hcb

end Cslib.Crypto.Protocols.ROMSignature
