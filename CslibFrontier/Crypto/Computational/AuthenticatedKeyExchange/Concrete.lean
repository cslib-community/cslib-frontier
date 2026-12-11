/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.AuthenticatedKeyExchange.Static
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Complexity.Classes.AverageCase.Ensemble
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete security bounds and separations for authenticated key exchange

Packages `Cslib.Crypto.AKE` (`Protocol.run`, `Protocol.staticAdvantage`,
`Protocol.StaticallySecure`) into `Game.IndistinguishableWithin` bounds, concrete-to-asymptotic
bridges, guard-isolation and query-threshold theorems, and parametric `3`-query `IsOraclePPT`
attacks in the guarded, bounded-message word model ([BonehShoup2023], §21.9, pp. 885–888; remaining
a milestone toward Definition 21.1 since §18.1.1 round bounds and unguarded security remain open,
#5670):

* **Concrete predicates and asymptotic bridges:** `Protocol.idealAdvantage`,
  `Protocol.IdealSecureWithin`, `Protocol.StaticallySecureWithin`, and zero-loss recovery of
  `Protocol.StaticallySecure` from `Game.WithinQueries` (`Protocol.StaticallySecureWith` follows
  directly from `Game.Indistinguishable.of_queryBounded`). While
  `Protocol.IdealSecureWithin` and `Protocol.StaticallySecureWithin` quantify over arbitrary
  `{Within}`, the positive theorems here are purely query-bounded or hold uniformly for all
  `{Within}`; callers instantiating `{Within}` with time-based predicates such as
  `Game.WithinOracleTime` or `Game.WithinTimeAndQueries` inherit `ComputesOracleInTime`'s
  unbounded control-state, work-tape, and description-size caveat (#5285) and empty-auxiliary
  restriction (`aux = []`, #11287).
* **Guard isolation (`Protocol.TooLong`):** `challenger_preserves_boundedLengths` proves that
  `Protocol.run` only queries protocol algorithms on `Protocol.AdmissibleStepInput` inputs, so
  concrete security transfers across arbitrary changes on `TooLong` words
  (`eval_run_eq_of_step_eq_admissible`), and `idealSecureWithin_zero_of_no_finished_admissible`
  gives `0` advantage whenever no admissible step finishes, even if the unguarded step leaks on
  `TooLong` inputs.
* **Sharp `q ≤ 2` vs `q = 3` query threshold:** `idealSecureWithin_two_queries` proves exact
  `0` advantage for every protocol, idealization, and `2`-query adversary (`Game.WithinQueries`),
  contrasted with `3`-query `IsOraclePPT` attacks achieving exact `1` and `1 - 2 ^ (-m)`.
* **Self-partner finishing security and singleton key spaces:**
  `staticAdvantage_fresh_eq_zero_of_freshUserKey` and
  `staticallySecureWithin_zero_of_freshUserKey` give `0` advantage over arbitrary `{Within}` for
  `Protocol.OutputsFreshUserKey` protocols (a degenerate self-partner class where finishing steps
  name `input.user`, rather than a distinct registered peer), and
  `staticAdvantage_fresh_eq_zero_of_keyLength_zero` handles arbitrary self-partner
  (`out.partner = input.user`) steps at `keyLength n = 0`.
* **Parametric `3`-query attacks and `Idealization.exposed` separation:** `singleDeliverAdv`,
  `singleDeliverErrorAdv`, and `singleDeliverPredictAdv` yield exact `= 1` unregistered-partner
  refutations, exact `= 1 - (2 ^ (P.keyLength n) : ℝ≥0)⁻¹` predictable-key breaks, and an exact
  `1` vs `0` separation for `Idealization.exposed`.

## Main definitions

* `Cslib.Crypto.AKE.Protocol.idealAdvantage`: distinguishing advantage against arbitrary
  `Idealization` schedules.
* `Cslib.Crypto.AKE.Protocol.realExperiment`, `Cslib.Crypto.AKE.Protocol.idealExperiment`: game
  views passed to `Game.IndistinguishableWithin`.
* `Cslib.Crypto.AKE.Protocol.IdealSecureWithin`, `Cslib.Crypto.AKE.Protocol.StaticallySecureWithin`:
  resource-indexed concrete security predicates over arbitrary `{Within}`.
* `Cslib.Crypto.AKE.Protocol.AdmissibleStepInput`, `Cslib.Crypto.AKE.Challenger.BoundedLengths`:
  `Protocol.TooLong` input admissibility and challenger reachability invariant.
* `Cslib.Crypto.AKE.Protocol.OutputsFreshUserKey`: self-partnered uniform-key protocol property.
* `Cslib.Crypto.AKE.singleDeliverAdv`, `Cslib.Crypto.AKE.singleDeliverErrorAdv`,
  `Cslib.Crypto.AKE.singleDeliverPredictAdv`: parametric `3`-query active AKE distinguishers.

## Main results

* `Cslib.Crypto.AKE.Protocol.staticallySecure_of_queryBounded`: concrete-to-asymptotic bridge.
* `Cslib.Crypto.AKE.challenger_preserves_boundedLengths`,
  `Cslib.Crypto.AKE.eval_run_eq_of_step_eq_admissible`,
  `Cslib.Crypto.AKE.idealSecureWithin_zero_of_no_finished_admissible`: guard-isolation invariance.
* `Cslib.Crypto.AKE.idealSecureWithin_two_queries`: unconditional `q ≤ 2` zero advantage.
* `Cslib.Crypto.AKE.staticAdvantage_fresh_eq_zero_of_freshUserKey`,
  `Cslib.Crypto.AKE.staticallySecureWithin_zero_of_freshUserKey`,
  `Cslib.Crypto.AKE.staticAdvantage_fresh_eq_zero_of_keyLength_zero`: zero advantage for
  self-partnered fresh or `0`-bit-key steps.
* `Cslib.Crypto.AKE.staticAdvantage_singleDeliver_unregistered_eq_one`,
  `Cslib.Crypto.AKE.not_staticallySecureWithin_of_unregisteredPartner`,
  `Cslib.Crypto.AKE.not_staticallySecure_of_unregisteredPartner`,
  `Cslib.Crypto.AKE.staticAdvantage_singleDeliver_predictableKey_fresh_eq`,
  `Cslib.Crypto.AKE.staticAdvantage_singleDeliver_predictableKey_ge`,
  `Cslib.Crypto.AKE.not_staticallySecureWithin_of_predictableKey`,
  `Cslib.Crypto.AKE.not_staticallySecure_of_predictableKey`: concrete and asymptotic refutations.
* `Cslib.Crypto.AKE.idealSecureWithin_vulnerable_exposed`,
  `Cslib.Crypto.AKE.idealAdvantage_vulnerable_unexposed_eq_one`: `Idealization.exposed`
  separation.

## Implementation notes

`Protocol.AdmissibleStepInput` and `Challenger.BoundedLengths` are `Prop`-valued structures with
named fields describing the `Protocol.TooLong` guard invariant. Zero-advantage theorems share the
`Challenger.stripIdeal` state abstraction (`eval_run_stripIdeal_eq_none`), which erases
Experiment 1 classification, effective-key, and finished-key fields so both experiments match
`strippedChallenger`. All parametric `3`-query attacks are written through the reducible
abbreviations `singleDeliverErrorAdv` and `singleDeliverPredictAdv` and evaluated once via
`eval_singleDeliverAdv`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 21.9, Definition 21.1, pp. 885–888.
-/

public section

namespace Cslib.Crypto.AKE

open Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Concrete advantage and resource-indexed security predicates -/

section ConcretePredicates

variable (P : Protocol)

/-- Distinguishing advantage between Experiment 0 (`ideal = none`) and Experiment 1
(`ideal = some (idl n)`) for an arbitrary idealization schedule `idl`. -/
@[expose] noncomputable def Protocol.idealAdvantage (idl : ℕ → Idealization)
    (adversary : Adversary) (n : ℕ) : ℝ≥0 :=
  Game.advantage (ProbComp.eval (P.run none adversary n))
    (ProbComp.eval (P.run (some (idl n)) adversary n))

/-- `Protocol.idealAdvantage` at `{ partner := pf n }` reduces definitionally to
`Protocol.staticAdvantage`. -/
@[simp] theorem Protocol.idealAdvantage_partner_eq_staticAdvantage
    (pf : PartnerFunction) (adversary : Adversary) (n : ℕ) :
    P.idealAdvantage (fun k => { partner := pf k }) adversary n =
      P.staticAdvantage pf adversary n :=
  rfl

/-- Real-world experiment distribution of AKE protocol `P` (evaluated at `n`). -/
noncomputable abbrev Protocol.realExperiment (adversary : Adversary) (n : ℕ) : Game :=
  ProbComp.eval (P.run none adversary n)

/-- Ideal-world experiment distribution of AKE protocol `P` under schedule `idl` at `n`. -/
noncomputable abbrev Protocol.idealExperiment (idl : ℕ → Idealization)
    (adversary : Adversary) (n : ℕ) : Game :=
  ProbComp.eval (P.run (some (idl n)) adversary n)

/-- Concrete `(Within, ε)` security of `P` against idealization schedule `idl`. -/
abbrev Protocol.IdealSecureWithin (idl : ℕ → Idealization)
    {Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (ε : ℕ → Resource → ℝ≥0) : Prop :=
  Game.IndistinguishableWithin P.realExperiment (P.idealExperiment idl) Within ε

/-- Concrete `(Within, ε)` static security of `P` with respect to partner function `pf` (leaving
`Idealization.exposed` at its default `false`). -/
abbrev Protocol.StaticallySecureWithin (pf : PartnerFunction)
    {Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (ε : ℕ → Resource → ℝ≥0) : Prop :=
  Game.IndistinguishableWithin P.realExperiment
    (P.idealExperiment fun k => { partner := pf k }) Within ε

end ConcretePredicates

/-! ### Concrete-to-asymptotic recovery (`StaticallySecure`) -/

/-- Query-bounded concrete security with a polynomial-time partner function recovers
`Protocol.StaticallySecure`. -/
theorem Protocol.staticallySecure_of_queryBounded {P : Protocol} (pf : PartnerFunction)
    (hpf : ComputableInPolyTime (fun input : ℕ × List LogEntry => pf input.1 input.2)
      (encProd encUnary encLog) encClassification)
    {ε : ℕ → ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin P.realExperiment
      (P.idealExperiment fun k => { partner := pf k }) Game.WithinQueries ε)
    (hneg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => ε n (Q n))) :
    P.StaticallySecure :=
  ⟨pf, hpf, Game.Indistinguishable.of_queryBounded ε h hneg⟩

/-! ### Stateful run bridge and challenger invariant helpers -/

private theorem eval_protocol_run_eq_bind_runWith (P : Protocol) (ideal : Option Idealization)
    (adversary : Adversary) (n : ℕ) :
    ProbComp.eval (P.run ideal adversary n) =
      (ProbComp.eval (P.ttpInit n)).bind fun ttp =>
        (ProbOracleComp.runWith (fun q s => ProbComp.eval (challenger P n ideal q s))
          (adversary n []) { ttp }).map Prod.fst := by
  unfold Protocol.run
  rw [ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun ttp => ?_)
  rw [ProbComp.eval_bind, ← PMF.bind_pure_comp]
  simp only [Function.comp_def, ProbComp.eval_pure]
  exact congrArg (PMF.map Prod.fst)
    (ProbOracleComp.eval_run_interpret_eq_runWith (challenger P n ideal) (adversary n []) { ttp })

private theorem eval_runWith_handler_eq {P₁ P₂ : Protocol} {n : ℕ}
    (h₁ h₂ : Op × List Bool → Challenger → PMF (List Bool × Challenger))
    (htp : ProbComp.eval (P₁.ttpInit n) = ProbComp.eval (P₂.ttpInit n))
    (represent : Challenger → Challenger)
    (hrep_init : ∀ ttp : List Bool, represent { ttp } = { ttp })
    (invariant : Challenger → Prop)
    (hinv_init : ∀ ttp ∈ (ProbComp.eval (P₁.ttpInit n)).support, invariant { ttp })
    (hpreserve : ∀ q s, invariant s → ∀ ans s', (ans, s') ∈ (h₁ q s).support → invariant s')
    (hstep : ∀ q s, invariant s →
      (h₁ q s).map (fun (a, s') => (a, represent s')) = h₂ q (represent s))
    (adversary : Adversary) :
    (ProbComp.eval (P₁.ttpInit n)).bind (fun ttp =>
      (ProbOracleComp.runWith h₁ (adversary n []) { ttp }).map Prod.fst) =
    (ProbComp.eval (P₂.ttpInit n)).bind (fun ttp =>
      (ProbOracleComp.runWith h₂ (adversary n []) { ttp }).map Prod.fst) := by
  rw [htp]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ttp htt => ?_
  have h1 : ttp ∈ (ProbComp.eval (P₁.ttpInit n)).support := by simpa [htp] using htt
  have hfst := ProbOracleComp.runWith_map_fst_of_invariant h₁ h₂
    represent invariant hpreserve hstep (adversary n []) { ttp } (hinv_init ttp h1)
  simpa [hrep_init ttp] using hfst

private theorem eval_run_eq_of_challenger_invariant {P₁ P₂ : Protocol}
    {ideal₁ ideal₂ : Option Idealization} {n : ℕ}
    (htp : ProbComp.eval (P₁.ttpInit n) = ProbComp.eval (P₂.ttpInit n))
    (invariant : Challenger → Prop)
    (hinv_init : ∀ ttp ∈ (ProbComp.eval (P₁.ttpInit n)).support, invariant { ttp })
    (hpreserve : ∀ q s, invariant s → ∀ ans s',
      (ans, s') ∈ (ProbComp.eval (challenger P₁ n ideal₁ q s)).support → invariant s')
    (hstep : ∀ q s, invariant s →
      ProbComp.eval (challenger P₁ n ideal₁ q s) = ProbComp.eval (challenger P₂ n ideal₂ q s))
    (adversary : Adversary) :
    ProbComp.eval (P₁.run ideal₁ adversary n) = ProbComp.eval (P₂.run ideal₂ adversary n) := by
  rw [eval_protocol_run_eq_bind_runWith, eval_protocol_run_eq_bind_runWith]
  exact eval_runWith_handler_eq _ _ htp id (fun _ => rfl) invariant hinv_init hpreserve
    (fun q s hs => (PMF.map_id _).trans (hstep q s hs)) adversary

/-! ### Bounded-input invariant and `Protocol.TooLong` guard isolation -/

/-- A `StepInput` whose parameter matches `n` and whose identities, long-term key, instance state,
and incoming message satisfy `P.sizeBound n`. Every `P.step` call performed by `challenger` lies
within `AdmissibleStepInput`. -/
structure Protocol.AdmissibleStepInput (P : Protocol) (n : ℕ) (input : StepInput) : Prop where
  /-- The step input carries security parameter `n`. -/
  parameter_eq : input.parameter = n
  /-- The owning user identity fits within `P.sizeBound n`. -/
  not_tooLong_user : ¬ P.TooLong n input.user
  /-- The long-term key fits within `P.sizeBound n`. -/
  longTermKey_length_le : input.longTermKey.length ≤ P.sizeBound n
  /-- The local instance state fits within `P.sizeBound n`. -/
  state_length_le : input.state.length ≤ P.sizeBound n
  /-- The incoming message fits within `P.sizeBound n`. -/
  not_tooLong_message : ¬ P.TooLong n input.message

/-- Reachability invariant for a single honest user record in `Challenger.BoundedLengths`: its
identity and long-term key both fit within `P.sizeBound n`. -/
structure HonestUser.BoundedLengths (P : Protocol) (n : ℕ) (u : HonestUser) : Prop where
  /-- The user identity fits within `P.sizeBound n`. -/
  not_tooLong_id : ¬ P.TooLong n u.id
  /-- The long-term key fits within `P.sizeBound n`. -/
  longTermKey_length_le : u.longTermKey.length ≤ P.sizeBound n

/-- Reachability invariant for a single session instance in `Challenger.BoundedLengths`: its owning
user identity, long-term key, and local state fit within `P.sizeBound n`. -/
structure Instance.BoundedLengths (P : Protocol) (n : ℕ) (inst : Instance) : Prop where
  /-- The owning user identity fits within `P.sizeBound n`. -/
  not_tooLong_user : ¬ P.TooLong n inst.user
  /-- The long-term key fits within `P.sizeBound n`. -/
  longTermKey_length_le : inst.longTermKey.length ≤ P.sizeBound n
  /-- The local instance state fits within `P.sizeBound n`. -/
  state_length_le : inst.state.length ≤ P.sizeBound n

/-- Reachability invariant maintained by `challenger P n ideal`: every honest user record and every
created instance carries identities, long-term keys, and local state within `P.sizeBound n`, and
every instance belongs to a registered user. -/
structure Challenger.BoundedLengths (P : Protocol) (n : ℕ) (s : Challenger) : Prop where
  /-- Every registered honest user satisfies `HonestUser.BoundedLengths`. -/
  honest : ∀ u ∈ s.honest, u.BoundedLengths P n
  /-- Every created instance satisfies `Instance.BoundedLengths`. -/
  instances : ∀ inst ∈ s.instances, inst.BoundedLengths P n
  /-- Every created instance belongs to a registered user in `s`. -/
  instance_isRegistered : ∀ inst ∈ s.instances, s.isRegistered inst.user = true

private theorem Challenger.BoundedLengths.init (P : Protocol) (n : ℕ) (ttp : List Bool) :
    Challenger.BoundedLengths P n { ttp } := by
  constructor <;> simp

private theorem Challenger.BoundedLengths.admissibleStepInput {P : Protocol} {n : ℕ}
    {s : Challenger} (hs : Challenger.BoundedLengths P n s) {i : ℕ} {inst : Instance}
    {msg : List Bool} (hget : s.instances[i]? = some inst) (hlong : ¬ P.TooLong n msg) :
    P.AdmissibleStepInput n ⟨n, inst.user, inst.longTermKey, inst.role, inst.state, msg⟩ :=
  let hi := hs.instances inst (List.mem_of_getElem? hget)
  ⟨rfl, hi.not_tooLong_user, hi.longTermKey_length_le, hi.state_length_le, hlong⟩

private theorem Challenger.BoundedLengths.set_instance {P : Protocol} {n : ℕ} {s : Challenger}
    (hs : Challenger.BoundedLengths P n s) {i : ℕ} {inst inst' : Instance} {l : List LogEntry}
    (hget : s.instances[i]? = some inst) (hu : inst'.user = inst.user)
    (hk : inst'.longTermKey = inst.longTermKey) (hst : inst'.state.length ≤ P.sizeBound n) :
    Challenger.BoundedLengths P n ⟨s.ttp, s.honest, s.corrupt, s.instances.set i inst', l⟩ := by
  have hmem := List.mem_of_getElem? hget
  have hi := hs.instances inst hmem
  refine ⟨hs.honest, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨k, hklt, rfl⟩ := List.mem_iff_getElem.mp hj
    have hk' : k < s.instances.length := by simpa using hklt
    by_cases hki : k = i
    · subst hki
      simpa [hk'] using (⟨hu ▸ hi.not_tooLong_user, hk ▸ hi.longTermKey_length_le, hst⟩ :
        inst'.BoundedLengths P n)
    · rw [List.getElem_set_ne (by omega)]
      exact hs.instances s.instances[k] (List.getElem_mem hk')
  · obtain ⟨k, hklt, rfl⟩ := List.mem_iff_getElem.mp hj
    have hk' : k < s.instances.length := by simpa using hklt
    by_cases hki : k = i
    · subst hki
      simp only [List.getElem_set_self hklt, hu]
      exact hs.instance_isRegistered inst hmem
    · rw [List.getElem_set_ne (by omega)]
      exact hs.instance_isRegistered s.instances[k] (List.getElem_mem hk')

section GuardIsolation

variable (P : Protocol) (n : ℕ)

private theorem challenger_preserves_boundedLengths_deliver
    (ideal : Option Idealization) (req : List Bool) (s : Challenger)
    (hs : Challenger.BoundedLengths P n s) (ans : List Bool) (s' : Challenger)
    (hmem : (ans, s') ∈ (ProbComp.eval (challenger P n ideal (.deliver, req) s)).support) :
    Challenger.BoundedLengths P n s' := by
  cases hget : s.instances[(undelimit req).length]? with
  | none =>
    rw [challenger_deliver_of_getElem?_eq_none _ _ _ _ _ hget] at hmem
    exact (by simpa [ProbComp.eval_pure] using hmem : ans = [] ∧ s' = s).2 ▸ hs
  | some inst =>
    by_cases hlong : P.TooLong n (dropDelimited req)
    · rw [challenger_deliver_of_tooLong _ _ _ _ _ hlong] at hmem
      exact (by simpa [ProbComp.eval_pure] using hmem : ans = [] ∧ s' = s).2 ▸ hs
    · by_cases hrun : inst.phase = .running
      · supp_cases hmem [challenger_deliver_of_running _ _ _ _ _ inst hget hrun hlong] with
          ⟨out, hout, hmem'⟩
        have hst : out.state.length ≤ P.sizeBound n := by simpa using P.step_state_length _ out hout
        split_ifs at hmem'
        · cases ideal with
          | none =>
            supp_cases hmem'
            exact hs.set_instance hget rfl rfl hst
          | some idl =>
            supp_cases hmem'
            rw [List.set_set]
            exact hs.set_instance hget rfl rfl hst
        · supp_cases hmem'
          exact hs.set_instance hget rfl rfl hst
      · rw [challenger_deliver_of_not_running _ _ _ _ _ inst hget hrun] at hmem
        exact (by simpa [ProbComp.eval_pure] using hmem : ans = [] ∧ s' = s).2 ▸ hs

/-- `challenger P n ideal` preserves `Challenger.BoundedLengths P n` on every transition. -/
theorem challenger_preserves_boundedLengths (ideal : Option Idealization)
    (q : Op × List Bool) (s : Challenger) (hs : Challenger.BoundedLengths P n s)
    (ans : List Bool) (s' : Challenger)
    (hmem : (ans, s') ∈ (ProbComp.eval (challenger P n ideal q s)).support) :
    Challenger.BoundedLengths P n s' := by
  rcases q with ⟨op, req⟩
  cases op with
  | registerHonest =>
    rw [challenger_registerHonest] at hmem
    split_ifs at hmem with hbad
    · exact (by simpa [ProbComp.eval_pure] using hmem : ans = [] ∧ s' = s).2 ▸ hs
    · supp_cases hmem with ⟨out, hout, _, rfl⟩
      -- Appending an honest user preserves prior registrations and bounds the new record.
      refine ⟨fun u hu => (List.mem_append.mp hu).elim (hs.honest u) fun hnew => ?_,
        hs.instances, fun inst hi => ?_⟩
      · rw [List.mem_singleton.mp hnew]
        exact ⟨fun hl => hbad (Or.inr hl),
          P.registerHonest_output_length ⟨n, s.ttp, req, []⟩ _ hout⟩
      · have hreg := hs.instance_isRegistered inst hi
        simp only [Challenger.isRegistered, Challenger.isHonest, Challenger.findHonest,
          List.find?_append, Bool.or_eq_true] at hreg ⊢
        rcases hreg with hh | hc
        · left
          cases hf : s.honest.find? (·.id == inst.user) <;> simp_all
        · exact Or.inr hc
  | registerCorrupt =>
    rw [challenger_registerCorrupt] at hmem
    split_ifs at hmem
    · exact (by simpa [ProbComp.eval_pure] using hmem : ans = [] ∧ s' = s).2 ▸ hs
    · supp_cases hmem with ⟨out, _, _, rfl⟩
      refine ⟨hs.honest, hs.instances, fun inst hi => ?_⟩
      have hreg := hs.instance_isRegistered inst hi
      simp only [Challenger.isRegistered, Challenger.isCorrupt, Challenger.isHonest,
        Challenger.findHonest, Bool.or_eq_true, List.contains_iff_mem, List.mem_append] at hreg ⊢
      exact hreg.imp_right Or.inl
  | init role =>
    rw [challenger_init] at hmem
    cases hfind : s.findHonest req with
    | none => exact (by simpa [hfind, ProbComp.eval_pure] using hmem : ans = [] ∧ s' = s).2 ▸ hs
    | some u =>
      supp_cases hmem [hfind]
      -- The new instance copies a bounded registered user and starts with empty local state `[]`.
      have huB := hs.honest u (List.mem_of_find?_eq_some hfind)
      have heqId : u.id = req := by simpa [Challenger.findHonest] using List.find?_some hfind
      refine ⟨hs.honest,
        fun inst hi => (List.mem_append.mp hi).elim (hs.instances inst) fun hnew => ?_,
        fun inst hi => (List.mem_append.mp hi).elim (hs.instance_isRegistered inst) fun hnew => ?_⟩
      · rw [List.mem_singleton.mp hnew]
        exact ⟨huB.not_tooLong_id, huB.longTermKey_length_le, by simp⟩
      · rw [List.mem_singleton.mp hnew]
        change s.isRegistered u.id = true
        rw [heqId]
        simp [Challenger.isRegistered, Challenger.isHonest, hfind]
  | deliverTTP =>
    rw [challenger_deliverTTP] at hmem
    split_ifs at hmem
    · exact (by simpa [ProbComp.eval_pure] using hmem : ans = [] ∧ s' = s).2 ▸ hs
    · supp_cases hmem
      exact ⟨hs.honest, hs.instances, hs.instance_isRegistered⟩
  | deliver => exact challenger_preserves_boundedLengths_deliver P n ideal req s hs ans s' hmem

end GuardIsolation

private theorem step_eq_admissible_deliver {P₁ P₂ : Protocol} {ideal : Option Idealization}
    {n : ℕ} (hsb : P₁.sizeBound n = P₂.sizeBound n)
    (hstep : ∀ input : StepInput, P₁.AdmissibleStepInput n input →
      ProbComp.eval (P₁.step input) = ProbComp.eval (P₂.step input))
    {s : Challenger} (hs : Challenger.BoundedLengths P₁ n s) (req : List Bool) :
    ProbComp.eval (challenger P₁ n ideal (.deliver, req) s) =
      ProbComp.eval (challenger P₂ n ideal (.deliver, req) s) := by
  have htl : ∀ w, P₁.TooLong n w ↔ P₂.TooLong n w := fun w => by simp [Protocol.TooLong, hsb]
  cases hget : s.instances[(undelimit req).length]? with
  | none =>
    rw [challenger_deliver_of_getElem?_eq_none _ _ _ _ _ hget,
      challenger_deliver_of_getElem?_eq_none _ _ _ _ _ hget]
  | some inst =>
    by_cases hlong : P₁.TooLong n (dropDelimited req)
    · rw [challenger_deliver_of_tooLong _ _ _ _ _ hlong,
        challenger_deliver_of_tooLong _ _ _ _ _ ((htl _).mp hlong)]
    · by_cases hrun : inst.phase = .running
      · have hlong2 : ¬ P₂.TooLong n (dropDelimited req) := fun h => hlong ((htl _).mpr h)
        rw [challenger_deliver_of_running _ _ _ _ _ inst hget hrun hlong,
          challenger_deliver_of_running _ _ _ _ _ inst hget hrun hlong2]
        -- Both protocols agree on this admissible input; any finished step equalizes `keyLength`.
        have hseq := hstep _ (hs.admissibleStepInput hget hlong)
        simp only [ProbComp.eval_bind, hseq]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun out hout2 => ?_
        have hout1 : out ∈ (ProbComp.eval (P₁.step
            ⟨n, inst.user, inst.longTermKey, inst.role, inst.state, dropDelimited req⟩)).support :=
          hseq.symm ▸ hout2
        by_cases hfin : out.phase = .finished
        · have hkl : P₁.keyLength n = P₂.keyLength n :=
            (P₁.key_length _ out hout1 hfin).symm.trans (P₂.key_length _ out hout2 hfin)
          cases ideal <;> simp [hfin, effectiveKey, hkl]
        · simp [hfin]
      · rw [challenger_deliver_of_not_running _ _ _ _ _ inst hget hrun,
          challenger_deliver_of_not_running _ _ _ _ _ inst hget hrun]

/-- **Guard-isolation equivalence:** two protocols whose `ttpInit`, `sizeBound`, and guarded
oracle algorithms (`¬ TooLong` / `AdmissibleStepInput`, on the active `TTPInput` fields) agree
induce identical `Protocol.run` distributions for every adversary, regardless of arbitrary
divergence on `Protocol.TooLong` inputs or `keyLength` when no admissible step finishes. -/
theorem eval_run_eq_of_step_eq_admissible (P₁ P₂ : Protocol) (ideal : Option Idealization)
    (n : ℕ) (hsb : P₁.sizeBound n = P₂.sizeBound n)
    (htp : ProbComp.eval (P₁.ttpInit n) = ProbComp.eval (P₂.ttpInit n))
    (hregH : ∀ input : TTPInput, input.parameter = n → ¬ P₁.TooLong n input.user →
      input.message = [] →
      ProbComp.eval (P₁.registerHonest input) = ProbComp.eval (P₂.registerHonest input))
    (hregC : ∀ input : TTPInput, input.parameter = n →
      ¬ P₁.TooLong n input.user → ¬ P₁.TooLong n input.message →
      ProbComp.eval (P₁.registerCorrupt input) = ProbComp.eval (P₂.registerCorrupt input))
    (http : ∀ input : TTPInput, input.parameter = n → input.user = [] →
      ¬ P₁.TooLong n input.message →
      ProbComp.eval (P₁.ttpStep input) = ProbComp.eval (P₂.ttpStep input))
    (hstep : ∀ input : StepInput, P₁.AdmissibleStepInput n input →
      ProbComp.eval (P₁.step input) = ProbComp.eval (P₂.step input))
    (adversary : Adversary) :
    ProbComp.eval (P₁.run ideal adversary n) = ProbComp.eval (P₂.run ideal adversary n) := by
  refine eval_run_eq_of_challenger_invariant htp (Challenger.BoundedLengths P₁ n)
    (fun ttp _ => Challenger.BoundedLengths.init P₁ n ttp)
    (challenger_preserves_boundedLengths P₁ n ideal) (fun q s hs => ?_) adversary
  have htl : ∀ w, P₁.TooLong n w ↔ P₂.TooLong n w := fun w => by simp [Protocol.TooLong, hsb]
  rcases q with ⟨op, req⟩
  cases op with
  | registerHonest =>
    by_cases hbad : s.isRegistered req ∨ P₁.TooLong n req
    · simp [challenger_registerHonest, hbad, hbad.imp_right (htl req).mp]
    · have hnot1 : ¬ P₁.TooLong n req := fun hl => hbad (Or.inr hl)
      have hbad2 : ¬ (s.isRegistered req ∨ P₂.TooLong n req) := by simpa [htl req] using hbad
      simp only [challenger_registerHonest, hbad, hbad2, ite_false, ProbComp.eval_bind]
      rw [hregH ⟨n, s.ttp, req, []⟩ rfl hnot1 rfl]
  | registerCorrupt =>
    by_cases hbad : s.isHonest (undelimit req) ∨ P₁.TooLong n (undelimit req) ∨
        P₁.TooLong n (dropDelimited req)
    · simp [challenger_registerCorrupt, hbad, hbad.imp_right fun h => h.imp (htl _).mp (htl _).mp]
    · have hu : ¬ P₁.TooLong n (undelimit req) := fun hl => hbad (Or.inr (Or.inl hl))
      have hm : ¬ P₁.TooLong n (dropDelimited req) := fun hl => hbad (Or.inr (Or.inr hl))
      have hbad2 : ¬ (s.isHonest (undelimit req) ∨ P₂.TooLong n (undelimit req) ∨
          P₂.TooLong n (dropDelimited req)) := by
        simpa [htl] using hbad
      simp only [challenger_registerCorrupt, hbad, hbad2, ite_false, ProbComp.eval_bind]
      rw [hregC ⟨n, s.ttp, undelimit req, dropDelimited req⟩ rfl hu hm]
  | init role => simp [challenger_init]
  | deliverTTP =>
    by_cases hbad : P₁.TooLong n req
    · simp [challenger_deliverTTP, hbad, (htl req).mp hbad]
    · have hbad2 : ¬ P₂.TooLong n req := fun h => hbad ((htl req).mpr h)
      simp only [challenger_deliverTTP, hbad, hbad2, ite_false, ProbComp.eval_bind]
      rw [http ⟨n, s.ttp, [], req⟩ rfl rfl hbad]
  | deliver => exact step_eq_admissible_deliver hsb hstep hs req

/-! ### Sharp `q ≤ 2` unconditional zero-advantage query threshold -/

private structure TwoQueryInv (rem : ℕ) (s : Challenger) : Prop where
  rem_le : rem ≤ 2
  honest_eq_nil : 2 ≤ rem → s.honest = []
  instances_eq_nil : 1 ≤ rem → s.instances = []

private theorem challenger_twoQueryInv_step (P : Protocol) (n : ℕ) (idl : Idealization)
    (rem : ℕ) (q : Op × List Bool) (s : Challenger) (h : TwoQueryInv (rem + 1) s) :
    challenger P n none q s = challenger P n (some idl) q s ∧
      ∀ ans s', (ans, s') ∈ (ProbComp.eval (challenger P n none q s)).support →
        TwoQueryInv rem s' := by
  have hnone : ∀ i : ℕ, s.instances[i]? = none := fun i => by
    simp [h.instances_eq_nil (by omega)]
  -- With no instances created yet, every `.deliver` is refused and both worlds agree verbatim.
  have heq : challenger P n none q s = challenger P n (some idl) q s := by
    rcases q with ⟨op, req⟩
    cases op with
    | registerHonest => simp [challenger_registerHonest]
    | registerCorrupt => simp [challenger_registerCorrupt]
    | init role => simp [challenger_init]
    | deliverTTP => simp [challenger_deliverTTP]
    | deliver =>
      rw [challenger_deliver_of_getElem?_eq_none _ _ _ _ _ (hnone _),
        challenger_deliver_of_getElem?_eq_none _ _ _ _ _ (hnone _)]
  refine ⟨heq, fun ans s' hm => ?_⟩
  have hrem_le : rem + 1 ≤ 2 := h.rem_le
  by_cases hrem : 1 ≤ rem
  · refine ⟨by omega, fun hge => by omega, fun _ => ?_⟩
    have hhon : s.honest = [] := h.honest_eq_nil (by omega)
    rcases q with ⟨op, req⟩
    cases op with
    | registerHonest | registerCorrupt | deliverTTP =>
      supp_cases hm [challenger_registerHonest, challenger_registerCorrupt, challenger_deliverTTP,
        apply_ite ProbComp.eval]
      all_goals exact h.instances_eq_nil (by omega)
    | init role =>
      supp_cases hm [challenger_init, Challenger.findHonest, hhon, List.find?_nil]
      exact h.instances_eq_nil (by omega)
    | deliver =>
      supp_cases hm [challenger_deliver_of_getElem?_eq_none _ _ _ _ _ (hnone _)]
      exact h.instances_eq_nil (by omega)
  · exact ⟨by omega, fun hge => by omega, fun hge => by omega⟩

/-- Every adversary making at most `2` oracle queries induces identical distributions in
Experiment 0 and Experiment 1 for every protocol `P` and idealization `idl`, because at least `3`
queries (`.registerHonest`, `.init`, `.deliver`) are needed to finish any honest instance. -/
theorem eval_run_eq_of_isQueryBounded_two (P : Protocol) (idl : Idealization)
    (adversary : Adversary) (n : ℕ) (hq : (adversary n []).IsQueryBounded 2) :
    ProbComp.eval (P.run none adversary n) = ProbComp.eval (P.run (some idl) adversary n) := by
  rw [eval_protocol_run_eq_bind_runWith, eval_protocol_run_eq_bind_runWith]
  refine congrArg (PMF.bind _) (funext fun ttp => ?_)
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
  have hsim := hq.run_interpret_bind_comm_of_invariant
    (fun q s => ProbComp.eval (challenger P n none q s))
    (fun _ q s => ProbComp.eval (challenger P n (some idl) q s))
    (fun _ => PMF.pure ()) id TwoQueryInv
    (fun _ _ h => ⟨Nat.le_of_succ_le h.rem_le, fun h2 => h.honest_eq_nil (by omega),
      fun h1 => h.instances_eq_nil (by omega)⟩)
    (fun rem q s hs => by
      obtain ⟨heq, hpres⟩ := challenger_twoQueryInv_step P n idl rem q s hs
      refine ⟨?_, hpres⟩
      simp only [heq, PMF.map, PMF.pure_bind, Function.comp_def, id_eq])
    (s := { ttp }) ⟨le_rfl, fun _ => rfl, fun _ => rfl⟩
  have h1 := congrArg (PMF.map fun ((_, b, _) : Unit × Bool × Challenger) => b) hsim.1
  rw [PMF.map_bind, PMF.pure_bind] at h1
  simp only [PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp,
    Function.comp_def, id_eq] at h1
  exact h1

/-- Concrete `0`-advantage security against arbitrary `2`-query adversaries (`Game.WithinQueries`),
for every protocol `P` and idealization `idl`. -/
theorem idealSecureWithin_two_queries (P : Protocol) (idl : ℕ → Idealization) :
    P.IdealSecureWithin idl (fun n (_ : Unit) adv => Game.WithinQueries n 2 adv)
      (fun _ _ => 0) := by
  intro n _ adv hq
  dsimp only
  rw [Protocol.realExperiment, Protocol.idealExperiment,
    eval_run_eq_of_isQueryBounded_two P (idl n) adv n hq, Game.advantage_self]

/-! ### Shared `stripIdeal` equivalence, session-finishing security, and `keyLength n = 0` -/

section StripIdealEquivalence

private def stripIdeal (I : Instance) : Instance :=
  if I.phase = .finished then
    { I with key := [], classification := none, effectiveKey := none }
  else
    { I with classification := none, effectiveKey := none }

@[simp] private theorem stripIdeal_phase (I : Instance) : (AKE.stripIdeal I).phase = I.phase := by
  unfold AKE.stripIdeal
  split_ifs <;> rfl

private def Challenger.stripIdeal (s : Challenger) : Challenger :=
  { s with instances := s.instances.map AKE.stripIdeal }

@[simp] private theorem Challenger.stripIdeal_findHonest (s : Challenger) (u : List Bool) :
    s.stripIdeal.findHonest u = s.findHonest u :=
  rfl

@[simp] private theorem Challenger.stripIdeal_isHonest (s : Challenger) (u : List Bool) :
    s.stripIdeal.isHonest u = s.isHonest u :=
  rfl

@[simp] private theorem Challenger.stripIdeal_isRegistered (s : Challenger) (u : List Bool) :
    s.stripIdeal.isRegistered u = s.isRegistered u :=
  rfl

private def deliverStepInst (inst : Instance) (out : StepOutput) : Instance :=
  ⟨inst.user, inst.longTermKey, inst.role, out.state, out.phase, out.partner, out.key,
    inst.classification, inst.effectiveKey⟩

private def deliverNextState (s : Challenger) (i : ℕ) (msg : List Bool) (inst : Instance)
    (out : StepOutput) : Challenger :=
  ⟨s.ttp, s.honest, s.corrupt, s.instances.set i (deliverStepInst inst out),
    s.log ++ [.deliver i msg out.message out.phase]⟩

@[simp] private theorem deliverNextState_isRegistered (s : Challenger) (i : ℕ) (msg : List Bool)
    (inst : Instance) (out : StepOutput) (u : List Bool) :
    (deliverNextState s i msg inst out).isRegistered u = s.isRegistered u :=
  rfl

@[simp] private theorem deliverNextState_stripIdeal_finished (s : Challenger) (i : ℕ)
    (msg : List Bool) (inst : Instance) (st msgOut partner key : List Bool) :
    (deliverNextState s i msg inst ⟨st, msgOut, .finished, partner, key⟩).stripIdeal =
      ⟨s.ttp, s.honest, s.corrupt,
        (s.instances.map AKE.stripIdeal).set i
          ⟨inst.user, inst.longTermKey, inst.role, st, .finished, partner, [], none, none⟩,
        s.log ++ [.deliver i msg msgOut .finished]⟩ := by
  simp [deliverNextState, deliverStepInst, Challenger.stripIdeal, AKE.stripIdeal, List.map_set]

variable (P : Protocol)

private noncomputable def strippedChallenger (n : ℕ) (q : Op × List Bool)
    (s : Challenger) : ProbComp (List Bool × Challenger) :=
  match q with
  | (.deliver, req) =>
    let i := (undelimit req).length
    let msg := dropDelimited req
    match s.instances[i]? with
    | none => pure ([], s)
    | some inst =>
      if P.TooLong n msg then pure ([], s)
      else if inst.phase = .running then do
        let out ← P.step ⟨n, inst.user, inst.longTermKey, inst.role, inst.state, msg⟩
        let keyField := if out.phase = .finished then [] else out.key
        let stepInst : Instance :=
          ⟨inst.user, inst.longTermKey, inst.role, out.state, out.phase, out.partner,
            keyField, inst.classification, inst.effectiveKey⟩
        let s' : Challenger :=
          ⟨s.ttp, s.honest, s.corrupt, s.instances.set i stepInst,
            s.log ++ [.deliver i msg out.message out.phase]⟩
        if out.phase = .finished then
          pure (encDeliverReply ⟨out.message, .finished, out.partner, some out.key⟩, s')
        else
          pure (encDeliverReply ⟨out.message, out.phase, [], none⟩, s')
      else pure ([], s)
  | other => challenger P n none other s

private theorem stripIdeal_nonDeliver_step (n : ℕ) (ideal : Option Idealization)
    (op : Op) (hne : op ≠ .deliver) (req : List Bool) (s : Challenger) :
    (ProbComp.eval (challenger P n ideal (op, req) s)).map
        (fun (a, s') => (a, s'.stripIdeal)) =
      ProbComp.eval (strippedChallenger P n (op, req) s.stripIdeal) := by
  cases op with
  | registerHonest =>
    simp only [strippedChallenger]
    rw [challenger_registerHonest, challenger_registerHonest, s.stripIdeal_isRegistered]
    split_ifs <;> simp [Challenger.stripIdeal, ProbComp.eval_pure, PMF.map_comp, PMF.pure_map,
      Function.comp_def]
  | registerCorrupt =>
    simp only [strippedChallenger]
    rw [challenger_registerCorrupt, challenger_registerCorrupt, s.stripIdeal_isHonest]
    split_ifs <;> simp [Challenger.stripIdeal, ProbComp.eval_pure, PMF.map_comp, PMF.pure_map,
      Function.comp_def]
  | init role =>
    simp only [strippedChallenger]
    rw [challenger_init, challenger_init, s.stripIdeal_findHonest]
    cases s.findHonest req <;> simp [Challenger.stripIdeal, AKE.stripIdeal,
      ProbComp.eval_pure, PMF.pure_map]
  | deliverTTP =>
    simp only [strippedChallenger]
    rw [challenger_deliverTTP, challenger_deliverTTP]
    split_ifs <;> simp [Challenger.stripIdeal, ProbComp.eval_pure, PMF.map_comp, PMF.pure_map,
      Function.comp_def]
  | deliver => exact (hne rfl).elim

private theorem stripIdeal_deliver_step (n : ℕ) (ideal : Option Idealization)
    (s : Challenger) (req : List Bool)
    (hrunStep : ∀ inst, s.instances[(undelimit req).length]? = some inst →
      inst.phase = .running → ¬ P.TooLong n (dropDelimited req) →
      (ProbComp.eval (challenger P n ideal (.deliver, req) s)).map
          (fun (a, s') => (a, s'.stripIdeal)) =
        ProbComp.eval (strippedChallenger P n (.deliver, req) s.stripIdeal)) :
    (ProbComp.eval (challenger P n ideal (.deliver, req) s)).map
        (fun (a, s') => (a, s'.stripIdeal)) =
      ProbComp.eval (strippedChallenger P n (.deliver, req) s.stripIdeal) := by
  cases hget : s.instances[(undelimit req).length]? with
  | none =>
    have hget' : s.stripIdeal.instances[(undelimit req).length]? = none := by
      simp [Challenger.stripIdeal, hget]
    rw [challenger_deliver_of_getElem?_eq_none _ _ _ _ _ hget]
    simp [strippedChallenger, hget', ProbComp.eval_pure, PMF.pure_map]
  | some inst =>
    have hget' : s.stripIdeal.instances[(undelimit req).length]? = some (AKE.stripIdeal inst) :=
      by simp [Challenger.stripIdeal, hget]
    by_cases hlong : P.TooLong n (dropDelimited req)
    · rw [challenger_deliver_of_tooLong _ _ _ _ _ hlong]
      simp [strippedChallenger, hget', hlong, ProbComp.eval_pure, PMF.pure_map]
    · by_cases hrun : inst.phase = .running
      · exact hrunStep inst hget hrun hlong
      · rw [challenger_deliver_of_not_running _ _ _ _ _ inst hget hrun]
        simp [strippedChallenger, hget', hlong, hrun, ProbComp.eval_pure, PMF.pure_map]

private theorem eval_run_none_eq_stripped (n : ℕ) (adversary : Adversary) :
    ProbComp.eval (P.run none adversary n) =
      (ProbComp.eval (P.ttpInit n)).bind (fun ttp =>
        (ProbOracleComp.runWith (fun q s => ProbComp.eval (strippedChallenger P n q s))
          (adversary n []) { ttp }).map Prod.fst) := by
  rw [eval_protocol_run_eq_bind_runWith]
  refine eval_runWith_handler_eq _ _ rfl Challenger.stripIdeal (fun _ => rfl)
    (fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun q s _ => ?_)
    adversary
  rcases q with ⟨op, req⟩
  cases op with
  | deliver =>
    refine stripIdeal_deliver_step P n none s req fun inst hget hrun hlong => ?_
    have hget' : s.stripIdeal.instances[(undelimit req).length]? = some (AKE.stripIdeal inst) :=
      by simp [Challenger.stripIdeal, hget]
    have hstrip : AKE.stripIdeal inst =
        { inst with classification := none, effectiveKey := none } := by
      simp [AKE.stripIdeal, hrun]
    rw [challenger_deliver_of_running _ _ _ _ _ inst hget hrun hlong]
    simp only [strippedChallenger, hget', hlong, hstrip, hrun, ↓reduceIte]
    rw [ProbComp.eval_bind, ProbComp.eval_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun out => ?_)
    split_ifs with hfin <;> simp [hfin, Challenger.stripIdeal, AKE.stripIdeal,
      ProbComp.eval_pure, PMF.pure_map, List.map_set]
  | _ => exact stripIdeal_nonDeliver_step P n none _ (fun h => by cases h) req s

private theorem eval_run_stripIdeal_eq_none (n : ℕ) (idl : Idealization)
    (inv : Challenger → Prop) (hinv_init : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      inv { ttp })
    (hpres : ∀ q s, inv s → ∀ ans s',
      (ans, s') ∈ (ProbComp.eval (challenger P n (some idl) q s)).support → inv s')
    (hfin : ∀ s inst i msg, inv s → s.instances[i]? = some inst → inst.phase = .running →
      ¬ P.TooLong n msg →
      (ProbComp.eval (P.step ⟨n, inst.user, inst.longTermKey, inst.role, inst.state, msg⟩)).bind
        (fun out =>
          if out.phase = .finished then
            (ProbComp.eval (effectiveKey P n
              (idl.partner (deliverNextState s i msg inst out).log)
              (idl.exposed (deliverNextState s i msg inst out) i)
              (deliverStepInst inst out) (deliverNextState s i msg inst out))).bind fun esk =>
              PMF.pure (encDeliverReply ⟨out.message, .finished, out.partner, esk⟩,
                (deliverNextState s i msg inst out).stripIdeal)
          else
            PMF.pure (encDeliverReply ⟨out.message, out.phase, [], none⟩,
              (deliverNextState s i msg inst out).stripIdeal)) =
      (ProbComp.eval (P.step ⟨n, inst.user, inst.longTermKey, inst.role, inst.state, msg⟩)).bind
        (fun out =>
          if out.phase = .finished then
            PMF.pure (encDeliverReply ⟨out.message, .finished, out.partner, some out.key⟩,
              (deliverNextState s i msg inst out).stripIdeal)
          else
            PMF.pure (encDeliverReply ⟨out.message, out.phase, [], none⟩,
              (deliverNextState s i msg inst out).stripIdeal)))
    (adversary : Adversary) :
    ProbComp.eval (P.run (some idl) adversary n) = ProbComp.eval (P.run none adversary n) := by
  refine Eq.trans ?_ (eval_run_none_eq_stripped P n adversary).symm
  rw [eval_protocol_run_eq_bind_runWith]
  refine eval_runWith_handler_eq _ _ rfl Challenger.stripIdeal (fun _ => rfl)
    inv hinv_init hpres (fun q s hs => ?_) adversary
  rcases q with ⟨op, req⟩
  cases op with
  | deliver =>
    refine stripIdeal_deliver_step P n (some idl) s req fun inst hget hrun hlong => ?_
    have hget' : s.stripIdeal.instances[(undelimit req).length]? = some (AKE.stripIdeal inst) :=
      by simp [Challenger.stripIdeal, hget]
    have hstrip : AKE.stripIdeal inst =
        { inst with classification := none, effectiveKey := none } := by
      simp [AKE.stripIdeal, hrun]
    rw [challenger_deliver_of_running _ _ _ _ _ inst hget hrun hlong]
    simp only [strippedChallenger, hget', hlong, hstrip, hrun, ↓reduceIte]
    rw [ProbComp.eval_bind, ProbComp.eval_bind, PMF.map_bind]
    -- Reduce Experiment 1 and `strippedChallenger` to the shared `deliverNextState.stripIdeal`.
    refine (congrArg (PMF.bind _) (funext fun out => ?_)).trans
      ((hfin s inst (undelimit req).length (dropDelimited req) hs hget hrun hlong).trans
        (congrArg (PMF.bind _) (funext fun out => ?_)))
    · by_cases hfin_out : out.phase = .finished
      · simp [hfin_out, deliverNextState, deliverStepInst, Challenger.stripIdeal,
          AKE.stripIdeal, List.set_set, List.map_set, PMF.map, Function.comp_def]
      · simp [hfin_out, deliverNextState, deliverStepInst, Challenger.stripIdeal,
          AKE.stripIdeal, List.map_set]
    · by_cases hfin_out : out.phase = .finished <;>
        simp [hfin_out, deliverNextState, deliverStepInst, Challenger.stripIdeal,
          AKE.stripIdeal, List.map_set]
  | _ => exact stripIdeal_nonDeliver_step P n (some idl) _ (fun h => by cases h) req s

/-- If `P.step` never outputs `.finished` on admissible bounded inputs
(`Protocol.AdmissibleStepInput`), then `P` achieves exact `0` advantage for every idealization and
resource predicate `{Within}`, even if `P.step` finishes or leaks on `Protocol.TooLong` inputs. -/
theorem idealSecureWithin_zero_of_no_finished_admissible (idl : ℕ → Idealization)
    (hnofin : ∀ n input, P.AdmissibleStepInput n input →
      ∀ out ∈ (ProbComp.eval (P.step input)).support, out.phase ≠ .finished)
    {Resource : Type*} (Within : ℕ → Resource → Adversary → Prop) :
    P.IdealSecureWithin idl Within (fun _ _ => 0) := by
  intro n _ adv _
  have heq := eval_run_stripIdeal_eq_none P n (idl n)
    (Challenger.BoundedLengths P n) (fun ttp _ => Challenger.BoundedLengths.init P n ttp)
    (challenger_preserves_boundedLengths P n (some (idl n)))
    (fun s inst i msg hs hget _ hlong => by
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun out hout => ?_
      simp [hnofin n _ (hs.admissibleStepInput hget hlong) out hout]) adv
  dsimp only
  rw [Protocol.realExperiment, Protocol.idealExperiment, heq, Game.advantage_self]

/-- Degenerate self-partner protocol property: on every admissible input
(`Protocol.AdmissibleStepInput P n`), `P.step` either never finishes or samples a uniform
`P.keyLength n`-bit session key while naming `input.user` (itself) as partner rather than a
distinct registered peer. -/
@[expose] def Protocol.OutputsFreshUserKey (n : ℕ) : Prop :=
  ∀ input : StepInput, P.AdmissibleStepInput n input →
    (∀ out ∈ (ProbComp.eval (P.step input)).support, out.phase ≠ .finished) ∨
      ∃ st msg, ProbComp.eval (P.step input) =
        (BitString.uniformList (P.keyLength n)).map fun k => ⟨st, msg, .finished, input.user, k⟩

/-- Any self-partnered `OutputsFreshUserKey` protocol achieves `0` static advantage under the
constant `.fresh` partner function against arbitrary adversaries at parameter `n`. -/
theorem staticAdvantage_fresh_eq_zero_of_freshUserKey (n : ℕ)
    (hf : P.OutputsFreshUserKey n) (adversary : Adversary) :
    P.staticAdvantage (fun _ _ => .fresh) adversary n = 0 := by
  have heq := eval_run_stripIdeal_eq_none P n { partner := fun _ => .fresh }
    (Challenger.BoundedLengths P n) (fun ttp _ => Challenger.BoundedLengths.init P n ttp)
    (challenger_preserves_boundedLengths P n (some { partner := fun _ => .fresh }))
    (fun s inst i msg hs hget _ hlong => by
      rcases hf _ (hs.admissibleStepInput hget hlong) with hnofin | ⟨st, msgOut, hstep⟩
      · refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun out hout => ?_
        simp [hnofin out hout]
      · rw [hstep]
        have hreg : s.isRegistered inst.user = true :=
          hs.instance_isRegistered inst (List.mem_of_getElem? hget)
        simp [effectiveKey, deliverStepInst, hreg, BitString.eval_sampleList, PMF.bind_const,
          Function.comp_def])
    adversary
  rw [Protocol.staticAdvantage, heq, Game.advantage_self]

/-- Any self-partnered `OutputsFreshUserKey` protocol satisfies concrete `0`-error static security
under the constant `.fresh` partner function over arbitrary `{Within}`. -/
theorem staticallySecureWithin_zero_of_freshUserKey
    (hf : ∀ n, P.OutputsFreshUserKey n)
    {Resource : Type*} (Within : ℕ → Resource → Adversary → Prop) :
    P.StaticallySecureWithin (fun _ _ => .fresh) Within (fun _ _ => 0) :=
  fun n _ adv _ => (staticAdvantage_fresh_eq_zero_of_freshUserKey P n (hf n) adv).le

/-- When `P.keyLength n = 0` (singleton key space `{0, 1}⁰ = {[]}`) and every finishing step is
self-partnered (`out.partner = input.user`), `P.staticAdvantage (fun _ _ => .fresh) adversary n = 0`
for every `adversary`, handling arbitrary self-partner steps with `0`-bit keys beyond
constant-key protocols. -/
theorem staticAdvantage_fresh_eq_zero_of_keyLength_zero (n : ℕ)
    (hzero : P.keyLength n = 0)
    (hpartner : ∀ input : StepInput, P.AdmissibleStepInput n input →
      ∀ out ∈ (ProbComp.eval (P.step input)).support,
        out.phase = .finished → out.partner = input.user)
    (adversary : Adversary) :
    P.staticAdvantage (fun _ _ => .fresh) adversary n = 0 := by
  have heq := eval_run_stripIdeal_eq_none P n { partner := fun _ => .fresh }
    (Challenger.BoundedLengths P n) (fun ttp _ => Challenger.BoundedLengths.init P n ttp)
    (challenger_preserves_boundedLengths P n (some { partner := fun _ => .fresh }))
    (fun s inst i msg hs hget _ hlong => by
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun out hout => ?_
      by_cases hfin : out.phase = .finished
      · have hp := hpartner _ (hs.admissibleStepInput hget hlong) out hout hfin
        have hk : out.key = [] :=
          List.eq_nil_of_length_eq_zero ((P.key_length _ out hout hfin).trans hzero)
        have hreg : s.isRegistered out.partner = true := by
          rw [hp]
          exact hs.instance_isRegistered inst (List.mem_of_getElem? hget)
        rw [hfin, hk]
        simp [effectiveKey, deliverStepInst, hreg, hzero, PMF.map, Function.comp_def]
      · simp [hfin]) adversary
  rw [Protocol.staticAdvantage, heq, Game.advantage_self]

end StripIdealEquivalence

/-! ### Parametric `3`-query `IsOraclePPT` attacks and exact advantages -/

section SingleDeliverAdversary

variable (user msg : List Bool)

/-- Parametric `3`-query active AKE distinguisher: registers `user`, initializes instance `0` as
`.left`, delivers `msg`, truncates the reply to `prefixLen n` bits, and evaluates `pred n`. -/
@[expose] def singleDeliverAdv (prefixLen : ℕ → ℕ)
    (pred : ℕ → List Bool → Bool) : Adversary := fun n _ => do
  let _ ← List.take 0 <$> ProbOracleComp.query (.registerHonest, user)
  let _ ← List.take 0 <$> ProbOracleComp.query (.init .left, user)
  let reply ← List.take (prefixLen n) <$>
    ProbOracleComp.query (.deliver, encProd encBits encBits ([], msg))
  pure (pred n reply)

/-- Three-query distinguisher that registers `user`, initializes instance `0` as `.left`, delivers
`msg`, and tests whether the reply strictly extends the `error` (`none`) reply prefix for
`(msgOut, partner)`. -/
abbrev singleDeliverErrorAdv (partner msgOut : List Bool) : Adversary :=
  singleDeliverAdv user msg
    (fun _ => (encDeliverReply ⟨msgOut, .finished, partner, none⟩).length + 1)
    (fun _ r => r != encDeliverReply ⟨msgOut, .finished, partner, none⟩)

/-- Three-query distinguisher that registers `user`, initializes instance `0` as `.left`, delivers
`msg`, and tests whether the reply matches the encoded reply for `(msgOut, partner, some (k₀ n))`.
-/
abbrev singleDeliverPredictAdv (partner msgOut : List Bool) (k₀ : ℕ → List Bool) : Adversary :=
  singleDeliverAdv user msg
    (fun m => (encDeliverReply ⟨msgOut, .finished, partner, some (k₀ m)⟩).length + 1)
    (fun m r => r == encDeliverReply ⟨msgOut, .finished, partner, some (k₀ m)⟩)

/-- `singleDeliverAdv` makes at most `3` oracle queries (`Game.WithinQueries n 3`), matching the
sharp threshold above `idealSecureWithin_two_queries`. -/
theorem withinQueries_singleDeliverAdv (prefixLen : ℕ → ℕ)
    (pred : ℕ → List Bool → Bool) (n : ℕ) :
    Game.WithinQueries n 3 (singleDeliverAdv user msg prefixLen pred) := by
  unfold Game.WithinQueries singleDeliverAdv
  have q1 : (List.take 0 <$>
      (ProbOracleComp.query (.registerHonest, user) :
        WordOracleComp Op (List Bool))).IsQueryBounded 1 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  have q2 : (List.take 0 <$>
      (ProbOracleComp.query (.init .left, user) :
        WordOracleComp Op (List Bool))).IsQueryBounded 1 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  have q3 : (List.take (prefixLen n) <$>
      (ProbOracleComp.query (.deliver, encProd encBits encBits ([], msg)) :
        WordOracleComp Op (List Bool))).IsQueryBounded 1 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  exact q1.bind fun _ => q2.bind fun _ => q3.bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `singleDeliverAdv` is uniformly strict oracle-PPT whenever `prefixLen` and `pred` are
polynomial-time computable. -/
theorem isOraclePPT_singleDeliverAdv (prefixLen : ℕ → ℕ)
    (pred : ℕ → List Bool → Bool)
    (hpre : ComputableInPolyTime prefixLen encUnary encUnary)
    (hpred : ComputableInPolyTime (fun x : ℕ × List Bool => pred x.1 x.2)
      (encProd encUnary encBits) encBool) :
    IsOraclePPT encBool (singleDeliverAdv user msg prefixLen pred) := by
  realize_ppt [singleDeliverAdv]

end SingleDeliverAdversary

private def singleDeliverStepInst (user ltk : List Bool) (out : StepOutput) : Instance :=
  ⟨user, ltk, .left, out.state, out.phase, out.partner, out.key, none, none⟩

private def singleDeliverState (user msg : List Bool) (rh : TTPOutput) (out : StepOutput) :
    Challenger :=
  ⟨rh.ttp, [⟨user, rh.output⟩], [], [singleDeliverStepInst user rh.output out],
    [.init 0 .left, .deliver 0 msg out.message out.phase]⟩

private theorem eval_singleDeliverAdv (P : Protocol) {n : ℕ} (user msg : List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (prefixLen : ℕ → ℕ) (pred : ℕ → List Bool → Bool) (ideal : Option Idealization) :
    ProbComp.eval (P.run ideal (singleDeliverAdv user msg prefixLen pred) n) =
      (ProbComp.eval (P.ttpInit n)).bind fun ttp =>
        (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).bind fun rh =>
          (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).bind fun out =>
            if out.phase = .finished then
              match ideal with
              | none =>
                PMF.pure (pred n ((encDeliverReply ⟨out.message, .finished, out.partner,
                  some out.key⟩).take (prefixLen n)))
              | some idl =>
                (ProbComp.eval (effectiveKey P n
                  (idl.partner (singleDeliverState user msg rh out).log)
                  (idl.exposed (singleDeliverState user msg rh out) 0)
                  (singleDeliverStepInst user rh.output out)
                  (singleDeliverState user msg rh out))).bind fun esk =>
                  PMF.pure (pred n ((encDeliverReply ⟨out.message, .finished, out.partner,
                    esk⟩).take (prefixLen n)))
            else
              PMF.pure (pred n ((encDeliverReply ⟨out.message, out.phase, [],
                none⟩).take (prefixLen n))) := by
  unfold Protocol.run singleDeliverAdv
  simp only [interp_norm]
  dsimp only [StateT.run]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map,
    Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun ttp => ?_)
  -- Query 1: register honest user `user` in the fresh challenger state.
  have hreg0 : (⟨ttp, [], [], [], []⟩ : Challenger).isRegistered user = false := by
    simp [Challenger.isRegistered, Challenger.isHonest, Challenger.findHonest, Challenger.isCorrupt]
  rw [challenger_registerHonest]
  simp only [hreg0, huser, Bool.false_eq_true, or_self, ↓reduceIte]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, List.nil_append]
  refine congrArg (PMF.bind _) (funext fun rh => ?_)
  -- Query 2: initialize instance `0` in role `.left`.
  have hfind : (⟨rh.ttp, [⟨user, rh.output⟩], [], [], []⟩ : Challenger).findHonest user =
      some ⟨user, rh.output⟩ := by
    simp [Challenger.findHonest]
  rw [challenger_init]
  simp only [hfind, List.nil_append, List.length_nil, ProbComp.eval_pure, PMF.pure_bind]
  -- Query 3: deliver `msg` to running instance `0`.
  rw [challenger_deliver_of_running _ _ _ _ _
    ⟨user, rh.output, .left, [], .running, [], [], none, none⟩
    (by simp) rfl
    (by simpa [dropDelimited_encProd_encBits] using hmsg)]
  simp only [undelimit_encProd_encBits, dropDelimited_encProd_encBits, List.length_nil,
    ProbComp.eval_bind, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun out => ?_)
  split_ifs with hfin
  · cases ideal with
    | none => simp [ProbComp.eval_pure, PMF.pure_bind]
    | some idl => simp [singleDeliverState, singleDeliverStepInst, Function.comp_def]
  · simp [ProbComp.eval_pure, PMF.pure_bind]

private theorem take_some_bne_errPrefix (msgOut partner key : List Bool) :
    ((encDeliverReply ⟨msgOut, .finished, partner, some key⟩).take
      ((encDeliverReply ⟨msgOut, .finished, partner, none⟩).length + 1) !=
      encDeliverReply ⟨msgOut, .finished, partner, none⟩) = true := by
  simp only [bne_iff_ne, ne_eq, encDeliverReply_some]
  intro heq
  have hlen := congrArg List.length heq
  simp only [List.length_take, List.length_append, List.length_cons] at hlen
  omega

private theorem effectiveKey_singleDeliver_eq_pure_none (P : Protocol) (n : ℕ)
    (c : Classification) (user ltk st msgIn msgOut partner key ttp' : List Bool)
    (hc : c ≠ .fresh ∨ partner ≠ user) :
    ProbComp.eval (effectiveKey P n c false
      ⟨user, ltk, .left, st, .finished, partner, key, none, none⟩
      ⟨ttp', [⟨user, ltk⟩], [],
        [⟨user, ltk, .left, st, .finished, partner, key, none, none⟩],
        [.init 0 .left, .deliver 0 msgIn msgOut .finished]⟩) = PMF.pure none := by
  cases c with
  | vulnerable => simp [effectiveKey, Challenger.isCorrupt, ProbComp.eval_pure]
  | fresh =>
    have hne : partner ≠ user := hc.resolve_left (fun h => (h rfl).elim)
    have hbeq : (user == partner) = false := beq_false_of_ne hne.symm
    simp [effectiveKey, Challenger.isRegistered, Challenger.isHonest, Challenger.findHonest,
      Challenger.isCorrupt, hbeq, ProbComp.eval_pure]
  | connected peer =>
    cases peer <;> simp [effectiveKey, ProbComp.eval_pure]

private theorem idealAdvantage_singleDeliver_error_eq_one (P : Protocol) (n : ℕ)
    (idl : Idealization) (user partner msg msgOut : List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (hexp : ∀ s i, idl.exposed s i = false)
    (hcf : idl.partner [.init 0 .left, .deliver 0 msg msgOut .finished] ≠ .fresh ∨
      partner ≠ user)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner) :
    P.idealAdvantage (fun _ => idl) (singleDeliverErrorAdv user msg partner msgOut) n = 1 := by
  have h0 : ProbComp.eval (P.run none (singleDeliverErrorAdv user msg partner msgOut) n) =
      PMF.pure true := by
    rw [eval_singleDeliverAdv P user msg huser hmsg]
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun ttp htt =>
      Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun rh hrh =>
      Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun out hout => ?_
    obtain ⟨hfin, rfl, rfl⟩ := hstep ttp htt rh hrh out hout
    simp only [hfin, ↓reduceIte]
    exact congrArg PMF.pure (take_some_bne_errPrefix out.message out.partner out.key)
  have h1 : ProbComp.eval (P.run (some idl) (singleDeliverErrorAdv user msg partner msgOut) n) =
      PMF.pure false := by
    rw [eval_singleDeliverAdv P user msg huser hmsg]
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun ttp htt =>
      Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun rh hrh =>
      Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun out hout => ?_
    obtain ⟨hfin, hmsgOut, hpart⟩ := hstep ttp htt rh hrh out hout
    simp only [hfin, singleDeliverState, singleDeliverStepInst, hmsgOut, hpart, ↓reduceIte, hexp]
    rw [effectiveKey_singleDeliver_eq_pure_none P n _ user rh.output out.state msg msgOut partner
      out.key rh.ttp hcf]
    simp [List.take_of_length_le]
  rw [Protocol.idealAdvantage, h0, h1, Game.advantage_pure_of_ne Bool.false_ne_true.symm]

/-- Exact `= 1` distinguishing advantage achieved by `singleDeliverErrorAdv` whenever a bounded
`(user, msg)` execution always finishes with an unregistered partner (`partner ≠ user`) and reply
message `msgOut`. -/
theorem staticAdvantage_singleDeliver_unregistered_eq_one (P : Protocol) (n : ℕ)
    (pf : PartnerFunction) (user partner msg msgOut : List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg) (hne : partner ≠ user)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner) :
    P.staticAdvantage pf (singleDeliverErrorAdv user msg partner msgOut) n = 1 :=
  idealAdvantage_singleDeliver_error_eq_one P n { partner := pf n } user partner msg msgOut huser
    hmsg (fun _ _ => rfl) (Or.inr hne) hstep

/-- Any protocol satisfying `staticAdvantage_singleDeliver_unregistered_eq_one` at an admitted
`(n, r)` with `ε n r < 1` refutes `P.StaticallySecureWithin pf Within ε` over arbitrary
`{Within}`. -/
theorem not_staticallySecureWithin_of_unregisteredPartner (P : Protocol) (pf : PartnerFunction)
    {Resource : Type*} {Within : ℕ → Resource → Adversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource) (user partner msg msgOut : List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg) (hne : partner ≠ user)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner)
    (hw : Within n r (singleDeliverErrorAdv user msg partner msgOut)) (hlt : ε n r < 1) :
    ¬ P.StaticallySecureWithin pf Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r _ hw (by
    change ε n r < P.staticAdvantage pf _ n
    rw [staticAdvantage_singleDeliver_unregistered_eq_one P n pf user partner msg msgOut
      huser hmsg hne hstep]
    exact hlt)

/-- Asymptotic `¬ P.StaticallySecure` from an unregistered-partner witness occurring infinitely
often (`∃ᶠ n in Filter.atTop`). -/
theorem not_staticallySecure_of_unregisteredPartner (P : Protocol)
    (user partner msg msgOut : List Bool) (hne : partner ≠ user)
    (hbound : ∃ᶠ n in Filter.atTop, ¬ P.TooLong n user ∧ ¬ P.TooLong n msg ∧
      ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
        ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
        ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
          out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner) :
    ¬ P.StaticallySecure := by
  rintro ⟨pf, _, hsec⟩
  let adv := singleDeliverErrorAdv user msg partner msgOut
  have hppt : IsOraclePPT encBool adv := by
    realize_ppt [adv, singleDeliverErrorAdv, singleDeliverAdv]
  have hev := ((hsec adv hppt) 0).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0) < 1))
  obtain ⟨n, hlt, huser, hmsg, hstep⟩ := (hev.and_frequently hbound).exists
  simp only [pow_zero, one_mul] at hlt
  have hadv := staticAdvantage_singleDeliver_unregistered_eq_one P n pf user partner msg msgOut
    huser hmsg hne hstep
  exact not_lt_of_ge hadv.ge hlt

/-! ### Exact `1 - 2 ^ (-keyLength n)` predictable-key separations over arbitrary `{Within}` -/

private theorem eval_fresh_eq_inv_pow {m : ℕ} {msgOut partner k₀ : List Bool}
    (hk₀ : k₀.length = m) :
    ((BitString.uniformList m).bind fun k =>
      PMF.pure ((encDeliverReply ⟨msgOut, .finished, partner, some k⟩).take
        ((encDeliverReply ⟨msgOut, .finished, partner, some k₀⟩).length + 1) ==
        encDeliverReply ⟨msgOut, .finished, partner, some k₀⟩)) true =
      (2 ^ m : ENNReal)⁻¹ := by
  -- Reduce the reply comparison on `m`-bit keys to the indicator `decide (k = k₀)`.
  have hmap : ((BitString.uniformList m).bind fun k =>
      PMF.pure ((encDeliverReply ⟨msgOut, .finished, partner, some k⟩).take
        ((encDeliverReply ⟨msgOut, .finished, partner, some k₀⟩).length + 1) ==
        encDeliverReply ⟨msgOut, .finished, partner, some k₀⟩)) =
      (BitString.uniformList m).map fun k => decide (k = k₀) := by
    rw [← PMF.bind_pure_comp (f := fun k => decide (k = k₀))]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    have hkLen : k.length = m := BitString.length_of_mem_support_uniformList hk
    have hle : (encDeliverReply ⟨msgOut, .finished, partner, some k⟩).length ≤
        (encDeliverReply ⟨msgOut, .finished, partner, some k₀⟩).length + 1 := by
      simp only [encDeliverReply_some, List.length_append, List.length_cons, hkLen, hk₀]
      omega
    rw [List.take_of_length_le hle]
    by_cases hkeq : k = k₀
    · subst hkeq
      simp
    · have hneq : encDeliverReply ⟨msgOut, .finished, partner, some k⟩ ≠
          encDeliverReply ⟨msgOut, .finished, partner, some k₀⟩ := by
        intro h
        have hi := encDeliverReply.injective h
        injection hi with _ _ _ ho
        exact hkeq (Option.some.inj ho)
      rw [beq_false_of_ne hneq]
      simp [hkeq]
  rw [hmap, Cslib.Probability.PMF.map_decide_eq_apply_true]
  simpa [hk₀] using Cslib.Complexity.Ensemble.uniform_apply k₀

private theorem predict_step_key_length (P : Protocol) (n : ℕ)
    (user msg msgOut partner k₀ : List Bool)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner ∧ out.key = k₀) :
    k₀.length = P.keyLength n := by
  obtain ⟨ttp, htt⟩ := PMF.support_nonempty (ProbComp.eval (P.ttpInit n))
  obtain ⟨rh, hrh⟩ := PMF.support_nonempty (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩))
  obtain ⟨out, hout⟩ :=
    PMF.support_nonempty (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩))
  obtain ⟨hfin, _, _, rfl⟩ := hstep ttp htt rh hrh out hout
  exact P.key_length ⟨n, user, rh.output, .left, [], msg⟩ out hout hfin

private theorem take_err_bne_some {msgOut partner k₀ : List Bool} :
    ((encDeliverReply ⟨msgOut, .finished, partner, none⟩).take
      ((encDeliverReply ⟨msgOut, .finished, partner, some k₀⟩).length + 1) ==
      encDeliverReply ⟨msgOut, .finished, partner, some k₀⟩) = false := by
  have hle : (encDeliverReply ⟨msgOut, .finished, partner, none⟩).length ≤
      (encDeliverReply ⟨msgOut, .finished, partner, some k₀⟩).length + 1 := by
    simp only [encDeliverReply_some, List.length_append, List.length_cons]
    omega
  rw [List.take_of_length_le hle, beq_eq_false_iff_ne]
  intro h
  injection encDeliverReply.injective h with _ _ _ ho
  cases ho

section PredictableKeyAttacks

variable (P : Protocol) (n : ℕ)

private theorem eval_predictable_ideal_fresh (pf : PartnerFunction)
    (user msg msgOut k₀ : List Bool) (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = user ∧ out.key = k₀)
    (hfresh : pf n [.init 0 .left, .deliver 0 msg msgOut .finished] = .fresh) :
    ProbComp.eval
        (P.run (some { partner := pf n })
          (singleDeliverPredictAdv user msg user msgOut (fun _ => k₀)) n) =
      (BitString.uniformList (P.keyLength n)).bind fun k =>
        PMF.pure ((encDeliverReply ⟨msgOut, .finished, user, some k⟩).take
          ((encDeliverReply ⟨msgOut, .finished, user, some k₀⟩).length + 1) ==
          encDeliverReply ⟨msgOut, .finished, user, some k₀⟩) := by
  rw [eval_singleDeliverAdv P user msg huser hmsg]
  let target : PMF Bool := (BitString.uniformList (P.keyLength n)).bind fun k =>
    PMF.pure ((encDeliverReply ⟨msgOut, .finished, user, some k⟩).take
      ((encDeliverReply ⟨msgOut, .finished, user, some k₀⟩).length + 1) ==
      encDeliverReply ⟨msgOut, .finished, user, some k₀⟩)
  -- Collapse the three nested binds once every supported step returns the constant `target` law.
  calc _
      = (ProbComp.eval (P.ttpInit n)).bind fun _ => target := by
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => target) fun ttp htt => ?_
        calc _
            = (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).bind fun _ => target := by
              refine Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => target)
                fun rh hrh => ?_
              calc _
                  = (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).bind
                      fun _ => target := by
                    refine Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => target)
                      fun out hout => ?_
                    obtain ⟨hfin, hmsgOut, hpart, _⟩ := hstep ttp htt rh hrh out hout
                    simp [hfin, singleDeliverState, singleDeliverStepInst, hmsgOut, hpart, hfresh,
                      target, effectiveKey, Challenger.isRegistered, Challenger.isHonest,
                      Challenger.findHonest, BitString.eval_sampleList, PMF.bind_map,
                      Function.comp_def]
                _ = target := by simp [PMF.bind_const]
          _ = target := by simp [PMF.bind_const]
    _ = target := by simp [PMF.bind_const]

private theorem eval_predictable_ideal_other (pf : PartnerFunction)
    (user partner msg msgOut k₀ : List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner ∧ out.key = k₀)
    (hne : pf n [.init 0 .left, .deliver 0 msg msgOut .finished] ≠ .fresh ∨ partner ≠ user) :
    ProbComp.eval
        (P.run (some { partner := pf n })
          (singleDeliverPredictAdv user msg partner msgOut (fun _ => k₀)) n) =
      PMF.pure false := by
  rw [eval_singleDeliverAdv P user msg huser hmsg]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun ttp htt =>
    Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun rh hrh =>
    Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun out hout => ?_
  obtain ⟨hfin, hmsgOut, hpart, _⟩ := hstep ttp htt rh hrh out hout
  simp only [hfin, singleDeliverState, singleDeliverStepInst, hmsgOut, hpart, ↓reduceIte]
  rw [effectiveKey_singleDeliver_eq_pure_none P n _ user rh.output out.state msg msgOut partner
    out.key rh.ttp hne, PMF.pure_bind]
  exact congrArg PMF.pure take_err_bne_some

private theorem eval_predictable_real
    (user partner msg msgOut k₀ : List Bool) (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner ∧ out.key = k₀) :
    ProbComp.eval
        (P.run none (singleDeliverPredictAdv user msg partner msgOut (fun _ => k₀)) n) =
      PMF.pure true := by
  rw [eval_singleDeliverAdv P user msg huser hmsg]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun ttp htt =>
    Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun rh hrh =>
    Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun out hout => ?_
  obtain ⟨hfin, rfl, rfl, rfl⟩ := hstep ttp htt rh hrh out hout
  simp [hfin, List.take_of_length_le]

/-- Exact distinguishing advantage `1 - (2 ^ (P.keyLength n) : ℝ≥0)⁻¹` (`0` at `keyLength n = 0`,
`1/2` at `1`, `3/4` at `2`, ...) when a protocol outputs a predictable key `k₀` for partner `user`
and `pf` classifies the run as `.fresh`. -/
theorem staticAdvantage_singleDeliver_predictableKey_fresh_eq
    (pf : PartnerFunction) (user msg msgOut k₀ : List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = user ∧ out.key = k₀)
    (hfresh : pf n [.init 0 .left, .deliver 0 msg msgOut .finished] = .fresh) :
    P.staticAdvantage pf (singleDeliverPredictAdv user msg user msgOut (fun _ => k₀)) n =
      1 - (2 ^ (P.keyLength n) : ℝ≥0)⁻¹ := by
  have hk₀ : k₀.length = P.keyLength n :=
    predict_step_key_length P n user msg msgOut user k₀ hstep
  have h0 := eval_predictable_real P n user user msg msgOut k₀ huser hmsg hstep
  have h1 := eval_predictable_ideal_fresh P n pf user msg msgOut k₀ huser hmsg hstep hfresh
  rw [Protocol.staticAdvantage, h0, h1, Game.advantage_pure_true_left, Game.failProbability_eq,
    (Game.succProbability_eq_iff_apply_true_eq (c := (2 ^ P.keyLength n : ℝ≥0)⁻¹)).mpr (by
      simpa only [ENNReal.coe_inv (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow,
        ENNReal.coe_ofNat] using eval_fresh_eq_inv_pow hk₀)]

/-- Across every partner function `pf`, a predictable-key session step on `(user, msg)` admits
a `3`-query distinguisher achieving advantage at least `1 - (2 ^ (P.keyLength n) : ℝ≥0)⁻¹` (exact
`1` unless `partner = user` and `pf` classifies `.fresh`). -/
theorem staticAdvantage_singleDeliver_predictableKey_ge
    (pf : PartnerFunction) (user partner msg msgOut k₀ : List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner ∧ out.key = k₀) :
    1 - (2 ^ (P.keyLength n) : ℝ≥0)⁻¹ ≤
      P.staticAdvantage pf (singleDeliverPredictAdv user msg partner msgOut (fun _ => k₀)) n := by
  by_cases hfp : pf n [.init 0 .left, .deliver 0 msg msgOut .finished] = .fresh ∧ partner = user
  · obtain ⟨hf, hp⟩ := hfp
    subst hp
    exact (staticAdvantage_singleDeliver_predictableKey_fresh_eq P n pf partner msg msgOut k₀
      huser hmsg hstep hf).ge
  · have hne : pf n [.init 0 .left, .deliver 0 msg msgOut .finished] ≠ .fresh ∨ partner ≠ user :=
      not_and_or.mp hfp
    have h0 := eval_predictable_real P n user partner msg msgOut k₀ huser hmsg hstep
    have h1 := eval_predictable_ideal_other P n pf user partner msg msgOut k₀ huser hmsg hstep hne
    rw [Protocol.staticAdvantage, h0, h1, Game.advantage_pure_of_ne Bool.false_ne_true.symm]
    exact tsub_le_self

end PredictableKeyAttacks

/-- Any predictable-key execution witness at `(n, r)` with
`ε n r < 1 - (2 ^ (P.keyLength n) : ℝ≥0)⁻¹` refutes `P.StaticallySecureWithin pf Within ε` over
arbitrary `{Within}`. -/
theorem not_staticallySecureWithin_of_predictableKey (P : Protocol) (pf : PartnerFunction)
    {Resource : Type*} {Within : ℕ → Resource → Adversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource) (user partner msg msgOut : List Bool) (k₀ : ℕ → List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner ∧ out.key = k₀ n)
    (hw : Within n r (singleDeliverPredictAdv user msg partner msgOut k₀))
    (hlt : ε n r < 1 - (2 ^ (P.keyLength n) : ℝ≥0)⁻¹) :
    ¬ P.StaticallySecureWithin pf Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r _ hw (by
    change ε n r < P.staticAdvantage pf _ n
    exact lt_of_lt_of_le hlt (staticAdvantage_singleDeliver_predictableKey_ge P n pf user partner
      msg msgOut (k₀ n) huser hmsg hstep))

/-- Asymptotic `¬ P.StaticallySecure` from a polynomial-time predictable key family `k₀` with
`1 ≤ P.keyLength n` holding infinitely often (`∃ᶠ n in Filter.atTop`), yielding advantage
`≥ 1 / 2` across all `pf`. -/
theorem not_staticallySecure_of_predictableKey (P : Protocol)
    (user partner msg msgOut : List Bool) (k₀ : ℕ → List Bool)
    (hk₀_ppt : ComputableInPolyTime k₀ encUnary encBits)
    (hbound : ∃ᶠ n in Filter.atTop, 1 ≤ P.keyLength n ∧ ¬ P.TooLong n user ∧ ¬ P.TooLong n msg ∧
      ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
        ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
        ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
          out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner ∧ out.key = k₀ n) :
    ¬ P.StaticallySecure := by
  rintro ⟨pf, _, hsec⟩
  let adv := singleDeliverPredictAdv user msg partner msgOut k₀
  have hppt : IsOraclePPT encBool adv := by
    realize_ppt [adv, singleDeliverPredictAdv, singleDeliverAdv]
  have hev := ((hsec adv hppt) 0).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 2))
  obtain ⟨n, hlt, hn, huser, hmsg, hstep⟩ := (hev.and_frequently hbound).exists
  simp only [pow_zero, one_mul] at hlt
  have hge := staticAdvantage_singleDeliver_predictableKey_ge P n pf user partner msg msgOut (k₀ n)
    huser hmsg hstep
  have hpow : (2 : ℝ≥0) ≤ 2 ^ P.keyLength n := by
    calc (2 : ℝ≥0) = 2 ^ 1 := by simp
      _ ≤ 2 ^ P.keyLength n := pow_le_pow_right₀ (by norm_num) hn
  have hinv : (2 ^ P.keyLength n : ℝ≥0)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hpow
  have hhalf_eq : (1 / 2 : ℝ≥0) = 1 - 2⁻¹ := by
    apply NNReal.eq
    rw [NNReal.coe_sub (by norm_num)]
    norm_num
  have hhalf : (1 / 2 : ℝ≥0) ≤ 1 - (2 ^ P.keyLength n : ℝ≥0)⁻¹ :=
    hhalf_eq.le.trans (tsub_le_tsub_left hinv 1)
  exact not_lt_of_ge (hhalf.trans hge) hlt

/-! ### Exact `1` vs `0` separation for `Idealization.exposed` -/

/-- When `idl` marks every session `.vulnerable` AND `exposed := fun _ _ => true`, Experiment 1
reconstructs `some stepInst.key` for every finished step, giving `0` advantage for EVERY protocol
`P`, every `{Within}`, and every adversary. -/
theorem idealSecureWithin_vulnerable_exposed (P : Protocol)
    {Resource : Type*} (Within : ℕ → Resource → Adversary → Prop) :
    P.IdealSecureWithin (fun _ => { partner := fun _ => .vulnerable, exposed := fun _ _ => true })
      Within (fun _ _ => 0) := by
  intro n _ adv _
  dsimp only
  have heq := eval_run_stripIdeal_eq_none P n
    { partner := fun _ => .vulnerable, exposed := fun _ _ => true }
    (fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun s inst i msg _ _ _ _ => by
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun out _ => ?_
      by_cases hfin : out.phase = .finished
      · simp [hfin, effectiveKey, deliverStepInst, ProbComp.eval_pure, PMF.pure_bind]
      · simp [hfin]) adv
  rw [Protocol.realExperiment, Protocol.idealExperiment, heq, Game.advantage_self]

/-- Contrast to `idealSecureWithin_vulnerable_exposed`: keeping `exposed = false` under
`.vulnerable` yields exact advantage `1` on any finishing step `(user, msg)` where the honest
instance finishes uncorrupted. -/
theorem idealAdvantage_vulnerable_unexposed_eq_one (P : Protocol) (n : ℕ)
    (user partner msg msgOut : List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner) :
    P.idealAdvantage (fun _ => { partner := fun _ => .vulnerable, exposed := fun _ _ => false })
      (singleDeliverErrorAdv user msg partner msgOut) n = 1 :=
  idealAdvantage_singleDeliver_error_eq_one P n
    { partner := fun _ => .vulnerable, exposed := fun _ _ => false }
    user partner msg msgOut huser hmsg (fun _ _ => rfl) (Or.inl (by simp)) hstep

end Cslib.Crypto.AKE
