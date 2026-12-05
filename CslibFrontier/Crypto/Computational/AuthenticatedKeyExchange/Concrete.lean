/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.AuthenticatedKeyExchange.Static
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PPT

/-!
# Concrete security bounds and separations for authenticated key exchange

Packages `Cslib.Crypto.AKE` (`Protocol.run`, `Protocol.staticAdvantage`,
`Protocol.StaticallySecure`) into `Game.IndistinguishableWithin` bounds, concrete-to-asymptotic
bridges, guard-isolation and query-threshold theorems, and parametric `3`-query `IsOraclePPT`
bounded-message word model ([BonehShoup2023], §21.9, pp. 885–888; remaining a milestone toward
Definition 21.1 since §18.1.1 round bounds and unguarded security remain open, #5670):

* **Concrete predicates and asymptotic bridges:** `Protocol.idealAdvantage`,
  `Protocol.IdealSecureWithin`, `Protocol.StaticallySecureWithin`, and zero-loss recovery of
  `Protocol.StaticallySecureWith` / `Protocol.StaticallySecure` from arbitrary `{Within}`,
  `Game.WithinQueries`, `Game.WithinOracleTime`, and `Game.WithinTimeAndQueries`.
* **Guard isolation (`Protocol.TooLong`):** `challenger_preserves_boundedLengths` proves that
  `Protocol.run` only queries protocol algorithms on `Protocol.AdmissibleStepInput` inputs, so
  concrete security transfers across arbitrary changes on `TooLong` words
  (`eval_run_eq_of_step_eq_admissible`), and `tooLongLeakProtocol` gets `0` advantage behind
  the guard despite leaking on `TooLong` inputs.
* **Sharp `q ≤ 2` vs `q = 3` query threshold:** `idealSecureWithin_two_queries` proves exact
  `0` advantage for every protocol, idealization, and `2`-query adversary (`WithinQueries`),
  contrasted with `3`-query `IsOraclePPT` attacks achieving exact `1` and `1 - 2 ^ (-m)`.
* **Session-finishing security and singleton key spaces:**
  `idealAdvantage_fresh_eq_zero_of_freshUserKey` gives `0` advantage over arbitrary `{Within}` for
  `Protocol.OutputsFreshUserKey` protocols (yielding a session-finishing witness
  `freshSelfProtocol.StaticallySecure`), and `staticAdvantage_fresh_eq_zero_of_keyLength_zero`
  extends P2 to arbitrary registered-partner steps at `keyLength n = 0`.
* **Parametric `3`-query attacks and `Idealization.exposed` separation:** `singleDeliverAdv`
  yields exact `= 1` unregistered-partner refutations, exact
  `= 1 - (2 ^ (P.keyLength n) : ℝ≥0)⁻¹` predictable-key breaks, and an exact `1` vs `0`
  separation for `Idealization.exposed`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 21.9, Definition 21.1, pp. 885–888.
-/

public section

namespace Cslib.Crypto.AKE

open Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped ENNReal NNReal

private theorem not_negligible_const_one : ¬ Negligible (fun _ : ℕ => (1 : ℝ≥0)) :=
  not_negligible_const one_ne_zero

/-! ### Concrete advantage and resource-indexed security predicates -/

/-- Distinguishing advantage between Experiment 0 (`ideal = none`) and Experiment 1
(`ideal = some (idl n)`) for an arbitrary idealization schedule `idl`. -/
@[expose] noncomputable def Protocol.idealAdvantage (P : Protocol) (idl : ℕ → Idealization)
    (adversary : Adversary) (n : ℕ) : ℝ≥0 :=
  Game.advantage (ProbComp.eval (P.run none adversary n))
    (ProbComp.eval (P.run (some (idl n)) adversary n))

/-- `Protocol.idealAdvantage` at `{ partner := pf n }` reduces definitionally to
`Protocol.staticAdvantage`. -/
@[simp] theorem Protocol.idealAdvantage_partner_eq_staticAdvantage (P : Protocol)
    (pf : PartnerFunction) (adversary : Adversary) (n : ℕ) :
    P.idealAdvantage (fun k => { partner := pf k }) adversary n =
      P.staticAdvantage pf adversary n :=
  rfl

/-- Real-world experiment distribution of AKE protocol `P` (evaluated at `n`). -/
noncomputable abbrev Protocol.realExperiment (P : Protocol) (adversary : Adversary) (n : ℕ) :
    Game :=
  ProbComp.eval (P.run none adversary n)

/-- Ideal-world experiment distribution of AKE protocol `P` under schedule `idl` at `n`. -/
noncomputable abbrev Protocol.idealExperiment (P : Protocol) (idl : ℕ → Idealization)
    (adversary : Adversary) (n : ℕ) : Game :=
  ProbComp.eval (P.run (some (idl n)) adversary n)

/-- Concrete `(Within, ε)` security of `P` against idealization schedule `idl`. -/
abbrev Protocol.IdealSecureWithin (P : Protocol) (idl : ℕ → Idealization)
    {Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (ε : ℕ → Resource → ℝ≥0) : Prop :=
  Game.IndistinguishableWithin P.realExperiment (P.idealExperiment idl) Within ε

/-- Concrete `(Within, ε)` static security of `P` with respect to partner function `pf` (leaving
`Idealization.exposed` at its default `false`). -/
abbrev Protocol.StaticallySecureWithin (P : Protocol) (pf : PartnerFunction)
    {Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (ε : ℕ → Resource → ℝ≥0) : Prop :=
  Game.IndistinguishableWithin P.realExperiment
    (P.idealExperiment fun k => { partner := pf k }) Within ε

/-- Relaxing the error bound preserves `Protocol.IdealSecureWithin`. -/
theorem Protocol.IdealSecureWithin.mono {P : Protocol} {idl : ℕ → Idealization}
    {Resource : Type*} {Within : ℕ → Resource → Adversary → Prop} {ε₁ ε₂ : ℕ → Resource → ℝ≥0}
    (h : Game.IndistinguishableWithin P.realExperiment (P.idealExperiment idl) Within ε₁)
    (hle : ∀ n r, ε₁ n r ≤ ε₂ n r) :
    P.IdealSecureWithin idl Within ε₂ :=
  Game.IndistinguishableWithin.mono h hle

/-- Contravariantly refines the resource predicate of `Protocol.IdealSecureWithin`. -/
theorem Protocol.IdealSecureWithin.of_within {P : Protocol} {idl : ℕ → Idealization}
    {SourceResource TargetResource : Type*}
    {SourceWithin : ℕ → SourceResource → Adversary → Prop}
    {TargetWithin : ℕ → TargetResource → Adversary → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (h : Game.IndistinguishableWithin P.realExperiment (P.idealExperiment idl) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hsub : ∀ n r adversary, TargetWithin n r adversary → SourceWithin n (mapRes n r) adversary) :
    P.IdealSecureWithin idl TargetWithin (fun n r => ε n (mapRes n r)) :=
  Game.IndistinguishableWithin.of_within h mapRes hsub

/-- Relaxing the error bound preserves `Protocol.StaticallySecureWithin`. -/
theorem Protocol.StaticallySecureWithin.mono {P : Protocol} {pf : PartnerFunction}
    {Resource : Type*} {Within : ℕ → Resource → Adversary → Prop} {ε₁ ε₂ : ℕ → Resource → ℝ≥0}
    (h : Game.IndistinguishableWithin P.realExperiment
      (P.idealExperiment fun k => { partner := pf k }) Within ε₁)
    (hle : ∀ n r, ε₁ n r ≤ ε₂ n r) :
    P.StaticallySecureWithin pf Within ε₂ :=
  Game.IndistinguishableWithin.mono h hle

/-- Contravariantly refines the resource predicate of `Protocol.StaticallySecureWithin`. -/
theorem Protocol.StaticallySecureWithin.of_within {P : Protocol} {pf : PartnerFunction}
    {SourceResource TargetResource : Type*}
    {SourceWithin : ℕ → SourceResource → Adversary → Prop}
    {TargetWithin : ℕ → TargetResource → Adversary → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (h : Game.IndistinguishableWithin P.realExperiment
      (P.idealExperiment fun k => { partner := pf k }) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hsub : ∀ n r adversary, TargetWithin n r adversary → SourceWithin n (mapRes n r) adversary) :
    P.StaticallySecureWithin pf TargetWithin (fun n r => ε n (mapRes n r)) :=
  Game.IndistinguishableWithin.of_within h mapRes hsub

/-! ### Concrete-to-asymptotic recovery (`StaticallySecureWith` and `StaticallySecure`) -/

/-- General concrete-to-asymptotic recovery of `Protocol.StaticallySecureWith pf` over arbitrary
resource predicates `{Within}`. -/
theorem Protocol.staticallySecureWith_of_indistinguishableWithin {P : Protocol}
    {pf : PartnerFunction} {Resource : Type*}
    {Within : ℕ → Resource → Adversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (PolyResource : (ℕ → Resource) → Prop)
    (h : Game.IndistinguishableWithin P.realExperiment
      (P.idealExperiment fun k => { partner := pf k }) Within ε)
    (hsched : ∀ adversary, IsOraclePPT encBool adversary →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) adversary)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    P.StaticallySecureWith pf :=
  Game.IndistinguishableWithin.indistinguishable PolyResource h hsched hneg

/-- Query-bounded concrete security recovers `Protocol.StaticallySecureWith pf`. -/
theorem Protocol.staticallySecureWith_of_queryBounded {P : Protocol} {pf : PartnerFunction}
    {ε : ℕ → ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin P.realExperiment
      (P.idealExperiment fun k => { partner := pf k }) Game.WithinQueries ε)
    (hneg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => ε n (Q n))) :
    P.StaticallySecureWith pf :=
  Game.Indistinguishable.of_queryBounded ε h hneg

/-- Concrete halting-step security (`Game.WithinOracleTime encBool`) recovers
`Protocol.StaticallySecureWith pf`. -/
theorem Protocol.staticallySecureWith_of_oracleTimeBounded {P : Protocol} {pf : PartnerFunction}
    {ε : ℕ → ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin P.realExperiment
      (P.idealExperiment fun k => { partner := pf k }) (Game.WithinOracleTime encBool) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n (T n))) :
    P.StaticallySecureWith pf := by
  refine P.staticallySecureWith_of_indistinguishableWithin PolynomiallyBounded h
    (fun adversary hadv => ?_) hneg
  obtain ⟨T₀, _, hT₀, _, hcomp, _⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTimeAndQueries.mp hadv
  obtain ⟨ct, dt, hlet⟩ := hT₀.exists_le
  let T : ℕ → ℕ := fun n => ct * (n + 1) ^ dt
  have hT : PolynomiallyBounded T :=
    (PolynomiallyBounded.const ct).mul ((PolynomiallyBounded.id.add (.const 1)).pow dt)
  refine ⟨T, hT, fun n => Game.withinOracleTime_iff.mpr ⟨T₀, ?_, hcomp⟩⟩
  simpa [T] using hlet (n, 0)

/-- Joint `(t, q)` concrete security (`Game.WithinTimeAndQueries encBool`) recovers
`Protocol.StaticallySecureWith pf`. -/
theorem Protocol.staticallySecureWith_of_timeAndQueryBounded {P : Protocol} {pf : PartnerFunction}
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin P.realExperiment
      (P.idealExperiment fun k => { partner := pf k }) (Game.WithinTimeAndQueries encBool) ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n))) :
    P.StaticallySecureWith pf :=
  Game.Indistinguishable.of_timeAndQueryBounded ε h hneg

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
  ⟨pf, hpf, P.staticallySecureWith_of_queryBounded h hneg⟩

/-- Joint `(t, q)` concrete security with a polynomial-time partner function recovers
`Protocol.StaticallySecure`. -/
theorem Protocol.staticallySecure_of_timeAndQueryBounded {P : Protocol} (pf : PartnerFunction)
    (hpf : ComputableInPolyTime (fun input : ℕ × List LogEntry => pf input.1 input.2)
      (encProd encUnary encLog) encClassification)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin P.realExperiment
      (P.idealExperiment fun k => { partner := pf k }) (Game.WithinTimeAndQueries encBool) ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n))) :
    P.StaticallySecure :=
  ⟨pf, hpf, P.staticallySecureWith_of_timeAndQueryBounded h hneg⟩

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
    {ideal₁ ideal₂ : Option Idealization} {n : ℕ} (htp : ProbComp.eval (P₁.ttpInit n) =
      ProbComp.eval (P₂.ttpInit n)) (represent : Challenger → Challenger)
    (hrep_init : ∀ ttp : List Bool, represent { ttp } = { ttp })
    (invariant : Challenger → Prop)
    (hinv_init : ∀ ttp ∈ (ProbComp.eval (P₁.ttpInit n)).support, invariant { ttp })
    (hpreserve : ∀ q s, invariant s → ∀ ans s',
      (ans, s') ∈ (ProbComp.eval (challenger P₁ n ideal₁ q s)).support → invariant s')
    (hstep : ∀ q s, invariant s →
      (ProbComp.eval (challenger P₁ n ideal₁ q s)).map (fun (a, s') => (a, represent s')) =
        ProbComp.eval (challenger P₂ n ideal₂ q (represent s)))
    (adversary : Adversary) :
    ProbComp.eval (P₁.run ideal₁ adversary n) = ProbComp.eval (P₂.run ideal₂ adversary n) := by
  rw [eval_protocol_run_eq_bind_runWith, eval_protocol_run_eq_bind_runWith]
  exact eval_runWith_handler_eq _ _ htp represent hrep_init invariant hinv_init hpreserve hstep
    adversary

/-! ### Bounded-input invariant and `Protocol.TooLong` guard isolation -/

/-- A `StepInput` whose parameter matches `n` and whose identities, long-term key, instance state,
and incoming message satisfy `P.sizeBound n`. Every `P.step` call performed by `challenger` lies
within `AdmissibleStepInput`. -/
@[expose] def Protocol.AdmissibleStepInput (P : Protocol) (n : ℕ) (input : StepInput) : Prop :=
  input.parameter = n ∧ ¬ P.TooLong n input.user ∧
    input.longTermKey.length ≤ P.sizeBound n ∧
    input.state.length ≤ P.sizeBound n ∧ ¬ P.TooLong n input.message

/-- Reachability invariant maintained by `challenger P n ideal`: every honest user record and every
created instance carries identities, long-term keys, and local state within `P.sizeBound n`, and
every instance belongs to a registered user. -/
@[expose] def Challenger.BoundedLengths (P : Protocol) (n : ℕ) (s : Challenger) : Prop :=
  (∀ u ∈ s.honest, ¬ P.TooLong n u.id ∧ u.longTermKey.length ≤ P.sizeBound n) ∧
    (∀ inst ∈ s.instances, ¬ P.TooLong n inst.user ∧
      inst.longTermKey.length ≤ P.sizeBound n ∧ inst.state.length ≤ P.sizeBound n ∧
      s.isRegistered inst.user = true)

private theorem isRegistered_of_findHonest {s : Challenger} {user : List Bool} {u : HonestUser}
    (h : s.findHonest user = some u) : s.isRegistered user = true := by
  simp [Challenger.isRegistered, Challenger.isHonest, h]

private theorem isRegistered_mono_honest_append (s : Challenger) (x y : List Bool) (u : HonestUser)
    (h : s.isRegistered x = true) :
    ({ s with ttp := y, honest := s.honest ++ [u] } : Challenger).isRegistered x = true := by
  simp only [Challenger.isRegistered, Challenger.isHonest, Challenger.findHonest,
    Bool.or_eq_true] at h ⊢
  rcases h with hh | hc
  · left
    rw [Option.isSome_iff_exists] at hh ⊢
    obtain ⟨v, hv⟩ := hh
    cases hfind : (s.honest.find? (·.id == x)) with
    | none => simp [hfind] at hv
    | some w =>
      refine ⟨w, ?_⟩
      simp only [List.find?_append, hfind, Option.some_or]
  · right; exact hc

private theorem isRegistered_mono_corrupt_append (s : Challenger) (x ttp' c : List Bool)
    (l : List LogEntry) (h : s.isRegistered x = true) :
    (⟨ttp', s.honest, s.corrupt ++ [c], s.instances, l⟩ : Challenger).isRegistered x = true := by
  simp only [Challenger.isRegistered, Challenger.isCorrupt, Challenger.isHonest,
    Challenger.findHonest, Bool.or_eq_true, List.contains_iff_mem, List.mem_append] at h ⊢
  rcases h with hh | hc
  · exact Or.inl hh
  · exact Or.inr (Or.inl hc)

private theorem boundedLengths_deliver_aux {P : Protocol} {n : ℕ} {s : Challenger}
    (hs : Challenger.BoundedLengths P n s) {i : ℕ} {inst : Instance}
    (hget : s.instances[i]? = some inst) {msg : List Bool}
    {out : StepOutput} (hout : out ∈ (ProbComp.eval (P.step
      ⟨n, inst.user, inst.longTermKey, inst.role, inst.state, msg⟩)).support)
    (c : Option Classification) (esk : Option (List Bool)) (l : List LogEntry) :
    Challenger.BoundedLengths P n
      ⟨s.ttp, s.honest, s.corrupt,
        s.instances.set i ⟨inst.user, inst.longTermKey, inst.role, out.state, out.phase,
          out.partner, out.key, c, esk⟩, l⟩ := by
  have hinst := hs.2 inst (List.mem_of_getElem? hget)
  have hstate := P.step_state_length _ out hout
  refine ⟨hs.1, fun j hj => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hj
  have hk' : k < s.instances.length := by simpa using hk
  by_cases hki : k = i
  · subst hki
    simpa [hk'] using ⟨hinst.1, hinst.2.1, hstate, hinst.2.2.2⟩
  · rw [List.getElem_set_ne (by omega)]
    exact hs.2 s.instances[k] (List.getElem_mem hk')

private theorem boundedLengths_registerHonest_step {P : Protocol} {n : ℕ}
    {ideal : Option Idealization} {s : Challenger} (hs : Challenger.BoundedLengths P n s)
    {req ans : List Bool} {s' : Challenger}
    (hmem : (ans, s') ∈ (ProbComp.eval (challenger P n ideal (.registerHonest, req) s)).support) :
    Challenger.BoundedLengths P n s' := by
  rw [challenger_registerHonest] at hmem
  by_cases hbad : s.isRegistered req ∨ P.TooLong n req
  · simp only [hbad, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hmem
    exact hmem.2 ▸ hs
  · simp only [hbad, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨out, hout, _, rfl⟩
    have hnot : ¬ P.TooLong n req := fun hl => hbad (Or.inr hl)
    have houtLen := P.registerHonest_output_length ⟨n, s.ttp, req, []⟩ out hout
    refine ⟨fun u hu => ?_, fun inst hinst => ?_⟩
    · rcases List.mem_append.mp hu with h0 | hnew
      · exact hs.1 u h0
      · rw [List.mem_singleton.mp hnew]; exact ⟨hnot, houtLen⟩
    · have hi := hs.2 inst hinst
      exact ⟨hi.1, hi.2.1, hi.2.2.1, isRegistered_mono_honest_append _ _ _ _ hi.2.2.2⟩

private theorem boundedLengths_registerCorrupt_step {P : Protocol} {n : ℕ}
    {ideal : Option Idealization} {s : Challenger} (hs : Challenger.BoundedLengths P n s)
    {req ans : List Bool} {s' : Challenger}
    (hmem :
      (ans, s') ∈ (ProbComp.eval (challenger P n ideal (.registerCorrupt, req) s)).support) :
    Challenger.BoundedLengths P n s' := by
  rw [challenger_registerCorrupt] at hmem
  by_cases hbad : s.isHonest (undelimit req) ∨ P.TooLong n (undelimit req) ∨
      P.TooLong n (dropDelimited req)
  · simp only [hbad, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hmem
    exact hmem.2 ▸ hs
  · simp only [hbad, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨out, _, _, rfl⟩
    refine ⟨hs.1, fun inst hinst => ?_⟩
    have hi := hs.2 inst hinst
    exact ⟨hi.1, hi.2.1, hi.2.2.1, isRegistered_mono_corrupt_append _ _ _ _ _ hi.2.2.2⟩

private theorem boundedLengths_init_step {P : Protocol} {n : ℕ} {ideal : Option Idealization}
    {s : Challenger} (hs : Challenger.BoundedLengths P n s) {role : Role} {req ans : List Bool}
    {s' : Challenger}
    (hmem : (ans, s') ∈ (ProbComp.eval (challenger P n ideal (.init role, req) s)).support) :
    Challenger.BoundedLengths P n s' := by
  rw [challenger_init] at hmem
  cases hfind : s.findHonest req with
  | none =>
    simp only [hfind, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    exact hmem.2 ▸ hs
  | some u =>
    simp only [hfind, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    have huB := hs.1 u (List.mem_of_find?_eq_some hfind)
    refine ⟨hs.1, fun inst hinst => ?_⟩
    rcases List.mem_append.mp hinst with h0 | hnew
    · exact hs.2 inst h0
    · rw [List.mem_singleton.mp hnew]
      refine ⟨huB.1, huB.2, by simp, ?_⟩
      have heqId : u.id = req := by simpa [Challenger.findHonest] using List.find?_some hfind
      rw [heqId]; exact isRegistered_of_findHonest hfind

private theorem boundedLengths_deliver_step {P : Protocol} {n : ℕ} {ideal : Option Idealization}
    {s : Challenger} (hs : Challenger.BoundedLengths P n s) {req ans : List Bool}
    {s' : Challenger}
    (hmem : (ans, s') ∈ (ProbComp.eval (challenger P n ideal (.deliver, req) s)).support) :
    Challenger.BoundedLengths P n s' := by
  cases hget : s.instances[(undelimit req).length]? with
  | none =>
    rw [challenger_deliver_of_getElem?_eq_none _ _ _ _ _ hget] at hmem
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    exact hmem.2 ▸ hs
  | some inst =>
    by_cases hlong : P.TooLong n (dropDelimited req)
    · rw [challenger_deliver_of_tooLong _ _ _ _ _ hlong] at hmem
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      exact hmem.2 ▸ hs
    · by_cases hrun : inst.phase = .running
      · rw [challenger_deliver_of_running _ _ _ _ _ inst hget hrun hlong] at hmem
        simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
        rcases hmem with ⟨out, hout, hmem'⟩
        by_cases hfin : out.phase = .finished
        · cases ideal with
          | none =>
            simp only [hfin, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff,
              Prod.mk.injEq] at hmem'
            rcases hmem' with ⟨_, rfl⟩
            have hb := boundedLengths_deliver_aux hs hget hout inst.classification
              inst.effectiveKey (s.log ++ [.deliver (undelimit req).length (dropDelimited req)
                out.message .finished])
            simpa [hfin] using hb
          | some idl =>
            simp only [hfin, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem'
            rcases hmem' with ⟨esk, _, _, rfl⟩
            simp only [List.set_set]
            let log' : List LogEntry :=
              s.log ++ [.deliver (undelimit req).length (dropDelimited req) out.message .finished]
            have hb := boundedLengths_deliver_aux hs hget hout (some (idl.partner log')) esk log'
            simpa [hfin] using hb
        · simp only [hfin, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hmem'
          rcases hmem' with ⟨_, rfl⟩
          exact boundedLengths_deliver_aux hs hget hout inst.classification inst.effectiveKey _
      · rw [challenger_deliver_of_not_running _ _ _ _ _ inst hget hrun] at hmem
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        exact hmem.2 ▸ hs

/-- `challenger P n ideal` preserves `Challenger.BoundedLengths P n` on every transition. -/
theorem challenger_preserves_boundedLengths (P : Protocol) (n : ℕ) (ideal : Option Idealization)
    (q : Op × List Bool) (s : Challenger) (hs : Challenger.BoundedLengths P n s)
    (ans : List Bool) (s' : Challenger)
    (hmem : (ans, s') ∈ (ProbComp.eval (challenger P n ideal q s)).support) :
    Challenger.BoundedLengths P n s' := by
  rcases q with ⟨op, req⟩
  cases op with
  | registerHonest => exact boundedLengths_registerHonest_step hs hmem
  | registerCorrupt => exact boundedLengths_registerCorrupt_step hs hmem
  | init role => exact boundedLengths_init_step hs hmem
  | deliverTTP =>
    rw [challenger_deliverTTP] at hmem
    by_cases hlong : P.TooLong n req
    · simp only [hlong, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem
      exact hmem.2 ▸ hs
    · simp only [hlong, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, _, _, rfl⟩
      exact hs
  | deliver => exact boundedLengths_deliver_step hs hmem

private theorem boundedLengths_nil (P : Protocol) (n : ℕ) (ttp : List Bool) :
    Challenger.BoundedLengths P n { ttp } := by
  simp [Challenger.BoundedLengths]

private theorem step_eq_admissible_deliver {P₁ P₂ : Protocol} {ideal : Option Idealization}
    {n : ℕ} (hkl : P₁.keyLength n = P₂.keyLength n) (hsb : P₁.sizeBound n = P₂.sizeBound n)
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
    · have hlong2 : P₂.TooLong n (dropDelimited req) := (htl _).mp hlong
      rw [challenger_deliver_of_tooLong _ _ _ _ _ hlong,
        challenger_deliver_of_tooLong _ _ _ _ _ hlong2]
    · by_cases hrun : inst.phase = .running
      · have hlong2 : ¬ P₂.TooLong n (dropDelimited req) := fun h => hlong ((htl _).mpr h)
        rw [challenger_deliver_of_running _ _ _ _ _ inst hget hrun hlong,
          challenger_deliver_of_running _ _ _ _ _ inst hget hrun hlong2]
        have hinst := hs.2 inst (List.mem_of_getElem? hget)
        have hadm : P₁.AdmissibleStepInput n
            ⟨n, inst.user, inst.longTermKey, inst.role, inst.state, dropDelimited req⟩ :=
          ⟨rfl, hinst.1, hinst.2.1, hinst.2.2.1, hlong⟩
        simp only [ProbComp.eval_bind, hstep _ hadm]
        refine congrArg (PMF.bind _) (funext fun out => ?_)
        split_ifs
        · cases ideal <;> simp [effectiveKey, hkl]
        · rfl
      · rw [challenger_deliver_of_not_running _ _ _ _ _ inst hget hrun,
          challenger_deliver_of_not_running _ _ _ _ _ inst hget hrun]

/-- **Guard-isolation equivalence:** two protocols whose `ttpInit`, `keyLength`, `sizeBound`, and
guarded oracle algorithms (`¬ TooLong` / `AdmissibleStepInput`) agree induce identical
`Protocol.run` distributions for every adversary, regardless of arbitrary divergence on
`Protocol.TooLong` inputs. -/
theorem eval_run_eq_of_step_eq_admissible (P₁ P₂ : Protocol) (ideal : Option Idealization)
    (n : ℕ) (hkl : P₁.keyLength n = P₂.keyLength n)
    (hsb : P₁.sizeBound n = P₂.sizeBound n)
    (htp : ProbComp.eval (P₁.ttpInit n) = ProbComp.eval (P₂.ttpInit n))
    (hregH : ∀ input : TTPInput, input.parameter = n → ¬ P₁.TooLong n input.user →
      ProbComp.eval (P₁.registerHonest input) = ProbComp.eval (P₂.registerHonest input))
    (hregC : ∀ input : TTPInput, input.parameter = n →
      ¬ P₁.TooLong n input.user → ¬ P₁.TooLong n input.message →
      ProbComp.eval (P₁.registerCorrupt input) = ProbComp.eval (P₂.registerCorrupt input))
    (http : ∀ input : TTPInput, input.parameter = n → ¬ P₁.TooLong n input.message →
      ProbComp.eval (P₁.ttpStep input) = ProbComp.eval (P₂.ttpStep input))
    (hstep : ∀ input : StepInput, P₁.AdmissibleStepInput n input →
      ProbComp.eval (P₁.step input) = ProbComp.eval (P₂.step input))
    (adversary : Adversary) :
    ProbComp.eval (P₁.run ideal adversary n) = ProbComp.eval (P₂.run ideal adversary n) := by
  refine eval_run_eq_of_challenger_invariant htp id (fun _ => rfl)
    (Challenger.BoundedLengths P₁ n) (fun ttp _ => boundedLengths_nil P₁ n ttp)
    (challenger_preserves_boundedLengths P₁ n ideal) (fun q s hs => ?_) adversary
  rw [show (fun x : List Bool × Challenger => (x.1, id x.2)) = id from rfl, PMF.map_id]
  dsimp only [id_eq]
  have htl : ∀ w, P₁.TooLong n w ↔ P₂.TooLong n w := fun w => by simp [Protocol.TooLong, hsb]
  rcases q with ⟨op, req⟩
  cases op with
  | registerHonest =>
    by_cases hbad : s.isRegistered req ∨ P₁.TooLong n req
    · have hbad2 : s.isRegistered req ∨ P₂.TooLong n req := hbad.imp_right (htl req).mp
      simp [challenger_registerHonest, hbad, hbad2]
    · have hnot1 : ¬ P₁.TooLong n req := fun hl => hbad (Or.inr hl)
      have hbad2 : ¬ (s.isRegistered req ∨ P₂.TooLong n req) := by simpa [htl req] using hbad
      simp only [challenger_registerHonest, hbad, hbad2, ite_false, ProbComp.eval_bind]
      rw [hregH ⟨n, s.ttp, req, []⟩ rfl hnot1]
  | registerCorrupt =>
    by_cases hbad : s.isHonest (undelimit req) ∨ P₁.TooLong n (undelimit req) ∨
        P₁.TooLong n (dropDelimited req)
    · have hbad2 : s.isHonest (undelimit req) ∨ P₂.TooLong n (undelimit req) ∨
          P₂.TooLong n (dropDelimited req) :=
        hbad.imp_right fun h => h.imp (htl _).mp (htl _).mp
      simp [challenger_registerCorrupt, hbad, hbad2]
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
    · have hbad2 : P₂.TooLong n req := (htl req).mp hbad
      simp [challenger_deliverTTP, hbad, hbad2]
    · have hbad2 : ¬ P₂.TooLong n req := fun h => hbad ((htl req).mpr h)
      simp only [challenger_deliverTTP, hbad, hbad2, ite_false, ProbComp.eval_bind]
      rw [http ⟨n, s.ttp, [], req⟩ rfl hbad]
  | deliver => exact step_eq_admissible_deliver hkl hsb hstep hs req

/-- If `P.step` never outputs `.finished` on admissible bounded inputs
(`Protocol.AdmissibleStepInput`), then `P` achieves exact `0` advantage for every idealization and
resource predicate `{Within}`, even if `P.step` finishes or leaks on `Protocol.TooLong` inputs. -/
theorem idealSecureWithin_zero_of_no_finished_admissible (P : Protocol) (idl : ℕ → Idealization)
    (hnofin : ∀ n input, P.AdmissibleStepInput n input →
      ∀ out ∈ (ProbComp.eval (P.step input)).support, out.phase ≠ .finished)
    {Resource : Type*} (Within : ℕ → Resource → Adversary → Prop) :
    P.IdealSecureWithin idl Within (fun _ _ => 0) := by
  intro n r adversary _
  have heq : ProbComp.eval (P.run none adversary n) =
      ProbComp.eval (P.run (some (idl n)) adversary n) := by
    refine eval_run_eq_of_challenger_invariant rfl id (fun _ => rfl)
      (Challenger.BoundedLengths P n) (fun ttp _ => boundedLengths_nil P n ttp)
      (challenger_preserves_boundedLengths P n none) (fun q s hs => ?_) adversary
    rw [show (fun x : List Bool × Challenger => (x.1, id x.2)) = id from rfl, PMF.map_id]
    dsimp only [id_eq]
    rcases q with ⟨op, req⟩
    cases op with
    | registerHonest => simp [challenger_registerHonest]
    | registerCorrupt => simp [challenger_registerCorrupt]
    | init role => simp [challenger_init]
    | deliverTTP => simp [challenger_deliverTTP]
    | deliver =>
      cases hget : s.instances[(undelimit req).length]? with
      | none =>
        rw [challenger_deliver_of_getElem?_eq_none _ _ _ _ _ hget,
          challenger_deliver_of_getElem?_eq_none _ _ _ _ _ hget]
      | some inst =>
        by_cases hlong : P.TooLong n (dropDelimited req)
        · rw [challenger_deliver_of_tooLong _ _ _ _ _ hlong,
            challenger_deliver_of_tooLong _ _ _ _ _ hlong]
        · by_cases hrun : inst.phase = .running
          · rw [challenger_deliver_of_running _ _ _ _ _ inst hget hrun hlong,
              challenger_deliver_of_running _ _ _ _ _ inst hget hrun hlong]
            have hinst := hs.2 inst (List.mem_of_getElem? hget)
            have hadm : P.AdmissibleStepInput n
                ⟨n, inst.user, inst.longTermKey, inst.role, inst.state, dropDelimited req⟩ :=
              ⟨rfl, hinst.1, hinst.2.1, hinst.2.2.1, hlong⟩
            simp only [ProbComp.eval_bind]
            refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun out hout => ?_
            simp [hnofin n _ hadm out hout]
          · rw [challenger_deliver_of_not_running _ _ _ _ _ inst hget hrun,
              challenger_deliver_of_not_running _ _ _ _ _ inst hget hrun]
  dsimp only
  rw [Protocol.realExperiment, Protocol.idealExperiment, heq, Game.advantage_self]

/-! ### Sharp `q ≤ 2` unconditional zero-advantage query threshold -/

private def twoQueryInv (rem : ℕ) (s : Challenger) : Prop :=
  rem ≤ 2 ∧ (2 ≤ rem → s.honest = [] ∧ s.instances = []) ∧ (1 ≤ rem → s.instances = [])

private theorem twoQueryInv_weaken (r : ℕ) (s : Challenger)
    (h : twoQueryInv (r + 1) s) : twoQueryInv r s :=
  ⟨Nat.le_of_succ_le h.1, fun h2 => h.2.1 (by omega), fun h1 => h.2.2 (by omega)⟩

private theorem twoQueryInv_of_instances_eq {rem : ℕ} {s s' : Challenger}
    (h : twoQueryInv (rem + 1) s) (hi : s'.instances = s.instances) :
    twoQueryInv rem s' := by
  have hrem_le : rem + 1 ≤ 2 := h.1
  exact ⟨by omega, fun hge => by omega, fun h1 => hi.trans (h.2.2 (by omega))⟩

private theorem challenger_twoQueryInv_step (P : Protocol) (n : ℕ) (idl : Idealization)
    (rem : ℕ) (q : Op × List Bool) (s : Challenger) (h : twoQueryInv (rem + 1) s) :
    challenger P n none q s = challenger P n (some idl) q s ∧
      ∀ ans s', (ans, s') ∈ (ProbComp.eval (challenger P n none q s)).support →
        twoQueryInv rem s' := by
  have hnone : ∀ i : ℕ, s.instances[i]? = none := by
    intro i; simp [h.2.2 (by omega)]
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
  by_cases hrem : 1 ≤ rem
  · refine twoQueryInv_of_instances_eq h ?_
    have hrem_le : rem + 1 ≤ 2 := h.1
    have h2 := h.2.1 (by omega)
    rcases q with ⟨op, req⟩
    cases op with
    | registerHonest =>
      rw [challenger_registerHonest] at hm
      split_ifs at hm <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      · exact hm.2.symm ▸ rfl
      · rcases hm with ⟨_, _, _, rfl⟩; rfl
    | registerCorrupt =>
      rw [challenger_registerCorrupt] at hm
      split_ifs at hm <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      · exact hm.2.symm ▸ rfl
      · rcases hm with ⟨_, _, _, rfl⟩; rfl
    | init role =>
      rw [challenger_init] at hm
      simp only [Challenger.findHonest, h2.1, List.find?_nil, ProbComp.eval_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      exact congrArg Challenger.instances hm.2
    | deliverTTP =>
      rw [challenger_deliverTTP] at hm
      split_ifs at hm <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      · exact hm.2.symm ▸ rfl
      · rcases hm with ⟨_, _, _, rfl⟩; rfl
    | deliver =>
      rw [challenger_deliver_of_getElem?_eq_none _ _ _ _ _ (hnone _)] at hm
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      exact congrArg Challenger.instances hm.2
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
    (fun _ => PMF.pure ()) id twoQueryInv twoQueryInv_weaken
    (fun rem q s hs => by
      have hst := challenger_twoQueryInv_step P n idl rem q s hs
      refine ⟨?_, hst.2⟩
      simp only [hst.1, PMF.map, PMF.pure_bind, Function.comp_def, id_eq])
    (s := { ttp }) ⟨le_rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  have h1 := congrArg (PMF.map fun x : Unit × Bool × Challenger => x.2.1) hsim.1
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

private def stripIdeal (I : Instance) : Instance :=
  if I.phase = .finished then
    { I with key := [], classification := none, effectiveKey := none }
  else
    { I with classification := none, effectiveKey := none }

private def Challenger.stripIdeal (s : Challenger) : Challenger :=
  { s with instances := s.instances.map AKE.stripIdeal }

private theorem stripIdeal_isRegistered (s : Challenger) (u : List Bool) :
    s.stripIdeal.isRegistered u = s.isRegistered u := rfl

private theorem stripIdeal_isHonest (s : Challenger) (u : List Bool) :
    s.stripIdeal.isHonest u = s.isHonest u := rfl

private theorem stripIdeal_findHonest (s : Challenger) (u : List Bool) :
    s.stripIdeal.findHonest u = s.findHonest u := rfl

private theorem isRegistered_with_fields (s : Challenger) (ttp' : List Bool)
    (insts : List Instance) (l : List LogEntry) (u : List Bool) :
    (⟨ttp', s.honest, s.corrupt, insts, l⟩ : Challenger).isRegistered u = s.isRegistered u :=
  rfl

private noncomputable def strippedChallenger (P : Protocol) (n : ℕ) (q : Op × List Bool)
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

private theorem stripIdeal_nonDeliver_step (P : Protocol) (n : ℕ) (ideal : Option Idealization)
    (op : Op) (hne : op ≠ .deliver) (req : List Bool) (s : Challenger) :
    (ProbComp.eval (challenger P n ideal (op, req) s)).map
        (fun (a, s') => (a, s'.stripIdeal)) =
      ProbComp.eval (strippedChallenger P n (op, req) s.stripIdeal) := by
  cases op with
  | registerHonest =>
    simp only [strippedChallenger]
    rw [challenger_registerHonest, challenger_registerHonest, stripIdeal_isRegistered]
    split_ifs <;> simp [Challenger.stripIdeal, ProbComp.eval_pure, PMF.map_comp, PMF.pure_map,
      Function.comp_def]
  | registerCorrupt =>
    simp only [strippedChallenger]
    rw [challenger_registerCorrupt, challenger_registerCorrupt, stripIdeal_isHonest]
    split_ifs <;> simp [Challenger.stripIdeal, ProbComp.eval_pure, PMF.map_comp, PMF.pure_map,
      Function.comp_def]
  | init role =>
    simp only [strippedChallenger]
    rw [challenger_init, challenger_init, stripIdeal_findHonest]
    cases s.findHonest req <;> simp [Challenger.stripIdeal, AKE.stripIdeal,
      ProbComp.eval_pure, PMF.pure_map]
  | deliverTTP =>
    simp only [strippedChallenger]
    rw [challenger_deliverTTP, challenger_deliverTTP]
    split_ifs <;> simp [Challenger.stripIdeal, ProbComp.eval_pure, PMF.map_comp, PMF.pure_map,
      Function.comp_def]
  | deliver => exact (hne rfl).elim

private theorem stripIdeal_deliver_step (P : Protocol) (n : ℕ) (ideal : Option Idealization)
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
      · have hrun' : (AKE.stripIdeal inst).phase ≠ .running := by
          unfold AKE.stripIdeal; split_ifs <;> exact hrun
        rw [challenger_deliver_of_not_running _ _ _ _ _ inst hget hrun]
        simp [strippedChallenger, hget', hlong, hrun', ProbComp.eval_pure, PMF.pure_map]

private theorem eval_run_none_eq_stripped (P : Protocol) (n : ℕ) (adversary : Adversary) :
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
    simp only [strippedChallenger, hget', hlong, hstrip, hrun, ↓reduceIte, ProbComp.eval_bind,
      PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun out => ?_)
    split_ifs with hfin <;> simp [hfin, Challenger.stripIdeal, AKE.stripIdeal,
      ProbComp.eval_pure, PMF.pure_map, List.map_set]
  | _ => exact stripIdeal_nonDeliver_step P n none _ (fun h => by cases h) req s

private theorem eval_run_stripIdeal_eq_none (P : Protocol) (n : ℕ) (idl : Idealization)
    (inv : Challenger → Prop) (hinv_init : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      inv { ttp })
    (hpres : ∀ q s, inv s → ∀ ans s',
      (ans, s') ∈ (ProbComp.eval (challenger P n (some idl) q s)).support → inv s')
    (hfin : ∀ s inst i msg, inv s → s.instances[i]? = some inst → inst.phase = .running →
      ¬ P.TooLong n msg →
      (ProbComp.eval (P.step ⟨n, inst.user, inst.longTermKey, inst.role, inst.state, msg⟩)).bind
        (fun out =>
          let stepInst : Instance := ⟨inst.user, inst.longTermKey, inst.role, out.state,
            out.phase, out.partner, out.key, inst.classification, inst.effectiveKey⟩
          let s' : Challenger := ⟨s.ttp, s.honest, s.corrupt, s.instances.set i stepInst,
            s.log ++ [.deliver i msg out.message out.phase]⟩
          let finState : Challenger := ⟨s.ttp, s.honest, s.corrupt,
            (s.instances.map AKE.stripIdeal).set i
              ⟨inst.user, inst.longTermKey, inst.role, out.state, out.phase, out.partner,
                if out.phase = .finished then [] else out.key, none, none⟩,
            s.log ++ [.deliver i msg out.message out.phase]⟩
          if out.phase = .finished then
            (ProbComp.eval (effectiveKey P n (idl.partner s'.log)
              (idl.exposed s' i) stepInst s')).bind fun esk =>
              PMF.pure (encDeliverReply ⟨out.message, .finished, out.partner, esk⟩, finState)
          else
            PMF.pure (encDeliverReply ⟨out.message, out.phase, [], none⟩, finState)) =
      (ProbComp.eval (P.step ⟨n, inst.user, inst.longTermKey, inst.role, inst.state, msg⟩)).bind
        (fun out =>
          let finState : Challenger := ⟨s.ttp, s.honest, s.corrupt,
            (s.instances.map AKE.stripIdeal).set i
              ⟨inst.user, inst.longTermKey, inst.role, out.state, out.phase, out.partner,
                if out.phase = .finished then [] else out.key, none, none⟩,
            s.log ++ [.deliver i msg out.message out.phase]⟩
          if out.phase = .finished then
            PMF.pure (encDeliverReply ⟨out.message, .finished, out.partner, some out.key⟩,
              finState)
          else
            PMF.pure (encDeliverReply ⟨out.message, out.phase, [], none⟩, finState)))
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
    simp only [strippedChallenger, hget', hlong, hstrip, hrun, ↓reduceIte, ProbComp.eval_bind,
      PMF.map_bind]
    refine (congrArg (PMF.bind _) (funext fun out => ?_)).trans
      ((hfin s inst (undelimit req).length (dropDelimited req) hs hget hrun hlong).trans
        (congrArg (PMF.bind _) (funext fun out => ?_)))
    · by_cases hfin_out : out.phase = .finished
      · simp only [hfin_out, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.map_bind, PMF.pure_map, Challenger.stripIdeal, List.set_set, List.map_set,
          AKE.stripIdeal]
      · simp only [hfin_out, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map,
          Challenger.stripIdeal, List.map_set, AKE.stripIdeal]
    · by_cases hfin_out : out.phase = .finished <;>
        simp [hfin_out, ProbComp.eval_pure, Challenger.stripIdeal]
  | _ => exact stripIdeal_nonDeliver_step P n (some idl) _ (fun h => by cases h) req s

/-- Protocol property: on every admissible input (`Protocol.AdmissibleStepInput P n`), `P.step`
either never finishes or samples a uniform `P.keyLength n`-bit session key while naming
`input.user` as partner. -/
@[expose] def Protocol.OutputsFreshUserKey (P : Protocol) (n : ℕ) : Prop :=
  ∀ input : StepInput, P.AdmissibleStepInput n input →
    (∀ out ∈ (ProbComp.eval (P.step input)).support, out.phase ≠ .finished) ∨
      ∃ st msg, ProbComp.eval (P.step input) =
        (BitString.uniformList (P.keyLength n)).map fun k => ⟨st, msg, .finished, input.user, k⟩

/-- Any `OutputsFreshUserKey` protocol achieves `0` advantage under the constant `.fresh`
partner function against arbitrary adversaries at parameter `n`. -/
theorem idealAdvantage_fresh_eq_zero_of_freshUserKey (P : Protocol) (n : ℕ)
    (hf : P.OutputsFreshUserKey n) (adversary : Adversary) :
    P.staticAdvantage (fun _ _ => .fresh) adversary n = 0 := by
  have heq := eval_run_stripIdeal_eq_none P n { partner := fun _ => .fresh }
    (Challenger.BoundedLengths P n) (fun ttp _ => boundedLengths_nil P n ttp)
    (challenger_preserves_boundedLengths P n (some { partner := fun _ => .fresh }))
    (fun s inst i msg hs hget _ hlong => by
      have hinst := hs.2 inst (List.mem_of_getElem? hget)
      have hadm : P.AdmissibleStepInput n
          ⟨n, inst.user, inst.longTermKey, inst.role, inst.state, msg⟩ :=
        ⟨rfl, hinst.1, hinst.2.1, hinst.2.2.1, hlong⟩
      rcases hf _ hadm with hnofin | ⟨st, msgOut, hstep⟩
      · refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun out hout => ?_
        simp [hnofin out hout]
      · rw [hstep]
        simp only [PMF.bind_map, Function.comp_def, ↓reduceIte]
        simp only [effectiveKey, isRegistered_with_fields, hinst.2.2.2, ↓reduceIte,
          ProbComp.eval_map, BitString.eval_sampleList, PMF.bind_map, Function.comp_def,
          PMF.bind_const]) adversary
  rw [Protocol.staticAdvantage, heq, Game.advantage_self]

/-- Any `OutputsFreshUserKey` protocol satisfies concrete `0`-error static security under the
constant `.fresh` partner function over arbitrary `{Within}`. -/
theorem StaticallySecureWithin_zero_of_freshUserKey (P : Protocol)
    (hf : ∀ n, P.OutputsFreshUserKey n)
    {Resource : Type*} (Within : ℕ → Resource → Adversary → Prop) :
    P.StaticallySecureWithin (fun _ _ => .fresh) Within (fun _ _ => 0) :=
  fun n _ adv _ => (idealAdvantage_fresh_eq_zero_of_freshUserKey P n (hf n) adv).le

/-- When `P.keyLength n = 0` (singleton key space `{0, 1}⁰ = {[]}`) and every finishing step names
`input.user` as partner, `P.staticAdvantage (fun _ _ => .fresh) adversary n = 0` for every
`adversary`, generalizing `P2` beyond constant keys. -/
theorem staticAdvantage_fresh_eq_zero_of_keyLength_zero (P : Protocol) (n : ℕ)
    (hzero : P.keyLength n = 0)
    (hpartner : ∀ input : StepInput, P.AdmissibleStepInput n input →
      ∀ out ∈ (ProbComp.eval (P.step input)).support,
        out.phase = .finished → out.partner = input.user)
    (adversary : Adversary) :
    P.staticAdvantage (fun _ _ => .fresh) adversary n = 0 := by
  have heq := eval_run_stripIdeal_eq_none P n { partner := fun _ => .fresh }
    (Challenger.BoundedLengths P n) (fun ttp _ => boundedLengths_nil P n ttp)
    (challenger_preserves_boundedLengths P n (some { partner := fun _ => .fresh }))
    (fun s inst i msg hs hget _ hlong => by
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun out hout => ?_
      have hinst := hs.2 inst (List.mem_of_getElem? hget)
      have hadm : P.AdmissibleStepInput n
          ⟨n, inst.user, inst.longTermKey, inst.role, inst.state, msg⟩ :=
        ⟨rfl, hinst.1, hinst.2.1, hinst.2.2.1, hlong⟩
      by_cases hfin : out.phase = .finished
      · have hp := hpartner _ hadm out hout hfin
        have hk : out.key = [] :=
          List.eq_nil_of_length_eq_zero ((P.key_length _ out hout hfin).trans hzero)
        simp [hfin, effectiveKey, isRegistered_with_fields, hp, hinst.2.2.2, hzero, hk]
      · simp [hfin]) adversary
  rw [Protocol.staticAdvantage, heq, Game.advantage_self]

/-! ### Witness protocols: `freshSelfProtocol` and `tooLongLeakProtocol` -/

/-- A minimal `Protocol` whose session steps genuinely finish with fresh uniform `n`-bit keys
and partner `input.user`, serving as a non-aborting witness of `Protocol.StaticallySecure`. -/
@[expose] noncomputable def freshSelfProtocol : Protocol where
  keyLength := id
  ttpInit := fun _ => pure []
  registerHonest := fun input => pure ⟨input.ttp, []⟩
  registerCorrupt := fun input => pure ⟨input.ttp, []⟩
  ttpStep := fun input => pure ⟨input.ttp, []⟩
  step := fun input => do
    let key ← BitString.sampleList input.parameter
    pure ⟨[], [], .finished, input.user, key⟩
  keyLength_polyTime := by ppt
  ttpInit_ppt := by ppt
  registerHonest_ppt := by ppt
  registerCorrupt_ppt := by ppt
  ttpStep_ppt := by ppt
  step_ppt := by ppt
  key_length := fun input out hout _ => by
    simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hout
    obtain ⟨k, hk, rfl⟩ := hout
    exact BitString.length_of_mem_support_uniformList hk
  sizeBound := fun _ => 1
  sizeBound_polyTime := by ppt
  registerHonest_ttp_length := fun _ _ hout => by simp_all
  registerHonest_output_length := fun _ _ hout => by simp_all
  registerCorrupt_ttp_length := fun _ _ hout => by simp_all
  ttpStep_ttp_length := fun _ _ hout => by simp_all
  step_state_length := fun _ out hout => by
    simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hout
    obtain ⟨_, _, rfl⟩ := hout
    simp

theorem outputsFreshUserKey_freshSelfProtocol (n : ℕ) :
    freshSelfProtocol.OutputsFreshUserKey n := by
  intro input hadm
  right
  refine ⟨[], [], ?_⟩
  simp [freshSelfProtocol, hadm.1, BitString.eval_sampleList]

theorem freshSelfProtocol_staticallySecureWithin {Resource : Type*}
    (Within : ℕ → Resource → Adversary → Prop) :
    freshSelfProtocol.StaticallySecureWithin (fun _ _ => .fresh) Within (fun _ _ => 0) :=
  StaticallySecureWithin_zero_of_freshUserKey freshSelfProtocol
    outputsFreshUserKey_freshSelfProtocol Within

theorem freshSelfProtocol_staticallySecure : freshSelfProtocol.StaticallySecure :=
  freshSelfProtocol.staticallySecure_of_queryBounded (fun _ _ => .fresh)
    (ComputableInPolyTime.const _)
    (freshSelfProtocol_staticallySecureWithin Game.WithinQueries)
    (fun _ _ => negligible_zero)

/-- Guard-demonstrating protocol (`sizeBound _ := 0`): aborts on all empty/admissible words,
while leaking a constant key `[false]` whenever an unguarded input is `TooLong`. Behind the
challenger guard it satisfies `IdealSecureWithin _ _ Within (fun _ _ => 0)`. -/
@[expose] def tooLongLeakProtocol : Protocol where
  keyLength := fun _ => 1
  ttpInit := fun _ => pure []
  registerHonest := fun input => pure ⟨input.ttp, []⟩
  registerCorrupt := fun input => pure ⟨input.ttp, []⟩
  ttpStep := fun input => pure ⟨input.ttp, []⟩
  step := fun input =>
    if 0 < input.message.length then pure ⟨[], [], .finished, input.user, [false]⟩
    else pure ⟨[], [], .aborted, [], []⟩
  keyLength_polyTime := by ppt
  ttpInit_ppt := by ppt
  registerHonest_ppt := by ppt
  registerCorrupt_ppt := by ppt
  ttpStep_ppt := by ppt
  step_ppt := by ppt
  key_length := fun input out hout hfin => by
    split_ifs at hout with hlen
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
      subst hout; rfl
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
      subst hout; cases hfin
  sizeBound := fun _ => 0
  sizeBound_polyTime := by ppt
  registerHonest_ttp_length := fun _ _ hout => by simp_all
  registerHonest_output_length := fun _ _ hout => by simp_all
  registerCorrupt_ttp_length := fun _ _ hout => by simp_all
  ttpStep_ttp_length := fun _ _ hout => by simp_all
  step_state_length := fun _ out hout => by
    split_ifs at hout <;> simp_all

theorem tooLongLeakProtocol_idealSecureWithin (idl : ℕ → Idealization) {Resource : Type*}
    (Within : ℕ → Resource → Adversary → Prop) :
    tooLongLeakProtocol.IdealSecureWithin idl Within (fun _ _ => 0) := by
  refine idealSecureWithin_zero_of_no_finished_admissible tooLongLeakProtocol idl ?_ Within
  intro n input hadm out hout
  have hlen : ¬ (0 < input.message.length) := by
    simpa [tooLongLeakProtocol, Protocol.TooLong] using hadm.2.2.2.2
  simp only [tooLongLeakProtocol, hlen, ↓reduceIte, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hout
  subst hout
  decide

/-! ### Parametric `3`-query `IsOraclePPT` attacks and exact advantages -/

/-- Parametric `3`-query active AKE distinguisher: registers `user`, initializes instance `0` as
`.left`, delivers `msg`, truncates the reply to `prefixLen n` bits, and evaluates `pred n`. -/
@[expose] def singleDeliverAdv (user msg : List Bool) (prefixLen : ℕ → ℕ)
    (pred : ℕ → List Bool → Bool) : Adversary := fun n _ => do
  let _ ← List.take 0 <$> ProbOracleComp.query (.registerHonest, user)
  let _ ← List.take 0 <$> ProbOracleComp.query (.init .left, user)
  let reply ← List.take (prefixLen n) <$>
    ProbOracleComp.query (.deliver, encProd encBits encBits ([], msg))
  pure (pred n reply)

/-- `singleDeliverAdv` makes at most `3` oracle queries (`Game.WithinQueries n 3`), matching the
sharp threshold above `idealSecureWithin_two_queries`. -/
theorem withinQueries_singleDeliverAdv (user msg : List Bool) (prefixLen : ℕ → ℕ)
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
theorem isOraclePPT_singleDeliverAdv (user msg : List Bool) (prefixLen : ℕ → ℕ)
    (pred : ℕ → List Bool → Bool)
    (hpre : ComputableInPolyTime prefixLen encUnary encUnary)
    (hpred : ComputableInPolyTime (fun x : ℕ × List Bool => pred x.1 x.2)
      (encProd encUnary encBits) encBool) :
    IsOraclePPT encBool (singleDeliverAdv user msg prefixLen pred) := by
  ppt [singleDeliverAdv]

private theorem eval_singleDeliverAdv (P : Protocol) {n : ℕ} (user msg : List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (prefixLen : ℕ → ℕ) (pred : ℕ → List Bool → Bool) (ideal : Option Idealization) :
    ProbComp.eval (P.run ideal (singleDeliverAdv user msg prefixLen pred) n) =
      (ProbComp.eval (P.ttpInit n)).bind fun ttp =>
        (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).bind fun rh =>
          (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).bind fun out =>
            let stepInst : Instance :=
              ⟨user, rh.output, .left, out.state, out.phase, out.partner, out.key, none, none⟩
            let s' : Challenger :=
              ⟨rh.ttp, [⟨user, rh.output⟩], [], [stepInst],
                [.init 0 .left, .deliver 0 msg out.message out.phase]⟩
            if out.phase = .finished then
              match ideal with
              | none =>
                PMF.pure (pred n ((encDeliverReply ⟨out.message, .finished, out.partner,
                  some out.key⟩).take (prefixLen n)))
              | some idl =>
                (ProbComp.eval (effectiveKey P n (idl.partner s'.log)
                  (idl.exposed s' 0) stepInst s')).bind fun esk =>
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
  have hreg0 : (⟨ttp, [], [], [], []⟩ : Challenger).isRegistered user = false := by
    simp [Challenger.isRegistered, Challenger.isHonest, Challenger.findHonest, Challenger.isCorrupt]
  rw [challenger_registerHonest]
  simp only [hreg0, huser, Bool.false_eq_true, or_self, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, List.nil_append]
  refine congrArg (PMF.bind _) (funext fun rh => ?_)
  have hfind : (⟨rh.ttp, [⟨user, rh.output⟩], [], [], []⟩ : Challenger).findHonest user =
      some ⟨user, rh.output⟩ := by
    simp [Challenger.findHonest]
  rw [challenger_init]
  simp only [hfind, List.nil_append, List.length_nil, ProbComp.eval_pure, PMF.pure_bind]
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
    | some idl => simp [Function.comp_def]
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

private theorem effectiveKey_unregistered_none (P : Protocol) (n : ℕ) (c : Classification)
    (user ltk : List Bool) (st msgIn msgOut partner key : List Bool) (ttp' : List Bool)
    (hne : partner ≠ user) :
    ProbComp.eval (effectiveKey P n c false
      ⟨user, ltk, .left, st, .finished, partner, key, none, none⟩
      ⟨ttp', [⟨user, ltk⟩], [],
        [⟨user, ltk, .left, st, .finished, partner, key, none, none⟩],
        [.init 0 .left, .deliver 0 msgIn msgOut .finished]⟩) = PMF.pure none := by
  have hne' : (user == partner) = false := beq_false_of_ne hne.symm
  cases c with
  | vulnerable => simp [effectiveKey, Challenger.isCorrupt, ProbComp.eval_pure]
  | fresh =>
    simp [effectiveKey, Challenger.isRegistered, Challenger.isHonest, Challenger.findHonest,
      Challenger.isCorrupt, hne', ProbComp.eval_pure]
  | connected peer =>
    cases peer <;> simp [effectiveKey, ProbComp.eval_pure]

private theorem eval_singleDeliver_real_some (P : Protocol) {n : ℕ}
    (user partner msg msgOut : List Bool) (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner) :
    let errPrefix := encDeliverReply ⟨msgOut, .finished, partner, none⟩
    let adv := singleDeliverAdv user msg (fun _ => errPrefix.length + 1) (fun _ r => r != errPrefix)
    ProbComp.eval (P.run none adv n) = PMF.pure true := by
  intro errPrefix adv
  rw [eval_singleDeliverAdv P user msg huser hmsg]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun ttp htt =>
    Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun rh hrh =>
    Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun out hout => ?_
  obtain ⟨hfin, rfl, rfl⟩ := hstep ttp htt rh hrh out hout
  dsimp only [adv]
  simp only [hfin]
  exact congrArg PMF.pure (take_some_bne_errPrefix out.message out.partner out.key)

/-- Exact `= 1` distinguishing advantage achieved by `singleDeliverAdv` whenever a bounded
`(user, msg)` execution always finishes with an unregistered partner (`partner ≠ user`) and reply
message `msgOut`. -/
theorem staticAdvantage_singleDeliver_unregistered_eq_one (P : Protocol) (n : ℕ)
    (pf : PartnerFunction) (user partner msg msgOut : List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg) (hne : partner ≠ user)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner) :
    let errPrefix := encDeliverReply ⟨msgOut, .finished, partner, none⟩
    let adv := singleDeliverAdv user msg (fun _ => errPrefix.length + 1) (fun _ r => r != errPrefix)
    P.staticAdvantage pf adv n = 1 := by
  intro errPrefix adv
  have h0 := eval_singleDeliver_real_some P user partner msg msgOut huser hmsg hstep
  have h1 : ProbComp.eval (P.run (some { partner := pf n }) adv n) = PMF.pure false := by
    rw [eval_singleDeliverAdv P user msg huser hmsg]
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun ttp htt =>
      Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun rh hrh =>
      Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun out hout => ?_
    obtain ⟨hfin, hmsgOut, hpart⟩ := hstep ttp htt rh hrh out hout
    simp only [hfin, hmsgOut, hpart, ↓reduceIte]
    rw [effectiveKey_unregistered_none P n _ user rh.output out.state msg msgOut partner out.key
      rh.ttp hne]
    dsimp only [adv, errPrefix]
    simp [List.take_of_length_le]
  rw [Protocol.staticAdvantage, h0, h1, Game.advantage_pure_false, Game.succProbability]
  simp

/-- Any protocol satisfying `staticAdvantage_singleDeliver_unregistered_eq_one` at an admitted
`(n, r)` with `ε n r < 1` refutes `P.StaticallySecureWithin pf Within ε` over arbitrary
`{Within}`. -/
theorem not_staticallySecureWithin_of_unregisteredPartner (P : Protocol) (pf : PartnerFunction)
    {Resource : Type*} {Within : ℕ → Resource → Adversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (user partner msg msgOut : List Bool)
    (hadm : ∃ n r,
      ¬ P.TooLong n user ∧ ¬ P.TooLong n msg ∧ partner ≠ user ∧
      (∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
        ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
        ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
          out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner) ∧
      Within n r (singleDeliverAdv user msg
        (fun _ => (encDeliverReply ⟨msgOut, .finished, partner, none⟩).length + 1)
        (fun _ r => r != encDeliverReply ⟨msgOut, .finished, partner, none⟩)) ∧
      ε n r < 1) :
    ¬ P.StaticallySecureWithin pf Within ε := by
  intro hsec
  rcases hadm with ⟨n, r, huser, hmsg, hne, hstep, hw, hlt⟩
  have hb := hsec n r _ hw
  change P.staticAdvantage pf _ n ≤ ε n r at hb
  rw [staticAdvantage_singleDeliver_unregistered_eq_one P n pf user partner msg msgOut
    huser hmsg hne hstep] at hb
  exact not_lt_of_ge hb hlt

/-- Asymptotic `¬ P.StaticallySecure` from an unregistered-partner witness across all `n`. -/
theorem not_staticallySecure_of_unregisteredPartner (P : Protocol)
    (user partner msg msgOut : List Bool) (hne : partner ≠ user)
    (hbound : ∀ n, ¬ P.TooLong n user ∧ ¬ P.TooLong n msg ∧
      ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
        ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
        ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
          out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner) :
    ¬ P.StaticallySecure := by
  rintro ⟨pf, _, hsec⟩
  let errPrefix := encDeliverReply ⟨msgOut, .finished, partner, none⟩
  let adv := singleDeliverAdv user msg (fun _ => errPrefix.length + 1) (fun _ r => r != errPrefix)
  have hppt : IsOraclePPT encBool adv := by ppt [adv, singleDeliverAdv, errPrefix]
  have hneg := hsec adv hppt
  change Negligible (fun n => P.staticAdvantage pf adv n) at hneg
  have heq : (fun n => P.staticAdvantage pf adv n) = fun _ => 1 := funext fun n => by
    obtain ⟨huser, hmsg, hstep⟩ := hbound n
    exact staticAdvantage_singleDeliver_unregistered_eq_one P n pf user partner msg msgOut
      huser hmsg hne hstep
  rw [heq] at hneg
  exact not_negligible_const_one hneg

/-! ### Exact `1 - 2 ^ (-keyLength n)` predictable-key separations over arbitrary `{Within}` -/

private theorem uniformList_apply_of_length {m : ℕ} {k : List Bool} (hk : k.length = m) :
    BitString.uniformList m k = (2 ^ m : ENNReal)⁻¹ := by
  have h1 := BitString.uniformList_map_apply id m k
  simp only [id_eq, PMF.map_id] at h1
  rw [h1]
  have hcard : (Finset.univ.filter fun r : Fin m → Bool => List.ofFn r = k).card = 1 := by
    refine Finset.card_eq_one.mpr ⟨fun i => k[i.val]'(hk ▸ i.isLt), ?_⟩
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hr
      ext i
      have hi : (List.ofFn r)[i.val]'(by simp) = k[i.val]'(hk ▸ i.isLt) := by simp [hr]
      simpa using hi
    · intro hr
      subst hr
      refine List.ext_getElem (by simp [hk]) fun i h1 h2 => ?_
      simp
  rw [hcard]
  simp

private theorem eval_fresh_eq_inv_pow {m : ℕ} {msgOut partner k₀ : List Bool}
    (hk₀ : k₀.length = m) :
    ((BitString.uniformList m).bind fun k =>
      PMF.pure ((encDeliverReply ⟨msgOut, .finished, partner, some k⟩).take
        ((encDeliverReply ⟨msgOut, .finished, partner, some k₀⟩).length + 1) ==
        encDeliverReply ⟨msgOut, .finished, partner, some k₀⟩)) true =
      (2 ^ m : ENNReal)⁻¹ := by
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
    · subst hkeq; simp
    · have hneq : encDeliverReply ⟨msgOut, .finished, partner, some k⟩ ≠
          encDeliverReply ⟨msgOut, .finished, partner, some k₀⟩ := by
        intro h
        have hi := encDeliverReply.injective h
        injection hi with _ _ _ ho
        exact hkeq (Option.some.inj ho)
      rw [beq_false_of_ne hneq]
      simp [hkeq]
  rw [hmap, Cslib.Probability.PMF.map_decide_eq_apply_true, uniformList_apply_of_length hk₀]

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

private theorem eval_predictable_ideal_fresh (P : Protocol) (n : ℕ) (pf : PartnerFunction)
    (user msg msgOut k₀ : List Bool) (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = user ∧ out.key = k₀)
    (hfresh : pf n [.init 0 .left, .deliver 0 msg msgOut .finished] = .fresh) :
    let expected := encDeliverReply ⟨msgOut, .finished, user, some k₀⟩
    let adv := singleDeliverAdv user msg (fun _ => expected.length + 1) (fun _ r => r == expected)
    ProbComp.eval (P.run (some { partner := pf n }) adv n) =
      (BitString.uniformList (P.keyLength n)).bind fun k =>
        PMF.pure ((encDeliverReply ⟨msgOut, .finished, user, some k⟩).take (expected.length + 1) ==
          expected) := by
  intro expected adv
  rw [eval_singleDeliverAdv P user msg huser hmsg]
  dsimp only
  let target : PMF Bool := (BitString.uniformList (P.keyLength n)).bind fun k =>
    PMF.pure ((encDeliverReply ⟨msgOut, .finished, user, some k⟩).take (expected.length + 1) ==
      expected)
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
                    simp only [hfin, hmsgOut, hpart, ↓reduceIte, hfresh, target]
                    simp only [effectiveKey, Challenger.isRegistered, Challenger.isHonest,
                      Challenger.findHonest, beq_self_eq_true, List.find?_cons_of_pos,
                      Option.isSome_some, Bool.true_or, ↓reduceIte, ProbComp.eval_map,
                      BitString.eval_sampleList, PMF.bind_map, Function.comp_def]
                _ = target := by simp [PMF.bind_const]
          _ = target := by simp [PMF.bind_const]
    _ = target := by simp [PMF.bind_const]

private theorem eval_predictable_ideal_other (P : Protocol) (n : ℕ) (pf : PartnerFunction)
    (user partner msg msgOut k₀ : List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner ∧ out.key = k₀)
    (hne : pf n [.init 0 .left, .deliver 0 msg msgOut .finished] ≠ .fresh ∨ partner ≠ user) :
    let expected := encDeliverReply ⟨msgOut, .finished, partner, some k₀⟩
    let adv := singleDeliverAdv user msg (fun _ => expected.length + 1) (fun _ r => r == expected)
    ProbComp.eval (P.run (some { partner := pf n }) adv n) = PMF.pure false := by
  intro expected adv
  rw [eval_singleDeliverAdv P user msg huser hmsg]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun ttp htt =>
    Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun rh hrh =>
    Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun out hout => ?_
  obtain ⟨hfin, hmsgOut, hpart, _⟩ := hstep ttp htt rh hrh out hout
  simp only [hfin, hmsgOut, hpart, ↓reduceIte]
  have heff : ProbComp.eval (effectiveKey P n
      (pf n [.init 0 .left, .deliver 0 msg msgOut .finished]) false
      ⟨user, rh.output, .left, out.state, .finished, partner, out.key, none, none⟩
      ⟨rh.ttp, [⟨user, rh.output⟩], [],
        [⟨user, rh.output, .left, out.state, .finished, partner, out.key, none, none⟩],
        [.init 0 .left, .deliver 0 msg msgOut .finished]⟩) = PMF.pure none := by
    cases hc : pf n [.init 0 .left, .deliver 0 msg msgOut .finished] with
    | vulnerable => simp [effectiveKey, Challenger.isCorrupt, ProbComp.eval_pure]
    | connected peer => cases peer <;> simp [effectiveKey, ProbComp.eval_pure]
    | fresh =>
      rcases hne with hnf | hnp
      · exact (hnf hc).elim
      · have hbeq : (user == partner) = false := beq_false_of_ne hnp.symm
        simp [effectiveKey, Challenger.isRegistered, Challenger.isHonest, Challenger.findHonest,
          Challenger.isCorrupt, hbeq, ProbComp.eval_pure]
  rw [heff, PMF.pure_bind]
  dsimp only [adv, expected]
  exact congrArg PMF.pure take_err_bne_some

private theorem eval_predictable_real (P : Protocol) (n : ℕ)
    (user partner msg msgOut k₀ : List Bool) (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner ∧ out.key = k₀) :
    let expected := encDeliverReply ⟨msgOut, .finished, partner, some k₀⟩
    let adv := singleDeliverAdv user msg (fun _ => expected.length + 1) (fun _ r => r == expected)
    ProbComp.eval (P.run none adv n) = PMF.pure true := by
  intro expected adv
  rw [eval_singleDeliverAdv P user msg huser hmsg]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun ttp htt =>
    Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun rh hrh =>
    Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun out hout => ?_
  obtain ⟨hfin, rfl, rfl, rfl⟩ := hstep ttp htt rh hrh out hout
  dsimp only [adv, expected]
  simp [hfin, List.take_of_length_le]

/-- Exact distinguishing advantage `1 - (2 ^ (P.keyLength n) : ℝ≥0)⁻¹` (`0` at `keyLength n = 0`,
`1/2` at `1`, `3/4` at `2`, ...) when a protocol outputs a predictable key `k₀` for partner `user`
and `pf` classifies the run as `.fresh`. -/
theorem staticAdvantage_singleDeliver_predictableKey_fresh_eq (P : Protocol) (n : ℕ)
    (pf : PartnerFunction) (user msg msgOut k₀ : List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = user ∧ out.key = k₀)
    (hfresh : pf n [.init 0 .left, .deliver 0 msg msgOut .finished] = .fresh) :
    let expected := encDeliverReply ⟨msgOut, .finished, user, some k₀⟩
    let adv := singleDeliverAdv user msg (fun _ => expected.length + 1) (fun _ r => r == expected)
    P.staticAdvantage pf adv n = 1 - (2 ^ (P.keyLength n) : ℝ≥0)⁻¹ := by
  intro expected adv
  have hk₀ : k₀.length = P.keyLength n :=
    predict_step_key_length P n user msg msgOut user k₀ hstep
  have h0 := eval_predictable_real P n user user msg msgOut k₀ huser hmsg hstep
  have h1 := eval_predictable_ideal_fresh P n pf user msg msgOut k₀ huser hmsg hstep hfresh
  have hsucc0 : Game.succProbability (ProbComp.eval (P.run none adv n)) = 1 := by
    rw [h0]; simp [Game.succProbability]
  have hsucc1 : Game.succProbability (ProbComp.eval (P.run (some { partner := pf n }) adv n)) =
      (2 ^ P.keyLength n : ℝ≥0)⁻¹ := by
    rw [h1, Game.succProbability, eval_fresh_eq_inv_pow hk₀]
    rw [ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat]
  rw [Protocol.staticAdvantage, Game.advantage, NNReal.nndist_eq, hsucc0, hsucc1]
  have hinv_le : (2 ^ P.keyLength n : ℝ≥0)⁻¹ ≤ 1 := by
    have hpow : (1 : ℝ≥0) ≤ 2 ^ P.keyLength n := one_le_pow₀ (by norm_num)
    exact inv_le_one_of_one_le₀ hpow
  have hzero : (2 ^ P.keyLength n : ℝ≥0)⁻¹ - 1 = 0 := tsub_eq_zero_of_le hinv_le
  rw [hzero, max_eq_left zero_le]

/-- Across every partner function `pf`, a predictable-key session step on `(user, msg)` admits
a `3`-query distinguisher achieving advantage at least `1 - (2 ^ (P.keyLength n) : ℝ≥0)⁻¹` (exact
`1` unless `partner = user` and `pf` classifies `.fresh`). -/
theorem staticAdvantage_singleDeliver_predictableKey_ge (P : Protocol) (n : ℕ)
    (pf : PartnerFunction) (user partner msg msgOut k₀ : List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner ∧ out.key = k₀) :
    let expected := encDeliverReply ⟨msgOut, .finished, partner, some k₀⟩
    let adv := singleDeliverAdv user msg (fun _ => expected.length + 1) (fun _ r => r == expected)
    1 - (2 ^ (P.keyLength n) : ℝ≥0)⁻¹ ≤ P.staticAdvantage pf adv n := by
  intro expected adv
  by_cases hfp : pf n [.init 0 .left, .deliver 0 msg msgOut .finished] = .fresh ∧ partner = user
  · obtain ⟨hf, hp⟩ := hfp
    subst hp
    exact (staticAdvantage_singleDeliver_predictableKey_fresh_eq P n pf partner msg msgOut k₀
      huser hmsg hstep hf).ge
  · have hne : pf n [.init 0 .left, .deliver 0 msg msgOut .finished] ≠ .fresh ∨ partner ≠ user :=
      not_and_or.mp hfp
    have h0 := eval_predictable_real P n user partner msg msgOut k₀ huser hmsg hstep
    have h1 := eval_predictable_ideal_other P n pf user partner msg msgOut k₀ huser hmsg hstep hne
    have hadv : P.staticAdvantage pf adv n = 1 := by
      rw [Protocol.staticAdvantage, h0, h1, Game.advantage_pure_false, Game.succProbability]
      simp
    rw [hadv]
    exact tsub_le_self

/-- Any predictable-key execution witness at `(n, r)` with
`ε n r < 1 - (2 ^ (P.keyLength n) : ℝ≥0)⁻¹` refutes `P.StaticallySecureWithin pf Within ε` over
arbitrary `{Within}`. -/
theorem not_staticallySecureWithin_of_predictableKey (P : Protocol) (pf : PartnerFunction)
    {Resource : Type*} {Within : ℕ → Resource → Adversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (user partner msg msgOut : List Bool) (k₀ : ℕ → List Bool)
    (hadm : ∃ n r,
      ¬ P.TooLong n user ∧ ¬ P.TooLong n msg ∧
      (∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
        ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
        ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
          out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner ∧ out.key = k₀ n) ∧
      Within n r (singleDeliverAdv user msg
        (fun m => (encDeliverReply ⟨msgOut, .finished, partner, some (k₀ m)⟩).length + 1)
        (fun m r => r == encDeliverReply ⟨msgOut, .finished, partner, some (k₀ m)⟩)) ∧
      ε n r < 1 - (2 ^ (P.keyLength n) : ℝ≥0)⁻¹) :
    ¬ P.StaticallySecureWithin pf Within ε := by
  intro hsec
  rcases hadm with ⟨n, r, huser, hmsg, hstep, hw, hlt⟩
  have hb := hsec n r _ hw
  change P.staticAdvantage pf _ n ≤ ε n r at hb
  have hge := staticAdvantage_singleDeliver_predictableKey_ge P n pf user partner msg msgOut (k₀ n)
    huser hmsg hstep
  exact not_lt_of_ge (hge.trans hb) hlt

/-- Asymptotic `¬ P.StaticallySecure` from a polynomial-time predictable key family `k₀` with
`1 ≤ P.keyLength n` at all large `n` (yielding advantage `≥ 1 / 2` across all `pf`). -/
theorem not_staticallySecure_of_predictableKey (P : Protocol)
    (user partner msg msgOut : List Bool) (k₀ : ℕ → List Bool)
    (hk₀_ppt : ComputableInPolyTime k₀ encUnary encBits)
    (hbound : ∀ n, 1 ≤ P.keyLength n →
      ¬ P.TooLong n user ∧ ¬ P.TooLong n msg ∧
      ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
        ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
        ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
          out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner ∧ out.key = k₀ n)
    (hkl_pos : ∀ᶠ n in Filter.atTop, 1 ≤ P.keyLength n) :
    ¬ P.StaticallySecure := by
  rintro ⟨pf, _, hsec⟩
  let expected : ℕ → List Bool := fun m => encDeliverReply ⟨msgOut, .finished, partner, some (k₀ m)⟩
  let adv :=
    singleDeliverAdv user msg (fun m => (expected m).length + 1) (fun m r => r == expected m)
  have hexp : ComputableInPolyTime expected encUnary encBits := by
    unfold expected; fun_prop
  have hppt : IsOraclePPT encBool adv := by ppt [adv, singleDeliverAdv, expected]
  have hneg := hsec adv hppt
  have hev := (hneg 0).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 2))
  obtain ⟨n, hlt, hn⟩ := (hev.and hkl_pos).exists
  simp only [pow_zero, one_mul] at hlt
  obtain ⟨huser, hmsg, hstep⟩ := hbound n hn
  have hge := staticAdvantage_singleDeliver_predictableKey_ge P n pf user partner msg msgOut (k₀ n)
    huser hmsg hstep
  have hpow : (2 : ℝ≥0) ≤ 2 ^ P.keyLength n := by
    calc (2 : ℝ≥0) = 2 ^ 1 := by simp
      _ ≤ 2 ^ P.keyLength n := pow_le_pow_right₀ (by norm_num) hn
  have hinv : (2 ^ P.keyLength n : ℝ≥0)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hpow
  have hhalf_eq : (1 / 2 : ℝ≥0) = 1 - 2⁻¹ :=
    NNReal.eq (by rw [NNReal.coe_sub (by norm_num)]; norm_num)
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
      · simp [hfin, effectiveKey, ProbComp.eval_pure, PMF.pure_bind]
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
    let errPrefix := encDeliverReply ⟨msgOut, .finished, partner, none⟩
    let adv := singleDeliverAdv user msg (fun _ => errPrefix.length + 1) (fun _ r => r != errPrefix)
    P.idealAdvantage (fun _ => { partner := fun _ => .vulnerable, exposed := fun _ _ => false })
      adv n = 1 := by
  intro errPrefix adv
  have h0 := eval_singleDeliver_real_some P user partner msg msgOut huser hmsg hstep
  have h1 : ProbComp.eval (P.run
      (some { partner := fun _ => .vulnerable, exposed := fun _ _ => false }) adv n) =
      PMF.pure false := by
    rw [eval_singleDeliverAdv P user msg huser hmsg]
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun ttp htt =>
      Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun rh hrh =>
      Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun out hout => ?_
    obtain ⟨hfin, hmsgOut, hpart⟩ := hstep ttp htt rh hrh out hout
    dsimp only [adv, errPrefix]
    simp [hfin, hmsgOut, hpart, effectiveKey, Challenger.isCorrupt, ProbComp.eval_pure,
      List.take_of_length_le]
  rw [Protocol.idealAdvantage, h0, h1, Game.advantage_pure_false, Game.succProbability]
  simp

end Cslib.Crypto.AKE
