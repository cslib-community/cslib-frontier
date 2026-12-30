/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridge
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Simulation
import CslibFrontier.Tactic.SuppCases

/-!
# Unconditional Mode Independence and Static-Bridge Agreement for `adaptiveTypedPushSystem`

This module proves that the two structural consistency properties of the statically typed snapshot
adaptive pull-to-push bridge
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/PullBridge.lean`, advancing `#8377`) hold
**unconditionally at every scheduler fuel `fuel : ℕ`**, with no query-budget
or fuel-threshold hypotheses:

* `eval_exec_adaptiveTypedPushSystem_static_eq_adaptive_of_noCorrupt`:
  when `A.NoNewCorrupt` holds, `.static` and `.adaptive` executions of `adaptiveTypedPushSystem`
  produce identical Boolean output distributions at every `fuel : ℕ`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_adaptiveTypedPushSystem_ofStatic`: for any
  `mode : UC.CorruptionMode`, lifting a static adversary via `UC.AdaptiveAdversary.ofStatic` and a
  static environment via `UC.Environment.toAdaptive` makes `adaptiveTypedPushSystem` agree
  identically with `ucTypedPushSystem P.toStatic A (C κ) Z κ` at every `fuel : ℕ`.

Both proofs construct an exact 1-step `BurstSim ... 1` and apply `eval_run_burst_eq_of_one`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/Simulation.lean`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Probability

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}

/-! ### Shared 1-step lockstep simulation helpers -/

private theorem step_map_eq {N₁ N₂ : Type} [FinEnum N₁] [FinEnum N₂]
    {e₁ e₂ : PortSig} {n₁ : N₁ → PortSig} {n₂ : N₂ → PortSig}
    {S₁ : TypedSystem e₁ n₁} {S₂ : TypedSystem e₂ n₂} {Rel : SysCfg S₁ → SysCfg S₂ → Prop}
    {x₁ : SysCfg S₁} {x₂ : SysCfg S₂} {α β : Type} {m₁ : ProbComp α} {m₂ : ProbComp β}
    {k₁ : α → SysCfg S₁} {k₂ : β → SysCfg S₂} {g : α → β}
    (h₁ : step S₁ x₁.1 x₁.2 = m₁ >>= fun a => pure (k₁ a))
    (h₂ : step S₂ x₂.1 x₂.2 = m₂ >>= fun b => pure (k₂ b))
    (hg : m₂.eval = m₁.eval.map g) (hR : ∀ a ∈ m₁.eval.support, Rel (k₁ a) (k₂ (g a))) :
    BurstStepMatch 1 Rel x₁ x₂ :=
  BurstSim.step_of_eq le_rfl Rel (m₁.eval.map fun a => (k₁ a, k₂ (g a)))
    (fun _ hy => by
      obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
      exact hR a ha)
    (by
      simp only [PMF.map_comp, h₁, ProbComp.eval_bind, ProbComp.eval_pure]
      rfl)
    (by
      simp only [PMF.map_comp, h₂, ProbComp.eval_bind, ProbComp.eval_pure, hg, PMF.bind_map]
      rfl)

private theorem eval_exec_of_step_map {N₁ N₂ : Type} [FinEnum N₁] [FinEnum N₂]
    {e₁ e₂ : PortSig} {n₁ : N₁ → PortSig} {n₂ : N₂ → PortSig}
    {S₁ : TypedSystem e₁ n₁} {S₂ : TypedSystem e₂ n₂} (Rel : SysCfg S₁ → SysCfg S₂ → Prop)
    (hO : ∀ {x₁ x₂}, Rel x₁ x₂ → x₁.1.output = x₂.1.output)
    (hS : ∀ {x₁ x₂}, Rel x₁ x₂ → x₁.1.output = none → BurstStepMatch 1 Rel x₁ x₂)
    (cp : SystemState S₁ → SystemState S₂) (z : List Bool) (fuel : ℕ)
    (hR₀ : ∀ s ∈ (initSystem S₁).eval.support,
      Rel (SchedulerState.initial z, s) (SchedulerState.initial z, cp s))
    (hI : (initSystem S₂).eval = (initSystem S₁).eval.map cp) :
    (exec S₁ z fuel).eval = (exec S₂ z fuel).eval := by
  rw [eval_exec, eval_exec]
  exact congrArg (PMF.map (·.getD false)) (eval_run_burst_eq_of_one ⟨Rel, hO, hS⟩ z fuel
    ⟨(initSystem S₁).eval.map fun s => (s, cp s),
      fun _ hy => by
        obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
        exact hR₀ s hs,
      by
        rw [PMF.map_comp]
        exact PMF.map_id _,
      by
        rw [PMF.map_comp, hI]
        rfl⟩)

private theorem step_halted_map {N₁ N₂ : Type} [FinEnum N₁] [FinEnum N₂]
    {e₁ e₂ : PortSig} {n₁ : N₁ → PortSig} {n₂ : N₂ → PortSig}
    {S₁ : TypedSystem e₁ n₁} {S₂ : TypedSystem e₂ n₂} {Rel : SysCfg S₁ → SysCfg S₂ → Prop}
    {x₁ : SysCfg S₁} {x₂ : SysCfg S₂} {r₁ : N₁} {r₂ : N₂}
    {i₁ : PortInput (n₁ r₁)} {i₂ : PortInput (n₂ r₂)}
    (ho₁ : x₁.1.output = none) (ho₂ : x₂.1.output = none)
    (ht₁ : x₁.1.token = .node r₁ i₁) (ht₂ : x₂.1.token = .node r₂ i₂)
    (hh₁ : r₁ ∈ x₁.1.halted) (hh₂ : r₂ ∈ x₂.1.halted)
    (hR : Rel ({ x₁.1 with token := .env .resume }, x₁.2)
      ({ x₂.1 with token := .env .resume }, x₂.2)) : BurstStepMatch 1 Rel x₁ x₂ :=
  step_map_eq (m₁ := pure ()) (m₂ := pure ()) (g := id)
    (k₁ := fun _ => ({ x₁.1 with token := .env .resume }, x₁.2))
    (k₂ := fun _ => ({ x₂.1 with token := .env .resume }, x₂.2))
    (by
      rw [step_node_of_mem_halted S₁ ho₁ ht₁ hh₁ x₁.2]
      rfl)
    (by
      rw [step_node_of_mem_halted S₂ ho₂ ht₂ hh₂ x₂.2]
      rfl)
    (PMF.map_id _).symm fun _ _ => hR

/-! ### Unconditional mode independence under `NoNewCorrupt` -/

private abbrev AdvNoNew (C₀ : Finset (Fin n)) {S : Type}
    (s : AdaptiveAdvState n In Out NetQ NetR View AdvR S) : Prop :=
  match s with | .idle _ => True | .waiting c => ∀ nr, UC.NoNewCorruptProgram C₀ (c nr)

private abbrev NoCorruptRel (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ)
    (a : SysCfg (adaptiveTypedPushSystem .static P A Z κ))
    (b : SysCfg (adaptiveTypedPushSystem .adaptive P A Z κ)) : Prop :=
  a.1 = b.1 ∧ a.2.env = b.2.env ∧ a.2.node .adv = b.2.node .adv ∧
  a.2.node .proto = b.2.node .proto ∧ (a.2.node .proto).corrupted = A.initial κ ∧
  AdvNoNew (A.initial κ) (a.2.node .adv) ∧
  (match a.1.token with | .node .proto ⟨.netQuery, .corrupt i⟩ => i ∈ A.initial κ | _ => True)

private theorem noCorrupt_adv_step
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) (hno : A.NoNewCorrupt) (κ : ℕ)
    (inp : PortInput (adaptiveAdvSig n In Out NetQ NetR View AdvQ AdvR))
    (s : AdaptiveAdvState n In Out NetQ NetR View AdvR (A.machine κ).State)
    (hC : AdvNoNew (A.initial κ) s)
    {o : PushOutcome (adaptiveAdvSig n In Out NetQ NetR View AdvQ AdvR)}
    {s' : AdaptiveAdvState n In Out NetQ NetR View AdvR (A.machine κ).State}
    (hm : (o, s') ∈ ((adaptiveAdvComp A κ).handle inp s).eval.support) :
    AdvNoNew (A.initial κ) s' ∧
      ∀ x, o = .emit .netQuery x → match x with | .corrupt i => i ∈ A.initial κ | _ => True := by
  have hact : ∀ {prog}, UC.NoNewCorruptProgram (A.initial κ) prog →
      (o, s') ∈ (adaptiveAdvAction (AdvQ := AdvQ) <$> UC.advance prog).eval.support →
      AdvNoNew (A.initial κ) s' ∧
        ∀ x, o = .emit .netQuery x → match x with | .corrupt i => i ∈ A.initial κ | _ => True :=
    fun {prog} hp h => by
      obtain ⟨cs, hcs, heq⟩ := (PMF.mem_support_map_iff ..).mp (ProbComp.eval_map .. ▸ h)
      have hst : ∀ {α : Type} (q : ProbOracleComp (UC.netSpec (UC.AdaptiveNetQ n In NetQ)
            (UC.AdaptiveNetR Out NetR View)) α) {cs}, UC.NoNewCorruptProgram (A.initial κ) q →
          cs ∈ (UC.advance q).eval.support → match cs with
          | UC.CompStep.done _ => True | UC.CompStep.wait nq c =>
              (match nq with | .corrupt i => i ∈ A.initial κ | _ => True) ∧
              ∀ nr, UC.NoNewCorruptProgram (A.initial κ) (c nr) := fun q cs hp₀ hcs₀ => by
        induction q using OracleComp.induction with
        | pure _ =>
          supp_cases hcs₀ [UC.advance_pure]
          trivial
        | query_bind q k ih =>
          obtain ⟨hq₁, hk⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp₀
          rcases q with _ | nq
          · rw [UC.advance_sample, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hcs₀
            exact ih _ (hk _) hcs₀.choose_spec.2
          · rw [UC.advance_query, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hcs₀
            exact hcs₀ ▸ ⟨by cases nq with | corrupt _ => exact hq₁ | _ => trivial, hk⟩
      have hst' := hst prog hp hcs
      cases cs with
      | done _ =>
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨trivial, fun _ h => by cases h⟩
      | wait nq _ =>
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        refine ⟨hst'.2, fun _ h => ?_⟩
        cases h
        cases nq <;> exact hst'.1
  rcases inp with ⟨p, q⟩
  cases p with
  | advQuery => cases s with
    | idle _ => exact hact (hno κ q _) hm
    | waiting _ =>
      supp_cases hm [adaptiveAdvComp]
      exact ⟨hC, fun _ h => by cases h⟩
  | netReply => cases s with
    | idle _ =>
      supp_cases hm [adaptiveAdvComp]
      exact ⟨trivial, fun _ h => by cases h⟩
    | waiting _ => exact hact (hC q) hm

private theorem noCorrupt_step_match
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) (hno : A.NoNewCorrupt)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ)
    {x₁ : SysCfg (adaptiveTypedPushSystem .static P A Z κ)}
    {x₂ : SysCfg (adaptiveTypedPushSystem .adaptive P A Z κ)}
    (hrel : NoCorruptRel P A Z κ x₁ x₂) (ho : x₁.1.output = none) :
    BurstStepMatch 1 (NoCorruptRel P A Z κ) x₁ x₂ := by
  let S₁ := adaptiveTypedPushSystem .static P A Z κ
  let S₂ := adaptiveTypedPushSystem .adaptive P A Z κ
  obtain ⟨hS, hE, hA, hP, hC, hN, hI⟩ := hrel
  have ho₂ : x₂.1.output = none := hS ▸ ho
  have hne : PushRole.adv ≠ .proto := by decide
  cases ht : x₁.1.token with
  | env d =>
    exact step_map_eq (g := id) (step_env S₁ ho ht x₁.2) (step_env S₂ ho₂ (hS ▸ ht) x₂.2)
      (hE ▸ (PMF.map_id _).symm) fun a _ =>
        ⟨hS ▸ rfl, rfl, hA, hP, hC, hN, by
          cases a.1 with
          | decide _ => simp only [SchedulerState.stepEnv, ht]
          | emit q _ => cases q <;> trivial⟩
  | node r inp =>
    by_cases hh : r ∈ x₁.1.halted
    · exact step_halted_map ho ho₂ ht (hS ▸ ht) hh (hS ▸ hh)
        ⟨hS ▸ rfl, hE, hA, hP, hC, hN, trivial⟩
    · cases r with
      | adv =>
        exact step_map_eq (g := id) (step_node_of_not_mem_halted S₁ ho ht hh x₁.2)
          (step_node_of_not_mem_halted S₂ ho₂ (hS ▸ ht) (hS ▸ hh) x₂.2)
          (hA ▸ (PMF.map_id _).symm) fun a ha => by
            obtain ⟨hN', hI'⟩ := noCorrupt_adv_step A hno κ inp _ hN ha
            refine ⟨hS ▸ rfl, hE, rfl, by simpa [hne.symm] using hP,
              by simpa [hne.symm] using hC, by simpa using hN', ?_⟩
            cases h1 : a.1 with
            | yield | halt => trivial
            | emit q m => cases q with
              | advReply => trivial
              | netQuery => cases m with
                | party _ _ | net _ => trivial
                | corrupt i => exact hI' (.corrupt i) h1
      | proto =>
        have hEq : (S₂.comp .proto).handle inp (x₂.2.node .proto) =
            (S₁.comp .proto).handle inp (x₁.2.node .proto) := by
          rw [ht] at hI
          rw [← hP]
          rcases inp with ⟨p, q⟩
          cases p with
          | partyQuery => cases q <;> rfl
          | netQuery => cases q with
            | party _ _ | net _ => rfl
            | corrupt _ => simp only [S₁, S₂, adaptiveTypedPushSystem, execSystem,
                adaptiveProtoComp, adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run,
                hC ▸ hI, ↓reduceIte]
        exact step_map_eq (g := id) (step_node_of_not_mem_halted S₁ ho ht hh x₁.2)
          (step_node_of_not_mem_halted S₂ ho₂ (hS ▸ ht) (hS ▸ hh) x₂.2)
          (by rw [PMF.map_id, hEq]) fun a ha => by
            have hs := support_adaptiveProtoComp_handle .static P κ (A.initial κ) inp _ ha
            refine ⟨hS ▸ rfl, hE, by simpa [hne] using hA, rfl, ?_, by simpa [hne] using hN, ?_⟩
            · simpa using Finset.Subset.antisymm
                (fun i hi => hC ▸ (hs.2.2 i hi).resolve_right fun ⟨h, _⟩ => by cases h)
                (hC ▸ hs.1)
            · cases a.1 with
              | yield | halt => trivial
              | emit q _ => cases q <;> trivial

/-- **Unconditional mode independence without new corruptions**: when `A.NoNewCorrupt` holds,
`.static` and `.adaptive` runs of `adaptiveTypedPushSystem` have identical Boolean output
distributions at every `fuel : ℕ` (with no query-budget or fuel-threshold hypotheses). -/
theorem eval_exec_adaptiveTypedPushSystem_static_eq_adaptive_of_noCorrupt
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) (hno : A.NoNewCorrupt)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (exec (adaptiveTypedPushSystem .static P A Z κ) z fuel).eval =
      (exec (adaptiveTypedPushSystem .adaptive P A Z κ) z fuel).eval :=
  eval_exec_of_step_map (NoCorruptRel P A Z κ) (fun h => congrArg SchedulerState.output h.1)
    (fun hrel ho => noCorrupt_step_match P A hno Z κ hrel ho)
    (fun s => ⟨s.env, fun r => PushRole.casesOn r (s.node .adv) (s.node .proto)⟩) z fuel
    (fun _ hs => by
      supp_cases hs [eval_init_adaptiveTypedPushSystem .static P A Z κ, UC.adaptiveRouter]
      exact ⟨rfl, rfl, rfl, rfl, rfl, trivial, trivial⟩)
    (by
      rw [eval_init_adaptiveTypedPushSystem .static P A Z κ,
        eval_init_adaptiveTypedPushSystem .adaptive P A Z κ]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      rfl)

/-! ### Unconditional static-bridge agreement under `ofStatic` / `toAdaptive` -/

private theorem advance_lift_query {ι₁ ι₂ α β₁ β₂ : Type} {s₁ : OracleSpec ι₁} {s₂ : OracleSpec ι₂}
    (fQ : ∀ q, ProbOracleComp s₂ (s₁ q)) (a₁ : UC.CompStep s₁ α → β₁)
    (a₂ : UC.CompStep s₂ α → β₂) (g : β₁ → β₂) (hd : ∀ a, a₂ (.done a) = g (a₁ (.done a)))
    (hw : ∀ q k, a₂ <$> UC.advance (fQ q >>= fun r =>
        OracleComp.interpret (OracleComp.sumHandler (fun u => OracleComp.query (.inl u)) fQ)
          (k r)) = pure (g (a₁ (.wait q k))))
    (p : ProbOracleComp s₁ α) :
    a₂ <$> UC.advance
        (OracleComp.interpret (OracleComp.sumHandler (fun u => OracleComp.query (.inl u)) fQ) p) =
      g <$> (a₁ <$> UC.advance p) := by
  induction p using OracleComp.induction with
  | pure a => exact congrArg (pure (f := ProbComp)) (hd a)
  | query_bind q k ih =>
    rcases q with u | q'
    · change (a₂ <$> (ProbComp.unifFin u >>= fun a => UC.advance _)) =
        g <$> (a₁ <$> (ProbComp.unifFin u >>= fun a => UC.advance (k a)))
      simp only [map_bind]
      exact bind_congr ih
    · exact hw q' k

private abbrev sLiftE : Option (UCEnvCont n In Out AdvQ AdvR) →
    Option (AdaptiveEnvCont n In Out AdvQ AdvR)
  | none => none
  | some ⟨.inl (i, x), c⟩ => some ⟨.inl (.party i x), fun o => UC.liftPartyQuery (c o)⟩
  | some ⟨.inr a, c⟩ => some ⟨.inr a, fun r => UC.liftPartyQuery (c r)⟩

private abbrev sLiftA {S : Type} : UCAdvState n In Out NetQ NetR AdvR S →
    AdaptiveAdvState n In Out NetQ NetR View AdvR S
  | .idle sA => .idle sA
  | .waiting c => .waiting fun nr => UC.liftStaticNetProgram (c nr.toRoutedNetR)

private abbrev sMapEO : EnvOutcome (ucEnvSig n In Out AdvQ AdvR) →
    EnvOutcome (adaptiveEnvSig n In Out AdvQ AdvR)
  | .decide b => .decide b
  | .emit .advQuery a => .emit .advQuery a
  | .emit .partyQuery m => .emit .partyQuery (.party m.1 m.2)

private abbrev sMapAO : PushOutcome (ucAdvSig n In Out NetQ NetR AdvQ AdvR) →
    PushOutcome (adaptiveAdvSig n In Out NetQ NetR View AdvQ AdvR)
  | .yield => .yield
  | .halt => .halt
  | .emit .advReply r => .emit .advReply r
  | .emit .netQuery (.inl m) => .emit .netQuery (.party m.1 m.2)
  | .emit .netQuery (.inr q) => .emit .netQuery (.net q)

private abbrev sMapPO : PushOutcome (ucProtoSig n In Out NetQ NetR) →
    PushOutcome (adaptiveProtoSig n In Out NetQ NetR View)
  | .yield => .yield
  | .halt => .halt
  | .emit .partyReply y => .emit .partyReply (.party y)
  | .emit .netReply y => .emit .netReply (Sum.elim .party .net y)

private abbrev sMapNO : ∀ {r : PushRole}, PushOutcome (ucNodeSig n In Out NetQ NetR AdvQ AdvR r) →
    PushOutcome (adaptiveNodeSig n In Out NetQ NetR View AdvQ AdvR r)
  | .adv => sMapAO
  | .proto => sMapPO

private abbrev sMapEnvIn : EnvDelivery (ucEnvSig n In Out AdvQ AdvR) →
    EnvDelivery (adaptiveEnvSig n In Out AdvQ AdvR)
  | .start z => .start z
  | .resume => .resume
  | .deliver ⟨.partyReply, y⟩ => .deliver ⟨.partyReply, .party y⟩
  | .deliver ⟨.advReply, y⟩ => .deliver ⟨.advReply, y⟩

private abbrev sMapAdvIn : PortInput (ucAdvSig n In Out NetQ NetR AdvQ AdvR) →
    PortInput (adaptiveAdvSig n In Out NetQ NetR View AdvQ AdvR)
  | ⟨.advQuery, x⟩ => ⟨.advQuery, x⟩
  | ⟨.netReply, y⟩ => ⟨.netReply, Sum.elim .party .net y⟩

private abbrev sMapProtoIn : PortInput (ucProtoSig n In Out NetQ NetR) →
    PortInput (adaptiveProtoSig n In Out NetQ NetR View)
  | ⟨.partyQuery, m⟩ => ⟨.partyQuery, .party m.1 m.2⟩
  | ⟨.netQuery, .inl m⟩ => ⟨.netQuery, .party m.1 m.2⟩
  | ⟨.netQuery, .inr nq⟩ => ⟨.netQuery, .net nq⟩

private abbrev sMapTok :
    ActiveToken (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR) →
    ActiveToken (adaptiveEnvSig n In Out AdvQ AdvR)
      (adaptiveNodeSig n In Out NetQ NetR View AdvQ AdvR)
  | .env d => .env (sMapEnvIn d)
  | .node .adv inp => .node .adv (sMapAdvIn inp)
  | .node .proto inp => .node .proto (sMapProtoIn inp)

private abbrev OfStaticRel (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : ℕ → Finset (Fin n))
    (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ)
    (a : SysCfg (ucTypedPushSystem P.toStatic A (C κ) Z κ))
    (b : SysCfg (adaptiveTypedPushSystem mode P (UC.AdaptiveAdversary.ofStatic A C)
      Z.toAdaptive κ)) : Prop :=
  b.1.output = a.1.output ∧ b.1.halted = a.1.halted ∧ b.1.token = sMapTok a.1.token ∧
  b.2.env = sLiftE a.2.env ∧ b.2.node .adv = sLiftA (a.2.node .adv) ∧
  (b.2.node .proto).corrupted = C κ ∧ (b.2.node .proto).inner = a.2.node .proto

private theorem stepNode_ofStatic_eq {r : PushRole}
    {o₁ : PushOutcome (ucNodeSig n In Out NetQ NetR AdvQ AdvR r)}
    {o₂ : PushOutcome (adaptiveNodeSig n In Out NetQ NetR View AdvQ AdvR r)}
    {ts₁ : SchedulerState (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR)}
    {ts₂ : SchedulerState (adaptiveEnvSig n In Out AdvQ AdvR)
      (adaptiveNodeSig n In Out NetQ NetR View AdvQ AdvR)}
    (hO : ts₂.output = ts₁.output) (hH : ts₂.halted = ts₁.halted) (ho : o₂ = sMapNO o₁) :
    (ts₂.stepNode (adaptiveWiring n In Out NetQ NetR View AdvQ AdvR) r o₂).output =
        (ts₁.stepNode (ucWiring n In Out NetQ NetR AdvQ AdvR) r o₁).output ∧
      (ts₂.stepNode (adaptiveWiring n In Out NetQ NetR View AdvQ AdvR) r o₂).halted =
        (ts₁.stepNode (ucWiring n In Out NetQ NetR AdvQ AdvR) r o₁).halted ∧
      (ts₂.stepNode (adaptiveWiring n In Out NetQ NetR View AdvQ AdvR) r o₂).token =
        sMapTok (ts₁.stepNode (ucWiring n In Out NetQ NetR AdvQ AdvR) r o₁).token := by
  subst ho
  cases r with
  | adv => cases o₁ with
    | yield => exact ⟨hO, hH, rfl⟩
    | halt => exact ⟨hO, congrArg (insert .adv) hH, rfl⟩
    | emit q m => cases q with
      | advReply => exact ⟨hO, hH, rfl⟩
      | netQuery => cases m <;> exact ⟨hO, hH, rfl⟩
  | proto => cases o₁ with
    | yield => exact ⟨hO, hH, rfl⟩
    | halt => exact ⟨hO, congrArg (insert .proto) hH, rfl⟩
    | emit q _ => cases q <;> exact ⟨hO, hH, rfl⟩

private theorem ofStatic_proto_map (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ) (C₀ : Finset (Fin n))
    (inp : PortInput (ucProtoSig n In Out NetQ NetR)) (sP : (P.machine κ).State)
    (rs : UC.AdaptiveRouterState (P.machine κ).State View n) (hc : rs.corrupted = C₀)
    (hin : rs.inner = sP) :
    ∃ g : PushOutcome (ucProtoSig n In Out NetQ NetR) × (P.machine κ).State →
        PushOutcome (adaptiveProtoSig n In Out NetQ NetR View) ×
          UC.AdaptiveRouterState (P.machine κ).State View n,
      ((adaptiveProtoComp mode P κ C₀).handle (sMapProtoIn inp) rs).eval =
        ((ucProtoComp P.toStatic κ C₀).handle inp sP).eval.map g ∧
      ∀ a ∈ ((ucProtoComp P.toStatic κ C₀).handle inp sP).eval.support,
        (g a).1 = sMapPO (View := View) a.1 ∧ (g a).2.corrupted = C₀ ∧ (g a).2.inner = a.2 := by
  subst hin
  let gO : PushOutcome (ucProtoSig n In Out NetQ NetR) →
      PushOutcome (adaptiveProtoSig n In Out NetQ NetR View) := sMapPO
  let gS := fun s' => P.recordSnapshot κ s' rs.corrupted rs.trace
  have hmk : ∀ {α : Type} (c : ProbOracleComp OracleSpec.empty (α × (P.machine κ).State))
      (f₁ : α → PushOutcome (ucProtoSig n In Out NetQ NetR)),
      (Machine.closeProgram c >>= fun y => pure (gO (f₁ y.1), gS y.2)).eval =
        (Machine.closeProgram c >>= fun y => pure (f₁ y.1, y.2)).eval.map (Prod.map gO gS) :=
    fun _ _ => by
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map]
  have hpure : ∀ o, ∃ g, (pure (gO o, rs) : ProbComp _).eval =
      (pure (o, rs.inner) : ProbComp _).eval.map g ∧ ∀ a ∈ (pure (o, rs.inner) :
        ProbComp _).eval.support, (g a).1 = gO a.1 ∧ (g a).2.corrupted = C₀ ∧
        (g a).2.inner = a.2 := fun o =>
    ⟨Prod.map gO fun _ => rs, by simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map],
      fun _ ha => (PMF.mem_support_pure_iff ..).mp (ProbComp.eval_pure .. ▸ ha) ▸ ⟨rfl, hc, rfl⟩⟩
  have hrun : ∀ {β : Type} (q) (f : UC.protocolSpec n In Out NetQ NetR q → β),
      (((P.machine κ).handle q >>= fun a => pure (f a)) rs.inner) =
        ((P.machine κ).handle q).run rs.inner >>= fun a => pure (f a.1, a.2) := fun _ _ => rfl
  dsimp only [ucProtoComp, adaptiveProtoComp, adaptiveClosedProtoComp, UC.corruptRouter,
    UC.adaptiveRouter, UC.routeNet, UC.AdaptiveProtocol.toStatic, sMapProtoIn]
  rcases inp with ⟨p, q⟩
  cases p with
  | partyQuery =>
    rcases q with ⟨i, x⟩
    by_cases hi : i ∈ C₀
    · simp only [StateT.run, hi, hc ▸ hi, ↓reduceIte, Machine.closeProgram_pure,
        bind_pure_comp, map_pure, AdaptivePartyR.ofSpec]
      exact hpure (.emit .partyReply none)
    · refine ⟨Prod.map gO gS, ?_, fun _ _ => ⟨rfl, hc, rfl⟩⟩
      simp only [StateT.run, hi, hc ▸ hi, ↓reduceIte, Machine.closeProgram_bind,
        Machine.closeProgram_pure, bind_assoc, pure_bind, AdaptivePartyR.ofSpec]
      exact hmk _ (fun o => PushOutcome.emit PushProtoOut.partyReply o)
  | netQuery =>
    rcases q with ⟨i, x⟩ | nq
    · by_cases hi : i ∈ C₀
      · refine ⟨Prod.map gO gS, ?_, fun _ _ => ⟨rfl, hc, rfl⟩⟩
        simp only [StateT.run, hi, hc ▸ hi, ↓reduceIte, map_eq_pure_bind,
          Machine.closeProgram_bind, Machine.closeProgram_pure, bind_assoc, pure_bind, hrun]
        exact hmk _ (fun o => PushOutcome.emit PushProtoOut.netReply (.inl o))
      · simp only [StateT.run, hi, hc ▸ hi, ↓reduceIte, Machine.closeProgram_pure,
          bind_pure_comp, map_pure]
        exact hpure (.emit .netReply (.inl none))
    · refine ⟨Prod.map gO gS, ?_, fun _ _ => ⟨rfl, hc, rfl⟩⟩
      simp only [StateT.run, map_eq_pure_bind, Machine.closeProgram_bind,
        Machine.closeProgram_pure, bind_assoc, pure_bind, hrun]
      exact hmk _ (fun r => PushOutcome.emit PushProtoOut.netReply (.inr r))

private theorem ofStatic_env_advance (p : ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool) :
    adaptiveEnvAction <$> UC.advance (UC.liftPartyQuery p) =
      Prod.map sMapEO (sLiftE (n := n) (In := In) (Out := Out) (AdvQ := AdvQ) (AdvR := AdvR)) <$>
        (ucEnvAction <$> UC.advance p) :=
  advance_lift_query
    (s₁ := UC.execSpec n In Out AdvQ AdvR) (s₂ := UC.adaptiveExecSpec n In Out AdvQ AdvR)
    (fun | Sum.inl (i, x) => ProbOracleComp.query (Sum.inl (UC.AdaptivePartyQ.party i x))
         | Sum.inr a => ProbOracleComp.query (Sum.inr a))
    ucEnvAction adaptiveEnvAction (Prod.map sMapEO sLiftE) (fun _ => rfl)
    (fun q _ => by
      cases q <;> simp only [ProbOracleComp.query, ← PFunctor.FreeM.bind_eq_bind] <;> rfl) p

private theorem ofStatic_adv_advance {S : Type}
    (p : ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
      (AdvR × S)) :
    adaptiveAdvAction (AdvQ := AdvQ) <$> UC.advance (UC.liftStaticNetProgram (View := View) p) =
      Prod.map sMapAO (sLiftA (View := View)) <$> (ucAdvAction (AdvQ := AdvQ) <$> UC.advance p) :=
  advance_lift_query
    (s₁ := UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
    (s₂ := UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View))
    (fun | Sum.inl (i, x) => UC.AdaptiveNetR.toRoutedNetR <$>
             ProbOracleComp.query (UC.AdaptiveNetQ.party i x)
         | Sum.inr q => UC.AdaptiveNetR.toRoutedNetR <$>
             ProbOracleComp.query (UC.AdaptiveNetQ.net q))
    (ucAdvAction (AdvQ := AdvQ)) (adaptiveAdvAction (AdvQ := AdvQ))
    (Prod.map sMapAO (sLiftA (View := View))) (fun _ => rfl)
    (fun q _ => by
      cases q <;>
        (simp only [map_eq_pure_bind, ProbOracleComp.query, bind_assoc, pure_bind]
         simp only [← PFunctor.FreeM.bind_eq_bind]
         rfl)) p

private theorem ofStatic_env_step (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : ℕ → Finset (Fin n))
    (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ)
    {x₁ : SysCfg (ucTypedPushSystem P.toStatic A (C κ) Z κ)}
    {x₂ : SysCfg (adaptiveTypedPushSystem mode P (UC.AdaptiveAdversary.ofStatic A C)
      Z.toAdaptive κ)}
    (d : EnvDelivery (ucEnvSig n In Out AdvQ AdvR)) (ht : x₁.1.token = .env d)
    (hrel : OfStaticRel mode P A C Z κ x₁ x₂) (ho : x₁.1.output = none) :
    BurstStepMatch 1 (OfStaticRel mode P A C Z κ) x₁ x₂ := by
  let S₁ := ucTypedPushSystem P.toStatic A (C κ) Z κ
  let S₂ := adaptiveTypedPushSystem mode P (UC.AdaptiveAdversary.ofStatic A C) Z.toAdaptive κ
  obtain ⟨hO, hH, hT, hE, hA, hC, hP⟩ := hrel
  have ht₂ : x₂.1.token = .env (sMapEnvIn d) := hT.trans (congrArg sMapTok ht)
  refine step_map_eq (g := Prod.map sMapEO sLiftE)
    (step_env S₁ ho ht x₁.2) (step_env S₂ (hO.trans ho) ht₂ x₂.2) (by
      rw [hE]
      refine (congrArg ProbComp.eval ?_).trans (ProbComp.eval_map ..)
      match d, x₁.2.env with
      | .start _, _ | .deliver ⟨.partyReply, _⟩, some ⟨.inl _, _⟩
      | .deliver ⟨.advReply, _⟩, some ⟨.inr _, _⟩ => exact ofStatic_env_advance _
      | .resume, none | .resume, some _
      | .deliver ⟨.partyReply, _⟩, none | .deliver ⟨.partyReply, _⟩, some ⟨.inr _, _⟩
      | .deliver ⟨.advReply, _⟩, none | .deliver ⟨.advReply, _⟩, some ⟨.inl _, _⟩ => rfl)
    fun ⟨o, _⟩ _ => by
      cases o with
      | decide _ => exact ⟨rfl, hH, hT, rfl, hA, hC, hP⟩
      | emit q _ => cases q <;> exact ⟨hO, hH, rfl, rfl, hA, hC, hP⟩

private theorem ofStatic_adv_step (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : ℕ → Finset (Fin n))
    (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ)
    {x₁ : SysCfg (ucTypedPushSystem P.toStatic A (C κ) Z κ)}
    {x₂ : SysCfg (adaptiveTypedPushSystem mode P (UC.AdaptiveAdversary.ofStatic A C)
      Z.toAdaptive κ)}
    (inp : PortInput (ucAdvSig n In Out NetQ NetR AdvQ AdvR)) (ht : x₁.1.token = .node .adv inp)
    (hh : PushRole.adv ∉ x₁.1.halted) (hrel : OfStaticRel mode P A C Z κ x₁ x₂)
    (ho : x₁.1.output = none) :
    BurstStepMatch 1 (OfStaticRel mode P A C Z κ) x₁ x₂ := by
  let S₁ := ucTypedPushSystem P.toStatic A (C κ) Z κ
  let S₂ := adaptiveTypedPushSystem mode P (UC.AdaptiveAdversary.ofStatic A C) Z.toAdaptive κ
  obtain ⟨hO, hH, hT, hE, hA, hC, hP⟩ := hrel
  have hne : PushRole.adv ≠ .proto := by decide
  have ht₂ : x₂.1.token = .node .adv (sMapAdvIn inp) := hT.trans (congrArg sMapTok ht)
  refine step_map_eq (g := Prod.map sMapAO sLiftA)
    (step_node_of_not_mem_halted S₁ ho ht hh x₁.2)
    (step_node_of_not_mem_halted S₂ (hO.trans ho) ht₂ (hH ▸ hh) x₂.2) (by
      rw [hA]
      refine (congrArg ProbComp.eval ?_).trans (ProbComp.eval_map ..)
      rcases inp with ⟨q, m⟩
      cases q with
      | advQuery => cases x₁.2.node .adv with
        | idle _ => exact ofStatic_adv_advance _
        | waiting _ => rfl
      | netReply => cases x₁.2.node .adv with
        | idle _ => cases m <;> rfl
        | waiting _ => cases m <;> exact ofStatic_adv_advance _)
    fun ⟨o, sA'⟩ _ =>
      have ⟨hO', hH', hT'⟩ := stepNode_ofStatic_eq (r := .adv) hO hH rfl
      ⟨hO', hH', hT', hE,
        (SystemState.updateNode_node_self x₂.2 .adv _).trans
          (congrArg sLiftA (SystemState.updateNode_node_self x₁.2 .adv sA').symm),
        (congrArg UC.AdaptiveRouterState.corrupted
          (SystemState.updateNode_node_ne x₂.2 hne.symm _)).trans hC,
        (congrArg UC.AdaptiveRouterState.inner
          (SystemState.updateNode_node_ne x₂.2 hne.symm _)).trans
          (hP.trans (SystemState.updateNode_node_ne x₁.2 hne.symm sA').symm)⟩

private theorem ofStatic_step_match (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : ℕ → Finset (Fin n))
    (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ)
    {x₁ : SysCfg (ucTypedPushSystem P.toStatic A (C κ) Z κ)}
    {x₂ : SysCfg (adaptiveTypedPushSystem mode P (UC.AdaptiveAdversary.ofStatic A C)
      Z.toAdaptive κ)}
    (hrel : OfStaticRel mode P A C Z κ x₁ x₂) (ho : x₁.1.output = none) :
    BurstStepMatch 1 (OfStaticRel mode P A C Z κ) x₁ x₂ := by
  let S₁ := ucTypedPushSystem P.toStatic A (C κ) Z κ
  let S₂ := adaptiveTypedPushSystem mode P (UC.AdaptiveAdversary.ofStatic A C) Z.toAdaptive κ
  cases ht : x₁.1.token with
  | env d => exact ofStatic_env_step mode P A C Z κ d ht hrel ho
  | node r inp =>
    obtain ⟨hO, hH, hT, hE, hA, hC, hP⟩ := hrel
    have ho₂ : x₂.1.output = none := hO.trans ho
    by_cases hh : r ∈ x₁.1.halted
    · have ht₂ : ∃ i₂, x₂.1.token = .node r i₂ := by
        cases r <;> exact ⟨_, hT.trans (congrArg sMapTok ht)⟩
      exact step_halted_map ho ho₂ ht ht₂.choose_spec hh (hH ▸ hh) ⟨hO, hH, rfl, hE, hA, hC, hP⟩
    · cases r with
      | adv => exact ofStatic_adv_step mode P A C Z κ inp ht hh ⟨hO, hH, hT, hE, hA, hC, hP⟩ ho
      | proto =>
        have hne : PushRole.adv ≠ .proto := by decide
        have ht₂ : x₂.1.token = .node .proto (sMapProtoIn inp) := hT.trans (congrArg sMapTok ht)
        obtain ⟨g, hg, hR⟩ := ofStatic_proto_map mode P κ (C κ) inp _ _ hC hP
        refine step_map_eq (g := g) (step_node_of_not_mem_halted S₁ ho ht hh x₁.2)
          (step_node_of_not_mem_halted S₂ ho₂ ht₂ (hH ▸ hh) x₂.2)
          (by
            dsimp only [S₁, S₂, ucTypedPushSystem, adaptiveTypedPushSystem, execSystem,
              UC.AdaptiveAdversary.ofStatic]
            convert hg
            exact Iff.rfl)
          fun ⟨o, s'⟩ ha =>
            have ⟨hoE, hC', hP'⟩ := hR (o, s') ha
            have ⟨hO', hH', hT'⟩ := stepNode_ofStatic_eq (r := .proto) hO hH hoE
            ⟨hO', hH', hT', hE,
              (SystemState.updateNode_node_ne x₂.2 hne _).trans
                (hA.trans (congrArg sLiftA (SystemState.updateNode_node_ne x₁.2 hne _).symm)),
              (congrArg UC.AdaptiveRouterState.corrupted
                (SystemState.updateNode_node_self x₂.2 .proto _)).trans hC',
              (congrArg UC.AdaptiveRouterState.inner
                (SystemState.updateNode_node_self x₂.2 .proto _)).trans
                (hP'.trans (SystemState.updateNode_node_self x₁.2 .proto s').symm)⟩

private theorem ofStatic_init_eq (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : ℕ → Finset (Fin n))
    (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ) :
    (initSystem (adaptiveTypedPushSystem mode P (UC.AdaptiveAdversary.ofStatic A C)
        Z.toAdaptive κ)).eval =
      (initSystem (ucTypedPushSystem P.toStatic A (C κ) Z κ)).eval.map fun st =>
        SystemState.mk
          (S := adaptiveTypedPushSystem mode P (UC.AdaptiveAdversary.ofStatic A C) Z.toAdaptive κ)
          none fun i => PushRole.casesOn i (sLiftA (st.node .adv))
            { inner := st.node .proto, corrupted := C κ
              trace := fun j => [P.view κ j (st.node .proto)] } := by
  let S₁ := ucTypedPushSystem P.toStatic A (C κ) Z κ
  let S₂ := adaptiveTypedPushSystem mode P (UC.AdaptiveAdversary.ofStatic A C) Z.toAdaptive κ
  rw [show (initSystem S₁).eval = _ from eval_init_execSystem ..,
    show (initSystem S₂).eval = _ from eval_init_adaptiveTypedPushSystem ..]
  simp only [ucEnvComp, ucAdvComp, ucProtoComp, UC.AdaptiveProtocol.toStatic, UC.corruptRouter,
    UC.adaptiveRouter, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    PMF.pure_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  refine Eq.trans ?_ (PMF.map_bind _ _ _).symm
  refine congrArg (A κ (C κ)).init.eval.bind (funext fun sA => ?_)
  have h1 : PMF.map (fun sP =>
        SystemState.mk (S := S₂) none fun i =>
          PushRole.casesOn i (AdaptiveAdvState.idle sA) sP)
      ((P.machine κ).init.eval.bind fun a => PMF.pure
        { inner := P.applyInitialCorruptions κ (C κ) a, corrupted := C κ
          trace := fun j => [P.view κ j (P.applyInitialCorruptions κ (C κ) a)] }) =
      (P.machine κ).init.eval.bind fun a => PMF.pure
        (SystemState.mk (S := S₂) none fun i =>
          PushRole.casesOn i (AdaptiveAdvState.idle sA)
            { inner := P.applyInitialCorruptions κ (C κ) a, corrupted := C κ
              trace := fun j => [P.view κ j (P.applyInitialCorruptions κ (C κ) a)] }) := by
    rw [PMF.map_bind]
    exact congrArg _ (funext fun _ => PMF.pure_map _ _)
  have h2 := (PMF.map_comp
    (fun x => SystemState.mk (S := S₁) none fun i =>
      PushRole.casesOn i (UCAdvState.idle sA) (P.applyInitialCorruptions κ (C κ) x))
    (P.machine κ).init.eval
    (fun st => SystemState.mk (S := S₂) none fun i =>
      PushRole.casesOn i (sLiftA (st.node .adv))
        { inner := st.node .proto, corrupted := C κ
          trace := fun j => [P.view κ j (st.node .proto)] })).symm
  exact h1.trans ((PMF.bind_pure_comp _ _).trans
    ((congrArg (fun f => PMF.map f (P.machine κ).init.eval)
      (funext fun _ => congrArg (SystemState.mk (S := S₂) none)
        (funext fun r => by cases r <;> rfl))).trans h2))

/-- **Unconditional static-bridge consistency**: for any `mode : UC.CorruptionMode`, lifting a
static adversary `A` via `UC.AdaptiveAdversary.ofStatic` and a static environment `Z` via
`UC.Environment.toAdaptive` makes `adaptiveTypedPushSystem` agree identically with
`ucTypedPushSystem P.toStatic A (C κ) Z κ` at every `fuel : ℕ` (with no query-budget or
fuel-threshold hypotheses). -/
theorem eval_exec_adaptiveTypedPushSystem_ofStatic
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : ℕ → Finset (Fin n))
    (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (exec (adaptiveTypedPushSystem mode P (UC.AdaptiveAdversary.ofStatic A C)
        Z.toAdaptive κ) z fuel).eval =
      (exec (ucTypedPushSystem P.toStatic A (C κ) Z κ) z fuel).eval :=
  (eval_exec_of_step_map (OfStaticRel mode P A C Z κ) (fun h => h.1.symm)
    (fun hrel ho => ofStatic_step_match mode P A C Z κ hrel ho)
    (fun st => ⟨none, fun i => PushRole.casesOn i (sLiftA (st.node .adv))
      { inner := st.node .proto, corrupted := C κ
        trace := fun j => [P.view κ j (st.node .proto)] }⟩) z fuel
    (fun _ hst => by
      rw [show (initSystem (ucTypedPushSystem P.toStatic A (C κ) Z κ)).eval = _ from
        eval_init_execSystem ..] at hst
      supp_cases hst [ucEnvComp]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (ofStatic_init_eq mode P A C Z κ)).symm

end Cslib.Crypto.Protocols.UC.TypedPush
