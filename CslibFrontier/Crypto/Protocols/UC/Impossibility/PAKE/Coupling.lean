/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.Defs
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.RealExec
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Ideal `C = {1}` Matching Upper Bound for UC PAKE

This module proves `succProbability_exec_fpake_pakeMatchEnv_le`, bounding ideal `C = {1}`
`pakeMatchEnv` success against simulator `S1` by real `C = {0}` `pakeExtractEnv` success plus
`epsKey`.

All theorems are original library infrastructure (`sources := []`) in the statistical,
unbounded-local-computation, static-corruption, call-bounded, pull-based UC port model.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKE.succProbability_exec_fpake_pakeMatchEnv_le`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework.
-/

namespace Cslib.Crypto.Protocols.UC.PAKE

open Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

section IdealMatchBound
variable {State0 State1 Msg Key : Type}

private def pakeMatchTail [DecidableEq Key] (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (sid : PAKESessionId) (κ : ℕ) (rem t : ℕ) (st₁ : State1) :
    ProbOracleComp (execSpec 2 PAKEInput (PAKEOutput Key)
      (RoutedNetQ 2 PAKEInput (PlainPAKENetQ Msg))
      (RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg))) Bool := do
  match ← pakeMatchLoop prot κ rem t st₁ with
  | some st₁' =>
    let out₀ ← queryParty 0 (.poll sid)
    let k₁? ← ProbOracleComp.sample (prot.finish1 κ st₁')
    return match k₁?, out₀ with | some k₁, some (.key k₀) => decide (k₀ = k₁) | _, _ => false
  | none => return false

private noncomputable def matchNoGuessStep (sid : PAKESessionId) (pw : List Bool)
    (prot : PlainPAKEProtocol State0 State1 Msg Key) (S₁ : PlainPAKESim Msg Key) (κ : ℕ)
    (t : ℕ) (st₁ : State1)
    (tail : ℕ → State1 → (S₁ κ {1}).State → (PAKEStatus × Bool × Bool) → PMF Bool)
    (x : RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg) × (S₁ κ {1}).State)
    (y : PAKEStatus × Bool × Bool) : PMF Bool :=
  match x.1 with
  | .inr (.msg0 (some m₀)) => (prot.step1 κ t st₁ m₀).eval.bind fun (m₁, st₁') =>
      (ProbOracleComp.runWith (fun q z => PMF.pure (noGuess1Step sid pw q z))
        (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run x.2) y).bind fun ((_, stS''), z'') =>
        tail (t + 1) st₁' stS'' z''
  | _ => PMF.pure y.2.2

private noncomputable def matchNoGuessTail (sid : PAKESessionId) (pw : List Bool)
    (prot : PlainPAKEProtocol State0 State1 Msg Key) (S₁ : PlainPAKESim Msg Key) (κ : ℕ) :
    ℕ → ℕ → State1 → (S₁ κ {1}).State → (PAKEStatus × Bool × Bool) → PMF Bool
  | 0, _, _, _, (_, _, hit) => PMF.pure hit
  | rem + 1, t, st₁, stS, x =>
    (ProbOracleComp.runWith (fun q y => PMF.pure (noGuess1Step sid pw q y))
      (((S₁ κ {1}).handle (.inr .readMsg0)).run stS) x).bind fun (z, y) =>
      matchNoGuessStep sid pw prot S₁ κ t st₁ (matchNoGuessTail sid pw prot S₁ κ rem) z y

private theorem matchNoGuessStep_hit (sid : PAKESessionId) (pw : List Bool)
    (prot : PlainPAKEProtocol State0 State1 Msg Key) (S₁ : PlainPAKESim Msg Key) (κ t : ℕ)
    (st₁ : State1) (tail : ℕ → State1 → (S₁ κ {1}).State → (PAKEStatus × Bool × Bool) → PMF Bool)
    (htail : ∀ t' st₁' stS' s' c', tail t' st₁' stS' (s', c', true) = PMF.pure true)
    (x : RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg) × (S₁ κ {1}).State)
    (s' : PAKEStatus) (c' : Bool) :
    matchNoGuessStep sid pw prot S₁ κ t st₁ tail x (s', c', true) = PMF.pure true := by
  rcases x with ⟨r₀, stS'⟩
  rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩ <;> try rfl
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun (m₁, st₁') _ => ?_).trans
    (PMF.bind_const _ _)
  exact noGuess1_bind_hit sid pw _ s' c'
    (fun (w : RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg) × (S₁ κ {1}).State) z =>
      tail (t + 1) st₁' w.2 z)
    fun ⟨_, stS''⟩ s'' c'' => htail (t + 1) st₁' stS'' s'' c''

private theorem matchNoGuessStep_int (sid : PAKESessionId) (pw : List Bool)
    (prot : PlainPAKEProtocol State0 State1 Msg Key) (S₁ : PlainPAKESim Msg Key) (κ t : ℕ)
    (st₁ : State1) (tail : ℕ → State1 → (S₁ κ {1}).State → (PAKEStatus × Bool × Bool) → PMF Bool)
    (htail : ∀ t' st₁' stS' c', tail t' st₁' stS' (.interrupted, c', false) = PMF.pure false)
    (x : RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg) × (S₁ κ {1}).State) (c' : Bool) :
    matchNoGuessStep sid pw prot S₁ κ t st₁ tail x (.interrupted, c', false) = PMF.pure false := by
  rcases x with ⟨r₀, stS'⟩
  rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩ <;> try rfl
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun (m₁, st₁') _ =>
    (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun ((_, stS''), s'', c'', h'') hx =>
      by rcases (noGuess1_status_mono sid pw _ .interrupted c' false _ hx).2 rfl with ⟨hs, hh⟩
         subst hs
         subst hh
         exact htail (t + 1) st₁' stS'' c'').trans (PMF.bind_const _ _)).trans
    (PMF.bind_const _ _)

private theorem matchNoGuessTail_hit (sid : PAKESessionId) (pw : List Bool)
    (prot : PlainPAKEProtocol State0 State1 Msg Key) (S₁ : PlainPAKESim Msg Key) (κ : ℕ) :
    ∀ rem t st₁ stS s c,
      matchNoGuessTail sid pw prot S₁ κ rem t st₁ stS (s, c, true) = PMF.pure true
  | 0, _, _, _, _, _ => rfl
  | rem + 1, t, st₁, _, s, c =>
    noGuess1_bind_hit sid pw _ s c _ fun x s' c' =>
      matchNoGuessStep_hit sid pw prot S₁ κ t st₁ _
        (matchNoGuessTail_hit sid pw prot S₁ κ rem) x s' c'

private theorem matchNoGuessTail_int (sid : PAKESessionId) (pw : List Bool)
    (prot : PlainPAKEProtocol State0 State1 Msg Key) (S₁ : PlainPAKESim Msg Key) (κ : ℕ) :
    ∀ rem t st₁ stS c,
      matchNoGuessTail sid pw prot S₁ κ rem t st₁ stS (.interrupted, c, false) = PMF.pure false
  | 0, _, _, _, _ => rfl
  | rem + 1, t, st₁, stS, c =>
    (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun (x, s', c', h') hx => by
      rcases (noGuess1_status_mono sid pw _ .interrupted c false _ hx).2 rfl with ⟨hs, hh⟩
      subst hs
      subst hh
      exact matchNoGuessStep_int sid pw prot S₁ κ t st₁ _
        (matchNoGuessTail_int sid pw prot S₁ κ rem) x c').trans (PMF.bind_const _ _)

private theorem runWith_fpake_sample_bind {α β : Type} (sampleKey : ℕ → ProbComp Key)
    (S₁ : PlainPAKESim Msg Key) (κ : ℕ) (p : ProbComp α)
    (cont : α → ProbOracleComp (execSpec 2 PAKEInput (PAKEOutput Key)
      (RoutedNetQ 2 PAKEInput (PlainPAKENetQ Msg))
      (RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg))) β)
    (sA : (liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) (S₁ κ {1})).State)
    (sF : PAKEState Key) :
    PMF.map (fun x => x.1.1) (ProbOracleComp.runWith (fpakeRouterStep sampleKey {1})
      ((liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) (S₁ κ {1})).runFrom
        (ProbOracleComp.sample p >>= cont) sA) sF) =
    p.eval.bind fun a => PMF.map (fun x => x.1.1)
      (ProbOracleComp.runWith (fpakeRouterStep sampleKey {1})
        ((liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) (S₁ κ {1})).runFrom
          (cont a) sA) sF) := by
  let M := liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) (S₁ κ {1})
  rw [Machine.runFrom_bind M, Machine.runFrom_sample M, ProbOracleComp.runWith_bind]
  simp only [map_eq_bind_pure_comp, Function.comp_def, ProbOracleComp.runWith_sample_bind,
    ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.map_bind, PMF.bind_bind]
  rfl

private theorem pakeMatchTail_step [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key) (sampleKey : ℕ → ProbComp Key)
    (sid : PAKESessionId) (S₁ : PlainPAKESim Msg Key) (κ : ℕ)
    (rem t : ℕ) (st₁ : State1) (stS : (S₁ κ {1}).State) (sF : PAKEState Key) :
    (Machine.closeEval ((execMachine (fpake sampleKey).toProtocol S₁ κ {1}).runFrom
      (pakeMatchTail prot sid κ (rem + 1) t st₁) (stS, sF))).map Prod.fst =
    (ProbOracleComp.runWith (fpakeNetStep sampleKey {1})
      (((S₁ κ {1}).handle (.inr .readMsg0)).run stS) sF).bind fun ((r₀, stS'), sF') =>
      match r₀ with
      | .inr (.msg0 (some m₀)) =>
        (prot.step1 κ t st₁ m₀).eval.bind fun (m₁, st₁') =>
          (ProbOracleComp.runWith (fpakeNetStep sampleKey {1})
            (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run stS') sF').bind
            fun ((_, stS''), sF'') =>
            (Machine.closeEval ((execMachine (fpake sampleKey).toProtocol S₁ κ {1}).runFrom
              (pakeMatchTail prot sid κ rem (t + 1) st₁') (stS'', sF''))).map Prod.fst
      | _ => PMF.pure false := by
  let M := liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) (S₁ κ {1})
  refine (execMachine_fpake_runFrom_map sampleKey S₁ κ {1}
    (pakeMatchTail prot sid κ (rem + 1) t st₁) stS sF Prod.fst).trans ?_
  have hq : ∀ (q : PlainPAKENetQ Msg) cont (stS0 : (S₁ κ {1}).State) sF0,
      PMF.map (fun x => x.1.1) (ProbOracleComp.runWith (fpakeRouterStep sampleKey {1})
        (M.runFrom (queryAdv (.inr q) >>= cont) stS0) sF0) =
      (ProbOracleComp.runWith (fpakeNetStep sampleKey {1})
        (((S₁ κ {1}).handle (.inr q)).run stS0) sF0).bind fun ((r, stS'), sF') =>
        PMF.map (fun x => x.1.1) (ProbOracleComp.runWith (fpakeRouterStep sampleKey {1})
          (M.runFrom (cont r) stS') sF') := fun q cont stS0 sF0 => by
    let sA0 : M.State := stS0
    rw [show M.runFrom (queryAdv (.inr q) >>= cont) sA0 = _ from Machine.runFrom_bind M _ _ sA0,
      Machine.runFrom_query M,
      show (M.handle (.inr (.inr q))).run sA0 = _ from
        liftAdversary_handle_inr (n := 2) (S₁ κ {1}) (.inr q) stS0]
    refine (congrArg (PMF.map fun (x : (Bool × M.State) × PAKEState Key) => x.1.1)
      (ProbOracleComp.runWith_bind _ _ _ sF0)).trans ?_
    change PMF.map (fun (x : (Bool × M.State) × PAKEState Key) => x.1.1)
      ((ProbOracleComp.runWith (fpakeRouterStep sampleKey {1})
        (liftNet (((S₁ κ {1}).handle (.inr q)).run stS0)) sF0).bind _) = _
    rw [runWith_fpake_inr sampleKey {1} _ sF0]
    exact PMF.map_bind _ _ _
  rw [show pakeMatchTail prot sid κ (rem + 1) t st₁ = queryAdv (.inr .readMsg0) >>= fun
        | .inr (.msg0 (some m₀)) => ProbOracleComp.sample (prot.step1 κ t st₁ m₀) >>= fun y =>
            queryAdv (.inr (.deliverTo0 y.1)) >>= fun _ => pakeMatchTail prot sid κ rem (t + 1) y.2
        | _ => pure false by
    simp only [pakeMatchTail, pakeMatchLoop, bind_assoc]
    exact congrArg (queryAdv _ >>= ·) (funext fun r₀ => by
      rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩ <;> simp only [pure_bind, bind_assoc])]
  refine (hq .readMsg0 _ stS sF).trans (congrArg (PMF.bind _) (funext fun ⟨⟨r₀, stS'⟩, sF'⟩ => ?_))
  rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩
  case inr.msg0.some =>
    refine (runWith_fpake_sample_bind sampleKey S₁ κ (prot.step1 κ t st₁ m₀) _ stS' sF').trans ?_
    exact congrArg (PMF.bind _) (funext fun ⟨m₁, st₁'⟩ => (hq (.deliverTo0 m₁) _ stS' sF').trans
      (congrArg (PMF.bind _) (funext fun ⟨⟨_, stS''⟩, sF''⟩ =>
        (execMachine_fpake_runFrom_map sampleKey S₁ κ {1}
          (pakeMatchTail prot sid κ rem (t + 1) st₁') stS'' sF'' Prod.fst).symm)))
  all_goals
    let sA' : M.State := stS'
    change PMF.map (fun x => x.1.1) (ProbOracleComp.runWith (fpakeRouterStep sampleKey {1})
      (M.runFrom (pure false) sA') sF') = PMF.pure false
    rw [Machine.runFrom_pure M, ProbOracleComp.runWith_pure, PMF.pure_map]

private theorem pakeMatchTail_zero_le [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key) (sampleKey : ℕ → ProbComp Key)
    (sid : PAKESessionId) (pw : List Bool) (S₁ : PlainPAKESim Msg Key) (κ : ℕ)
    {εKey : ℝ≥0} (hKey : ∀ k, (sampleKey κ).eval k ≤ εKey)
    (t : ℕ) (st₁ : State1) (stS : (S₁ κ {1}).State) (s0 : PAKEStatus) (c0 : Bool) :
    ((hydrate0 sampleKey κ sid pw (s0, c0)).bind fun sF =>
      (Machine.closeEval ((execMachine (fpake sampleKey).toProtocol S₁ κ {1}).runFrom
        (pakeMatchTail prot sid κ 0 t st₁) (stS, sF))).map Prod.fst) true ≤ εKey := by
  let M := liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) (S₁ κ {1})
  have hpoll : ∀ sF : PAKEState Key,
      (Machine.closeEval ((execMachine (fpake sampleKey).toProtocol S₁ κ {1}).runFrom
        (pakeMatchTail prot sid κ 0 t st₁) (stS, sF))).map Prod.fst =
      (prot.finish1 κ st₁).eval.bind fun k₁? =>
        PMF.pure (match k₁?, (fpakeOnInput 0 (.poll sid) sF).1 with
          | some k₁, some (.key k₀) => decide (k₀ = k₁) | _, _ => false) := fun sF => by
    refine (execMachine_fpake_runFrom_map sampleKey S₁ κ {1}
      (pakeMatchTail prot sid κ 0 t st₁) stS sF Prod.fst).trans ?_
    let sA : M.State := stS
    change PMF.map (fun x => x.1.1) (ProbOracleComp.runWith (fpakeRouterStep sampleKey {1})
      (M.runFrom (queryParty 0 (.poll sid) >>= fun out₀ =>
        ProbOracleComp.sample (prot.finish1 κ st₁) >>= fun k₁? =>
          pure (match k₁?, out₀ with
            | some k₁, some (.key k₀) => decide (k₀ = k₁) | _, _ => false)) sA) sF) = _
    rw [Machine.runFrom_bind M, Machine.runFrom_query M,
      show (M.handle (.inl (0, .poll sid))).run sA =
          (fun a => (a, sA)) <$> ProbOracleComp.query (Sum.inl (0, PAKEInput.poll sid)) from
        liftAdversary_handle_inl (S₁ κ {1}) (0, PAKEInput.poll sid) stS]
    simp only [Machine.runFrom_bind, Machine.runFrom_sample, Machine.runFrom_pure,
      map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    have hq0 : fpakeRouterStep sampleKey {1} (.inl (0, .poll sid)) sF =
        PMF.pure ((fpakeOnInput 0 (.poll sid) sF).1, sF) := by
      simp only [fpakeRouterStep, fpakeOnInput, PAKEState.isCorrupt]
      cases sF.corrupt0 <;> cases sF.getRecord 0 sid <;> rfl
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hq0, PMF.pure_bind,
      ProbOracleComp.runWith_sample_bind]
    simp only [ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
  simp_rw [hpoll, hydrate0, PMF.bind_map]
  cases c0
  · simp [hydrateKey0, fpakeOnInput, mkState0, PAKEState.isCorrupt, PAKEState.getRecord,
      PMF.bind_const]
  · simp only [hydrateKey0, ↓reduceIte, PMF.bind_map, Function.comp_def]
    pmf_hoist (prot.finish1 κ st₁).eval
    refine PMF.bind_apply_le_on_support _ fun k₁? _ => ?_
    cases k₁? <;> [simp; simpa [fpakeOnInput, mkState0, PAKEState.isCorrupt, PAKEState.getRecord,
      PMF.bind_apply, eq_comm] using hKey _]

private theorem supp_fpakeNetStep_mkState0 (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (pw : List Bool) (s0 : PAKEStatus) (k? : Option Key)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
    {x : RoutedNetR (PAKEOutput Key) PAKEBackR × PAKEState Key}
    (hx : x ∈ (fpakeNetStep sampleKey {1} q (mkState0 κ sid pw s0 k?)).support) :
    ∃ s' k'?, x.2 = mkState0 κ sid pw s' k'? := by
  have ne0 : ∀ {sid' : PAKESessionId} {p : Fin 2}, ¬ (p = 0 ∧ sid' = sid) →
      ({ party := p, sid := sid' } : PAKESessionKey) ≠ { party := 0, sid := sid } :=
    fun h heq => h ⟨congrArg PAKESessionKey.party heq, congrArg PAKESessionKey.sid heq⟩
  rcases q with ⟨i, _⟩ | bq
  · fin_cases i <;>
      (simp only [fpakeNetStep, fpakeRouterStep, fpakeOnInput, mkState0, PAKEState.isCorrupt,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Finset.mem_singleton, Fin.reduceEq,
          ↓reduceIte] at hx
       supp_cases hx
       exact ⟨s0, k?, rfl⟩)
  · simp only [fpakeNetStep, fpakeRouterStep] at hx
    supp_cases hx with ⟨w, hw, rfl⟩
    cases bq with
    | listSessions | readSession _ _ =>
      simp only [fpakeOnBackdoor] at hw
      supp_cases hw
      exact ⟨s0, k?, rfl⟩
    | testPwd sid' p g =>
      by_cases h : p = 0 ∧ sid' = sid
      · rcases h with ⟨rfl, rfl⟩
        simp only [fpakeOnBackdoor, mkState0, PAKEState.getRecord, List.lookup,
          beq_self_eq_true] at hw
        cases k?
        · simp only [Option.isNone_none, Bool.and_true] at hw
          split_ifs at hw with hs hg
          · supp_cases hw
            exact ⟨.compromised, none, by
              simp [mkState0, PAKEState.setRecord, Cslib.ForMathlib.List.upsertAssoc]⟩
          · supp_cases hw
            exact ⟨.interrupted, none, by
              simp [mkState0, PAKEState.setRecord, Cslib.ForMathlib.List.upsertAssoc]⟩
          · supp_cases hw
            exact ⟨s0, none, rfl⟩
        · simp only [Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hw
          supp_cases hw
          exact ⟨s0, some _, rfl⟩
      · simp only [fpakeOnBackdoor, mkState0, PAKEState.getRecord, List.lookup,
          beq_false_of_ne (ne0 h)] at hw
        supp_cases hw
        exact ⟨s0, k?, rfl⟩
    | newKey sid' p chosen? =>
      by_cases h : p = 0 ∧ sid' = sid
      · rcases h with ⟨rfl, rfl⟩
        simp only [fpakeOnBackdoor, mkState0, PAKEState.getRecord, List.lookup,
          beq_self_eq_true] at hw
        cases k?
        · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hw
          cases s0 <;> cases chosen? <;>
            (simp only [PAKEState.freshPartnerKey, PAKEState.isCorrupt, partner_zero, Fin.isValue,
                Fin.reduceEq, ↓reduceIte, PAKEState.setRecord,
                Cslib.ForMathlib.List.upsertAssoc] at hw
             supp_cases hw
             exact ⟨_, some _, rfl⟩)
        · simp only [Option.isSome_some, ↓reduceIte] at hw
          supp_cases hw
          exact ⟨s0, some _, rfl⟩
      · simp only [fpakeOnBackdoor, mkState0, PAKEState.getRecord, List.lookup,
          beq_false_of_ne (ne0 h)] at hw
        supp_cases hw
        exact ⟨s0, k?, rfl⟩

private theorem supp_runWith_fpakeNetStep_mkState0 {α : Type} (sampleKey : ℕ → ProbComp Key)
    (κ : ℕ) (sid : PAKESessionId) (pw : List Bool)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α) :
    ∀ s0 k? {x : α × PAKEState Key},
      x ∈ (ProbOracleComp.runWith (fpakeNetStep sampleKey {1}) prog
        (mkState0 κ sid pw s0 k?)).support →
      ∃ s' k'?, x.2 = mkState0 κ sid pw s' k'? := by
  induction prog using ProbOracleComp.induction with
  | pure _ => intro s0 k? _ hx; simp only [ProbOracleComp.runWith_pure] at hx; supp_cases hx
              exact ⟨s0, k?, rfl⟩
  | sample_bind _ _ ih =>
    intro s0 k? _ hx
    simp only [ProbOracleComp.runWith_sample_bind] at hx
    supp_cases hx with ⟨r, hr⟩
    exact ih r s0 k? hr
  | query_bind q _ ih =>
    intro s0 k? _ hx
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hx
    supp_cases hx with ⟨⟨r, s1⟩, hs1, hr⟩
    rcases supp_fpakeNetStep_mkState0 sampleKey κ sid pw s0 k? q hs1 with ⟨s1', k1'?, rfl⟩
    exact ih r s1' k1'? hr

private theorem bind_hydrateKey0_mkState0_congr {α : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (pw : List Bool)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α)
    (s0 : PAKEStatus) (c0 : Bool) (f : α → PAKEState Key → PMF Bool) :
    ((hydrateKey0 sampleKey κ c0).bind fun k? =>
      (ProbOracleComp.runWith (fpakeNetStep sampleKey {1}) prog
        (mkState0 κ sid pw s0 k?)).bind fun x => f x.1 x.2) =
    ((hydrateKey0 sampleKey κ c0).bind fun k? =>
      (ProbOracleComp.runWith (fpakeNetStep sampleKey {1}) prog
        (mkState0 κ sid pw s0 k?)).bind fun x =>
        match x.2.getRecord 0 sid with
        | some rec => f x.1 (mkState0 κ sid pw rec.status rec.key)
        | none => PMF.pure false) := by
  refine PMF.bind_congr_on_support _ _ _ fun k? _ =>
    PMF.bind_congr_on_support _ _ _ fun ⟨a, sF'⟩ hx => ?_
  rcases supp_runWith_fpakeNetStep_mkState0 sampleKey κ sid pw prog s0 k? hx with ⟨s', k'?, rfl⟩
  simp [mkState0, PAKEState.getRecord]

private theorem pakeMatchTail_fpake_le_noGuess [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key) (sampleKey : ℕ → ProbComp Key)
    (sid : PAKESessionId) (pw : List Bool) (S₁ : PlainPAKESim Msg Key) (κ : ℕ)
    {εKey : ℝ≥0} (hKey : ∀ k, (sampleKey κ).eval k ≤ εKey) :
    ∀ rem t st₁ (stS : (S₁ κ {1}).State) s0 c0, s0 ≠ .compromised →
      ((hydrate0 sampleKey κ sid pw (s0, c0)).bind fun sF =>
        (Machine.closeEval ((execMachine (fpake sampleKey).toProtocol S₁ κ {1}).runFrom
          (pakeMatchTail prot sid κ rem t st₁) (stS, sF))).map Prod.fst) true ≤
      matchNoGuessTail sid pw prot S₁ κ rem t st₁ stS (s0, c0, false) true + εKey
  | 0, t, st₁, stS, s0, c0, _ => by
    simpa [matchNoGuessTail] using
      pakeMatchTail_zero_le prot sampleKey sid pw S₁ κ hKey t st₁ stS s0 c0
  | rem + 1, t, st₁, stS, s0, c0, hs0 => by
    simp_rw [pakeMatchTail_step prot sampleKey sid S₁ κ rem t st₁ stS, hydrate0, PMF.bind_map]
    dsimp only [Function.comp_def]
    let gTail st₁' (x : RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg) × (S₁ κ {1}).State)
        (sF'' : PAKEState Key) :=
      (Machine.closeEval ((execMachine (fpake sampleKey).toProtocol S₁ κ {1}).runFrom
        (pakeMatchTail prot sid κ rem (t + 1) st₁') (x.2, sF''))).map Prod.fst
    let fR (x : RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg) × (S₁ κ {1}).State) sF' :=
      match x.1 with
      | .inr (.msg0 (some m₀)) => (prot.step1 κ t st₁ m₀).eval.bind fun (m₁, st₁') =>
          (ProbOracleComp.runWith (fpakeNetStep sampleKey {1})
            (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run x.2) sF').bind
            fun (y, sF'') => gTail st₁' y sF''
      | _ => PMF.pure false
    refine (le_of_eq (congrArg (· true) (bind_hydrateKey0_mkState0_congr sampleKey κ sid pw
      (((S₁ κ {1}).handle (.inr .readMsg0)).run stS) s0 c0 fR))).trans ?_
    refine (show _ = ((hydrate0 sampleKey κ sid pw (s0, c0)).bind _) true by
        simp only [hydrate0, PMF.bind_map, Function.comp_def]
        rfl).trans_le
      (fpake_vs_noGuess1_prog sampleKey κ sid pw _ (s0, c0) hs0
        (fun x (s', _) k? => fR x (mkState0 κ sid pw s' k?))
        (matchNoGuessStep sid pw prot S₁ κ t st₁ (matchNoGuessTail sid pw prot S₁ κ rem))
        (fun ⟨r₀, stS'⟩ s' c' hs' => by
          rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩
          case inr.msg0.some =>
            rw [show ((hydrateKey0 sampleKey κ c').bind fun k? => fR (.inr (.msg0 (some m₀)), stS')
                (mkState0 κ sid pw s' k?)) = _ from
                PMF.bind_comm (hydrateKey0 sampleKey κ c') (prot.step1 κ t st₁ m₀).eval _]
            refine PMF.bind_apply_le_add_const_on_support _ true fun ⟨m₁, st₁'⟩ _ => ?_
            rw [congrArg (· true) (bind_hydrateKey0_mkState0_congr sampleKey κ sid pw
              (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run stS') s' c' (gTail st₁'))]
            refine (show _ = ((hydrate0 sampleKey κ sid pw (s', c')).bind _) true by
                simp only [hydrate0, PMF.bind_map, Function.comp_def]
                rfl).trans_le
              (fpake_vs_noGuess1_prog sampleKey κ sid pw _ (s', c') hs'
                (fun x (s'', _) k? => gTail st₁' x (mkState0 κ sid pw s'' k?))
                (fun x x'' => matchNoGuessTail sid pw prot S₁ κ rem (t + 1) st₁' x.2 x'')
                (fun ⟨_, stS''⟩ s'' c'' hs'' => by
                  simpa [hydrate0, PMF.bind_map, Function.comp_def, gTail] using
                    pakeMatchTail_fpake_le_noGuess prot sampleKey sid pw S₁ κ hKey rem (t + 1)
                      st₁' stS'' s'' c'' hs'')
                (fun ⟨_, stS''⟩ s'' c'' =>
                  matchNoGuessTail_hit sid pw prot S₁ κ rem (t + 1) st₁' stS'' s'' c''))
          all_goals simp [fR, PMF.bind_const])
        (matchNoGuessStep_hit sid pw prot S₁ κ t st₁ _ (matchNoGuessTail_hit sid pw prot S₁ κ rem)))

private theorem runFrom_pure_decide_eq (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (κ : ℕ) (pw : List Bool) (a : Option (List Bool))
    (st0 : (corruptRouter {0} (prot.toProtocol κ {0})).State) :
    (Machine.closeProgram ((corruptRouter {0} (prot.toProtocol κ {0})).runFrom
      (pure a) st0)).eval.bind (fun x => PMF.pure (decide (x.1 = some pw))) =
      PMF.pure (decide (a = some pw)) := by
  let R := corruptRouter {0} (prot.toProtocol κ {0})
  have hrf : R.runFrom (pure a) st0 = pure (a, st0) := Machine.runFrom_pure R a st0
  rw [show (corruptRouter {0} (prot.toProtocol κ {0})).runFrom (pure a) st0 =
    pure (a, st0) from hrf]
  change (ProbComp.eval (pure (a, st0))).bind _ = _
  rw [ProbComp.eval_pure, PMF.pure_bind]

private theorem matchNoGuessTail_done_eq (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (sid : PAKESessionId) (pw : List Bool) (S₁ : PlainPAKESim Msg Key) (κ : ℕ) (m₁ : Msg)
    (st₁' : State1) (stS' : (S₁ κ {1}).State) (comp' : Bool) (s₁ : PAKEP0State State0 Msg Key) :
    (runUntilTestPwd sid (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run stS') comp').eval.bind
      (fun | .inl g => PMF.pure (decide (g = pw)) | .inr _ => PMF.pure false) =
    ((fun k => PAKEP1State.done sid (some m₁) k) <$> prot.finish1 κ st₁').eval.bind fun p₁ =>
      (Machine.closeProgram ((corruptRouter {0} (prot.toProtocol κ {0})).runFrom
        (do
          let r ← queryAdv (.inr .readMsg1)
          match r with
          | .inr (.msg1 (some m₁')) =>
            let res ← ProbOracleComp.sample (runUntilTestPwd sid
                (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁'))).run stS') comp')
            match res with
            | .inl g => pure (some g)
            | .inr ((_, stS''), comp'') => pakeExtractLoop sid S₁ κ 0 stS'' comp''
          | _ => pure none)
        ((s₁, p₁) : (corruptRouter {0} (prot.toProtocol κ {0})).State))).eval.bind
        (fun a => PMF.pure (decide (a.1 = some pw))) := by
  have hr1 : ∀ k?, ((corruptRouter {0} (prot.toProtocol κ {0})).handle (.inr (.inr .readMsg1))).run
      ((s₁, .done sid (some m₁) k?) : (corruptRouter {0} (prot.toProtocol κ {0})).State) =
      pure (.inr (.msg1 (some m₁)), (s₁, .done sid (some m₁) k?)) := fun _ => rfl
  refine (PMF.bind_const (prot.finish1 κ st₁').eval _).symm.trans ?_
  rw [ProbComp.eval_map, PMF.bind_map]
  refine congrArg (PMF.bind (prot.finish1 κ st₁').eval) (funext fun k? => ?_)
  dsimp only [Function.comp_def]
  uc_norm [hr1 k?, ProbComp.eval_pure, PMF.pure_bind, pakeExtractLoop]
  refine congrArg (PMF.bind _) (funext fun
    | .inl g => by simpa using (runFrom_pure_decide_eq prot κ pw (some g)
        (s₁, PAKEP1State.done sid (some m₁) k?)).symm
    | .inr _ => by simpa using (runFrom_pure_decide_eq prot κ pw none
        (s₁, PAKEP1State.done sid (some m₁) k?)).symm)

private theorem matchNoGuessTail_eq_extractLoop
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (sid : PAKESessionId) (pw : List Bool) (S₁ : PlainPAKESim Msg Key) (κ : ℕ) :
    ∀ rem t (st₁ : State1) (stS : (S₁ κ {1}).State) (comp : Bool) (out : Option Msg)
      (s₁ : PAKEP0State State0 Msg Key), t + rem = prot.rounds κ →
      matchNoGuessTail sid pw prot S₁ κ rem t st₁ stS (.fresh, comp, false) =
      ((if 0 < rem then pure (PAKEP1State.waiting sid t out st₁)
        else (fun k => PAKEP1State.done sid out k) <$> prot.finish1 κ st₁).eval.bind fun p₁ =>
        (Prod.fst <$> Machine.closeProgram
          ((corruptRouter {0} (prot.toProtocol κ {0})).runFrom
            (do return decide ((← pakeExtractLoop sid S₁ κ rem stS comp) = some pw))
            ((s₁, p₁) : (corruptRouter {0} (prot.toProtocol κ {0})).State))).eval)
  | 0, _, _, _, _, out, s₁, _ => by
    simp only [matchNoGuessTail, pakeExtractLoop, Nat.lt_irrefl, ↓reduceIte, pure_bind,
      show (none : Option (List Bool)) ≠ some pw by simp, decide_false, Machine.closeProgram,
      ProbComp.eval_map]
    symm; drop_uniform with p₁
    rw [Machine.runFrom_pure (corruptRouter {0} (prot.toProtocol κ {0})) false
      ((s₁, PAKEP1State.done sid out p₁) : (corruptRouter {0} (prot.toProtocol κ {0})).State)]
    simp only [OracleComp.interpret_pure, ProbComp.eval_pure, PMF.pure_map]
  | rem + 1, t, st₁, stS, comp, out, s₁, htr => by
    dsimp only [matchNoGuessTail]
    refine (noGuess1_hit_eq_runUntilTestPwd sid pw _ comp _
      (fun x s' c' => matchNoGuessStep_hit sid pw prot S₁ κ t st₁ _
        (matchNoGuessTail_hit sid pw prot S₁ κ rem) x s' c')
      (fun x c' => matchNoGuessStep_int sid pw prot S₁ κ t st₁ _
        (matchNoGuessTail_int sid pw prot S₁ κ rem) x c')).trans ?_
    uc_norm [Nat.succ_pos rem, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, pakeExtractLoop]
    refine congrArg (PMF.bind _) (funext fun
      | .inl g => by simpa using (runFrom_pure_decide_eq prot κ pw (some g)
          (s₁, PAKEP1State.waiting sid t out st₁)).symm
      | .inr ((r₀, stS'), comp') => by
        rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩ <;>
          try (simpa [matchNoGuessStep] using (runFrom_pure_decide_eq prot κ pw none
            (s₁, PAKEP1State.waiting sid t out st₁)).symm)
        uc_norm [matchNoGuessStep, handle_prot_deliverTo1 prot κ {0}]
        refine congrArg (PMF.bind _) (funext fun (m₁, st₁') => ?_)
        simp only [show (t + 1 < prot.rounds κ) ↔ 0 < rem by omega]
        refine (noGuess1_hit_eq_runUntilTestPwd sid pw
          (((S₁ κ {1}).handle (.inr (.deliverTo0 m₁))).run stS') comp'
          (fun x x'' => matchNoGuessTail sid pw prot S₁ κ rem (t + 1) st₁' x.2 x'')
          (fun ⟨_, stS''⟩ s'' c'' =>
            matchNoGuessTail_hit sid pw prot S₁ κ rem (t + 1) st₁' stS'' s'' c'')
          (fun ⟨_, stS''⟩ c'' =>
            matchNoGuessTail_int sid pw prot S₁ κ rem (t + 1) st₁' stS'' c'')).trans ?_
        by_cases hpos : 0 < rem
        · have hr1 : ((corruptRouter {0} (prot.toProtocol κ {0})).handle
              (.inr (.inr .readMsg1))).run ((s₁, .waiting sid (t + 1) (some m₁) st₁') :
                (corruptRouter {0} (prot.toProtocol κ {0})).State) =
              pure (.inr (.msg1 (some m₁)), (s₁, .waiting sid (t + 1) (some m₁) st₁')) := rfl
          uc_norm [hpos, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, hr1]
          refine congrArg (PMF.bind _) (funext fun
            | .inl g => by simpa using (runFrom_pure_decide_eq prot κ pw (some g)
                (s₁, PAKEP1State.waiting sid (t + 1) (some m₁) st₁')).symm
            | .inr ((_, stS''), comp'') => by
              have ih := matchNoGuessTail_eq_extractLoop prot sid pw S₁ κ rem (t + 1)
                st₁' stS'' comp'' (some m₁) s₁ (by omega)
              uc_norm [hpos, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind] at ih; exact ih)
        · have hrem0 : rem = 0 := by omega
          subst hrem0
          have hd := matchNoGuessTail_done_eq prot sid pw S₁ κ m₁ st₁' stS' comp' s₁
          uc_norm [matchNoGuessTail, Nat.lt_irrefl, ↓reduceIte, pakeExtractLoop] at hd
          uc_norm [matchNoGuessTail, Nat.lt_irrefl, ↓reduceIte, pakeExtractLoop]
          refine (congrArg (PMF.bind _) (funext fun x => by cases x <;> rfl)).trans
            (hd.trans (congrArg (PMF.bind _) (funext fun _ =>
              congrArg (PMF.bind _) (funext fun a => ?_))))
          refine congrArg (fun p => (Machine.closeProgram
            ((corruptRouter {0} (prot.toProtocol κ {0})).runFrom p a.2)).eval.bind _) ?_
          rcases a.1 with _ | ⟨_ | (_ | _) | _⟩ <;> rfl)

private theorem eval_exec_fpake_pakeMatchEnv [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (samplePwd : ℕ → ProbComp (List Bool)) (sampleKey : ℕ → ProbComp Key)
    (sid : PAKESessionId) (S₁ : PlainPAKESim Msg Key) (κ : ℕ) (z₁ : List Bool) :
    (exec (fpake sampleKey).toProtocol S₁ {1} (pakeMatchEnv prot samplePwd sid) κ z₁).eval =
      (samplePwd κ).eval.bind fun pw => (S₁ κ {1}).init.eval.bind fun stS =>
        (prot.init1 κ sid pw).eval.bind fun st₁ =>
          (hydrate0 sampleKey κ sid pw (.fresh, false)).bind fun sF =>
            (Machine.closeEval ((execMachine (fpake sampleKey).toProtocol S₁ κ {1}).runFrom
              (pakeMatchTail prot sid κ (prot.rounds κ) 0 st₁) (stS, sF))).map Prod.fst := by
  let E := execMachine (fpake sampleKey).toProtocol S₁ κ {1}
  let sInit : (corruptRouter {1} ((fpake sampleKey).toProtocol κ {1})).State :=
    { secParam := κ, corrupt0 := false, corrupt1 := true }
  let M1 := liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) (S₁ κ {1})
  have hinit : E.init.eval = (S₁ κ {1}).init.eval.map fun (stS : M1.State) =>
      ((stS, sInit) : E.State) := by
    change (do let sP ← (pure sInit : ProbComp _); let sA ← (S₁ κ {1}).init; pure (sA, sP)).eval
      = _
    simp only [pure_bind, ProbComp.eval_bind, ProbComp.eval_pure]
    rfl
  dsimp only [exec]
  rw [Machine.eval_run_eq_bind_closeEval, hinit]
  refine (PMF.bind_map (S₁ κ {1}).init.eval
    (fun (stS : M1.State) => ((stS, sInit) : E.State)) _).trans ?_
  simp only [pakeMatchEnv, Machine.runFrom_bind, Machine.runFrom_sample,
    Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample, PMF.map_bind,
    PMF.bind_map]
  change ((S₁ κ {1}).init.eval.bind fun stS => (samplePwd κ).eval.bind fun pw => _) = _
  pmf_swap with pw stS
  dsimp only [Function.comp_def]
  let s1 : E.State :=
    (stS, { sInit with sessions := [({ party := 0, sid := sid }, { password := pw })] })
  rw [show Machine.closeEval ((execMachine (fpake sampleKey).toProtocol S₁ κ {1}).runFrom
      (queryParty 0 (.newSession sid pw)) ((stS, sInit) : E.State)) = PMF.pure (none, s1) from
    closeEval_fpake_newSession sampleKey sid 0 S₁ κ pw false true {1} (by decide) rfl stS,
    PMF.pure_bind]
  simp only [PMF.map_bind, hydrate0, hydrateKey0, mkState0, Bool.false_eq_true, ↓reduceIte,
    PMF.pure_map, PMF.pure_bind, ← Machine.closeEval_bind]
  exact congrArg (PMF.bind _) (funext fun st₁ =>
    congrArg (PMF.map Prod.fst ∘ Machine.closeEval) (Machine.runFrom_bind E
      (pakeMatchLoop prot κ (prot.rounds κ) 0 st₁) (fun
        | some st₁' => do
          let out₀ ← queryParty 0 (.poll sid)
          let k₁? ← ProbOracleComp.sample (prot.finish1 κ st₁')
          pure (match k₁?, out₀ with
            | some k₁, some (.key k₀) => decide (k₀ = k₁) | _, _ => false)
        | none => pure false) s1).symm)

/-- Ideal `C = {1}` `pakeMatchEnv` success probability is bounded by real `C = {0}`
`pakeExtractEnv` success probability plus `epsKey`. -/
public theorem succProbability_exec_fpake_pakeMatchEnv_le [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (samplePwd : ℕ → ProbComp (List Bool)) (sampleKey : ℕ → ProbComp Key)
    (sid : PAKESessionId) (S₁ : PlainPAKESim Msg Key) (κ : ℕ) (z₁ z₀ : List Bool)
    {εKey : ℝ≥0} (hKey : ∀ k, (sampleKey κ).eval k ≤ εKey) :
    Game.succProbability (exec (fpake sampleKey).toProtocol S₁ {1}
      (pakeMatchEnv prot samplePwd sid) κ z₁).eval ≤
    Game.succProbability (exec prot.toProtocol (dummyAdversary 2 _ _) {0}
      (pakeExtractEnv prot.rounds samplePwd sid S₁) κ z₀).eval + εKey := by
  refine ENNReal.coe_le_coe.mp ?_
  simp only [ENNReal.coe_add, Game.coe_succProbability_ennreal]
  rw [eval_exec_fpake_pakeMatchEnv prot samplePwd sampleKey sid S₁ κ z₁]
  have h2 : (exec prot.toProtocol (dummyAdversary 2 _ _) {0}
      (pakeExtractEnv prot.rounds samplePwd sid S₁) κ z₀).eval =
      (samplePwd κ).eval.bind fun pw => (S₁ κ {1}).init.eval.bind fun stS =>
        (prot.init1 κ sid pw).eval.bind fun st₁ =>
          matchNoGuessTail sid pw prot S₁ κ (prot.rounds κ) 0 st₁ stS (.fresh, false, false) := by
    uc_norm [exec_dummyAdversary, Machine.run, Machine.link, pakeExtractEnv]
    refine (PMF.pure_bind ((.idle, .idle) :
      (corruptRouter {0} (prot.toProtocol κ {0})).State) _).trans ?_
    refine congrArg (PMF.bind _) (funext fun pw => ?_)
    rw [handle_prot_newSession1 prot κ {0} (by decide)]
    uc_norm []
    pmf_swap with stS st₁
    have h0 := matchNoGuessTail_eq_extractLoop prot sid pw S₁ κ (prot.rounds κ) 0 st₁
      stS false none .idle (Nat.zero_add _)
    uc_norm [] at h0
    exact h0.symm
  rw [h2]
  refine PMF.bind_apply_le_add_const_on_support _ true fun pw _ =>
    PMF.bind_apply_le_add_const_on_support _ true fun stS _ =>
      PMF.bind_apply_le_add_const_on_support _ true fun st₁ _ =>
        pakeMatchTail_fpake_le_noGuess prot sampleKey sid pw S₁ κ hKey (prot.rounds κ) 0 st₁ stS
          .fresh false PAKEStatus.noConfusion

end IdealMatchBound

end Cslib.Crypto.Protocols.UC.PAKE
