/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.IdealStep
import CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.DummyZeroStep
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Dummy-Session Coupling for `fpake` at `C = {0}`

This private implementation module proves the single-session coupling `exists_dummy0_guess_pair`
consumed privately by `CslibFrontier/Crypto/Protocols/UC/Impossibility/PAKE/IdealBounds.lean` to
establish `fpake_single_guess_secrecy_corrupt0`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKE.exists_dummy0_guess_pair`: bounds matching `pw` under
  `fpakeNetStep sampleKey {0}` by matching either the final output or the first unclosed
  `testPwd sid 1` guess under a `pw`-independent distribution `nu`.
-/

namespace Cslib.Crypto.Protocols.UC.PAKE

open Probability Cslib.Crypto Cslib.Crypto.Protocols.UC

variable {Key : Type}

private def applyOpt (s : PAKEState Key) :
    Option (Fin 2 × PAKESessionId × PAKEPartyRecord Key) → PAKEState Key
  | none => s
  | some (p, sid', r) => s.setRecord p sid' r

private noncomputable def fpakeNet0Action (sampleKey : ℕ → ProbComp Key)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (s : PAKEState Key) :
    PMF (RoutedNetR (PAKEOutput Key) PAKEBackR ×
      Option (Fin 2 × PAKESessionId × PAKEPartyRecord Key)) :=
  match q with
  | .inl _ => PMF.pure (.inl none, none)
  | .inr .listSessions => PMF.pure (.inr (.sessionList s.sessionViews), none)
  | .inr (.readSession sid' p) => PMF.pure (.inr (.sessionView (s.getView p sid')), none)
  | .inr (.testPwd sid' p g) =>
    match s.getRecord p sid' with
    | some rec =>
      if rec.status == .fresh && rec.key.isNone then
        if g == rec.password then
          PMF.pure (.inr (.testResult true), some (p, sid', { rec with status := .compromised }))
        else
          PMF.pure (.inr (.testResult false), some (p, sid', { rec with status := .interrupted }))
      else PMF.pure (.inr (.testResult false), none)
    | none => PMF.pure (.inr (.testResult false), none)
  | .inr (.newKey sid' p c) =>
    match s.getRecord p sid' with
    | none => PMF.pure (.inr (.keyDelivered none), none)
    | some rec =>
      if rec.key.isSome then PMF.pure (.inr (.keyDelivered (some rec.toView)), none)
      else (newKeyDist sampleKey s p sid' c rec).map fun k =>
        let rec' := { rec with key := some k }
        (.inr (.keyDelivered (some rec'.toView)), some (p, sid', rec'))

private theorem fpakeNetStep0_inr_eq_map (sampleKey : ℕ → ProbComp Key)
    (bq : PAKEBackQ Key) (s : PAKEState Key) :
    fpakeNetStep sampleKey {0} (.inr bq) s =
      (fpakeNet0Action sampleKey (.inr bq) s).map fun (r, u) => (r, applyOpt s u) := by
  cases bq with
  | listSessions | readSession _ _ =>
    simp [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, fpakeNet0Action, applyOpt,
      ProbComp.eval_pure, PMF.pure_map]
  | testPwd sid' p g =>
    simp only [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, fpakeNet0Action]
    cases s.getRecord p sid' with
    | none => simp [applyOpt, ProbComp.eval_pure, PMF.pure_map]
    | some rec =>
      dsimp only
      split_ifs with _ hg
      · simp_all [applyOpt, ProbComp.eval_pure, PMF.pure_map]
      · simp_all [applyOpt, ProbComp.eval_pure, PMF.pure_map, beq_false_of_ne]
      · simp [applyOpt, ProbComp.eval_pure, PMF.pure_map]
  | newKey sid' p c =>
    simp only [fpakeNetStep, fpakeRouterStep, eval_newKey_eq, fpakeNet0Action]
    cases s.getRecord p sid' with
    | none => simp [applyOpt, PMF.pure_map]
    | some rec =>
      dsimp only
      split_ifs <;> simp [applyOpt, PMF.pure_map, PMF.map_comp, Function.comp_def]

private theorem fpakeNetStep0_eq_map (sampleKey : ℕ → ProbComp Key)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) {s : PAKEState Key} (hc0 : s.corrupt0 = true) :
    fpakeNetStep sampleKey {0} q s =
      (fpakeNet0Action sampleKey q s).map fun (r, u) => (r, applyOpt s u) := by
  rcases q with ⟨i, x⟩ | bq
  · fin_cases i <;> simp [fpakeNetStep, fpakeRouterStep, fpakeOnInput, PAKEState.isCorrupt,
      hc0, fpakeNet0Action, applyOpt, PMF.pure_map]
  · exact fpakeNetStep0_inr_eq_map sampleKey bq s

private theorem fpakeNet0Action_eq_of_eqMod (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
    (htp : ∀ g, q ≠ .inr (.testPwd sid 1 g))
    (hn0 : ∀ c, q ≠ .inr (.newKey sid 0 c)) (hn1 : ∀ c, q ≠ .inr (.newKey sid 1 c))
    {s₁ s₂ : PAKEState Key} (h : EqModPwKey1 sid s₁ s₂) :
    fpakeNet0Action sampleKey q s₁ = fpakeNet0Action sampleKey q s₂ := by
  rcases q with _ | bq
  · rfl
  · cases bq with
    | listSessions | readSession _ _ =>
      simp [fpakeNet0Action, PAKEState.getView_eq_lookup, h.2.2.2.1]
    | testPwd sid' p g =>
      have hp1 : ¬ (p = 1 ∧ sid' = sid) := fun ⟨a, b⟩ => htp g (by rw [a, b])
      simp [fpakeNet0Action, h.2.2.2.2.1 p sid' hp1]
    | newKey sid' p c =>
      have hns : sid' ≠ sid := fun hs => by
        subst hs
        fin_cases p
        · exact hn0 c rfl
        · exact hn1 c rfl
      simp [fpakeNet0Action, h.2.2.2.2.1 p sid' (fun x => hns x.2),
        h.2.2.2.2.1 (partner p) sid' (fun x => hns x.2), h.1, newKeyDist, newKeyTarget,
        PAKEState.freshPartnerKey, PAKEState.isCorrupt, h.2.1, h.2.2.1]

private theorem mem_support_fpakeNet0Action (sampleKey : ℕ → ProbComp Key)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (s : PAKEState Key)
    {r : RoutedNetR (PAKEOutput Key) PAKEBackR} {p : Fin 2} {sid' : PAKESessionId}
    {r' : PAKEPartyRecord Key}
    (hu : (r, some (p, sid', r')) ∈ (fpakeNet0Action sampleKey q s).support) :
    ∃ rec, s.getRecord p sid' = some rec ∧ r'.password = rec.password ∧
      ((∃ g, q = .inr (.testPwd sid' p g) ∧ rec.key = none ∧ r'.key = none) ∨
       (∃ c k, q = .inr (.newKey sid' p c) ∧ r' = { rec with key := some k })) := by
  rcases q with _ | bq
  · simp only [fpakeNet0Action] at hu
    supp_cases hu
  · cases bq with
    | listSessions | readSession _ _ =>
      simp only [fpakeNet0Action] at hu
      supp_cases hu
    | testPwd sid₀ p₀ g =>
      simp only [fpakeNet0Action] at hu
      cases hr : s.getRecord p₀ sid₀ with
      | none =>
        simp only [hr] at hu
        supp_cases hu
      | some rec =>
        simp only [hr] at hu
        split_ifs at hu with hc <;> supp_cases hu
        all_goals
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
          exact ⟨rec, hr, rfl, Or.inl ⟨g, rfl, hc.2, hc.2⟩⟩
    | newKey sid₀ p₀ c =>
      simp only [fpakeNet0Action] at hu
      cases hr : s.getRecord p₀ sid₀ with
      | none =>
        simp only [hr] at hu
        supp_cases hu
      | some rec =>
        simp only [hr] at hu
        split_ifs at hu
        · supp_cases hu
        · supp_cases hu with ⟨k, _, heq⟩
          rcases heq with ⟨_, rfl, rfl, rfl⟩
          exact ⟨rec, hr, rfl, Or.inr ⟨c, k, rfl, rfl⟩⟩

private theorem setRecord_getRecord1_ne (s : PAKEState Key) (sid sid' : PAKESessionId)
    (p : Fin 2) (r' : PAKEPartyRecord Key) (hne : ¬ (p = 1 ∧ sid' = sid)) :
    (s.setRecord p sid' r').getRecord 1 sid = s.getRecord 1 sid := by
  simp [PAKEState.getRecord_setRecord,
    show ¬ ((1 : Fin 2) = p ∧ sid = sid') from fun ⟨a, b⟩ => hne ⟨a.symm, b.symm⟩]

private theorem hydrate1_applyOpt (sampleKey : ℕ → ProbComp Key) (κ : ℕ) (sid : PAKESessionId)
    (s : PAKEState Key) (u : Option (Fin 2 × PAKESessionId × PAKEPartyRecord Key))
    (hu : ∀ p sid' r', u = some (p, sid', r') →
      ¬ (p = 1 ∧ sid' = sid) ∧ hasKey0 sid (s.setRecord p sid' r') = hasKey0 sid s) :
    (hydrate1 sampleKey κ sid s).map (fun t => applyOpt t u) =
      hydrate1 sampleKey κ sid (applyOpt s u) := by
  rcases u with _ | ⟨p, sid', r'⟩
  · exact PMF.map_id _
  · obtain ⟨hp1, hh0⟩ := hu p sid' r' rfl
    simp only [applyOpt, hydrate1, setRecord_getRecord1_ne s sid sid' p r' hp1, hh0]
    cases hr1 : s.getRecord 1 sid with
    | none => exact PMF.pure_map _ _
    | some r1 =>
      dsimp only
      split_ifs <;> [rw [PMF.map_comp]; exact PMF.pure_map _ _]
      exact congrArg (fun f => (sampleKey κ).eval.map f) (funext fun k =>
        setRecord_comm_of_some s sid sid' p _ r' hp1 (by simp [hr1]))

private theorem fpakeNet0Action_preserves_1_and_key0 (sampleKey : ℕ → ProbComp Key)
    (sid : PAKESessionId) (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (s : PAKEState Key)
    (htp : ∀ g, q ≠ .inr (.testPwd sid 1 g))
    (hn0 : ∀ c, q ≠ .inr (.newKey sid 0 c)) (hn1 : ∀ c, q ≠ .inr (.newKey sid 1 c))
    {r : RoutedNetR (PAKEOutput Key) PAKEBackR}
    {u : Option (Fin 2 × PAKESessionId × PAKEPartyRecord Key)}
    (hu : (r, u) ∈ (fpakeNet0Action sampleKey q s).support) :
    ∀ p sid' r', u = some (p, sid', r') →
      ¬ (p = 1 ∧ sid' = sid) ∧ hasKey0 sid (s.setRecord p sid' r') = hasKey0 sid s := by
  rintro p sid' r' rfl
  rcases mem_support_fpakeNet0Action sampleKey q s hu with
    ⟨rec, hrec, _, ⟨g, hq, hkn, hrk⟩ | ⟨c, _, hq, _⟩⟩
  · refine ⟨fun ⟨a, b⟩ => htp g (a ▸ b ▸ hq), ?_⟩
    by_cases he : p = 0 ∧ sid' = sid
    · rcases he with ⟨rfl, rfl⟩
      simp [hasKey0, PAKEState.getRecord_setRecord, hrec, hkn, hrk]
    · simp [hasKey0, PAKEState.getRecord_setRecord,
        show ¬ ((0 : Fin 2) = p ∧ sid = sid') from fun ⟨a, b⟩ => he ⟨a.symm, b.symm⟩]
  · have hns : sid' ≠ sid := fun hs => by
      subst hs
      fin_cases p <;> [exact hn0 c hq; exact hn1 c hq]
    exact ⟨fun x => hns x.2, by simp [hasKey0, PAKEState.getRecord_setRecord, Ne.symm hns]⟩

private theorem dummy0Step_other_side {β : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
    (htp : ∀ g, q ≠ .inr (.testPwd sid 1 g))
    (hn0 : ∀ c, q ≠ .inr (.newKey sid 0 c)) (hn1 : ∀ c, q ≠ .inr (.newKey sid 1 c))
    (fg : Option (List Bool))
    (k_cont : RoutedNetR (PAKEOutput Key) PAKEBackR → PAKEState Key → Option (List Bool) → PMF β)
    (s : PAKEState Key) (hs0 : s.corrupt0 = true) :
    ((hydrate1 sampleKey κ sid s).bind fun t =>
      (dummy0Step sampleKey sid q (t, fg)).bind fun (r, y) => k_cont r y.1 y.2) =
    (fpakeNet0Action sampleKey q s).bind fun (r, u) =>
      (hydrate1 sampleKey κ sid (applyOpt s u)).bind fun t' => k_cont r t' fg := by
  refine (PMF.bind_congr_on_support (hydrate1 sampleKey κ sid s) _
    (fun t => (fpakeNet0Action sampleKey q s).bind fun (r, u) => k_cont r (applyOpt t u) fg)
    fun t ht => by
      have hts := eqMod_hydrate1_support sampleKey κ sid ht
      rw [dummy0Step_eq_map_of_ne sampleKey sid q htp,
        fpakeNetStep0_eq_map sampleKey q (hts.2.1.trans hs0),
        fpakeNet0Action_eq_of_eqMod sampleKey sid q htp hn0 hn1 hts,
        PMF.bind_map, PMF.bind_map]
      rfl).trans ?_
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun (r, u) hu => ?_
  dsimp only
  rw [← hydrate1_applyOpt sampleKey κ sid s u
    (fpakeNet0Action_preserves_1_and_key0 sampleKey sid q s htp hn0 hn1 hu), PMF.bind_map]
  rfl

private theorem dummy0Step_other_eqMod {β : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
    (htp : ∀ g, q ≠ .inr (.testPwd sid 1 g))
    (hn0 : ∀ c, q ≠ .inr (.newKey sid 0 c)) (hn1 : ∀ c, q ≠ .inr (.newKey sid 1 c))
    {s₁ s₂ : PAKEState Key} (h : EqModPwKey1 sid s₁ s₂) (hsec : s₁.secParam = κ)
    (hc0 : s₁.corrupt0 = true) (fg : Option (List Bool))
    (k_cont : RoutedNetR (PAKEOutput Key) PAKEBackR → PAKEState Key → Option (List Bool) → PMF β)
    (hcont : ∀ r fg' a b, EqModPwKey1 sid a b →
      a.secParam = κ → a.corrupt0 = true →
      ((hydrate1 sampleKey κ sid a).bind fun t => k_cont r t fg') =
      ((hydrate1 sampleKey κ sid b).bind fun t => k_cont r t fg')) :
    ((hydrate1 sampleKey κ sid s₁).bind fun t =>
      (dummy0Step sampleKey sid q (t, fg)).bind fun (r, y) => k_cont r y.1 y.2) =
    ((hydrate1 sampleKey κ sid s₂).bind fun t =>
      (dummy0Step sampleKey sid q (t, fg)).bind fun (r, y) => k_cont r y.1 y.2) := by
  rw [dummy0Step_other_side sampleKey κ sid q htp hn0 hn1 fg k_cont s₁ hc0,
    dummy0Step_other_side sampleKey κ sid q htp hn0 hn1 fg k_cont s₂ (h.2.1.symm.trans hc0),
    fpakeNet0Action_eq_of_eqMod sampleKey sid q htp hn0 hn1 h]
  exact PMF.bind_congr_on_support _ _ _ fun
    | (r, none), _ => hcont r fg s₁ s₂ h hsec hc0
    | (r, some (p, sid', r')), _ => hcont r fg _ _ (eqMod_setRecord sid h p sid' r') hsec hc0

private theorem runWith_dummy0_eqMod {α β : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α)
    (k_cont : α → PAKEState Key → Option (List Bool) → PMF β)
    (hk_cont : ∀ a fg s₁ s₂, EqModPwKey1 sid s₁ s₂ →
      ((hydrate1 sampleKey κ sid s₁).bind fun t => k_cont a t fg) =
      ((hydrate1 sampleKey κ sid s₂).bind fun t => k_cont a t fg))
    {s₁ s₂ : PAKEState Key} (h : EqModPwKey1 sid s₁ s₂)
    (hsec : s₁.secParam = κ) (hc0 : s₁.corrupt0 = true)
    (fg : Option (List Bool)) :
    ((hydrate1 sampleKey κ sid s₁).bind fun t =>
      (ProbOracleComp.runWith (dummy0Step sampleKey sid) prog (t, fg)).bind fun (a, y) =>
        k_cont a y.1 y.2) =
    ((hydrate1 sampleKey κ sid s₂).bind fun t =>
      (ProbOracleComp.runWith (dummy0Step sampleKey sid) prog (t, fg)).bind fun (a, y) =>
        k_cont a y.1 y.2) := by
  induction prog using ProbOracleComp.induction generalizing s₁ s₂ fg with
  | pure a => simpa only [ProbOracleComp.runWith_pure, PMF.pure_bind] using hk_cont a fg s₁ s₂ h
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.bind_bind]
    pmf_swap
    exact ih _ h hsec hc0 fg
  | query_bind q cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind]
    let kc r a fg' :=
      (ProbOracleComp.runWith (dummy0Step sampleKey sid) (cont r) (a, fg')).bind fun (a', y') =>
        k_cont a' y'.1 y'.2
    have hih : ∀ r fg' a b, EqModPwKey1 sid a b → a.secParam = κ → a.corrupt0 = true →
        ((hydrate1 sampleKey κ sid a).bind fun t => kc r t fg') =
        ((hydrate1 sampleKey κ sid b).bind fun t => kc r t fg') :=
      fun r fg' _ _ hab ha hb => ih r hab ha hb fg'
    by_cases ht : ∃ g, q = .inr (.testPwd sid 1 g)
    · exact ht.elim fun g hg => hg ▸ dummy0Step_testPwd1_eqMod sampleKey κ sid g h fg kc
        fun r fg' a b hab ha hb _ => hih r fg' a b hab (ha.trans hsec) (hb.trans hc0)
    by_cases h0 : ∃ c, q = .inr (.newKey sid 0 c)
    · exact h0.elim fun c hc => hc ▸ dummy0Step_newKey0_eqMod sampleKey κ sid c h hsec fg kc
        fun r a b hab ha hb _ => hih r fg a b hab ha (hb.trans hc0)
    by_cases h1 : ∃ c, q = .inr (.newKey sid 1 c)
    · exact h1.elim fun c hc => hc ▸ dummy0Step_newKey1_eqMod sampleKey κ sid c h hsec fg kc
        fun r a b hab ha hb _ => hih r fg a b hab ha (hb.trans hc0)
    exact dummy0Step_other_eqMod sampleKey κ sid q (fun g hg => ht ⟨g, hg⟩)
      (fun c hc => h0 ⟨c, hc⟩) (fun c hc => h1 ⟨c, hc⟩) h hsec hc0 fg kc hih

private theorem fpakeNet0_step_preserves (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId)
    (pw : List Bool) (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) {s : PAKEState Key}
    (hc0 : s.corrupt0 = true)
    (hpw : ∀ r, s.getRecord 1 sid = some r → r.password = pw)
    (htp : ∀ g, q ≠ .inr (.testPwd sid 1 g))
    {y : RoutedNetR (PAKEOutput Key) PAKEBackR × PAKEState Key}
    (hy : y ∈ (fpakeNetStep sampleKey {0} q s).support) :
    y.2.corrupt0 = true ∧
    (∀ r, s.getRecord 1 sid = some r → r.status = .interrupted →
      ∃ r', y.2.getRecord 1 sid = some r' ∧ r'.status = .interrupted) ∧
    (∀ r, y.2.getRecord 1 sid = some r → r.password = pw) := by
  rw [fpakeNetStep0_eq_map sampleKey q hc0] at hy
  supp_cases hy with ⟨⟨r, u⟩, hu, rfl⟩
  rcases u with _ | ⟨p, sid', r'⟩
  · exact ⟨hc0, fun r hr hs => ⟨r, hr, hs⟩, hpw⟩
  · by_cases he : p = 1 ∧ sid' = sid
    · rcases he with ⟨rfl, rfl⟩
      rcases mem_support_fpakeNet0Action sampleKey q s hu with ⟨rec, hrec, _, h | ⟨_, k, _, rfl⟩⟩
      · exact absurd h.choose_spec.1 (htp _)
      · exact ⟨hc0, fun r hr hs => ⟨{ rec with key := some k }, by simp [applyOpt,
            PAKEState.getRecord_setRecord], Option.some.inj (hr.symm.trans hrec) ▸ hs⟩,
          fun r hr => (by simpa [applyOpt, PAKEState.getRecord_setRecord] using hr :
            { rec with key := some k } = r) ▸ hpw rec hrec⟩
    · have h1 := setRecord_getRecord1_ne s sid sid' p r' he
      exact ⟨hc0, fun r hr hs => ⟨r, h1.trans hr, hs⟩, fun r hr => hpw r (h1 ▸ hr)⟩

private theorem dummy0_bad_one {α : Type} (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α) (s : PAKEState Key) (g : List Bool)
    (pR : PMF Bool) (fD : α × PAKEState Key × Option (List Bool) → PMF Bool)
    (hbad : ∀ a s', fD (a, s', some g) true = 1) :
    pR true ≤ ((ProbOracleComp.runWith (dummy0Step sampleKey sid) prog (s, some g)).bind fD)
      true :=
  (PMF.coe_le_one _ _).trans (PMF.le_bind_apply_on_support _ fun ⟨a, s', fg'⟩ hx => by
    rw [dummy0_fg_mono sampleKey sid prog s g a s' fg' hx, hbad a s'])

private theorem fpakeNet0_le_dummy0 {α : Type} (sampleKey : ℕ → ProbComp Key)
    (sid : PAKESessionId) (pw : List Bool)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α)
    (s : PAKEState Key) (fg : Option (List Bool)) (hc0 : s.corrupt0 = true)
    (hinv : fg.isSome = true → ∃ r, s.getRecord 1 sid = some r ∧ r.status = .interrupted)
    (hpw : ∀ r, s.getRecord 1 sid = some r → r.password = pw)
    (fR : α × PAKEState Key → PMF Bool) (fD : α × PAKEState Key × Option (List Bool) → PMF Bool)
    (hbase : ∀ a s' fg', fg' ≠ some pw →
      (fg'.isSome = true → ∃ r, s'.getRecord 1 sid = some r ∧ r.status = .interrupted) →
      (∀ r, s'.getRecord 1 sid = some r → r.password = pw) →
      fR (a, s') true ≤ fD (a, s', fg') true)
    (hbad : ∀ a s', fD (a, s', some pw) true = 1) :
    ((ProbOracleComp.runWith (fpakeNetStep sampleKey {0}) prog s).bind fR) true ≤
    ((ProbOracleComp.runWith (dummy0Step sampleKey sid) prog (s, fg)).bind fD) true := by
  by_cases hfg : fg = some pw
  · exact hfg ▸ dummy0_bad_one sampleKey sid prog s pw _ fD hbad
  · revert hfg hc0 hinv hpw
    induction prog using ProbOracleComp.induction generalizing s fg with
    | pure a =>
      intro _ hinv hpw hfg
      simpa [ProbOracleComp.runWith_pure] using hbase a s fg hfg hinv hpw
    | sample_bind _ _ ih =>
      intro hc0 hinv hpw hfg
      simp only [ProbOracleComp.runWith_sample_bind, PMF.bind_bind]
      exact PMF.bind_apply_mono_on_support _ true fun r _ => ih r s fg hc0 hinv hpw hfg
    | query_bind q _ ih =>
      intro hc0 hinv hpw hfg
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind]
      by_cases htp : ∃ g, q = .inr (.testPwd sid 1 g)
      · rcases htp with ⟨g, rfl⟩
        cases hr1 : s.getRecord 1 sid with
        | none =>
          simpa [dummy0Step, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, hr1] using
            ih (.inr (.testResult false)) s fg hc0 hinv hpw hfg
        | some r1 =>
          by_cases htr : r1.status = .fresh ∧ r1.key = none
          · cases fg with
            | some _ => exact absurd (htr.1.symm.trans (Option.some.inj
                ((hinv rfl).choose_spec.1.symm.trans hr1) ▸ (hinv rfl).choose_spec.2)) (by decide)
            | none =>
              simp only [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, dummy0Step, ↓reduceIte,
                hr1, htr.1, htr.2, hpw r1 hr1, beq_self_eq_true, Option.isNone_none,
                Bool.and_self, Option.orElse_none, HOrElse.hOrElse, OrElse.orElse,
                ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
              by_cases hg : g = pw
              · subst hg
                exact dummy0_bad_one sampleKey sid _ _ g _ fD hbad
              · simp only [beq_false_of_ne hg, Bool.false_eq_true, ↓reduceIte]
                exact ih (.inr (.testResult false))
                  (s.setRecord 1 sid { password := pw, status := .interrupted }) (some g) hc0
                  (fun _ => ⟨{ password := pw, status := .interrupted },
                    by simp [PAKEState.getRecord_setRecord], rfl⟩)
                  (fun _ hr => (by simpa [PAKEState.getRecord_setRecord] using hr :
                    ({ password := pw, status := .interrupted } : PAKEPartyRecord Key) = _) ▸ rfl)
                  (fun he => hg (Option.some.inj he))
          · have hf : (r1.status == .fresh && r1.key.isNone) = false := by
              cases h1 : r1.status <;> cases h2 : r1.key <;> simp_all
            simpa [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, dummy0Step, hr1, hf] using
              ih (.inr (.testResult false)) s fg hc0 hinv hpw hfg
      · rw [dummy0Step_eq_map_of_ne sampleKey sid q (fun g h => htp ⟨g, h⟩), PMF.bind_map]
        exact PMF.bind_apply_mono_on_support _ true fun y hy =>
          let hp := fpakeNet0_step_preserves sampleKey sid pw q hc0 hpw (fun g h => htp ⟨g, h⟩) hy
          ih y.1 y.2 fg hp.1 (fun hs => (hinv hs).elim fun r ⟨hr, hi⟩ => hp.2.1 r hr hi)
            hp.2.2 hfg

/-- Bounds matching `pw` against a fresh honest party-`1` session `(1, sid)` under
`fpakeNetStep sampleKey {0}` by matching either the program output or the first unclosed
`testPwd sid 1` guess under a `pw`-independent distribution `nu`. -/
public theorem exists_dummy0_guess_pair (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId)
    (np : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) (Option (List Bool))) :
    ∃ ν : PMF (Option (List Bool) × Option (List Bool)),
      ∀ pw, ((ProbOracleComp.runWith (fpakeNetStep sampleKey {0}) np
          { secParam := κ, corrupt0 := true, corrupt1 := false,
            sessions := [({ party := 1, sid := sid },
              { password := pw, status := .fresh, key := none })] }).map
          fun x => decide (x.1 = some pw)) true ≤
        (ν.map fun (g?, fg?) => decide (g? = some pw || fg? = some pw)) true := by
  let s0 (pw : List Bool) : PAKEState Key := {
    secParam := κ, corrupt0 := true, corrupt1 := false,
    sessions := [({ party := 1, sid := sid }, { password := pw })] }
  refine ⟨(ProbOracleComp.runWith (dummy0Step sampleKey sid) np (s0 [], none)).map
    fun x => (x.1, x.2.2), fun pw => ?_⟩
  have h1 := fpakeNet0_le_dummy0 sampleKey sid pw np (s0 pw) none rfl (by simp)
    (fun _ hr => congrArg PAKEPartyRecord.password (by
      simpa [s0, PAKEState.getRecord, List.lookup] using hr : { password := pw } = _).symm)
    (fun x => PMF.pure (decide (x.1 = some pw)))
    (fun x => PMF.pure (decide (x.1 = some pw || x.2.2 = some pw)))
    (fun a _ _ _ _ _ => by by_cases hp : a = some pw <;> simp [hp]) (fun _ _ => by simp)
  have hm := runWith_dummy0_eqMod sampleKey κ sid np (fun a _ fg' => PMF.pure (a, fg'))
    (fun _ _ _ _ _ => by simp [PMF.bind_const]) (s₁ := s0 pw) (s₂ := s0 []) ⟨rfl, rfl, rfl,
      by simp [s0, PAKEState.sessionViews, PAKEPartyRecord.toView], fun _ _ hne => by
        simp only [s0, PAKEState.getRecord, List.lookup]
        rw [beq_false_of_ne fun he => hne ⟨congrArg PAKESessionKey.party he,
          congrArg PAKESessionKey.sid he⟩], by simp [s0, PAKEState.getRecord]⟩ rfl rfl none
  simp only [hydrate1, s0, PAKEState.getRecord, List.lookup, beq_self_eq_true,
    Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind] at hm
  exact h1.trans (le_of_eq (by
    dsimp only [PMF.map, Function.comp_def, s0]
    rw [← hm, PMF.bind_bind]
    simp only [PMF.pure_bind]))

end Cslib.Crypto.Protocols.UC.PAKE
