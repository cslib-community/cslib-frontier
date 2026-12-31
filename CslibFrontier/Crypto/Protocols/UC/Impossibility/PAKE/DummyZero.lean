/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.IdealStep
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.DummyZeroStep
import CslibFrontier.Foundations.Data.List.Lookup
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
  `testPwd sid 1` guess under a `pw`-independent distribution `ν`.
-/

namespace Cslib.Crypto.Protocols.UC.PAKE

open Probability Cslib.Crypto Cslib.Crypto.Protocols.UC

variable {Key : Type}

private theorem dummy0Step_set1_comm (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
    (hn0 : ∀ c, q ≠ .inr (.newKey sid 0 c)) (hn1 : ∀ c, q ≠ .inr (.newKey sid 1 c))
    (s : PAKEState Key) (r1 : PAKEPartyRecord Key) (hr1 : s.getRecord 1 sid = some r1)
    (hk1 : r1.key.isSome = true) (fg : Option (List Bool)) (k : Key) :
    dummy0Step sampleKey sid q (s.setRecord 1 sid { r1 with key := some k }, fg) =
    (dummy0Step sampleKey sid q (s, fg)).map fun (r, (s', fg')) =>
      (r, (s'.setRecord 1 sid { r1 with key := some k }, fg')) := by
  have h1s : (s.setRecord 1 sid { r1 with key := some k }).sessionViews = s.sessionViews :=
    sessionViews_set1_eq sid s hr1 rfl (by simp [hk1])
  have hcomm := fun sid' p r' (hp : ¬ (p = 1 ∧ sid' = sid)) =>
    setRecord_comm_of_some s sid sid' p { r1 with key := some k } r' hp (by simp [hr1])
  rcases q with ⟨i, x⟩ | bq
  · fin_cases i
    · simp only [dummy0Step, fpakeNetStep, fpakeRouterStep, Fin.isValue, Fin.zero_eta,
        Finset.mem_singleton, ↓reduceIte, fpakeOnInput, PAKEState.isCorrupt_setRecord, PMF.map,
        PMF.pure_bind, Function.comp_apply]
      by_cases hc : s.isCorrupt 0 = true
      · simp [hc]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        cases x <;> simp only [PAKEState.getRecord_setRecord, Fin.reduceEq, false_and, ↓reduceIte]
        · cases s.getRecord 0 _ with
          | some _ => rfl
          | none => exact congrArg (fun t => PMF.pure (Sum.inl none, t, fg)) (hcomm _ 0 _ (by simp))
        · cases s.getRecord 0 _ <;> rfl
    · simp [dummy0Step, fpakeNetStep, fpakeRouterStep, PMF.map, PMF.pure_bind]
  · cases bq with
    | listSessions | readSession _ _ => simp [dummy0Step, fpakeNetStep, fpakeRouterStep,
        fpakeOnBackdoor, PAKEState.getView_eq_lookup, h1s, ProbComp.eval_pure, PMF.map,
        PMF.pure_bind, Function.comp_apply]
    | testPwd sid' p g =>
      by_cases hp1 : p = 1 ∧ sid' = sid
      · rcases hp1 with ⟨rfl, rfl⟩
        simp [dummy0Step, PAKEState.getRecord_setRecord, hr1,
          Option.isSome_iff_ne_none.mp hk1, PMF.map, PMF.pure_bind, Function.comp_apply]
      · have hne := dummy0Step_eq_map_of_ne sampleKey sid (.inr (.testPwd sid' p g))
          (fun _ h => by
            cases h
            exact hp1 ⟨rfl, rfl⟩)
        simp only [hne, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor,
          PAKEState.getRecord_setRecord, hp1, ↓reduceIte, ProbComp.eval_pure, PMF.map,
          PMF.pure_bind, Function.comp_def]
        cases s.getRecord p sid' with
        | none => rfl
        | some _ =>
          dsimp only
          split_ifs
          all_goals first | rfl | exact (by
            dsimp only
            exact congrArg (fun t => PMF.pure (_, t, fg)) (hcomm sid' p _ hp1))
    | newKey sid' p c =>
      have hns : sid' ≠ sid := fun hs => by
        subst hs
        fin_cases p
        · exact hn0 c rfl
        · exact hn1 c rfl
      have hp1 : ¬ (p = 1 ∧ sid' = sid) := fun h => hns h.2
      simp only [dummy0Step_eq_map_of_ne sampleKey sid (.inr (.newKey sid' p c))
          (fun _ h => by cases h),
        fpakeNetStep, fpakeRouterStep, eval_newKey_eq, PAKEState.getRecord_setRecord, hp1,
        ↓reduceIte, newKeyDist, newKeyTarget, PAKEState.secParam_setRecord,
        PAKEState.freshPartnerKey, PAKEState.isCorrupt_setRecord,
        show ¬ (partner p = 1 ∧ sid' = sid) from fun h => hns h.2, PMF.map_comp, Function.comp_def]
      cases s.getRecord p sid' with
      | none => simp
      | some _ =>
        dsimp only
        split_ifs
        · simp
        all_goals exact (by
          simp only [PMF.map_comp]
          exact congrArg (fun f => PMF.map f _)
            (funext fun _ => congrArg (fun t => (_, t, fg)) (hcomm sid' p _ hp1)))

private theorem fpakeNet0_step_rec1_other (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (s : PAKEState Key)
    (htp : ∀ g, q ≠ .inr (.testPwd sid 1 g))
    {y : RoutedNetR (PAKEOutput Key) PAKEBackR × PAKEState Key}
    (hy : y ∈ (fpakeNetStep sampleKey {0} q s).support) :
    (y.2.getRecord 1 sid = s.getRecord 1 sid ∧ hasKey0 sid y.2 = hasKey0 sid s) ∨
    ∃ p rp k, s.getRecord p sid = some rp ∧
      y.2 = s.setRecord p sid { rp with key := some k } ∧
      (∃ c, q = .inr (.newKey sid p c)) := by
  have hpres0 : ∀ p sid' r', ¬ (p = 1 ∧ sid' = sid) → r'.key = none →
      (s.getRecord p sid').bind PAKEPartyRecord.key = none →
      (s.setRecord p sid' r').getRecord 1 sid = s.getRecord 1 sid ∧
        hasKey0 sid (s.setRecord p sid' r') = hasKey0 sid s := fun p sid' r' hne hrk hsk => by
    refine ⟨by simp [PAKEState.getRecord_setRecord,
      show ¬ ((1 : Fin 2) = p ∧ sid = sid') from fun ⟨a, b⟩ => hne ⟨a.symm, b.symm⟩], ?_⟩
    simp only [hasKey0, PAKEState.getRecord_setRecord]
    split_ifs with he
    · rcases he with ⟨rfl, rfl⟩
      cases hs0 : s.getRecord 0 sid <;> simp_all
    · rfl
  rcases q with ⟨i, x⟩ | bq
  · fin_cases i
    · simp only [fpakeNetStep, fpakeRouterStep, Fin.isValue, Fin.zero_eta,
        Finset.mem_singleton, ↓reduceIte] at hy
      supp_cases hy
      dsimp only [fpakeOnInput]
      split_ifs
      · exact Or.inl ⟨rfl, rfl⟩
      · cases x
        · dsimp only
          cases hr0 : s.getRecord 0 _ with
          | some _ => exact Or.inl ⟨rfl, rfl⟩
          | none => exact Or.inl (hpres0 0 _ _ (by simp) rfl (by simp [hr0]))
        · dsimp only
          cases s.getRecord 0 _ <;> exact Or.inl ⟨rfl, rfl⟩
    · simp only [fpakeNetStep, fpakeRouterStep, Fin.isValue, Fin.mk_one,
        Finset.mem_singleton, Fin.reduceEq, ↓reduceIte] at hy
      supp_cases hy
      exact Or.inl ⟨rfl, rfl⟩
  · simp only [fpakeNetStep, fpakeRouterStep] at hy
    supp_cases hy with ⟨w, hw, rfl⟩
    cases bq with
    | listSessions | readSession _ _ =>
      simp only [fpakeOnBackdoor] at hw
      supp_cases hw
      exact Or.inl ⟨rfl, rfl⟩
    | testPwd sid' p g =>
      have hne : ¬ (p = 1 ∧ sid' = sid) := fun ⟨a, b⟩ => htp g (by rw [a, b])
      simp only [fpakeOnBackdoor] at hw
      cases hr : s.getRecord p sid' with
      | none =>
        simp only [hr] at hw
        supp_cases hw
        exact Or.inl ⟨rfl, rfl⟩
      | some rp =>
        simp only [hr] at hw
        split_ifs at hw with hc <;> supp_cases hw
        all_goals first
          | exact Or.inl ⟨rfl, rfl⟩
          | (simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
             exact Or.inl (hpres0 p sid' _ hne hc.2 (by simp [hr, hc.2])))
    | newKey sid' p c =>
      rcases mem_support_newKey sampleKey sid' p c s hw with hEq | ⟨rp, k, hrp, _, hEq⟩
      · exact Or.inl ⟨by rw [hEq], by rw [hEq]⟩
      · by_cases hsid : sid' = sid
        · exact Or.inr ⟨p, rp, k, hsid ▸ hrp, hsid ▸ hEq ▸ rfl, c, by rw [hsid]⟩
        · exact Or.inl ⟨by simp [hEq, PAKEState.getRecord_setRecord, Ne.symm hsid],
            by simp [hEq, hasKey0, PAKEState.getRecord_setRecord, Ne.symm hsid]⟩

private theorem dummy0Step_preserves_rec1_other (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
    (hn0 : ∀ c, q ≠ .inr (.newKey sid 0 c)) (hn1 : ∀ c, q ≠ .inr (.newKey sid 1 c))
    (s : PAKEState Key) {fg : Option (List Bool)}
    {y : RoutedNetR (PAKEOutput Key) PAKEBackR × (PAKEState Key × Option (List Bool))}
    (hy : y ∈ (dummy0Step sampleKey sid q (s, fg)).support) :
    (y.2.1.getRecord 1 sid = s.getRecord 1 sid ∨
      ∃ r1, s.getRecord 1 sid = some r1 ∧ r1.status = .fresh ∧ r1.key = none ∧
        y.2.1.getRecord 1 sid = some { r1 with status := .interrupted }) ∧
    hasKey0 sid y.2.1 = hasKey0 sid s := by
  by_cases ht : ∃ g, q = .inr (.testPwd sid 1 g)
  · rcases ht with ⟨g, rfl⟩
    simp only [dummy0Step, ↓reduceIte] at hy
    cases hr : s.getRecord 1 sid with
    | none =>
      simp only [hr] at hy
      supp_cases hy
      exact ⟨Or.inl hr, rfl⟩
    | some r1 =>
      simp only [hr] at hy
      split_ifs at hy with hc
      · supp_cases hy
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
        exact ⟨Or.inr ⟨r1, rfl, hc.1, hc.2, by simp [PAKEState.getRecord_setRecord]⟩, by
          simp [hasKey0, PAKEState.getRecord_setRecord]⟩
      · supp_cases hy
        exact ⟨Or.inl hr, rfl⟩
  · rw [dummy0Step_eq_map_of_ne sampleKey sid q (fun g h => ht ⟨g, h⟩)] at hy
    supp_cases hy with ⟨z, hz, rfl⟩
    rcases fpakeNet0_step_rec1_other sampleKey sid q s (fun g h => ht ⟨g, h⟩) hz with
      ⟨h1, h0⟩ | ⟨p, _, _, _, _, c, hq⟩
    · exact ⟨Or.inl h1, h0⟩
    · fin_cases p
      · exact absurd hq (hn0 c)
      · exact absurd hq (hn1 c)

private theorem dummy0Step_hydrate1_comm (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
    (hn0 : ∀ c, q ≠ .inr (.newKey sid 0 c)) (hn1 : ∀ c, q ≠ .inr (.newKey sid 1 c))
    (s : PAKEState Key) (fg : Option (List Bool))
    (k_cont : RoutedNetR (PAKEOutput Key) PAKEBackR → PAKEState Key → Option (List Bool) →
      PMF (Option (List Bool) × Option (List Bool))) :
    ((hydrate1 sampleKey κ sid s).bind fun t =>
      (dummy0Step sampleKey sid q (t, fg)).bind fun x => k_cont x.1 x.2.1 x.2.2) =
    (dummy0Step sampleKey sid q (s, fg)).bind fun x =>
      (hydrate1 sampleKey κ sid x.2.1).bind fun t' => k_cont x.1 t' x.2.2 := by
  cases hr1 : s.getRecord 1 sid with
  | none =>
    simp only [hydrate1, hr1, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun (r, s', fg') hy => ?_
    rcases (dummy0Step_preserves_rec1_other sampleKey sid q hn0 hn1 s hy).1 with h1 | ⟨_, h⟩
    · simp [h1.trans hr1]
    · simp [hr1] at h
  | some r1 =>
    by_cases hact : r1.key.isSome = true ∧ r1.status = .fresh ∧ hasKey0 sid s = false
    · rcases hact with ⟨hk1, hs1, hh0⟩
      simp only [hydrate1, hr1, hk1, hs1, beq_self_eq_true, Bool.and_self, hh0, Bool.not_false,
        ↓reduceIte, PMF.bind_map]
      have hcomm_k : ∀ k, (dummy0Step sampleKey sid q
          (s.setRecord 1 sid { password := r1.password, key := some k }, fg)).bind
            (fun x => k_cont x.1 x.2.1 x.2.2) =
          (dummy0Step sampleKey sid q (s, fg)).bind fun x =>
            k_cont x.1 (x.2.1.setRecord 1 sid { password := r1.password, key := some k }) x.2.2 :=
        fun k => by
          have hc := dummy0Step_set1_comm sampleKey sid q hn0 hn1 s r1 hr1 hk1 fg k
          simp only [hs1] at hc
          rw [hc, PMF.bind_map]
          rfl
      have hswap : ((sampleKey κ).eval.bind fun k =>
          (dummy0Step sampleKey sid q (s, fg)).bind fun x =>
            k_cont x.1 (x.2.1.setRecord 1 sid { password := r1.password, key := some k }) x.2.2) =
        (dummy0Step sampleKey sid q (s, fg)).bind fun x =>
          (sampleKey κ).eval.bind fun k =>
            k_cont x.1 (x.2.1.setRecord 1 sid { password := r1.password, key := some k }) x.2.2 :=
        by pmf_swap
      refine ((congrArg (PMF.bind _) (funext hcomm_k)).trans hswap).trans ?_
      refine PMF.bind_congr_on_support _ _ _ fun (r, s', fg') hy => ?_
      have hp := dummy0Step_preserves_rec1_other sampleKey sid q hn0 hn1 s hy
      have hr1' : s'.getRecord 1 sid = some r1 := by
        rcases hp.1 with h1 | ⟨r', hr', _, hkn, _⟩
        · exact h1.trans hr1
        · cases hr'.symm.trans hr1; simp [hkn] at hk1
      simp only [hr1', hk1, hs1, beq_self_eq_true, Bool.and_self, hp.2.trans hh0,
        Bool.not_false, ↓reduceIte, PMF.bind_map, Function.comp_def]
    · have hf : (r1.key.isSome && r1.status == .fresh && !hasKey0 sid s) = false := by
        cases a : r1.key.isSome <;> cases b : r1.status <;> cases c : hasKey0 sid s <;> simp_all
      simp only [hydrate1, hr1, hf, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
      refine PMF.bind_congr_on_support _ _ _ fun (r, s', fg') hy => ?_
      have hp := dummy0Step_preserves_rec1_other sampleKey sid q hn0 hn1 s hy
      rcases hp.1 with h1 | ⟨_, _, _, _, h2⟩
      · simp [h1.trans hr1, hp.2, hf]
      · simp [h2]

private theorem dummy0Step_other_eqMod (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
    (hn0 : ∀ c, q ≠ .inr (.newKey sid 0 c)) (hn1 : ∀ c, q ≠ .inr (.newKey sid 1 c))
    {s₁ s₂ : PAKEState Key} (h : EqModPwKey1 sid s₁ s₂) (hsec : s₁.secParam = κ)
    (hc0 : s₁.corrupt0 = true) (hc1 : s₁.corrupt1 = false) (fg : Option (List Bool))
    (k_cont : RoutedNetR (PAKEOutput Key) PAKEBackR → PAKEState Key → Option (List Bool) →
      PMF (Option (List Bool) × Option (List Bool)))
    (hcont : ∀ r fg' a b, EqModPwKey1 sid a b →
      a.secParam = κ → a.corrupt0 = true → a.corrupt1 = false →
      ((hydrate1 sampleKey κ sid a).bind fun t => k_cont r t fg') =
      ((hydrate1 sampleKey κ sid b).bind fun t => k_cont r t fg')) :
    ((hydrate1 sampleKey κ sid s₁).bind fun t =>
      (dummy0Step sampleKey sid q (t, fg)).bind fun (r, y) => k_cont r y.1 y.2) =
    ((hydrate1 sampleKey κ sid s₂).bind fun t =>
      (dummy0Step sampleKey sid q (t, fg)).bind fun (r, y) => k_cont r y.1 y.2) := by
  rw [dummy0Step_hydrate1_comm sampleKey κ sid q hn0 hn1 s₁ fg k_cont,
      dummy0Step_hydrate1_comm sampleKey κ sid q hn0 hn1 s₂ fg k_cont]
  have h1 : ∀ {p : Fin 2} {sid' : PAKESessionId}, ¬ (p = 1 ∧ sid' = sid) →
      s₁.getRecord p sid' = s₂.getRecord p sid' := fun hne => h.2.2.2.2.1 _ _ hne
  rcases q with ⟨i, _⟩ | bq
  · fin_cases i
    · simpa [dummy0Step, fpakeNetStep, fpakeRouterStep, fpakeOnInput, PAKEState.isCorrupt,
        hc0, h.2.1.symm.trans hc0, PMF.map, PMF.pure_bind] using hcont _ _ _ _ h hsec hc0 hc1
    · simpa [dummy0Step, fpakeNetStep, fpakeRouterStep, fpakeOnInput, PMF.map,
        PMF.pure_bind] using hcont _ _ _ _ h hsec hc0 hc1
  · cases bq with
    | listSessions | readSession _ _ =>
      simpa [dummy0Step, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor,
        PAKEState.getView_eq_lookup, h.2.2.2.1, ProbComp.eval_pure, PMF.map, PMF.pure_bind] using
        hcont _ _ _ _ h hsec hc0 hc1
    | testPwd sid' p g =>
      by_cases hp1 : p = 1 ∧ sid' = sid
      · rcases hp1 with ⟨rfl, rfl⟩
        cases hr1 : s₁.getRecord 1 sid' <;> cases hr2 : s₂.getRecord 1 sid'
        · simpa [dummy0Step, hr1, hr2, PMF.pure_bind] using hcont _ _ _ _ h hsec hc0 hc1
        · exact absurd h.2.2.2.2.2 (by simp [hr1, hr2])
        · exact absurd h.2.2.2.2.2 (by simp [hr1, hr2])
        · rename_i r₁ r₂
          rcases eqMod_get1 h hr1 hr2 with ⟨hs, hk⟩
          have hn : r₁.key.isNone = r₂.key.isNone := by
            cases a : r₁.key <;> cases b : r₂.key <;>
              simp only [a, b, Option.isNone_none, Option.isNone_some,
                Option.isSome_none, Option.isSome_some] at hk ⊢ <;>
              exact absurd hk (by decide)
          simp only [dummy0Step, ↓reduceIte, hr1, hr2, hs, hn]
          split_ifs
          · simpa only [PMF.pure_bind] using hcont _ _ _ _ (eqMod_set1 sid' h
              (r₁ := { r₁ with status := .interrupted }) (r₂ := { r₂ with status := .interrupted })
              rfl hk) hsec hc0 hc1
          · simpa only [PMF.pure_bind] using hcont _ _ _ _ h hsec hc0 hc1
      · simp only [dummy0Step_eq_map_of_ne sampleKey sid (.inr (.testPwd sid' p g))
            (fun _ he => by cases he; exact hp1 ⟨rfl, rfl⟩),
          fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, h1 hp1, ProbComp.eval_pure,
          PMF.map, PMF.pure_bind, Function.comp_def]
        cases s₂.getRecord p sid' with
        | none => exact hcont _ _ _ _ h hsec hc0 hc1
        | some _ => dsimp only; split_ifs <;> first
            | exact hcont _ _ _ _ (eqMod_setRecord sid h _ _ _ hp1) hsec hc0 hc1
            | exact hcont _ _ _ _ h hsec hc0 hc1
    | newKey sid' p c =>
      have hns : sid' ≠ sid := fun hs => by
        subst hs
        fin_cases p
        · exact hn0 c rfl
        · exact hn1 c rfl
      have hp1 : ¬ (p = 1 ∧ sid' = sid) := fun h => hns h.2
      simp only [dummy0Step_eq_map_of_ne sampleKey sid (.inr (.newKey sid' p c))
          (fun _ h => by cases h),
        fpakeNetStep, fpakeRouterStep, eval_newKey_eq, h1 hp1, h.1, newKeyDist, newKeyTarget,
        PAKEState.freshPartnerKey, show ∀ p, s₁.isCorrupt p = s₂.isCorrupt p from fun _ => by
          simp [PAKEState.isCorrupt, h.2.1, h.2.2.1],
        h1 (show ¬ (partner p = 1 ∧ sid' = sid) from fun h => hns h.2), PMF.bind_map,
        Function.comp_def]
      cases s₂.getRecord p sid' with
      | none => simpa only [PMF.pure_bind] using hcont _ _ _ _ h hsec hc0 hc1
      | some rec =>
        by_cases hk : rec.key.isSome = true
        · simpa only [hk, ↓reduceIte, PMF.pure_bind] using hcont _ _ _ _ h hsec hc0 hc1
        · simp only [hk, Bool.false_eq_true, ↓reduceIte, PMF.bind_map, Function.comp_def]
          exact congrArg (PMF.bind _) (funext fun _ =>
            hcont _ _ _ _ (eqMod_setRecord sid h _ _ _ hp1) hsec hc0 hc1)

private theorem runWith_dummy0_eqMod {α : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α)
    (k_cont : α → PAKEState Key → Option (List Bool) →
      PMF (Option (List Bool) × Option (List Bool)))
    (hk_cont : ∀ a fg s₁ s₂, EqModPwKey1 sid s₁ s₂ →
      ((hydrate1 sampleKey κ sid s₁).bind fun t => k_cont a t fg) =
      ((hydrate1 sampleKey κ sid s₂).bind fun t => k_cont a t fg))
    {s₁ s₂ : PAKEState Key} (h : EqModPwKey1 sid s₁ s₂)
    (hsec : s₁.secParam = κ) (hc0 : s₁.corrupt0 = true) (hc1 : s₁.corrupt1 = false)
    (fg : Option (List Bool)) :
    ((hydrate1 sampleKey κ sid s₁).bind fun t =>
      (ProbOracleComp.runWith (dummy0Step sampleKey sid) prog (t, fg)).bind fun (a, y) =>
        k_cont a y.1 y.2) =
    ((hydrate1 sampleKey κ sid s₂).bind fun t =>
      (ProbOracleComp.runWith (dummy0Step sampleKey sid) prog (t, fg)).bind fun (a, y) =>
        k_cont a y.1 y.2) := by
  induction prog using ProbOracleComp.induction generalizing s₁ s₂ fg with
  | pure a => simpa only [ProbOracleComp.runWith_pure, PMF.pure_bind] using hk_cont a fg s₁ s₂ h
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.bind_bind]
    have hsw : ∀ s, ((hydrate1 sampleKey κ sid s).bind fun t =>
        (ProbComp.unifFin n).eval.bind fun r =>
          (ProbOracleComp.runWith (dummy0Step sampleKey sid) (cont r) (t, fg)).bind
            fun (a, y) => k_cont a y.1 y.2) =
      (ProbComp.unifFin n).eval.bind fun r => (hydrate1 sampleKey κ sid s).bind fun t =>
        (ProbOracleComp.runWith (dummy0Step sampleKey sid) (cont r) (t, fg)).bind fun (a, y) =>
          k_cont a y.1 y.2 := fun _ => by pmf_swap
    rw [hsw s₁, hsw s₂]
    exact congrArg (PMF.bind _) (funext fun r => ih r h hsec hc0 hc1 fg)
  | query_bind q _ ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind]
    by_cases hnk0 : ∃ c, q = .inr (.newKey sid 0 c)
    · rcases hnk0 with ⟨c, rfl⟩
      exact dummy0Step_newKey0_eqMod sampleKey κ sid c h hsec hc0 hc1 fg
        (fun r a fg' => (ProbOracleComp.runWith (dummy0Step sampleKey sid) _ (a, fg')).bind
          fun (a', y') => k_cont a' y'.1 y'.2)
        (fun r a b hab ha hb hc => ih r hab ha hb hc fg)
    by_cases hnk1 : ∃ c, q = .inr (.newKey sid 1 c)
    · rcases hnk1 with ⟨c, rfl⟩
      exact dummy0Step_newKey1_eqMod sampleKey κ sid c h hsec hc0 hc1 fg
        (fun r a fg' => (ProbOracleComp.runWith (dummy0Step sampleKey sid) _ (a, fg')).bind
          fun (a', y') => k_cont a' y'.1 y'.2)
        (fun r a b hab ha hb hc => ih r hab ha hb hc fg)
    · exact dummy0Step_other_eqMod sampleKey κ sid q (fun c hc => hnk0 ⟨c, hc⟩)
        (fun c hc => hnk1 ⟨c, hc⟩) h hsec hc0 hc1 fg
        (fun r a fg' => (ProbOracleComp.runWith (dummy0Step sampleKey sid) _ (a, fg')).bind
          fun (a', y') => k_cont a' y'.1 y'.2)
        (fun r fg' a b hab ha hb hc => ih r hab ha hb hc fg')

private theorem fpakeNet0_step_preserves (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId)
    (pw : List Bool) (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (s : PAKEState Key)
    (hpw : ∀ r, s.getRecord 1 sid = some r → r.password = pw)
    (htp : ∀ g, q ≠ .inr (.testPwd sid 1 g))
    {y : RoutedNetR (PAKEOutput Key) PAKEBackR × PAKEState Key}
    (hy : y ∈ (fpakeNetStep sampleKey {0} q s).support) :
    (∀ r, s.getRecord 1 sid = some r → r.status = .interrupted →
      ∃ r', y.2.getRecord 1 sid = some r' ∧ r'.status = .interrupted) ∧
    (∀ r, y.2.getRecord 1 sid = some r → r.password = pw) := by
  rcases fpakeNet0_step_rec1_other sampleKey sid q s htp hy with ⟨h1, _⟩ | ⟨p, rp, k, hrp, hEq, _⟩
  · exact ⟨fun r hr hs => ⟨r, h1 ▸ hr, hs⟩, fun r hr => hpw r (h1 ▸ hr)⟩
  · rw [hEq]
    refine ⟨fun r hr hs => ?_, fun r hr => ?_⟩
    · fin_cases p
      · exact ⟨r, by simpa [PAKEState.getRecord_setRecord] using hr, hs⟩
      · cases hr.symm.trans hrp
        exact ⟨{ rp with key := some k }, by simp [PAKEState.getRecord_setRecord], hs⟩
    · simp only [PAKEState.getRecord_setRecord] at hr
      split_ifs at hr with he
      · rcases he with ⟨hp, _⟩
        subst hp
        cases hr
        exact hpw rp hrp
      · exact hpw r hr

private theorem fpakeNet0_le_dummy0 {α : Type} (sampleKey : ℕ → ProbComp Key)
    (sid : PAKESessionId) (pw : List Bool)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α)
    (s : PAKEState Key) (fg : Option (List Bool)) (hfg : fg ≠ some pw)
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
  have hbad_run : ∀ (p2 : ProbOracleComp _ α) s2,
      ((ProbOracleComp.runWith (dummy0Step sampleKey sid) p2 (s2, some pw)).bind fD) true = 1 :=
    fun p2 s2 => le_antisymm (PMF.coe_le_one _ _) (by
      rw [PMF.bind_apply, ← PMF.tsum_coe
        (ProbOracleComp.runWith (dummy0Step sampleKey sid) p2 (s2, some pw))]
      refine tsum_le_tsum fun ⟨a, s', fg'⟩ => ?_
      by_cases hx : (a, s', fg') ∈
          (ProbOracleComp.runWith (dummy0Step sampleKey sid) p2 (s2, some pw)).support
      · have hfg' := dummy0_fg_mono sampleKey sid p2 s2 pw a s' fg' hx
        subst hfg'
        simp only [hbad a s', mul_one]
        exact le_rfl
      · rw [show ProbOracleComp.runWith (dummy0Step sampleKey sid) p2 (s2, some pw)
          (a, s', fg') = 0 by rwa [PMF.mem_support_iff, not_not] at hx, zero_mul])
  induction prog using ProbOracleComp.induction generalizing s fg with
  | pure a => simpa [ProbOracleComp.runWith_pure] using hbase a s fg hfg hinv hpw
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.bind_bind, PMF.bind_apply]
    exact tsum_le_tsum fun r => mul_le_mul_right (ih r s fg hfg hinv hpw) _
  | query_bind q _ ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind]
    by_cases htp : ∃ g, q = .inr (.testPwd sid 1 g)
    · rcases htp with ⟨g, rfl⟩
      cases hr1 : s.getRecord 1 sid with
      | none =>
        simpa [dummy0Step, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, hr1] using
          ih (.inr (.testResult false)) s fg hfg hinv hpw
      | some r1 =>
        by_cases htr : r1.status = .fresh ∧ r1.key = none
        · cases fg with
          | some _ =>
            rcases hinv rfl with ⟨_, hr', hs'⟩
            cases hr'.symm.trans hr1
            exact absurd (htr.1.symm.trans hs') PAKEStatus.noConfusion
          | none =>
            by_cases hg : g = pw
            · subst hg
              simp only [dummy0Step, ↓reduceIte, hr1, htr.1, htr.2, beq_self_eq_true,
                Option.isNone_none, Bool.and_self, PMF.pure_bind]
              exact (hbad_run _ _) ▸ PMF.coe_le_one _ _
            · simp only [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, dummy0Step, ↓reduceIte,
                hr1, htr.1, htr.2, hpw r1 hr1, beq_self_eq_true, Option.isNone_none, Bool.and_self,
                beq_false_of_ne hg, ProbComp.eval_pure, PMF.map, PMF.pure_bind,
                Function.comp_def, Bool.false_eq_true]
              exact ih (.inr (.testResult false))
                (s.setRecord 1 sid { password := pw, status := .interrupted }) (some g)
                (fun he => hg (Option.some.inj he))
                (fun _ => ⟨{ password := pw, status := .interrupted },
                  by simp [PAKEState.getRecord_setRecord], rfl⟩)
                (fun _ hr => by
                  simp only [PAKEState.getRecord_setRecord, and_self, ↓reduceIte,
                    Option.some.injEq] at hr
                  exact congrArg PAKEPartyRecord.password hr.symm)
        · have hf : (r1.status == .fresh && r1.key.isNone) = false := by
            cases h1 : r1.status <;> cases h2 : r1.key <;> simp_all
          simpa [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, dummy0Step, hr1, hf] using
            ih (.inr (.testResult false)) s fg hfg hinv hpw
    · rw [dummy0Step_eq_map_of_ne sampleKey sid q (fun g h => htp ⟨g, h⟩),
        PMF.bind_map, PMF.bind_apply, PMF.bind_apply]
      refine tsum_le_tsum fun y => ?_
      by_cases hy : y ∈ (fpakeNetStep sampleKey {0} q s).support
      · have hpres := fpakeNet0_step_preserves sampleKey sid pw q s hpw
          (fun g h => htp ⟨g, h⟩) hy
        exact mul_le_mul_right (ih y.1 y.2 fg hfg (fun hs =>
          let ⟨r, hr, hi⟩ := hinv hs
          hpres.1 r hr hi) hpres.2) _
      · rw [show fpakeNetStep sampleKey {0} q s y = 0 by
          rwa [PMF.mem_support_iff, not_not] at hy, zero_mul]
        exact zero_le

/-- Bounds matching `pw` against a fresh honest party-`1` session `(1, sid)` under
`fpakeNetStep sampleKey {0}` by matching either the program output or the first unclosed
`testPwd sid 1` guess under a `pw`-independent distribution `ν`. -/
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
  let s0 (pw : List Bool) : PAKEState Key :=
    { secParam := κ, corrupt0 := true, corrupt1 := false,
      sessions := [({ party := 1, sid := sid },
        { password := pw, status := .fresh, key := none })] }
  let ν : PMF (Option (List Bool) × Option (List Bool)) :=
    (ProbOracleComp.runWith (dummy0Step sampleKey sid) np (s0 [], none)).map
      fun x => (x.1, x.2.2)
  refine ⟨ν, fun pw => ?_⟩
  have h1 := fpakeNet0_le_dummy0 sampleKey sid pw np (s0 pw) none (by simp) (by simp)
    (fun r hr => by
      simp only [s0, PAKEState.getRecord, List.lookup, beq_self_eq_true, Option.some.injEq] at hr
      exact hr ▸ rfl)
    (fun x => PMF.pure (decide (x.1 = some pw)))
    (fun x => PMF.pure (decide (x.1 = some pw || x.2.2 = some pw)))
    (fun a _ _ _ _ _ => by by_cases hp : a = some pw <;> simp [hp])
    (fun _ _ => by simp)
  have hm := runWith_dummy0_eqMod sampleKey κ sid np
    (fun a _ fg' => PMF.pure (a, fg'))
    (fun _ _ _ _ _ => by simp [PMF.bind_const])
    (s₁ := s0 pw) (s₂ := s0 [])
    ⟨rfl, rfl, rfl, by simp [s0, PAKEState.sessionViews, PAKEPartyRecord.toView],
      fun p' s' hne => by
        have hk : ({ party := p', sid := s' } : PAKESessionKey) ≠ { party := 1, sid := sid } :=
          fun he => hne ⟨congrArg PAKESessionKey.party he, congrArg PAKESessionKey.sid he⟩
        simp only [s0, PAKEState.getRecord, List.lookup]
        rw [beq_false_of_ne hk],
      by simp [s0, PAKEState.getRecord]⟩
    rfl rfl rfl none
  simp only [hydrate1, s0, PAKEState.getRecord, List.lookup, beq_self_eq_true,
    Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind] at hm
  have heq_ν : (ProbOracleComp.runWith (dummy0Step sampleKey sid) np (s0 pw, none)).bind
      (fun x => PMF.pure (decide (x.1 = some pw || x.2.2 = some pw))) =
      ν.map fun (g?, fg?) => decide (g? = some pw || fg? = some pw) := by
    dsimp only [ν, s0, PMF.map, Function.comp_def]
    rw [← hm, PMF.bind_bind]
    simp [PMF.pure_bind]
  rw [heq_ν] at h1
  exact h1

end Cslib.Crypto.Protocols.UC.PAKE
