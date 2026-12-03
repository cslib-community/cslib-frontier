/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Ports
import CslibFrontier.Languages.Probabilistic.Oracle.Support

/-!
# Internal Single-Step Support Classification for `roCommitSim`

Internal helpers shared by `ROCommitment.Certificates` and `ROCommitment.Realize`:
classifies every supported transition of `roCommitSim` (`SimStepCase`) and proves
`lt_two_pow_dyadic`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ROCommitmentInternal.SimStepCase`: nine-branch support classification
  covering every transition of `roCommitSim saltBits outBits`.

## Main results

* `Cslib.Crypto.Protocols.UC.ROCommitmentInternal.lt_two_pow_dyadic`: every value in the support of
  `dyadicSample bits κ` is strictly below `2 ^ bits κ`.
* `Cslib.Crypto.Protocols.UC.ROCommitmentInternal.roCommitSim_step_cases`: every supported
  single-step transition of `roCommitSim` falls into `SimStepCase`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.ROCommitmentInternal

open Cslib.Probability Turing.MultiTapeTM
open OracleComp (mem_supportWith_bind_iff eq_of_mem_supportWith_pure)

/-- Every sample in the support of `dyadicSample bits κ` is strictly below `2 ^ bits κ`. -/
theorem lt_two_pow_dyadic {bits : ℕ → ℕ} {κ y : ℕ}
    (hy : y ∈ (dyadicSample bits κ).eval.support) : y < 2 ^ bits κ := by
  by_contra h
  rw [PMF.mem_support_iff, eval_dyadicSample_apply] at hy
  simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at hy

/-- Single-step support classification for `roCommitSim saltBits outBits`. -/
inductive SimStepCase (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : ROCommitRoutedQ) (s : ROCommitSimState) (r : ROCommitRoutedR)
    (s' : ROCommitSimState) : Prop
  | stay (hr : (roCommitRealNetPort.reply r).length ≤ 4) (hs : s' = s)
  | oldCommit (h : ℕ) (hsc : s.simCommit = some h)
      (hr : r = .inr (.inl (.commitMsg (some h)))) (hs : s' = s)
  | newCommit (h : ℕ) (hsc : s.simCommit = none) (hh : h < 2 ^ outBits κ)
      (hr : r = .inr (.inl (.commitMsg (some h)))) (hs : s' = { s with simCommit := some h })
  | oldOpen (o : ROCommitQuery) (hso : s.simOpen = some o)
      (hr : r = .inr (.inl (.openMsg (some o)))) (hs : s' = s)
  | newOpen (b : Bool) (rv h : ℕ) (hso : s.simOpen = none) (hrv : rv < 2 ^ saltBits κ)
      (hh : s.simCommit = some h ∨ s.simCommit = none ∧ h < 2 ^ outBits κ)
      (hr : r = .inr (.inl (.openMsg (some (b, rv)))))
      (hs : s' = ⟨((b, rv), h) :: s.cache, some h, some (b, rv), s.recState, s.extracted⟩)
  | delCommit (c : ℕ) (hq : q = .inr (.inl (.deliverCommit c))) (hwait : s.recState = .waiting)
      (sc' : Option ℕ) (rs' : ROCommitSimRec) (ex' : Option Bool)
      (hsc : sc' = s.simCommit ∨ s.simCommit = none ∧ ∃ h < 2 ^ outBits κ, sc' = some h)
      (hrs : rs' = .waiting ∨ rs' = .committed c ∧ ((0 : Fin 2) ∈ C ∨ sc' = some c))
      (hr : r = .inr (.inl .ack)) (hs : s' = ⟨s.cache, sc', s.simOpen, rs', ex'⟩)
  | delOpenReveal (b : Bool) (rv hRec : ℕ) (h0 : (0 : Fin 2) ∉ C)
      (hrec : s.recState = .committed hRec) (hso : s.simOpen = none) (hrv : rv < 2 ^ saltBits κ)
      (rs' : ROCommitSimRec) (hrs : rs' = .committed hRec ∨ rs' = .opened)
      (hr : r = .inr (.inl .ack))
      (hs : s' = ⟨((b, rv), hRec) :: s.cache, s.simCommit, some (b, rv), rs', s.extracted⟩)
  | closeRec (hRec : ℕ) (hrec : s.recState = .committed hRec)
      (hr : r = .inr (.inl .ack)) (hs : s' = { s with recState := .opened })
  | roEval (rq : ROCommitQuery) (v : ℕ) (ca' : List (ROCommitQuery × ℕ)) (rs' : ROCommitSimRec)
      (hqL : (encNat rq.2).length ≤ (roCommitRealNetPort.query q).length)
      (hm : (v, ca') ∈ (memoize (fun _ => (dyadicSample outBits κ).eval) rq s.cache).support)
      (hrs : rs' = s.recState ∨ (∃ hRec, s.recState = .committed hRec) ∧ rs' = .opened)
      (hr : r = .inr (.inl .ack) ∨ r = .inr (.inr (.inl (some v))) ∨ r = .inr (.inr (.inr v)))
      (hs : s' = ⟨ca', s.simCommit, s.simOpen, rs', s.extracted⟩)

private abbrev idSpec := probOracleSpec (netSpec ComIdealNetQ ComIdealNetR)

private theorem stayP {sb ob : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : ROCommitRoutedQ}
    {s : ROCommitSimState} {r : ROCommitRoutedR} {y : ROCommitRoutedR × ROCommitSimState}
    (hr : (roCommitRealNetPort.reply r).length ≤ 4)
    (hy : y ∈ OracleComp.support (spec := idSpec) (pure (r, s))) :
    SimStepCase sb ob κ C q s y.1 y.2 :=
  eq_of_mem_supportWith_pure hy ▸ .stay hr rfl

private theorem supp_lt {bits : ℕ → ℕ} {κ v : ℕ}
    (h : v ∈ OracleComp.supportWith (fun _ => Set.univ)
      (ProbOracleComp.sample (spec := netSpec ComIdealNetQ ComIdealNetR) (dyadicSample bits κ))) :
    v < 2 ^ bits κ :=
  lt_two_pow_dyadic (by rwa [← ProbOracleComp.support_sample])

private theorem supp_qPure {bq : ComIdealNetQ} {r : ROCommitRoutedR} {s' : ROCommitSimState}
    {y : ROCommitRoutedR × ROCommitSimState}
    (h : y ∈ OracleComp.support (spec := idSpec) (queryNet bq >>= fun _ => pure (r, s'))) :
    y = (r, s') := by
  obtain ⟨_, -, h2⟩ := mem_supportWith_bind_iff.mp h
  exact eq_of_mem_supportWith_pure h2

private theorem supp_ro {ob : ℕ → ℕ} {κ : ℕ} {rq : ROCommitQuery} {s : ROCommitSimState}
    {z : ℕ × ROCommitSimState} (h : z ∈ OracleComp.support ((simROEval ob κ rq).run s)) :
    ∃ ca', (z.1, ca') ∈ (memoize (fun _ => (dyadicSample ob κ).eval) rq s.cache).support ∧
      z.2 = { s with cache := ca' } := by
  rcases z with ⟨v, s'⟩
  simp only [simROEval, StateT.run] at h
  obtain ⟨⟨_, ca'⟩, hm, h1⟩ := mem_supportWith_bind_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_mem_supportWith_pure h1)
  change (v, ca') ∈ OracleComp.support (ProbOracleComp.sample _) at hm
  rw [ProbOracleComp.support_sample, ProbComp.eval_memoize] at hm
  exact ⟨ca', hm, rfl⟩

private theorem supp_ro_pure {sb ob : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : ROCommitRoutedQ}
    {rq : ROCommitQuery} {s : ROCommitSimState} {wrap : ℕ → ROCommitRoutedR}
    {y : ROCommitRoutedR × ROCommitSimState}
    (hqL : (encNat rq.2).length ≤ (roCommitRealNetPort.query q).length)
    (hw : ∀ v, wrap v = .inr (.inl .ack) ∨ wrap v = .inr (.inr (.inl (some v))) ∨
      wrap v = .inr (.inr (.inr v)))
    (hy : y ∈ OracleComp.support (spec := idSpec)
      ((simROEval ob κ rq).run s >>= fun z => pure (wrap z.1, z.2))) :
    SimStepCase sb ob κ C q s y.1 y.2 := by
  obtain ⟨⟨v, _⟩, hs₁, h2⟩ := mem_supportWith_bind_iff.mp hy
  obtain rfl := eq_of_mem_supportWith_pure h2
  obtain ⟨ca', hm, rfl⟩ := supp_ro hs₁
  exact .roEval rq v ca' s.recState hqL hm (.inl rfl) (hw v) rfl

private theorem step_read_aux {sb ob : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : ROCommitRoutedQ}
    {s : ROCommitSimState} {y : ROCommitRoutedR × ROCommitSimState} {α : Type}
    (opt : Option α) (rNone : ROCommitRoutedR) (rSome : α → ROCommitRoutedR)
    {prog : ProbOracleComp (netSpec ComIdealNetQ ComIdealNetR) (ROCommitRoutedR × ROCommitSimState)}
    (hy : y ∈ OracleComp.support (spec := idSpec) prog)
    (hrNone : (roCommitRealNetPort.reply rNone).length ≤ 4)
    (heq0 : (0 : Fin 2) ∈ C → prog = pure (rNone, s))
    (heqSome : (0 : Fin 2) ∉ C → ∀ a, opt = some a → prog = pure (rSome a, s))
    (hSome : ∀ a, opt = some a → SimStepCase sb ob κ C q s (rSome a) s)
    (hNone : (0 : Fin 2) ∉ C → opt = none → y ∈ OracleComp.support (spec := idSpec) prog →
      SimStepCase sb ob κ C q s y.1 y.2) :
    SimStepCase sb ob κ C q s y.1 y.2 := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · rw [heq0 h0] at hy
    exact stayP hrNone hy
  cases hopt : opt with
  | some a =>
    rw [heqSome h0 a hopt] at hy
    obtain rfl := eq_of_mem_supportWith_pure hy
    exact hSome a hopt
  | none =>
    exact hNone h0 hopt hy

private theorem step_readCommit (sb ob : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (s : ROCommitSimState) {y : ROCommitRoutedR × ROCommitSimState}
    (hy : y ∈ OracleComp.support
      (((roCommitSim sb ob κ C).handle (.inr (.inl .readCommit))).run s)) :
    SimStepCase sb ob κ C (.inr (.inl .readCommit)) s y.1 y.2 := by
  refine step_read_aux s.simCommit (.inr (.inl (.commitMsg none)))
    (fun h => .inr (.inl (.commitMsg (some h)))) hy (by decide)
    (fun h0 => by simp [roCommitSim, StateT.run, h0])
    (fun h0 h hsc => by simp [roCommitSim, StateT.run, h0, hsc])
    (fun h hsc => .oldCommit h hsc rfl rfl)
    fun h0 hsc h1 => ?_
  simp only [roCommitSim, StateT.run, h0, ↓reduceIte, hsc] at h1
  obtain ⟨res, -, h2⟩ := mem_supportWith_bind_iff.mp h1
  rcases res with _ | (_ | _) <;> try exact stayP (by decide) h2
  obtain ⟨h, hh, h3⟩ := mem_supportWith_bind_iff.mp h2
  obtain rfl := eq_of_mem_supportWith_pure h3
  exact .newCommit h hsc (supp_lt hh) rfl rfl

private theorem step_readOpen (sb ob : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (s : ROCommitSimState) {y : ROCommitRoutedR × ROCommitSimState}
    (hy : y ∈ OracleComp.support
      (((roCommitSim sb ob κ C).handle (.inr (.inl .readOpen))).run s)) :
    SimStepCase sb ob κ C (.inr (.inl .readOpen)) s y.1 y.2 := by
  refine step_read_aux s.simOpen (.inr (.inl (.openMsg none)))
    (fun o => .inr (.inl (.openMsg (some o)))) hy (by decide)
    (fun h0 => by simp [roCommitSim, StateT.run, h0])
    (fun h0 o hso => by simp [roCommitSim, StateT.run, h0, hso])
    (fun o hso => .oldOpen o hso rfl rfl)
    fun h0 hso h1 => ?_
  simp only [roCommitSim, StateT.run, h0, ↓reduceIte, hso] at h1
  obtain ⟨res, -, h2⟩ := mem_supportWith_bind_iff.mp h1
  rcases res with _ | (_ | (_ | b)) <;> try exact stayP (by decide) h2
  cases hsc : s.simCommit with
  | some h =>
    simp only [hsc] at h2
    obtain ⟨h', hh, h3⟩ := mem_supportWith_bind_iff.mp h2
    have eh : h' = h := eq_of_mem_supportWith_pure hh
    subst eh
    obtain ⟨rv, hrv, h4⟩ := mem_supportWith_bind_iff.mp h3
    obtain rfl := eq_of_mem_supportWith_pure h4
    exact .newOpen b rv h' hso (supp_lt hrv) (.inl hsc) rfl rfl
  | none =>
    simp only [hsc] at h2
    obtain ⟨h, hh, h3⟩ := mem_supportWith_bind_iff.mp h2
    obtain ⟨rv, hrv, h4⟩ := mem_supportWith_bind_iff.mp h3
    obtain rfl := eq_of_mem_supportWith_pure h4
    exact .newOpen b rv h hso (supp_lt hrv) (.inr ⟨hsc, supp_lt hh⟩) rfl rfl

private theorem step_delCommit (sb ob : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (c : ℕ)
    (s : ROCommitSimState) {y : ROCommitRoutedR × ROCommitSimState}
    (hy : y ∈ OracleComp.support
      (((roCommitSim sb ob κ C).handle (.inr (.inl (.deliverCommit c)))).run s)) :
    SimStepCase sb ob κ C (.inr (.inl (.deliverCommit c))) s y.1 y.2 := by
  dsimp only [roCommitSim, StateT.run] at hy
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, ↓reduceIte] at hy
    exact stayP (by decide) hy
  simp only [h1, ↓reduceIte] at hy
  cases hrs : s.recState with
  | committed _ | opened =>
    rw [hrs] at hy
    exact stayP (by decide) hy
  | waiting =>
    rw [hrs] at hy
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte] at hy
      obtain ⟨_, -, h2⟩ := mem_supportWith_bind_iff.mp hy
      obtain rfl := supp_qPure h2
      exact .delCommit c rfl hrs _ _ _ (.inl rfl) (.inr ⟨rfl, .inl h0⟩) rfl rfl
    simp only [h0, ↓reduceIte] at hy
    cases hsc : s.simCommit with
    | some h =>
      rw [hsc] at hy
      by_cases hch : c = h <;> simp only [hch, ↓reduceIte] at hy
      · obtain rfl := supp_qPure hy
        exact .delCommit c rfl hrs s.simCommit (.committed c) s.extracted (.inl rfl)
          (.inr ⟨rfl, .inr (hch ▸ hsc)⟩) rfl (by simp only [hsc, hch])
      · exact stayP (by decide) hy
    | none =>
      rw [hsc] at hy
      obtain ⟨res, -, h2⟩ := mem_supportWith_bind_iff.mp hy
      rcases res with _ | (_ | _) <;> try exact stayP (by decide) h2
      obtain ⟨h, hh, h3⟩ := mem_supportWith_bind_iff.mp h2
      by_cases hch : c = h <;> simp only [hch, ↓reduceIte] at h3
      · obtain rfl := supp_qPure h3
        exact .delCommit c rfl hrs (some h) (.committed c) s.extracted
          (.inr ⟨hsc, h, supp_lt hh, rfl⟩) (.inr ⟨rfl, .inr (hch ▸ rfl)⟩) rfl (by simp only [hch])
      · obtain rfl := eq_of_mem_supportWith_pure h3
        exact .delCommit c rfl hrs (some h) .waiting s.extracted
          (.inr ⟨hsc, h, supp_lt hh, rfl⟩) (.inl rfl) rfl rfl

private theorem step_delOpen (sb ob : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (o : ROCommitQuery)
    (s : ROCommitSimState) {y : ROCommitRoutedR × ROCommitSimState}
    (hy : y ∈ OracleComp.support
      (((roCommitSim sb ob κ C).handle (.inr (.inl (.deliverOpen o)))).run s)) :
    SimStepCase sb ob κ C (.inr (.inl (.deliverOpen o))) s y.1 y.2 := by
  dsimp only [roCommitSim, StateT.run] at hy
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, ↓reduceIte] at hy
    exact stayP (by decide) hy
  simp only [h1, ↓reduceIte] at hy
  cases hrs : s.recState with
  | waiting | opened =>
    rw [hrs] at hy
    exact stayP (by decide) hy
  | committed hRec =>
    rw [hrs] at hy
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte] at hy
      obtain ⟨⟨v, _⟩, hs₁, h2⟩ := mem_supportWith_bind_iff.mp hy
      obtain ⟨ca', hm, rfl⟩ := supp_ro hs₁
      have hqL := length_encNat_le_roCommitRealNetPort_deliverOpen o
      by_cases hc : v = hRec ∧ s.extracted = some o.1
      · simp only [hc] at h2
        obtain ⟨_, -, h3⟩ := mem_supportWith_bind_iff.mp h2
        obtain rfl := supp_qPure h3
        exact .roEval o v ca' .opened hqL hm (.inr ⟨⟨hRec, hrs⟩, rfl⟩) (.inl rfl)
          (by simp only [hc.2])
      · simp only [hc, ↓reduceIte] at h2
        obtain rfl := eq_of_mem_supportWith_pure h2
        exact .roEval o v ca' s.recState hqL hm (.inl rfl) (.inl rfl) rfl
    simp only [h0, ↓reduceIte] at hy
    cases hso : s.simOpen with
    | some o' =>
      rw [hso] at hy
      by_cases heo : o = o' <;> simp only [heo, ↓reduceIte] at hy
      · obtain rfl := supp_qPure hy
        exact .closeRec hRec hrs rfl (by simp only [hso])
      · exact stayP (by decide) hy
    | none =>
      rw [hso] at hy
      obtain ⟨res, -, h2⟩ := mem_supportWith_bind_iff.mp hy
      rcases res with _ | (_ | (_ | b)) <;> try exact stayP (by decide) h2
      obtain ⟨rv, hrv, h3⟩ := mem_supportWith_bind_iff.mp h2
      by_cases heo : o = (b, rv) <;> simp only [heo, ↓reduceIte] at h3
      · obtain rfl := supp_qPure h3
        exact .delOpenReveal b rv hRec h0 hrs hso (supp_lt hrv) .opened (.inr rfl) rfl rfl
      · obtain rfl := eq_of_mem_supportWith_pure h3
        exact .delOpenReveal b rv hRec h0 hrs hso (supp_lt hrv) (.committed hRec) (.inl rfl) rfl rfl

/-- Every supported single-step transition of `roCommitSim` falls into `SimStepCase`. -/
theorem roCommitSim_step_cases (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : ROCommitRoutedQ) (s : ROCommitSimState) {y : ROCommitRoutedR × ROCommitSimState}
    (hy : y ∈ OracleComp.support (((roCommitSim saltBits outBits κ C).handle q).run s)) :
    SimStepCase saltBits outBits κ C q s y.1 y.2 := by
  rcases q with _ | ((_ | _ | c | o) | (⟨i, rq⟩ | rq))
  · exact stayP (by decide) hy
  · exact step_readCommit saltBits outBits κ C s hy
  · exact step_readOpen saltBits outBits κ C s hy
  · exact step_delCommit saltBits outBits κ C c s hy
  · exact step_delOpen saltBits outBits κ C o s hy
  · dsimp only [roCommitSim, StateT.run] at hy
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hy
    · exact supp_ro_pure (length_encNat_le_roCommitRealNetPort_roParty i rq)
        (fun _ => .inr (.inl rfl)) hy
    · exact stayP (by decide) hy
  · exact supp_ro_pure (length_encNat_le_roCommitRealNetPort_roBack rq)
      (fun _ => .inr (.inr rfl)) hy

end Cslib.Crypto.Protocols.UC.ROCommitmentInternal

end
