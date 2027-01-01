/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.IdealStep
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Dummy-Session Step Relations and `newKey` Equivalence for `fpake` at `C = {0}`

This private implementation module defines the dummy-session transition `dummy0Step`, lazy key
hydration `hydrate1`, and password/key-modulo equivalence `EqModPwKey1`, and proves invariance
for `newKey` queries on session `sid`. It is consumed privately by
`CslibFrontier/Crypto/Protocols/UC/Impossibility/PAKE/DummyZero.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKE.newKeyTarget`,
  `Cslib.Crypto.Protocols.UC.PAKE.newKeyDist`,
  `Cslib.Crypto.Protocols.UC.PAKE.hasKey0`,
  `Cslib.Crypto.Protocols.UC.PAKE.EqModPwKey1`,
  `Cslib.Crypto.Protocols.UC.PAKE.hydrate1`,
  `Cslib.Crypto.Protocols.UC.PAKE.dummy0Step`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKE.eval_newKey_eq`,
  `Cslib.Crypto.Protocols.UC.PAKE.mem_support_newKey`,
  `Cslib.Crypto.Protocols.UC.PAKE.setRecord_comm_of_some`,
  `Cslib.Crypto.Protocols.UC.PAKE.sessionViews_set1_eq`,
  `Cslib.Crypto.Protocols.UC.PAKE.eqMod_setRecord`,
  `Cslib.Crypto.Protocols.UC.PAKE.eqMod_set1`,
  `Cslib.Crypto.Protocols.UC.PAKE.eqMod_get1`,
  `Cslib.Crypto.Protocols.UC.PAKE.eqMod_hydrate1_support`,
  `Cslib.Crypto.Protocols.UC.PAKE.dummy0Step_eq_map_of_ne`,
  `Cslib.Crypto.Protocols.UC.PAKE.dummy0_fg_mono`,
  `Cslib.Crypto.Protocols.UC.PAKE.dummy0Step_newKey0_eqMod`,
  `Cslib.Crypto.Protocols.UC.PAKE.dummy0Step_newKey1_eqMod`,
  `Cslib.Crypto.Protocols.UC.PAKE.dummy0Step_testPwd1_eqMod`.
-/

namespace Cslib.Crypto.Protocols.UC.PAKE

open Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.ForMathlib.List (upsertAssoc)

variable {Key : Type}

/-- Fixed key override for `fpakeOnBackdoor (.newKey ...)`, if any. -/
@[expose] public def newKeyTarget (s : PAKEState Key) (p : Fin 2) (sid : PAKESessionId)
    (chosen? : Option Key) (rec : PAKEPartyRecord Key) : Option Key :=
  match rec.status with
  | .compromised => chosen?
  | .interrupted => none
  | .fresh => s.freshPartnerKey p sid rec.password

/-- Key sampling distribution for `fpakeOnBackdoor (.newKey ...)`. -/
@[expose] public noncomputable def newKeyDist (sampleKey : ℕ → ProbComp Key) (s : PAKEState Key)
    (p : Fin 2) (sid : PAKESessionId) (chosen? : Option Key) (rec : PAKEPartyRecord Key) :
    PMF Key :=
  match newKeyTarget s p sid chosen? rec with
  | some k => PMF.pure k
  | none => (sampleKey s.secParam).eval

/-- Unfold `(fpakeOnBackdoor sampleKey (.newKey sid p chosen?) s).eval` via `newKeyDist`. -/
public theorem eval_newKey_eq (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId)
    (p : Fin 2) (chosen? : Option Key) (s : PAKEState Key) :
    (fpakeOnBackdoor sampleKey (.newKey sid p chosen?) s).eval =
    match s.getRecord p sid with
    | none => PMF.pure (.keyDelivered none, s)
    | some rec =>
      if rec.key.isSome then PMF.pure (.keyDelivered (some rec.toView), s)
      else (newKeyDist sampleKey s p sid chosen? rec).map fun k =>
        let rec' := { rec with key := some k }
        (.keyDelivered (some rec'.toView), s.setRecord p sid rec') := by
  dsimp only [fpakeOnBackdoor, newKeyDist, newKeyTarget]
  cases s.getRecord p sid with
  | none => exact ProbComp.eval_pure _
  | some rec =>
    dsimp only
    split_ifs
    · exact ProbComp.eval_pure _
    · cases rec.status with
      | compromised =>
        cases chosen? <;> simp [ProbComp.eval_pure, PMF.map, bind_pure_comp, Function.comp_def]
      | interrupted =>
        simp [PMF.map, bind_pure_comp, Function.comp_def]
      | fresh =>
        cases s.freshPartnerKey p sid rec.password <;>
          simp [ProbComp.eval_pure, PMF.map, bind_pure_comp, Function.comp_def]

private theorem upsertAssoc_self_eq {K V : Type} [DecidableEq K] (k : K) (v₁ v₂ : V)
    (xs : List (K × V)) : upsertAssoc k v₂ (upsertAssoc k v₁ xs) = upsertAssoc k v₂ xs := by
  induction xs with
  | nil => simp [upsertAssoc]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    by_cases h : a = k <;> simp [upsertAssoc, h, ih]

private theorem upsertAssoc_eq_self {K V : Type} [BEq K] [LawfulBEq K] [DecidableEq K]
    {k : K} {v : V} {xs : List (K × V)} (h : xs.lookup k = some v) : upsertAssoc k v xs = xs := by
  induction xs with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    by_cases ha : a = k
    · subst ha
      rw [List.lookup_cons_eq_ite, ite_eq_left rfl, Option.some.injEq] at h
      simp [upsertAssoc, h]
    · rw [List.lookup_cons_eq_ite, ite_eq_right (Ne.symm ha)] at h
      simp [upsertAssoc, ha, ih h]

private theorem upsertAssoc_comm_of_some {K V : Type} [BEq K] [LawfulBEq K] [DecidableEq K]
    (xs : List (K × V)) {k₁ k₂ : K} (v₁ v₂ : V) (hne : k₁ ≠ k₂)
    (hm : (xs.lookup k₁).isSome = true) :
    upsertAssoc k₁ v₁ (upsertAssoc k₂ v₂ xs) = upsertAssoc k₂ v₂ (upsertAssoc k₁ v₁ xs) := by
  induction xs with
  | nil => simp at hm
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    by_cases h1 : a = k₁
    · subst h1
      simp [upsertAssoc, hne]
    · by_cases h2 : a = k₂
      · subst h2
        simp [upsertAssoc, hne.symm]
      · rw [List.lookup_cons_eq_ite, ite_eq_right (Ne.symm h1)] at hm
        simp [upsertAssoc, h1, h2, ih hm]

/-- Commute updating `(1, sid)` with updating any other key when `(1, sid)` is present. -/
public theorem setRecord_comm_of_some (s : PAKEState Key) (sid sid' : PAKESessionId)
    (p : Fin 2) (v₁ v₂ : PAKEPartyRecord Key) (hne : ¬ (p = 1 ∧ sid' = sid))
    (hm : (s.getRecord 1 sid).isSome = true) :
    (s.setRecord 1 sid v₁).setRecord p sid' v₂ = (s.setRecord p sid' v₂).setRecord 1 sid v₁ := by
  have hk : ({ party := 1, sid := sid } : PAKESessionKey) ≠ { party := p, sid := sid' } :=
    fun heq => hne ⟨(congrArg PAKESessionKey.party heq).symm,
      (congrArg PAKESessionKey.sid heq).symm⟩
  cases s
  simp only [PAKEState.setRecord]
  exact congrArg _ (upsertAssoc_comm_of_some _ v₁ v₂ hk hm).symm

/-- Support characterization for `fpakeOnBackdoor (.newKey ...)`. -/
public theorem mem_support_newKey (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId)
    (p : Fin 2) (chosen? : Option Key) (s : PAKEState Key) {y : PAKEBackR × PAKEState Key}
    (hy : y ∈ (fpakeOnBackdoor sampleKey (.newKey sid p chosen?) s).eval.support) :
    y.2 = s ∨ ∃ (rec : PAKEPartyRecord Key) (k : Key),
      s.getRecord p sid = some rec ∧ rec.key = none ∧
      y.2 = s.setRecord p sid { rec with key := some k } := by
  rw [eval_newKey_eq] at hy
  cases hr : s.getRecord p sid with
  | none =>
    simp only [hr] at hy
    supp_cases hy
    exact Or.inl rfl
  | some rec =>
    simp only [hr] at hy
    cases hk : rec.key with
    | some _ =>
      simp only [hk, Option.isSome_some, ↓reduceIte] at hy
      supp_cases hy
      exact Or.inl rfl
    | none =>
      simp only [hk, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hy
      supp_cases hy with ⟨k, _, rfl⟩
      exact Or.inr ⟨rec, k, rfl, hk, rfl⟩

/-- Updating `(1, sid)` without changing `(status, key.isSome)` preserves `sessionViews`. -/
public theorem sessionViews_set1_eq (sid : PAKESessionId) (s : PAKEState Key)
    {r₁ r₂ : PAKEPartyRecord Key} (hr₁ : s.getRecord 1 sid = some r₁)
    (hs : r₁.status = r₂.status) (hk : r₁.key.isSome = r₂.key.isSome) :
    (s.setRecord 1 sid r₂).sessionViews = s.sessionViews := by
  rw [PAKEState.sessionViews_setRecord]
  exact upsertAssoc_eq_self (by
    rw [← PAKEState.getView_eq_lookup, PAKEState.getView, hr₁]
    exact congrArg some (by simp [PAKEPartyRecord.toView, hs, hk]))

/-- Whether party `0` holds a delivered key on session `sid`. -/
@[expose] public def hasKey0 (sid : PAKESessionId) (s : PAKEState Key) : Bool :=
  match s.getRecord 0 sid with | some r => r.key.isSome | none => false

/-- Equivalence of `PAKEState`s modulo `(1, sid)`'s password and delivered key value. -/
@[expose] public def EqModPwKey1 (sid : PAKESessionId) (s₁ s₂ : PAKEState Key) : Prop :=
  s₁.secParam = s₂.secParam ∧ s₁.corrupt0 = s₂.corrupt0 ∧ s₁.corrupt1 = s₂.corrupt1 ∧
  s₁.sessionViews = s₂.sessionViews ∧
  (∀ p sid', ¬ (p = 1 ∧ sid' = sid) → s₁.getRecord p sid' = s₂.getRecord p sid') ∧
  (s₁.getRecord 1 sid).map (fun r => (r.status, r.key.isSome)) =
    (s₂.getRecord 1 sid).map (fun r => (r.status, r.key.isSome))

/-- `EqModPwKey1` is preserved by setting any record to the same value. -/
public theorem eqMod_setRecord (sid : PAKESessionId) {s₁ s₂ : PAKEState Key}
    (h : EqModPwKey1 sid s₁ s₂) (p : Fin 2) (sid' : PAKESessionId) (r : PAKEPartyRecord Key) :
    EqModPwKey1 sid (s₁.setRecord p sid' r) (s₂.setRecord p sid' r) := by
  refine ⟨h.1, h.2.1, h.2.2.1, by simp [h.2.2.2.1], fun p' s' h' => ?_, ?_⟩
  · simp only [PAKEState.getRecord_setRecord]
    split_ifs <;> first | rfl | exact h.2.2.2.2.1 _ _ h'
  · simp only [PAKEState.getRecord_setRecord]
    split_ifs <;> first | rfl | exact h.2.2.2.2.2

/-- `EqModPwKey1` is preserved by setting `(1, sid)` to records with matching `(status, isSome)`. -/
public theorem eqMod_set1 (sid : PAKESessionId) {s₁ s₂ : PAKEState Key}
    (h : EqModPwKey1 sid s₁ s₂) {r₁ r₂ : PAKEPartyRecord Key}
    (hs : r₁.status = r₂.status) (hk : r₁.key.isSome = r₂.key.isSome) :
    EqModPwKey1 sid (s₁.setRecord 1 sid r₁) (s₂.setRecord 1 sid r₂) :=
  ⟨h.1, h.2.1, h.2.2.1, by simp [h.2.2.2.1, PAKEPartyRecord.toView, hs, hk],
    fun p' s' h' => by simp [PAKEState.getRecord_setRecord, h', h.2.2.2.2.1 _ _ h'],
    by simp [PAKEState.getRecord_setRecord, hs, hk]⟩

private theorem eqMod_hasKey0 (sid : PAKESessionId) {s₁ s₂ : PAKEState Key}
    (h : EqModPwKey1 sid s₁ s₂) : hasKey0 sid s₁ = hasKey0 sid s₂ := by
  simp only [hasKey0, h.2.2.2.2.1 0 sid (by simp)]

/-- Extract matching `(status, key.isSome)` at `(1, sid)` from `EqModPwKey1`. -/
public theorem eqMod_get1 {sid : PAKESessionId} {s₁ s₂ : PAKEState Key}
    (h : EqModPwKey1 sid s₁ s₂) {r₁ r₂ : PAKEPartyRecord Key}
    (hr₁ : s₁.getRecord 1 sid = some r₁) (hr₂ : s₂.getRecord 1 sid = some r₂) :
    r₁.status = r₂.status ∧ r₁.key.isSome = r₂.key.isSome := by
  have he := h.2.2.2.2.2
  rw [hr₁, hr₂] at he
  simpa only [Option.map_some, Option.some.injEq, Prod.mk.injEq] using he

/-- Lazy fresh-key hydration for `(1, sid)` when party `1` is fresh and party `0` has no key. -/
@[expose] public noncomputable def hydrate1 (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (s : PAKEState Key) : PMF (PAKEState Key) :=
  match s.getRecord 1 sid with
  | some r => if r.key.isSome && r.status == .fresh && !hasKey0 sid s then
      (sampleKey κ).eval.map fun k => s.setRecord 1 sid { r with key := some k }
    else PMF.pure s
  | none => PMF.pure s

/-- Every state in the support of `hydrate1 sampleKey k sid s` is `EqModPwKey1 sid`-equivalent
to `s`. -/
public theorem eqMod_hydrate1_support (sampleKey : ℕ → ProbComp Key) (κ : ℕ) (sid : PAKESessionId)
    {s t : PAKEState Key} (ht : t ∈ (hydrate1 sampleKey κ sid s).support) :
    EqModPwKey1 sid t s := by
  dsimp only [hydrate1] at ht
  cases hr : s.getRecord 1 sid with
  | none =>
    simp only [hr] at ht
    supp_cases ht
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, rfl⟩
  | some r =>
    simp only [hr] at ht
    split_ifs at ht with hc
    · supp_cases ht with ⟨k, _, rfl⟩
      have hk : r.key.isSome = true := by
        simp only [Bool.and_eq_true] at hc
        exact hc.1.1
      exact ⟨rfl, rfl, rfl, sessionViews_set1_eq sid s hr rfl (by simp [hk]),
        fun p' s' h' => by simp [PAKEState.getRecord_setRecord, h'],
        by simp [PAKEState.getRecord_setRecord, hr, hk]⟩
    · supp_cases ht
      exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, rfl⟩

private theorem hydrate1_set1_fresh (sampleKey : ℕ → ProbComp Key) (κ : ℕ) (sid : PAKESessionId)
    (s : PAKEState Key) (r : PAKEPartyRecord Key) (hs : r.status = .fresh)
    (hh0 : hasKey0 sid s = false) (k : Key) :
    hydrate1 sampleKey κ sid (s.setRecord 1 sid { r with key := some k }) =
      (sampleKey κ).eval.map fun k' => s.setRecord 1 sid { r with key := some k' } := by
  have hh0' : hasKey0 sid
      (s.setRecord 1 sid { password := r.password, key := some k }) = false := by
    simpa [hasKey0, PAKEState.getRecord_setRecord] using hh0
  simp only [hydrate1, PAKEState.getRecord_setRecord, and_self, ↓reduceIte,
    Option.isSome_some, hs, beq_self_eq_true, Bool.and_self, hh0', Bool.not_false]
  exact congrArg (fun f => (sampleKey κ).eval.map f) (funext fun k' => by
    cases s
    exact congrArg (PAKEState.mk _ _ _) (upsertAssoc_self_eq _ _ _ _))

/-- Modified `C = {0}` transition recording the first unclosed `testPwd sid 1 g` guess and always
returning `false` on it. -/
@[expose] public noncomputable def dummy0Step (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (st : PAKEState Key × Option (List Bool)) :
    PMF (RoutedNetR (PAKEOutput Key) PAKEBackR × (PAKEState Key × Option (List Bool))) :=
  match q with
  | .inr (.testPwd sid' 1 g) =>
    if sid' = sid then
      match st.1.getRecord 1 sid with
      | some r =>
        if r.status == .fresh && r.key.isNone then
          PMF.pure (.inr (.testResult false),
            (st.1.setRecord 1 sid { r with status := .interrupted }, st.2 <|> some g))
        else PMF.pure (.inr (.testResult false), st)
      | none => PMF.pure (.inr (.testResult false), st)
    else (fpakeNetStep sampleKey {0} q st.1).map fun (r, s') => (r, (s', st.2))
  | _ => (fpakeNetStep sampleKey {0} q st.1).map fun (r, s') => (r, (s', st.2))

/-- On queries other than `testPwd sid 1 g`, `dummy0Step` agrees with `fpakeNetStep`. -/
public theorem dummy0Step_eq_map_of_ne (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (hn : ∀ g, q ≠ .inr (.testPwd sid 1 g))
    (st : PAKEState Key × Option (List Bool)) :
    dummy0Step sampleKey sid q st =
      (fpakeNetStep sampleKey {0} q st.1).map fun (r, s') => (r, (s', st.2)) := by
  rcases q with _ | (_ | _ | ⟨sid', p, g⟩ | _) <;> try rfl
  fin_cases p
  · rfl
  · simp [dummy0Step, show sid' ≠ sid from fun hs => hn g (hs ▸ rfl)]

/-- Once the recorded guess `fg` is `some g`, `dummy0Step` never overwrites it. -/
public theorem dummy0_fg_mono {α : Type} (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α) (s : PAKEState Key) (g : List Bool) :
    ∀ a s' fg', (a, (s', fg')) ∈
      (ProbOracleComp.runWith (dummy0Step sampleKey sid) prog (s, some g)).support →
      fg' = some g := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure _ =>
    intro a s' fg' hx
    simp only [ProbOracleComp.runWith_pure] at hx
    supp_cases hx
    rfl
  | sample_bind _ _ ih =>
    intro a s' fg' hx
    simp only [ProbOracleComp.runWith_sample_bind] at hx
    supp_cases hx with ⟨r, hr⟩
    exact ih r s a s' fg' hr
  | query_bind q _ ih =>
    intro a s' fg' hx
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hx
    supp_cases hx with ⟨⟨r, s1, fg1⟩, hst, hx'⟩
    have hfg : fg1 = some g := by
      by_cases ht : ∃ g', q = .inr (.testPwd sid 1 g')
      · rcases ht with ⟨g', rfl⟩
        simp only [dummy0Step, ↓reduceIte] at hst
        cases hr : s.getRecord 1 sid with
        | none =>
          simp only [hr] at hst
          supp_cases hst
          rfl
        | some _ =>
          simp only [hr] at hst
          split_ifs at hst <;> supp_cases hst
          all_goals rfl
      · rw [dummy0Step_eq_map_of_ne sampleKey sid q (fun g' h => ht ⟨g', h⟩),
          PMF.mem_support_map_iff] at hst
        rcases hst with ⟨_, _, heq⟩
        exact (congrArg (fun z => z.2.2) heq).symm
    subst hfg
    exact ih r s1 a s' fg' hx'

private theorem freshPartnerKey_none_of_no_key0 (sid : PAKESessionId)
    {s : PAKEState Key} (r : PAKEPartyRecord Key) (hf : hasKey0 sid s = false) :
    s.freshPartnerKey 1 sid r.password = none := by
  dsimp only [PAKEState.freshPartnerKey, hasKey0] at hf ⊢
  simp only [partner_one]
  by_cases hcor : s.isCorrupt 0 = true
  · simp [hcor]
  · simp only [hcor, Bool.false_eq_true, ↓reduceIte]
    cases h0 : s.getRecord 0 sid with
    | none => rfl
    | some r0 =>
      cases hk0 : r0.key with
      | none => simp [hk0]
      | some _ =>
        simp only [h0, hk0, Option.isSome_some] at hf
        exact absurd hf (by decide)

private noncomputable def newKey0Dist (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (chosen? : Option Key) (r0 : PAKEPartyRecord Key) : PMF Key :=
  match r0.status, chosen? with
  | .compromised, some k => PMF.pure k
  | _, _ => (sampleKey κ).eval

private theorem newKeyDist_eq_newKey0Dist (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (chosen? : Option Key) (s : PAKEState Key) (r0 : PAKEPartyRecord Key)
    (hsec : s.secParam = κ) (hfp : s.freshPartnerKey 0 sid r0.password = none) :
    newKeyDist sampleKey s 0 sid chosen? r0 = newKey0Dist sampleKey κ chosen? r0 := by
  cases hs0 : r0.status <;> cases chosen? <;>
    simp [newKeyDist, newKeyTarget, newKey0Dist, hs0, hsec, hfp]

private theorem bind_newKeyDist_set1 (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (chosen? : Option Key) (s : PAKEState Key)
    (r0 r1 : PAKEPartyRecord Key) (hsec : s.secParam = κ) :
    ((sampleKey κ).eval.bind fun k1 =>
      newKeyDist sampleKey (s.setRecord 1 sid { password := r1.password, key := some k1 })
        0 sid chosen? r0) =
    newKey0Dist sampleKey κ chosen? r0 := by
  cases hc1 : s.corrupt1
  · cases hs0 : r0.status
    · have hcor : ∀ r, (s.setRecord 1 sid r).corrupt1 = false := fun _ => hc1
      by_cases hpw : r1.password = r0.password
      · simp [newKeyDist, newKeyTarget, newKey0Dist, PAKEState.freshPartnerKey, PAKEState.isCorrupt,
          PAKEState.getRecord_setRecord, partner_zero, hcor, hs0, hpw, PMF.bind_pure]
      · simp [newKeyDist, newKeyTarget, newKey0Dist, PAKEState.freshPartnerKey, PAKEState.isCorrupt,
          PAKEState.getRecord_setRecord, partner_zero, hcor, hs0, beq_false_of_ne hpw, hsec,
          PMF.bind_const]
    · cases chosen? <;> simp [newKeyDist, newKeyTarget, newKey0Dist, hs0, hsec, PMF.bind_const]
    · simp [newKeyDist, newKeyTarget, newKey0Dist, hs0, hsec, PMF.bind_const]
  · have hcor : ∀ r, (s.setRecord 1 sid r).corrupt1 = true := fun _ => hc1
    cases hs0 : r0.status <;> cases chosen? <;>
      simp [newKeyDist, newKeyTarget, newKey0Dist, PAKEState.freshPartnerKey, PAKEState.isCorrupt,
        partner_zero, hcor, hs0, hsec, PMF.bind_const]

private theorem dummy0Step_newKey0_eval {β : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (chosen? : Option Key) (s : PAKEState Key) (hs : s.secParam = κ)
    (fg : Option (List Bool))
    (k_cont : RoutedNetR (PAKEOutput Key) PAKEBackR → PAKEState Key → Option (List Bool) → PMF β)
    (hdone : ∀ a b r, EqModPwKey1 sid a b → hasKey0 sid a = true →
      a.secParam = κ → a.corrupt0 = s.corrupt0 → a.corrupt1 = s.corrupt1 →
      k_cont r a fg = k_cont r b fg) :
    ((hydrate1 sampleKey κ sid s).bind fun t =>
      (dummy0Step sampleKey sid (.inr (.newKey sid 0 chosen?)) (t, fg)).bind fun (r, y) =>
        k_cont r y.1 y.2) =
    match s.getRecord 0 sid with
    | none => (hydrate1 sampleKey κ sid s).bind fun t => k_cont (.inr (.keyDelivered none)) t fg
    | some r0 =>
      if r0.key.isSome then (hydrate1 sampleKey κ sid s).bind fun t =>
          k_cont (.inr (.keyDelivered (some r0.toView))) t fg
      else (newKey0Dist sampleKey κ chosen? r0).bind fun k =>
        k_cont (.inr (.keyDelivered (some { r0 with key := some k }.toView)))
          (s.setRecord 0 sid { r0 with key := some k }) fg := by
  have hne := dummy0Step_eq_map_of_ne sampleKey sid (.inr (.newKey sid 0 chosen?))
    (fun _ h => by cases h)
  cases hr0 : s.getRecord 0 sid with
  | none =>
    exact PMF.bind_congr_on_support _ _ _ fun t ht => by
      simp [hne, fpakeNetStep, fpakeRouterStep, eval_newKey_eq,
        ((eqMod_hydrate1_support sampleKey κ sid ht).2.2.2.2.1 0 sid (by simp)).trans hr0]
  | some r0 =>
    cases hk0 : r0.key with
    | some _ =>
      have hh0 : hasKey0 sid s = true := by simp [hasKey0, hr0, hk0]
      rw [show hydrate1 sampleKey κ sid s = PMF.pure s by
        cases h1' : s.getRecord 1 sid <;> simp [hydrate1, h1', hh0], PMF.pure_bind]
      simp [hne, fpakeNetStep, fpakeRouterStep, eval_newKey_eq, hr0, hk0]
    | none =>
      have hh0 : hasKey0 sid s = false := by simp [hasKey0, hr0, hk0]
      by_cases hact : ∃ r1, s.getRecord 1 sid = some r1 ∧
          r1.key.isSome = true ∧ r1.status = .fresh
      · rcases hact with ⟨r1, hr1, hk1, hs1⟩
        simp only [hydrate1, hr1, hk1, hs1, hh0, Option.isSome_none, Bool.false_eq_true,
          beq_self_eq_true, Bool.and_self, Bool.not_false, ↓reduceIte, PMF.bind_map, hne,
          fpakeNetStep, fpakeRouterStep, eval_newKey_eq, PAKEState.getRecord_setRecord,
          show (0 : Fin 2) ≠ 1 by decide, false_and, hr0, hk0, PMF.map_comp, Function.comp_def]
        rw [← bind_newKeyDist_set1 sampleKey κ sid chosen? s r0 r1 hs, PMF.bind_bind]
        refine congrArg (PMF.bind _) (funext fun k1 => congrArg (PMF.bind _) (funext fun k =>
          hdone _ _ _ (eqMod_setRecord sid
            (s₁ := s.setRecord 1 sid { password := r1.password, key := some k1 }) (s₂ := s)
            ⟨rfl, rfl, rfl, sessionViews_set1_eq sid s hr1 (by simp [hs1]) (by simp [hk1]),
              fun _ _ h' => by simp [h'], by simp [hr1, hs1, hk1]⟩ 0 sid _)
            (by simp [hasKey0, PAKEState.getRecord_setRecord]) hs rfl rfl))
      · have hhyd : hydrate1 sampleKey κ sid s = PMF.pure s := by
          cases hr1 : s.getRecord 1 sid <;> simp only [hydrate1, hr1]
          rename_i r1
          cases hk1 : r1.key <;> cases hs1 : r1.status <;> simp_all
        have hfp : s.freshPartnerKey 0 sid r0.password = none := by
          cases hr1 : s.getRecord 1 sid with
          | none => simp [PAKEState.freshPartnerKey, partner_zero, hr1]
          | some r1 => cases hk1 : r1.key <;> cases hs1 : r1.status <;>
              simp_all [PAKEState.freshPartnerKey, partner_zero]
        simp only [hhyd, PMF.pure_bind, hne, fpakeNetStep, fpakeRouterStep, eval_newKey_eq,
          hr0, hk0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, PMF.bind_map,
          PMF.map_comp, Function.comp_def, newKeyDist_eq_newKey0Dist sampleKey κ sid chosen?
            s r0 hs hfp]

/-- `dummy0Step` invariance under `EqModPwKey1` for `newKey sid 0 chosen?`. -/
public theorem dummy0Step_newKey0_eqMod {β : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (chosen? : Option Key) {s₁ s₂ : PAKEState Key}
    (h : EqModPwKey1 sid s₁ s₂) (hsec : s₁.secParam = κ) (fg : Option (List Bool))
    (k_cont : RoutedNetR (PAKEOutput Key) PAKEBackR → PAKEState Key → Option (List Bool) → PMF β)
    (hcont : ∀ r a b, EqModPwKey1 sid a b →
      a.secParam = κ → a.corrupt0 = s₁.corrupt0 → a.corrupt1 = s₁.corrupt1 →
      ((hydrate1 sampleKey κ sid a).bind fun t => k_cont r t fg) =
      ((hydrate1 sampleKey κ sid b).bind fun t => k_cont r t fg)) :
    ((hydrate1 sampleKey κ sid s₁).bind fun t =>
      (dummy0Step sampleKey sid (.inr (.newKey sid 0 chosen?)) (t, fg)).bind fun (r, y) =>
        k_cont r y.1 y.2) =
    ((hydrate1 sampleKey κ sid s₂).bind fun t =>
      (dummy0Step sampleKey sid (.inr (.newKey sid 0 chosen?)) (t, fg)).bind fun (r, y) =>
        k_cont r y.1 y.2) := by
  have hdone : ∀ a b r, EqModPwKey1 sid a b → hasKey0 sid a = true →
      a.secParam = κ → a.corrupt0 = s₁.corrupt0 → a.corrupt1 = s₁.corrupt1 →
      k_cont r a fg = k_cont r b fg :=
    fun a b r hab hh ha hb hc => by
      cases hga : a.getRecord 1 sid <;> cases hgb : b.getRecord 1 sid <;>
        simpa [hydrate1, hh, (eqMod_hasKey0 sid hab).symm.trans hh, hga, hgb] using
          hcont r a b hab ha hb hc
  rw [dummy0Step_newKey0_eval sampleKey κ sid chosen? s₁ hsec fg k_cont hdone,
    dummy0Step_newKey0_eval sampleKey κ sid chosen? s₂ (h.1.symm.trans hsec) fg k_cont
      (fun a b r hab hh ha hb hc =>
        hdone a b r hab hh ha (hb.trans h.2.1.symm) (hc.trans h.2.2.1.symm)),
    h.2.2.2.2.1 0 sid (by simp)]
  cases s₂.getRecord 0 sid with
  | none => exact hcont _ s₁ s₂ h hsec rfl rfl
  | some r0 =>
    dsimp only
    split_ifs
    · exact hcont _ s₁ s₂ h hsec rfl rfl
    · exact congrArg (PMF.bind _) (funext fun _ => hdone _ _ _ (eqMod_setRecord sid h 0 sid _)
        (by simp [hasKey0, PAKEState.getRecord_setRecord]) hsec rfl rfl)

private theorem dummy0Step_newKey1_some_eq {β : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (chosen? : Option Key) (s : PAKEState Key) (r : PAKEPartyRecord Key)
    (hr : s.getRecord 1 sid = some r) (hkr : r.key.isSome = true) (fg : Option (List Bool))
    (k_cont : RoutedNetR (PAKEOutput Key) PAKEBackR → PAKEState Key → Option (List Bool) → PMF β)
    {t : PAKEState Key} (ht : t ∈ (hydrate1 sampleKey κ sid s).support) :
    (dummy0Step sampleKey sid (.inr (.newKey sid 1 chosen?)) (t, fg)).bind
      (fun (r', y) => k_cont r' y.1 y.2) =
    k_cont (.inr (.keyDelivered (some r.toView))) t fg := by
  have hview : (t.getRecord 1 sid).map (fun x => (x.status, x.key.isSome)) =
      some (r.status, true) := by
    rw [(eqMod_hydrate1_support sampleKey κ sid ht).2.2.2.2.2, hr]
    simp [hkr]
  cases htr : t.getRecord 1 sid with
  | none => simp [htr] at hview
  | some rt =>
    simp only [htr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hview
    rw [dummy0Step_eq_map_of_ne sampleKey sid (.inr (.newKey sid 1 chosen?))
      (fun _ h => by cases h)]
    simp [fpakeNetStep, fpakeRouterStep, eval_newKey_eq, htr, hview.2,
      PAKEPartyRecord.toView, hview.1, hkr]

private theorem dummy0Step_newKey1_none_eqMod {β : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (chosen? : Option Key) {s₁ s₂ : PAKEState Key}
    (h : EqModPwKey1 sid s₁ s₂) (hsec : s₁.secParam = κ) (fg : Option (List Bool))
    {r₁ r₂ : PAKEPartyRecord Key} (hs : r₁.status = r₂.status)
    (k_cont : RoutedNetR (PAKEOutput Key) PAKEBackR → PAKEState Key → Option (List Bool) → PMF β)
    (hcont : ∀ r a b, EqModPwKey1 sid a b →
      a.secParam = κ → a.corrupt0 = s₁.corrupt0 → a.corrupt1 = s₁.corrupt1 →
      ((hydrate1 sampleKey κ sid a).bind fun t => k_cont r t fg) =
      ((hydrate1 sampleKey κ sid b).bind fun t => k_cont r t fg)) :
    (newKeyDist sampleKey s₁ 1 sid chosen? r₁).bind (fun k =>
      k_cont (.inr (.keyDelivered (some { r₁ with key := some k }.toView)))
        (s₁.setRecord 1 sid { r₁ with key := some k }) fg) =
    (newKeyDist sampleKey s₂ 1 sid chosen? r₂).bind (fun k =>
      k_cont (.inr (.keyDelivered (some { r₂ with key := some k }.toView)))
        (s₂.setRecord 1 sid { r₂ with key := some k }) fg) := by
  have hsec2 : s₂.secParam = κ := h.1.symm.trans hsec
  have hc_eq := fun k₁ k₂ =>
    hcont (.inr (.keyDelivered (some { r₁ with key := some k₁ }.toView)))
      (s₁.setRecord 1 sid { r₁ with key := some k₁ })
      (s₂.setRecord 1 sid { r₂ with key := some k₂ }) (eqMod_set1 sid h hs rfl) hsec rfl rfl
  cases hh0 : hasKey0 sid s₁ with
  | true =>
    have heq_k : ∀ k₁ k₂,
        k_cont (.inr (.keyDelivered (some { r₁ with key := some k₁ }.toView)))
          (s₁.setRecord 1 sid { r₁ with key := some k₁ }) fg =
        k_cont (.inr (.keyDelivered (some { r₂ with key := some k₂ }.toView)))
          (s₂.setRecord 1 sid { r₂ with key := some k₂ }) fg := fun k₁ k₂ => by
      have hhset : ∀ (s : PAKEState Key) (r : PAKEPartyRecord Key) k, hasKey0 sid s = true →
          hydrate1 sampleKey κ sid (s.setRecord 1 sid { r with key := some k }) =
            PMF.pure (s.setRecord 1 sid { r with key := some k }) := fun s r k hh => by
        have hh' : hasKey0 sid (s.setRecord 1 sid { r with key := some k }) = true := by
          simpa [hasKey0, PAKEState.getRecord_setRecord] using hh
        simp [hydrate1, PAKEState.getRecord_setRecord, hh']
      have h1 := hc_eq k₁ k₂
      rw [hhset s₁ r₁ k₁ hh0, hhset s₂ r₂ k₂ ((eqMod_hasKey0 sid h).symm.trans hh0),
        PMF.pure_bind, PMF.pure_bind] at h1
      simpa only [PAKEPartyRecord.toView, hs, Option.isSome_some] using h1
    dsimp only [newKeyDist]
    cases newKeyTarget s₁ 1 sid chosen? r₁ <;> cases newKeyTarget s₂ 1 sid chosen? r₂ <;>
      simp only [hsec, hsec2, PMF.pure_bind]
    · exact congrArg (PMF.bind _) (funext fun k => heq_k k k)
    · drop_uniform with k
      exact heq_k k _
    · drop_uniform ← with k
      exact heq_k _ k
    · exact heq_k _ _
  | false =>
    have hh02f : hasKey0 sid s₂ = false := (eqMod_hasKey0 sid h).symm.trans hh0
    cases hs1 : r₁.status with
    | fresh =>
      rcases (sampleKey κ).eval.support_nonempty with ⟨k0, _⟩
      have h1 := hc_eq k0 k0
      rw [hydrate1_set1_fresh sampleKey κ sid s₁ r₁ hs1 hh0 k0,
        hydrate1_set1_fresh sampleKey κ sid s₂ r₂ (hs.symm.trans hs1) hh02f k0] at h1
      simpa [PMF.bind_map, newKeyDist, newKeyTarget, hs1, hs.symm.trans hs1, hsec, hsec2,
        freshPartnerKey_none_of_no_key0 sid r₁ hh0, freshPartnerKey_none_of_no_key0 sid r₂ hh02f,
        PAKEPartyRecord.toView, Function.comp_def] using h1
    | compromised | interrupted =>
      simp only [newKeyDist, newKeyTarget, hs1, hs.symm.trans hs1, hsec, hsec2]
      exact congrArg (PMF.bind _) (funext fun k => by
        simpa [hydrate1, PAKEState.getRecord_setRecord, hs1, hs.symm.trans hs1,
          PAKEPartyRecord.toView] using hc_eq k k)

/-- `dummy0Step` invariance under `EqModPwKey1` for `newKey sid 1 chosen?`. -/
public theorem dummy0Step_newKey1_eqMod {β : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (chosen? : Option Key) {s₁ s₂ : PAKEState Key}
    (h : EqModPwKey1 sid s₁ s₂) (hsec : s₁.secParam = κ) (fg : Option (List Bool))
    (k_cont : RoutedNetR (PAKEOutput Key) PAKEBackR → PAKEState Key → Option (List Bool) → PMF β)
    (hcont : ∀ r a b, EqModPwKey1 sid a b →
      a.secParam = κ → a.corrupt0 = s₁.corrupt0 → a.corrupt1 = s₁.corrupt1 →
      ((hydrate1 sampleKey κ sid a).bind fun t => k_cont r t fg) =
      ((hydrate1 sampleKey κ sid b).bind fun t => k_cont r t fg)) :
    ((hydrate1 sampleKey κ sid s₁).bind fun t =>
      (dummy0Step sampleKey sid (.inr (.newKey sid 1 chosen?)) (t, fg)).bind fun (r, y) =>
        k_cont r y.1 y.2) =
    ((hydrate1 sampleKey κ sid s₂).bind fun t =>
      (dummy0Step sampleKey sid (.inr (.newKey sid 1 chosen?)) (t, fg)).bind fun (r, y) =>
        k_cont r y.1 y.2) := by
  have hne := dummy0Step_eq_map_of_ne sampleKey sid (.inr (.newKey sid 1 chosen?))
    (fun _ h => by cases h)
  cases hr1 : s₁.getRecord 1 sid <;> cases hr2 : s₂.getRecord 1 sid
  · simpa [hne, hydrate1, hr1, hr2, fpakeNetStep, fpakeRouterStep, eval_newKey_eq,
      PMF.bind_map] using hcont (.inr (.keyDelivered none)) s₁ s₂ h hsec rfl rfl
  · exact absurd h.2.2.2.2.2 (by simp [hr1, hr2])
  · exact absurd h.2.2.2.2.2 (by simp [hr1, hr2])
  · rename_i r₁ r₂
    obtain ⟨hs, hk⟩ := eqMod_get1 h hr1 hr2
    cases hk1 : r₁.key with
    | some _ =>
      have hk1s : r₁.key.isSome = true := by simp [hk1]
      rw [PMF.bind_congr_on_support _ _ _ (fun _ ht => dummy0Step_newKey1_some_eq sampleKey κ sid
            chosen? s₁ r₁ hr1 hk1s fg k_cont ht),
          PMF.bind_congr_on_support _ _ _ (fun _ ht => dummy0Step_newKey1_some_eq sampleKey κ sid
            chosen? s₂ r₂ hr2 (hk.symm.trans hk1s) fg k_cont ht),
          show r₁.toView = r₂.toView by simp [PAKEPartyRecord.toView, hs, hk]]
      exact hcont _ s₁ s₂ h hsec rfl rfl
    | none =>
      have hk2f : r₂.key = none := Option.isNone_iff_eq_none.mp
        (Option.isSome_eq_false_iff.mp (hk.symm.trans (by simp [hk1])))
      simp only [hydrate1, hr1, hr2, hk1, hk2f, Option.isSome_none, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, hne, fpakeNetStep, fpakeRouterStep,
        eval_newKey_eq, PMF.bind_map, PMF.map_comp, Function.comp_def]
      exact dummy0Step_newKey1_none_eqMod sampleKey κ sid chosen? h hsec fg
        hs k_cont hcont

/-- `dummy0Step` invariance under `EqModPwKey1` for `testPwd sid 1 g`. -/
public theorem dummy0Step_testPwd1_eqMod {β : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (g : List Bool) {s₁ s₂ : PAKEState Key}
    (h : EqModPwKey1 sid s₁ s₂) (fg : Option (List Bool))
    (k_cont : RoutedNetR (PAKEOutput Key) PAKEBackR → PAKEState Key → Option (List Bool) → PMF β)
    (hcont : ∀ r fg' a b, EqModPwKey1 sid a b →
      a.secParam = s₁.secParam → a.corrupt0 = s₁.corrupt0 → a.corrupt1 = s₁.corrupt1 →
      ((hydrate1 sampleKey κ sid a).bind fun t => k_cont r t fg') =
      ((hydrate1 sampleKey κ sid b).bind fun t => k_cont r t fg')) :
    ((hydrate1 sampleKey κ sid s₁).bind fun t =>
      (dummy0Step sampleKey sid (.inr (.testPwd sid 1 g)) (t, fg)).bind fun (r, y) =>
        k_cont r y.1 y.2) =
    ((hydrate1 sampleKey κ sid s₂).bind fun t =>
      (dummy0Step sampleKey sid (.inr (.testPwd sid 1 g)) (t, fg)).bind fun (r, y) =>
        k_cont r y.1 y.2) := by
  cases hr1 : s₁.getRecord 1 sid <;> cases hr2 : s₂.getRecord 1 sid
  · simpa [hydrate1, dummy0Step, hr1, hr2] using hcont _ _ _ _ h rfl rfl rfl
  · exact absurd h.2.2.2.2.2 (by simp [hr1, hr2])
  · exact absurd h.2.2.2.2.2 (by simp [hr1, hr2])
  · rename_i r₁ r₂
    obtain ⟨hs, hk⟩ := eqMod_get1 h hr1 hr2
    cases hk1 : r₁.key with
    | some _ =>
      have hnoop : ∀ s (r : PAKEPartyRecord Key), s.getRecord 1 sid = some r →
          r.key.isSome = true → ∀ t ∈ (hydrate1 sampleKey κ sid s).support,
            dummy0Step sampleKey sid (.inr (.testPwd sid 1 g)) (t, fg) =
              PMF.pure (.inr (.testResult false), (t, fg)) := fun s r hr hkr t ht => by
        have hv := (eqMod_hydrate1_support sampleKey κ sid ht).2.2.2.2.2
        rw [hr] at hv
        cases htr : t.getRecord 1 sid with
        | none => simp [htr] at hv
        | some rt =>
          simp only [htr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hv
          simp [dummy0Step, htr, Option.isNone_eq_false_iff.mpr (hv.2.trans hkr)]
      rw [PMF.bind_congr_on_support (hydrate1 sampleKey κ sid s₁) _
            (fun t => k_cont (.inr (.testResult false)) t fg)
            (fun t ht => by rw [hnoop s₁ r₁ hr1 (by simp [hk1]) t ht, PMF.pure_bind]),
          PMF.bind_congr_on_support (hydrate1 sampleKey κ sid s₂) _
            (fun t => k_cont (.inr (.testResult false)) t fg)
            (fun t ht => by
              rw [hnoop s₂ r₂ hr2 (hk.symm.trans (by simp [hk1])) t ht, PMF.pure_bind])]
      exact hcont _ _ _ _ h rfl rfl rfl
    | none =>
      have hk2 : r₂.key = none := Option.isNone_iff_eq_none.mp
        (Option.isSome_eq_false_iff.mp (hk.symm.trans (by simp [hk1])))
      simp only [hydrate1, dummy0Step, hr1, hr2, hk1, hk2, hs, Option.isSome_none,
        Option.isNone_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
      split_ifs
      · simpa [hydrate1, PAKEState.getRecord_setRecord, hk1, hk2] using
          hcont (.inr (.testResult false)) (fg <|> some g) _ _
            (eqMod_set1 sid h (r₁ := { r₁ with status := .interrupted })
              (r₂ := { r₂ with status := .interrupted }) rfl hk) rfl rfl rfl
      · simpa [hydrate1, hr1, hr2, hk1, hk2] using hcont _ _ _ _ h rfl rfl rfl

end Cslib.Crypto.Protocols.UC.PAKE
