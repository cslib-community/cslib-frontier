/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.BR93.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.GameHop

/-!
# BR93 hybrid scaffolding and Hop 1 (`Corrupt`-before-`Test` elimination)

Provides the parameterized BR93 hybrid challenger `simBR93Challenger`, reusable `runWith`
coupling lemmas, Hop 1 (`br93Advantage_signedDH_eq_sim`), and the exact-vs-`sampleExp` ideal key
bound (`advantage_simBR93Game_idealExact_idealSampleExp_le`) used by the EUF-CMA and DDH hops of
`CslibFrontier.Crypto.Protocols.AKE.BR93`.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-- Encoding length of appending a single element to a list. -/
theorem length_encList_append_singleton {α : Type} (enc : α ↪ List Bool) (l : List α)
    (x : α) :
    (encList enc (l ++ [x])).length = (encList enc l).length + 2 * (enc x).length + 1 := by
  simp only [length_encList, List.map_append, List.map_singleton, List.sum_append,
    List.sum_singleton]; omega

/-- `encRole` encodes every party role in exactly 1 bit. -/
theorem length_encRole (r : Role) : (encRole r).length = 1 := by
  cases r <;> rfl

/-- `encFinEnum Phase` encodes every session phase in at most 4 bits. -/
theorem length_encPhase_le (p : Phase) : (encFinEnum Phase p).length ≤ 4 := by
  cases p <;> decide

/-! ### Stateful oracle helpers and Hop 1 (`Corrupt`-before-`Test` elimination) -/

/-- Two stateful handlers that agree on an invariant induce identical `runWith` distributions. -/
theorem runWith_eq_of_inv {Query α State : Type} {spec : Query → Type}
    (h₁ h₂ : (q : Query) → StateT State PMF (spec q)) (inv : State → Prop)
    (hpres : ∀ q s, inv s → ∀ a s', (a, s') ∈ (h₁ q s).support → inv s')
    (heq : ∀ q s, inv s → h₁ q s = h₂ q s)
    (prog : ProbOracleComp spec α) (s : State) (hs : inv s) :
    ProbOracleComp.runWith h₁ prog s = ProbOracleComp.runWith h₂ prog s := by
  have hid₁ : (fun x : α × State => (x.1, id x.2)) = id := funext fun ⟨_, _⟩ => rfl
  have h := ProbOracleComp.runWith_map_state_of_invariant h₁ h₂ id inv hpres
    (fun q s hs => by
      have hid₂ : (fun x : spec q × State => (x.1, id x.2)) = id := funext fun ⟨_, _⟩ => rfl
      rw [hid₂, PMF.map_id]
      exact heq q s hs) prog s hs
  rw [hid₁, PMF.map_id] at h
  exact h

/-- Presampling a one-shot draw outside `ProbOracleComp.runWith` once a monotone `done` predicate
is triggered yields the same distribution. -/
theorem runWith_presample_once {Query α State R : Type} {spec : Query → Type}
    (h : PMF R → (q : Query) → StateT State PMF (spec q)) (dR : PMF R) (done : State → Prop)
    (hdone_eq : ∀ d₁ d₂ q s, done s → h d₁ q s = h d₂ q s)
    (hdone_pres : ∀ d q s, done s → ∀ a s', (a, s') ∈ (h d q s).support → done s')
    (hstep : ∀ q s, ¬ done s →
      ((∀ d₁ d₂, h d₁ q s = h d₂ q s) ∧ ∀ a s', (a, s') ∈ (h dR q s).support → ¬ done s') ∨
      (h dR q s = dR.bind (fun r => h (PMF.pure r) q s) ∧
        ∀ r a s', (a, s') ∈ (h (PMF.pure r) q s).support → done s'))
    (prog : ProbOracleComp spec α) (s : State) (hs : ¬ done s) :
    ProbOracleComp.runWith (h dR) prog s =
      dR.bind fun r => ProbOracleComp.runWith (h (PMF.pure r)) prog s := by
  induction prog using OracleComp.induction generalizing s with
  | pure a => simp only [ProbOracleComp.runWith_pure, PMF.bind_const]
  | query_bind q cont ih =>
    cases q with
    | inl k =>
      simp only [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runWith_eq_run_interpret]
      simp only [interp_norm, pmf_norm]
      simp only [← ProbOracleComp.runWith_eq_run_interpret]
      rw [PMF.bind_comm]
      exact congrArg (PMF.bind _) (funext fun r => ih r s hs)
    | inr req =>
      simp only [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runWith_eq_run_interpret]
      simp only [interp_norm, pmf_norm]
      simp only [← ProbOracleComp.runWith_eq_run_interpret]
      dsimp only [StateT.run]
      rcases hstep req s hs with ⟨heq, hnot⟩ | ⟨hbind, hdone⟩
      · simp_rw [heq (PMF.pure _) dR]
        rw [PMF.bind_comm]
        exact PMF.bind_congr_on_support _ _ _ fun ⟨a, s'⟩ hm => ih a s' (hnot a s' hm)
      · rw [hbind, PMF.bind_bind]
        refine congrArg dR.bind (funext fun x =>
          PMF.bind_congr_on_support _ _ _ fun ⟨a, s'⟩ hm => ?_)
        exact runWith_eq_of_inv (h dR) (h (PMF.pure x)) done (hdone_pres dR)
          (hdone_eq dR (PMF.pure x)) (cont a) s' (hdone x a s' hm)

private theorem map_fst_true_eq_add_bad {S : Type} (μ : PMF (Bool × S)) (bad : S → Bool) :
    (μ.map Prod.fst) true =
      (μ.map fun p => p.1 && !bad p.2) true + (μ.map fun p => p.1 && bad p.2) true := by
  rw [PMF.map_apply, PMF.map_apply, PMF.map_apply, ← tsum_add]
  refine tsum_congr fun ⟨b, s⟩ => ?_
  cases b <;> cases bad s <;> simp

private theorem advantage_map_fst_eq_mask_bad {S : Type} (μ₁ μ₂ : PMF (Bool × S))
    (bad : S → Bool)
    (hbad : (μ₁.map fun p => p.1 && bad p.2) true = (μ₂.map fun p => p.1 && bad p.2) true) :
    Game.advantage (μ₁.map Prod.fst) (μ₂.map Prod.fst) =
      Game.advantage (μ₁.map fun p => p.1 && !bad p.2) (μ₂.map fun p => p.1 && !bad p.2) := by
  apply NNReal.eq
  rw [Game.coe_advantage, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    Game.coe_succProbability, Game.coe_succProbability,
    map_fst_true_eq_add_bad μ₁ bad, map_fst_true_eq_add_bad μ₂ bad,
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hbad]
  ring_nf

/-- If `bad` never holds on a reachable invariant, masking output by `!bad` is unchanged and
`bad` occurs with probability zero. -/
theorem runWith_map_bad_eq_pure_false {Query State : Type} {spec : Query → Type}
    (h : (q : Query) → StateT State PMF (spec q)) (inv : State → Prop) (bad : State → Bool)
    (hinv_false : ∀ s, inv s → bad s = false)
    (hinv_pres : ∀ q s, inv s → ∀ a s', (a, s') ∈ (h q s).support → inv s')
    (prog : ProbOracleComp spec Bool) (s : State) (hs : inv s) :
    (ProbOracleComp.runWith h prog s).map (fun p => p.1 && bad p.2) = PMF.pure false := by
  rw [← PMF.bind_const (ProbOracleComp.runWith h prog s) (PMF.pure false), PMF.map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨b, s'⟩ hm => ?_
  simp [hinv_false s' (ProbOracleComp.runWith_invariant h inv hinv_pres prog s hs b s' hm)]

/-- Two handlers agreeing whenever `bad = false` induce the same `!bad`-masked output law. -/
theorem runWith_map_not_bad_eq {Query State : Type} {spec : Query → Type}
    (h₁ h₂ : (q : Query) → StateT State PMF (spec q)) (bad : State → Bool)
    (hpres₁ : ∀ q s, bad s = true → ∀ a s', (a, s') ∈ (h₁ q s).support → bad s' = true)
    (hpres₂ : ∀ q s, bad s = true → ∀ a s', (a, s') ∈ (h₂ q s).support → bad s' = true)
    (hstep : ∀ q s, bad s = false →
      h₁ q s = h₂ q s ∨
        (∀ a s', (a, s') ∈ (h₁ q s).support → bad s' = true) ∧
        (∀ a s', (a, s') ∈ (h₂ q s).support → bad s' = true))
    (prog : ProbOracleComp spec Bool) (s : State) :
    (ProbOracleComp.runWith h₁ prog s).map (fun p => p.1 && !bad p.2) =
      (ProbOracleComp.runWith h₂ prog s).map (fun p => p.1 && !bad p.2) := by
  have hkill (h : (q : Query) → StateT State PMF (spec q))
      (hp : ∀ q s, bad s = true → ∀ a s', (a, s') ∈ (h q s).support → bad s' = true)
      {q : Query} {f : spec q → ProbOracleComp spec Bool} {μ : PMF (spec q × State)}
      (hm : ∀ a s', (a, s') ∈ μ.support → bad s' = true) :
      (μ.bind fun p => (ProbOracleComp.runWith h (f p.1) p.2).map fun x => x.1 && !bad x.2) =
        PMF.pure false :=
    (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun ⟨a, s'⟩ hmem =>
      runWith_map_bad_eq_pure_false h (fun t => bad t = true) (fun t => !bad t)
        (fun t ht => by simp [ht]) hp (f a) s' (hm a s' hmem)).trans (PMF.bind_const _ _)
  induction prog using OracleComp.induction generalizing s with
  | pure b => simp [ProbOracleComp.runWith_pure]
  | query_bind q cont ih =>
    cases q with
    | inl k =>
      simp only [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runWith_eq_run_interpret]
      simp only [interp_norm, pmf_norm]
      simp only [← ProbOracleComp.runWith_eq_run_interpret]
      exact congrArg (PMF.bind _) (funext fun r => ih r s)
    | inr req =>
      simp only [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runWith_eq_run_interpret]
      simp only [interp_norm, pmf_norm]
      simp only [← ProbOracleComp.runWith_eq_run_interpret]
      dsimp only [StateT.run]
      cases hb : bad s with
      | true => rw [hkill h₁ hpres₁ (hpres₁ req s hb), hkill h₂ hpres₂ (hpres₂ req s hb)]
      | false =>
        rcases hstep req s hb with heq | ⟨hb₁, hb₂⟩
        · rw [heq]
          exact congrArg (PMF.bind _) (funext fun ⟨a, s'⟩ => ih a s')
        · rw [hkill h₁ hpres₁ hb₁, hkill h₂ hpres₂ hb₂]

private theorem runWith_map_bad_agree_of_disjoint {Query State : Type} {spec : Query → Type}
    (h₁ h₂ : (q : Query) → StateT State PMF (spec q)) (bad safe : State → Bool)
    (hbad_eq : ∀ q s, bad s = true → h₁ q s = h₂ q s)
    (hsafe_pres₁ : ∀ q s, safe s = true ∧ bad s = false →
      ∀ a s', (a, s') ∈ (h₁ q s).support → safe s' = true ∧ bad s' = false)
    (hsafe_pres₂ : ∀ q s, safe s = true ∧ bad s = false →
      ∀ a s', (a, s') ∈ (h₂ q s).support → safe s' = true ∧ bad s' = false)
    (hneither : ∀ q s, bad s = false → safe s = false →
      h₁ q s = h₂ q s ∨
        (∀ a s', (a, s') ∈ (h₁ q s).support → safe s' = true ∧ bad s' = false) ∧
        (∀ a s', (a, s') ∈ (h₂ q s).support → safe s' = true ∧ bad s' = false))
    (prog : ProbOracleComp spec Bool) (s : State) :
    (ProbOracleComp.runWith h₁ prog s).map (fun p => p.1 && bad p.2) =
      (ProbOracleComp.runWith h₂ prog s).map (fun p => p.1 && bad p.2) := by
  have hkill (h : (q : Query) → StateT State PMF (spec q))
      (hp : ∀ q s, safe s = true ∧ bad s = false →
        ∀ a s', (a, s') ∈ (h q s).support → safe s' = true ∧ bad s' = false)
      {q : Query} {f : spec q → ProbOracleComp spec Bool} {μ : PMF (spec q × State)}
      (hm : ∀ a s', (a, s') ∈ μ.support → safe s' = true ∧ bad s' = false) :
      (μ.bind fun p => (ProbOracleComp.runWith h (f p.1) p.2).map fun x => x.1 && bad x.2) =
        PMF.pure false :=
    (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun ⟨a, s'⟩ hmem =>
      runWith_map_bad_eq_pure_false h (fun t => safe t = true ∧ bad t = false) bad
        (fun _ ht => ht.2) hp (f a) s' (hm a s' hmem)).trans (PMF.bind_const _ _)
  induction prog using OracleComp.induction generalizing s with
  | pure b => simp [ProbOracleComp.runWith_pure]
  | query_bind q cont ih =>
    cases q with
    | inl k =>
      simp only [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runWith_eq_run_interpret]
      simp only [interp_norm, pmf_norm]
      simp only [← ProbOracleComp.runWith_eq_run_interpret]
      exact congrArg (PMF.bind _) (funext fun r => ih r s)
    | inr req =>
      simp only [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runWith_eq_run_interpret]
      simp only [interp_norm, pmf_norm]
      simp only [← ProbOracleComp.runWith_eq_run_interpret]
      dsimp only [StateT.run]
      cases hb : bad s with
      | true =>
        rw [hbad_eq req s hb]
        exact congrArg (PMF.bind _) (funext fun ⟨a, s'⟩ => ih a s')
      | false =>
        cases hs : safe s with
        | true =>
          rw [hkill h₁ hsafe_pres₁ (hsafe_pres₁ req s ⟨hs, hb⟩),
            hkill h₂ hsafe_pres₂ (hsafe_pres₂ req s ⟨hs, hb⟩)]
        | false =>
          rcases hneither req s hb hs with heq | ⟨hs1, hs2⟩
          · rw [heq]
            exact congrArg (PMF.bind _) (funext fun ⟨a, s'⟩ => ih a s')
          · rw [hkill h₁ hsafe_pres₁ hs1, hkill h₂ hsafe_pres₂ hs2]

/-- Unified BR93 challenger for `signedDH F S`, parameterized by whether `.corrupt` returns secret
keys (`leakSK`), whether forged Alice/Bob shares are rejected (`rejectForgeA`, `rejectForgeB`),
and the `.test` ideal key distribution (`none` for real session key). -/
@[expose] noncomputable def simBR93Challenger (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool)
    (leakSK rejectForgeA rejectForgeB : Bool) (idealDraw : Option (PMF (List Bool))) :
    BR93Op × List Bool → StateT BR93State PMF (List Bool) :=
  fun (op, req) s =>
    match op with
    | .getParams => PMF.pure (encBR93Public F ⟨d, pkA, pkB⟩, s)
    | .sendInit =>
      (ProbComp.eval ((signedDH F S).initFlow n d skA pkA pkB)).map fun res =>
        let slot : BR93Slot :=
          ⟨res.1, res.2, [], (signedDH F S).flowShare res.2, [], .running, [], false⟩
        (res.2, { s with alice := s.alice ++ [slot] })
    | .sendRespond =>
      let w := decSignedDHWireMsg.decode req
      if encSignedDHWireMsg w == req &&
          S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig then
        if rejectForgeA && !(s.alice.any fun a => a.share1 == w.share) then
          PMF.pure (encBR93RespondReply ⟨[], false⟩, s)
        else
          (ProbComp.eval (F.sampleExp n d)).bind fun b =>
            let shareY := F.smul (d, b, F.encode d (F.generator d))
            let payload := encSignedDHAuthPayload (.respond pkA pkB w.share shareY)
            (ProbComp.eval (S.sign skB payload)).map fun sigB =>
              let msg2 := encSignedDHWireMsg ⟨shareY, sigB⟩
              let key := F.smul (d, b, w.share)
              let slot : BR93Slot := ⟨[], req, msg2, w.share, shareY, .finished, key, false⟩
              (encBR93RespondReply ⟨msg2, true⟩, { s with bob := s.bob ++ [slot] })
      else
        PMF.pure (encBR93RespondReply ⟨[], false⟩, s)
    | .sendFinish =>
      let f := decBR93FinishReq.decode req
      match s.alice[f.sessionIdx]? with
      | none => PMF.pure (encBool false, s)
      | some slot =>
        if slot.phase == .running then
          let w1 := decSignedDHWireMsg.decode slot.msg1
          let w2 := decSignedDHWireMsg.decode f.message
          if encSignedDHWireMsg w2 == f.message &&
              S.verify pkB (encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share)) w2.sig then
            if rejectForgeB &&
                !(s.bob.any fun b => b.share1 == w1.share && b.share2 == w2.share) then
              PMF.pure (encBool false, s)
            else
              let key := F.smul (d, ofBits slot.ephState, w2.share)
              let slot' : BR93Slot :=
                { slot with
                  msg2 := f.message
                  share2 := w2.share
                  phase := .finished
                  sessionKey := key }
              PMF.pure (encBool true, { s with alice := s.alice.set f.sessionIdx slot' })
          else
            PMF.pure (encBool false, s)
        else
          PMF.pure (encBool false, s)
    | .reveal =>
      let r := decBR93SessionRef.decode req
      match s.getSlot r.role r.sessionIdx with
      | none => PMF.pure ([], s)
      | some slot =>
        if slot.phase == .finished && !s.isTestedOrPartner r.role r.sessionIdx slot then
          PMF.pure (slot.sessionKey, s.setSlot r.role r.sessionIdx { slot with revealed := true })
        else
          PMF.pure ([], s)
    | .corrupt =>
      let role := decRole.decode req
      if s.tested then
        PMF.pure ([], s)
      else
        match role with
        | .left => PMF.pure (if leakSK then skA else [], { s with corruptedAlice := true })
        | .right => PMF.pure (if leakSK then skB else [], { s with corruptedBob := true })
    | .test =>
      let r := decBR93SessionRef.decode req
      if s.tested || s.corruptedAlice || s.corruptedBob then
        PMF.pure ([], s)
      else
        match s.getSlot r.role r.sessionIdx with
        | none => PMF.pure ([], s)
        | some slot =>
          if slot.phase == .finished && !slot.revealed && !s.hasPartnerRevealed r.role slot then
            let s' : BR93State :=
              { s with tested := true, testRole := r.role, testIdx := r.sessionIdx }
            match idealDraw with
            | none => PMF.pure (encSilentOption encBits (some slot.sessionKey), s')
            | some dK =>
              if s.isAuthenticated r.role slot then
                dK.map fun k => (encSilentOption encBits (some k), s')
              else
                PMF.pure (encSilentOption encBits none, s')
          else
            PMF.pure ([], s)

/-- Distribution of `c • g` when `c` is drawn from `F.sampleExp n d`. -/
@[expose] noncomputable def sampleExpKeyLaw (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    PMF (List Bool) :=
  (ProbComp.eval (F.sampleExp n d)).map fun c => F.smul (d, c, F.encode d (F.generator d))

/-- Parameterized BR93 hybrid game for `signedDH F S` with configurable forgery rejection flags
and ideal test-key distribution. -/
@[expose] noncomputable def simBR93Game (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setup : ℕ → PMF F.Desc) (rejectForgeA rejectForgeB : Bool)
    (idealDraw : F.Desc → Option (PMF (List Bool)))
    (adversary : BR93Adversary) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (S.keyGen n)).bind fun keysA =>
      (ProbComp.eval (S.keyGen n)).bind fun keysB =>
        (ProbOracleComp.runWith
          (simBR93Challenger F S n d keysA.1 keysA.2 keysB.1 keysB.2
            false rejectForgeA rejectForgeB (idealDraw d))
          (adversary n []) {}).map fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob)

private theorem br93Challenger_signedDH_eq_sim (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (ideal : Bool)
    (q : BR93Op × List Bool) (s : BR93State) :
    br93Challenger (signedDH F S) n d pkA skA pkB skB ideal q s =
      simBR93Challenger F S n d pkA skA pkB skB true false false
        (if ideal then some ((signedDH F S).idealKey d) else none) q s := by
  rcases q with ⟨op, req⟩
  cases op with
  | getParams | sendInit | reveal => rfl
  | sendRespond =>
    simp only [br93Challenger, simBR93Challenger, signedDH, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
    split_ifs
    · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
        decSignedDHWireMsg.decode_enc]
      rfl
    · simp [ProbComp.eval_pure]
  | sendFinish =>
    simp only [br93Challenger, simBR93Challenger, signedDH, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
    cases s.alice[(decBR93FinishReq.decode req).sessionIdx]? with
    | none => rfl
    | some slot =>
      dsimp only
      split_ifs <;> rfl
  | corrupt =>
    simp only [br93Challenger, simBR93Challenger, ↓reduceIte]
    rfl
  | test =>
    cases ideal <;> (simp [br93Challenger, simBR93Challenger]; rfl)

/-- Single structural flag lemma for `simBR93Challenger`: only `.corrupt` (when `!s.tested`)
modifies corruption flags and only `.test` (when `!s.tested && !corrupted`) sets `tested`. -/
private theorem mem_support_simBR93Challenger_flags (F : PrimeOrderGroupFamily)
    (S : WordSignatureScheme) (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool)
    (leakSK rejA rejB : Bool) (idealDraw : Option (PMF (List Bool)))
    {op : BR93Op} {req : List Bool} {s : BR93State} {a : List Bool} {s' : BR93State}
    (hm : (a, s') ∈ (simBR93Challenger F S n d pkA skA pkB skB leakSK rejA rejB idealDraw
      (op, req) s).support) :
    (s'.corruptedAlice = s.corruptedAlice ∧ s'.corruptedBob = s.corruptedBob ∧
      s'.tested = s.tested) ∨
    (op = .corrupt ∧ s.tested = false ∧ s'.tested = false ∧
      (s'.corruptedAlice || s'.corruptedBob) = true) ∨
    (op = .test ∧ s.tested = false ∧ (s.corruptedAlice || s.corruptedBob) = false ∧
      s'.tested = true ∧ s'.corruptedAlice = false ∧ s'.corruptedBob = false) := by
  cases op with
  | getParams =>
    simp only [simBR93Challenger, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    rcases hm with ⟨_, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
  | sendInit =>
    simp only [simBR93Challenger, PMF.mem_support_map_iff, Prod.mk.injEq] at hm
    rcases hm with ⟨_, _, _, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
  | sendRespond =>
    simp only [simBR93Challenger] at hm
    split_ifs at hm
    · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
    · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, _, _, _, _, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
    · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
  | sendFinish =>
    simp only [simBR93Challenger] at hm
    cases hget : s.alice[(decBR93FinishReq.decode req).sessionIdx]? with
    | none =>
      simp only [hget, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
    | some slot =>
      simp only [hget] at hm
      split_ifs at hm <;>
        (simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
         rcases hm with ⟨_, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩)
  | reveal =>
    simp only [simBR93Challenger] at hm
    cases hget : s.getSlot (decBR93SessionRef.decode req).role
        (decBR93SessionRef.decode req).sessionIdx with
    | none =>
      simp only [hget, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
    | some slot =>
      simp only [hget] at hm
      split_ifs at hm
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩
        cases (decBR93SessionRef.decode req).role <;> exact Or.inl ⟨rfl, rfl, rfl⟩
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
  | corrupt =>
    simp only [simBR93Challenger] at hm
    by_cases ht : s.tested = true
    · rw [ite_eq_left ht] at hm
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
    · rw [ite_eq_right ht] at hm
      have htf : s.tested = false := Bool.eq_false_iff.mpr ht
      cases hrole : decRole.decode req <;>
        (simp only [hrole, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
         rcases hm with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨rfl, htf, htf, by simp⟩))
  | test =>
    simp only [simBR93Challenger] at hm
    by_cases hguard : (s.tested || s.corruptedAlice || s.corruptedBob) = true
    · rw [ite_eq_left hguard] at hm
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
    · rw [ite_eq_right hguard] at hm
      have htf : s.tested = false := by cases h1 : s.tested <;> simp_all
      have hca : s.corruptedAlice = false := by cases h1 : s.corruptedAlice <;> simp_all
      have hcb : s.corruptedBob = false := by cases h1 : s.corruptedBob <;> simp_all
      cases hget : s.getSlot (decBR93SessionRef.decode req).role
          (decBR93SessionRef.decode req).sessionIdx with
      | none =>
        simp only [hget, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
      | some slot =>
        simp only [hget] at hm
        by_cases hfresh : (slot.phase == .finished && !slot.revealed &&
            !s.hasPartnerRevealed (decBR93SessionRef.decode req).role slot) = true
        · rw [ite_eq_left hfresh] at hm
          cases idealDraw with
          | none =>
            simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩
            exact Or.inr (Or.inr ⟨rfl, htf, by simp [hca, hcb], rfl, hca, hcb⟩)
          | some dK =>
            dsimp only at hm
            split_ifs at hm
            · simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, _, _, rfl⟩
              exact Or.inr (Or.inr ⟨rfl, htf, by simp [hca, hcb], rfl, hca, hcb⟩)
            · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩
              exact Or.inr (Or.inr ⟨rfl, htf, by simp [hca, hcb], rfl, hca, hcb⟩)
        · rw [ite_eq_right hfresh] at hm
          simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩

/-- **Hop 1 (`Corrupt`-before-`Test` elimination):** `br93Advantage` of `signedDH F S` equals
the advantage of `simBR93Game` (which suppresses `skA`/`skB` on `.corrupt` and masks corrupted
runs to `false`). -/
theorem br93Advantage_signedDH_eq_sim (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setup : ℕ → PMF F.Desc) (adversary : BR93Adversary) (n : ℕ) :
    br93Advantage (signedDH F S) setup adversary n =
      Game.advantage
        (simBR93Game F S setup false false (fun _ => none) adversary n)
        (simBR93Game F S setup false false
          (fun d => some ((signedDH F S).idealKey d)) adversary n) := by
  let bad : BR93State → Bool := fun s => s.corruptedAlice || s.corruptedBob
  have hfixed (d : F.Desc) (pkA skA pkB skB : List Bool) :
      let c (leak : Bool) (dK : Option (PMF (List Bool))) :=
        simBR93Challenger F S n d pkA skA pkB skB leak false false dK
      let dI := some ((signedDH F S).idealKey d)
      ((ProbOracleComp.runWith (c true none) (adversary n []) {}).map
          fun p => p.1 && bad p.2) true =
        ((ProbOracleComp.runWith (c true dI) (adversary n []) {}).map
          fun p => p.1 && bad p.2) true ∧
      (∀ dK, (ProbOracleComp.runWith (c true dK) (adversary n []) {}).map
          (fun p => p.1 && !bad p.2) =
        (ProbOracleComp.runWith (c false dK) (adversary n []) {}).map
          (fun p => p.1 && !bad p.2)) := by
    intro c dI
    have hpresC (leak : Bool) (dK : Option (PMF (List Bool))) (q : BR93Op × List Bool)
        (s : BR93State) (hc : bad s = true) (a : List Bool) (s' : BR93State)
        (hm : (a, s') ∈ (c leak dK q s).support) : bad s' = true := by
      rcases mem_support_simBR93Challenger_flags F S n d pkA skA pkB skB leak false false dK hm with
        ⟨h1, h2, _⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, h1, _⟩
      · simpa only [bad, h1, h2] using hc
      · exact h1
      · simp [bad, h1] at hc
    have hpresT (dK : Option (PMF (List Bool))) (q : BR93Op × List Bool) (s : BR93State)
        (ht : s.tested = true ∧ bad s = false) (a : List Bool) (s' : BR93State)
        (hm : (a, s') ∈ (c true dK q s).support) : s'.tested = true ∧ bad s' = false := by
      rcases mem_support_simBR93Challenger_flags F S n d pkA skA pkB skB true false false dK hm with
        ⟨h1, h2, h3⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩
      · exact ⟨h3.trans ht.1, by simpa only [bad, h1, h2] using ht.2⟩
      · simp [ht.1] at h1
      · simp [ht.1] at h1
    refine ⟨?_, fun dK => ?_⟩
    · refine congrArg (fun p : PMF Bool => p true)
        (runWith_map_bad_agree_of_disjoint (c true none) (c true dI) bad (fun s => s.tested)
          (fun ⟨op, req⟩ s hc => by
            cases op with
            | test =>
              have hco : (s.tested || s.corruptedAlice || s.corruptedBob) = true := by
                rw [Bool.or_assoc]; exact Bool.or_eq_true_iff.mpr (Or.inr hc)
              simp [c, simBR93Challenger, hco]
            | _ => rfl)
          (hpresT none) (hpresT dI)
          (fun ⟨op, req⟩ s hb ht => by
            cases op with
            | test =>
              have hco : (s.tested || s.corruptedAlice || s.corruptedBob) = false := by
                rw [Bool.or_assoc, ht, Bool.false_or]; exact hb
              cases hget : s.getSlot (decBR93SessionRef.decode req).role
                  (decBR93SessionRef.decode req).sessionIdx with
              | none => left; simp [c, simBR93Challenger, hco, hget]
              | some slot =>
                by_cases hfr : (slot.phase == .finished && !slot.revealed &&
                    !s.hasPartnerRevealed (decBR93SessionRef.decode req).role slot) = true
                · refine Or.inr ⟨fun a s' hm => ?_, fun a s' hm => ?_⟩
                  · simp only [c, simBR93Challenger, hco, Bool.false_eq_true, ↓reduceIte, hget, hfr,
                      PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                    rcases hm with ⟨_, rfl⟩; exact ⟨rfl, hb⟩
                  · simp only [c, simBR93Challenger, hco, Bool.false_eq_true, ↓reduceIte, hget, hfr,
                      dI] at hm
                    split_ifs at hm
                    · simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hm
                      rcases hm with ⟨_, _, _, rfl⟩; exact ⟨rfl, hb⟩
                    · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                      rcases hm with ⟨_, rfl⟩; exact ⟨rfl, hb⟩
                · left; simp [c, simBR93Challenger, hco, hget, hfr]
            | _ => exact Or.inl rfl)
          (adversary n []) {})
    · refine runWith_map_not_bad_eq (c true dK) (c false dK) bad (hpresC true dK) (hpresC false dK)
        (fun ⟨op, req⟩ s _ => by
          cases op with
          | corrupt =>
            by_cases ht : s.tested = true
            · exact Or.inl (by simp [c, simBR93Challenger, ht])
            · refine Or.inr ⟨fun a s' hm => ?_, fun a s' hm => ?_⟩ <;>
              · simp only [c, simBR93Challenger, ite_eq_right ht] at hm
                cases hrole : decRole.decode req <;>
                  (simp only [hrole, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                   rcases hm with ⟨_, rfl⟩; simp [bad])
          | _ => exact Or.inl rfl)
        (adversary n []) {}
  let μ (ideal : Bool) : PMF (Bool × BR93State) :=
    (setup n).bind fun d =>
      (ProbComp.eval (S.keyGen n)).bind fun keysA =>
        (ProbComp.eval (S.keyGen n)).bind fun keysB =>
          ProbOracleComp.runWith
            (simBR93Challenger F S n d keysA.1 keysA.2 keysB.1 keysB.2 true false false
              (if ideal then some ((signedDH F S).idealKey d) else none))
            (adversary n []) {}
  have hgame (ideal : Bool) :
      br93Game (signedDH F S) setup ideal adversary n = (μ ideal).map Prod.fst := by
    simp only [br93Game, signedDH, μ, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun keysA =>
      congrArg (PMF.bind _) (funext fun keysB => congrArg (PMF.map Prod.fst) ?_)))
    exact congrArg (fun h => ProbOracleComp.runWith h (adversary n []) {})
      (funext fun q => funext fun s =>
        br93Challenger_signedDH_eq_sim F S n d keysA.1 keysA.2 keysB.1 keysB.2 ideal q s)
  have hbad_eq : ((μ false).map fun p => p.1 && bad p.2) true =
      ((μ true).map fun p => p.1 && bad p.2) true := by
    simp only [μ, PMF.map_bind, PMF.bind_apply, Bool.false_eq_true, ↓reduceIte]
    exact tsum_congr fun d => congrArg _ (tsum_congr fun keysA => congrArg _
      (tsum_congr fun keysB => congrArg _ (hfixed d keysA.1 keysA.2 keysB.1 keysB.2).1))
  have hsim (ideal : Bool) : (μ ideal).map (fun p => p.1 && !bad p.2) =
      simBR93Game F S setup false false
        (fun d => if ideal then some ((signedDH F S).idealKey d) else none) adversary n := by
    simp only [μ, simBR93Game, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun keysA =>
      congrArg (PMF.bind _) (funext fun keysB =>
        (hfixed d keysA.1 keysA.2 keysB.1 keysB.2).2 _)))
  rw [br93Advantage, br93RealGame, br93IdealGame, hgame false, hgame true,
    advantage_map_fst_eq_mask_bad (μ false) (μ true) bad hbad_eq, hsim false, hsim true]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- Replacing the exact uniform `idealKey d` draw on `.test` by `sampleExpKeyLaw F n d` changes
`simBR93Game` by at most `1 / 2 ^ n`. -/
theorem advantage_simBR93Game_idealExact_idealSampleExp_le
    (F : PrimeOrderGroupFamily) (S : WordSignatureScheme) (setup : ℕ → PMF F.Desc)
    (rejA rejB : Bool) (adversary : BR93Adversary) (n : ℕ) :
    Game.advantage
      (simBR93Game F S setup rejA rejB (fun d => some ((signedDH F S).idealKey d)) adversary n)
      (simBR93Game F S setup rejA rejB (fun d => some (sampleExpKeyLaw F n d)) adversary n) ≤
      1 / 2 ^ n := by
  simp only [simBR93Game]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d =>
    Game.advantage_bind_le_nnreal _ _ _ fun keysA =>
      Game.advantage_bind_le_nnreal _ _ _ fun keysB => ?_
  let hParam (dC : PMF (ZMod (F.order d))) :
      BR93Op × List Bool → StateT BR93State PMF (List Bool) :=
    simBR93Challenger F S n d keysA.1 keysA.2 keysB.1 keysB.2 false rejA rejB
      (some (dC.map fun c => F.encode d (c • F.generator d)))
  have hdone_eq (d₁ d₂ : PMF (ZMod (F.order d))) (q : BR93Op × List Bool) (s : BR93State)
      (ht : s.tested = true) : hParam d₁ q s = hParam d₂ q s := by
    rcases q with ⟨op, req⟩
    cases op with
    | test => simp only [hParam, simBR93Challenger, ht, Bool.true_or, ↓reduceIte]
    | _ => rfl
  have hpres (dC : PMF (ZMod (F.order d))) (q : BR93Op × List Bool) (s : BR93State)
      (ht : s.tested = true) (a : List Bool) (s' : BR93State)
      (hm : (a, s') ∈ (hParam dC q s).support) : s'.tested = true := by
    rcases mem_support_simBR93Challenger_flags F S n d keysA.1 keysA.2 keysB.1 keysB.2 false
        rejA rejB _ hm with ⟨_, _, h3⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩
    · exact h3.trans ht
    · exact absurd (ht.symm.trans h1) (by decide)
    · exact absurd (ht.symm.trans h1) (by decide)
  have hstep (dC : PMF (ZMod (F.order d))) (q : BR93Op × List Bool) (s : BR93State)
      (ht : ¬ s.tested = true) :
      ((∀ d₁ d₂, hParam d₁ q s = hParam d₂ q s) ∧
        ∀ a s', (a, s') ∈ (hParam dC q s).support → ¬ s'.tested = true) ∨
      (hParam dC q s = dC.bind (fun c => hParam (PMF.pure c) q s) ∧
        ∀ c a s', (a, s') ∈ (hParam (PMF.pure c) q s).support → s'.tested = true) := by
    rcases q with ⟨op, req⟩
    by_cases hop : op = .test
    · subst hop
      have htf : s.tested = false := Bool.eq_false_iff.mpr ht
      by_cases hc : (s.corruptedAlice || s.corruptedBob) = true
      · have hco : (s.tested || s.corruptedAlice || s.corruptedBob) = true := by
          rw [Bool.or_assoc]; exact Bool.or_eq_true_iff.mpr (Or.inr hc)
        refine Or.inl ⟨fun _ _ => by simp only [hParam, simBR93Challenger, hco, ↓reduceIte],
          fun a s' hm => ?_⟩
        simp only [hParam, simBR93Challenger, hco, ↓reduceIte,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact ht
      · have hcf : (s.corruptedAlice || s.corruptedBob) = false := Bool.eq_false_iff.mpr hc
        have hco : (s.tested || s.corruptedAlice || s.corruptedBob) = false := by
          rw [Bool.or_assoc, htf, Bool.false_or]; exact hcf
        cases hget : s.getSlot (decBR93SessionRef.decode req).role
            (decBR93SessionRef.decode req).sessionIdx with
        | none =>
          refine Or.inl ⟨fun _ _ => by
            simp only [hParam, simBR93Challenger, hco, Bool.false_eq_true, ↓reduceIte, hget],
            fun a s' hm => ?_⟩
          simp only [hParam, simBR93Challenger, hco, Bool.false_eq_true, ↓reduceIte, hget,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact ht
        | some slot =>
          by_cases hfr : (slot.phase == .finished && !slot.revealed &&
              !s.hasPartnerRevealed (decBR93SessionRef.decode req).role slot) = true
          · refine Or.inr ⟨?_, fun c a s' hm => ?_⟩
            · simp only [hParam, simBR93Challenger, hco, Bool.false_eq_true, ↓reduceIte, hget, hfr,
                PMF.pure_map]
              split_ifs
              · rw [PMF.map_comp]; rfl
              · exact (PMF.bind_const dC _).symm
            · simp only [hParam, simBR93Challenger, hco, Bool.false_eq_true, ↓reduceIte, hget, hfr,
                PMF.pure_map] at hm
              split_ifs at hm <;>
                (simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                 rcases hm with ⟨_, rfl⟩; rfl)
          · refine Or.inl ⟨fun _ _ => by
              simp only [hParam, simBR93Challenger, hco, Bool.false_eq_true, ↓reduceIte, hget,
                ite_eq_right hfr],
              fun a s' hm => ?_⟩
            simp only [hParam, simBR93Challenger, hco, Bool.false_eq_true, ↓reduceIte, hget,
              ite_eq_right hfr, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩; exact ht
    · refine Or.inl ⟨fun _ _ => by cases op <;> first | exact (hop rfl).elim | rfl,
        fun a s' hm => ?_⟩
      rcases mem_support_simBR93Challenger_flags F S n d keysA.1 keysA.2 keysB.1 keysB.2 false
          rejA rejB _ hm with ⟨_, _, h3⟩ | ⟨_, _, h3, _⟩ | ⟨h1, _⟩
      · exact h3.symm ▸ ht
      · exact h3.symm ▸ (by decide)
      · exact (hop h1).elim
  have hUnifEq : (signedDH F S).idealKey d =
      (PMF.uniformOfFintype (ZMod (F.order d))).map fun c => F.encode d (c • F.generator d) := rfl
  have hSampleEq : sampleExpKeyLaw F n d =
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map
        fun c => F.encode d (c • F.generator d) := by
    simp only [sampleExpKeyLaw, PMF.map_comp, Function.comp_def, F.smul_encode]
  have hL := runWith_presample_once hParam (PMF.uniformOfFintype (ZMod (F.order d)))
    (fun s => s.tested = true) hdone_eq hpres (hstep _) (adversary n []) {} (by decide)
  have hR := (runWith_presample_once hParam
    ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d)))
    (fun s => s.tested = true) hdone_eq hpres (hstep _) (adversary n []) {} (by decide)).trans
    (PMF.bind_map _ _ _)
  simp only [Function.comp_def] at hR
  have hAdv := F.advantage_bind_sampleExp_le n d fun c =>
    (ProbOracleComp.runWith (hParam (PMF.pure c)) (adversary n []) {}).map
      fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob)
  rw [Game.advantage_comm, ← PMF.map_bind, ← PMF.map_bind, ← hL, ← hR] at hAdv
  simpa only [hParam, ← hUnifEq, ← hSampleEq] using hAdv


end Cslib.Crypto.Protocols.AKE
