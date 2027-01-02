/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.PlantingSetup
public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Reprogram
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Passive Tracker Equivalence and Mode-Invariance for Salted Revocable IBE

Internal proof module establishing:
* `eval_revIbeIdealHitBody_eq_track`: on any patched oracle `revIbePatchGrp g2 a H0 tId tEp`,
  `revIbeIdealHitBody` accepts with the exact probability that `revIbeTrackExec` reaches a
  challenge `(id, ep)` whose target pad query `(id, ep, r * g1, shared)` appears in `tr2.padLog`.
* `eval_trackExec_forget_ro_eq`: forgetting `tr2.seen` and `tr2.roOrder` from `revIbeTrackExec`
  yields a distribution independent of `mode : Bool`.
-/

namespace Cslib.Crypto.AIROM.SaltedRevocableIBE.Internal

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

variable {F Salt Id Epoch G₁ G₂ Gₜ State Req : Type} {mLen : ℕ}
  [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ]
  [DecidableEq Salt] [DecidableEq Id] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]

/-! ### Pad-Log Extraction and Single-Step Oracle Coupling -/

omit [Field F] [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Id] [DecidableEq Epoch]
  [LE Epoch] [DecidableLE Epoch] in
/-- Extracts all salt-`a` `.padHash` queries from a query log in reverse order, prepending onto
`init`. -/
@[expose] public def extractPads (a : Salt)
    (log : List (RevIbeDomain Salt Id Epoch G₁ Gₜ × RevIbeRange G₂ mLen))
    (init : List (Id × Epoch × G₁ × Gₜ)) : List (Id × Epoch × G₁ × Gₜ) :=
  log.foldl (fun acc p =>
    match p.1 with
    | (a', .padHash id ep u k) => if a' = a then (id, ep, u, k) :: acc else acc
    | _ => acc) init

omit [Field F] [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Id] [DecidableEq Epoch]
  [LE Epoch] [DecidableLE Epoch] in
private theorem extractPads_append (a : Salt)
    (l₁ l₂ : List (RevIbeDomain Salt Id Epoch G₁ Gₜ × RevIbeRange G₂ mLen))
    (init : List (Id × Epoch × G₁ × Gₜ)) :
    extractPads a (l₁ ++ l₂) init = extractPads a l₂ (extractPads a l₁ init) :=
  List.foldl_append

omit [Field F] [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [LE Epoch] [DecidableLE Epoch] in
/-- Membership characterization for `extractPads`. -/
public theorem mem_extractPads_iff [DecidableEq G₁] [DecidableEq Gₜ] (a : Salt)
    (log : List (RevIbeDomain Salt Id Epoch G₁ Gₜ × RevIbeRange G₂ mLen))
    (init : List (Id × Epoch × G₁ × Gₜ)) (id : Id) (ep : Epoch) (u : G₁) (k : Gₜ) :
    (id, ep, u, k) ∈ extractPads a log init ↔
      (id, ep, u, k) ∈ init ∨ log.any (fun p => decide (p.1 = (a, .padHash id ep u k))) = true := by
  induction log generalizing init with
  | nil => simp [extractPads]
  | cons hd tl ih =>
    rcases hd with ⟨⟨a', tag⟩, r⟩
    cases tag with
    | idHash _ | epHash _ _ => simpa [extractPads] using ih init
    | padHash id' ep' u' k' =>
      by_cases ha : a' = a
      · subst ha
        have hfold : extractPads a' (((a', .padHash id' ep' u' k'), r) :: tl) init =
            extractPads a' tl ((id', ep', u', k') :: init) := by simp [extractPads]
        rw [hfold, ih ((id', ep', u', k') :: init)]
        simp only [List.mem_cons, List.any_cons, Bool.or_eq_true, decide_eq_true_eq,
          Prod.mk.injEq, RevIbeTag.padHash.injEq, true_and]
        tauto
      · have hfold : extractPads a (((a', .padHash id' ep' u' k'), r) :: tl) init =
            extractPads a tl init := by simp [extractPads, ha]
        rw [hfold, ih init]
        simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq, Prod.mk.injEq, ha,
          false_and, false_or]

private noncomputable def padOnlyOracle (g₂ : G₂) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) :
    RevIbeDomain Salt Id Epoch G₁ Gₜ → List (Id × Epoch × G₁ × Gₜ) →
      PMF (RevIbeRange G₂ mLen × List (Id × Epoch × G₁ × Gₜ)) :=
  fun q pad =>
    let ans := revIbePatchGrp g₂ a H0 tId tEp q
    let pad' := match q with
      | (a', .padHash id ep u k) => if a' = a then (id, ep, u, k) :: pad else pad
      | _ => pad
    PMF.pure (ans, pad')

omit [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ]
  [LE Epoch] [DecidableLE Epoch] in
private theorem eval_map_padLog_trackOracle {α : Type} (mode : Bool) (g₂ : G₂) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F)
    (A : ProbOracleComp (fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ => RevIbeRange G₂ mLen) α)
    (tr : RevIbeTrackState Id Epoch G₁ Gₜ) :
    (ProbComp.eval ((A.runState fun q u =>
        pure (revIbeTrackOracle mode g₂ a H0 tId tEp q u)).run tr)).map
        (fun p => (p.1, p.2.padLog)) =
      (ProbComp.eval (A.runLog (fun x => pure (revIbePatchGrp g₂ a H0 tId tEp x)))).map
        (fun p => (p.1, extractPads a p.2 tr.padLog)) := by
  rw [ProbOracleComp.runLog, eval_runState, eval_runState]
  have h1 := ProbOracleComp.runWith_map_state
    (oracle := fun q u => ProbComp.eval (pure (revIbeTrackOracle mode g₂ a H0 tId tEp q u)))
    (oracle' := padOnlyOracle g₂ a H0 tId tEp)
    (represent := fun u : RevIbeTrackState Id Epoch G₁ Gₜ => u.padLog) (fun ⟨a', tag⟩ s => by
      simp only [ProbComp.eval_pure, PMF.map, PMF.pure_bind, Function.comp_apply, padOnlyOracle]
      by_cases ha : a' = a
      · subst ha
        cases tag with
        | padHash _ _ _ _ => simp [revIbeTrackOracle]
        | idHash _ | epHash _ _ =>
          simp only [revIbeTrackOracle, revIbeTrackStep, ne_eq, not_true_eq_false, ↓reduceIte]
          split_ifs <;> rfl
      · cases tag <;> simp [revIbeTrackOracle, ha]) A tr
  have h2 := ProbOracleComp.runWith_map_state
    (oracle := fun q log => ProbComp.eval ((fun r => (r, log ++ [(q, r)])) <$>
      pure (revIbePatchGrp g₂ a H0 tId tEp q)))
    (oracle' := padOnlyOracle g₂ a H0 tId tEp)
    (represent := fun log => extractPads a log tr.padLog) (fun ⟨a', tag⟩ s => by
      simp only [map_pure, ProbComp.eval_pure, PMF.map, PMF.pure_bind, Function.comp_apply,
        padOnlyOracle, extractPads_append]
      by_cases ha : a' = a
      · subst ha
        cases tag <;> simp [extractPads]
      · cases tag <;> simp [extractPads, ha]) A []
  exact h1.trans (by simpa [extractPads] using h2.symm)

omit [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ]
  [LE Epoch] [DecidableLE Epoch] in
private theorem eval_bind_padLog_trackOracle {α β : Type} (mode : Bool) (g₂ : G₂) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F)
    (A : ProbOracleComp (fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ => RevIbeRange G₂ mLen) α)
    (tr : RevIbeTrackState Id Epoch G₁ Gₜ)
    (f : α × RevIbeTrackState Id Epoch G₁ Gₜ → PMF β)
    (g : α → List (Id × Epoch × G₁ × Gₜ) → PMF β)
    (hfg : ∀ x u, f (x, u) = g x u.padLog) :
    ((ProbComp.eval ((A.runState fun q u =>
        pure (revIbeTrackOracle mode g₂ a H0 tId tEp q u)).run tr)).bind f) =
      ((ProbComp.eval (A.runLog (fun x => pure (revIbePatchGrp g₂ a H0 tId tEp x)))).bind
        fun p => g p.1 (extractPads a p.2 tr.padLog)) := by
  have hl : ((ProbComp.eval ((A.runState fun q u =>
        pure (revIbeTrackOracle mode g₂ a H0 tId tEp q u)).run tr)).bind f) =
      ((ProbComp.eval ((A.runState fun q u =>
        pure (revIbeTrackOracle mode g₂ a H0 tId tEp q u)).run tr)).map
          (fun p => (p.1, p.2.padLog))).bind fun p => g p.1 p.2 := by
    rw [PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun p => hfg p.1 p.2)
  rw [hl, eval_map_padLog_trackOracle, PMF.bind_map]
  rfl

omit [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ]
  [DecidableEq Id] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch] in
private theorem map_extractPads_runLog_append {α β : Type} (g₂ : G₂) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F)
    (A : ProbOracleComp (fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ => RevIbeRange G₂ mLen) α)
    (f : α → List (Id × Epoch × G₁ × Gₜ) → β)
    (log : List (RevIbeDomain Salt Id Epoch G₁ Gₜ × RevIbeRange G₂ mLen))
    (init : List (Id × Epoch × G₁ × Gₜ)) :
    (ProbComp.eval ((A.runState fun q l =>
        (fun r => (r, l ++ [(q, r)])) <$> pure (revIbePatchGrp g₂ a H0 tId tEp q)).run log)).map
        (fun z => f z.1 (extractPads a z.2 init)) =
      (ProbComp.eval (A.runLog (fun x => pure (revIbePatchGrp g₂ a H0 tId tEp x)))).map
        (fun z => f z.1 (extractPads a z.2 (extractPads a log init))) := by
  have happend :
      ProbComp.eval ((A.runState fun q l =>
          (fun r => (r, l ++ [(q, r)])) <$> pure (revIbePatchGrp g₂ a H0 tId tEp q)).run log) =
        (ProbComp.eval (A.runLog (fun x => pure (revIbePatchGrp g₂ a H0 tId tEp x)))).map
          (fun z => (z.1, log ++ z.2)) := by
    symm
    rw [ProbOracleComp.runLog, eval_runState, eval_runState]
    simpa using ProbOracleComp.runWith_map_state
      (oracle := fun q l => ProbComp.eval ((fun r => (r, l ++ [(q, r)])) <$>
        pure (revIbePatchGrp g₂ a H0 tId tEp q)))
      (oracle' := fun q l => ProbComp.eval ((fun r => (r, l ++ [(q, r)])) <$>
        pure (revIbePatchGrp g₂ a H0 tId tEp q)))
      (represent := fun l => log ++ l) (fun q s => by simp [List.append_assoc]) A []
  rw [happend, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun z => by simp [extractPads_append])

omit [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ]
  [DecidableEq Id] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch] in
private theorem map_extractPads_runLog_query_nonpad {α β : Type} (g₂ : G₂) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F)
    (q : RevIbeDomain Salt Id Epoch G₁ Gₜ) (hnp : ∀ id ep u k, q ≠ (a, .padHash id ep u k))
    (cont : RevIbeRange G₂ mLen →
      ProbOracleComp (fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ => RevIbeRange G₂ mLen) α)
    (f : α → List (Id × Epoch × G₁ × Gₜ) → β)
    (log : List (RevIbeDomain Salt Id Epoch G₁ Gₜ × RevIbeRange G₂ mLen))
    (init : List (Id × Epoch × G₁ × Gₜ)) :
    (ProbComp.eval (((ProbOracleComp.query q >>= cont).runState fun x l =>
        (fun r => (r, l ++ [(x, r)])) <$> pure (revIbePatchGrp g₂ a H0 tId tEp x)).run log)).map
        (fun z => f z.1 (extractPads a z.2 init)) =
      (ProbComp.eval ((cont (revIbePatchGrp g₂ a H0 tId tEp q)).runLog
        (fun x => pure (revIbePatchGrp g₂ a H0 tId tEp x)))).map
        (fun z => f z.1 (extractPads a z.2 (extractPads a log init))) := by
  rw [runState_bind, StateT.run_bind, runState_query]
  change (ProbComp.eval ((((fun r => (r, log ++ [(q, r)])) <$>
    pure (revIbePatchGrp g₂ a H0 tId tEp q)) >>= fun p => ((cont p.1).runState fun x l =>
      (fun r => (r, l ++ [(x, r)])) <$> pure (revIbePatchGrp g₂ a H0 tId tEp x)).run p.2))).map
      (fun z => f z.1 (extractPads a z.2 init)) = _
  rw [map_pure, pure_bind]
  dsimp only
  rw [map_extractPads_runLog_append, extractPads_append]
  have hq : extractPads a [(q, revIbePatchGrp g₂ a H0 tId tEp q)] (extractPads a log init) =
      extractPads a log init := by
    rcases q with ⟨a', tag⟩
    cases tag with
    | idHash _ | epHash _ _ => rfl
    | padHash id ep u k =>
      simp [extractPads, show a' ≠ a from fun h => hnp id ep u k (h ▸ rfl)]
  rw [hq]

/-! ### Phase 1 & Phase 2 Pad-Log Coupling -/

private noncomputable def phase1LogStep (g₂ : G₂) (g₁ : G₁) (msk : F) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen)
    (rem' : ℕ) (skLog : List Id) (kuLog revLog : List (Id × Epoch))
    (act : RevIbeAction Id Epoch State Req) (pad : List (Id × Epoch × G₁ × Gₜ)) :
    PMF (RevIbePhase1Out Id Epoch State Req × List (Id × Epoch × G₁ × Gₜ)) :=
  match act with
  | .guess b => PMF.pure (.halt b, pad)
  | .challenge id ep req st' =>
    if id ∈ skLog ∧ ((id, ep) ∈ kuLog ∨ revIbeIsRevoked revLog id ep = false) then
      PMF.pure (.halt false, pad)
    else PMF.pure (.challenged id ep req st' skLog kuLog revLog, pad)
  | .extract id st' =>
    (ProbComp.eval ((revIbePhase1Loop g₁ msk a B rem' (id :: skLog) kuLog revLog (some st')
      (.extracted (some (tId id • msk • g₂)))).runLog
      (fun x => pure (revIbePatchGrp g₂ a H0 tId tEp x)))).map
        (fun z => (z.1, extractPads a z.2 pad))
  | .keyUpdate id ep st' =>
    if revIbeIsRevoked revLog id ep then
      (ProbComp.eval ((revIbePhase1Loop g₁ msk a B rem' skLog kuLog revLog (some st')
        (.keyUpdated none)).runLog (fun x => pure (revIbePatchGrp g₂ a H0 tId tEp x)))).map
          (fun z => (z.1, extractPads a z.2 pad))
    else
      (ProbComp.eval ((revIbePhase1Loop g₁ msk a B rem' skLog ((id, ep) :: kuLog) revLog
        (some st') (.keyUpdated (some (tEp (id, ep) • msk • g₂)))).runLog
        (fun x => pure (revIbePatchGrp g₂ a H0 tId tEp x)))).map
          (fun z => (z.1, extractPads a z.2 pad))
  | .revoke id ep st' =>
    (ProbComp.eval ((revIbePhase1Loop g₁ msk a B rem' skLog kuLog ((id, ep) :: revLog)
      (some st') .revoked).runLog (fun x => pure (revIbePatchGrp g₂ a H0 tId tEp x)))).map
        (fun z => (z.1, extractPads a z.2 pad))

omit [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ]
  [DecidableEq Id] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch] in
private theorem patchGrp_idHash_smul (g₂ : G₂) (msk : F) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (id : Id) :
    msk • (revIbePatchGrp g₂ a H0 tId tEp (a, .idHash id)).1 = tId id • msk • g₂ := by
  simp only [revIbePatchGrp, revIbePatchGrpRaw, ↓reduceIte]
  exact smul_comm msk (tId id) g₂

omit [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ]
  [DecidableEq Id] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch] in
private theorem patchGrp_epHash_smul (g₂ : G₂) (msk : F) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (id : Id) (ep : Epoch) :
    msk • (revIbePatchGrp g₂ a H0 tId tEp (a, .epHash id ep)).1 = tEp (id, ep) • msk • g₂ := by
  simp only [revIbePatchGrp, revIbePatchGrpRaw, ↓reduceIte]
  exact smul_comm msk (tEp (id, ep)) g₂

omit [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem eval_map_padLog_trackPhase1_zero (mode : Bool) (g₂ : G₂) (g₁ : G₁) (msk : F)
    (a : Salt) (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen)
    (skLog : List Id) (kuLog revLog : List (Id × Epoch))
    (st : Option State) (rep : RevIbeReply G₁ G₂ mLen) (tr : RevIbeTrackState Id Epoch G₁ Gₜ) :
    (ProbComp.eval (revIbeTrackPhase1 mode g₂ (msk • g₁) (msk • g₂) a H0 tId tEp B
          0 skLog kuLog revLog st rep tr)).map (fun p => (p.1, p.2.padLog)) =
      (ProbComp.eval ((revIbePhase1Loop g₁ msk a B 0 skLog kuLog revLog st rep).runLog
          (fun x => pure (revIbePatchGrp g₂ a H0 tId tEp x)))).map
          (fun p => (p.1, extractPads a p.2 tr.padLog)) := by
  unfold revIbeTrackPhase1 revIbePhase1Loop
  simp only [ProbOracleComp.runLog, runState_bind, StateT.run_bind, ProbComp.eval_bind,
    PMF.map_bind]
  rw [eval_bind_padLog_trackOracle mode g₂ a H0 tId tEp _ tr _ (fun act pad =>
    match act with
    | .guess b => PMF.pure (.halt b, pad)
    | .challenge id ep req st' =>
      if id ∈ skLog ∧ ((id, ep) ∈ kuLog ∨ revIbeIsRevoked revLog id ep = false) then
        PMF.pure (.halt false, pad)
      else PMF.pure (.challenged id ep req st' skLog kuLog revLog, pad)
    | _ => PMF.pure (.halt false, pad)) (fun act _ => by
      cases act with
      | challenge _ _ _ _ =>
        dsimp only
        split_ifs <;> simp [PMF.map]
      | _ => simp [PMF.map])]
  refine congrArg (PMF.bind _) (funext fun p => ?_)
  cases p.1 with
  | challenge _ _ _ _ =>
    dsimp only
    split_ifs <;> simp [runState_pure, StateT.run_pure, PMF.map]
  | _ => simp [runState_pure, StateT.run_pure, PMF.map]

omit [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem eval_map_padLog_trackPhase1 (mode : Bool) (g₂ : G₂) (g₁ : G₁) (msk : F) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ∀ (rem : ℕ) (skLog : List Id) (kuLog revLog : List (Id × Epoch))
      (st : Option State) (rep : RevIbeReply G₁ G₂ mLen) (tr : RevIbeTrackState Id Epoch G₁ Gₜ),
      (ProbComp.eval (revIbeTrackPhase1 mode g₂ (msk • g₁) (msk • g₂) a H0 tId tEp B
            rem skLog kuLog revLog st rep tr)).map (fun p => (p.1, p.2.padLog)) =
        (ProbComp.eval ((revIbePhase1Loop g₁ msk a B rem skLog kuLog revLog st rep).runLog
            (fun x => pure (revIbePatchGrp g₂ a H0 tId tEp x)))).map
            (fun p => (p.1, extractPads a p.2 tr.padLog))
  | 0, skLog, kuLog, revLog, st, rep, tr =>
    eval_map_padLog_trackPhase1_zero mode g₂ g₁ msk a H0 tId tEp B skLog kuLog revLog st rep tr
  | rem' + 1, skLog, kuLog, revLog, st, rep, tr => by
    have ih := eval_map_padLog_trackPhase1 mode g₂ g₁ msk a H0 tId tEp B rem'
    unfold revIbeTrackPhase1 revIbePhase1Loop
    simp only [ProbOracleComp.runLog, runState_bind, StateT.run_bind, ProbComp.eval_bind,
      PMF.map_bind]
    rw [eval_bind_padLog_trackOracle mode g₂ a H0 tId tEp _ tr _
      (phase1LogStep g₂ g₁ msk a H0 tId tEp B rem' skLog kuLog revLog) (fun act u => by
      cases act with
      | guess _ => simp [phase1LogStep, PMF.map]
      | challenge _ _ _ _ =>
        dsimp only [phase1LogStep]
        split_ifs <;> simp [PMF.map]
      | extract id _ =>
        dsimp only [phase1LogStep]
        rw [ih, show (if mode then { u with seen := .inl id :: u.seen } else u).padLog =
          u.padLog by cases mode <;> rfl]
      | keyUpdate id ep _ =>
        dsimp only [phase1LogStep]
        split_ifs <;> exact ih _ _ _ _ _ _
      | revoke _ _ _ => exact ih _ _ _ _ _ _)]
    refine congrArg (PMF.bind _) (funext fun p => ?_)
    cases p.1 with
    | guess _ => simp [phase1LogStep, runState_pure, StateT.run_pure, PMF.map]
    | challenge _ _ _ _ =>
      dsimp only [phase1LogStep]
      split_ifs <;> simp [runState_pure, StateT.run_pure, PMF.map]
    | extract id _ =>
      dsimp only [phase1LogStep]
      rw [map_extractPads_runLog_query_nonpad g₂ a H0 tId tEp (a, .idHash id)
        (fun _ _ _ _ h => by cases h) _ Prod.mk, patchGrp_idHash_smul]
    | keyUpdate id ep _ =>
      dsimp only [phase1LogStep]
      split_ifs
      · exact (map_extractPads_runLog_append g₂ a H0 tId tEp _ Prod.mk p.2 tr.padLog).symm
      · rw [map_extractPads_runLog_query_nonpad g₂ a H0 tId tEp (a, .epHash id ep)
          (fun _ _ _ _ h => by cases h) _ Prod.mk, patchGrp_epHash_smul]
    | revoke _ _ _ =>
      exact (map_extractPads_runLog_append g₂ a H0 tId tEp _ Prod.mk p.2 tr.padLog).symm

private noncomputable def phase2LogStep (g₂ : G₂) (g₁ : G₁) (msk : F) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (chalId : Id) (chalEp : Epoch)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen)
    (rem' : ℕ) (skLog : List Id) (kuLog revLog : List (Id × Epoch))
    (act : RevIbeAction Id Epoch State Req) (pad : List (Id × Epoch × G₁ × Gₜ)) :
    PMF (List (Id × Epoch × G₁ × Gₜ)) :=
  match act with
  | .guess _ | .challenge _ _ _ _ => PMF.pure pad
  | .extract id st' =>
    if id = chalId ∧ ((chalId, chalEp) ∈ kuLog ∨ revIbeIsRevoked revLog chalId chalEp = false) then
      (ProbComp.eval ((revIbePhase2Loop g₁ msk a chalId chalEp B rem' skLog kuLog revLog
        (some st') (.extracted none)).runLog
        (fun x => pure (revIbePatchGrp g₂ a H0 tId tEp x)))).map (fun z => extractPads a z.2 pad)
    else
      (ProbComp.eval ((revIbePhase2Loop g₁ msk a chalId chalEp B rem' (id :: skLog) kuLog revLog
        (some st') (.extracted (some (tId id • msk • g₂)))).runLog
        (fun x => pure (revIbePatchGrp g₂ a H0 tId tEp x)))).map (fun z => extractPads a z.2 pad)
  | .keyUpdate id ep st' =>
    if revIbeIsRevoked revLog id ep ∨ (id = chalId ∧ ep = chalEp ∧ chalId ∈ skLog) then
      (ProbComp.eval ((revIbePhase2Loop g₁ msk a chalId chalEp B rem' skLog kuLog revLog
        (some st') (.keyUpdated none)).runLog
        (fun x => pure (revIbePatchGrp g₂ a H0 tId tEp x)))).map (fun z => extractPads a z.2 pad)
    else
      (ProbComp.eval ((revIbePhase2Loop g₁ msk a chalId chalEp B rem' skLog ((id, ep) :: kuLog)
        revLog (some st') (.keyUpdated (some (tEp (id, ep) • msk • g₂)))).runLog
        (fun x => pure (revIbePatchGrp g₂ a H0 tId tEp x)))).map (fun z => extractPads a z.2 pad)
  | .revoke id ep st' =>
    (ProbComp.eval ((revIbePhase2Loop g₁ msk a chalId chalEp B rem' skLog kuLog
      ((id, ep) :: revLog) (some st') .revoked).runLog
      (fun x => pure (revIbePatchGrp g₂ a H0 tId tEp x)))).map (fun z => extractPads a z.2 pad)

omit [AddCommGroup Gₜ] [Module F Gₜ] in
/-- Phase 2 pad-log equivalence between `revIbeTrackPhase2` and `revIbePhase2Loop.runLog`. -/
public theorem eval_map_padLog_trackPhase2 (mode : Bool) (g₂ : G₂) (g₁ : G₁) (msk : F) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (chalId : Id) (chalEp : Epoch)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ∀ (rem : ℕ) (skLog : List Id) (kuLog revLog : List (Id × Epoch))
      (st : Option State) (rep : RevIbeReply G₁ G₂ mLen) (tr : RevIbeTrackState Id Epoch G₁ Gₜ),
      (ProbComp.eval (revIbeTrackPhase2 mode g₂ (msk • g₁) (msk • g₂) a H0 tId tEp chalId chalEp B
            rem skLog kuLog revLog st rep tr)).map (fun (_, _, tr') => tr'.padLog) =
        (ProbComp.eval ((revIbePhase2Loop g₁ msk a chalId chalEp B rem skLog kuLog revLog st
            rep).runLog (fun x => pure (revIbePatchGrp g₂ a H0 tId tEp x)))).map
            (fun p => extractPads a p.2 tr.padLog) := by
  intro rem
  induction rem with
  | zero =>
    intro skLog kuLog revLog st rep tr
    unfold revIbeTrackPhase2 revIbePhase2Loop
    simp only [ProbOracleComp.runLog, runState_bind, StateT.run_bind, ProbComp.eval_bind,
      PMF.map_bind]
    rw [eval_bind_padLog_trackOracle mode g₂ a H0 tId tEp _ tr _ (fun _ pad => PMF.pure pad)
      (fun act _ => by cases act <;> simp [PMF.map])]
    exact congrArg (PMF.bind _) (funext fun p => by
      cases p.1 <;> simp [runState_pure, StateT.run_pure, PMF.map])
  | succ rem' ih =>
    intro skLog kuLog revLog st rep tr
    unfold revIbeTrackPhase2 revIbePhase2Loop
    simp only [ProbOracleComp.runLog, runState_bind, StateT.run_bind, ProbComp.eval_bind,
      PMF.map_bind]
    rw [eval_bind_padLog_trackOracle mode g₂ a H0 tId tEp _ tr _
      (phase2LogStep g₂ g₁ msk a H0 tId tEp chalId chalEp B rem' skLog kuLog revLog)
      (fun act u => by
      cases act with
      | guess _ | challenge _ _ _ _ => simp [phase2LogStep, PMF.map]
      | extract id _ =>
        dsimp only [phase2LogStep]
        split_ifs <;> exact ih _ _ _ _ _ _
      | keyUpdate id ep _ =>
        dsimp only [phase2LogStep]
        split_ifs <;> exact ih _ _ _ _ _ _
      | revoke _ _ _ => exact ih _ _ _ _ _ _)]
    refine congrArg (PMF.bind _) (funext fun p => ?_)
    cases p.1 with
    | guess _ | challenge _ _ _ _ => simp [phase2LogStep, runState_pure, StateT.run_pure, PMF.map]
    | extract id _ =>
      dsimp only [phase2LogStep]
      split_ifs
      · exact (map_extractPads_runLog_append g₂ a H0 tId tEp _ (fun _ s => s) p.2 tr.padLog).symm
      · rw [map_extractPads_runLog_query_nonpad g₂ a H0 tId tEp (a, .idHash id)
          (fun _ _ _ _ h => by cases h) _ (fun _ s => s), patchGrp_idHash_smul]
    | keyUpdate id ep _ =>
      dsimp only [phase2LogStep]
      split_ifs
      · exact (map_extractPads_runLog_append g₂ a H0 tId tEp _ (fun _ s => s) p.2 tr.padLog).symm
      · rw [map_extractPads_runLog_query_nonpad g₂ a H0 tId tEp (a, .epHash id ep)
          (fun _ _ _ _ h => by cases h) _ (fun _ s => s), patchGrp_epHash_smul]
    | revoke _ _ _ =>
      exact (map_extractPads_runLog_append g₂ a H0 tId tEp _ (fun _ s => s) p.2 tr.padLog).symm

/-- On any patched oracle `H = revIbePatchGrp g2 a H0 tId tEp`, `revIbeIdealHitBody` accepts with
the exact same probability that `revIbeTrackExec` reaches a challenge `(id, ep)` whose target
`(id, ep, r * g1, shared)` is recorded in `tr2.padLog`. -/
public theorem eval_revIbeIdealHitBody_eq_track [DecidableEq G₁] [DecidableEq Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (mode : Bool) (g₁ : G₁) (g₂ : G₂)
    (q₁ q₂ : ℕ) (msk r : F) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ProbComp.eval (revIbeIdealHitBody pair g₁ q₁ q₂ msk r a B
        (revIbePatchGrp g₂ a H0 tId tEp)) true =
      ProbComp.eval (do
        match ← revIbeTrackExec mode g₂ (msk • g₁) (msk • g₂) (r • g₁) a H0 tId tEp q₁ q₂ B with
        | none => return false
        | some (id, ep, _, _, tr₂) =>
          let shared := r • pair (msk • g₁) (tId id • g₂ + tEp (id, ep) • g₂)
          return decide ((id, ep, r • g₁, shared) ∈ tr₂.padLog)) true := by
  symm
  refine congrArg (fun μ : PMF Bool => μ true) ?_
  unfold revIbeTrackExec revIbeIdealHitBody
  simp only [ProbComp.eval_bind, PMF.bind_bind]
  have h1 := eval_map_padLog_trackPhase1 mode g₂ g₁ msk a H0 tId tEp B q₁ [] [] [] none .init
    ⟨[], [], []⟩
  trans (((ProbComp.eval (revIbeTrackPhase1 mode g₂ (msk • g₁) (msk • g₂) a H0 tId tEp B
      q₁ [] [] [] none .init ⟨[], [], []⟩)).map fun p => (p.1, p.2.padLog)).bind
      fun (z : RevIbePhase1Out Id Epoch State Req × List (Id × Epoch × G₁ × Gₜ)) =>
      match z with
      | (.halt _, _) => PMF.pure false
      | (.challenged id ep _ st' skLog kuLog revLog, pad₁) =>
        (PMF.uniformOfFintype (BitString mLen)).bind fun uPad =>
          ((ProbComp.eval ((revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
            (.challenged ⟨r • g₁, uPad⟩)).runLog
            (fun x => pure (revIbePatchGrp g₂ a H0 tId tEp x)))).map
            fun p => extractPads a p.2 pad₁).bind fun pad₂ =>
              PMF.pure (decide ((id, ep, r • g₁,
                r • pair (msk • g₁) (tId id • g₂ + tEp (id, ep) • g₂)) ∈ pad₂)))
  · rw [PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun ⟨out₁, tr₁⟩ => ?_)
    dsimp only [Function.comp_apply]
    cases out₁ with
    | halt _ => simp [ProbComp.eval_pure]
    | challenged id ep _ st' skLog kuLog revLog =>
      simp only [ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun uPad => ?_)
      rw [← eval_map_padLog_trackPhase2 mode g₂ g₁ msk a H0 tId tEp id ep B q₂ skLog kuLog revLog
        (some st') (.challenged ⟨r • g₁, uPad⟩) tr₁, PMF.bind_map]
      simp [ProbComp.eval_pure, Function.comp_def]
  · rw [h1, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun ⟨out₁, log₁⟩ => ?_)
    dsimp only [Function.comp_apply]
    cases out₁ with
    | halt _ => simp [ProbComp.eval_pure]
    | challenged id ep _ st' skLog kuLog revLog =>
      simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
      refine congrArg (PMF.bind _) (funext fun uPad => ?_)
      rw [PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun w => ?_)
      dsimp only [Function.comp_apply]
      rw [← extractPads_append]
      simp only [ProbComp.eval_pure]
      congr 1
      have hcoord : revIbeTargetCoord pair g₁ msk r a (revIbePatchGrp g₂ a H0 tId tEp) id ep =
          (a, .padHash id ep (r • g₁)
            (r • pair (msk • g₁) (tId id • g₂ + tEp (id, ep) • g₂))) := by
        simp [revIbeTargetCoord, revIbePatchGrp, revIbePatchGrpRaw]
      rw [hcoord, Bool.eq_iff_iff]
      simpa [decide_eq_true_eq] using
        mem_extractPads_iff a (log₁ ++ w.2) [] id ep (r • g₁)
          (r • pair (msk • g₁) (tId id • g₂ + tEp (id, ep) • g₂))

/-! ### Mode Independence of `(id, ep, skLog2, kuLog2, padLog)` -/

private noncomputable def trackPhase2Cont (m : Bool) (g₂ : G₂) (pk₁ : G₁) (pk₂ : G₂) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (chalId : Id) (chalEp : Epoch)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen)
    (rem' : ℕ) (skLog : List Id) (kuLog revLog : List (Id × Epoch))
    (act : RevIbeAction Id Epoch State Req) (u : RevIbeTrackState Id Epoch G₁ Gₜ) :
    ProbComp (List Id × List (Id × Epoch) × RevIbeTrackState Id Epoch G₁ Gₜ) :=
  match act with
  | .guess _ | .challenge _ _ _ _ => pure (skLog, kuLog, u)
  | .extract id st' =>
    if id = chalId ∧ ((chalId, chalEp) ∈ kuLog ∨ revIbeIsRevoked revLog chalId chalEp = false) then
      revIbeTrackPhase2 m g₂ pk₁ pk₂ a H0 tId tEp chalId chalEp B
        rem' skLog kuLog revLog (some st') (.extracted none) u
    else
      revIbeTrackPhase2 m g₂ pk₁ pk₂ a H0 tId tEp chalId chalEp B
        rem' (id :: skLog) kuLog revLog (some st') (.extracted (some (tId id • pk₂)))
        (if m then { u with seen := .inl id :: u.seen } else u)
  | .keyUpdate id ep st' =>
    if revIbeIsRevoked revLog id ep ∨ (id = chalId ∧ ep = chalEp ∧ chalId ∈ skLog) then
      revIbeTrackPhase2 m g₂ pk₁ pk₂ a H0 tId tEp chalId chalEp B
        rem' skLog kuLog revLog (some st') (.keyUpdated none) u
    else
      revIbeTrackPhase2 m g₂ pk₁ pk₂ a H0 tId tEp chalId chalEp B
        rem' skLog ((id, ep) :: kuLog) revLog (some st')
        (.keyUpdated (some (tEp (id, ep) • pk₂)))
        (if !m then { u with seen := .inr (id, ep) :: u.seen } else u)
  | .revoke id ep st' =>
    revIbeTrackPhase2 m g₂ pk₁ pk₂ a H0 tId tEp chalId chalEp B
      rem' skLog kuLog ((id, ep) :: revLog) (some st') .revoked u

omit [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
/-- Phase-2 tracker pad-log and key-log marginals are independent of planting `mode`. -/
public theorem eval_map_padLog_trackPhase2_mode_indep (g₂ : G₂)
    (pk₁ : G₁) (pk₂ : G₂) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (chalId : Id) (chalEp : Epoch)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ∀ (rem : ℕ) (mode : Bool) (skLog : List Id) (kuLog revLog : List (Id × Epoch))
      (st : Option State) (rep : RevIbeReply G₁ G₂ mLen)
      (tr₁ tr₂ : RevIbeTrackState Id Epoch G₁ Gₜ),
      tr₁.padLog = tr₂.padLog →
      (ProbComp.eval (revIbeTrackPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp chalId chalEp B
            rem skLog kuLog revLog st rep tr₁)).map (fun (sk, ku, tr) => (sk, ku, tr.padLog)) =
        (ProbComp.eval (revIbeTrackPhase2 false g₂ pk₁ pk₂ a H0 tId tEp chalId chalEp B
            rem skLog kuLog revLog st rep tr₂)).map (fun (sk, ku, tr) => (sk, ku, tr.padLog)) := by
  intro rem
  induction rem with
  | zero =>
    intro mode skLog kuLog revLog st rep tr₁ tr₂ hpad
    unfold revIbeTrackPhase2
    simp only [ProbComp.eval_bind, PMF.map_bind]
    rw [eval_bind_padLog_trackOracle mode g₂ a H0 tId tEp _ tr₁ _
        (fun _ pad => PMF.pure (skLog, kuLog, pad)) (fun act _ => by cases act <;> simp [PMF.map]),
      eval_bind_padLog_trackOracle false g₂ a H0 tId tEp _ tr₂ _
        (fun _ pad => PMF.pure (skLog, kuLog, pad)) (fun act _ => by cases act <;> simp [PMF.map]),
      hpad]
  | succ rem' ih =>
    intro mode skLog kuLog revLog st rep tr₁ tr₂ hpad
    unfold revIbeTrackPhase2
    simp only [ProbComp.eval_bind, PMF.map_bind]
    let gStep (act : RevIbeAction Id Epoch State Req) (pad : List (Id × Epoch × G₁ × Gₜ)) :=
      (ProbComp.eval (trackPhase2Cont false g₂ pk₁ pk₂ a H0 tId tEp chalId chalEp B rem'
        skLog kuLog revLog act ⟨[], [], pad⟩)).map fun (sk, ku, tr) => (sk, ku, tr.padLog)
    have hmatch (m : Bool) (act : RevIbeAction Id Epoch State Req)
        (u : RevIbeTrackState Id Epoch G₁ Gₜ) :
        (ProbComp.eval (trackPhase2Cont m g₂ pk₁ pk₂ a H0 tId tEp chalId chalEp B rem'
          skLog kuLog revLog act u)).map (fun (sk, ku, tr) => (sk, ku, tr.padLog)) =
          gStep act u.padLog := by
      cases act with
      | guess _ | challenge _ _ _ _ => simp [gStep, trackPhase2Cont, PMF.map]
      | extract id st' =>
        dsimp only [gStep, trackPhase2Cont]
        by_cases hforb :
            id = chalId ∧ ((chalId, chalEp) ∈ kuLog ∨ revIbeIsRevoked revLog chalId chalEp = false)
        · rw [ite_eq_left hforb, ite_eq_left hforb]
          exact ih m _ _ _ _ _ u ⟨[], [], u.padLog⟩ rfl
        · rw [ite_eq_right hforb, ite_eq_right hforb]
          exact ih m _ _ _ _ _ _ _ (by cases m <;> rfl)
      | keyUpdate id ep st' =>
        dsimp only [gStep, trackPhase2Cont]
        by_cases hforb :
            revIbeIsRevoked revLog id ep ∨ (id = chalId ∧ ep = chalEp ∧ chalId ∈ skLog)
        · rw [ite_eq_left hforb, ite_eq_left hforb]
          exact ih m _ _ _ _ _ u ⟨[], [], u.padLog⟩ rfl
        · rw [ite_eq_right hforb, ite_eq_right hforb]
          exact ih m _ _ _ _ _ _ _ (by cases m <;> rfl)
      | revoke _ _ _ => exact ih m _ _ _ _ _ u ⟨[], [], u.padLog⟩ rfl
    rw [eval_bind_padLog_trackOracle mode g₂ a H0 tId tEp _ tr₁ _ gStep (hmatch mode),
      eval_bind_padLog_trackOracle false g₂ a H0 tId tEp _ tr₂ _ gStep (hmatch false), hpad]

omit [AddCommGroup Gₜ] [Module F Gₜ] in
/-- Forgetting `tr2.seen` and `tr2.roOrder` from `revIbeTrackExec` yields the same distribution
for `mode = true` and `mode = false`. -/
public theorem eval_trackExec_forget_ro_eq (g₁ : G₁) (g₂ : G₂) (msk r : F) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (q₁ q₂ : ℕ)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    (ProbComp.eval (revIbeTrackExec true g₂ (msk • g₁) (msk • g₂) (r • g₁) a H0 tId tEp q₁ q₂
        B)).map (Option.map fun (id, ep, sk, ku, tr) => (id, ep, sk, ku, tr.padLog)) =
      (ProbComp.eval (revIbeTrackExec false g₂ (msk • g₁) (msk • g₂) (r • g₁) a H0 tId tEp q₁ q₂
        B)).map (Option.map fun (id, ep, sk, ku, tr) => (id, ep, sk, ku, tr.padLog)) := by
  have hph1 : (ProbComp.eval (revIbeTrackPhase1 true g₂ (msk • g₁) (msk • g₂) a H0 tId tEp B
        q₁ [] [] [] none .init ⟨[], [], []⟩)).map (fun p => (p.1, p.2.padLog)) =
      (ProbComp.eval (revIbeTrackPhase1 false g₂ (msk • g₁) (msk • g₂) a H0 tId tEp B
        q₁ [] [] [] none .init ⟨[], [], []⟩)).map (fun p => (p.1, p.2.padLog)) := by
    rw [eval_map_padLog_trackPhase1 true g₂ g₁ msk, eval_map_padLog_trackPhase1 false g₂ g₁ msk]
  let cont (z : RevIbePhase1Out Id Epoch State Req × List (Id × Epoch × G₁ × Gₜ)) :
      PMF (Option (Id × Epoch × List Id × List (Id × Epoch) × List (Id × Epoch × G₁ × Gₜ))) :=
    match z.1 with
    | .halt _ => PMF.pure none
    | .challenged id ep _ st' skLog kuLog revLog =>
      (PMF.uniformOfFintype (BitString mLen)).bind fun uPad =>
        ((ProbComp.eval (revIbeTrackPhase2 false g₂ (msk • g₁) (msk • g₂) a H0 tId tEp id ep B
          q₂ skLog kuLog revLog (some st') (.challenged ⟨r • g₁, uPad⟩) ⟨[], [], z.2⟩)).map
          fun (sk, ku, tr) => (sk, ku, tr.padLog)).map fun (sk, ku, pad) =>
            some (id, ep, sk, ku, pad)
  have hside (m : Bool) :
      (ProbComp.eval (revIbeTrackExec m g₂ (msk • g₁) (msk • g₂) (r • g₁) a H0 tId tEp q₁ q₂ B)).map
        (Option.map fun ((id, ep, sk, ku, tr) : Id × Epoch × List Id × List (Id × Epoch) ×
          RevIbeTrackState Id Epoch G₁ Gₜ) => (id, ep, sk, ku, tr.padLog)) =
      ((ProbComp.eval (revIbeTrackPhase1 m g₂ (msk • g₁) (msk • g₂) a H0 tId tEp B
          q₁ [] [] [] none .init ⟨[], [], []⟩)).map fun p => (p.1, p.2.padLog)).bind cont := by
    unfold revIbeTrackExec
    simp only [ProbComp.eval_bind, PMF.map_bind]
    rw [PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun ⟨out₁, tr₁⟩ => ?_)
    dsimp only [Function.comp_apply]
    cases out₁ with
    | halt _ => simp [cont, ProbComp.eval_pure, PMF.map]
    | challenged id ep _ st' skLog kuLog revLog =>
      simp only [cont, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun uPad => ?_)
      rw [← eval_map_padLog_trackPhase2_mode_indep g₂ (msk • g₁) (msk • g₂) a H0 tId tEp id ep B
        q₂ m skLog kuLog revLog (some st') (.challenged ⟨r • g₁, uPad⟩) tr₁ ⟨[], [], tr₁.padLog⟩
        rfl, PMF.map_comp]
      simp [PMF.map, Function.comp_def]
  exact (hside true).trans ((congrArg (PMF.bind · cont) hph1).trans (hside false).symm)

end Cslib.Crypto.AIROM.SaltedRevocableIBE.Internal
