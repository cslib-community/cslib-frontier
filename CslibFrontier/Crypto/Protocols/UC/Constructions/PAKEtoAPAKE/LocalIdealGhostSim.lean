/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostBase
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostInv
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# Hop 2 (Part B3a): `G₂`-to-`G₁` Step Commutation (Per-Operation Lemmas)

Establishes the per-operation deferred-sampling commutation lemmas between `ghostStep` and
`midStep false` for `ghostEvalRO`, party inputs (`storePwdFile` on a fresh salt, `serverSession`,
`clientSession`), `deliverSalt`, `deliverServerConfirm`, and `deliverClientConfirm`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g2Relate_comm_evalRO`: exact commutation for `ghostEvalRO`
  vs. `midEvalAdvRO false`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g2Relate_comm_storePwdFile_fresh`: exact single-salt
  commutation for `storePwdFile` when the sampled salt avoids `g.allROSalts`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g2Relate_comm_serverSession`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g2Relate_comm_clientSession`: exact commutation for
  `serverSession` and `clientSession`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g2Relate_comm_deliverSalt`: exact commutation for
  `deliverSalt`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g2Relate_comm_deliverServerConfirm`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g2Relate_comm_deliverClientConfirm`: exact commutation
  for server and client confirmation delivery.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE

/-! ### 1. Shared `buildMidState` preservation helpers -/

private theorem ghost_pendingRO_roMove (g : GhostState) (hq : PAKEtoAPAKEHashQuery) :
    (g.honestKeys.filter (· != hq)).filter (fun q => (Function.update g.fixedRO hq none q).isNone) =
      g.pendingRO.filter (· != hq) := by
  dsimp only [GhostState.pendingRO]
  induction g.honestKeys with
  | nil => rfl
  | cons hd tl ih =>
    by_cases heq : hd = hq
    · subst heq
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp [ih]
    · simp only [List.filter_cons, bne_iff_ne.mpr heq, ↓reduceIte, Function.update_of_ne heq]
      split_ifs <;> simp [bne_iff_ne.mpr heq, ih]

private theorem buildMidState_roLookup_none_of_notMem {outLen : ℕ → ℕ} {κ : ℕ}
    {C : Finset (Fin 2)} {g : GhostState} (hinv : GhostInv C g)
    {hq : PAKEtoAPAKEHashQuery} (ha : g.e.roCache.lookup hq = none) (hk : hq ∉ g.honestKeys)
    {roFn : PAKEtoAPAKEHashQuery → Option (List Bool)}
    (hro : roFn ∈ (samplePendingRO outLen κ g.pendingRO).support)
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) :
    (buildMidState C g roFn extras).roLookup hq = none := by
  cases hlk : (buildMidState C g roFn extras).roLookup hq with
  | none => rfl
  | some _ =>
    rcases (buildMidState_roLookup_isSome_iff outLen κ C g hinv roFn hro extras hq).mp
        (by simp [hlk]) with hl | hr
    · simp [ha] at hl
    · exact absurd hr hk

private theorem buildMidState_roMove_eq (C : Finset (Fin 2)) (g : GhostState)
    (hinv : GhostInv C g) (hq : PAKEtoAPAKEHashQuery) (v : List Bool)
    (ha : g.e.roCache.lookup hq = none) (hqK : hq ∈ g.honestKeys)
    (roFn roFn' : PAKEtoAPAKEHashQuery → Option (List Bool))
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (hval : (g.fixedRO hq).or (roFn hq) = some v)
    (hro'_hq : roFn' hq = none) (hro'_ne : ∀ q, q ≠ hq → roFn' q = roFn q)
    (rc' bh' : Bool) :
    buildMidState C
      { g with
        e := { g.e with roCache := (hq, v) :: g.e.roCache }
        fixedRO := Function.update g.fixedRO hq none
        honestKeys := g.honestKeys.filter (· != hq)
        eagerROColl := rc', eagerBlindHit := bh' } roFn' extras =
      { buildMidState C g roFn extras with
        advRO := (hq, v) :: (buildMidState C g roFn extras).advRO
        honestRO := Function.update (buildMidState C g roFn extras).honestRO hq none
        honestROKeys := (buildMidState C g roFn extras).honestROKeys.filter (· != hq) } := by
  have hhon_eq : (fun q => (Function.update g.fixedRO hq none q).or (roFn' q)) =
      Function.update (fun q => (g.fixedRO q).or (roFn q)) hq none := by
    ext q
    by_cases hqk : q = hq
    · subst hqk
      simp [hro'_hq]
    · simp [Function.update_of_ne hqk, hro'_ne q hqk]
  have hroLk_eq : ∀ q, (((hq, v) :: g.e.roCache).lookup q).or
      ((Function.update g.fixedRO hq none q).or (roFn' q)) =
      (g.e.roCache.lookup q).or ((g.fixedRO q).or (roFn q)) := fun q => by
    by_cases hqk : q = hq
    · subst hqk
      simp [ha, hval]
    · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hqk, Function.update_of_ne hqk, hro'_ne q hqk]
  have hperm := ghost_roOutputs_move_perm g hinv.nodupHonest
    (fun q => (g.fixedRO q).or (roFn q)) hq v hqK hval
  apply midState_eq_of_fields
  · funext u
    dsimp only [buildMidState]
    cases g.e.files u with
    | none => rfl
    | some x =>
      rcases x with ⟨pw', sf'⟩
      by_cases h0 : (0 : Fin 2) ∈ C <;> simp [h0, hroLk_eq]
  · rfl
  · exact hhon_eq
  · rfl
  · funext sid
    dsimp only [buildMidState]
    cases g.e.simServers sid with
    | none => rfl
    | some sv =>
      simp only [Option.map_some]
      cases g.e.files sv.uid with
      | none => rfl
      | some x =>
        rcases x with ⟨pw', sf'⟩
        by_cases h0 : (0 : Fin 2) ∈ C <;> simp [h0, hroLk_eq] <;> rfl
  · funext sid
    dsimp only [buildMidState]
    cases g.e.fSessions (PAKESessionKey.mk 1 sid) with
    | none => rfl
    | some _ =>
      cases g.e.simClients sid with
      | none => rfl
      | some _ =>
        simp only [Option.map_some, hroLk_eq]
        rfl
  · rfl
  · dsimp only [buildMidState]
    simp only [List.map_cons, hhon_eq, hroLk_eq, decide_eq_decide.mpr hperm.nodup_iff]
    rfl

private theorem buildMidState_bad_of_bundles_eq {C : Finset (Fin 2)} {g g' : GhostState}
    (hinv : GhostInv C g) (hinv' : GhostInv C g')
    {roFn : PAKEtoAPAKEHashQuery → Option (List Bool)}
    {extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle}
    (hro : g'.e.roCache = g.e.roCache) (hfx : g'.fixedRO = g.fixedRO)
    (hhk : g'.honestKeys = g.honestKeys) (hsb : g'.saltBad = g.saltBad)
    (hbg : g'.blindGuesses = g.blindGuesses) (hts : g'.blindTagS = g.blindTagS)
    (htc : g'.blindTagC = g.blindTagC)
    (hsvr_b : ∀ sid, ((buildMidState C g' roFn extras).servers sid).bind MidServerRec.pakeBundle =
      ((buildMidState C g roFn extras).servers sid).bind MidServerRec.pakeBundle)
    (hcl_b : ∀ sid, ((buildMidState C g' roFn extras).clients sid).bind MidClientRec.pakeBundle =
      ((buildMidState C g roFn extras).clients sid).bind MidClientRec.pakeBundle) :
    (buildMidState C g' roFn extras).bad = (buildMidState C g roFn extras).bad := by
  rw [buildMidState_bad_eq C g' hinv' roFn extras, buildMidState_bad_eq C g hinv roFn extras]
  have hall : (buildMidState C g' roFn extras).allROOutputs =
      (buildMidState C g roFn extras).allROOutputs := by
    simp [buildMidState, MidState.allROOutputs, hro, hfx, hhk]
  have hlk : ∀ q, (buildMidState C g' roFn extras).roLookup q =
      (buildMidState C g roFn extras).roLookup q := fun q => by
    simp [buildMidState, MidState.roLookup, hro, hfx]
  simp only [hsb, hall, hbg, hlk, hts, htc, hsvr_b, hcl_b]

private theorem buildMidState_file_eq_of_roLk_ne {C : Finset (Fin 2)} {g g' : GhostState}
    (hinv : GhostInv C g) {roFn roFn' : PAKEtoAPAKEHashQuery → Option (List Bool)}
    {extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle} {u : APAKEUserId}
    (hf_eq : g'.e.files u = g.e.files u)
    (hroLk_ne : ∀ q, ((g.e.roCache.lookup q).isSome ∨ q ∈ g.honestKeys) →
      (buildMidState C g' roFn' extras).roLookup q = (buildMidState C g roFn extras).roLookup q) :
    (buildMidState C g' roFn' extras).files u = (buildMidState C g roFn extras).files u := by
  dsimp only [buildMidState]
  rw [hf_eq]
  cases hf : g.e.files u with
  | none => rfl
  | some x =>
    rcases x with ⟨pw', sf'⟩
    have hlk := hroLk_ne _ (hinv.fileRO u pw' sf' hf)
    dsimp only [buildMidState, MidState.roLookup] at hlk
    simp only [Option.map_some, hlk]

private theorem buildMidState_client_eq_of_roLk_ne {C : Finset (Fin 2)} {g g' : GhostState}
    (hinv : GhostInv C g) {roFn roFn' : PAKEtoAPAKEHashQuery → Option (List Bool)}
    {extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle} {sid : PAKESessionId}
    (hfs1 : g'.e.fSessions (PAKESessionKey.mk 1 sid) = g.e.fSessions (PAKESessionKey.mk 1 sid))
    (hfs0 : g'.e.fSessions (PAKESessionKey.mk 0 sid) = g.e.fSessions (PAKESessionKey.mk 0 sid))
    (hsc : g'.e.simClients sid = g.e.simClients sid)
    (hss : g'.e.simServers sid = g.e.simServers sid)
    (hfm : g'.isFreshMatch C sid = g.isFreshMatch C sid)
    (hroLk_ne : ∀ q, ((g.e.roCache.lookup q).isSome ∨ q ∈ g.honestKeys) →
      (buildMidState C g' roFn' extras).roLookup q = (buildMidState C g roFn extras).roLookup q) :
    (buildMidState C g' roFn' extras).clients sid =
      (buildMidState C g roFn extras).clients sid := by
  dsimp only [buildMidState]
  rw [hfs1, hfs0, hsc, hss, hfm]
  cases hf1 : g.e.fSessions (PAKESessionKey.mk 1 sid) with
  | none => rfl
  | some _ =>
    cases hsc' : g.e.simClients sid with
    | none => rfl
    | some cl =>
      obtain ⟨_, ⟨_, _, hfs', huid', hpw', hmem', _⟩, _⟩ := hinv.simCl sid cl hsc'
      cases Option.some.inj (hf1.symm.trans hfs')
      have hlk := hroLk_ne _ hmem'
      dsimp only [buildMidState, MidState.roLookup] at hlk
      simp only [Option.map_some, huid', hpw', Option.getD_some, hlk]

private theorem buildMidState_server_eq_of_files_eq {C : Finset (Fin 2)} {g g' : GhostState}
    {roFn roFn' : PAKEtoAPAKEHashQuery → Option (List Bool)}
    {extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle} {sid : PAKESessionId}
    (hss : g'.e.simServers sid = g.e.simServers sid)
    (hfs0 : g'.e.fSessions (PAKESessionKey.mk 0 sid) = g.e.fSessions (PAKESessionKey.mk 0 sid))
    (hfs1 : g'.e.fSessions (PAKESessionKey.mk 1 sid) = g.e.fSessions (PAKESessionKey.mk 1 sid))
    (hfm : g'.isFreshMatch C sid = g.isFreshMatch C sid)
    (hcb : (g'.e.simClients sid).bind SimClientRec.pakeBundle =
      (g.e.simClients sid).bind SimClientRec.pakeBundle)
    (hfile : ∀ sv, g.e.simServers sid = some sv →
      (buildMidState C g' roFn' extras).files sv.uid =
        (buildMidState C g roFn extras).files sv.uid) :
    (buildMidState C g' roFn' extras).servers sid =
      (buildMidState C g roFn extras).servers sid := by
  dsimp only [buildMidState]
  rw [hss, hfs0, hfs1, hfm, hcb]
  cases hs : g.e.simServers sid with
  | none => rfl
  | some sv =>
    have hf := hfile sv hs
    dsimp only [buildMidState] at hf
    simp only [Option.map_some, hf]

private theorem buildMidState_eq_of_addRO_upd {C : Finset (Fin 2)} {g g' : GhostState}
    (hinv : GhostInv C g) (hinv' : GhostInv C g')
    {roFn roFn' : PAKEtoAPAKEHashQuery → Option (List Bool)}
    {extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle} {v : List Bool}
    {files' : APAKEUserId → Option (List Bool × SimFileRec)}
    {adv' : List (PAKEtoAPAKEHashQuery × List Bool)}
    {hon' : PAKEtoAPAKEHashQuery → Option (List Bool)}
    {hk' : List PAKEtoAPAKEHashQuery}
    {cl' : PAKESessionId → Option MidClientRec} {po' : List PAKESessionKey}
    (hsb : g'.saltBad = g.saltBad) (hbg : g'.blindGuesses = g.blindGuesses)
    (hts : g'.blindTagS = g.blindTagS) (htc : g'.blindTagC = g.blindTagC)
    (hfiles : (buildMidState C g' roFn' extras).files = files')
    (hadv : g'.e.roCache = adv')
    (hhon : (fun q => (g'.fixedRO q).or (roFn' q)) = hon')
    (hhk : g'.honestKeys = hk') (hpo : g'.e.pakeOrder = po')
    (hss : ∀ sid, g'.e.simServers sid = g.e.simServers sid)
    (hfs0 : ∀ sid,
      g'.e.fSessions (PAKESessionKey.mk 0 sid) = g.e.fSessions (PAKESessionKey.mk 0 sid))
    (hfs1 : ∀ sid,
      g'.e.fSessions (PAKESessionKey.mk 1 sid) = g.e.fSessions (PAKESessionKey.mk 1 sid))
    (hfm : ∀ sid, g'.isFreshMatch C sid = g.isFreshMatch C sid)
    (hcb : ∀ sid, (g'.e.simClients sid).bind SimClientRec.pakeBundle =
      (g.e.simClients sid).bind SimClientRec.pakeBundle)
    (hfile_sv : ∀ sid sv, g.e.simServers sid = some sv →
      files' sv.uid = (buildMidState C g roFn extras).files sv.uid)
    (hcl : (buildMidState C g' roFn' extras).clients = cl')
    (hcl_b : ∀ sid, (cl' sid).bind MidClientRec.pakeBundle =
      ((buildMidState C g roFn extras).clients sid).bind MidClientRec.pakeBundle)
    (hroLk_ne : ∀ q, ((g.e.roCache.lookup q).isSome ∨ q ∈ g.honestKeys) →
      (buildMidState C g' roFn' extras).roLookup q = (buildMidState C g roFn extras).roLookup q)
    (hall_perm : List.Perm (buildMidState C g' roFn' extras).allROOutputs
      (v :: (buildMidState C g roFn extras).allROOutputs)) :
    buildMidState C g' roFn' extras =
      { buildMidState C g roFn extras with
        files := files', advRO := adv', honestRO := hon', honestROKeys := hk',
        clients := cl', pakeOrder := po',
        bad := (buildMidState C g roFn extras).bad ||
          decide (v ∈ (buildMidState C g roFn extras).allROOutputs) } := by
  have hsvr_eq : (buildMidState C g' roFn' extras).servers =
      (buildMidState C g roFn extras).servers := funext fun sid =>
    buildMidState_server_eq_of_files_eq (hss sid) (hfs0 sid) (hfs1 sid) (hfm sid) (hcb sid)
      fun sv h => by
        rw [hfiles]
        exact hfile_sv sid sv h
  have hbad_eq : (buildMidState C g' roFn' extras).bad =
      ((buildMidState C g roFn extras).bad ||
        decide (v ∈ (buildMidState C g roFn extras).allROOutputs)) := by
    rw [buildMidState_bad_eq C g' hinv' roFn' extras, buildMidState_bad_eq C g hinv roFn extras]
    have hbg_eq : (g.blindGuesses.any fun (q', rwG) =>
        (buildMidState C g' roFn' extras).roLookup q' == some rwG) =
        (g.blindGuesses.any fun (q', rwG) =>
          (buildMidState C g roFn extras).roLookup q' == some rwG) := by
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      exact ⟨fun ⟨⟨q', rwG⟩, hm, h⟩ =>
          ⟨⟨q', rwG⟩, hm, by
            dsimp only at h ⊢
            rwa [← hroLk_ne q' (hinv.blindGuessesInv q' rwG hm).2.1]⟩,
        fun ⟨⟨q', rwG⟩, hm, h⟩ =>
          ⟨⟨q', rwG⟩, hm, by
            dsimp only at h ⊢
            rwa [hroLk_ne q' (hinv.blindGuessesInv q' rwG hm).2.1]⟩⟩
    have hnd : (!decide (buildMidState C g' roFn' extras).allROOutputs.Nodup) =
        (!decide (buildMidState C g roFn extras).allROOutputs.Nodup ||
          decide (v ∈ (buildMidState C g roFn extras).allROOutputs)) := by
      by_cases h1 : (buildMidState C g roFn extras).allROOutputs.Nodup <;>
        by_cases h2 : v ∈ (buildMidState C g roFn extras).allROOutputs <;>
        simp [hall_perm.nodup_iff, List.nodup_cons, h1, h2]
    simp only [hsb, hbg, hts, htc, hsvr_eq, hcl, hcl_b, hbg_eq, hnd]
    grind
  exact midState_eq_of_fields hfiles hadv hhon hhk hsvr_eq hcl hpo hbad_eq

private theorem buildMidState_eq_of_addHonestRO {C : Finset (Fin 2)} {g g' : GhostState}
    (hinv : GhostInv C g) (hinv' : GhostInv C g')
    {hq : PAKEtoAPAKEHashQuery} {rwVal : List Bool}
    (ha : g.e.roCache.lookup hq = none) (hk : hq ∉ g.honestKeys)
    {roFn roFn' : PAKEtoAPAKEHashQuery → Option (List Bool)}
    {extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle}
    {files' : APAKEUserId → Option (List Bool × SimFileRec)}
    {cl' : PAKESessionId → Option MidClientRec} {po' : List PAKESessionKey}
    (hro : g'.e.roCache = g.e.roCache) (hhk : g'.honestKeys = hq :: g.honestKeys)
    (hsb : g'.saltBad = g.saltBad) (hbg : g'.blindGuesses = g.blindGuesses)
    (hts : g'.blindTagS = g.blindTagS) (htc : g'.blindTagC = g.blindTagC)
    (hhon : (fun q => (g'.fixedRO q).or (roFn' q)) =
      Function.update (fun q => (g.fixedRO q).or (roFn q)) hq (some rwVal))
    (hpo : g'.e.pakeOrder = po')
    (hss : ∀ sid, g'.e.simServers sid = g.e.simServers sid)
    (hfs0 : ∀ sid,
      g'.e.fSessions (PAKESessionKey.mk 0 sid) = g.e.fSessions (PAKESessionKey.mk 0 sid))
    (hfs1 : ∀ sid,
      g'.e.fSessions (PAKESessionKey.mk 1 sid) = g.e.fSessions (PAKESessionKey.mk 1 sid))
    (hfm : ∀ sid, g'.isFreshMatch C sid = g.isFreshMatch C sid)
    (hcb : ∀ sid, (g'.e.simClients sid).bind SimClientRec.pakeBundle =
      (g.e.simClients sid).bind SimClientRec.pakeBundle)
    (hfiles : (∀ q, ((g.e.roCache.lookup q).isSome ∨ q ∈ g.honestKeys) →
      (buildMidState C g' roFn' extras).roLookup q = (buildMidState C g roFn extras).roLookup q) →
      (buildMidState C g' roFn' extras).files = files')
    (hfile_sv : ∀ sid sv, g.e.simServers sid = some sv →
      files' sv.uid = (buildMidState C g roFn extras).files sv.uid)
    (hcl : (∀ q, ((g.e.roCache.lookup q).isSome ∨ q ∈ g.honestKeys) →
      (buildMidState C g' roFn' extras).roLookup q = (buildMidState C g roFn extras).roLookup q) →
      (buildMidState C g' roFn' extras).clients = cl')
    (hcl_b : ∀ sid, (cl' sid).bind MidClientRec.pakeBundle =
      ((buildMidState C g roFn extras).clients sid).bind MidClientRec.pakeBundle) :
    buildMidState C g' roFn' extras =
      { buildMidState C g roFn extras with
        files := files'
        honestRO := Function.update (buildMidState C g roFn extras).honestRO hq (some rwVal)
        honestROKeys := hq :: (buildMidState C g roFn extras).honestROKeys
        clients := cl', pakeOrder := po'
        bad := (buildMidState C g roFn extras).bad ||
          decide (rwVal ∈ (buildMidState C g roFn extras).allROOutputs) } := by
  have hroLk_ne : ∀ q, ((g.e.roCache.lookup q).isSome ∨ q ∈ g.honestKeys) →
      (buildMidState C g' roFn' extras).roLookup q =
        (buildMidState C g roFn extras).roLookup q := fun q hmem => by
    have hne : q ≠ hq := fun h => (h ▸ hmem).elim (by simp [ha]) hk
    dsimp only [buildMidState, MidState.roLookup]
    rw [hro, congrFun hhon q, Function.update_of_ne hne]
  have hall_perm : List.Perm (buildMidState C g' roFn' extras).allROOutputs
      (rwVal :: (buildMidState C g roFn extras).allROOutputs) := by
    dsimp only [buildMidState, MidState.allROOutputs]
    rw [hro, hhk, hhon]
    have hcongr : g.honestKeys.filterMap
        (Function.update (fun q => (g.fixedRO q).or (roFn q)) hq (some rwVal)) =
        g.honestKeys.filterMap (fun q => (g.fixedRO q).or (roFn q)) :=
      List.filterMap_congr rfl fun x hx => by
        rw [Function.update_of_ne (show x ≠ hq from fun h => hk (h ▸ hx))]
    simp only [List.filterMap_cons, Function.update_self, hcongr]
    exact List.perm_middle
  exact buildMidState_eq_of_addRO_upd hinv hinv' hsb hbg hts htc (hfiles hroLk_ne) hro hhon hhk hpo
    hss hfs0 hfs1 hfm hcb hfile_sv (hcl hroLk_ne) hcl_b hroLk_ne hall_perm

private theorem g2Relate_comm_uniform_samePending {α : Type} (outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (g : GhostState) (a : List Bool → α)
    (nextG : List Bool → GhostState) (f : MidState → PMF (α × MidState))
    (hpend : ∀ v ∈ (BitString.uniformList (outLen κ)).support, (nextG v).pendingRO = g.pendingRO)
    (hact : ∀ v ∈ (BitString.uniformList (outLen κ)).support, (nextG v).activeSids = g.activeSids)
    (hstep : ∀ roFn ∈ (samplePendingRO outLen κ g.pendingRO).support,
      ∀ extras ∈ (sampleSessionExtras keyLen kcLen κ g.activeSids).support,
        f (buildMidState C g roFn extras) =
          (BitString.uniformList (outLen κ)).map fun v =>
            (a v, buildMidState C (nextG v) roFn extras)) :
    ((BitString.uniformList (outLen κ)).map fun v => (a v, nextG v)).bind
        (fun (x, st) => (g2Relate outLen keyLen kcLen κ C st).map (x, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind f := by
  simp only [g2Relate, pmf_norm, Function.comp_def]
  trans ((BitString.uniformList (outLen κ)).bind fun v =>
      (samplePendingRO outLen κ g.pendingRO).bind fun roFn =>
        (sampleSessionExtras keyLen kcLen κ g.activeSids).map fun extras =>
          (a v, buildMidState C (nextG v) roFn extras))
  · refine PMF.bind_congr_on_support _ _ _ fun v hv => ?_
    simp only [hpend v hv, hact v hv, pmf_norm]
  · rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun roFn hro => ?_
    simp_rw [← PMF.bind_pure_comp]
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun extras hex => ?_
    rw [hstep roFn hro extras hex, ← PMF.bind_pure_comp]
    rfl

private theorem g2Relate_comm_pushPendingRO {α : Type} (outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (g : GhostState) (hq : PAKEtoAPAKEHashQuery) (a : α)
    (d : PMF GhostState) (f : MidState → PMF (α × MidState))
    (hpend : ∀ g' ∈ d.support, g'.pendingRO = hq :: g.pendingRO)
    (hact : ∀ g' ∈ d.support, g'.activeSids = g.activeSids)
    (hstep : ∀ g' ∈ d.support,
      ∀ roFn ∈ (samplePendingRO outLen κ g.pendingRO).support,
      ∀ extras ∈ (sampleSessionExtras keyLen kcLen κ g.activeSids).support,
        f (buildMidState C g roFn extras) =
          (BitString.uniformList (outLen κ)).map fun v =>
            (a, buildMidState C g' (Function.update roFn hq (some v)) extras)) :
    (d.map (a, ·)).bind (fun (x, st) => (g2Relate outLen keyLen kcLen κ C st).map (x, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind f := by
  simp only [pmf_norm]
  trans (d.bind fun _ => (g2Relate outLen keyLen kcLen κ C g).bind f)
  · refine PMF.bind_congr_on_support _ _ _ fun g' hg' => ?_
    simp only [g2Relate, hpend g' hg', hact g' hg', samplePendingRO, pmf_norm, Function.comp_def]
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun roFn hro => ?_
    simp_rw [← PMF.bind_pure_comp]
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun extras hex => ?_
    rw [hstep g' hg' roFn hro extras hex, ← PMF.bind_pure_comp]
    rfl
  · exact PMF.bind_const _ _

/-! ### 3. Commutation for `ghostEvalRO` vs. `midEvalAdvRO false` -/

/-- Exact commutation between `ghostEvalRO` and `midEvalAdvRO false` under `g2Relate`. -/
theorem g2Relate_comm_evalRO (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (hq : PAKEtoAPAKEHashQuery) (g : GhostState) (hinv : GhostInv C g) :
    (ghostEvalRO outLen κ C hq g).bind
        (fun (v, g') => (g2Relate outLen keyLen kcLen κ C g').map (v, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind (midEvalAdvRO false outLen κ C hq) := by
  cases ha : g.e.roCache.lookup hq with
  | some v =>
    simpa [ghostEvalRO, ha] using g2Relate_comm_det outLen keyLen kcLen κ C g g v _ rfl rfl
      fun _ _ _ _ => by simp [midEvalAdvRO, buildMidState, ha]
  | none =>
    by_cases hmf : (0 : Fin 2) ∈ C ∧ ∃ pwReg sf, g.e.files hq.uid = some (pwReg, sf) ∧
        sf.salt = hq.salt ∧ hq.pw = pwReg
    · rcases hmf with ⟨h0, pwReg, sf, hgf, hsalt, hpw⟩
      have hfix : g.fixedRO hq = some sf.rw := by
        simpa [hsalt, ← hpw, ha] using hinv.fileFixed hq.uid pwReg sf h0 hgf
      have hqNP : hq ∉ g.pendingRO := fun hp => by simpa [hfix] using (List.mem_filter.mp hp).2
      simp only [ghostEvalRO, ha, h0, ↓reduceIte, hgf, hsalt, hpw, and_self, decide_true]
      refine g2Relate_comm_det outLen keyLen kcLen κ C g _ sf.rw _
        ((ghost_pendingRO_roMove g hq).trans
          (List.filter_eq_self.mpr fun x hx => bne_iff_ne.mpr fun h => hqNP (h ▸ hx)))
        rfl fun roFn hro extras _ => ?_
      simp only [midEvalAdvRO, show (buildMidState C g roFn extras).advRO.lookup hq = none from ha,
        buildMidState_files_of_mem C g h0 roFn extras hq.uid, hgf, h0, decide_true, Bool.not_false,
        Bool.true_and, hsalt, hpw, and_self, ↓reduceIte]
      exact congrArg (PMF.pure ∘ (sf.rw, ·)) (buildMidState_roMove_eq C g hinv hq sf.rw ha
        (hinv.fixedSub hq (by simp [hfix])) roFn roFn extras (by simp [hfix])
        (samplePendingRO_apply_of_notMem outLen κ g.pendingRO roFn hro hq hqNP)
        (fun _ _ => rfl) _ _).symm
    · have hfix_none : g.fixedRO hq = none := Option.eq_none_iff_forall_ne_some.mpr fun _ hfx =>
        let ⟨h0, pwReg, sf, hgf, hs, hp, _⟩ := hinv.fixedFile hq _ hfx
        hmf ⟨h0, pwReg, sf, hgf, hs, hp⟩
      let nextG (v : List Bool) : GhostState :=
        { g with e := { g.e with roCache := (hq, v) :: g.e.roCache }
                 fixedRO := Function.update g.fixedRO hq none
                 honestKeys := g.honestKeys.filter (· != hq)
                 eagerROColl := g.eagerROColl || decide (v ∈ g.knownROOutputs)
                 eagerBlindHit := g.eagerBlindHit ||
                   g.blindGuesses.any (fun p => p.1 == hq && p.2 == v) }
      have hha : ∀ roFn ex, (buildMidState C g roFn ex).advRO.lookup hq = none := fun _ _ => ha
      have hbr : ghostEvalRO outLen κ C hq g =
          ((BitString.uniformList (outLen κ)).map fun v => (v, nextG v)) ∧
          ∀ roFn ex, midEvalAdvRO false outLen κ C hq (buildMidState C g roFn ex) =
            let s := buildMidState C g roFn ex
            match s.honestRO hq with
            | some v => PMF.pure (v, MidState.mk s.files ((hq, v) :: s.advRO)
                (Function.update s.honestRO hq none) (s.honestROKeys.filter (· != hq))
                s.servers s.clients s.pakeOrder s.bad)
            | none => (BitString.uniformList (outLen κ)).map fun v => (v,
                { s with advRO := (hq, v) :: s.advRO
                         bad := s.bad || decide (v ∈ s.allROOutputs) }) := by
        by_cases h0 : (0 : Fin 2) ∈ C
        · cases hgf : g.e.files hq.uid with
          | none => exact ⟨by simp [ghostEvalRO, ha, h0, hgf, nextG], fun roFn ex => by
              cases hh : (buildMidState C g roFn ex).honestRO hq <;>
                simp [midEvalAdvRO, hha, buildMidState_files_of_mem C g h0 roFn ex, h0, hgf, hh]⟩
          | some x =>
            have hnf := decide_eq_false fun h : x.2.salt = hq.salt ∧ hq.pw = x.1 =>
              hmf ⟨h0, x.1, x.2, hgf, h.1, h.2⟩
            exact ⟨by simp [ghostEvalRO, ha, h0, hgf, hnf, nextG], fun roFn ex => by
              cases hh : (buildMidState C g roFn ex).honestRO hq <;>
                simp [midEvalAdvRO, hha, buildMidState_files_of_mem C g h0 roFn ex, h0, hgf,
                  hnf, hh]⟩
        · exact ⟨by simp [ghostEvalRO, ha, h0, nextG], fun roFn ex => by
            cases hh : (buildMidState C g roFn ex).honestRO hq <;>
              simp [midEvalAdvRO, hha, h0, hh]⟩
      rw [hbr.1]
      by_cases hqK : hq ∈ g.honestKeys
      · simp only [g2Relate, samplePendingRO_pull outLen κ g.pendingRO (hinv.nodupHonest.filter _)
          hq (List.mem_filter.mpr ⟨hqK, by simp [hfix_none]⟩), pmf_norm, Function.comp_def]
        refine PMF.bind_congr_on_support _ _ _ fun v _ => ?_
        rw [show (nextG v).pendingRO = g.pendingRO.filter (· != hq) from
          ghost_pendingRO_roMove g hq]
        simp_rw [← PMF.bind_pure_comp]
        refine PMF.bind_congr_on_support _ _ _ fun roRest hroR =>
          PMF.bind_congr_on_support _ _ _ fun extras _ => ?_
        simp only [hbr.2, show (buildMidState C g (Function.update roRest hq (some v))
          extras).honestRO hq = some v by simp [buildMidState, hfix_none]]
        exact congrArg (PMF.pure ∘ (v, ·)) (buildMidState_roMove_eq C g hinv hq v ha hqK
          (Function.update roRest hq (some v)) roRest extras (by simp [hfix_none])
          (samplePendingRO_apply_of_notMem outLen κ _ roRest hroR hq (by simp [List.mem_filter]))
          (fun q hne => (Function.update_of_ne hne ..).symm) _ _)
      · have hfilt : g.honestKeys.filter (· != hq) = g.honestKeys :=
          List.filter_eq_self.mpr fun _ hx => bne_iff_ne.mpr fun h => hqK (h ▸ hx)
        have hupd_fix := (Function.update_eq_self_iff (f := g.fixedRO)).mpr hfix_none.symm
        refine g2Relate_comm_uniform_samePending outLen keyLen kcLen κ C g id nextG _
          (fun _ _ => by simp [GhostState.pendingRO, nextG, hfilt, hupd_fix]) (fun _ _ => rfl)
          fun roFn hro extras _ => ?_
        simp only [hbr.2, show (buildMidState C g roFn extras).honestRO hq = none by
          simp [buildMidState, hfix_none, samplePendingRO_apply_of_notMem outLen κ g.pendingRO
            roFn hro hq (fun hp => hqK (List.mem_filter.mp hp).1)]]
        refine PMF.map_congr_on_support _ _ _ fun v hv => congrArg (v, ·) ?_
        have hroLk : ∀ q, ((g.e.roCache.lookup q).isSome ∨ q ∈ g.honestKeys) →
            (buildMidState C (nextG v) roFn extras).roLookup q =
              (buildMidState C g roFn extras).roLookup q := fun q hm => by
          simp [buildMidState, MidState.roLookup, nextG, hupd_fix, List.lookup_cons,
            beq_eq_false_iff_ne.mpr (show q ≠ hq from fun h => (h ▸ hm).elim (by simp [ha]) hqK)]
        exact (buildMidState_eq_of_addRO_upd hinv
          (ghostEvalRO_preserves_ghostInv outLen κ C hq g hinv v (nextG v)
            (hbr.1 ▸ (PMF.mem_support_map_iff ..).mpr ⟨v, hv, rfl⟩)) rfl rfl rfl rfl
          (funext fun _ => buildMidState_file_eq_of_roLk_ne hinv rfl hroLk) rfl
          (by simp [buildMidState, nextG, hupd_fix]) hfilt rfl (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (funext fun _ =>
            buildMidState_client_eq_of_roLk_ne hinv rfl rfl rfl rfl rfl hroLk) (fun _ => rfl) hroLk
          (by simp [buildMidState, MidState.allROOutputs, nextG, hupd_fix, hfilt])).symm

/-! ### 4. Step commutation for party inputs (`storePwdFile`, `serverSession`, `clientSession`) -/

/-- Exact single-salt commutation between `ghostStep` and `midStep false` on `storePwdFile`
when the registered user has no existing file and the sampled `salt` avoids `g.allROSalts`. -/
theorem g2Relate_comm_storePwdFile_fresh (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (hi : i ∉ C) (uid : APAKEUserId) (pw : List Bool)
    (g : GhostState) (hinv : GhostInv C g) (hgood : g.saltBad = false) (hgf : g.e.files uid = none)
    (salt : List Bool) (hsalt : salt ∈ (BitString.uniformList (saltLen κ)).support)
    (hhit : salt ∉ g.allROSalts) :
    let hq : PAKEtoAPAKEHashQuery := { uid := uid, salt := salt, pw := pw }
    let stepG : PMF (PAKEtoAPAKELocalExecSpec (.inl (i, .storePwdFile uid pw)) × GhostState) :=
      (BitString.uniformList (outLen κ)).map fun rw =>
        let known := (g.e.roCache.lookup hq).isSome || decide (hq ∈ g.honestKeys)
        (none,
          { g with
            e := { g.e with files := Function.update g.e.files uid (some (pw, { salt, rw })) }
            fixedRO := if !known && decide ((0 : Fin 2) ∈ C) then
              Function.update g.fixedRO hq (some rw) else g.fixedRO
            honestKeys := if !known then hq :: g.honestKeys else g.honestKeys
            saltBad := g.saltBad || decide (salt ∈ g.allROSalts)
            eagerROColl := g.eagerROColl ||
              (!known && decide ((0 : Fin 2) ∈ C) && decide (rw ∈ g.knownROOutputs)) })
    let stepM (s : MidState) :
        PMF (PAKEtoAPAKELocalExecSpec (.inl (i, .storePwdFile uid pw)) × MidState) :=
      let saltHit := decide (salt ∈ s.allROSalts)
      if !false && saltHit && decide ((0 : Fin 2) ∈ C) then
        (BitString.uniformList (outLen κ)).map fun rw =>
          let addH := (s.roLookup hq).isNone
          (none,
            { s with
              files := Function.update s.files uid (some (pw, { salt := salt, rw := rw }))
              honestRO := if addH then Function.update s.honestRO hq (some rw) else s.honestRO
              honestROKeys := if addH then hq :: s.honestROKeys else s.honestROKeys
              bad := true })
      else match s.roLookup hq with
        | some rw => PMF.pure (none,
            { s with
              files := Function.update s.files uid (some (pw, { salt := salt, rw := rw }))
              bad := s.bad || saltHit })
        | none => (BitString.uniformList (outLen κ)).map fun rw =>
            (none,
              { s with
                files := Function.update s.files uid (some (pw, { salt := salt, rw := rw }))
                honestRO := Function.update s.honestRO hq (some rw)
                honestROKeys := hq :: s.honestROKeys
                bad := s.bad || saltHit || decide (rw ∈ s.allROOutputs) })
    stepG.bind (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind stepM := by
  intro hq stepG stepM
  obtain ⟨ha_none, hk_nm⟩ := notMem_ro_of_notMem_allROSalts (hq := hq) hhit
  have hfx_none : g.fixedRO hq = none := Option.eq_none_iff_forall_ne_some.mpr fun _ hfx =>
    hk_nm (hinv.fixedSub hq (by simp [hfx]))
  have hknownF : ((g.e.roCache.lookup hq).isSome || decide (hq ∈ g.honestKeys)) = false := by
    simp [ha_none, hk_nm]
  let mkG (rw_e rw : List Bool) : GhostState :=
    { g with
      e := { g.e with files := Function.update g.e.files uid (some (pw, { salt, rw := rw_e })) }
      fixedRO := if (0 : Fin 2) ∈ C then Function.update g.fixedRO hq (some rw) else g.fixedRO
      honestKeys := hq :: g.honestKeys, saltBad := false
      eagerROColl := g.eagerROColl || (decide ((0 : Fin 2) ∈ C) && decide (rw ∈ g.knownROOutputs)) }
  have hbuild_eq : ∀ rw_e rw roFn extras,
      rw_e ∈ (BitString.uniformList (outLen κ)).support → ((0 : Fin 2) ∈ C → rw_e = rw) →
      let s := buildMidState C g roFn extras
      buildMidState C (mkG rw_e rw)
        (if (0 : Fin 2) ∈ C then roFn else Function.update roFn hq (some rw)) extras =
        { s with files := Function.update s.files uid (some (pw, { salt := salt, rw := rw }))
                 honestRO := Function.update s.honestRO hq (some rw)
                 honestROKeys := hq :: s.honestROKeys
                 bad := s.bad || decide (rw ∈ s.allROOutputs) } := by
    intro rw_e rw roFn extras hrw_e h0eq
    have hinv' : GhostInv C (mkG rw_e rw) := by
      have hi' := ghostStep_storePwdFile_inv saltLen outLen keyLen kcLen κ C i uid pw g
        hinv hgood none (mkG rw_e rw_e) (by
          dsimp only [ghostStep]
          simp only [hi, ↓reduceIte, hgf, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
          exact ⟨salt, hsalt, rw_e, hrw_e, by simp [mkG, hq, hknownF, hgood, hhit]⟩) rfl
      by_cases h0 : (0 : Fin 2) ∈ C
      · simpa [mkG, h0, h0eq h0] using hi'
      · simpa [mkG, h0] using hi'
    set roFn' := if (0 : Fin 2) ∈ C then roFn else Function.update roFn hq (some rw)
    have hhon_eq : (fun q => ((mkG rw_e rw).fixedRO q).or (roFn' q)) =
        Function.update (fun q => (g.fixedRO q).or (roFn q)) hq (some rw) := funext fun q => by
      by_cases hqk : q = hq
      · subst hqk
        by_cases h0 : (0 : Fin 2) ∈ C <;> simp [mkG, roFn', h0, hfx_none]
      · by_cases h0 : (0 : Fin 2) ∈ C <;> simp [mkG, roFn', h0, Function.update_of_ne hqk]
    have hfm_eq := GhostState.isFreshMatch_update_files_of_none hinv hgf pw
      { salt, rw := rw_e } (mkG rw_e rw).fixedRO (mkG rw_e rw).honestKeys false
      (mkG rw_e rw).eagerROColl
    exact buildMidState_eq_of_addHonestRO hinv hinv' ha_none hk_nm rfl rfl (by simp [mkG, hgood])
      rfl rfl rfl hhon_eq rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hfm_eq (fun _ => rfl)
      (fun hroLk_ne => funext fun u => by
        by_cases hu : u = uid
        · subst hu
          by_cases h0 : (0 : Fin 2) ∈ C
          · simp [buildMidState, mkG, h0, h0eq h0]
          · simp [buildMidState, mkG, roFn', h0, ha_none, hfx_none, hq]
        · rw [Function.update_of_ne hu]
          exact buildMidState_file_eq_of_roLk_ne hinv (Function.update_of_ne hu ..) hroLk_ne)
      (fun sid sv hss => by
        obtain ⟨_, ⟨_, _, hfs, _⟩, _, _⟩ := hinv.simSvr sid sv hss
        rw [Function.update_of_ne fun h => by cases (h ▸ hgf).symm.trans hfs])
      (fun hroLk_ne => funext fun sid =>
        buildMidState_client_eq_of_roLk_ne hinv rfl rfl rfl rfl (hfm_eq sid) hroLk_ne)
      (fun _ => rfl)
  have hstepM : ∀ roFn ∈ (samplePendingRO outLen κ g.pendingRO).support,
      ∀ extras, stepM (buildMidState C g roFn extras) =
        let s := buildMidState C g roFn extras
        (BitString.uniformList (outLen κ)).map fun rw => (none,
          { s with files := Function.update s.files uid (some (pw, { salt := salt, rw := rw }))
                   honestRO := Function.update s.honestRO hq (some rw)
                   honestROKeys := hq :: s.honestROKeys
                   bad := s.bad || decide (rw ∈ s.allROOutputs) }) := fun roFn hro ex => by
    simp [stepM, buildMidState_allROSalts, hhit,
      buildMidState_roLookup_none_of_notMem hinv ha_none hk_nm hro ex]
  rw [show stepG = (BitString.uniformList (outLen κ)).map fun rw => (none, mkG rw rw) by
    simp [stepG, mkG, hknownF, hgood, hhit]]
  by_cases h0 : (0 : Fin 2) ∈ C
  · refine g2Relate_comm_uniform_samePending outLen keyLen kcLen κ C g (fun _ => none)
      (fun rw => mkG rw rw) stepM (fun rw _ => by
        dsimp only [GhostState.pendingRO, mkG]
        simp only [h0, ↓reduceIte, List.filter_cons, Function.update_self, Option.isNone_some,
          Bool.false_eq_true]
        exact List.filter_congr fun q hq' => by
          rw [Function.update_of_ne (show q ≠ hq from fun h => hk_nm (h ▸ hq'))])
      (fun _ _ => rfl) fun roFn hro extras _ => by
        rw [hstepM roFn hro extras]
        refine PMF.map_congr_on_support _ _ _ fun rw hrw => congrArg (none, ·) ?_
        simpa only [h0, ↓reduceIte] using (hbuild_eq rw rw roFn extras hrw (fun _ => rfl)).symm
  · rw [show ((BitString.uniformList (outLen κ)).map fun rw => (none, mkG rw rw)) =
        ((BitString.uniformList (outLen κ)).map fun rw => mkG rw rw).map (none, ·) by
      simp only [PMF.map_comp, Function.comp_def]]
    refine g2Relate_comm_pushPendingRO outLen keyLen kcLen κ C g hq none _ stepM
      (fun g' hg' => by
        supp_cases hg' with ⟨_, _, rfl⟩
        simp [GhostState.pendingRO, mkG, h0, hfx_none])
      (fun g' hg' => by
        supp_cases hg' with ⟨_, _, rfl⟩
        rfl)
      fun g' hg' roFn hro extras _ => by
        supp_cases hg' with ⟨rw_e, hrw_e, rfl⟩
        rw [hstepM roFn hro extras]
        refine PMF.map_congr_on_support _ _ _ fun rw _ => congrArg (none, ·) ?_
        simpa only [mkG, h0, ↓reduceIte, decide_false, Bool.false_and, Bool.or_false] using
          (hbuild_eq rw_e rw roFn extras hrw_e (fun h => absurd h h0)).symm

/-- Exact commutation between `ghostStep` and `midStep false` on `serverSession`. -/
theorem g2Relate_comm_serverSession (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (hi : i ∉ C) (sid : PAKESessionId)
    (uid : APAKEUserId) (g : GhostState) (hinv : GhostInv C g) :
    (ghostStep saltLen outLen keyLen kcLen κ C (.inl (i, .serverSession sid uid)) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C (.inl (i, .serverSession sid uid))) := by
  dsimp only [ghostStep]
  simp only [hi, ↓reduceIte]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte]
    cases hgf : g.e.files uid with
    | none =>
      exact g2Relate_comm_det outLen keyLen kcLen κ C g g none _ rfl rfl fun _ _ _ _ => by
        simp [midStep, midStepParty, hi, buildMidState, hgf]
    | some x =>
      rcases x with ⟨pw, sf⟩
      cases hfs : g.e.fSessions (PAKESessionKey.mk 0 sid) with
      | some rec =>
        obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp (hinv.fSvr sid rec hfs)
        exact g2Relate_comm_det outLen keyLen kcLen κ C g g none _ rfl rfl fun roFn _ extras _ => by
          dsimp only [midStep, midStepParty, buildMidState]
          simp [hi, hgf, hsv]
      | none =>
        have hss_none : g.e.simServers sid = none := Option.eq_none_iff_forall_ne_some.mpr
          fun sv hss => by
            obtain ⟨_, _, ⟨_, hfr, _⟩, _⟩ := hinv.simSvr sid sv hss
            cases hfs.symm.trans hfr
        let g' : GhostState :=
          { g with e := { g.e with
              fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 0 sid)
                (some { uid := uid, password := none })
              simServers := Function.update g.e.simServers sid
                (some { uid := uid, salt := sf.salt })
              pakeOrder := if PAKESessionKey.mk 0 sid ∈ g.e.pakeOrder then g.e.pakeOrder
                else g.e.pakeOrder ++ [PAKESessionKey.mk 0 sid] } }
        have hinv' := ghostStep_serverSession_inv saltLen outLen keyLen kcLen κ C 0 sid uid g hinv
          none g' (by dsimp only [ghostStep]; simp [hi, hgf, hfs, g'])
        have hne10 : ∀ sid', PAKESessionKey.mk 1 sid' ≠ PAKESessionKey.mk 0 sid :=
          fun _ h => absurd (congrArg PAKESessionKey.party h) (show (1 : Fin 2) ≠ 0 by decide)
        have hfm_eq : ∀ sid', g'.isFreshMatch C sid' = g.isFreshMatch C sid' := fun sid' => by
          unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
          dsimp only [g']
          simp only [Function.update_of_ne (hne10 sid')]
          by_cases hsid : sid' = sid
          · subst hsid
            cases g.e.simClients sid' <;>
              cases (g.e.fSessions (PAKESessionKey.mk 1 sid')).bind APAKESessionRecord.password <;>
              simp [hss_none]
          · simp only [Function.update_of_ne hsid]
        refine g2Relate_comm_det outLen keyLen kcLen κ C g g' none _ rfl rfl
          fun roFn _ extras _ => ?_
        have hts : (buildMidState C g roFn extras).servers sid = none := by
          simp [buildMidState, hss_none]
        let rwS := ((buildMidState C g roFn extras).roLookup
          { uid := uid, salt := sf.salt, pw := pw }).getD sf.rw
        have htf : (buildMidState C g roFn extras).files uid =
            some (pw, SimFileRec.mk sf.salt rwS) := by
          simp [buildMidState, MidState.roLookup, rwS, hgf, hi]
        dsimp only [midStep, midStepParty]
        simp only [hi, ↓reduceIte, htf, hts]
        have hsvr_eq : (buildMidState C g' roFn extras).servers =
            Function.update (buildMidState C g roFn extras).servers sid
              (some { uid := uid, salt := sf.salt, rw := rwS }) := funext fun sid' => by
          dsimp only [buildMidState, MidState.roLookup, g', rwS]
          rw [hfm_eq]
          by_cases hsid : sid' = sid
          · subst hsid
            simp only [Function.update_self, Option.map_some, hgf, hi, ↓reduceIte,
              Option.bind_some, Option.getD_some]
            rfl
          · have hne0 : PAKESessionKey.mk 0 sid' ≠ PAKESessionKey.mk 0 sid :=
              fun h => hsid (congrArg PAKESessionKey.sid h)
            update_simp [hsid, hne0, hne10 sid']
        have hcl_eq : (buildMidState C g' roFn extras).clients =
            (buildMidState C g roFn extras).clients := funext fun sid' => by
          dsimp only [buildMidState, g']
          rw [hfm_eq, Function.update_of_ne (hne10 sid')]
          cases g.e.fSessions (PAKESessionKey.mk 1 sid') with
          | none => rfl
          | some _ =>
            cases g.e.simClients sid' with
            | none => rfl
            | some _ =>
              by_cases hsid : sid' = sid
              · subst hsid
                simp [hfs, hss_none]
              · have hne0 : PAKESessionKey.mk 0 sid' ≠ PAKESessionKey.mk 0 sid :=
                  fun h => hsid (congrArg PAKESessionKey.sid h)
                simp only [Option.map_some, Function.update_of_ne hsid, Function.update_of_ne hne0]
        have hbad_eq := buildMidState_bad_of_bundles_eq hinv hinv' rfl rfl rfl rfl rfl rfl rfl
          (fun sid' => by
            rw [hsvr_eq]
            by_cases h : sid' = sid <;> simp [h, hts])
          (fun _ => by rw [hcl_eq])
        refine congrArg (PMF.pure ∘ (none, ·)) ?_
        symm
        exact midState_eq_of_fields rfl rfl rfl rfl hsvr_eq hcl_eq rfl hbad_eq
  · simp only [hi0, ↓reduceIte]
    exact g2Relate_comm_det outLen keyLen kcLen κ C g g none _ rfl rfl fun _ _ _ _ => by
      simp [midStep, midStepParty, hi, hi0]

/-- Exact commutation between `ghostStep` and `midStep false` on `clientSession`. -/
theorem g2Relate_comm_clientSession (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (hi : i ∉ C) (sid : PAKESessionId)
    (uid : APAKEUserId) (pw : List Bool) (g : GhostState) (hinv : GhostInv C g) :
    (ghostStep saltLen outLen keyLen kcLen κ C (.inl (i, .clientSession sid uid pw)) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C (.inl (i, .clientSession sid uid pw))) := by
  dsimp only [ghostStep]
  simp only [hi, ↓reduceIte]
  by_cases hi1 : i = 1
  · subst hi1
    simp only [↓reduceIte]
    cases hfs : g.e.fSessions (PAKESessionKey.mk 1 sid) with
    | some _ =>
      exact g2Relate_comm_det outLen keyLen kcLen κ C g g none _ rfl rfl fun roFn _ extras _ => by
        dsimp only [midStep, midStepParty]
        simp only [hi, ↓reduceIte]
        obtain ⟨_, h1⟩ := Option.isSome_iff_exists.mp
          (show ((buildMidState C g roFn extras).clients sid).isSome = true by
            simp [buildMidState, hfs])
        simp [h1]
    | none =>
      have hsc_none : g.e.simClients sid = none := Option.eq_none_iff_forall_ne_some.mpr
        fun cl hsc => by
          obtain ⟨_, ⟨_, _, hfr, _⟩, _⟩ := hinv.simCl sid cl hsc
          cases hfs.symm.trans hfr
      let g' : GhostState :=
        { g with e := { g.e with
            fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 1 sid)
              (some { uid := uid, password := some pw }) } }
      have hinv' := ghostStep_clientSession_inv saltLen outLen keyLen kcLen κ C 1 sid uid pw g
        hinv none g' (by dsimp only [ghostStep]; simp [hi, hfs, g'])
      have hne01 : ∀ sid', PAKESessionKey.mk 0 sid' ≠ PAKESessionKey.mk 1 sid :=
        fun _ h => absurd (congrArg PAKESessionKey.party h) (show (0 : Fin 2) ≠ 1 by decide)
      have hfm_eq : ∀ sid', g'.isFreshMatch C sid' = g.isFreshMatch C sid' := fun sid' => by
        unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
        dsimp only [g']
        by_cases hsid : sid' = sid
        · subst hsid
          cases g.e.simServers sid' <;> simp [hsc_none]
        · have hne1 : PAKESessionKey.mk 1 sid' ≠ PAKESessionKey.mk 1 sid :=
            fun h => hsid (congrArg PAKESessionKey.sid h)
          simp only [Function.update_of_ne hne1]
      refine g2Relate_comm_det outLen keyLen kcLen κ C g g' none _ rfl rfl fun roFn _ extras _ => ?_
      have htc : (buildMidState C g roFn extras).clients sid = none := by simp [buildMidState, hfs]
      dsimp only [midStep, midStepParty]
      simp only [hi, ↓reduceIte, htc]
      have hsvr_eq : (buildMidState C g' roFn extras).servers =
          (buildMidState C g roFn extras).servers := funext fun sid' => by
        dsimp only [buildMidState, g']
        rw [hfm_eq, Function.update_of_ne (hne01 sid')]
        cases g.e.simServers sid' with
        | none => rfl
        | some _ =>
          by_cases hsid : sid' = sid
          · subst hsid
            simp [hfs]
          · have hne1 : PAKESessionKey.mk 1 sid' ≠ PAKESessionKey.mk 1 sid :=
              fun h => hsid (congrArg PAKESessionKey.sid h)
            simp only [Option.map_some, Function.update_of_ne hne1]
      have hcl_eq : (buildMidState C g' roFn extras).clients =
          Function.update (buildMidState C g roFn extras).clients sid
            (some { uid := uid, pw := pw }) := funext fun sid' => by
        dsimp only [buildMidState, g']
        rw [hfm_eq]
        by_cases hsid : sid' = sid
        · subst hsid
          simp [hsc_none]
        · have hne1 : PAKESessionKey.mk 1 sid' ≠ PAKESessionKey.mk 1 sid :=
            fun h => hsid (congrArg PAKESessionKey.sid h)
          update_simp [hsid, hne1, hne01 sid']
      have hbad_eq := buildMidState_bad_of_bundles_eq hinv hinv' rfl rfl rfl rfl rfl rfl rfl
        (fun _ => by rw [hsvr_eq])
        (fun sid' => by
          rw [hcl_eq]
          by_cases h : sid' = sid <;> simp [h, htc])
      refine congrArg (PMF.pure ∘ (none, ·)) ?_
      symm
      exact midState_eq_of_fields rfl rfl rfl rfl hsvr_eq hcl_eq rfl hbad_eq
  · simp only [hi1, ↓reduceIte]
    exact g2Relate_comm_det outLen keyLen kcLen κ C g g none _ rfl rfl fun _ _ _ _ => by
      simp [midStep, midStepParty, hi, hi1]

/-! ### 5. Commutation for `deliverSalt` -/

/-- Exact commutation between `ghostStep` and `midStep false` on `deliverSalt`. -/
theorem g2Relate_comm_deliverSalt (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (salt : List Bool)
    (g : GhostState) (hinv : GhostInv C g) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.outer (.deliverSalt sid salt)))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.outer (.deliverSalt sid salt))))) := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · simpa [ghostStep, h1] using g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl
      fun _ _ _ _ => by simp [midStep, midStepOuterNet, h1]
  · simp only [ghostStep, h1, ↓reduceIte]
    cases hsc : g.e.simClients sid with
    | some cl =>
      obtain ⟨_, ⟨_, _, hfs, _⟩, _⟩ := hinv.simCl sid cl hsc
      exact g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl
        fun _ _ _ _ => by simp [midStep, midStepOuterNet, buildMidState, h1, hfs, hsc]
    | none =>
      cases hfs : g.e.fSessions (PAKESessionKey.mk 1 sid) with
      | none =>
        exact g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl
          fun _ _ _ _ => by simp [midStep, midStepOuterNet, buildMidState, h1, hfs]
      | some rec =>
        dsimp only
        obtain ⟨_, hrec_out⟩ := (hinv.fCl sid rec hfs).2.2 hsc
        set hq : PAKEtoAPAKEHashQuery := { uid := rec.uid, salt, pw := rec.password.getD [] }
        have hq_def : { uid := rec.uid, salt, pw := rec.password.getD [] } = hq := rfl
        let mkG (hk : List PAKEtoAPAKEHashQuery) : GhostState :=
          { g with honestKeys := hk, e := { g.e with
              simClients := Function.update g.e.simClients sid (some { uid := rec.uid, salt })
              pakeOrder := if PAKESessionKey.mk 1 sid ∈ g.e.pakeOrder then g.e.pakeOrder
                else g.e.pakeOrder ++ [PAKESessionKey.mk 1 sid] } }
        have hfm_eq : ∀ hk s', (mkG hk).isFreshMatch C s' = g.isFreshMatch C s' := fun _ s' => by
          unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
          by_cases hsid : s' = sid
          · subst hsid
            cases g.e.simServers s' <;>
              cases (g.e.fSessions _).bind APAKESessionRecord.password <;> simp [mkG, hsc]
          · simp only [mkG, Function.update_of_ne hsid]
        have hcb_eq (hk s') : ((mkG hk).e.simClients s').bind SimClientRec.pakeBundle =
            (g.e.simClients s').bind SimClientRec.pakeBundle := by
          by_cases h : s' = sid <;> simp [mkG, h, hsc]
        have hcl_mid (roFn ex) : (buildMidState C g roFn ex).clients sid =
            some { uid := rec.uid, pw := rec.password.getD [] } := by simp [buildMidState, hfs, hsc]
        have hcl_upd : ∀ hk r r' ex v, (buildMidState C (mkG hk) r' ex).roLookup hq = some v →
            (∀ q, ((g.e.roCache.lookup q).isSome ∨ q ∈ g.honestKeys) →
              (buildMidState C (mkG hk) r' ex).roLookup q = (buildMidState C g r ex).roLookup q) →
            (buildMidState C (mkG hk) r' ex).clients = Function.update
              (buildMidState C g r ex).clients sid (some (MidClientRec.mk rec.uid
                (rec.password.getD []) (some salt) (some v) .fresh none none)) :=
          fun hk r r' ex v hrw hroLk => funext fun s' => by
            by_cases hsid : s' = sid
            · subst hsid
              dsimp only [buildMidState, MidState.roLookup, mkG, hq] at hrw
              simp [buildMidState, mkG, hfs, hrw, hrec_out]
            · rw [Function.update_of_ne hsid]
              exact buildMidState_client_eq_of_roLk_ne hinv rfl rfl (Function.update_of_ne hsid ..)
                rfl (hfm_eq hk s') hroLk
        let ack : PAKEtoAPAKELocalExecSpec (.inr (.inr (.outer (.deliverSalt sid salt)))) :=
          .inr (.inl (.ack true))
        by_cases hknown : ((g.e.roCache.lookup hq).isSome || decide (hq ∈ g.honestKeys)) = true
        · simp only [hknown, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          refine g2Relate_comm_det outLen keyLen kcLen κ C g (mkG g.honestKeys) ack _ rfl rfl
            fun roFn hro extras _ => ?_
          rcases Option.isSome_iff_exists.mp ((buildMidState_roLookup_isSome_iff outLen κ C g hinv
            roFn hro extras hq).mpr (by simpa [Bool.or_eq_true] using hknown)) with ⟨rwVal, hrwVal⟩
          have hsvr : (buildMidState C (mkG g.honestKeys) roFn extras).servers =
              (buildMidState C g roFn extras).servers := funext fun _ =>
            buildMidState_server_eq_of_files_eq rfl rfl rfl (hfm_eq _ _) (hcb_eq _ _) fun _ _ => rfl
          have hcl := hcl_upd g.honestKeys roFn roFn extras rwVal hrwVal fun _ _ => rfl
          have hbad := buildMidState_bad_of_bundles_eq (g' := mkG g.honestKeys) (roFn := roFn)
            (extras := extras) hinv (ghostStep_deliverSalt_inv saltLen outLen keyLen kcLen κ C sid
              salt g hinv ack (mkG g.honestKeys) (by simp [ghostStep, h1, hsc, hfs, hknown, hq,
              mkG, ack])) rfl rfl rfl rfl rfl rfl rfl (fun _ => by rw [hsvr])
            (fun s' => by by_cases h : s' = sid <;> simp [hcl, h, hcl_mid])
          simp only [midStep, midStepOuterNet, h1, ↓reduceIte, hcl_mid, hq_def, hrwVal]
          refine congrArg (PMF.pure ∘ (ack, ·)) (Eq.symm ?_)
          exact midState_eq_of_fields rfl rfl rfl rfl hsvr hcl rfl hbad
        · have hknF := Bool.eq_false_iff.mpr hknown
          rcases (by simpa [Bool.or_eq_false_iff] using hknF :
              g.e.roCache.lookup hq = none ∧ hq ∉ g.honestKeys) with ⟨ha_none, hk_nm⟩
          have hfx_none : g.fixedRO hq = none := Option.eq_none_iff_forall_ne_some.mpr fun _ hfx =>
            hk_nm (hinv.fixedSub hq (by simp [hfx]))
          simp only [hknF, Bool.not_false, ↓reduceIte]
          rw [← PMF.pure_map (ack, ·)]
          have hpure : ∀ g', g' ∈ (PMF.pure (mkG (hq :: g.honestKeys))).support →
              g' = mkG (hq :: g.honestKeys) := fun _ h => by simpa [PMF.support_pure] using h
          refine g2Relate_comm_pushPendingRO outLen keyLen kcLen κ C g hq ack
            (PMF.pure (mkG (hq :: g.honestKeys))) _
            (fun _ hg' => hpure _ hg' ▸ by simp [GhostState.pendingRO, mkG, hfx_none])
            (fun _ hg' => hpure _ hg' ▸ rfl) fun _ hg' roFn hro extras _ => ?_
          rcases hpure _ hg' with rfl
          simp only [midStep, midStepOuterNet, h1, ↓reduceIte, hcl_mid, hq_def,
            buildMidState_roLookup_none_of_notMem hinv ha_none hk_nm hro extras]
          refine PMF.map_congr_on_support _ _ _ fun rwVal _ => congrArg (ack, ·) (Eq.symm ?_)
          exact buildMidState_eq_of_addHonestRO hinv
            (ghostStep_deliverSalt_inv saltLen outLen keyLen kcLen κ C sid salt g hinv ack _
              (by simp [ghostStep, h1, hsc, hfs, hknF, hq, mkG, ack]))
            ha_none hk_nm rfl rfl rfl rfl rfl rfl
            (funext fun q => by by_cases h : q = hq <;> simp [mkG, h, hfx_none]) rfl (fun _ => rfl)
            (fun _ => rfl) (fun _ => rfl) (hfm_eq _) (hcb_eq _) (fun hroLk => funext fun _ =>
              buildMidState_file_eq_of_roLk_ne hinv rfl hroLk) (fun _ _ _ => rfl) (fun hroLk =>
              hcl_upd _ roFn _ extras rwVal (by
                simp [buildMidState, MidState.roLookup, mkG, ha_none, hfx_none]) hroLk)
            (fun s' => by by_cases h : s' = sid <;> simp [h, hcl_mid])

/-! ### 6. Step commutation for `deliverServerConfirm` and `deliverClientConfirm` -/

private theorem isFreshMatch_of_update_client_confirm (C : Finset (Fin 2)) (g : GhostState)
    (sid : PAKESessionId) (cl : SimClientRec) (hsc : g.e.simClients sid = some cl)
    (rec1 : APAKESessionRecord (List Bool))
    (hfs1 : g.e.fSessions (PAKESessionKey.mk 1 sid) = some rec1)
    (out : APAKEOutput (List Bool)) (tagS' : List (PAKESessionId × List Bool))
    (sid' : PAKESessionId) :
    GhostState.isFreshMatch C
      { g with
        e := { g.e with
          simClients := Function.update g.e.simClients sid (some { cl with confirmed := true })
          fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 1 sid)
            (some { rec1 with outcome := some out }) }
        blindTagS := tagS' } sid' = g.isFreshMatch C sid' := by
  unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
  by_cases hsid : sid' = sid
  · subst hsid
    simp only [Function.update_self, Option.bind_some, hsc, hfs1]
    cases g.e.simServers sid' <;> cases rec1.password <;> rfl
  · have hne1 : PAKESessionKey.mk 1 sid' ≠ PAKESessionKey.mk 1 sid :=
      fun h => hsid (congrArg PAKESessionKey.sid h)
    simp only [Function.update_of_ne hsid, Function.update_of_ne hne1]

private theorem isFreshMatch_of_update_server_confirm (C : Finset (Fin 2)) (g : GhostState)
    (sid : PAKESessionId) (sv : SimServerRec) (hss : g.e.simServers sid = some sv)
    (rec0 : APAKESessionRecord (List Bool))
    (hfs0 : g.e.fSessions (PAKESessionKey.mk 0 sid) = some rec0)
    (out : APAKEOutput (List Bool)) (tagC' : List (PAKESessionId × List Bool))
    (sid' : PAKESessionId) :
    GhostState.isFreshMatch C
      { g with
        e := { g.e with
          simServers := Function.update g.e.simServers sid (some { sv with confirmed := true })
          fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 0 sid)
            (some { rec0 with outcome := some out }) }
        blindTagC := tagC' } sid' = g.isFreshMatch C sid' := by
  unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
  have hne10 : PAKESessionKey.mk 1 sid' ≠ PAKESessionKey.mk 0 sid :=
    fun h => absurd (congrArg PAKESessionKey.party h) (show (1 : Fin 2) ≠ 0 by decide)
  simp only [Function.update_of_ne hne10]
  by_cases hsid : sid' = sid
  · subst hsid
    simp only [Function.update_self, hss]
    cases g.e.simClients sid' <;>
      cases (g.e.fSessions (PAKESessionKey.mk 1 sid')).bind APAKESessionRecord.password <;> rfl
  · simp only [Function.update_of_ne hsid]

private theorem confirm_bad_bool {α : Type} (a : Bool) (xs : List α) (x : α)
    (f : α → Bool) (status : PAKEStatus) (ia : Bool) (tag kc : List Bool)
    (hfx : f x = (kc == tag))
    (hcomp : status = .compromised → ia = decide (tag = kc))
    (hint : status = .interrupted → ia = false)
    (hfr : status = .fresh → ia = true → kc = tag) :
    (a || (if status != .compromised && !ia then x :: xs else xs).any f) =
      ((a || xs.any f) || decide (decide (tag = kc) ≠ ia)) := by
  have hbeq : (kc == tag) = decide (tag = kc) := by
    by_cases h : tag = kc
    · subst h
      simp
    · simp [h, Ne.symm h]
  cases status with
  | compromised =>
    have hia := hcomp rfl
    cases hdec : decide (tag = kc) <;> simp [hia, hdec]
  | interrupted =>
    have hia := hint rfl
    have hne : (PAKEStatus.interrupted != PAKEStatus.compromised) = true := by decide
    simp only [hne, hia, Bool.not_false, Bool.and_self, ↓reduceIte, List.any_cons, hfx, hbeq]
    cases hdec : decide (tag = kc) <;> cases a <;> cases xs.any f <;> rfl
  | fresh =>
    cases hia : ia with
    | false =>
      have hne : (PAKEStatus.fresh != PAKEStatus.compromised) = true := by decide
      simp only [hne, Bool.not_false, Bool.and_self, ↓reduceIte, List.any_cons, hfx, hbeq]
      cases hdec : decide (tag = kc) <;> cases a <;> cases xs.any f <;> rfl
    | true =>
      have := hfr rfl hia
      subst this
      simp

private theorem g2Relate_comm_confirm_det (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (q : PAKEtoAPAKENetQ) (g g' : GhostState)
    (hgs : ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q))) g =
      PMF.pure (.inr (.inl (.ack true)), g'))
    (hpend : g'.pendingRO = g.pendingRO) (hact : g'.activeSids = g.activeSids)
    (hinv' : GhostInv C g')
    (hmid : ∀ roFn extras, GhostInv C g' →
      midStep false saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q)))
        (buildMidState C g roFn extras) =
      PMF.pure (.inr (.inl (.ack true)), buildMidState C g' roFn extras)) :
    (ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q))) g).bind
        (fun (a, st) => (g2Relate outLen keyLen kcLen κ C st).map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q)))) := by
  rw [hgs]
  exact g2Relate_comm_det outLen keyLen kcLen κ C g g' _ _ hpend hact
    fun roFn _ extras _ => hmid roFn extras hinv'

private def confirmWantOut (ia : Bool) (status : PAKEStatus) (bKey : List Bool)
    (partnerOut : Option (APAKEOutput (List Bool))) (fallback : List Bool) :
    APAKEOutput (List Bool) :=
  if ia then .key (match status with
    | .compromised => bKey
    | _ => match partnerOut with | some (.key k) => k | _ => fallback)
  else .abort

private structure FreshConfirmMatch (C : Finset (Fin 2)) (g : GhostState) (sid : PAKESessionId)
    (cl : SimClientRec) (sv : SimServerRec) (b₀ b₁ : PAKEKeyBundle)
    (rec0 rec1 : APAKESessionRecord (List Bool)) (pw1 : List Bool) : Prop where
  h0 : (0 : Fin 2) ∉ C
  h1 : (1 : Fin 2) ∉ C
  hss : g.e.simServers sid = some sv
  hsb : sv.pakeBundle = some b₀
  hsv_fr : sv.pakeStatus = .fresh
  hsc : g.e.simClients sid = some cl
  hcb : cl.pakeBundle = some b₁
  hcl_fr : cl.pakeStatus = .fresh
  huid : sv.uid = cl.uid
  hsalt : sv.salt = cl.salt
  hfs0 : g.e.fSessions (PAKESessionKey.mk 0 sid) = some rec0
  huid0 : rec0.uid = sv.uid
  hrec0_fr : rec0.status = .fresh
  hfs1 : g.e.fSessions (PAKESessionKey.mk 1 sid) = some rec1
  huid1 : rec1.uid = cl.uid
  hpw1 : rec1.password = some pw1
  hrec1_fr : rec1.status = .fresh
  hpw : g.regPw sv.uid = some pw1
  hfm : g.isFreshMatch C sid = true

private theorem confirm_sharedKey_eq (o : Option (APAKEOutput (List Bool))) (d bKey : List Bool)
    (ia : Bool) (out : APAKEOutput (List Bool)) :
    out = confirmWantOut ia .fresh bKey o d →
    (match o with
      | some (.key k) => k | _ => match some out with | some (.key k) => k | _ => d) =
      (match o with | some (.key k) => k | _ => d) ∧
    (match some out with
      | some (.key k) => k | _ => match o with | some (.key k) => k | _ => d) =
      (match o with | some (.key k) => k | _ => d) := by
  intro hout
  subst hout
  cases ia <;> cases o with
  | none => exact ⟨rfl, rfl⟩
  | some x => cases x <;> exact ⟨rfl, rfl⟩

private theorem confirm_bad_and_out_eq (C : Finset (Fin 2)) (g g' : GhostState)
    (hinv : GhostInv C g) (hinv' : GhostInv C g')
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (svr' : PAKESessionId → Option MidServerRec) (cl' : PAKESessionId → Option MidClientRec)
    (hsvr : (buildMidState C g' roFn extras).servers = svr')
    (hcl : (buildMidState C g' roFn extras).clients = cl')
    (hsb : ∀ s', (svr' s').bind MidServerRec.pakeBundle =
      ((buildMidState C g roFn extras).servers s').bind MidServerRec.pakeBundle)
    (hcb : ∀ s', (cl' s').bind MidClientRec.pakeBundle =
      ((buildMidState C g roFn extras).clients s').bind MidClientRec.pakeBundle)
    (hunch : g'.e.roCache = g.e.roCache ∧ g'.e.files = g.e.files ∧
      g'.e.pakeOrder = g.e.pakeOrder ∧ g'.fixedRO = g.fixedRO ∧ g'.honestKeys = g.honestKeys ∧
      g'.saltBad = g.saltBad ∧ g'.blindGuesses = g.blindGuesses)
    (status : PAKEStatus) (ia : Bool) (sid : PAKESessionId) (b mb : PAKEKeyBundle)
    (kcOf : PAKEKeyBundle → List Bool) (tag : List Bool) (isServer : Bool)
    (partnerOut : Option (APAKEOutput (List Bool))) (out : APAKEOutput (List Bool))
    (hout : out = confirmWantOut ia status b.key partnerOut (extras sid).1.key)
    (hbtS : g'.blindTagS = if !isServer && status != .compromised && !ia then
        (sid, tag) :: g.blindTagS else g.blindTagS)
    (hbtC : g'.blindTagC = if isServer && status != .compromised && !ia then
        (sid, tag) :: g.blindTagC else g.blindTagC)
    (hfx : if isServer then
        (match ((buildMidState C g roFn extras).servers sid).bind MidServerRec.pakeBundle with
          | some x => x.kcC == tag | none => false) = (kcOf mb == tag)
      else
        (match ((buildMidState C g roFn extras).clients sid).bind MidClientRec.pakeBundle with
          | some x => x.kcS == tag | none => false) = (kcOf mb == tag))
    (hcomp : status = .compromised → mb = b ∧ ia = decide (tag = kcOf b))
    (hint : status = .interrupted → ia = false)
    (hfr : status = .fresh → ia = true → kcOf mb = tag ∧
      mb.key = match (generalizing := false) partnerOut with
        | some (.key k) => k | _ => (extras sid).1.key) :
    { buildMidState C g roFn extras with
      servers := svr'
      clients := cl'
      bad := (buildMidState C g roFn extras).bad || decide (decide (tag = kcOf mb) ≠ ia) } =
      buildMidState C g' roFn extras ∧
    out = if ia then .key mb.key else .abort := by
  rcases hunch with ⟨hrc, hfi, hpo, hfxr, hhk, hsalt, hbg⟩
  have hro : (buildMidState C g' roFn extras).roLookup = (buildMidState C g roFn extras).roLookup :=
    funext fun _ => by simp [MidState.roLookup, buildMidState, hrc, hfxr]
  have hfiles : (buildMidState C g' roFn extras).files = (buildMidState C g roFn extras).files :=
    by simp [buildMidState, hrc, hfi, hfxr]
  have hall : (buildMidState C g' roFn extras).allROOutputs =
      (buildMidState C g roFn extras).allROOutputs := by
    simp [MidState.allROOutputs, buildMidState, hrc, hfxr, hhk]
  have hbad : (buildMidState C g' roFn extras).bad =
      ((buildMidState C g roFn extras).bad || decide (decide (tag = kcOf mb) ≠ ia)) := by
    rw [buildMidState_bad_eq C g' hinv' roFn extras, buildMidState_bad_eq C g hinv roFn extras]
    simp only [hsvr, hcl, hsb, hcb, hall, hro, hsalt, hbg, hbtS, hbtC]
    have hc : status = .compromised → ia = decide (tag = kcOf mb) := fun h =>
      (hcomp h).1 ▸ (hcomp h).2
    cases isServer
    · simp only [Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        at hfx ⊢
      rw [Bool.or_right_comm _ _ (decide _)]
      exact congrArg (· || _)
        (confirm_bad_bool _ _ _ _ status ia tag (kcOf mb) hfx hc hint fun h1 h2 => (hfr h1 h2).1)
    · simp only [Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        at hfx ⊢
      exact confirm_bad_bool _ _ _ _ status ia tag (kcOf mb) hfx hc hint fun h1 h2 => (hfr h1 h2).1
  refine ⟨?_, ?_⟩
  · symm
    exact midState_eq_of_fields hfiles (by simp [buildMidState, hrc])
      (by simp [buildMidState, hfxr]) (by simp [buildMidState, hhk]) hsvr hcl
      (by simp [buildMidState, hpo]) hbad
  cases ia with
  | false => simpa [confirmWantOut] using hout
  | true => cases status with
    | compromised => simpa [confirmWantOut, (hcomp rfl).1] using hout
    | interrupted => exact absurd (hint rfl) (by decide)
    | fresh =>
      rw [(hfr rfl rfl).2]
      cases partnerOut with
      | none => simpa [confirmWantOut] using hout
      | some o => cases o <;> simpa [confirmWantOut] using hout

private theorem idealAcceptServerConfirm_fresh_match {C : Finset (Fin 2)} {g : GhostState}
    (hinv : GhostInv C g) {sid : PAKESessionId} {cl : SimClientRec} {b₁ : PAKEKeyBundle}
    {tagS : List Bool} {rec1 : APAKESessionRecord (List Bool)} {pw1 : List Bool}
    (hsc : g.e.simClients sid = some cl) (hbn : cl.pakeBundle = some b₁)
    (hfs1 : g.e.fSessions (PAKESessionKey.mk 1 sid) = some rec1)
    (hpw1 : rec1.password = some pw1) (hst : cl.pakeStatus = .fresh)
    (hia : g.idealAcceptServerConfirm C sid cl b₁ tagS = true) :
    ∃ sv b₀ rec0, FreshConfirmMatch C g sid cl sv b₀ b₁ rec0 rec1 pw1 ∧ tagS = b₀.kcS := by
  obtain ⟨h1, ⟨r1, p1, hf1, huid1, hp1, _, hfr1, _⟩, _⟩ := hinv.simCl sid cl hsc
  rw [hfs1, Option.some.injEq] at hf1
  subst hf1
  rw [hpw1, Option.some.injEq] at hp1
  subst hp1
  dsimp only [GhostState.idealAcceptServerConfirm] at hia
  simp only [hst] at hia
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp [h0] at hia
  · simp only [h0, ↓reduceIte, GhostState.clientPw, hfs1, hpw1, Option.bind_some] at hia
    cases hss : g.e.simServers sid with
    | none => simp [hss] at hia
    | some sv => cases hsb : sv.pakeBundle with
      | none => simp [hss, hsb] at hia
      | some b₀ =>
        simp only [hss, hsb, decide_eq_true_eq] at hia
        obtain ⟨hsv_fr, hsv_u, hsv_s, hsv_pw, htag⟩ := hia
        obtain ⟨_, _, ⟨rec0, hfs0, huid0, _, hrec0_fr, _⟩, _⟩ := hinv.simSvr sid sv hss
        have hfm : g.isFreshMatch C sid = true := by
          unfold GhostState.isFreshMatch GhostState.clientPw
          simp only [h0, h1, or_self, ↓reduceIte, hss, hsc, hfs1, Option.bind_some, hpw1,
            hsv_fr, hsb, Option.isSome_some, hst, hbn, hsv_u, hsv_s, true_and]
          rw [← hsv_u, hsv_pw]
          simp
        exact ⟨sv, b₀, rec0, ⟨h0, h1, hss, hsb, hsv_fr, hsc, hbn, hst, hsv_u, hsv_s, hfs0, huid0,
          hrec0_fr hsv_fr, hfs1, huid1, hpw1, hfr1 hst, hsv_pw, hfm⟩, htag⟩

private theorem idealAcceptClientConfirm_fresh_match {C : Finset (Fin 2)} {g : GhostState}
    (hinv : GhostInv C g) {sid : PAKESessionId} {sv : SimServerRec} {b₀ : PAKEKeyBundle}
    {tagC : List Bool} {rec0 : APAKESessionRecord (List Bool)}
    (hss : g.e.simServers sid = some sv) (hbn : sv.pakeBundle = some b₀)
    (hfs0 : g.e.fSessions (PAKESessionKey.mk 0 sid) = some rec0) (hst : sv.pakeStatus = .fresh)
    (hia : g.idealAcceptClientConfirm C sid sv b₀ tagC = true) :
    ∃ cl b₁ rec1 pw1, FreshConfirmMatch C g sid cl sv b₀ b₁ rec0 rec1 pw1 ∧ tagC = b₁.kcC := by
  obtain ⟨h0, _, ⟨r0, hf0, huid0, _, hfr0, _⟩, _⟩ := hinv.simSvr sid sv hss
  rw [hfs0, Option.some.injEq] at hf0
  subst hf0
  dsimp only [GhostState.idealAcceptClientConfirm] at hia
  simp only [hst] at hia
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp [h1] at hia
  · simp only [h1, ↓reduceIte] at hia
    cases hsc : g.e.simClients sid with
    | none => simp [hsc] at hia
    | some cl =>
      obtain ⟨_, ⟨rec1, pw1, hfs1, huid1, hpw1, _, hrec1_fr, _⟩, _⟩ := hinv.simCl sid cl hsc
      simp only [hsc, GhostState.clientPw, hfs1, hpw1, Option.bind_some] at hia
      cases hcb : cl.pakeBundle with
      | none => simp [hcb] at hia
      | some b₁ =>
        simp only [hcb, decide_eq_true_eq] at hia
        obtain ⟨hcl_fr, hcl_u, hcl_s, hcl_pw, htag⟩ := hia
        have hfm : g.isFreshMatch C sid = true := by
          unfold GhostState.isFreshMatch GhostState.clientPw
          simp only [h0, h1, or_self, ↓reduceIte, hss, hsc, hfs1, Option.bind_some, hpw1,
            hst, hbn, Option.isSome_some, hcl_fr, hcb, hcl_u, hcl_s, hcl_pw, and_self, decide_true]
        exact ⟨cl, b₁, rec1, pw1, ⟨h0, h1, hss, hbn, hst, hsc, hcb, hcl_fr, hcl_u.symm, hcl_s.symm,
          hfs0, huid0, hfr0 hst, hfs1, huid1, hpw1, hrec1_fr hcl_fr, hcl_pw, hfm⟩, htag⟩

private theorem FreshConfirmMatch.freshPartnerOutcome_client {C : Finset (Fin 2)} {g : GhostState}
    {sid : PAKESessionId} {cl : SimClientRec} {sv : SimServerRec} {b₀ b₁ : PAKEKeyBundle}
    {rec0 rec1 : APAKESessionRecord (List Bool)} {pw1 : List Bool}
    (m : FreshConfirmMatch C g sid cl sv b₀ b₁ rec0 rec1 pw1)
    (sc : PAKESessionId → Option SimClientRec) :
    ({ g.e with simClients := sc }).freshPartnerOutcome C 1 sid rec1 =
      match rec0.outcome with | some (APAKEOutput.key k) => some (.key k) | _ => none := by
  have hpw := m.hpw
  dsimp only [GhostState.regPw] at hpw
  simp only [EagerIdealState.freshPartnerOutcome, EagerIdealState.sessionPassword,
    show partner (1 : Fin 2) = 0 by decide, m.h0, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
    m.hfs0, m.hpw1, m.huid1, m.huid0, m.huid, m.hrec0_fr]
  rw [← m.huid, hpw]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  cases rec0.outcome with | none => rfl | some o => cases o <;> rfl

private theorem FreshConfirmMatch.freshPartnerOutcome_server {C : Finset (Fin 2)} {g : GhostState}
    {sid : PAKESessionId} {cl : SimClientRec} {sv : SimServerRec} {b₀ b₁ : PAKEKeyBundle}
    {rec0 rec1 : APAKESessionRecord (List Bool)} {pw1 : List Bool}
    (m : FreshConfirmMatch C g sid cl sv b₀ b₁ rec0 rec1 pw1)
    {pw0 : List Bool} {sf0 : SimFileRec} (hfile0 : g.e.files sv.uid = some (pw0, sf0))
    (ss : PAKESessionId → Option SimServerRec) :
    ({ g.e with simServers := ss }).freshPartnerOutcome C 0 sid rec0 =
      match rec1.outcome with | some (APAKEOutput.key k) => some (.key k) | _ => none := by
  have hpw_eq : pw0 = pw1 := by
    have hpw := m.hpw
    dsimp only [GhostState.regPw] at hpw
    rw [hfile0, Option.map_some, Option.some.injEq] at hpw
    exact hpw
  simp only [EagerIdealState.freshPartnerOutcome, EagerIdealState.sessionPassword,
    show partner (0 : Fin 2) = 1 by decide, m.h1, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
    m.hfs1, m.huid0, hfile0, Option.map_some, m.hpw1, hpw_eq, m.huid1, m.huid.symm, m.hrec1_fr,
    beq_self_eq_true, Bool.and_self]
  cases rec1.outcome with | none => rfl | some o => cases o <;> rfl

private theorem buildMidState_maps_of_confirm_update (C : Finset (Fin 2)) (g g' : GhostState)
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) (sid : PAKESessionId)
    (hrc : g'.e.roCache = g.e.roCache) (hfi : g'.e.files = g.e.files) (hfx : g'.fixedRO = g.fixedRO)
    (hfm : ∀ s', g'.isFreshMatch C s' = g.isFreshMatch C s')
    (hss_eq : ∀ s',
      (g'.e.simServers s').map (fun sv => (sv.uid, sv.salt, sv.pakeStatus, sv.pakeBundle)) =
      (g.e.simServers s').map (fun sv => (sv.uid, sv.salt, sv.pakeStatus, sv.pakeBundle)))
    (hsc_eq : ∀ s',
      (g'.e.simClients s').map (fun cl => (cl.uid, cl.salt, cl.pakeStatus, cl.pakeBundle)) =
      (g.e.simClients s').map (fun cl => (cl.uid, cl.salt, cl.pakeStatus, cl.pakeBundle)))
    (hfs_ne : ∀ p s', s' ≠ sid → g'.e.fSessions (.mk p s') = g.e.fSessions (.mk p s'))
    (hsh : g.isFreshMatch C sid = true →
      (match (g'.e.fSessions (.mk 0 sid)).bind APAKESessionRecord.outcome with
        | some (.key k) => k
        | _ => match (g'.e.fSessions (.mk 1 sid)).bind APAKESessionRecord.outcome with
          | some (.key k) => k | _ => (extras sid).1.key) =
      (match (g.e.fSessions (.mk 0 sid)).bind APAKESessionRecord.outcome with
        | some (.key k) => k
        | _ => match (g.e.fSessions (.mk 1 sid)).bind APAKESessionRecord.outcome with
          | some (.key k) => k | _ => (extras sid).1.key)) :
    (∀ s', g'.e.fSessions (.mk 0 s') = g.e.fSessions (.mk 0 s') →
      (buildMidState C g' roFn extras).servers s' = (buildMidState C g roFn extras).servers s') ∧
    (∀ o', (g'.e.fSessions (.mk 0 sid)).bind APAKESessionRecord.outcome = o' →
      (buildMidState C g' roFn extras).servers sid =
        ((buildMidState C g roFn extras).servers sid).map fun msv => { msv with outcome := o' }) ∧
    (∀ s', g'.e.fSessions (.mk 1 s') = g.e.fSessions (.mk 1 s') →
      (buildMidState C g' roFn extras).clients s' = (buildMidState C g roFn extras).clients s') ∧
    (∀ cl o', g.e.simClients sid = some cl →
      (g'.e.fSessions (.mk 1 sid)).map (fun r => (r.uid, r.password)) =
        (g.e.fSessions (.mk 1 sid)).map (fun r => (r.uid, r.password)) →
      (g'.e.fSessions (.mk 1 sid)).bind APAKESessionRecord.outcome = o' →
      (buildMidState C g' roFn extras).clients sid =
        ((buildMidState C g roFn extras).clients sid).map fun mcl =>
          { mcl with outcome := o' }) := by
  have hcb (s' : PAKESessionId) : (g'.e.simClients s').bind SimClientRec.pakeBundle =
      (g.e.simClients s').bind SimClientRec.pakeBundle := by
    have h := hsc_eq s'
    cases h1 : g'.e.simClients s' <;> cases h2 : g.e.simClients s' <;> simp_all
  have hsb (s' : PAKESessionId) : (g'.e.simServers s').bind SimServerRec.pakeBundle =
      (g.e.simServers s').bind SimServerRec.pakeBundle := by
    have h := hss_eq s'
    cases h1 : g'.e.simServers s' <;> cases h2 : g.e.simServers s' <;> simp_all
  have hsh_all (s' : PAKESessionId) (hfm_s : g.isFreshMatch C s' = true) :
      (match (g'.e.fSessions (.mk 0 s')).bind APAKESessionRecord.outcome with
        | some (.key k) => k
        | _ => match (g'.e.fSessions (.mk 1 s')).bind APAKESessionRecord.outcome with
          | some (.key k) => k | _ => (extras s').1.key) =
      (match (g.e.fSessions (.mk 0 s')).bind APAKESessionRecord.outcome with
        | some (.key k) => k
        | _ => match (g.e.fSessions (.mk 1 s')).bind APAKESessionRecord.outcome with
          | some (.key k) => k | _ => (extras s').1.key) := by
    rcases eq_or_ne s' sid with rfl | hne
    · exact hsh hfm_s
    · simp [hfs_ne 0 s' hne, hfs_ne 1 s' hne]
  have hsv_some (s' : PAKESessionId) (o' : Option (APAKEOutput (List Bool)))
      (ho' : (g'.e.fSessions (.mk 0 s')).bind APAKESessionRecord.outcome = o') :
      (buildMidState C g' roFn extras).servers s' =
        ((buildMidState C g roFn extras).servers s').map fun msv => { msv with outcome := o' } := by
    have h := hss_eq s'
    simp only [buildMidState, hrc, hfi, hfx, hfm, hcb]
    cases h1 : g'.e.simServers s' with
    | none => cases h2 : g.e.simServers s' <;> simp_all
    | some sv' =>
      cases h2 : g.e.simServers s' with
      | none => simp_all
      | some sv =>
        simp only [h1, h2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h ⊢
        rcases h with ⟨huid, hsalt, hst, hbn⟩
        simp only [huid, hsalt, hst, hbn]
        congr 1
        by_cases hfm_s : g.isFreshMatch C s' = true
        · have hk := hsh_all s' hfm_s
          simp only [hfm_s, ↓reduceIte]
          refine congrArg (Option.map · _) (funext fun _ => ?_)
          cases sv.pakeStatus <;> first | rfl | exact congrArg (PAKEKeyBundle.mk · _ _) hk
        · simp [hfm_s]
  have hcl_some (s' : PAKESessionId) (cl : SimClientRec) (o' : Option (APAKEOutput (List Bool)))
      (hc : g.e.simClients s' = some cl)
      (hf1 : (g'.e.fSessions (.mk 1 s')).map (fun r => (r.uid, r.password)) =
        (g.e.fSessions (.mk 1 s')).map (fun r => (r.uid, r.password)))
      (ho' : (g'.e.fSessions (.mk 1 s')).bind APAKESessionRecord.outcome = o') :
      (buildMidState C g' roFn extras).clients s' =
        ((buildMidState C g roFn extras).clients s').map fun mcl => { mcl with outcome := o' } := by
    have h := hsc_eq s'
    simp only [buildMidState, hrc, hfi, hfx, hfm, hsb, hc] at h ⊢
    cases hr1 : g'.e.fSessions (.mk 1 s') with
    | none => cases hr2 : g.e.fSessions (.mk 1 s') <;> simp_all
    | some r' =>
      cases hr2 : g.e.fSessions (.mk 1 s') with
      | none => simp_all
      | some r =>
        cases hc1 : g'.e.simClients s' with
        | none => simp_all
        | some cl' =>
          simp only [hr1, hr2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf1
          simp only [hc1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases hf1 with ⟨huid, hpw⟩
          rcases h with ⟨_, hsalt, hst, hbn⟩
          simp only [Option.map_some, Option.some.injEq, huid, hpw, hsalt, hst, hbn]
          congr 1
          · by_cases hfm_s : g.isFreshMatch C s' = true
            · have hk := hsh_all s' hfm_s
              simp only [hr1, hr2, Option.bind_some] at hk
              simp only [hfm_s, ↓reduceIte]
              refine congrArg (Option.map · _) (funext fun _ => ?_)
              cases cl.pakeStatus <;> first | rfl | exact congrArg (PAKEKeyBundle.mk · _ _) hk
            · simp [hfm_s]
          · simpa [hr1] using ho'
  refine ⟨fun s' hf0 => ?_, hsv_some sid, fun s' hf1 => ?_, hcl_some sid⟩
  · rw [hsv_some s' ((g.e.fSessions (.mk 0 s')).bind APAKESessionRecord.outcome) (by rw [hf0])]
    cases h : g.e.simServers s' <;> simp [buildMidState, h]
  · cases hc : g.e.simClients s' with
    | none =>
      have hc' : g'.e.simClients s' = none := by
        have h := hsc_eq s'
        cases h1 : g'.e.simClients s' <;> simp_all
      simp [buildMidState, hf1, hc, hc']
    | some cl =>
      rw [hcl_some s' cl ((g.e.fSessions (.mk 1 s')).bind APAKESessionRecord.outcome) hc
        (by rw [hf1]) (by rw [hf1])]
      cases h : g.e.fSessions (.mk 1 s') <;> simp [buildMidState, hc, h]

private def ghostAfterServerConfirm (C : Finset (Fin 2)) (g : GhostState) (sid : PAKESessionId)
    (cl : SimClientRec) (rec1 : APAKESessionRecord (List Bool)) (tagS : List Bool)
    (b₁ : PAKEKeyBundle) (out : APAKEOutput (List Bool)) : GhostState :=
  { g with
    e := { g.e with
      simClients := Function.update g.e.simClients sid (some { cl with confirmed := true })
      fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 1 sid)
        (some { rec1 with outcome := some out }) }
    blindTagS := if (cl.pakeStatus != .compromised &&
        !g.idealAcceptServerConfirm C sid cl b₁ tagS) then (sid, tagS) :: g.blindTagS
      else g.blindTagS }

private def ghostAfterClientConfirm (C : Finset (Fin 2)) (g : GhostState) (sid : PAKESessionId)
    (sv : SimServerRec) (rec0 : APAKESessionRecord (List Bool)) (tagC : List Bool)
    (b₀ : PAKEKeyBundle) (out : APAKEOutput (List Bool)) : GhostState :=
  { g with
    e := { g.e with
      simServers := Function.update g.e.simServers sid (some { sv with confirmed := true })
      fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 0 sid)
        (some { rec0 with outcome := some out }) }
    blindTagC := if (sv.pakeStatus != .compromised &&
        !g.idealAcceptClientConfirm C sid sv b₀ tagC) then (sid, tagC) :: g.blindTagC
      else g.blindTagC }

private theorem ghostStep_confirm_fresh_reject_core {α β : Type} {cOther : Prop} [Decidable cOther]
    (keyLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (p : Fin 2)
    (eMarked : EagerIdealState) (rec : APAKESessionRecord (List Bool))
    (hfs : eMarked.fSessions (PAKESessionKey.mk p sid) = some rec)
    (hout : rec.outcome = none) (hfr : rec.status = .fresh)
    (acc : Bool) (optPartner : Option β) (getStatus : β → PAKEStatus) (getUid : β → APAKEUserId)
    (getSalt : β → List Bool) (getBundle : β → Option PAKEKeyBundle)
    (getKc : PAKEKeyBundle → List Bool) (myUid : APAKEUserId) (mySalt tag : List Bool)
    (hacc_eq : acc = (optPartner.bind fun r => (getBundle r).map fun b =>
      decide (getStatus r = .fresh ∧ getUid r = myUid ∧ getSalt r = mySalt ∧ tag = getKc b)).getD
        false)
    (wrap : EagerIdealState → α)
    (hfpo : ¬cOther → ∀ r b, optPartner = some r → getBundle r = some b →
      getStatus r = .fresh → getUid r = myUid → getSalt r = mySalt → tag = getKc b →
      eMarked.freshPartnerOutcome C p sid rec = some .abort) :
    (if (if cOther then false else acc) then eMarked.applyNewKey keyLen κ C sid p none
      else PMF.pure (eMarked.applyAbort sid p)).map wrap =
      PMF.pure (wrap { eMarked with
        fSessions := Function.update eMarked.fSessions
          (PAKESessionKey.mk p sid) (some { rec with outcome := some .abort }) }) := by
  have hab : eMarked.applyAbort sid p = { eMarked with
      fSessions := Function.update eMarked.fSessions (PAKESessionKey.mk p sid)
        (some { rec with outcome := some .abort }) } := by
    simp [EagerIdealState.applyAbort, hfs, hout]
  by_cases hc : cOther
  · simp [hc, PMF.pure_map, hab]
  · rw [hacc_eq]
    cases hp : optPartner with
    | none => simp [hc, PMF.pure_map, hab]
    | some r => cases hb : getBundle r with
      | none => simp [hc, hb, PMF.pure_map, hab]
      | some b =>
        by_cases hpr :
            getStatus r = .fresh ∧ getUid r = myUid ∧ getSalt r = mySalt ∧ tag = getKc b
        · have hnk : eMarked.applyNewKey keyLen κ C sid p none =
              PMF.pure (eMarked.applyAbort sid p) := by
            simp [EagerIdealState.applyNewKey, EagerIdealState.applyAbort, hfs, hout, hfr,
              hfpo hc r b hp hb hpr.1 hpr.2.1 hpr.2.2.1 hpr.2.2.2]
          simp [hnk, PMF.pure_map, hab]
        · simp [hc, hb, hpr, PMF.pure_map, hab]

open GhostState EagerIdealState in
private theorem ghostStep_deliverServerConfirm_fresh_reject (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (tagS : List Bool) (g : GhostState)
    (hinv : GhostInv C g) (h1 : (1 : Fin 2) ∉ C) (cl : SimClientRec) (b₁ : PAKEKeyBundle)
    (rec1 : APAKESessionRecord (List Bool)) (pw1 : List Bool)
    (hsc : g.e.simClients sid = some cl) (hconf : cl.confirmed = false)
    (hbn : cl.pakeBundle = some b₁) (hst : cl.pakeStatus = .fresh)
    (hfs1 : g.e.fSessions (PAKESessionKey.mk 1 sid) = some rec1) (huid1 : rec1.uid = cl.uid)
    (hpw1 : rec1.password = some pw1) (hrec1_out : rec1.outcome = none)
    (hfr1 : rec1.status = .fresh) (hia : g.idealAcceptServerConfirm C sid cl b₁ tagS = false) :
    ghostStep saltLen outLen keyLen kcLen κ C
      (.inr (.inr (.outer (.deliverServerConfirm sid tagS)))) g =
    PMF.pure (.inr (.inl (.ack true)),
      { g with
        e := { g.e with
          simClients := Function.update g.e.simClients sid (some { cl with confirmed := true })
          fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 1 sid)
            (some { rec1 with outcome := some .abort }) }
        blindTagS := (sid, tagS) :: g.blindTagS }) := by
  simp only [ghostStep, h1, ↓reduceIte, hsc, hconf, Bool.false_eq_true, hbn, hst, hia,
    Bool.not_false, Bool.and_self, show (PAKEStatus.fresh != .compromised) = true by decide]
  refine ghostStep_confirm_fresh_reject_core (cOther := (0 : Fin 2) ∈ C) keyLen κ C sid 1
    { g.e with
      simClients := Function.update g.e.simClients sid
        (some { cl with pakeStatus := .fresh, pakeBundle := some b₁, confirmed := true }) }
    rec1 hfs1 hrec1_out hfr1 _ (g.e.simServers sid) SimServerRec.pakeStatus SimServerRec.uid
    SimServerRec.salt SimServerRec.pakeBundle PAKEKeyBundle.kcS cl.uid cl.salt tagS ?_ _
    fun h0 sv b₀ hss hsb hsv_fr hsv_u hsv_s htag => ?_
  · rcases g.e.simServers sid with _ | ⟨_, _, _, _ | _, _⟩ <;> rfl
  · obtain ⟨_, _, ⟨rec0, hfs0, huid0, _, hrec0_fr, _⟩, _⟩ := hinv.simSvr sid sv hss
    have hpw_ne : (g.e.files cl.uid).map Prod.fst ≠ some pw1 := fun heq => by
      simp [idealAcceptServerConfirm, clientPw, regPw, *] at hia
    simp [freshPartnerOutcome, sessionPassword, partner, hrec0_fr hsv_fr, *]

open GhostState EagerIdealState in
private theorem ghostStep_deliverClientConfirm_fresh_reject (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (tagC : List Bool) (g : GhostState)
    (hinv : GhostInv C g) (h0 : (0 : Fin 2) ∉ C) (sv : SimServerRec) (b₀ : PAKEKeyBundle)
    (pw0 : List Bool) (sf0 : SimFileRec) (rec0 : APAKESessionRecord (List Bool))
    (hss : g.e.simServers sid = some sv) (hfile0 : g.e.files sv.uid = some (pw0, sf0))
    (hconf : sv.confirmed = false) (hbn : sv.pakeBundle = some b₀) (hst : sv.pakeStatus = .fresh)
    (hfs0 : g.e.fSessions (PAKESessionKey.mk 0 sid) = some rec0) (huid0 : rec0.uid = sv.uid)
    (hrec0_out : rec0.outcome = none) (hfr0 : rec0.status = .fresh)
    (hia : g.idealAcceptClientConfirm C sid sv b₀ tagC = false) :
    ghostStep saltLen outLen keyLen kcLen κ C
      (.inr (.inr (.outer (.deliverClientConfirm sid tagC)))) g =
    PMF.pure (.inr (.inl (.ack true)),
      { g with
        e := { g.e with
          simServers := Function.update g.e.simServers sid (some { sv with confirmed := true })
          fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 0 sid)
            (some { rec0 with outcome := some .abort }) }
        blindTagC := (sid, tagC) :: g.blindTagC }) := by
  simp only [ghostStep, h0, ↓reduceIte, hss, hconf, Bool.false_eq_true, hbn, hst, hia,
    Bool.not_false, Bool.and_self, show (PAKEStatus.fresh != .compromised) = true by decide]
  refine ghostStep_confirm_fresh_reject_core (cOther := (1 : Fin 2) ∈ C) keyLen κ C sid 0
    { g.e with
      simServers := Function.update g.e.simServers sid
        (some { sv with pakeStatus := .fresh, pakeBundle := some b₀, confirmed := true }) }
    rec0 hfs0 hrec0_out hfr0 _ (g.e.simClients sid) SimClientRec.pakeStatus SimClientRec.uid
    SimClientRec.salt SimClientRec.pakeBundle PAKEKeyBundle.kcC sv.uid sv.salt tagC ?_ _
    fun h1 cl b₁ hsc hcb hcl_fr hcl_u hcl_s htag => ?_
  · rcases g.e.simClients sid with _ | ⟨_, _, _, _ | _, _⟩ <;> rfl
  · obtain ⟨_, ⟨rec1, pw1, hfs1, huid1, hpw1, _, hrec1_fr, _⟩, _⟩ := hinv.simCl sid cl hsc
    have hne : pw1 ≠ pw0 := fun heq => by
      simp [idealAcceptClientConfirm, clientPw, regPw, *] at hia
    simp [freshPartnerOutcome, sessionPassword, partner, hrec1_fr hcl_fr, *]

private theorem g2Relate_comm_confirm_cases (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (q : PAKEtoAPAKENetQ) (sid : PAKESessionId) (g : GhostState)
    (hinv : GhostInv C g)
    (confirmed : Bool) (status : PAKEStatus) (bundle : Option PAKEKeyBundle) (tag : List Bool)
    (kcOf : PAKEKeyBundle → List Bool) (iaOf : PAKEKeyBundle → Bool)
    (partnerOut : Option (APAKEOutput (List Bool)))
    (mkG : PAKEKeyBundle → APAKEOutput (List Bool) → GhostState)
    (hact_sid : bundle.isSome = true → sid ∈ g.activeSids)
    (hconfT : confirmed = true →
      ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q))) g =
        PMF.pure (.inr (.inl (.ack false)), g) ∧
      ∀ roFn extras, midStep false saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q)))
        (buildMidState C g roFn extras) =
        PMF.pure (.inr (.inl (.ack false)), buildMidState C g roFn extras))
    (hbnN : confirmed = false → bundle = none →
      ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q))) g =
        PMF.pure (.inr (.inl (.ack false)), g) ∧
      ∀ roFn extras, midStep false saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q)))
        (buildMidState C g roFn extras) =
        PMF.pure (.inr (.inl (.ack false)), buildMidState C g roFn extras))
    (hpend : ∀ b out, (mkG b out).pendingRO = g.pendingRO)
    (hact : ∀ b out, (mkG b out).activeSids = g.activeSids)
    (hinv_step : ∀ a g', (a, g') ∈ (ghostStep saltLen outLen keyLen kcLen κ C
      (.inr (.inr (.outer q))) g).support → GhostInv C g')
    (hmid : confirmed = false → ∀ b, bundle = some b → ∀ out roFn extras,
      out = confirmWantOut (iaOf b) status b.key partnerOut (extras sid).1.key →
      GhostInv C (mkG b out) →
      midStep false saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q)))
        (buildMidState C g roFn extras) =
        PMF.pure (.inr (.inl (.ack true)), buildMidState C (mkG b out) roFn extras))
    (hnonfresh : confirmed = false → ∀ b, bundle = some b → status ≠ .fresh →
      iaOf b = (decide (status = .compromised) && decide (tag = kcOf b)) ∧
      ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q))) g =
        PMF.pure (.inr (.inl (.ack true)),
          mkG b (if status = .compromised ∧ tag = kcOf b then .key b.key else .abort)))
    (hfresh_neg : confirmed = false → ∀ b, bundle = some b → status = .fresh →
      iaOf b = false → ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q))) g =
        PMF.pure (.inr (.inl (.ack true)), mkG b .abort))
    (hfresh_pos : confirmed = false → ∀ b, bundle = some b → status = .fresh →
      iaOf b = true →
      (∀ k, (mkG b (.key k)).isFreshMatch C sid = true) ∧
      (∀ k, (∃ k', ((mkG b (.key k)).e.fSessions (.mk 0 sid)).bind APAKESessionRecord.outcome =
          some (.key k')) ∨
        (∃ k', ((mkG b (.key k)).e.fSessions (.mk 1 sid)).bind APAKESessionRecord.outcome =
          some (.key k'))) ∧
      ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q))) g =
        (match (generalizing := false) partnerOut with
          | some (.key k) => PMF.pure (mkG b (.key k))
          | _ => (BitString.uniformList (keyLen κ)).map fun k => mkG b (.key k)).map
          (.inr (.inl (.ack true)), ·)) :
    (ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q)))) := by
  cases hcf : confirmed with
  | true =>
    rw [(hconfT hcf).1]
    exact g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl
      fun roFn _ ex _ => (hconfT hcf).2 roFn ex
  | false =>
    cases hbn : bundle with
    | none =>
      rw [(hbnN hcf hbn).1]
      exact g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl
        fun roFn _ ex _ => (hbnN hcf hbn).2 roFn ex
    | some b =>
      have hdet (out : APAKEOutput (List Bool))
          (hgs : ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q))) g =
            PMF.pure (.inr (.inl (.ack true)), mkG b out))
          (hout : ∀ ex : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle,
            out = confirmWantOut (iaOf b) status b.key partnerOut (ex sid).1.key) :=
        g2Relate_comm_confirm_det saltLen outLen keyLen kcLen κ C q g (mkG b out) hgs
          (hpend b out) (hact b out)
          (hinv_step (.inr (.inl (.ack true))) (mkG b out) (by simp [hgs]))
          fun roFn ex hinv' => hmid hcf b hbn out roFn ex (hout ex) hinv'
      by_cases hst : status = .fresh
      · cases hia : iaOf b with
        | true =>
          obtain ⟨hfm', hkey', hgs_eq⟩ := hfresh_pos hcf b hbn hst hia
          by_cases hpk : ∃ k0, partnerOut = some (.key k0)
          · obtain ⟨k0, hpo⟩ := hpk
            rw [hpo, PMF.pure_map] at hgs_eq
            exact hdet (.key k0) hgs_eq fun _ => by simp [confirmWantOut, hia, hst, hpo]
          · obtain ⟨hgs, hout_r⟩ :
                (ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer q))) g =
                  (BitString.uniformList (keyLen κ)).map fun k =>
                    (.inr (.inl (.ack true)), mkG b (.key k))) ∧
                ∀ k, confirmWantOut true .fresh b.key partnerOut k = .key k := by
              rcases hpo : partnerOut with _ | (k0 | _)
              · exact ⟨by simpa only [hpo, PMF.map_comp, Function.comp_def] using hgs_eq,
                  fun _ => rfl⟩
              · exact absurd ⟨k0, hpo⟩ hpk
              · exact ⟨by simpa only [hpo, PMF.map_comp, Function.comp_def] using hgs_eq,
                  fun _ => rfl⟩
            rw [hgs]
            dsimp only [g2Relate]
            simp only [hpend, hact, pmf_norm, Function.comp_def]
            rw [PMF.bind_comm]
            refine PMF.bind_congr_on_support _ _ _ fun roFn _ => ?_
            simp_rw [sampleSessionExtras_pull keyLen kcLen κ g.activeSids hinv.nodupActive sid
              (hact_sid (by simp [hbn]))]
            simp only [pmf_norm, Function.comp_def]
            let body (ex0 : PAKEKeyBundle) (k : List Bool) :
                PMF (PAKEtoAPAKELocalExecSpec (.inr (.inr (.outer q))) × MidState) :=
              (sampleKeyBundle keyLen kcLen κ).eval.bind fun ex1 =>
                (sampleSessionExtras keyLen kcLen κ (g.activeSids.filter (· != sid))).bind
                  fun fRest => PMF.pure (.inr (.inl (.ack true)), buildMidState C (mkG b (.key k))
                    roFn (Function.update fRest sid (ex0, ex1)))
            have hswap : ((BitString.uniformList (keyLen κ)).bind fun k =>
                (sampleKeyBundle keyLen kcLen κ).eval.bind fun ex0 => body ex0 k) =
                (sampleKeyBundle keyLen kcLen κ).eval.bind fun ex0 => body ex0 ex0.key := by
              rw [PMF.bind_comm,
                show ((sampleKeyBundle keyLen kcLen κ).eval.bind fun ex0 =>
                    (BitString.uniformList (keyLen κ)).bind fun k => body ex0 k) =
                    (((sampleKeyBundle keyLen kcLen κ).eval.bind fun ex0 =>
                      (BitString.uniformList (keyLen κ)).map fun k => (ex0, k)).bind
                      fun p => body p.1 p.2) by simp only [pmf_norm, Function.comp_def],
                sampleKeyBundle_swap_key]
              simp only [pmf_norm, Function.comp_def]
              refine PMF.bind_congr_on_support _ _ _ fun ex0 _ => ?_
              trans ((BitString.uniformList (keyLen κ)).bind fun _ => body ex0 ex0.key)
              · refine PMF.bind_congr_on_support _ _ _ fun k _ =>
                  PMF.bind_congr_on_support _ _ _ fun ex1 _ =>
                  PMF.bind_congr_on_support _ _ _ fun fRest _ => by
                  congr 2
                  exact buildMidState_extras_fst_key_indep C _ roFn fRest sid ex0 ex1 k
                    (hfm' ex0.key) (hkey' ex0.key)
              · exact PMF.bind_const _ _
            refine hswap.trans (PMF.bind_congr_on_support _ _ _ fun ex0 hex0 =>
              PMF.bind_congr_on_support _ _ _ fun ex1 _ =>
              PMF.bind_congr_on_support _ _ _ fun fRest _ => ?_)
            have hk_supp : ex0.key ∈ (BitString.uniformList (keyLen κ)).support := by
              rw [eval_sampleKeyBundle] at hex0
              supp_cases hex0
              assumption
            exact (hmid hcf b hbn (.key ex0.key) roFn (Function.update fRest sid (ex0, ex1))
              (by simpa only [hia, hst, Function.update_self] using (hout_r ex0.key).symm)
              (hinv_step _ _ (by
                rw [hgs, PMF.mem_support_map_iff]
                exact ⟨ex0.key, hk_supp, rfl⟩))).symm
        | false =>
          exact hdet .abort (hfresh_neg hcf b hbn hst hia) fun _ => by
            simp [confirmWantOut, hia]
      · obtain ⟨hia, hgs⟩ := hnonfresh hcf b hbn hst
        exact hdet _ hgs fun _ => by cases hst' : status <;> simp_all [confirmWantOut]

private theorem outcome_none_of_confirmed_false {α : Type} {c : Bool} {o : Option α}
    (hconf : c = true ↔ o.isSome = true) (hcf : c = false) : o = none := by
  cases o <;> simp_all

open EagerIdealState GhostState Function in
/-- Exact commutation between `ghostStep` and `midStep false` on `deliverServerConfirm`. -/
theorem g2Relate_comm_deliverServerConfirm (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (tagS : List Bool)
    (g : GhostState) (hinv : GhostInv C g) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.outer (.deliverServerConfirm sid tagS)))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.outer (.deliverServerConfirm sid tagS))))) := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · simpa [ghostStep, h1] using g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl
      fun _ _ _ _ => by simp [midStep, midStepOuterNet, h1]
  · cases hsc : g.e.simClients sid with
    | none =>
      simpa [ghostStep, h1, hsc] using g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl
        fun _ _ _ _ => by
          dsimp only [midStep, midStepOuterNet, buildMidState]
          cases g.e.fSessions (PAKESessionKey.mk 1 sid) <;> simp [h1, hsc]
    | some cl =>
      obtain ⟨_, ⟨rec1, pw1, hfs1, huid1, hpw1, _, hfr1, hcomp1, hconf1, _⟩, hact1⟩ :=
        hinv.simCl sid cl hsc
      have hrec1_out := outcome_none_of_confirmed_false hconf1
      refine g2Relate_comm_confirm_cases saltLen outLen keyLen kcLen κ C _ sid g hinv
        cl.confirmed cl.pakeStatus cl.pakeBundle tagS PAKEKeyBundle.kcS
        (fun b₁ => g.idealAcceptServerConfirm C sid cl b₁ tagS)
        ((g.e.fSessions (.mk 0 sid)).bind APAKESessionRecord.outcome)
        (ghostAfterServerConfirm C g sid cl rec1 tagS) hact1
        (fun hcf => ⟨by simp [ghostStep, h1, hsc, hcf], fun _ _ => by
          simp [midStep, midStepOuterNet, buildMidState, h1, hfs1, hsc, Option.isNone_iff_eq_none,
            Option.isSome_iff_ne_none.mp (hconf1.mp hcf)]⟩)
        (fun hcf hbn => ⟨by simp [ghostStep, h1, hsc, hcf, hbn], fun _ _ => by
          simp [midStep, midStepOuterNet, buildMidState, h1, hfs1, hsc, hrec1_out hcf, hbn]⟩)
        (fun _ _ => rfl) (fun _ _ => rfl)
        (ghostStep_deliverServerConfirm_inv saltLen outLen keyLen kcLen κ C sid tagS g hinv)
        (fun hcf b₁ hbn out roFn ex hout hinv' => ?_)
        (fun hcf b₁ hbn hst => ?_)
        (fun hcf b₁ hbn hst hia => by
          simpa [ghostAfterServerConfirm, hst, hia] using
            ghostStep_deliverServerConfirm_fresh_reject saltLen outLen keyLen kcLen κ C sid tagS g
              hinv h1 cl b₁ rec1 pw1 hsc hcf hbn hst hfs1 huid1 hpw1 (hrec1_out hcf) (hfr1 hst) hia)
        fun hcf b₁ hbn hst hia => ?_
      · obtain ⟨mcl, hmcl⟩ : ∃ m, (buildMidState C g roFn ex).clients sid = some m :=
          Option.isSome_iff_exists.mp (by simp [buildMidState, hfs1, hsc])
        have hmcl_def := hmcl
        simp only [buildMidState, hfs1, hsc, Option.map_some, Option.some.injEq] at hmcl_def
        obtain ⟨mb₁, hmb⟩ := Option.isSome_iff_exists.mp
          (show mcl.pakeBundle.isSome = true from hmcl_def ▸ by simp [hbn])
        have hmb_def : _ = some mb₁ := hmcl_def ▸ hmb
        obtain ⟨hsv_ne, _, hcl_ne, hcl_upd⟩ := buildMidState_maps_of_confirm_update C g
          (ghostAfterServerConfirm C g sid cl rec1 tagS b₁ out) roFn ex sid rfl rfl rfl
          (isFreshMatch_of_update_client_confirm C g sid cl hsc rec1 hfs1 out _)
          (fun _ => rfl) (fun s' => by by_cases h : s' = sid <;> simp [ghostAfterServerConfirm, h,
            hsc])
          (fun p s' hne => by simp [ghostAfterServerConfirm, PAKESessionKey.mk.injEq, hne])
          fun hfm => by
            obtain ⟨_, cl', hcl', hfr, _⟩ := isFreshMatch_status hfm
            simpa [ghostAfterServerConfirm, hfs1, hrec1_out hcf, PAKESessionKey.mk.injEq] using
              (confirm_sharedKey_eq _ (ex sid).1.key b₁.key _ out
                (by simpa [Option.some.inj (hsc.symm.trans hcl') ▸ hfr] using hout)).1
        obtain ⟨hst_eq, hout_mb⟩ := confirm_bad_and_out_eq C g
          (ghostAfterServerConfirm C g sid cl rec1 tagS b₁ out) hinv hinv' roFn ex _
          (update (buildMidState C g roFn ex).clients sid (some { mcl with outcome := some out }))
          (funext fun s' => hsv_ne s' (by simp [ghostAfterServerConfirm, PAKESessionKey.mk.injEq]))
          (funext fun s' => by
            rcases eq_or_ne s' sid with rfl | hne
            · rw [update_self, hcl_upd cl (some out) hsc (by simp [ghostAfterServerConfirm, hfs1])
                (by simp [ghostAfterServerConfirm]), hmcl]
              rfl
            · rw [update_of_ne hne, hcl_ne s'
                (by simp [ghostAfterServerConfirm, PAKESessionKey.mk.injEq, hne])])
          (fun _ => rfl) (fun s' => by by_cases h : s' = sid <;> simp [h, hmcl])
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ cl.pakeStatus _ sid b₁ mb₁ PAKEKeyBundle.kcS tagS
          false _ out hout (by simp [ghostAfterServerConfirm]) rfl (by simp [hmcl, hmb])
          (fun hst => ⟨Eq.symm (by simpa [hst, hbn] using hmb_def),
            by simp [idealAcceptServerConfirm, hst]⟩)
          (fun hst => by simp [idealAcceptServerConfirm, hst]) fun hst ha => by
            obtain ⟨_, _, _, m, ht⟩ :=
              idealAcceptServerConfirm_fresh_match hinv hsc hbn hfs1 hpw1 hst ha
            simp only [hbn, Option.map_some, hst, m.hfm, ↓reduceIte, m.hss, Option.bind_some,
              m.hsb, Option.elim_some, hrec1_out hcf, Option.some.injEq] at hmb_def
            exact ⟨hmb_def ▸ ht.symm, congrArg PAKEKeyBundle.key hmb_def.symm⟩
        simp only [midStep, midStepOuterNet, h1, ↓reduceIte, hmcl,
          show mcl.salt = some cl.salt from hmcl_def ▸ rfl,
          show mcl.outcome = none from hmcl_def ▸ hrec1_out hcf, Option.isNone_none, hmb,
          buildMidState_idealAcceptServerConfirm C g hinv roFn ex sid cl b₁ tagS hsc hbn mcl mb₁
            hmcl hmb, Bool.false_eq_true, ← hout_mb]
        congr 2
        simpa [show mcl.salt = some cl.salt from hmcl_def ▸ rfl, hmb] using hst_eq
      · cases h : cl.pakeStatus with
        | fresh => exact absurd h hst
        | interrupted => simp [idealAcceptServerConfirm, ghostStep, h1, hsc, hcf, hbn, h,
            applyAbort, hfs1, hrec1_out hcf, ghostAfterServerConfirm]
        | compromised =>
          by_cases htag : tagS = b₁.kcS <;>
            simp [idealAcceptServerConfirm, ghostStep, h1, hsc, hcf, hbn, h, htag, applyNewKey,
              applyAbort, hfs1, hrec1_out hcf, hcomp1 h, PMF.pure_map, ghostAfterServerConfirm]
      · obtain ⟨sv, b₀, rec0, m, htag⟩ :=
          idealAcceptServerConfirm_fresh_match hinv hsc hbn hfs1 hpw1 hst hia
        refine ⟨fun _ =>
            (isFreshMatch_of_update_client_confirm C g sid cl hsc rec1 hfs1 _ _ _).trans m.hfm,
          fun k => Or.inr ⟨k, by simp [ghostAfterServerConfirm]⟩, ?_⟩
        simp only [ghostStep, h1, ↓reduceIte, hsc, hcf, Bool.false_eq_true, hbn, hst, m.h0, m.hss,
          m.hsb, m.hsv_fr, m.huid, m.hsalt, htag, and_self, decide_true, applyNewKey, hfs1,
          hrec1_out hcf, Option.isSome_none, hfr1 hst, m.freshPartnerOutcome_client, m.hfs0,
          Option.bind_some]
        rcases rec0.outcome with _ | (_ | _) <;>
          simp [ghostAfterServerConfirm, hst, htag ▸ hia, hbn, hfr1 hst, PMF.map_comp, comp_def,
            PMF.pure_map]

open EagerIdealState GhostState Function in
/-- Exact commutation between `ghostStep` and `midStep false` on `deliverClientConfirm`. -/
theorem g2Relate_comm_deliverClientConfirm (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (tagC : List Bool)
    (g : GhostState) (hinv : GhostInv C g) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.outer (.deliverClientConfirm sid tagC)))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.outer (.deliverClientConfirm sid tagC))))) := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · simpa [ghostStep, h0] using g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl
      fun _ _ _ _ => by simp [midStep, midStepOuterNet, h0]
  · cases hss : g.e.simServers sid with
    | none =>
      simpa [ghostStep, h0, hss] using g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl
        fun _ _ _ _ => by simp [midStep, midStepOuterNet, buildMidState, h0, hss]
    | some sv =>
      obtain ⟨_, ⟨pw0, sf0, hfile0, _⟩, ⟨rec0, hfs0, huid0, _, hfr0, hcomp0, hconf0, _⟩, hact0⟩ :=
        hinv.simSvr sid sv hss
      have hrec0_out := outcome_none_of_confirmed_false hconf0
      refine g2Relate_comm_confirm_cases saltLen outLen keyLen kcLen κ C _ sid g hinv
        sv.confirmed sv.pakeStatus sv.pakeBundle tagC PAKEKeyBundle.kcC
        (fun b₀ => g.idealAcceptClientConfirm C sid sv b₀ tagC)
        ((g.e.fSessions (.mk 1 sid)).bind APAKESessionRecord.outcome)
        (ghostAfterClientConfirm C g sid sv rec0 tagC) hact0
        (fun hcf => ⟨by simp [ghostStep, h0, hss, hcf], fun _ _ => by
          simp [midStep, midStepOuterNet, buildMidState, h0, hss, hfs0, Option.isNone_iff_eq_none,
            Option.isSome_iff_ne_none.mp (hconf0.mp hcf)]⟩)
        (fun hcf hbn => ⟨by simp [ghostStep, h0, hss, hcf, hbn], fun _ _ => by
          simp [midStep, midStepOuterNet, buildMidState, h0, hss, hfs0, hrec0_out hcf, hbn]⟩)
        (fun _ _ => rfl) (fun _ _ => rfl)
        (ghostStep_deliverClientConfirm_inv saltLen outLen keyLen kcLen κ C sid tagC g hinv)
        (fun hcf b₀ hbn out roFn ex hout hinv' => ?_)
        (fun hcf b₀ hbn hst => ?_)
        (fun hcf b₀ hbn hst hia => by
          simpa [ghostAfterClientConfirm, hst, hia] using
            ghostStep_deliverClientConfirm_fresh_reject saltLen outLen keyLen kcLen κ C sid tagC g
              hinv h0 sv b₀ pw0 sf0 rec0 hss hfile0 hcf hbn hst hfs0 huid0 (hrec0_out hcf)
              (hfr0 hst) hia)
        fun hcf b₀ hbn hst hia => ?_
      · obtain ⟨msv, hmsv⟩ : ∃ m, (buildMidState C g roFn ex).servers sid = some m :=
          Option.isSome_iff_exists.mp (by simp [buildMidState, hss])
        have hmsv_def := hmsv
        simp only [buildMidState, hss, Option.map_some, Option.some.injEq] at hmsv_def
        obtain ⟨mb₀, hmb⟩ := Option.isSome_iff_exists.mp
          (show msv.pakeBundle.isSome = true from hmsv_def ▸ by simp [hbn])
        have hmb_def : _ = some mb₀ := hmsv_def ▸ hmb
        obtain ⟨hsv_ne, hsv_upd, hcl_ne, _⟩ := buildMidState_maps_of_confirm_update C g
          (ghostAfterClientConfirm C g sid sv rec0 tagC b₀ out) roFn ex sid rfl rfl rfl
          (isFreshMatch_of_update_server_confirm C g sid sv hss rec0 hfs0 out _)
          (fun s' => by by_cases h : s' = sid <;> simp [ghostAfterClientConfirm, h, hss])
          (fun _ => rfl)
          (fun p s' hne => by simp [ghostAfterClientConfirm, PAKESessionKey.mk.injEq, hne])
          fun hfm => by
            obtain ⟨⟨sv', hsv', hfr, _⟩, _⟩ := isFreshMatch_status hfm
            simpa [ghostAfterClientConfirm, hfs0, hrec0_out hcf, PAKESessionKey.mk.injEq] using
              (confirm_sharedKey_eq _ (ex sid).1.key b₀.key _ out
                (by simpa [Option.some.inj (hss.symm.trans hsv') ▸ hfr] using hout)).2
        obtain ⟨hst_eq, hout_mb⟩ := confirm_bad_and_out_eq C g
          (ghostAfterClientConfirm C g sid sv rec0 tagC b₀ out) hinv hinv' roFn ex
          (update (buildMidState C g roFn ex).servers sid (some { msv with outcome := some out })) _
          (funext fun s' => by
            rcases eq_or_ne s' sid with rfl | hne
            · rw [update_self, hsv_upd (some out) (by simp [ghostAfterClientConfirm]), hmsv]
              rfl
            · rw [update_of_ne hne, hsv_ne s'
                (by simp [ghostAfterClientConfirm, PAKESessionKey.mk.injEq, hne])])
          (funext fun s' => hcl_ne s' (by simp [ghostAfterClientConfirm, PAKESessionKey.mk.injEq]))
          (fun s' => by by_cases h : s' = sid <;> simp [h, hmsv]) (fun _ => rfl)
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ sv.pakeStatus _ sid b₀ mb₀ PAKEKeyBundle.kcC tagC
          true _ out hout rfl (by simp [ghostAfterClientConfirm]) (by simp [hmsv, hmb])
          (fun hst => ⟨Eq.symm (by simpa [hst, hbn] using hmb_def),
            by simp [idealAcceptClientConfirm, hst]⟩)
          (fun hst => by simp [idealAcceptClientConfirm, hst]) fun hst ha => by
            obtain ⟨_, _, _, _, m, htag⟩ :=
              idealAcceptClientConfirm_fresh_match hinv hss hbn hfs0 hst ha
            simp only [hbn, Option.map_some, hst, m.hfm, ↓reduceIte, m.hsc, Option.bind_some,
              m.hcb, Option.elim_some, hfs0, hrec0_out hcf, Option.some.injEq] at hmb_def
            exact ⟨hmb_def ▸ htag.symm, congrArg PAKEKeyBundle.key hmb_def.symm⟩
        simp only [midStep, midStepOuterNet, h0, ↓reduceIte, hmsv,
          show msv.outcome = none from hmsv_def ▸ by simp [hfs0, hrec0_out hcf], Option.isNone_none,
          hmb, buildMidState_idealAcceptClientConfirm C g hinv roFn ex sid sv b₀ tagC hss hbn msv
            mb₀ hmsv hmb, Bool.false_eq_true, ← hout_mb]
        congr 2
        simpa [hmb] using hst_eq
      · cases h : sv.pakeStatus with
        | fresh => exact absurd h hst
        | interrupted => simp [idealAcceptClientConfirm, ghostStep, h0, hss, hcf, hbn, h,
            applyAbort, hfs0, hrec0_out hcf, ghostAfterClientConfirm]
        | compromised =>
          by_cases htag : tagC = b₀.kcC <;>
            simp [idealAcceptClientConfirm, ghostStep, h0, hss, hcf, hbn, h, htag, applyNewKey,
              applyAbort, hfs0, hrec0_out hcf, hcomp0 h, PMF.pure_map, ghostAfterClientConfirm]
      · obtain ⟨cl, b₁, rec1, _, m, htag⟩ :=
          idealAcceptClientConfirm_fresh_match hinv hss hbn hfs0 hst hia
        refine ⟨fun _ =>
            (isFreshMatch_of_update_server_confirm C g sid sv hss rec0 hfs0 _ _ _).trans m.hfm,
          fun k => Or.inl ⟨k, by simp [ghostAfterClientConfirm]⟩, ?_⟩
        simp only [ghostStep, h0, ↓reduceIte, hss, hcf, Bool.false_eq_true, hbn, hst, m.h1, m.hsc,
          m.hcb, m.hcl_fr, m.huid.symm, m.hsalt.symm, htag, and_self, decide_true, applyNewKey,
          hfs0, hrec0_out hcf, Option.isSome_none, hfr0 hst, m.freshPartnerOutcome_server hfile0,
          m.hfs1, Option.bind_some]
        rcases rec1.outcome with _ | (_ | _) <;>
          simp [ghostAfterClientConfirm, hst, htag ▸ hia, hbn, hfr0 hst, PMF.map_comp, comp_def,
            PMF.pure_map]

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
