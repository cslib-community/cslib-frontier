/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedUpdatableEnc.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Crypto.Models.AIROM.SaltedUpdatableEnc.IndCpa
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Salted Random-Oracle Updatable Encryption `IND-UPD` Unlinkability Security

This module defines the adaptive `IND-UPD` (fresh-vs-updated ciphertext unlinkability) experiment
and `AI-ROM` game for symmetric-epoch salted random-oracle updatable encryption and proves concrete
and asymptotic `BF-ROM`, pure-`ROM`, and `AI-ROM` bounds by reducing directly to `IND$-CPA`.

In `ueIndUpdExp corrupt tokSet eStar q side B` (where `corrupt`, `tokSet`, and `eStar` are
statically fixed and encryption/update-token oracle queries occur only post-challenge, with no
pre-challenge oracle phase):
1. The adversary receives `(salt, corruptKeys)` and chooses `(srcEpoch, msgUpdated, msgFresh, st0)`.
2. The challenger draws fresh nonces `r0, rStar : N` and computes `ct0 = ueEnc a (ks srcEpoch) H
   r0 msgUpdated`.
   * If `side = false`, the challenger generates an honest update token `tok` from `(srcEpoch, r0)`
     to `(eStar, rStar)` and sets `ctStar = ueUpdate tok ct0`.
   * If `side = true`, the challenger encrypts `msgFresh` freshly under `(eStar, rStar)`.
3. The adversary receives `(ct0, ctStar)` and may issue up to `q` adaptive encryption and
   permitted update-token queries before outputting a bit `b : Bool`.

By `ueUpdate_tokGen_enc`, `ctStar` at `side = false` is literally `ueEnc a (ks eStar) H rStar
msgUpdated`. Embedding the adversary into `IND$-CPA` at `q + 2` rounds gives a sharp factor-`2`
reduction valid for every `srcEpoch : Fin E` (including corrupted epochs).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.UEUpdView`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.UEUpdAction`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.UEUpdInput`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.UEUpdOnline`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.UEUpdAdversary`: adaptive `IND-UPD` interface.
* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueIndUpdExp`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueIndUpdGame`: `IND-UPD` experiment and `AI-ROM` game.

## Main results

* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.isQueryBounded_ueIndUpdExp`: query bound
  `(q + 2) * T + 2 * q + 3`.
* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.bfrom_saltedUE_indUpd_le`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.rom_saltedUE_indUpd_le`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.airom_saltedUE_indUpd_zero_advice_le`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.airom_saltedUE_indUpd_le`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.airom_saltedUE_indUpd_sqrt_le`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.negligible_airom_saltedUE_indUpd`: concrete and asymptotic
  `IND-UPD` unlinkability bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedUpdatableEnc

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Adaptive `IND-UPD` Interface, Experiment, and Game -/

/-- Phase view handed to an adaptive `IND-UPD` unlinkability adversary. -/
public inductive UEUpdView (N : Type) (mLen : ℕ) (State : Type) where
  /-- Initial phase: choose source epoch and message pair. -/
  | choose
  /-- Post-challenge phase carrying adversary state, `(ct0, ctStar)`, and optional oracle reply. -/
  | after (st : State) (ct0 ctStar : UECiphertext N mLen) (reply : Option (UECpaReply N mLen))

/-- Round output of an adaptive `IND-UPD` unlinkability adversary. -/
public inductive UEUpdAction (E : ℕ) (N : Type) (mLen : ℕ) (State : Type) where
  /-- Submit `(srcEpoch, msgUpdated, msgFresh)` and initial state `st`. -/
  | challenge (srcEpoch : Fin E) (msgUpdated msgFresh : BitString mLen) (st : State)
  /-- Submit an adaptive post-challenge encryption or update-token query. -/
  | query (req : UECpaQuery E N mLen) (st : State)
  /-- Halt and output a distinguishing guess `b`. -/
  | guess (b : Bool)

/-- Input handed to an adaptive `IND-UPD` online adversary. -/
public structure UEUpdInput (Salt K : Type) (E : ℕ) (corrupt : Finset (Fin E))
    (N State : Type) (mLen : ℕ) where
  /-- Public random-oracle salt. -/
  salt : Salt
  /-- Epoch keys disclosed for all statically corrupted epochs. -/
  corruptKeys : corrupt → K
  /-- Current phase view and post-challenge oracle reply. -/
  view : UEUpdView N mLen State

/-- Online callback type for an adaptive `IND-UPD` adversary. -/
public abbrev UEUpdOnline (Salt K : Type) (E : ℕ) (corrupt : Finset (Fin E))
    (N State : Type) (mLen : ℕ) : Type :=
  UEUpdInput Salt K E corrupt N State mLen →
    ProbOracleComp (fun _ : UEDomain Salt K N => BitString mLen) (UEUpdAction E N mLen State)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive `IND-UPD`. -/
public abbrev UEUpdAdversary (Salt K : Type) (E : ℕ) (corrupt : Finset (Fin E))
    (N State : Type) (mLen S : ℕ) : Type :=
  AIROMAdversary (UEDomain Salt K N) (BitString mLen) S
    (UEUpdInput Salt K E corrupt N State mLen) (UEUpdAction E N mLen State)

/-- Wrap the post-challenge phase of an `IND-UPD` adversary as an `IND$-CPA` online adversary. -/
private noncomputable def updPostOnline {Salt K N State : Type} {E mLen : ℕ}
    {corrupt : Finset (Fin E)} (ct0 ctStar : UECiphertext N mLen) (st0 : State)
    (B : UEUpdOnline Salt K E corrupt N State mLen) :
    UECpaOnline Salt K E corrupt N State mLen := fun inp => do
  let view := match inp.last with
    | none => UEUpdView.after st0 ct0 ctStar none
    | some (st, rep) => UEUpdView.after st ct0 ctStar (some rep)
  match ← B ⟨inp.salt, inp.corruptKeys, view⟩ with
  | .guess b => return .guess b
  | .query req st => return .query req st
  | .challenge _ _ _ _ => return .guess false

/-- Adaptive `IND-UPD` unlinkability experiment (`side = false` returns an honestly updated
ciphertext from `ct0`; `side = true` returns a fresh encryption of `msgFresh` in `eStar`). -/
@[expose] public noncomputable def ueIndUpdExp {Salt K N State : Type} {E mLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N] [Nonempty N]
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E)
    (q : ℕ) (side : Bool) (B : UEUpdOnline Salt K E corrupt N State mLen) :
    ProbOracleComp (fun _ : UEDomain Salt K N => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let ks ← ProbOracleComp.sample ($ᵗ (Fin E → K))
  match ← B ⟨a, fun e => ks e.val, .choose⟩ with
  | .challenge e0 m0 m1 st0 =>
    let r0 ← ProbOracleComp.sample ($ᵗ N)
    let rStar ← ProbOracleComp.sample ($ᵗ N)
    let ct0 ← ueEncM a (ks e0) r0 m0
    let ctStar ←
      if side then ueEncM a (ks eStar) rStar m1
      else do
        let tok ← ueTokGenM a (ks e0) (ks eStar) r0 rStar
        pure (ueUpdate tok ct0)
    let post : UECpaOnline Salt K E corrupt N State mLen := fun inp => do
      let view := match inp.last with
        | none => UEUpdView.after st0 ct0 ctStar none
        | some (st, rep) => UEUpdView.after st ct0 ctStar (some rep)
      match ← B ⟨inp.salt, inp.corruptKeys, view⟩ with
      | .guess b => return .guess b
      | .query req st => return .query req st
      | .challenge _ _ _ _ => return .guess false
    ueCpaRealLoop corrupt tokSet a ks post q none
  | .query _ _ => return false
  | .guess b => return b

/-- `AI-ROM` `IND-UPD` unlinkability game. -/
@[expose] public noncomputable def ueIndUpdGame {Salt K N State : Type} {E mLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype N] [Nonempty N] [DecidableEq N]
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E)
    (q : ℕ) (side : Bool) (A : UEUpdAdversary Salt K E corrupt N State mLen S) : Game :=
  airomGame (ueIndUpdExp corrupt tokSet eStar q side) A

private theorem isQueryBounded_updPost {Salt K N State : Type} {E mLen T : ℕ}
    {corrupt : Finset (Fin E)} (ct0 ctStar : UECiphertext N mLen) (st0 : State)
    {B : UEUpdOnline Salt K E corrupt N State mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ inp, (updPostOnline ct0 ctStar st0 B inp).IsQueryBounded T := fun inp => by
  unfold updPostOnline
  refine ((hB _).bind (m := 0) fun act => ?_).mono (by omega)
  cases act <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `ueIndUpdExp` lifts a `T`-query adversary to a `((q + 2) * T + 2 * q + 3)`-query program. -/
public theorem isQueryBounded_ueIndUpdExp {Salt K N State : Type} {E mLen q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N] [Nonempty N]
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E) (side : Bool)
    {B : UEUpdOnline Salt K E corrupt N State mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (ueIndUpdExp corrupt tokSet eStar q side B).IsQueryBounded ((q + 2) * T + 2 * q + 3) := by
  unfold ueIndUpdExp
  rw [show (q + 2) * T + 2 * q + 3 = T + ((q + 1) * T + 2 * q + 3) by ring]
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Fin E → K))).bind fun ks =>
      (hB _).bind (m := (q + 1) * T + 2 * q + 3) fun act => ?_).mono (by omega)
  cases act with
  | guess b => exact (OracleComp.IsCostBounded.pure b 0).mono (by omega)
  | query _ _ => exact (OracleComp.IsCostBounded.pure false 0).mono (by omega)
  | challenge e0 m0 m1 st0 =>
    have hloop (ct0 ctStar : UECiphertext N mLen) := isQueryBounded_ueCpaRealLoop corrupt tokSet
      a ks (isQueryBounded_updPost ct0 ctStar st0 hB) q none
    refine ((IsQueryBounded.sample ($ᵗ N)).bind (m := (q + 1) * T + 2 * q + 3) fun r0 =>
      ((IsQueryBounded.sample ($ᵗ N)).bind (m := (q + 1) * T + 2 * q + 3) fun rStar =>
        ((isQueryBounded_ueEncM a (ks e0) r0 m0).bind
          (m := (q + 1) * T + 2 * q + 2) fun ct0 => ?_).mono (by omega)).mono (by omega)
      ).mono (by omega)
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h2 := (isQueryBounded_ueTokGenM a (ks e0) (ks eStar) r0 rStar).bind fun tok =>
        (OracleComp.IsCostBounded.pure (ueUpdate tok ct0) 0).bind (hloop ct0)
      exact h2.mono (by omega)
    · simp only [↓reduceIte]
      exact ((isQueryBounded_ueEncM a (ks eStar) rStar m1).bind (hloop ct0)).mono (by omega)

/-! ### Reduction from `IND-UPD` to `IND$-CPA` -/

private inductive EmbedUpdState (N : Type) (mLen : ℕ) (State : Type) where
  | waitCtStar (mChallenge : BitString mLen) (st0 : State)
  | afterFirst (ct0 : UECiphertext N mLen) (st0 : State)
  | running (ct0 ctStar : UECiphertext N mLen) (st : State)

private noncomputable def embedUpdToCpa {Salt K N State : Type} {E mLen : ℕ}
    {corrupt : Finset (Fin E)} (eStar : Fin E) (side : Bool)
    (B : UEUpdOnline Salt K E corrupt N State mLen) :
    UECpaOnline Salt K E corrupt N (EmbedUpdState N mLen State) mLen := fun inp =>
  match inp.last with
  | none => do
    match ← B ⟨inp.salt, inp.corruptKeys, .choose⟩ with
    | .challenge e0 m0 m1 st0 =>
      return .query (.enc e0 m0) (.waitCtStar (if side then m1 else m0) st0)
    | .query _ _ => return .guess false
    | .guess b => return .guess b
  | some (.waitCtStar mChal st0, .enc ct0) =>
    return .query (.enc eStar mChal) (.afterFirst ct0 st0)
  | some (.afterFirst ct0 st0, .enc ctStar) => do
    match ← B ⟨inp.salt, inp.corruptKeys, .after st0 ct0 ctStar none⟩ with
    | .guess b => return .guess b
    | .query req st => return .query req (.running ct0 ctStar st)
    | .challenge _ _ _ _ => return .guess false
  | some (.running ct0 ctStar st, rep) => do
    match ← B ⟨inp.salt, inp.corruptKeys, .after st ct0 ctStar (some rep)⟩ with
    | .guess b => return .guess b
    | .query req st' => return .query req (.running ct0 ctStar st')
    | .challenge _ _ _ _ => return .guess false
  | some (_, _) => return .guess false

private theorem isQueryBounded_embedUpdToCpa {Salt K N State : Type} {E mLen T : ℕ}
    {corrupt : Finset (Fin E)} (eStar : Fin E) (side : Bool)
    {B : UEUpdOnline Salt K E corrupt N State mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ inp, (embedUpdToCpa eStar side B inp).IsQueryBounded T := fun inp => by
  unfold embedUpdToCpa
  cases inp.last with
  | none =>
    exact ((hB _).bind (m := 0) fun act => by
      cases act <;> exact OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  | some p =>
    rcases p with ⟨st, rep⟩
    cases st with
    | waitCtStar _ _ => cases rep <;> exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    | afterFirst _ _ =>
      cases rep with
      | upd _ => exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      | enc _ =>
        exact ((hB _).bind (m := 0) fun act => by
          cases act <;> exact OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    | running _ _ _ =>
      exact ((hB _).bind (m := 0) fun act => by
        cases act <;> exact OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private abbrev embLast {N State : Type} {mLen : ℕ} (ct0 ctStar : UECiphertext N mLen)
    (st0 : State) : Option (State × UECpaReply N mLen) →
      Option (EmbedUpdState N mLen State × UECpaReply N mLen)
  | none => some (.afterFirst ct0 st0, .enc ctStar)
  | some (st, rep) => some (.running ct0 ctStar st, rep)

private theorem embedUpdToCpa_and_updPost_running {Salt K N State : Type} {E mLen : ℕ}
    {corrupt : Finset (Fin E)} (eStar : Fin E) (side : Bool)
    (a : Salt) (ks : Fin E → K) (ct0 ctStar : UECiphertext N mLen) (st0 : State)
    (B : UEUpdOnline Salt K E corrupt N State mLen) (last : Option (State × UECpaReply N mLen)) :
    let v : UEUpdView N mLen State := match last with
      | none => .after st0 ct0 ctStar none
      | some (st, rep) => .after st ct0 ctStar (some rep)
    embedUpdToCpa eStar side B ⟨a, fun e => ks e.val, embLast ct0 ctStar st0 last⟩ =
      (B ⟨a, fun e => ks e.val, v⟩ >>= fun act => match act with
        | .guess b => pure (.guess b)
        | .query req st => pure (.query req (.running ct0 ctStar st))
        | .challenge _ _ _ _ => pure (.guess false)) ∧
    updPostOnline ct0 ctStar st0 B ⟨a, fun e => ks e.val, last⟩ =
      (B ⟨a, fun e => ks e.val, v⟩ >>= fun act => match act with
        | .guess b => pure (.guess b)
        | .query req st => pure (.query req st)
        | .challenge _ _ _ _ => pure (.guess false)) := by
  cases last <;> exact ⟨rfl, rfl⟩

private theorem run_ueCpaRealLoop_running {Salt K N State : Type} {E mLen : ℕ}
    [Fintype N] [Nonempty N]
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E) (side : Bool)
    (a : Salt) (ks : Fin E → K) (H : UEDomain Salt K N → BitString mLen)
    (ct0 ctStar : UECiphertext N mLen) (st0 : State)
    (B : UEUpdOnline Salt K E corrupt N State mLen) :
    ∀ (rem : ℕ) (last : Option (State × UECpaReply N mLen)),
      (ueCpaRealLoop corrupt tokSet a ks (embedUpdToCpa eStar side B) rem
        (embLast ct0 ctStar st0 last)).run (fun x => pure (H x)) =
      (ueCpaRealLoop corrupt tokSet a ks (updPostOnline ct0 ctStar st0 B) rem last).run
        (fun x => pure (H x))
  | 0, last => by
    obtain ⟨hL, hR⟩ := embedUpdToCpa_and_updPost_running eStar side a ks ct0 ctStar st0 B last
    rw [ueCpaRealLoop, ueCpaRealLoop]
    simp only [hL, hR, bind_assoc, run_bind]
    exact congrArg _ (funext fun act => by cases act <;> simp [run_pure, pure_bind])
  | rem + 1, last => by
    obtain ⟨hL, hR⟩ := embedUpdToCpa_and_updPost_running eStar side a ks ct0 ctStar st0 B last
    rw [ueCpaRealLoop, ueCpaRealLoop]
    simp only [hL, hR, bind_assoc, run_bind]
    refine congrArg _ (funext fun act => ?_)
    cases act with
    | guess _ | challenge _ _ _ _ => simp [run_pure, pure_bind]
    | query req st' =>
      simp only [run_pure, pure_bind]
      cases req with
      | enc _ _ =>
        exact congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
          run_ueCpaRealLoop_running corrupt tokSet eStar side a ks H ct0 ctStar st0 B rem
            (some (st', _))))
      | upd _ _ _ =>
        dsimp only
        split_ifs
        · simp only [run_bind, run_sample]
          exact congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
            run_ueCpaRealLoop_running corrupt tokSet eStar side a ks H ct0 ctStar st0 B rem
              (some (st', _))))
        · exact run_ueCpaRealLoop_running corrupt tokSet eStar side a ks H ct0 ctStar st0 B rem
            (some (st', _))

private theorem run_ueIndUpdExp_eq_embed {Salt K N State : Type} {E mLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N] [Nonempty N]
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E)
    (q : ℕ) (side : Bool) (H : UEDomain Salt K N → BitString mLen)
    (B : UEUpdOnline Salt K E corrupt N State mLen) :
    (ueIndUpdExp corrupt tokSet eStar q side B).run (fun x => pure (H x)) =
      (ueCpaRealExp corrupt tokSet (q + 2) (embedUpdToCpa eStar side B)).run
        (fun x => pure (H x)) := by
  unfold ueIndUpdExp ueCpaRealExp
  simp only [run_bind, run_sample]
  refine congrArg _ (funext fun a => congrArg _ (funext fun ks => ?_))
  rw [ueCpaRealLoop]
  simp only [embedUpdToCpa, run_bind, bind_assoc]
  refine congrArg _ (funext fun act => ?_)
  cases act with
  | guess _ | query _ _ => simp [run_pure, pure_bind]
  | challenge e0 m0 m1 st0 =>
    simp only [run_pure, pure_bind, run_bind, run_sample, run_ueEncM]
    refine congrArg _ (funext fun r0 => ?_)
    rw [ueCpaRealLoop]
    simp only [embedUpdToCpa, run_bind, run_sample, run_ueEncM, pure_bind]
    refine congrArg _ (funext fun rStar => ?_)
    cases side <;>
      simp only [Bool.false_eq_true, ↓reduceIte, run_bind, run_ueEncM, run_ueTokGenM,
        pure_bind, ueUpdate_tokGen_enc] <;>
      exact (run_ueCpaRealLoop_running corrupt tokSet eStar _ a ks H _ _ st0 B q none).symm

private theorem run_ueCpaIdealLoop_running {Salt K N State : Type} {E mLen : ℕ}
    [Fintype N] [Nonempty N]
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E) (side : Bool)
    (a : Salt) (ks : Fin E → K) (H : UEDomain Salt K N → BitString mLen)
    (ct0 ctStar : UECiphertext N mLen) (st0 : State)
    (B : UEUpdOnline Salt K E corrupt N State mLen) :
    ∀ (rem : ℕ) (last : Option (State × UECpaReply N mLen)),
      (ueCpaIdealLoop corrupt tokSet (ueComponent tokSet eStar) a ks
        (embedUpdToCpa eStar side B) rem (embLast ct0 ctStar st0 last)).run
          (fun x => pure (H x)) =
      (ueCpaIdealLoop corrupt tokSet (ueComponent tokSet eStar) a ks
        (updPostOnline ct0 ctStar st0 B) rem last).run (fun x => pure (H x))
  | 0, last => by
    obtain ⟨hL, hR⟩ := embedUpdToCpa_and_updPost_running eStar side a ks ct0 ctStar st0 B last
    rw [ueCpaIdealLoop, ueCpaIdealLoop]
    simp only [hL, hR, bind_assoc, run_bind]
    exact congrArg _ (funext fun act => by cases act <;> simp [run_pure, pure_bind])
  | rem + 1, last => by
    obtain ⟨hL, hR⟩ := embedUpdToCpa_and_updPost_running eStar side a ks ct0 ctStar st0 B last
    rw [ueCpaIdealLoop, ueCpaIdealLoop]
    simp only [hL, hR, bind_assoc, run_bind]
    refine congrArg _ (funext fun act => ?_)
    cases act with
    | guess _ | challenge _ _ _ _ => simp [run_pure, pure_bind]
    | query req st' =>
      simp only [run_pure, pure_bind]
      cases req with
      | enc e _ =>
        simp only [run_bind, run_sample]
        refine congrArg _ (funext fun _ => ?_)
        by_cases he : e ∈ ueComponent tokSet eStar <;>
          simp only [he, ↓reduceIte, run_bind, run_sample] <;>
          exact congrArg _ (funext fun _ =>
            run_ueCpaIdealLoop_running corrupt tokSet eStar side a ks H ct0 ctStar st0 B rem
              (some (st', _)))
      | upd e₁ e₂ _ =>
        by_cases hedge : (e₁, e₂) ∈ tokSet
        · simp only [hedge, ↓reduceIte, run_bind, run_sample]
          refine congrArg _ (funext fun _ => ?_)
          by_cases he₁ : e₁ ∈ ueComponent tokSet eStar <;>
            simp only [he₁, ↓reduceIte, run_bind, run_sample] <;>
            exact congrArg _ (funext fun _ =>
              run_ueCpaIdealLoop_running corrupt tokSet eStar side a ks H ct0 ctStar st0 B rem
                (some (st', _)))
        · simp only [hedge, ↓reduceIte]
          exact run_ueCpaIdealLoop_running corrupt tokSet eStar side a ks H ct0 ctStar st0 B rem
            (some (st', _))

private theorem run_ueCpaIdealLoop_waitCtStar_eq {Salt K N State : Type} {E mLen : ℕ}
    [Fintype N] [Nonempty N]
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E)
    (a : Salt) (ks : Fin E → K) (H : UEDomain Salt K N → BitString mLen)
    (ct0 : UECiphertext N mLen) (mChal₁ mChal₂ : BitString mLen) (st0 : State)
    (B : UEUpdOnline Salt K E corrupt N State mLen) (q : ℕ) :
    (ueCpaIdealLoop corrupt tokSet (ueComponent tokSet eStar) a ks
      (embedUpdToCpa eStar false B) (q + 1) (some (.waitCtStar mChal₁ st0, .enc ct0))).run
        (fun x => pure (H x)) =
    (ueCpaIdealLoop corrupt tokSet (ueComponent tokSet eStar) a ks
      (embedUpdToCpa eStar true B) (q + 1) (some (.waitCtStar mChal₂ st0, .enc ct0))).run
        (fun x => pure (H x)) := by
  rw [ueCpaIdealLoop, ueCpaIdealLoop]
  simp only [embedUpdToCpa, self_mem_ueComponent, ↓reduceIte, run_bind, run_sample, pure_bind]
  refine congrArg _ (funext fun rStar => congrArg _ (funext fun u => ?_))
  rw [run_ueCpaIdealLoop_running corrupt tokSet eStar false a ks H ct0 ⟨rStar, u⟩ st0 B q none,
    run_ueCpaIdealLoop_running corrupt tokSet eStar true a ks H ct0 ⟨rStar, u⟩ st0 B q none]

/-! ### Concrete and Asymptotic `IND-UPD` Security Theorems -/

section MainBounds

variable {Salt K N State : Type} {E mLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype N] [Nonempty N] [DecidableEq N]

omit [DecidableEq Salt] [DecidableEq K] [DecidableEq N] in
private theorem ueCpaIdealExp_embed_eq (corrupt : Finset (Fin E))
    (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E) (q : ℕ)
    (μ : PMF (UEDomain Salt K N → BitString mLen))
    (B : UEUpdOnline Salt K E corrupt N State mLen) :
    evalAgainstOracle μ (ueCpaIdealExp corrupt tokSet eStar (q + 2)
      (embedUpdToCpa eStar false B)) =
    evalAgainstOracle μ (ueCpaIdealExp corrupt tokSet eStar (q + 2)
      (embedUpdToCpa eStar true B)) := by
  refine congrArg (μ.bind ·) (funext fun H => congrArg ProbComp.eval ?_)
  unfold ueCpaIdealExp
  simp only [run_bind, run_sample]
  refine congrArg _ (funext fun a => congrArg _ (funext fun ks => ?_))
  rw [ueCpaIdealLoop, ueCpaIdealLoop]
  simp only [embedUpdToCpa, run_bind, bind_assoc]
  refine congrArg _ (funext fun act => ?_)
  cases act with
  | guess _ | query _ _ => simp [run_pure, pure_bind]
  | challenge e0 m0 m1 st0 =>
    simp only [run_pure, pure_bind, run_bind, run_sample]
    refine congrArg _ (funext fun r0 => ?_)
    classical
    by_cases he0 : e0 ∈ ueComponent tokSet eStar
    · simp only [he0, ↓reduceIte, run_bind, run_sample]
      exact congrArg _ (funext fun u =>
        run_ueCpaIdealLoop_waitCtStar_eq corrupt tokSet eStar a ks H ⟨r0, u⟩ m0 m1 st0 B q)
    · simp only [he0, ↓reduceIte, run_bind, run_ueEncM, pure_bind]
      exact run_ueCpaIdealLoop_waitCtStar_eq corrupt tokSet eStar a ks H
        (ueEnc a (ks e0) H r0 m0) m0 m1 st0 B q

private theorem ueIndUpdGame_eq_embed {S : ℕ} (corrupt : Finset (Fin E))
    (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E) (q : ℕ) (side : Bool)
    (A : UEUpdAdversary Salt K E corrupt N State mLen S) :
    ueIndUpdGame corrupt tokSet eStar q side A = ueCpaRealGame corrupt tokSet (q + 2)
      { preprocess := A.preprocess, online := fun σ => embedUpdToCpa eStar side (A.online σ) } :=
  congrArg ((uniformOracle (UEDomain Salt K N) (BitString mLen)).bind ·) (funext fun H =>
    congrArg ProbComp.eval
      (run_ueIndUpdExp_eq_embed corrupt tokSet eStar q side H (A.online (A.preprocess H))))

private theorem ueCpaIdealGame_embed_eq {S : ℕ} (corrupt : Finset (Fin E))
    (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E) (q : ℕ)
    (A : UEUpdAdversary Salt K E corrupt N State mLen S) :
    ueCpaIdealGame corrupt tokSet eStar (q + 2)
        { preprocess := A.preprocess, online := fun σ => embedUpdToCpa eStar false (A.online σ) } =
      ueCpaIdealGame corrupt tokSet eStar (q + 2)
        { preprocess := A.preprocess, online := fun σ => embedUpdToCpa eStar true (A.online σ) } :=
  congrArg ((uniformOracle (UEDomain Salt K N) (BitString mLen)).bind ·) (funext fun H => by
    simpa [evalAgainstOracle] using ueCpaIdealExp_embed_eq corrupt tokSet eStar q (PMF.pure H)
      (A.online (A.preprocess H)))

private theorem adv_le_add_of_mid_eq {g₁ g₂ m₁ m₂ : Game} (h : m₁ = m₂) :
    Game.advantage g₁ g₂ ≤ Game.advantage g₁ m₁ + Game.advantage g₂ m₂ :=
  (Game.advantage_triangle g₁ m₁ g₂).trans_eq (by
    rw [h]
    exact congrArg _ (Game.advantage_comm _ _))

/-- **BF-ROM Salted Updatable Encryption `IND-UPD` Bound.** Valid unconditionally for all
`P, q, T : Nat` and all source epochs `srcEpoch : Fin E` (including corrupted epochs). -/
public theorem bfrom_saltedUE_indUpd_le {P q T : ℕ}
    (O : BitFixingOracle (UEDomain Salt K N) (BitString mLen) P)
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E)
    (hClean : ∀ e ∈ corrupt, ¬ ueReachable tokSet eStar e)
    (B : UEUpdOnline Salt K E corrupt N State mLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (ueIndUpdExp corrupt tokSet eStar q false) B)
      (bfromGame O (ueIndUpdExp corrupt tokSet eStar q true) B) : ℝ) ≤
      2 * (((ueComponent tokSet eStar).card : ℝ) * (P : ℝ) /
            ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          ((ueComponent tokSet eStar).card : ℝ) * (((q + 3) * T + 2 * (q + 2) : ℕ) : ℝ) /
            (Fintype.card K : ℝ) +
          (((q + 2) * (q + 2) : ℕ) : ℝ) / (Fintype.card N : ℝ)) := by
  have heq (side : Bool) : bfromGame O (ueIndUpdExp corrupt tokSet eStar q side) B =
      bfromGame O (ueCpaRealExp corrupt tokSet (q + 2)) (embedUpdToCpa eStar side B) :=
    congrArg (O.toPMF.bind ·) (funext fun H =>
      congrArg ProbComp.eval (run_ueIndUpdExp_eq_embed corrupt tokSet eStar q side H B))
  have hmid := ueCpaIdealExp_embed_eq corrupt tokSet eStar q O.toPMF B
  have h0 := bfrom_saltedUE_indCpa_le (q := q + 2) O corrupt tokSet eStar hClean
    (embedUpdToCpa eStar false B) (isQueryBounded_embedUpdToCpa eStar false hB)
  have h1 := bfrom_saltedUE_indCpa_le (q := q + 2) O corrupt tokSet eStar hClean
    (embedUpdToCpa eStar true B) (isQueryBounded_embedUpdToCpa eStar true hB)
  have hq3 : q + 2 + 1 = q + 3 := by omega
  rw [heq false, heq true]
  refine (NNReal.coe_le_coe.mpr (adv_le_add_of_mid_eq hmid)).trans ?_
  simp only [NNReal.coe_add, hq3, bfromGame_eq] at h0 h1 ⊢
  linarith

/-- **Pure-ROM Salted Updatable Encryption `IND-UPD` Bound.** Junk-free corollary at `P = 0`. -/
public theorem rom_saltedUE_indUpd_le {q T : ℕ}
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E)
    (hClean : ∀ e ∈ corrupt, ¬ ueReachable tokSet eStar e)
    (B : UEUpdOnline Salt K E corrupt N State mLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (evalAgainstOracle (uniformOracle (UEDomain Salt K N) (BitString mLen))
        (ueIndUpdExp corrupt tokSet eStar q false B))
      (evalAgainstOracle (uniformOracle (UEDomain Salt K N) (BitString mLen))
        (ueIndUpdExp corrupt tokSet eStar q true B)) : ℝ) ≤
      2 * (((ueComponent tokSet eStar).card : ℝ) * (((q + 3) * T + 2 * (q + 2) : ℕ) : ℝ) /
            (Fintype.card K : ℝ) +
          (((q + 2) * (q + 2) : ℕ) : ℝ) / (Fintype.card N : ℝ)) := by
  let O0 : BitFixingOracle (UEDomain Salt K N) (BitString mLen) 0 := ⟨∅, le_rfl, fun _ => 0⟩
  have h := bfrom_saltedUE_indUpd_le (q := q) O0 corrupt tokSet eStar hClean B hB
  simpa only [bfromGame_eq, show O0.toPMF = uniformOracle (UEDomain Salt K N) (BitString mLen) from
      BitFixingOracle.toPMF_empty_eq_uniformOracle (fun _ => 0),
    Nat.cast_zero, mul_zero, zero_div, zero_add] using h

/-- **Zero-Advice (`S = 0`) `AI-ROM` `IND-UPD` Corollary.** Junk-free bound without `P`/`slack`. -/
public theorem airom_saltedUE_indUpd_zero_advice_le {q T : ℕ}
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E)
    (hClean : ∀ e ∈ corrupt, ¬ ueReachable tokSet eStar e)
    (A : UEUpdAdversary Salt K E corrupt N State mLen 0) (hA : A.IsQueryBounded T) :
    (Game.advantage
      (ueIndUpdGame corrupt tokSet eStar q false A)
      (ueIndUpdGame corrupt tokSet eStar q true A) : ℝ) ≤
      2 * (((ueComponent tokSet eStar).card : ℝ) * (((q + 3) * T + 2 * (q + 2) : ℕ) : ℝ) /
            (Fintype.card K : ℝ) +
          (((q + 2) * (q + 2) : ℕ) : ℝ) / (Fintype.card N : ℝ)) := by
  let σ0 : BitString 0 := fun i => i.elim0
  rw [ueIndUpdGame, ueIndUpdGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) σ0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) σ0]
  simp only [bfromGame_eq, BitFixingOracle.toPMF_empty_eq_uniformOracle]
  exact rom_saltedUE_indUpd_le corrupt tokSet eStar hClean (A.online σ0) (hA.online_bounded σ0)

/-- **`AI-ROM` Salted Updatable Encryption `IND-UPD` Bound (general `1 <= P`).** -/
public theorem airom_saltedUE_indUpd_le {S q T P : ℕ}
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E)
    (hClean : ∀ e ∈ corrupt, ¬ ueReachable tokSet eStar e)
    (A : UEUpdAdversary Salt K E corrupt N State mLen S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage
      (ueIndUpdGame corrupt tokSet eStar q false A)
      (ueIndUpdGame corrupt tokSet eStar q true A) : ℝ) ≤
      2 * (((ueComponent tokSet eStar).card : ℝ) * (P : ℝ) /
            ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          ((ueComponent tokSet eStar).card : ℝ) * (((q + 3) * T + 2 * (q + 2) : ℕ) : ℝ) /
            (Fintype.card K : ℝ) +
          (((q + 2) * (q + 2) : ℕ) : ℝ) / (Fintype.card N : ℝ)) +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 2) * T + 2 * q + 3 : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le
    (ueIndUpdExp corrupt tokSet eStar q false) (ueIndUpdExp corrupt tokSet eStar q true)
    (fun _ hB => isQueryBounded_ueIndUpdExp corrupt tokSet eStar false hB)
    (fun _ hB => isQueryBounded_ueIndUpdExp corrupt tokSet eStar true hB) A hA hP hslack fun O σ =>
      bfrom_saltedUE_indUpd_le O corrupt tokSet eStar hClean (A.online σ) (hA.online_bounded σ)

/-- **Balanced Square-Root `AI-ROM` `IND-UPD` Bound.** Optimizes `P` directly in
`airom_saltedUE_indUpd_le` via `Cslib.Crypto.AIROM.airom_sqrt_of_exp_le` for all `S, q, T : Nat`
and `0 < slack`. -/
public theorem airom_saltedUE_indUpd_sqrt_le {S q T : ℕ}
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E)
    (hClean : ∀ e ∈ corrupt, ¬ ueReachable tokSet eStar e)
    (A : UEUpdAdversary Salt K E corrupt N State mLen S) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage
      (ueIndUpdGame corrupt tokSet eStar q false A)
      (ueIndUpdGame corrupt tokSet eStar q true A) : ℝ) ≤
      (1 + 2 * Real.log 2) *
          Real.sqrt (2 * ((ueComponent tokSet eStar).card : ℝ) * ((S : ℝ) + slack) *
            (((q + 2) * T + 2 * q + 3 : ℕ) : ℝ) /
            ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
        2 * ((ueComponent tokSet eStar).card : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        2 * (((ueComponent tokSet eStar).card : ℝ) * (((q + 3) * T + 2 * (q + 2) : ℕ) : ℝ) /
            (Fintype.card K : ℝ) +
          (((q + 2) * (q + 2) : ℕ) : ℝ) / (Fintype.card N : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have hU_pos : (0 : ℝ) < (ueComponent tokSet eStar).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨eStar, self_mem_ueComponent tokSet eStar⟩
  have hSK_pos : (0 : ℝ) < (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) := by
    exact_mod_cast Nat.mul_pos (Fintype.card_pos (α := Salt)) (Fintype.card_pos (α := K))
  set uC : ℝ := ((ueComponent tokSet eStar).card : ℝ)
  set SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
  set tU : ℝ := (((q + 2) * T + 2 * q + 3 : ℕ) : ℝ)
  set tU' : ℝ := (((q + 3) * T + 2 * (q + 2) : ℕ) : ℝ)
  have h := airom_sqrt_of_exp_le
    (adv := (Game.advantage (ueIndUpdGame corrupt tokSet eStar q false A)
      (ueIndUpdGame corrupt tokSet eStar q true A) : ℝ))
    (SK := SK / (2 * uC)) (num := ((S : ℝ) + slack) * tU)
    (rest := 2 * (uC * tU' / (Fintype.card K : ℝ) + (((q + 2) * (q + 2) : ℕ) : ℝ) /
      (Fintype.card N : ℝ)))
    (slack := slack) (div_pos hSK_pos (by positivity)) (by positivity) fun P hP => by
      have hp := airom_saltedUE_indUpd_le (q := q) corrupt tokSet eStar hClean A hA hP hslack
      have h1 : 2 * (uC * (P : ℝ) / SK) = (P : ℝ) / (SK / (2 * uC)) := by
        field_simp [hU_pos.ne', hSK_pos.ne']
      have h2 : Real.log 2 * ((S : ℝ) + slack) * tU / (P : ℝ) =
          Real.log 2 * (((S : ℝ) + slack) * tU) / (P : ℝ) := by ring
      change _ ≤ 2 * (uC * (P : ℝ) / SK + uC * tU' / (Fintype.card K : ℝ) +
          (((q + 2) * (q + 2) : ℕ) : ℝ) / (Fintype.card N : ℝ)) +
          2 * (1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * tU / (P : ℝ)))) +
          (2 : ℝ) ^ (-slack) at hp
      rw [h2] at hp
      linarith
  have hrad : ((S : ℝ) + slack) * tU / (SK / (2 * uC)) = 2 * uC * ((S : ℝ) + slack) * tU / SK := by
    field_simp [hU_pos.ne', hSK_pos.ne']
  have hinv : 1 / (SK / (2 * uC)) = 2 * uC / SK := by field_simp [hU_pos.ne', hSK_pos.ne']
  rw [hrad, hinv] at h
  linarith

end MainBounds

/-- **Asymptotic `AI-ROM` Salted Updatable Encryption `IND-UPD` Security.** -/
public theorem negligible_airom_saltedUE_indUpd
    {Salt K N State : ℕ → Type} {E mLen S q T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (N n)] [∀ n, Nonempty (N n)] [∀ n, DecidableEq (N n)]
    (hE : PolynomiallyBounded E) (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hN : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (N n))
    (corrupt : ∀ n, Finset (Fin (E n))) (tokSet : ∀ n, Finset (Fin (E n) × Fin (E n)))
    (eStar : ∀ n, Fin (E n))
    (hClean : ∀ᶠ n in Filter.atTop, ∀ e ∈ corrupt n, ¬ ueReachable (tokSet n) (eStar n) e)
    (A : ∀ n, UEUpdAdversary (Salt n) (K n) (E n) (corrupt n) (N n) (State n) (mLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage
      (ueIndUpdGame (corrupt n) (tokSet n) (eStar n) (q n) false (A n))
      (ueIndUpdGame (corrupt n) (tokSet n) (eStar n) (q n) true (A n))) := by
  let emb (side : Bool) (n : ℕ) :
      UECpaAdversary (Salt n) (K n) (E n) (corrupt n) (N n)
        (EmbedUpdState (N n) (mLen n) (State n)) (mLen n) (S n) :=
    { preprocess := (A n).preprocess
      online := fun σ => embedUpdToCpa (eStar n) side ((A n).online σ) }
  have hneg (side : Bool) : Negligible (fun n => Game.advantage
      (ueCpaRealGame (corrupt n) (tokSet n) (q n + 2) (emb side n))
      (ueCpaIdealGame (corrupt n) (tokSet n) (eStar n) (q n + 2) (emb side n))) :=
    negligible_airom_saltedUE_indCpa hE (hq.add (.const 2)) hT hSK hK hN
      corrupt tokSet eStar hClean (emb side)
      (hA.mono fun n hAn => AIROMAdversary.isQueryBounded_of_forall fun σ =>
        isQueryBounded_embedUpdToCpa (eStar n) side (hAn.online_bounded σ))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (ueIndUpdGame (corrupt n) (tokSet n) (eStar n) (q n) false (A n))
        (ueIndUpdGame (corrupt n) (tokSet n) (eStar n) (q n) true (A n)) : ℝ≥0) ≤
      Game.advantage (ueCpaRealGame (corrupt n) (tokSet n) (q n + 2) (emb false n))
        (ueCpaIdealGame (corrupt n) (tokSet n) (eStar n) (q n + 2) (emb false n)) +
      Game.advantage (ueCpaRealGame (corrupt n) (tokSet n) (q n + 2) (emb true n))
        (ueCpaIdealGame (corrupt n) (tokSet n) (eStar n) (q n + 2) (emb true n)) :=
    Filter.Eventually.of_forall fun n => by
      rw [ueIndUpdGame_eq_embed (corrupt n) (tokSet n) (eStar n) (q n) false (A n),
        ueIndUpdGame_eq_embed (corrupt n) (tokSet n) (eStar n) (q n) true (A n)]
      exact adv_le_add_of_mid_eq (ueCpaIdealGame_embed_eq (corrupt n) (tokSet n) (eStar n) (q n)
        (A n))
  exact negligible_of_eventually_le ((hneg false).add (hneg true)) hle

end Cslib.Crypto.AIROM.SaltedUpdatableEnc
