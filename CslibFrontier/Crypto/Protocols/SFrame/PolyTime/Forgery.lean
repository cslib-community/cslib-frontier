/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SFrame.PolyTime.Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Memoize
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict Oracle-PPT Certificates for RFC 9605 SFrame Truncated-Tag Forgery Reductions

This module supplies fixed-parameter strict probabilistic polynomial-time (`IsOraclePPTOn`)
efficiency witnesses for every explicit multi-user truncated-tag forgery reduction constructed in
`CslibFrontier.Crypto.Protocols.SFrame.TruncatedTagForgery`:

* `muTruncTagToExtract`,
* `muTruncTagToExpand`,
* `muTruncTagToMultiMAC`, and
* `muTruncTagToMAC`.

## Main results

* `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_muTruncTagToExtract`,
  `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_muTruncTagToExpand`,
  `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_muTruncTagToMultiMAC`,
  `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_muTruncTagToMAC`: strict oracle-PPT witnesses for
  the multi-user truncated-tag forgery reductions.
-/

public section

namespace Cslib.Crypto.Protocols.SFrame

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ## 1. Private Replication and Nested-State Fusion Helpers -/

section ForgeryHelpers

private theorem isPPTOn_replicateFin4 {u : ℕ} {A B C D : Type}
    {encA : A ↪ List Bool} {encB : B ↪ List Bool} {encC : C ↪ List Bool} {encD : D ↪ List Bool}
    {sA : ProbComp A} {sB : ProbComp B} {sC : ProbComp C} {sD : ProbComp D}
    (hA : IsPPTOn encUnit encA fun _ => sA) (hB : IsPPTOn encUnit encB fun _ => sB)
    (hC : IsPPTOn encUnit encC fun _ => sC) (hD : IsPPTOn encUnit encD fun _ => sD) :
    IsPPTOn encUnit
      (encProd (encFinFn u encA) (encProd (encFinFn u encB)
        (encProd (encFinFn u encC) (encFinFn u encD))))
      fun _ => do
        let a ← OracleComp.replicateFin u sA
        let b ← OracleComp.replicateFin u sB
        let c ← OracleComp.replicateFin u sC
        let d ← OracleComp.replicateFin u sD
        return (a, b, c, d) := by
  have hABC := isPPTOn_replicateFin3 (u := u) hA hB hC
  let encABC := encProd (encFinFn u encA) (encProd (encFinFn u encB) (encFinFn u encC))
  have h4 := (hD.replicateFin u).preprocess (input := encProd encUnit encABC) (.const ())
  have hFin : IsPPTOn (encProd (encProd encUnit encABC) (encFinFn u encD))
      (encProd (encFinFn u encA) (encProd (encFinFn u encB)
        (encProd (encFinFn u encC) (encFinFn u encD))))
      fun p => pure (p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2) := by
    realize_ppt [encABC]
  refine (hABC.bind_with (second := fun _ abc => do
      let d ← OracleComp.replicateFin u sD
      pure (abc.1, abc.2.1, abc.2.2, d))
    (h4.bind_with (second := fun p d => pure (p.2.1, p.2.2.1, p.2.2.2, d)) hFin)).congr
    fun _ => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]


private def fuseStateHandler {Q₁ Q₂ Q₃ S₁ S₂ : Type}
    {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type} {spec₃ : Q₃ → Type}
    (h₁ : (q : Q₁) → StateT S₁ (ProbOracleComp spec₂) (spec₁ q))
    (h₂ : (q : Q₂) → StateT S₂ (ProbOracleComp spec₃) (spec₂ q))
    (q : Q₁) (st : S₁ × S₂) : ProbOracleComp spec₃ (spec₁ q × (S₁ × S₂)) :=
  (fun p => (p.1.1, (p.1.2, p.2))) <$>
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) h₂)
      (h₁ q st.1)).run st.2

private theorem map_run_interpret_nested {Q₁ Q₂ Q₃ S₁ S₂ α : Type}
    {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type} {spec₃ : Q₃ → Type}
    (h₁ : (q : Q₁) → StateT S₁ (ProbOracleComp spec₂) (spec₁ q))
    (h₂ : (q : Q₂) → StateT S₂ (ProbOracleComp spec₃) (spec₂ q))
    (program : ProbOracleComp spec₁ α) (s₁ : S₁) (s₂ : S₂) :
    (fun p : (α × S₁) × S₂ => (p.1.1, (p.1.2, p.2))) <$>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          h₂)
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            h₁)
          program).run s₁)).run s₂ =
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (fuseStateHandler h₁ h₂))
        program).run (s₁, s₂) := by
  induction program using PFunctor.FreeM.induction generalizing s₁ s₂ with
  | pure a => rfl
  | lift_bind q k ih =>
    let g₁ := OracleComp.sumHandler
      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) h₁
    let g₂ := OracleComp.sumHandler
      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) h₂
    let gf := OracleComp.sumHandler
      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) (fuseStateHandler h₁ h₂)
    change (fun p : (α × S₁) × S₂ => (p.1.1, (p.1.2, p.2))) <$>
        (OracleComp.interpret g₂ ((OracleComp.interpret g₁ (OracleComp.query q >>= k)).run s₁)).run
          s₂ =
      (OracleComp.interpret gf (OracleComp.query q >>= k)).run (s₁, s₂)
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
    cases q with
    | inl m =>
      have hs : ProbOracleComp.sample (spec := spec₂) (ProbComp.unifFin m) =
          OracleComp.query (Sum.inl m) :=
        OracleComp.substitute_query _ _
      have hLift : ∀ {S : Type} {m : Type → Type} [Monad m] {γ : Type} (x : m γ) (s : S),
          (StateT.lift x : StateT S m γ).run s = x >>= fun a => pure (a, s) := fun _ _ => rfl
      simp only [g₁, g₂, gf, OracleComp.sumHandler, hLift, hs, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      exact bind_congr fun x => by
        simpa only [map_eq_bind_pure_comp, Function.comp_def] using ih x s₁ s₂
    | inr q =>
      simp only [g₁, g₂, gf, OracleComp.sumHandler, StateT.run, fuseStateHandler,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      exact bind_congr fun p => by
        simpa only [StateT.run, map_eq_bind_pure_comp, Function.comp_def] using ih p.1.1 p.1.2 p.2


end ForgeryHelpers

/-! ## 2. Strict Oracle-PPT Witnesses for Truncated-Tag Forgery Reductions -/

section TruncatedTagPolyTime

variable {u fullBits τ : ℕ}
variable {BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey Salt CTR Nonce AAD PT CT
  AuthIn : Type}

private theorem isPPTOn_muTruncTagOracleWith_inl [DecidableEq CTR] [DecidableEq AAD]
    [DecidableEq CT]
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits)) :
    IsPPTOn
      (encProd
        (encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt)))
        (encProd (encMuEncQuery u encCTR encAAD encPT)
          (encMuTruncTagState u encCTR encAAD encCT τ)))
      (encProd (encProd encCT (encBitVec τ)) (encMuTruncTagState u encCTR encAAD encCT τ))
      fun p =>
        muTruncTagOracleWith S p.1.1 p.1.2.2
          (fun i x => (S.fullMac (p.1.2.1 i) x).truncate τ) (Sum.inl p.2.1) p.2.2 := by
  let encKeys :=
    encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt))
  let encEq := encMuEncQuery u encCTR encAAD encPT
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  let encSt := encMuTruncTagState u encCTR encAAD encCT τ
  let encDom := encProd encKeys (encProd encEq encSt)
  have hUser : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
        (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.2.1.user)
      encDom (encFinEnum (Fin u)) := by realize_ppt [encDom, encEq]
  have hCtr : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
        (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.2.1.ctr)
      encDom encCTR := by realize_ppt [encDom, encEq]
  have hAad : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
        (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.2.1.aad)
      encDom encAAD := by realize_ppt [encDom, encEq]
  have hPt : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
        (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.2.1.pt)
      encDom encPT := by realize_ppt [encDom, encEq]
  have hEKey := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encEncKey)
    (values := fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
      (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.1.1)
    (by realize_ppt [encDom, encKeys]) hUser
  have hAKey := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encAuthKey)
    (values := fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
      (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.1.2.1)
    (by realize_ppt [encDom, encKeys]) hUser
  have hSalt := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encSalt)
    (values := fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
      (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.1.2.2)
    (by realize_ppt [encDom, encKeys]) hUser
  have hNonce := hDeriveNonce.comp (hSalt.prod hCtr)
  have hCt := hEnc.comp (hEKey.prod (hNonce.prod hPt))
  have hAI := hAuthIn.comp (hNonce.prod (hAad.prod hCt))
  have hTag := ComputableInPolyTime.bitVec_setWidth' τ (hFullMac.comp (hAKey.prod hAI))
  dsimp only [muTruncTagOracleWith]
  realize_ppt

private theorem isPPTOn_muTruncTagOracleWith_inr [DecidableEq CTR] [DecidableEq AAD]
    [DecidableEq CT]
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encCT : CT ↪ List Bool} {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encProd encNonce (encProd encAAD encCT)) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits)) :
    IsPPTOn
      (encProd
        (encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt)))
        (encProd (encMuVerQuery u encCTR encAAD encCT τ)
          (encMuTruncTagState u encCTR encAAD encCT τ)))
      (encProd encBool (encMuTruncTagState u encCTR encAAD encCT τ))
      fun p =>
        muTruncTagOracleWith S p.1.1 p.1.2.2
          (fun i x => (S.fullMac (p.1.2.1 i) x).truncate τ) (Sum.inr p.2.1) p.2.2 := by
  let encKeys :=
    encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt))
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  let encSt := encMuTruncTagState u encCTR encAAD encCT τ
  let encDom := encProd encKeys (encProd encVq encSt)
  have hUser : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
        (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ) => p.2.1.user)
      encDom (encFinEnum (Fin u)) := by realize_ppt [encDom, encVq]
  have hCtr : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
        (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ) => p.2.1.ctr)
      encDom encCTR := by realize_ppt [encDom, encVq]
  have hAadCt : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
        (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ) => (p.2.1.aad, p.2.1.ct))
      encDom (encProd encAAD encCT) := by realize_ppt [encDom, encVq]
  have hAKey := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encAuthKey)
    (values := fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
      (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ) => p.1.2.1)
    (by realize_ppt [encDom, encKeys]) hUser
  have hSalt := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encSalt)
    (values := fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
      (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ) => p.1.2.2)
    (by realize_ppt [encDom, encKeys]) hUser
  have hNonce := hDeriveNonce.comp (hSalt.prod hCtr)
  have hAI := hAuthIn.comp (hNonce.prod hAadCt)
  have hTag := ComputableInPolyTime.bitVec_setWidth' τ (hFullMac.comp (hAKey.prod hAI))
  dsimp only [muTruncTagOracleWith]
  realize_ppt

private theorem isPPTOn_muTruncTagRunWith [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits))
    (cEnc : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => CT × BitVec τ)
    (defaultEnc : MuEncQuery u CTR AAD PT)
    (cVer : OracleCodec Unit (MuVerQuery u CTR AAD CT τ) fun _ => Bool)
    (defaultVer : MuVerQuery u CTR AAD CT τ)
    (hDecEnc : ComputableInPolyTime cEnc.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncREnc : ComputableInPolyTime (fun p => cEnc.encodeReply p.1 p.2)
      (encMuEncReply u τ encCTR encAAD encPT encCT) encBits)
    (hDecVer : ComputableInPolyTime cVer.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuVerQuery u encCTR encAAD encCT τ)))
    (hEncRVer : ComputableInPolyTime (fun p => cVer.encodeReply p.1 p.2)
      (encProd (encMuVerQuery u encCTR encAAD encCT τ) encBool) encBits)
    (AWord : FunctionOracleComp (Unit ⊕ Unit) Unit)
    (hA : IsOraclePPTOn encUnit encUnit fun _ => AWord) :
    IsPPTOn
      (encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt)))
      encBool
      fun keys =>
        muTruncTagRunWith S keys.1 keys.2.2 (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ)
          ((sumElimCodec cEnc cVer).adapt AWord) := by
  let encKeys :=
    encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt))
  let encEq := encMuEncQuery u encCTR encAAD encPT
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  let encSt := encMuTruncTagState u encCTR encAAD encCT τ
  let Dom := ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT
  let computeCt (p : Dom) : CT :=
    S.enc (p.1.1 p.2.user) (S.deriveNonce (p.1.2.2 p.2.user) p.2.ctr) p.2.pt
  have hComputeCt : ComputableInPolyTime computeCt (encProd encKeys encEq) encCT := by
    have hUser : ComputableInPolyTime (fun p : Dom => p.2.user)
        (encProd encKeys encEq) (encFinEnum (Fin u)) := by realize_ppt [encEq]
    have hCtr : ComputableInPolyTime (fun p : Dom => p.2.ctr)
        (encProd encKeys encEq) encCTR := by realize_ppt [encEq]
    have hPt : ComputableInPolyTime (fun p : Dom => p.2.pt)
        (encProd encKeys encEq) encPT := by realize_ppt [encEq]
    have hK := ComputableInPolyTime.finFn_apply' (encIn := encProd encKeys encEq)
      (indexEncoding := encFinEnum (Fin u)) (enc := encEncKey) (values := fun p : Dom => p.1.1)
      (by realize_ppt [encKeys]) hUser
    have hS := ComputableInPolyTime.finFn_apply' (encIn := encProd encKeys encEq)
      (indexEncoding := encFinEnum (Fin u)) (enc := encSalt) (values := fun p : Dom => p.1.2.2)
      (by realize_ppt [encKeys]) hUser
    exact hEnc.comp (hK.prod ((hDeriveNonce.comp (hS.prod hCtr)).prod hPt))
  have hT₁ := isPPTOn_muTruncTagOracleWith_inl S hDeriveNonce hEnc hAuthIn hFullMac
  have hT₂ := isPPTOn_muTruncTagOracleWith_inr (encEncKey := encEncKey) S hDeriveNonce hAuthIn
    hFullMac
  let g₁ (keys : (Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt))
      (eq : MuEncQuery u CTR AAD PT) : ℕ :=
    4 * (encVq ⟨eq.user, eq.ctr, eq.aad, computeCt (keys, eq), 0#τ⟩).length + 4
  have hG₁ : PolyBounded (fun p : Dom => (encProd encKeys encEq p).length) fun p => g₁ p.1 p.2 := by
    have hEntry : ComputableInPolyTime
        (fun p : Dom => (⟨p.2.user, p.2.ctr, p.2.aad, computeCt p, 0#τ⟩ :
          MuVerQuery u CTR AAD CT τ))
        (encProd encKeys encEq) encVq := by realize_ppt [encEq, encVq]
    have hLen := hEntry.polyBounded_length
    dsimp only [g₁]
    growth_poly
  have hRun := isPPTOn_run_sumElimCodec_of_bounded_growth cEnc defaultEnc cVer defaultVer
    hDecEnc hEncREnc hDecVer hEncRVer
    (typed₁ := fun keys eq => muTruncTagOracleWith S keys.1 keys.2.2
      (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ) (Sum.inl eq))
    (typed₂ := fun keys vq => muTruncTagOracleWith S keys.1 keys.2.2
      (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ) (Sum.inr vq))
    (growth₂ := fun _ _ => 0)
    hA (.const ()) hT₁ hT₂ (.const (⟨[], false⟩ : MuTruncTagState u CTR AAD CT τ))
    hG₁ (PolyBounded.const 0)
    (fun keys eq st res hres => by
      let ct := computeCt (keys, eq)
      let tag := (S.fullMac (keys.2.1 eq.user)
        (S.authInput (S.deriveNonce (keys.2.2 eq.user) eq.ctr) eq.aad ct)).truncate τ
      change res ∈ (ProbComp.eval (pure ((ct, tag),
        ⟨⟨eq.user, eq.ctr, eq.aad, ct, tag⟩ :: st.log, st.won⟩))).support at hres
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
      subst hres
      dsimp only [g₁, ct]
      have hT1 := length_encBitVec τ tag
      have hT0 := length_encBitVec τ 0#τ
      enc_len [encSt, encMuTruncTagState_apply, encVq, encMuVerQuery_apply])
    (fun keys vq st res hres => by
      let valid := decide ((S.fullMac (keys.2.1 vq.user)
        (S.authInput (S.deriveNonce (keys.2.2 vq.user) vq.ctr) vq.aad vq.ct)).truncate τ = vq.tag)
      change res ∈ (ProbComp.eval (pure (valid,
        ⟨st.log, st.won || (valid && decide (vq ∉ st.log))⟩))).support at hres
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
      subst hres
      enc_len [encSt, encMuTruncTagState_apply])
  refine (hRun.map (f := fun p => p.2.won) (by realize_ppt)).congr fun keys => ?_
  simp only [muTruncTagRunWith, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    ProbOracleComp.runState, OracleCodec.interpret_adapt]
  have hElim : sumElimStateHandler
      (fun eq => muTruncTagOracleWith S keys.1 keys.2.2
        (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ) (Sum.inl eq))
      (fun vq => muTruncTagOracleWith S keys.1 keys.2.2
        (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ) (Sum.inr vq)) =
      muTruncTagOracleWith S keys.1 keys.2.2
        (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ) := by
    funext q
    cases q <;> rfl
  rw [hElim]
  exact (PMF.bind_pure_comp (fun a : Unit × MuTruncTagState u CTR AAD CT τ => a.2.won) _).symm

private theorem computableInPolyTime_deriveEtMKeysFromPRKs
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encEncKey : EncKey ↪ List Bool}
    {encAuthKey : AuthKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hSplitKey : ComputableInPolyTime S.splitKey encKeyOut (encProd encEncKey encAuthKey))
    (hToSalt : ComputableInPolyTime S.toSalt encKeyOut encSalt) :
    ComputableInPolyTime (deriveEtMKeysFromPRKs S) (encFinFn u encPRK)
      (encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt))) := by
  have hEncK : ComputableInPolyTime
      (fun prks : Fin u → PRK => fun i : Fin u =>
        (S.splitKey (S.expand (prks i) (S.keyLabel i))).1)
      (encFinFn u encPRK) (encFinFn u encEncKey) :=
    ComputableInPolyTime.finFn fun i =>
      (ComputableInPolyTime.fst encEncKey encAuthKey).comp
        (hSplitKey.comp (hExpand.comp
          ((ComputableInPolyTime.finFn_apply encPRK i).prod (.const (S.keyLabel i)))))
  have hAuthK : ComputableInPolyTime
      (fun prks : Fin u → PRK => fun i : Fin u =>
        (S.splitKey (S.expand (prks i) (S.keyLabel i))).2)
      (encFinFn u encPRK) (encFinFn u encAuthKey) :=
    ComputableInPolyTime.finFn fun i =>
      (ComputableInPolyTime.snd encEncKey encAuthKey).comp
        (hSplitKey.comp (hExpand.comp
          ((ComputableInPolyTime.finFn_apply encPRK i).prod (.const (S.keyLabel i)))))
  have hSaltK : ComputableInPolyTime
      (fun prks : Fin u → PRK => fun i : Fin u => S.toSalt (S.expand (prks i) (S.saltLabel i)))
      (encFinFn u encPRK) (encFinFn u encSalt) :=
    ComputableInPolyTime.finFn fun i =>
      hToSalt.comp (hExpand.comp
        ((ComputableInPolyTime.finFn_apply encPRK i).prod (.const (S.saltLabel i))))
  exact hEncK.prod (hAuthK.prod hSaltK)

/-- **Fixed-parameter strict oracle-PPT certificate for `muTruncTagToExtract`**: adapting an
`IsOraclePPTOn` multi-user truncated-tag adversary through `muTruncTagToExtract` yields an
`IsOraclePPTOn` `Extract` PRF adversary under any polynomial-time word codec. -/
theorem isOraclePPTOn_muTruncTagToExtract [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    {encBaseKey : BaseKey ↪ List Bool} {encExtLbl : ExtractLabel ↪ List Bool}
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encEncKey : EncKey ↪ List Bool}
    {encAuthKey : AuthKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hExtract : ComputableInPolyTime (fun p : BaseKey × ExtractLabel => S.extract p.1 p.2)
      (encProd encBaseKey encExtLbl) encPRK)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hSplitKey : ComputableInPolyTime S.splitKey encKeyOut (encProd encEncKey encAuthKey))
    (hToSalt : ComputableInPolyTime S.toSalt encKeyOut encSalt)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits))
    {sampleBaseKey : ProbComp BaseKey} {samplePRK : ProbComp PRK}
    (hSampleBase : IsPPTOn encUnit encBaseKey fun _ => sampleBaseKey)
    (hSamplePRK : IsPPTOn encUnit encPRK fun _ => samplePRK)
    (j : Fin u)
    (cEnc : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => CT × BitVec τ)
    (defaultEnc : MuEncQuery u CTR AAD PT)
    (cVer : OracleCodec Unit (MuVerQuery u CTR AAD CT τ) fun _ => Bool)
    (defaultVer : MuVerQuery u CTR AAD CT τ)
    (hDecEnc : ComputableInPolyTime cEnc.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncREnc : ComputableInPolyTime (fun p => cEnc.encodeReply p.1 p.2)
      (encMuEncReply u τ encCTR encAAD encPT encCT) encBits)
    (hDecVer : ComputableInPolyTime cVer.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuVerQuery u encCTR encAAD encCT τ)))
    (hEncRVer : ComputableInPolyTime (fun p => cVer.encodeReply p.1 p.2)
      (encProd (encMuVerQuery u encCTR encAAD encCT τ) encBool) encBits)
    (cOut : OracleCodec Unit ExtractLabel fun _ => PRK)
    (replyCap : ExtractLabel → ℕ) (decodeReply : ExtractLabel → List Bool → PRK)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encExtLbl (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encExtLbl encUnary)
    (hDecOut : ComputableInPolyTime (fun p : ExtractLabel × List Bool => decodeReply p.1 p.2)
      (encProd encExtLbl encBits) encPRK)
    (AWord : FunctionOracleComp (Unit ⊕ Unit) Unit)
    (hA : IsOraclePPTOn encUnit encUnit fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      cOut.toWord replyCap decodeReply
        (muTruncTagToExtract S sampleBaseKey samplePRK j
          ((sumElimCodec cEnc cVer).adapt AWord)) := by
  have hRun := isPPTOn_muTruncTagRunWith S hDeriveNonce hEnc hAuthIn hFullMac
    cEnc defaultEnc cVer defaultVer hDecEnc hEncREnc hDecVer hEncRVer AWord hA
  have hPRK : ComputableInPolyTime
      (fun p : ((Fin u → BaseKey) × (Fin u → PRK)) × PRK => fun i : Fin u =>
        if i.val < j.val then p.1.2 i else if i = j then p.2
        else S.extract (p.1.1 i) S.extractLabel)
      (encProd (encProd (encFinFn u encBaseKey) (encFinFn u encPRK)) encPRK)
      (encFinFn u encPRK) := by
    refine ComputableInPolyTime.finFn fun i => ?_
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      exact (ComputableInPolyTime.finFn_apply encPRK i).comp (by realize_ppt)
    · by_cases heq : i = j
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        realize_ppt
      · simp only [hlt, heq, ↓reduceIte]
        exact hExtract.comp (((ComputableInPolyTime.finFn_apply encBaseKey i).comp
          (by realize_ppt)).prod (.const S.extractLabel))
  let mkKeys (p : ((Fin u → BaseKey) × (Fin u → PRK)) × PRK) :
      (Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt) :=
    deriveEtMKeysFromPRKs S fun i =>
      if i.val < j.val then p.1.2 i else if i = j then p.2 else S.extract (p.1.1 i) S.extractLabel
  have hPrep : ComputableInPolyTime mkKeys
      (encProd (encProd (encFinFn u encBaseKey) (encFinFn u encPRK)) encPRK)
      (encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt))) :=
    (computableInPolyTime_deriveEtMKeysFromPRKs S hExpand hSplitKey hToSalt).comp hPRK
  have hPair := isPPTOn_replicateFin2 (u := u) hSampleBase hSamplePRK
  have hQ : IsOraclePPTOn (encProd (encFinFn u encBaseKey) (encFinFn u encPRK)) encPRK
      fun _ => cOut.queryWord replyCap decodeReply S.extractLabel :=
    IsOraclePPTOn.queryWord cOut (hEncOut.comp (.const S.extractLabel))
      (hCapOut.comp (.const S.extractLabel))
      (hDecOut.comp ((ComputableInPolyTime.const S.extractLabel).prod
        (ComputableInPolyTime.snd _ _)))
  have hTail := (hRun.preprocess hPrep).isOraclePPTOn (Operation := Unit)
  refine (hPair.isOraclePPTOn.bind (hQ.bind_with
    (second := fun pair prkJ =>
      let keys := mkKeys (pair, prkJ)
      ProbOracleComp.sample (muTruncTagRunWith S keys.1 keys.2.2
        (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ)
        ((sumElimCodec cEnc cVer).adapt AWord))) hTail)).of_eq fun _ => ?_
  simp only [muTruncTagToExtract, mkKeys, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc,
    pure_bind]

private theorem computableInPolyTime_expandEtMPrep
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encEncKey : EncKey ↪ List Bool}
    {encAuthKey : AuthKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hSplitKey : ComputableInPolyTime S.splitKey encKeyOut (encProd encEncKey encAuthKey))
    (hToSalt : ComputableInPolyTime S.toSalt encKeyOut encSalt) (j : Fin u) :
    ComputableInPolyTime
      (fun p : (((Fin u → PRK) × (Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
          KeyOut) × KeyOut =>
        ((fun i : Fin u =>
            if i.val < j.val then p.1.1.2.1 i
            else if i = j then (S.splitKey p.1.2).1
            else (S.splitKey (S.expand (p.1.1.1 i) (S.keyLabel i))).1),
         (fun i : Fin u =>
            if i.val < j.val then p.1.1.2.2.1 i
            else if i = j then (S.splitKey p.1.2).2
            else (S.splitKey (S.expand (p.1.1.1 i) (S.keyLabel i))).2),
         (fun i : Fin u =>
            if i.val < j.val then p.1.1.2.2.2 i
            else if i = j then S.toSalt p.2
            else S.toSalt (S.expand (p.1.1.1 i) (S.saltLabel i)))))
      (encProd (encProd (encProd (encFinFn u encPRK) (encProd (encFinFn u encEncKey)
        (encProd (encFinFn u encAuthKey) (encFinFn u encSalt)))) encKeyOut) encKeyOut)
      (encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt))) := by
  let encTuple := encProd (encFinFn u encPRK) (encProd (encFinFn u encEncKey)
    (encProd (encFinFn u encAuthKey) (encFinFn u encSalt)))
  let encDom := encProd (encProd encTuple encKeyOut) encKeyOut
  have hE : ComputableInPolyTime
      (fun p : (((Fin u → PRK) × (Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
        KeyOut) × KeyOut => fun i : Fin u =>
        if i.val < j.val then p.1.1.2.1 i
        else if i = j then (S.splitKey p.1.2).1
        else (S.splitKey (S.expand (p.1.1.1 i) (S.keyLabel i))).1)
      encDom (encFinFn u encEncKey) := by
    refine ComputableInPolyTime.finFn fun i => ?_
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      exact (ComputableInPolyTime.finFn_apply encEncKey i).comp (by realize_ppt [encDom, encTuple])
    · by_cases heq : i = j
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        exact (ComputableInPolyTime.fst encEncKey encAuthKey).comp
          (hSplitKey.comp (by realize_ppt [encDom]))
      · simp only [hlt, heq, ↓reduceIte]
        exact (ComputableInPolyTime.fst encEncKey encAuthKey).comp
          (hSplitKey.comp (hExpand.comp
            (((ComputableInPolyTime.finFn_apply encPRK i).comp
              (by realize_ppt [encDom, encTuple])).prod (.const (S.keyLabel i)))))
  have hAu : ComputableInPolyTime
      (fun p : (((Fin u → PRK) × (Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
        KeyOut) × KeyOut => fun i : Fin u =>
        if i.val < j.val then p.1.1.2.2.1 i
        else if i = j then (S.splitKey p.1.2).2
        else (S.splitKey (S.expand (p.1.1.1 i) (S.keyLabel i))).2)
      encDom (encFinFn u encAuthKey) := by
    refine ComputableInPolyTime.finFn fun i => ?_
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      exact (ComputableInPolyTime.finFn_apply encAuthKey i).comp (by realize_ppt [encDom, encTuple])
    · by_cases heq : i = j
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        exact (ComputableInPolyTime.snd encEncKey encAuthKey).comp
          (hSplitKey.comp (by realize_ppt [encDom]))
      · simp only [hlt, heq, ↓reduceIte]
        exact (ComputableInPolyTime.snd encEncKey encAuthKey).comp
          (hSplitKey.comp (hExpand.comp
            (((ComputableInPolyTime.finFn_apply encPRK i).comp
              (by realize_ppt [encDom, encTuple])).prod (.const (S.keyLabel i)))))
  have hSa : ComputableInPolyTime
      (fun p : (((Fin u → PRK) × (Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
        KeyOut) × KeyOut => fun i : Fin u =>
        if i.val < j.val then p.1.1.2.2.2 i
        else if i = j then S.toSalt p.2
        else S.toSalt (S.expand (p.1.1.1 i) (S.saltLabel i)))
      encDom (encFinFn u encSalt) := by
    refine ComputableInPolyTime.finFn fun i => ?_
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      exact (ComputableInPolyTime.finFn_apply encSalt i).comp (by realize_ppt [encDom, encTuple])
    · by_cases heq : i = j
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        exact hToSalt.comp (by realize_ppt [encDom])
      · simp only [hlt, heq, ↓reduceIte]
        exact hToSalt.comp (hExpand.comp
          (((ComputableInPolyTime.finFn_apply encPRK i).comp
            (by realize_ppt [encDom, encTuple])).prod (.const (S.saltLabel i))))
  exact hE.prod (hAu.prod hSa)

/-- **Fixed-parameter strict oracle-PPT certificate for `muTruncTagToExpand`**: adapting an
`IsOraclePPTOn` multi-user truncated-tag adversary through `muTruncTagToExpand` yields an
`IsOraclePPTOn` `Expand` PRF adversary under any polynomial-time word codec. -/
theorem isOraclePPTOn_muTruncTagToExpand [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encEncKey : EncKey ↪ List Bool}
    {encAuthKey : AuthKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hSplitKey : ComputableInPolyTime S.splitKey encKeyOut (encProd encEncKey encAuthKey))
    (hToSalt : ComputableInPolyTime S.toSalt encKeyOut encSalt)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits))
    {samplePRK : ProbComp PRK} {sampleEncKey : ProbComp EncKey}
    {sampleAuthKey : ProbComp AuthKey} {sampleSalt : ProbComp Salt}
    (hSamplePRK : IsPPTOn encUnit encPRK fun _ => samplePRK)
    (hSampleEnc : IsPPTOn encUnit encEncKey fun _ => sampleEncKey)
    (hSampleAuth : IsPPTOn encUnit encAuthKey fun _ => sampleAuthKey)
    (hSampleSalt : IsPPTOn encUnit encSalt fun _ => sampleSalt)
    (j : Fin u)
    (cEnc : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => CT × BitVec τ)
    (defaultEnc : MuEncQuery u CTR AAD PT)
    (cVer : OracleCodec Unit (MuVerQuery u CTR AAD CT τ) fun _ => Bool)
    (defaultVer : MuVerQuery u CTR AAD CT τ)
    (hDecEnc : ComputableInPolyTime cEnc.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncREnc : ComputableInPolyTime (fun p => cEnc.encodeReply p.1 p.2)
      (encMuEncReply u τ encCTR encAAD encPT encCT) encBits)
    (hDecVer : ComputableInPolyTime cVer.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuVerQuery u encCTR encAAD encCT τ)))
    (hEncRVer : ComputableInPolyTime (fun p => cVer.encodeReply p.1 p.2)
      (encProd (encMuVerQuery u encCTR encAAD encCT τ) encBool) encBits)
    (cOut : OracleCodec Unit ExpandLabel fun _ => KeyOut)
    (replyCap : ExpandLabel → ℕ) (decodeReply : ExpandLabel → List Bool → KeyOut)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encExpLbl (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encExpLbl encUnary)
    (hDecOut : ComputableInPolyTime (fun p : ExpandLabel × List Bool => decodeReply p.1 p.2)
      (encProd encExpLbl encBits) encKeyOut)
    (AWord : FunctionOracleComp (Unit ⊕ Unit) Unit)
    (hA : IsOraclePPTOn encUnit encUnit fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      cOut.toWord replyCap decodeReply
        (muTruncTagToExpand S samplePRK sampleEncKey sampleAuthKey sampleSalt j
          ((sumElimCodec cEnc cVer).adapt AWord)) := by
  let encTuple := encProd (encFinFn u encPRK) (encProd (encFinFn u encEncKey)
    (encProd (encFinFn u encAuthKey) (encFinFn u encSalt)))
  have hRun := isPPTOn_muTruncTagRunWith S hDeriveNonce hEnc hAuthIn hFullMac
    cEnc defaultEnc cVer defaultVer hDecEnc hEncREnc hDecVer hEncRVer AWord hA
  have hPrep := computableInPolyTime_expandEtMPrep S hExpand hSplitKey hToSalt j
  have hSampleTuple := isPPTOn_replicateFin4 (u := u) hSamplePRK hSampleEnc hSampleAuth hSampleSalt
  have hQK : IsOraclePPTOn encTuple encKeyOut fun _ =>
      cOut.queryWord replyCap decodeReply (S.keyLabel j) :=
    IsOraclePPTOn.queryWord cOut (hEncOut.comp (.const (S.keyLabel j)))
      (hCapOut.comp (.const (S.keyLabel j)))
      (hDecOut.comp ((ComputableInPolyTime.const (S.keyLabel j)).prod
        (ComputableInPolyTime.snd _ _)))
  have hQS : IsOraclePPTOn (encProd encTuple encKeyOut) encKeyOut fun _ =>
      cOut.queryWord replyCap decodeReply (S.saltLabel j) :=
    IsOraclePPTOn.queryWord cOut (hEncOut.comp (.const (S.saltLabel j)))
      (hCapOut.comp (.const (S.saltLabel j)))
      (hDecOut.comp ((ComputableInPolyTime.const (S.saltLabel j)).prod
        (ComputableInPolyTime.snd _ _)))
  let mkKeys (p : (((Fin u → PRK) × (Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
      KeyOut) × KeyOut) : (Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt) :=
    ((fun i : Fin u =>
        if i.val < j.val then p.1.1.2.1 i else if i = j then (S.splitKey p.1.2).1
        else (S.splitKey (S.expand (p.1.1.1 i) (S.keyLabel i))).1),
     (fun i : Fin u =>
        if i.val < j.val then p.1.1.2.2.1 i else if i = j then (S.splitKey p.1.2).2
        else (S.splitKey (S.expand (p.1.1.1 i) (S.keyLabel i))).2),
     (fun i : Fin u =>
        if i.val < j.val then p.1.1.2.2.2 i else if i = j then S.toSalt p.2
        else S.toSalt (S.expand (p.1.1.1 i) (S.saltLabel i))))
  have hRunO := (hRun.preprocess hPrep).isOraclePPTOn (Operation := Unit)
  have hStep2 := hQS.bind_with (second := fun p sOut =>
    let keys := mkKeys (p, sOut)
    ProbOracleComp.sample (muTruncTagRunWith S keys.1 keys.2.2
      (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ)
      ((sumElimCodec cEnc cVer).adapt AWord))) hRunO
  have hStep1 := hQK.bind_with (second := fun t kOut => do
      let sOut ← cOut.queryWord replyCap decodeReply (S.saltLabel j)
      let keys := mkKeys ((t, kOut), sOut)
      ProbOracleComp.sample (muTruncTagRunWith S keys.1 keys.2.2
        (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ)
        ((sumElimCodec cEnc cVer).adapt AWord))) hStep2
  refine (hSampleTuple.isOraclePPTOn.bind hStep1).of_eq fun _ => ?_
  simp only [muTruncTagToExpand, mkKeys, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc,
    pure_bind]

private theorem isOraclePPTOn_muTruncTagMultiMACHandler_inl [DecidableEq CTR] [DecidableEq AAD]
    [DecidableEq CT]
    {encEncKey : EncKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn)
    (cOut : OracleCodec Unit (Fin u × AuthIn) fun _ => BitVec fullBits)
    (replyCap : Fin u × AuthIn → ℕ) (decodeReply : Fin u × AuthIn → List Bool → BitVec fullBits)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery (encProd (encFinEnum (Fin u)) encAuthIn)
      (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap (encProd (encFinEnum (Fin u)) encAuthIn) encUnary)
    (hDecOut : ComputableInPolyTime
      (fun p : (Fin u × AuthIn) × List Bool => decodeReply p.1 p.2)
      (encProd (encProd (encFinEnum (Fin u)) encAuthIn) encBits) (encBitVec fullBits)) :
    IsOraclePPTOn
      (encProd (encProd (encFinFn u encEncKey) (encFinFn u encSalt))
        (encProd (encMuEncQuery u encCTR encAAD encPT)
          (encMuTruncTagState u encCTR encAAD encCT τ)))
      (encProd (encProd encCT (encBitVec τ)) (encMuTruncTagState u encCTR encAAD encCT τ))
      fun p => cOut.toWord replyCap decodeReply
        (muTruncTagMultiMACHandler S p.1.1 p.1.2 (Sum.inl p.2.1) p.2.2) := by
  let encCaller := encProd (encFinFn u encEncKey) (encFinFn u encSalt)
  let encEq := encMuEncQuery u encCTR encAAD encPT
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  let encSt := encMuTruncTagState u encCTR encAAD encCT τ
  let encDom := encProd encCaller (encProd encEq encSt)
  have hQOut := IsOraclePPTOn.queryWord cOut hEncOut hCapOut hDecOut
  have hUser : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt)) ×
        (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.2.1.user)
      encDom (encFinEnum (Fin u)) := by realize_ppt [encDom, encEq]
  have hCtr : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt)) ×
        (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.2.1.ctr)
      encDom encCTR := by realize_ppt [encDom, encEq]
  have hAad : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt)) ×
        (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.2.1.aad)
      encDom encAAD := by realize_ppt [encDom, encEq]
  have hPt : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt)) ×
        (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.2.1.pt)
      encDom encPT := by realize_ppt [encDom, encEq]
  have hK := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encEncKey)
    (values := fun p : ((Fin u → EncKey) × (Fin u → Salt)) ×
      (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.1.1)
    (by realize_ppt [encDom, encCaller]) hUser
  have hSalt := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encSalt)
    (values := fun p : ((Fin u → EncKey) × (Fin u → Salt)) ×
      (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.1.2)
    (by realize_ppt [encDom, encCaller]) hUser
  have hNonce := hDeriveNonce.comp (hSalt.prod hCtr)
  have hCt := hEnc.comp (hK.prod (hNonce.prod hPt))
  have hAI := hAuthIn.comp (hNonce.prod (hAad.prod hCt))
  have hCall : IsOraclePPTOn encDom (encBitVec fullBits)
      fun p => cOut.queryWord replyCap decodeReply
        (p.2.1.user, S.authInput (S.deriveNonce (p.1.2 p.2.1.user) p.2.1.ctr) p.2.1.aad
          (S.enc (p.1.1 p.2.1.user) (S.deriveNonce (p.1.2 p.2.1.user) p.2.1.ctr) p.2.1.pt)) :=
    hQOut.preprocess (hUser.prod hAI)
  have hCt' := hCt.comp (ComputableInPolyTime.fst encDom (encBitVec fullBits))
  have hTag' : ComputableInPolyTime
      (fun r : (((Fin u → EncKey) × (Fin u → Salt)) ×
        (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ)) × BitVec fullBits =>
        r.2.truncate τ)
      (encProd encDom (encBitVec fullBits)) (encBitVec τ) :=
    ComputableInPolyTime.bitVec_setWidth' τ (ComputableInPolyTime.snd _ _)
  have hPost : ComputableInPolyTime
      (fun r : (((Fin u → EncKey) × (Fin u → Salt)) ×
          (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ)) × BitVec fullBits =>
        let ct := S.enc (r.1.1.1 r.1.2.1.user)
          (S.deriveNonce (r.1.1.2 r.1.2.1.user) r.1.2.1.ctr) r.1.2.1.pt
        let tag := r.2.truncate τ
        ((ct, tag), ⟨⟨r.1.2.1.user, r.1.2.1.ctr, r.1.2.1.aad, ct, tag⟩ :: r.1.2.2.log,
          r.1.2.2.won⟩))
      (encProd encDom (encBitVec fullBits)) (encProd (encProd encCT (encBitVec τ)) encSt) := by
    realize_ppt [encDom, encEq, encSt]
  refine (hCall.map_with (f := fun p fullTag =>
    let ct := S.enc (p.1.1 p.2.1.user) (S.deriveNonce (p.1.2 p.2.1.user) p.2.1.ctr) p.2.1.pt
    let tag := fullTag.truncate τ
    ((ct, tag), ⟨⟨p.2.1.user, p.2.1.ctr, p.2.1.aad, ct, tag⟩ :: p.2.2.log, p.2.2.won⟩))
    hPost).of_eq fun ⟨keys, eq, st⟩ => ?_
  let ct := S.enc (keys.1 eq.user) (S.deriveNonce (keys.2 eq.user) eq.ctr) eq.pt
  let ai := S.authInput (S.deriveNonce (keys.2 eq.user) eq.ctr) eq.aad ct
  change (fun fullTag : BitVec fullBits =>
      ((ct, fullTag.truncate τ),
        ({ log := { user := eq.user, ctr := eq.ctr, aad := eq.aad, ct := ct,
                    tag := fullTag.truncate τ } :: st.log,
           won := st.won } : MuTruncTagState u CTR AAD CT τ))) <$>
      cOut.queryWord replyCap decodeReply (eq.user, ai) =
    cOut.toWord replyCap decodeReply
      (ProbOracleComp.query (eq.user, ai) >>= fun fullTag =>
        pure ((ct, fullTag.truncate τ),
          ({ log := { user := eq.user, ctr := eq.ctr, aad := eq.aad, ct := ct,
                      tag := fullTag.truncate τ } :: st.log,
             won := st.won } : MuTruncTagState u CTR AAD CT τ)))
  simp only [OracleCodec.toWord, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, Function.comp_def]

private theorem isOraclePPTOn_muTruncTagMultiMACHandler_inr [DecidableEq CTR] [DecidableEq AAD]
    [DecidableEq CT]
    {encEncKey : EncKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encCT : CT ↪ List Bool} {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encProd encNonce (encProd encAAD encCT)) encAuthIn)
    (cOut : OracleCodec Unit (Fin u × AuthIn) fun _ => BitVec fullBits)
    (replyCap : Fin u × AuthIn → ℕ) (decodeReply : Fin u × AuthIn → List Bool → BitVec fullBits)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery (encProd (encFinEnum (Fin u)) encAuthIn)
      (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap (encProd (encFinEnum (Fin u)) encAuthIn) encUnary)
    (hDecOut : ComputableInPolyTime
      (fun p : (Fin u × AuthIn) × List Bool => decodeReply p.1 p.2)
      (encProd (encProd (encFinEnum (Fin u)) encAuthIn) encBits) (encBitVec fullBits)) :
    IsOraclePPTOn
      (encProd (encProd (encFinFn u encEncKey) (encFinFn u encSalt))
        (encProd (encMuVerQuery u encCTR encAAD encCT τ)
          (encMuTruncTagState u encCTR encAAD encCT τ)))
      (encProd encBool (encMuTruncTagState u encCTR encAAD encCT τ))
      fun p => cOut.toWord replyCap decodeReply
        (muTruncTagMultiMACHandler S p.1.1 p.1.2 (Sum.inr p.2.1) p.2.2) := by
  let encCaller := encProd (encFinFn u encEncKey) (encFinFn u encSalt)
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  let encSt := encMuTruncTagState u encCTR encAAD encCT τ
  let encDom := encProd encCaller (encProd encVq encSt)
  have hQOut := IsOraclePPTOn.queryWord cOut hEncOut hCapOut hDecOut
  have hUser : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt)) ×
        (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ) => p.2.1.user)
      encDom (encFinEnum (Fin u)) := by realize_ppt [encDom, encVq]
  have hCtr : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt)) ×
        (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ) => p.2.1.ctr)
      encDom encCTR := by realize_ppt [encDom, encVq]
  have hAadCt : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt)) ×
        (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ) => (p.2.1.aad, p.2.1.ct))
      encDom (encProd encAAD encCT) := by realize_ppt [encDom, encVq]
  have hSalt := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encSalt)
    (values := fun p : ((Fin u → EncKey) × (Fin u → Salt)) ×
      (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ) => p.1.2)
    (by realize_ppt [encDom, encCaller]) hUser
  have hNonce := hDeriveNonce.comp (hSalt.prod hCtr)
  have hAI := hAuthIn.comp (hNonce.prod hAadCt)
  have hCall : IsOraclePPTOn encDom (encBitVec fullBits)
      fun p => cOut.queryWord replyCap decodeReply
        (p.2.1.user, S.authInput (S.deriveNonce (p.1.2 p.2.1.user) p.2.1.ctr) p.2.1.aad
          p.2.1.ct) :=
    hQOut.preprocess (hUser.prod hAI)
  have hTag' : ComputableInPolyTime
      (fun r : (((Fin u → EncKey) × (Fin u → Salt)) ×
        (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ)) × BitVec fullBits =>
        r.2.truncate τ)
      (encProd encDom (encBitVec fullBits)) (encBitVec τ) :=
    ComputableInPolyTime.bitVec_setWidth' τ (ComputableInPolyTime.snd _ _)
  have hPost : ComputableInPolyTime
      (fun r : (((Fin u → EncKey) × (Fin u → Salt)) ×
          (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ)) × BitVec fullBits =>
        let valid := decide (r.2.truncate τ = r.1.2.1.tag)
        let fresh := decide (r.1.2.1 ∉ r.1.2.2.log)
        (valid, ⟨r.1.2.2.log, r.1.2.2.won || (valid && fresh)⟩))
      (encProd encDom (encBitVec fullBits)) (encProd encBool encSt) := by
    realize_ppt [encDom, encVq, encSt]
  refine (hCall.map_with
    (f := fun (p : ((Fin u → EncKey) × (Fin u → Salt)) ×
        (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ)) (fullTag : BitVec fullBits) =>
      let valid := decide (fullTag.truncate τ = p.2.1.tag)
      let fresh := decide (p.2.1 ∉ p.2.2.log)
      (valid, ⟨p.2.2.log, p.2.2.won || (valid && fresh)⟩)) hPost).of_eq fun ⟨keys, vq, st⟩ => ?_
  let ai := S.authInput (S.deriveNonce (keys.2 vq.user) vq.ctr) vq.aad vq.ct
  change (fun fullTag : BitVec fullBits =>
      let valid := decide (fullTag.truncate τ = vq.tag)
      let fresh := decide (vq ∉ st.log)
      (valid, ({ log := st.log, won := st.won || (valid && fresh) } :
        MuTruncTagState u CTR AAD CT τ))) <$>
      cOut.queryWord replyCap decodeReply (vq.user, ai) =
    cOut.toWord replyCap decodeReply
      (ProbOracleComp.query (vq.user, ai) >>= fun fullTag =>
        let valid := decide (fullTag.truncate τ = vq.tag)
        let fresh := decide (vq ∉ st.log)
        pure (valid, ({ log := st.log, won := st.won || (valid && fresh) } :
          MuTruncTagState u CTR AAD CT τ)))
  simp only [OracleCodec.toWord, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, Function.comp_def]

/-- **Fixed-parameter strict oracle-PPT certificate for `muTruncTagToMultiMAC`**: adapting an
`IsOraclePPTOn` multi-user truncated-tag adversary through `muTruncTagToMultiMAC` yields an
`IsOraclePPTOn` multi-key MAC PRF adversary under any polynomial-time word codec. -/
theorem isOraclePPTOn_muTruncTagToMultiMAC [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    {encEncKey : EncKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn)
    (cEnc : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => CT × BitVec τ)
    (defaultEnc : MuEncQuery u CTR AAD PT)
    (cVer : OracleCodec Unit (MuVerQuery u CTR AAD CT τ) fun _ => Bool)
    (defaultVer : MuVerQuery u CTR AAD CT τ)
    (hDecEnc : ComputableInPolyTime cEnc.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncREnc : ComputableInPolyTime (fun p => cEnc.encodeReply p.1 p.2)
      (encMuEncReply u τ encCTR encAAD encPT encCT) encBits)
    (hDecVer : ComputableInPolyTime cVer.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuVerQuery u encCTR encAAD encCT τ)))
    (hEncRVer : ComputableInPolyTime (fun p => cVer.encodeReply p.1 p.2)
      (encProd (encMuVerQuery u encCTR encAAD encCT τ) encBool) encBits)
    (cOut : OracleCodec Unit (Fin u × AuthIn) fun _ => BitVec fullBits)
    (replyCap : Fin u × AuthIn → ℕ) (decodeReply : Fin u × AuthIn → List Bool → BitVec fullBits)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery (encProd (encFinEnum (Fin u)) encAuthIn)
      (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap (encProd (encFinEnum (Fin u)) encAuthIn) encUnary)
    (hDecOut : ComputableInPolyTime
      (fun p : (Fin u × AuthIn) × List Bool => decodeReply p.1 p.2)
      (encProd (encProd (encFinEnum (Fin u)) encAuthIn) encBits) (encBitVec fullBits))
    (AWord : FunctionOracleComp (Unit ⊕ Unit) Unit)
    (hA : IsOraclePPTOn encUnit encUnit fun _ => AWord) :
    IsOraclePPTOn (encProd (encFinFn u encEncKey) (encFinFn u encSalt)) encBool fun p =>
      cOut.toWord replyCap decodeReply
        (muTruncTagToMultiMAC S p.1 p.2 ((sumElimCodec cEnc cVer).adapt AWord)) := by
  let encCaller := encProd (encFinFn u encEncKey) (encFinFn u encSalt)
  let encEq := encMuEncQuery u encCTR encAAD encPT
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  let encSt := encMuTruncTagState u encCTR encAAD encCT τ
  let computeCt (p : ((Fin u → EncKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT) : CT :=
    S.enc (p.1.1 p.2.user) (S.deriveNonce (p.1.2 p.2.user) p.2.ctr) p.2.pt
  have hComputeCt : ComputableInPolyTime computeCt (encProd encCaller encEq) encCT := by
    have hUser : ComputableInPolyTime
        (fun p : ((Fin u → EncKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT => p.2.user)
        (encProd encCaller encEq) (encFinEnum (Fin u)) := by realize_ppt [encEq]
    have hCtr : ComputableInPolyTime
        (fun p : ((Fin u → EncKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT => p.2.ctr)
        (encProd encCaller encEq) encCTR := by realize_ppt [encEq]
    have hPt : ComputableInPolyTime
        (fun p : ((Fin u → EncKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT => p.2.pt)
        (encProd encCaller encEq) encPT := by realize_ppt [encEq]
    have hK := ComputableInPolyTime.finFn_apply' (encIn := encProd encCaller encEq)
      (indexEncoding := encFinEnum (Fin u)) (enc := encEncKey)
      (values := fun p : ((Fin u → EncKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT => p.1.1)
      (by realize_ppt [encCaller]) hUser
    have hS := ComputableInPolyTime.finFn_apply' (encIn := encProd encCaller encEq)
      (indexEncoding := encFinEnum (Fin u)) (enc := encSalt)
      (values := fun p : ((Fin u → EncKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT => p.1.2)
      (by realize_ppt [encCaller]) hUser
    exact hEnc.comp (hK.prod ((hDeriveNonce.comp (hS.prod hCtr)).prod hPt))
  have hT₁ := isOraclePPTOn_muTruncTagMultiMACHandler_inl S hDeriveNonce hEnc hAuthIn
    cOut replyCap decodeReply hEncOut hCapOut hDecOut
  have hT₂ := isOraclePPTOn_muTruncTagMultiMACHandler_inr (encEncKey := encEncKey) S hDeriveNonce
    hAuthIn cOut replyCap decodeReply hEncOut hCapOut hDecOut
  let g₁ (keys : (Fin u → EncKey) × (Fin u → Salt)) (eq : MuEncQuery u CTR AAD PT) : ℕ :=
    4 * (encVq ⟨eq.user, eq.ctr, eq.aad, computeCt (keys, eq), 0#τ⟩).length + 4
  have hG₁ : PolyBounded (fun p : ((Fin u → EncKey) × (Fin u → Salt)) ×
      MuEncQuery u CTR AAD PT => (encProd encCaller encEq p).length) fun p => g₁ p.1 p.2 := by
    have hEntry : ComputableInPolyTime
        (fun p : ((Fin u → EncKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT =>
          (⟨p.2.user, p.2.ctr, p.2.aad, computeCt p, 0#τ⟩ : MuVerQuery u CTR AAD CT τ))
        (encProd encCaller encEq) encVq := by realize_ppt [encEq, encVq]
    have hLen := hEntry.polyBounded_length
    dsimp only [g₁]
    growth_poly
  have hRun := isOraclePPTOn_run_sumElimCodec_open_of_bounded_growth cEnc defaultEnc cVer defaultVer
    hDecEnc hEncREnc hDecVer hEncRVer
    (typed₁ := fun keys eq st => cOut.toWord replyCap decodeReply
      (muTruncTagMultiMACHandler S keys.1 keys.2 (Sum.inl eq) st))
    (typed₂ := fun keys vq st => cOut.toWord replyCap decodeReply
      (muTruncTagMultiMACHandler S keys.1 keys.2 (Sum.inr vq) st))
    (growth₂ := fun _ _ => 0)
    hA (.const ()) hT₁ hT₂ (.const (⟨[], false⟩ : MuTruncTagState u CTR AAD CT τ))
    hG₁ (PolyBounded.const 0)
    (fun keys eq st res hres => by
      let ct := computeCt (keys, eq)
      let ai := S.authInput (S.deriveNonce (keys.2 eq.user) eq.ctr) eq.aad ct
      change res ∈ OracleComp.support (cOut.toWord replyCap decodeReply
        (ProbOracleComp.query (eq.user, ai) >>= fun fullTag =>
          pure ((ct, fullTag.truncate τ),
            ⟨⟨eq.user, eq.ctr, eq.aad, ct, fullTag.truncate τ⟩ :: st.log, st.won⟩))) at hres
      simp only [OracleCodec.toWord, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure] at hres
      obtain ⟨fullTag, _, hmem⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hmem
      dsimp only [g₁, ct, computeCt]
      have hT1 := length_encBitVec τ (fullTag.truncate τ)
      have hT0 := length_encBitVec τ 0#τ
      enc_len [encSt, encMuTruncTagState_apply, encVq, encMuVerQuery_apply])
    (fun keys vq st res hres => by
      let ai := S.authInput (S.deriveNonce (keys.2 vq.user) vq.ctr) vq.aad vq.ct
      change res ∈ OracleComp.support (cOut.toWord replyCap decodeReply
        (ProbOracleComp.query (vq.user, ai) >>= fun fullTag =>
          let valid := decide (fullTag.truncate τ = vq.tag)
          let fresh := decide (vq ∉ st.log)
          pure (valid, ⟨st.log, st.won || (valid && fresh)⟩))) at hres
      simp only [OracleCodec.toWord, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure] at hres
      obtain ⟨fullTag, _, hmem⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hmem
      enc_len [encSt, encMuTruncTagState_apply])
  refine (hRun.map (f := fun p => p.2.won) (by realize_ppt)).of_eq fun keys => ?_
  simp only [muTruncTagToMultiMAC, OracleCodec.toWord, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp]
  rw [simulate_run_interpret_sumHandler]
  simp only [runStateOpen]
  rw [OracleCodec.interpret_adapt]
  have hElim : sumElimStateHandler
      (fun eq st => cOut.toWord replyCap decodeReply
        (muTruncTagMultiMACHandler S keys.1 keys.2 (Sum.inl eq) st))
      (fun vq st => cOut.toWord replyCap decodeReply
        (muTruncTagMultiMACHandler S keys.1 keys.2 (Sum.inr vq) st)) =
      fun q st => ProbOracleComp.simulate (cOut.queryWord replyCap decodeReply)
        (muTruncTagMultiMACHandler S keys.1 keys.2 q st) := by
    funext q
    cases q <;> rfl
  exact congrArg (fun (h : (q : MuEncQuery u CTR AAD PT ⊕ MuVerQuery u CTR AAD CT τ) →
      StateT (MuTruncTagState u CTR AAD CT τ) (FunctionOracleComp Unit)
        (muTruncTagSpec u CTR AAD PT CT τ q)) =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          ((sumElimCodec cEnc cVer).functionOracle h))
        AWord).run ⟨[], false⟩ >>= fun p => pure p.2.won) hElim

private theorem isOraclePPTOn_muTruncTagMACHandler [DecidableEq AuthIn]
    {encAuthKey : AuthKey ↪ List Bool} {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits))
    {sampleFullTag : ProbComp (BitVec fullBits)}
    (hSampleTag : IsPPTOn encUnit (encBitVec fullBits) fun _ => sampleFullTag)
    (j : Fin u)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encAuthIn (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encAuthIn encUnary)
    (hDecOut : ComputableInPolyTime (fun p : AuthIn × List Bool => decodeReply p.1 p.2)
      (encProd encAuthIn encBits) (encBitVec fullBits)) :
    IsOraclePPTOn
      (encProd (encFinFn u encAuthKey)
        (encProd (encProd (encFinEnum (Fin u)) encAuthIn)
          (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits)))))
      (encProd (encBitVec fullBits)
        (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits))))
      fun p => cOut.toWord replyCap decodeReply
        (muTruncTagMACHandler S sampleFullTag j p.1 p.2.1 p.2.2) := by
  let encK := encProd (encFinEnum (Fin u)) encAuthIn
  let encCache := encList (encProd encK (encBitVec fullBits))
  let encIn := encProd (encFinFn u encAuthKey) (encProd encK encCache)
  have hTestLt : ComputableInPolyTime
      (fun p : (Fin u → AuthKey) × (Fin u × AuthIn) × MuTagCache u fullBits AuthIn =>
        decide (p.2.1.1.val < j.val)) encIn encBool :=
    ComputableInPolyTime.unary_lt' (ComputableInPolyTime.finVal (by realize_ppt [encIn, encK]))
      (.const j.val)
  have hTestEq : ComputableInPolyTime
      (fun p : (Fin u → AuthKey) × (Fin u × AuthIn) × MuTagCache u fullBits AuthIn =>
        decide (p.2.1.1 = j)) encIn encBool := by realize_ppt [encIn, encK]
  have hBranchLt : IsOraclePPTOn encIn (encProd (encBitVec fullBits) encCache)
      fun p => memoize (fun _ => ProbOracleComp.sample (spec := fun _ : Unit × List Bool =>
        List Bool) sampleFullTag) p.2.1 p.2.2 :=
    IsOraclePPTOn.memoize (Operation := Unit) (keyEncoding := encK)
      (valueEncoding := encBitVec fullBits)
      ((hSampleTag.preprocess (.const ())).isOraclePPTOn (Operation := Unit))
      (by realize_ppt [encIn, encK]) (by realize_ppt [encIn, encCache])
  have hBranchEq : IsOraclePPTOn encIn (encProd (encBitVec fullBits) encCache)
      fun p => (fun r => (r, p.2.2)) <$> cOut.queryWord replyCap decodeReply p.2.1.2 :=
    ((IsOraclePPTOn.queryWord cOut hEncOut hCapOut hDecOut).preprocess
      (by realize_ppt [encIn, encK])).map_with (by realize_ppt [encIn, encCache])
  have hBranchGt : IsOraclePPTOn (Operation := Unit) encIn (encProd (encBitVec fullBits) encCache)
      fun p => pure (S.fullMac (p.1 p.2.1.1) p.2.1.2, p.2.2) := by
    have hIdx : ComputableInPolyTime
        (fun p : (Fin u → AuthKey) × (Fin u × AuthIn) × MuTagCache u fullBits AuthIn => p.2.1.1)
        encIn (encFinEnum (Fin u)) := by realize_ppt [encIn, encK]
    have hIn : ComputableInPolyTime
        (fun p : (Fin u → AuthKey) × (Fin u × AuthIn) × MuTagCache u fullBits AuthIn => p.2.1.2)
        encIn encAuthIn := by realize_ppt [encIn, encK]
    have hCacheP : ComputableInPolyTime
        (fun p : (Fin u → AuthKey) × (Fin u × AuthIn) × MuTagCache u fullBits AuthIn => p.2.2)
        encIn encCache := by realize_ppt [encIn, encCache]
    have hAK := ComputableInPolyTime.finFn_apply' (encIn := encIn)
      (indexEncoding := encFinEnum (Fin u)) (enc := encAuthKey)
      (values := fun p : (Fin u → AuthKey) × (Fin u × AuthIn) × MuTagCache u fullBits AuthIn =>
        p.1) (by realize_ppt [encIn]) hIdx
    have hMac := hFullMac.comp (hAK.prod hIn)
    exact (hMac.prod hCacheP).isOraclePPTOn (Operation := Unit)
  have hCond :=
    IsOraclePPTOn.cond hTestLt hBranchLt (IsOraclePPTOn.cond hTestEq hBranchEq hBranchGt)
  refine hCond.of_eq fun ⟨authKeys, ⟨i, x⟩, cache⟩ => ?_
  dsimp only [muTruncTagMACHandler]
  by_cases hlt : i.val < j.val
  · simp only [hlt, decide_true, ↓reduceIte, OracleCodec.toWord_sample]
    unfold memoize
    cases cache.lookup (i, x) with
    | none => simp only [bind_pure_comp, ProbOracleComp.sample_map]
    | some _ => rfl
  · by_cases heq : i = j
    · subst heq
      simp only [Nat.lt_irrefl, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        OracleCodec.toWord_map, OracleCodec.toWord_query]
    · simp only [hlt, heq, decide_false, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure]

private theorem cache_growth_muTruncTagMACHandler [DecidableEq AuthIn]
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (sampleFullTag : ProbComp (BitVec fullBits)) (j : Fin u) (authKeys : Fin u → AuthKey)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (i : Fin u) (x : AuthIn) (cache : MuTagCache u fullBits AuthIn)
    {res : BitVec fullBits × MuTagCache u fullBits AuthIn}
    (hres : res ∈ OracleComp.support (cOut.toWord replyCap decodeReply
      (muTruncTagMACHandler S sampleFullTag j authKeys (i, x) cache))) :
    (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits)) res.2).length ≤
      (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits))
          cache).length +
        4 * (encProd (encFinEnum (Fin u)) encAuthIn (i, x)).length + 2 * fullBits + 3 := by
  dsimp only [muTruncTagMACHandler] at hres
  by_cases hlt : i.val < j.val
  · simp only [hlt, ↓reduceIte, OracleCodec.toWord_sample] at hres
    have hmem : res ∈ (ProbComp.eval (memoize (fun _ => sampleFullTag) (i, x) cache)).support :=
      (ProbOracleComp.support_sample _).subset hres
    unfold memoize at hmem
    cases hlook : cache.lookup (i, x) with
    | some v =>
      simp only [hlook, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
      subst hmem
      dsimp only
      omega
    | none =>
      simp only [hlook, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hmem
      obtain ⟨v, _, rfl⟩ := hmem
      have hlen : (encBitVec fullBits v).length = fullBits := length_encBitVec fullBits v
      enc_len
  · by_cases heq : i = j
    · subst heq
      simp only [Nat.lt_irrefl, ↓reduceIte, OracleCodec.toWord_map,
        OracleCodec.toWord_query] at hres
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      dsimp only
      omega
    · simp only [hlt, heq, ↓reduceIte, OracleCodec.toWord_pure] at hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
      dsimp only
      omega

private def fusedMACEncHandler [DecidableEq AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (sampleFullTag : ProbComp (BitVec fullBits)) (j : Fin u)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (keys : (Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey))
    (eq : MuEncQuery u CTR AAD PT) :
    StateT (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)
      (FunctionOracleComp Unit) (CT × BitVec τ) := fun ⟨st, cache⟩ => do
  let nonce := S.deriveNonce (keys.2.1 eq.user) eq.ctr
  let ct := S.enc (keys.1 eq.user) nonce eq.pt
  let (fullTag, cache') ← cOut.toWord replyCap decodeReply
    (muTruncTagMACHandler S sampleFullTag j keys.2.2 (eq.user, S.authInput nonce eq.aad ct) cache)
  let tag := fullTag.truncate τ
  return ((ct, tag), (⟨⟨eq.user, eq.ctr, eq.aad, ct, tag⟩ :: st.log, st.won⟩, cache'))

private def fusedMACVerHandler [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    [DecidableEq AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (sampleFullTag : ProbComp (BitVec fullBits)) (j : Fin u)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (keys : (Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey))
    (vq : MuVerQuery u CTR AAD CT τ) :
    StateT (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)
      (FunctionOracleComp Unit) Bool := fun ⟨st, cache⟩ => do
  let nonce := S.deriveNonce (keys.2.1 vq.user) vq.ctr
  let (fullTag, cache') ← cOut.toWord replyCap decodeReply
    (muTruncTagMACHandler S sampleFullTag j keys.2.2 (vq.user, S.authInput nonce vq.aad vq.ct)
      cache)
  let valid := decide (fullTag.truncate τ = vq.tag)
  let fresh := decide (vq ∉ st.log)
  return (valid, (⟨st.log, st.won || (valid && fresh)⟩, cache'))

private theorem isOraclePPTOn_fusedMACEncHandler [DecidableEq AuthIn]
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits))
    {sampleFullTag : ProbComp (BitVec fullBits)}
    (hSampleTag : IsPPTOn encUnit (encBitVec fullBits) fun _ => sampleFullTag)
    (j : Fin u)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encAuthIn (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encAuthIn encUnary)
    (hDecOut : ComputableInPolyTime (fun p : AuthIn × List Bool => decodeReply p.1 p.2)
      (encProd encAuthIn encBits) (encBitVec fullBits)) :
    IsOraclePPTOn
      (encProd
        (encProd (encFinFn u encEncKey) (encProd (encFinFn u encSalt) (encFinFn u encAuthKey)))
        (encProd (encMuEncQuery u encCTR encAAD encPT)
          (encProd (encMuTruncTagState u encCTR encAAD encCT τ)
            (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits))))))
      (encProd (encProd encCT (encBitVec τ))
        (encProd (encMuTruncTagState u encCTR encAAD encCT τ)
          (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits)))))
      fun p => fusedMACEncHandler S sampleFullTag j cOut replyCap decodeReply p.1 p.2.1 p.2.2 := by
  let encCaller :=
    encProd (encFinFn u encEncKey) (encProd (encFinFn u encSalt) (encFinFn u encAuthKey))
  let encEq := encMuEncQuery u encCTR encAAD encPT
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  let encSt := encMuTruncTagState u encCTR encAAD encCT τ
  let encCache := encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits))
  let encJoint := encProd encSt encCache
  let encDom := encProd encCaller (encProd encEq encJoint)
  have hMAC := isOraclePPTOn_muTruncTagMACHandler S hFullMac hSampleTag j cOut replyCap decodeReply
    hEncOut hCapOut hDecOut
  have hUser : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        (MuEncQuery u CTR AAD PT ×
          (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) => p.2.1.user)
      encDom (encFinEnum (Fin u)) := by realize_ppt [encDom, encEq]
  have hCtr : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        (MuEncQuery u CTR AAD PT ×
          (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) => p.2.1.ctr)
      encDom encCTR := by realize_ppt [encDom, encEq]
  have hAad : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        (MuEncQuery u CTR AAD PT ×
          (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) => p.2.1.aad)
      encDom encAAD := by realize_ppt [encDom, encEq]
  have hPt : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        (MuEncQuery u CTR AAD PT ×
          (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) => p.2.1.pt)
      encDom encPT := by realize_ppt [encDom, encEq]
  have hK := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encEncKey)
    (values := fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
      (MuEncQuery u CTR AAD PT ×
        (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) => p.1.1)
    (by realize_ppt [encDom, encCaller]) hUser
  have hS := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encSalt)
    (values := fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
      (MuEncQuery u CTR AAD PT ×
        (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) => p.1.2.1)
    (by realize_ppt [encDom, encCaller]) hUser
  have hNonce := hDeriveNonce.comp (hS.prod hCtr)
  have hCt := hEnc.comp (hK.prod (hNonce.prod hPt))
  have hAI := hAuthIn.comp (hNonce.prod (hAad.prod hCt))
  have hCall := hMAC.preprocess (input := encDom)
    (prepare := fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
      (MuEncQuery u CTR AAD PT ×
        (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) =>
      (p.1.2.2, (p.2.1.user, S.authInput (S.deriveNonce (p.1.2.1 p.2.1.user) p.2.1.ctr) p.2.1.aad
        (S.enc (p.1.1 p.2.1.user) (S.deriveNonce (p.1.2.1 p.2.1.user) p.2.1.ctr) p.2.1.pt)),
        p.2.2.2))
    (by realize_ppt [encDom, encCaller, encEq, encJoint])
  have hCt' := hCt.comp (ComputableInPolyTime.fst encDom (encProd (encBitVec fullBits) encCache))
  have hTag' : ComputableInPolyTime
      (fun r : (((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
          (MuEncQuery u CTR AAD PT ×
            (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn))) ×
          (BitVec fullBits × MuTagCache u fullBits AuthIn) => r.2.1.truncate τ)
      (encProd encDom (encProd (encBitVec fullBits) encCache)) (encBitVec τ) :=
    ComputableInPolyTime.bitVec_setWidth' τ (by realize_ppt)
  refine (hCall.map_with (f := fun p res =>
    let ct := S.enc (p.1.1 p.2.1.user) (S.deriveNonce (p.1.2.1 p.2.1.user) p.2.1.ctr) p.2.1.pt
    let tag := res.1.truncate τ
    ((ct, tag), (⟨⟨p.2.1.user, p.2.1.ctr, p.2.1.aad, ct, tag⟩ :: p.2.2.1.log, p.2.2.1.won⟩,
      res.2))) (by realize_ppt [encDom])).of_eq fun ⟨k, eq, st, c⟩ => ?_
  simp only [fusedMACEncHandler, map_eq_bind_pure_comp, Function.comp_def]

private theorem isOraclePPTOn_fusedMACVerHandler [DecidableEq CTR] [DecidableEq AAD]
    [DecidableEq CT] [DecidableEq AuthIn]
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encCT : CT ↪ List Bool} {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encProd encNonce (encProd encAAD encCT)) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits))
    {sampleFullTag : ProbComp (BitVec fullBits)}
    (hSampleTag : IsPPTOn encUnit (encBitVec fullBits) fun _ => sampleFullTag)
    (j : Fin u)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encAuthIn (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encAuthIn encUnary)
    (hDecOut : ComputableInPolyTime (fun p : AuthIn × List Bool => decodeReply p.1 p.2)
      (encProd encAuthIn encBits) (encBitVec fullBits)) :
    IsOraclePPTOn
      (encProd
        (encProd (encFinFn u encEncKey) (encProd (encFinFn u encSalt) (encFinFn u encAuthKey)))
        (encProd (encMuVerQuery u encCTR encAAD encCT τ)
          (encProd (encMuTruncTagState u encCTR encAAD encCT τ)
            (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits))))))
      (encProd encBool
        (encProd (encMuTruncTagState u encCTR encAAD encCT τ)
          (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits)))))
      fun p => fusedMACVerHandler S sampleFullTag j cOut replyCap decodeReply p.1 p.2.1 p.2.2 := by
  let encCaller :=
    encProd (encFinFn u encEncKey) (encProd (encFinFn u encSalt) (encFinFn u encAuthKey))
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  let encSt := encMuTruncTagState u encCTR encAAD encCT τ
  let encCache := encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits))
  let encJoint := encProd encSt encCache
  let encDom := encProd encCaller (encProd encVq encJoint)
  have hMAC := isOraclePPTOn_muTruncTagMACHandler S hFullMac hSampleTag j cOut replyCap decodeReply
    hEncOut hCapOut hDecOut
  have hUser : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        (MuVerQuery u CTR AAD CT τ ×
          (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) => p.2.1.user)
      encDom (encFinEnum (Fin u)) := by realize_ppt [encDom, encVq]
  have hCtr : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        (MuVerQuery u CTR AAD CT τ ×
          (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) => p.2.1.ctr)
      encDom encCTR := by realize_ppt [encDom, encVq]
  have hAadCt : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        (MuVerQuery u CTR AAD CT τ ×
          (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) => (p.2.1.aad, p.2.1.ct))
      encDom (encProd encAAD encCT) := by realize_ppt [encDom, encVq]
  have hS := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encSalt)
    (values := fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
      (MuVerQuery u CTR AAD CT τ ×
        (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) => p.1.2.1)
    (by realize_ppt [encDom, encCaller]) hUser
  have hNonce := hDeriveNonce.comp (hS.prod hCtr)
  have hAI := hAuthIn.comp (hNonce.prod hAadCt)
  have hCall := hMAC.preprocess (input := encDom)
    (prepare := fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
      (MuVerQuery u CTR AAD CT τ ×
        (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) =>
      (p.1.2.2, (p.2.1.user, S.authInput (S.deriveNonce (p.1.2.1 p.2.1.user) p.2.1.ctr) p.2.1.aad
        p.2.1.ct), p.2.2.2))
    (by realize_ppt [encDom, encCaller, encVq, encJoint])
  have hTag' : ComputableInPolyTime
      (fun r : (((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
          (MuVerQuery u CTR AAD CT τ ×
            (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn))) ×
          (BitVec fullBits × MuTagCache u fullBits AuthIn) => r.2.1.truncate τ)
      (encProd encDom (encProd (encBitVec fullBits) encCache)) (encBitVec τ) :=
    ComputableInPolyTime.bitVec_setWidth' τ (by realize_ppt)
  refine (hCall.map_with
    (f := fun (p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        (MuVerQuery u CTR AAD CT τ ×
          (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)))
        (res : BitVec fullBits × MuTagCache u fullBits AuthIn) =>
      let valid := decide (res.1.truncate τ = p.2.1.tag)
      let fresh := decide (p.2.1 ∉ p.2.2.1.log)
      (valid, (⟨p.2.2.1.log, p.2.2.1.won || (valid && fresh)⟩, res.2)))
    (by realize_ppt [encDom, encJoint])).of_eq fun ⟨k, vq, st, c⟩ => ?_
  simp only [fusedMACVerHandler, map_eq_bind_pure_comp, Function.comp_def]

private theorem fusedMAC_eq_toWord_muTruncTagToMAC_body [DecidableEq CTR] [DecidableEq AAD]
    [DecidableEq CT] [DecidableEq AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (sampleFullTag : ProbComp (BitVec fullBits)) (j : Fin u)
    (cEnc : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => CT × BitVec τ)
    (cVer : OracleCodec Unit (MuVerQuery u CTR AAD CT τ) fun _ => Bool)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (encKeys : Fin u → EncKey) (salts : Fin u → Salt) (authKeys : Fin u → AuthKey)
    (AWord : FunctionOracleComp (Unit ⊕ Unit) Unit) :
    (fun p : Unit × (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn) =>
        p.2.1.won) <$>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          ((sumElimCodec cEnc cVer).functionOracle (sumElimStateHandler
            (fusedMACEncHandler S sampleFullTag j cOut replyCap decodeReply
              (encKeys, salts, authKeys))
            (fusedMACVerHandler S sampleFullTag j cOut replyCap decodeReply
              (encKeys, salts, authKeys)))))
        AWord).run (⟨[], false⟩, []) =
      cOut.toWord replyCap decodeReply
        (Prod.fst <$>
          (OracleComp.interpret
            (OracleComp.sumHandler
              (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
              (muTruncTagMACHandler S sampleFullTag j authKeys))
            (muTruncTagToMultiMAC S encKeys salts
              ((sumElimCodec cEnc cVer).adapt AWord))).run []) := by
  let hInner := OracleComp.sumHandler
    (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
    (muTruncTagMultiMACHandler S encKeys salts)
  let hOuter := OracleComp.sumHandler
    (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
    (muTruncTagMACHandler S sampleFullTag j authKeys)
  have hFuse := map_run_interpret_nested
    (muTruncTagMultiMACHandler S encKeys salts)
    (muTruncTagMACHandler S sampleFullTag j authKeys)
    ((sumElimCodec cEnc cVer).adapt AWord) ⟨[], false⟩ []
  rw [muTruncTagToMultiMAC, OracleComp.interpret_bind, StateT.run_bind]
  have hpost :
      (Prod.fst <$>
        (((OracleComp.interpret hOuter ((OracleComp.interpret hInner
          ((sumElimCodec cEnc cVer).adapt AWord)).run ⟨[], false⟩)).run []) >>= fun p =>
            (OracleComp.interpret hOuter (pure p.1.2.won)).run p.2)) =
      (fun p => p.2.1.won) <$>
        ((fun p : (Unit × MuTruncTagState u CTR AAD CT τ) × MuTagCache u fullBits AuthIn =>
            (p.1.1, (p.1.2, p.2))) <$>
          (OracleComp.interpret hOuter ((OracleComp.interpret hInner
            ((sumElimCodec cEnc cVer).adapt AWord)).run ⟨[], false⟩)).run []) := by
    simp only [OracleComp.interpret_pure, StateT.run_pure, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_def]
  rw [hpost, hFuse, OracleCodec.toWord_map, OracleCodec.toWord,
    simulate_run_interpret_sumHandler, runStateOpen, OracleCodec.interpret_adapt]
  congr 1
  refine congrArg (fun (h : (Unit ⊕ Unit) × List Bool →
      StateT (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)
        (FunctionOracleComp Unit) (List Bool)) =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          h)
        AWord).run (⟨[], false⟩, [])) ?_
  funext req st
  refine congrArg (fun (f : (q : MuEncQuery u CTR AAD PT ⊕ MuVerQuery u CTR AAD CT τ) →
      StateT (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)
        (FunctionOracleComp Unit) (muTruncTagSpec u CTR AAD PT CT τ q)) =>
      (sumElimCodec cEnc cVer).functionOracle f req st) ?_
  funext q st'
  cases q with
  | inl eq =>
    simp only [sumElimStateHandler, fusedMACEncHandler, fuseStateHandler, muTruncTagMultiMACHandler,
      ProbOracleComp.query, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, OracleComp.sumHandler, StateT.run_bind, StateT.run_pure,
      OracleCodec.toWord, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    rfl
  | inr vq =>
    simp only [sumElimStateHandler, fusedMACVerHandler, fuseStateHandler, muTruncTagMultiMACHandler,
      ProbOracleComp.query, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, OracleComp.sumHandler, StateT.run_bind, StateT.run_pure,
      OracleCodec.toWord, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    rfl

private def fusedMACEncGrowth
    (encCTR : CTR ↪ List Bool) (encAAD : AAD ↪ List Bool) (encCT : CT ↪ List Bool)
    (encAuthIn : AuthIn ↪ List Bool)
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (keys : (Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey))
    (eq : MuEncQuery u CTR AAD PT) : ℕ :=
  let ct := S.enc (keys.1 eq.user) (S.deriveNonce (keys.2.1 eq.user) eq.ctr) eq.pt
  let ai := S.authInput (S.deriveNonce (keys.2.1 eq.user) eq.ctr) eq.aad ct
  8 * (encMuVerQuery u encCTR encAAD encCT τ ⟨eq.user, eq.ctr, eq.aad, ct, 0#τ⟩).length +
    4 * (encProd (encFinEnum (Fin u)) encAuthIn (eq.user, ai)).length +
    2 * fullBits + 11

private def fusedMACVerGrowth
    (encAuthIn : AuthIn ↪ List Bool)
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (keys : (Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey))
    (vq : MuVerQuery u CTR AAD CT τ) : ℕ :=
  4 * (encProd (encFinEnum (Fin u)) encAuthIn
    (vq.user, S.authInput (S.deriveNonce (keys.2.1 vq.user) vq.ctr) vq.aad vq.ct)).length +
    2 * fullBits + 3

private theorem polyBounded_fusedMACEnc_growth
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn) :
    PolyBounded
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
          MuEncQuery u CTR AAD PT =>
        (encProd
          (encProd (encFinFn u encEncKey) (encProd (encFinFn u encSalt) (encFinFn u encAuthKey)))
          (encMuEncQuery u encCTR encAAD encPT) p).length)
      fun p => fusedMACEncGrowth encCTR encAAD encCT encAuthIn S p.1 p.2 := by
  let encCaller :=
    encProd (encFinFn u encEncKey) (encProd (encFinFn u encSalt) (encFinFn u encAuthKey))
  let encEq := encMuEncQuery u encCTR encAAD encPT
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  have hUser : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuEncQuery u CTR AAD PT => p.2.user)
      (encProd encCaller encEq) (encFinEnum (Fin u)) := by realize_ppt [encEq]
  have hCtr : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuEncQuery u CTR AAD PT => p.2.ctr)
      (encProd encCaller encEq) encCTR := by realize_ppt [encEq]
  have hAad : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuEncQuery u CTR AAD PT => p.2.aad)
      (encProd encCaller encEq) encAAD := by realize_ppt [encEq]
  have hPt : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuEncQuery u CTR AAD PT => p.2.pt)
      (encProd encCaller encEq) encPT := by realize_ppt [encEq]
  have hK := ComputableInPolyTime.finFn_apply' (encIn := encProd encCaller encEq)
    (indexEncoding := encFinEnum (Fin u)) (enc := encEncKey)
    (values := fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
      MuEncQuery u CTR AAD PT => p.1.1)
    (by realize_ppt [encCaller]) hUser
  have hS := ComputableInPolyTime.finFn_apply' (encIn := encProd encCaller encEq)
    (indexEncoding := encFinEnum (Fin u)) (enc := encSalt)
    (values := fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
      MuEncQuery u CTR AAD PT => p.1.2.1)
    (by realize_ppt [encCaller]) hUser
  have hNonce := hDeriveNonce.comp (hS.prod hCtr)
  have hCt : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuEncQuery u CTR AAD PT =>
        S.enc (p.1.1 p.2.user) (S.deriveNonce (p.1.2.1 p.2.user) p.2.ctr) p.2.pt)
      (encProd encCaller encEq) encCT :=
    hEnc.comp (hK.prod (hNonce.prod hPt))
  have hAI : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuEncQuery u CTR AAD PT =>
        S.authInput (S.deriveNonce (p.1.2.1 p.2.user) p.2.ctr) p.2.aad
          (S.enc (p.1.1 p.2.user) (S.deriveNonce (p.1.2.1 p.2.user) p.2.ctr) p.2.pt))
      (encProd encCaller encEq) encAuthIn :=
    hAuthIn.comp (hNonce.prod (hAad.prod hCt))
  have hEntry : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuEncQuery u CTR AAD PT =>
        (⟨p.2.user, p.2.ctr, p.2.aad,
          S.enc (p.1.1 p.2.user) (S.deriveNonce (p.1.2.1 p.2.user) p.2.ctr) p.2.pt, 0#τ⟩ :
          MuVerQuery u CTR AAD CT τ))
      (encProd encCaller encEq) encVq := by realize_ppt [encEq, encVq]
  have hKey : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuEncQuery u CTR AAD PT =>
        (p.2.user, S.authInput (S.deriveNonce (p.1.2.1 p.2.user) p.2.ctr) p.2.aad
          (S.enc (p.1.1 p.2.user) (S.deriveNonce (p.1.2.1 p.2.user) p.2.ctr) p.2.pt)))
      (encProd encCaller encEq) (encProd (encFinEnum (Fin u)) encAuthIn) := by realize_ppt [encEq]
  have hLen1 := hEntry.polyBounded_length
  have hLen2 := hKey.polyBounded_length
  dsimp only [fusedMACEncGrowth]
  growth_poly

private theorem polyBounded_fusedMACVer_growth
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encCT : CT ↪ List Bool} {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encProd encNonce (encProd encAAD encCT)) encAuthIn) :
    PolyBounded
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
          MuVerQuery u CTR AAD CT τ =>
        (encProd
          (encProd (encFinFn u encEncKey) (encProd (encFinFn u encSalt) (encFinFn u encAuthKey)))
          (encMuVerQuery u encCTR encAAD encCT τ) p).length)
      fun p => fusedMACVerGrowth encAuthIn S p.1 p.2 := by
  let encCaller :=
    encProd (encFinFn u encEncKey) (encProd (encFinFn u encSalt) (encFinFn u encAuthKey))
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  have hUser : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuVerQuery u CTR AAD CT τ => p.2.user)
      (encProd encCaller encVq) (encFinEnum (Fin u)) := by realize_ppt [encVq]
  have hCtr : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuVerQuery u CTR AAD CT τ => p.2.ctr)
      (encProd encCaller encVq) encCTR := by realize_ppt [encVq]
  have hAadCt : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuVerQuery u CTR AAD CT τ => (p.2.aad, p.2.ct))
      (encProd encCaller encVq) (encProd encAAD encCT) := by realize_ppt [encVq]
  have hS := ComputableInPolyTime.finFn_apply' (encIn := encProd encCaller encVq)
    (indexEncoding := encFinEnum (Fin u)) (enc := encSalt)
    (values := fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
      MuVerQuery u CTR AAD CT τ => p.1.2.1)
    (by realize_ppt [encCaller]) hUser
  have hAI : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuVerQuery u CTR AAD CT τ =>
        S.authInput (S.deriveNonce (p.1.2.1 p.2.user) p.2.ctr) p.2.aad p.2.ct)
      (encProd encCaller encVq) encAuthIn :=
    hAuthIn.comp ((hDeriveNonce.comp (hS.prod hCtr)).prod hAadCt)
  have hKey : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuVerQuery u CTR AAD CT τ =>
        (p.2.user, S.authInput (S.deriveNonce (p.1.2.1 p.2.user) p.2.ctr) p.2.aad p.2.ct))
      (encProd encCaller encVq) (encProd (encFinEnum (Fin u)) encAuthIn) := by realize_ppt [encVq]
  have hLen := hKey.polyBounded_length
  dsimp only [fusedMACVerGrowth]
  growth_poly

/-- **Fixed-parameter strict oracle-PPT certificate for `muTruncTagToMAC`**: adapting an
`IsOraclePPTOn` multi-user truncated-tag adversary through `muTruncTagToMAC` yields an
`IsOraclePPTOn` single-key `fullMac` PRF adversary under any polynomial-time word codec. -/
theorem isOraclePPTOn_muTruncTagToMAC [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    [DecidableEq AuthIn]
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits))
    {sampleEncKey : ProbComp EncKey} {sampleAuthKey : ProbComp AuthKey}
    {sampleSalt : ProbComp Salt} {sampleFullTag : ProbComp (BitVec fullBits)}
    (hSampleEnc : IsPPTOn encUnit encEncKey fun _ => sampleEncKey)
    (hSampleAuth : IsPPTOn encUnit encAuthKey fun _ => sampleAuthKey)
    (hSampleSalt : IsPPTOn encUnit encSalt fun _ => sampleSalt)
    (hSampleTag : IsPPTOn encUnit (encBitVec fullBits) fun _ => sampleFullTag)
    (j : Fin u)
    (cEnc : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => CT × BitVec τ)
    (defaultEnc : MuEncQuery u CTR AAD PT)
    (cVer : OracleCodec Unit (MuVerQuery u CTR AAD CT τ) fun _ => Bool)
    (defaultVer : MuVerQuery u CTR AAD CT τ)
    (hDecEnc : ComputableInPolyTime cEnc.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncREnc : ComputableInPolyTime (fun p => cEnc.encodeReply p.1 p.2)
      (encMuEncReply u τ encCTR encAAD encPT encCT) encBits)
    (hDecVer : ComputableInPolyTime cVer.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuVerQuery u encCTR encAAD encCT τ)))
    (hEncRVer : ComputableInPolyTime (fun p => cVer.encodeReply p.1 p.2)
      (encProd (encMuVerQuery u encCTR encAAD encCT τ) encBool) encBits)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encAuthIn (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encAuthIn encUnary)
    (hDecOut : ComputableInPolyTime (fun p : AuthIn × List Bool => decodeReply p.1 p.2)
      (encProd encAuthIn encBits) (encBitVec fullBits))
    (AWord : FunctionOracleComp (Unit ⊕ Unit) Unit)
    (hA : IsOraclePPTOn encUnit encUnit fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      cOut.toWord replyCap decodeReply
        (muTruncTagToMAC S sampleEncKey sampleAuthKey sampleSalt sampleFullTag j
          ((sumElimCodec cEnc cVer).adapt AWord)) := by
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  let encSt := encMuTruncTagState u encCTR encAAD encCT τ
  let encCache := encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits))
  let encJoint := encProd encSt encCache
  have hT₁ := isOraclePPTOn_fusedMACEncHandler S hDeriveNonce hEnc hAuthIn hFullMac hSampleTag j
    cOut replyCap decodeReply hEncOut hCapOut hDecOut
  have hT₂ := isOraclePPTOn_fusedMACVerHandler (encEncKey := encEncKey) S hDeriveNonce hAuthIn
    hFullMac hSampleTag j cOut replyCap decodeReply hEncOut hCapOut hDecOut
  have hG₁ := polyBounded_fusedMACEnc_growth (encAuthKey := encAuthKey) S hDeriveNonce hEnc hAuthIn
  have hG₂ := polyBounded_fusedMACVer_growth (encEncKey := encEncKey) (encAuthKey := encAuthKey) S
    hDeriveNonce hAuthIn
  have hRun := isOraclePPTOn_run_sumElimCodec_open_of_bounded_growth cEnc defaultEnc cVer defaultVer
    hDecEnc hEncREnc hDecVer hEncRVer
    (growth₁ := fusedMACEncGrowth encCTR encAAD encCT encAuthIn S)
    (growth₂ := fusedMACVerGrowth encAuthIn S)
    hA (.const ()) hT₁ hT₂ (.const (⟨[], false⟩, []))
    hG₁ hG₂
    (fun keys eq ⟨st, cache⟩ res hres => by
      dsimp only [fusedMACEncHandler] at hres
      obtain ⟨⟨fullTag, cache'⟩, hmem, hpure⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hpure
      have hc := cache_growth_muTruncTagMACHandler (encAuthIn := encAuthIn) S sampleFullTag j
        keys.2.2 cOut replyCap decodeReply eq.user
        (S.authInput (S.deriveNonce (keys.2.1 eq.user) eq.ctr) eq.aad
          (S.enc (keys.1 eq.user) (S.deriveNonce (keys.2.1 eq.user) eq.ctr) eq.pt))
        cache hmem
      rw [length_encProd] at hc
      dsimp only [fusedMACEncGrowth] at hc ⊢
      have hT1 := length_encBitVec τ (fullTag.truncate τ)
      have hT0 := length_encBitVec τ 0#τ
      enc_len [encJoint, encSt, encMuTruncTagState_apply, encVq, encMuVerQuery_apply, encCache])
    (fun keys vq ⟨st, cache⟩ res hres => by
      dsimp only [fusedMACVerHandler] at hres
      obtain ⟨⟨fullTag, cache'⟩, hmem, hpure⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hpure
      have hc := cache_growth_muTruncTagMACHandler (encAuthIn := encAuthIn) S sampleFullTag j
        keys.2.2 cOut replyCap decodeReply vq.user
        (S.authInput (S.deriveNonce (keys.2.1 vq.user) vq.ctr) vq.aad vq.ct) cache hmem
      rw [length_encProd] at hc
      dsimp only [fusedMACVerGrowth] at hc ⊢
      enc_len [encJoint, encSt, encMuTruncTagState_apply, encCache])
  have hSampleTuple := isPPTOn_replicateFin3 (u := u) hSampleEnc hSampleSalt hSampleAuth
  have hBody := hRun.map (f := fun p => p.2.1.won) (by realize_ppt)
  refine (hSampleTuple.isOraclePPTOn.bind hBody).of_eq fun _ => ?_
  simp only [muTruncTagToMAC, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind]
  refine congrArg (ProbOracleComp.sample _ >>= ·) (funext fun encKeys => ?_)
  refine congrArg (ProbOracleComp.sample _ >>= ·) (funext fun salts => ?_)
  refine congrArg (ProbOracleComp.sample _ >>= ·) (funext fun authKeys => ?_)
  exact fusedMAC_eq_toWord_muTruncTagToMAC_body S sampleFullTag j cEnc cVer cOut replyCap
    decodeReply encKeys salts authKeys AWord

end TruncatedTagPolyTime

end Cslib.Crypto.Protocols.SFrame
