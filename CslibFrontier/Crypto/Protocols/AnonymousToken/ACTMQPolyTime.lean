/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQPolyTime.Basic
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQPolyTime.ClawReduction
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQPolyTime.CollisionReduction
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQPolyTime.WordOps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Append
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Polynomial-time reduction witnesses for VOLE-ACT-MQ credit conservation

Umbrella module and asymptotic credit-conservation theorems for `Cslib.Crypto.AnonymousToken.ACTMQ`
in the uniform strict-PPT / oracle-PPT word calculus (`#7068`), combining `ACTMQPolyTime.Basic`,
`ACTMQPolyTime.ClawReduction`, `ACTMQPolyTime.CollisionReduction`, and `ACTMQPolyTime.WordOps`.

## Main results

* `eval_clawExperiment_clawReductionWord_eq`: exact `clawExperiment` `PMF` law equality between
  `clawReductionWord` and `ACTMQ.clawReduction`.
* `requestOpenValid`, `requestMap_requestOpenValid`, `openValidAdversary`,
  `rangeAndOpenBoundedAdversaryWord`, `isOraclePPT_rangeAndOpenBoundedAdversaryWord`, and
  `actMQConservationOn_succProbability_le`: opening-domain guard enforcing `validOpen n d` and
  single-parameter conservation bound into `clawExperiment` and `isCollisionFor`.
* `WordActMQOps.actNoteForgerWord`, `isOraclePPTOn_actNoteForgerWord`,
  `eval_runExtracted_actNoteForgerWord_eq`,
  `eval_clawExperiment_actNoteForgerWord_rangeBounded_eq`, and
  `eval_gCollisionExperiment_actNoteForgerWord_rangeBounded_eq`: uniform strict oracle-PPT ACT-MQ
  instantiation of `Conservation.noteForger` and its experiment-level `PMF` law bridges.
* `actMQConservationWordGameOn`, `WordActMQOps.actMQConservationWordGameOn_succProbability_le`, and
  `negligible_actMQConservationWordGameOn_of_wordStructuredClawUnforgeable`: domain-restricted
  `(V4)` conservation from `WordStructuredClawUnforgeable` and `CollisionResistantForOn`
  (`[BonehShoup2023]` Section 8.1.1), supporting fixed-width or finite-field openings where raw
  `List Bool` `CollisionResistantFor` fails.
* `actMQConservationWordGame`, `WordActMQOps.actMQConservationWordGame_succProbability_le`, and
  `negligible_actMQConservationWordGame_of_wordStructuredClawUnforgeable`: unrestricted-opening
  specialization derived from the `On` theorem at `validOpen := fun _ _ _ => true`.
-/

namespace Cslib.Crypto.AnonymousToken.ACTMQ

open Probability Turing.MultiTapeTM
open scoped NNReal

public section

/-- Exact `clawExperiment` `PMF` law equality between `clawReductionWord` and `ACTMQ.clawReduction`.
-/
theorem eval_clawExperiment_clawReductionWord_eq {M' Message Tail : Type}
    {encM' : M' ↪ List Bool} {encM : Message ↪ List Bool} {encT : Tail ↪ List Bool}
    [DecidableEq Message] [DecidableEq Tail]
    (D : Decoder encM') (decM : Decoder encM) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ)
    (targetWord : List Bool → List Bool → List Bool → List Bool)
    (embedWord : List Bool → M' → List Bool)
    (J : Message → List Bool → Message × Tail)
    (embed : M' → Message)
    (n : ℕ) (paramWord : List Bool)
    (hembedEq : ∀ m', embedWord paramWord m' = encM (embed m'))
    (htargetEq : ∀ w r, targetWord paramWord w r = encProd encM encT (J (decM.decode w) r))
    (hbound : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (B : WordExtractedForgerOf M') :
    ProbComp.eval (clawExperiment (targetScheme S (encProd encM encT) n) J
      ((clawReductionWord D S sigBound targetWord embedWord B).toTyped decM n paramWord)) =
      ProbComp.eval (clawExperiment (targetScheme S (encProd encM encT) n) J
        (clawReduction (targetScheme S (encProd encM encT) n) J embed
          (WordExtractedForgerOf.toTyped D (B.atKey paramWord) n))) := by
  simp only [clawExperiment, ProbComp.eval_map,
    eval_runClaw_clawReductionWord_eq D decM S sigBound targetWord embedWord J embed n paramWord
      hembedEq htargetEq hbound B]

end

/-! ### Opening-domain guard for `CollisionResistantForOn` -/

@[expose] public section

/-- Check that all commitment openings carried by a conservation request satisfy the opening-domain
predicate `valid : List Bool → Bool`. -/
def requestOpenValid {Nullifier Context Commitment Sig : Type} (valid : List Bool → Bool) :
    Conservation.Request Nullifier Context (List Bool) Commitment Sig → Bool
  | .issue req => valid req.opening
  | .spend req => valid req.oldOpening && valid req.newOpening

/-- `requestMap` leaves opening-domain checks `requestOpenValid` unchanged. -/
theorem requestMap_requestOpenValid {Nf₁ Nf₂ Ctx₁ Ctx₂ C₁ C₂ Sig : Type}
    (fNf : Nf₁ → Nf₂) (fCtx : Ctx₁ → Ctx₂) (fC : C₁ → C₂)
    (valid : List Bool → Bool)
    (req : Conservation.Request Nf₁ Ctx₁ (List Bool) C₁ Sig) :
    requestOpenValid valid (requestMap fNf fCtx fC req) = requestOpenValid valid req := by
  cases req <;> rfl

/-- Guard an extracted conservation adversary so every request whose commitment openings fail
`valid` is rejected locally (`pure none`) without reaching the issuer oracle. -/
def openValidAdversary {Nullifier Context Commitment PK Sig : Type}
    (valid : List Bool → Bool)
    (A : Conservation.ExtractedAdversary Nullifier Context (List Bool) Commitment PK Sig) :
    Conservation.ExtractedAdversary Nullifier Context (List Bool) Commitment PK Sig :=
  fun pk =>
    ProbOracleComp.simulate
      (fun req =>
        if requestOpenValid valid req then ProbOracleComp.query req else pure none)
      (A pk)

/-- Uniform word-level adversary guard enforcing both the `(V4)` credit/refund range bound
`bound n` and the opening-domain predicate `validOpenWord n paramWord`, with reply truncation
`replyBound n (keys.length + req.2.length) + 1`. -/
def rangeAndOpenBoundedAdversaryWord (replyBound : ℕ → ℕ → ℕ) (bound : ℕ → ℕ)
    (validOpenWord : ℕ → List Bool → List Bool → Bool)
    (A : Conservation.WordExtractedAdversary) : Conservation.WordExtractedAdversary :=
  fun n keys =>
    let paramWord := (wordPairDecoder.decode keys).2
    ProbOracleComp.simulate
      (fun req : Unit × List Bool =>
        let dec := Conservation.wordRequestDecoder.decode req.2
        if requestInRange (bound n) dec &&
            requestOpenValid (validOpenWord n paramWord) dec then
          List.take (replyBound n (keys.length + req.2.length) + 1) <$>
            ProbOracleComp.query req
        else
          pure (encSilentOption encBits none))
      (A n keys)

end

private theorem requestOpenValid_true {Nf Ctx C Sig : Type}
    (req : Conservation.Request Nf Ctx (List Bool) C Sig) :
    requestOpenValid (fun _ => true) req = true := by
  cases req <;> rfl

private theorem openValidAdversary_true {Nf Ctx C PK Sig : Type}
    (A : Conservation.ExtractedAdversary Nf Ctx (List Bool) C PK Sig) :
    openValidAdversary (fun _ => true) A = A := by
  funext pk
  simp only [openValidAdversary, requestOpenValid_true, ↓reduceIte]
  exact ProbOracleComp.simulate_query_self (A pk)

private theorem computableInPolyTime_requestOpenValid
    {validOpenWord : ℕ → List Bool → List Bool → Bool}
    (hvalidOpen : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validOpenWord p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) encBool) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.Request (List Bool) (List Bool) (List Bool)
          (List Bool) (List Bool) =>
        requestOpenValid (validOpenWord p.1.1 p.1.2) p.2)
      (encProd encParamInput Conservation.encWordRequest) encBool :=
  Conservation.computableInPolyTime_requestElim
    (fun p i => validOpenWord p.1.1 p.1.2 i.opening)
    (fun p s => validOpenWord p.1.1 p.1.2 s.oldOpening &&
      validOpenWord p.1.1 p.1.2 s.newOpening)
    (ComputableInPolyTime.snd _ _) (by realize_ppt) (by realize_ppt) fun p => by
      cases p.2 <;> rfl

public section

/-- `rangeAndOpenBoundedAdversaryWord` is uniform strict oracle PPT whenever `replyBound` (unary),
binary `bound` (`encNat`), `validOpenWord`, and `A` are polynomial-time. -/
theorem isOraclePPT_rangeAndOpenBoundedAdversaryWord
    {replyBound : ℕ → ℕ → ℕ}
    (hreplyBound : ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2) encNatPair encUnary)
    {bound : ℕ → ℕ} (hbound : ComputableInPolyTime bound encUnary encNat)
    {validOpenWord : ℕ → List Bool → List Bool → Bool}
    (hvalidOpen : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validOpenWord p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) encBool)
    {A : Conservation.WordExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsOraclePPT encBits (rangeAndOpenBoundedAdversaryWord replyBound bound validOpenWord A) := by
  have := computableInPolyTime_requestOpenValid hvalidOpen
  let openAdv : Conservation.WordExtractedAdversary := fun n keys =>
    let paramWord := (wordPairDecoder.decode keys).2
    ProbOracleComp.simulate
      (fun req : Unit × List Bool =>
        if requestOpenValid (validOpenWord n paramWord)
            (Conservation.wordRequestDecoder.decode req.2) then
          List.take (replyBound n (keys.length + req.2.length) + 1) <$> ProbOracleComp.query req
        else
          pure (encSilentOption encBits none))
      (A n keys)
  have hopen : IsOraclePPT encBits openAdv :=
    (hA.on.isOraclePPTOn_simulate (operationEncoding := encFinEnum Unit)
      (handler := fun (p : ℕ × List Bool) (req : Unit × List Bool) =>
        let paramWord := (wordPairDecoder.decode p.2).2
        if requestOpenValid (validOpenWord p.1 paramWord)
            (Conservation.wordRequestDecoder.decode req.2) then
          List.take (replyBound p.1 (p.2.length + req.2.length) + 1) <$> ProbOracleComp.query req
        else
          pure (encSilentOption encBits none))
      (prepare := id) ComputableInPolyTime.id' (by realize_ppt)).isOraclePPT
  refine (isOraclePPT_rangeBoundedAdversaryWord hreplyBound hbound hopen).congr
    fun n keys _ oracle s => ?_
  dsimp only [rangeBoundedAdversaryWord, rangeAndOpenBoundedAdversaryWord, rangeBoundedAdversary,
    openAdv]
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate,
    ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate,
    ProbOracleComp.runWith_simulate]
  congr 1
  funext ⟨⟨⟩, raw⟩ st
  by_cases hv : requestOpenValid (validOpenWord n (wordPairDecoder.decode keys).2)
      (Conservation.wordRequestDecoder.decode raw) = true
  · simp only [hv, Bool.and_true, ↓reduceIte, requestMap_requestInRange, runWith_norm]
    split_ifs
    · cases Conservation.wordRequestDecoder.decode raw <;>
        simp only [requestMap, id_eq, runWith_norm, pmf_norm, Function.comp_def] <;>
        exact congrArg (PMF.map · _) (funext fun ⟨_, _⟩ => by simp [List.take_take])
    · simp only [runWith_norm, pmf_norm, Option.getD_none]
      rw [List.take_of_length_le (by simp [encSilentOption])]
  · simp [eq_false hv, runWith_norm, pmf_norm]

end

/-! ### Private opening-domain reduction helpers and `actMQConservationOn_succProbability_le` -/

section GuardedOpening

private def guardedOpeningG {Tail : Type} (G : List Bool → Tail) (v : List Bool → Bool)
    (r : List Bool) : Tail ⊕ List Bool :=
  if v r then Sum.inl (G r) else Sum.inr r

private def guardedTailScheme {PK SK M T Sig : Type} [Inhabited Sig]
    (S : Signature.Scheme PK SK (M × T) Sig) :
    Signature.Scheme PK SK (M × (T ⊕ List Bool)) Sig where
  keyGen := S.keyGen
  sign sk tgt := match tgt with
    | (m, Sum.inl t) => S.sign sk (m, t)
    | (_, Sum.inr _) => pure default
  verify pk tgt sig := match tgt with
    | (m, Sum.inl t) => S.verify pk (m, t) sig
    | (_, Sum.inr _) => false

private def liftComOpenValidAdversary {Nf Ctx M T PK Sig : Type} (v : List Bool → Bool)
    (A : Conservation.ExtractedAdversary Nf Ctx (List Bool) (M × T) PK Sig) :
    Conservation.ExtractedAdversary Nf Ctx (List Bool) (M × (T ⊕ List Bool)) PK Sig :=
  fun pk =>
    ProbOracleComp.simulate
      (fun req =>
        if requestOpenValid v req then
          ProbOracleComp.query (requestMap id id (Prod.map id Sum.inl) req)
        else
          pure none)
      (A pk)

private def unliftCom {M T : Type} (dT : T) : M × (T ⊕ List Bool) → M × T :=
  Prod.map id (Sum.elim id fun _ => dT)

private theorem unliftCom_lift {M T : Type} (dT : T) (c : M × T) :
    unliftCom dT (Prod.map id Sum.inl c) = c := rfl

private theorem noteMap_id {Nf Ctx : Type} (x : Credit.Note Nf Ctx) : noteMap id id x = x := rfl

private theorem structuredTarget_guarded_eq {M T : Type} [AddCommGroup M]
    (v : List Bool → Bool) (F : List Bool → M) (G : List Bool → T) (m : M) (r : List Bool)
    (hr : v r = true) :
    UOV.structuredTarget F (guardedOpeningG G v) m r =
      Prod.map id Sum.inl (UOV.structuredTarget F G m r) := by
  simp [UOV.structuredTarget, guardedOpeningG, hr]

private theorem list_find?_congr_of_mem {α : Type} {p q : α → Bool} {l : List α}
    (h : ∀ a ∈ l, p a = q a) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self]
    cases q a
    · exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    · rfl

private theorem list_dedup_length_map_of_injective {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) :
    (l.map f).dedup.length = l.dedup.length := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    by_cases hmem : a ∈ tl
    · simp [List.dedup_cons_of_mem hmem, List.dedup_cons_of_mem (List.mem_map_of_mem hmem), ih]
    · simp [List.dedup_cons_of_notMem hmem,
        List.dedup_cons_of_notMem (by rwa [List.mem_map_of_injective hf]), ih]

private theorem map_structuredTarget_guarded {α M T : Type} [AddCommGroup M]
    (v : List Bool → Bool) (F : List Bool → M) (G : List Bool → T)
    (getM : α → M) (getO : α → List Bool) (l : List α) (hl : ∀ a ∈ l, v (getO a) = true) :
    l.map (fun a => UOV.structuredTarget F (guardedOpeningG G v) (getM a) (getO a)) =
      (l.map fun a => UOV.structuredTarget F G (getM a) (getO a)).map (Prod.map id Sum.inl) := by
  rw [List.map_map]
  exact List.map_congr_left fun a ha => structuredTarget_guarded_eq v F G _ _ (hl a ha)

private theorem guardedTailScheme_verify_lift {PK SK M T Sig : Type} [Inhabited Sig]
    (S : Signature.Scheme PK SK (M × T) Sig) (pk : PK) (tgt : M × T) (sig : Sig) :
    (guardedTailScheme S).verify pk (Prod.map id Sum.inl tgt) sig = S.verify pk tgt sig := by
  cases tgt
  rfl

private theorem list_contains_map_of_injective {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) (x : α) :
    (l.map f).contains (f x) = l.contains x := by
  simp [List.mem_map_of_injective hf]

private theorem requestMap_totals {Nf Ctx O C₁ C₂ Sig : Type} [DecidableEq Ctx]
    (fC : C₁ → C₂) (ctx : Ctx) (reqs : List (Conservation.Request Nf Ctx O C₁ Sig)) :
    Conservation.issuedAmount (reqs.map (requestMap id id fC)) ctx =
      Conservation.issuedAmount reqs ctx ∧
    Conservation.spentDebit (reqs.map (requestMap id id fC)) ctx =
      Conservation.spentDebit reqs ctx ∧
    Conservation.grantedRefund (reqs.map (requestMap id id fC)) ctx =
      Conservation.grantedRefund reqs ctx := by
  have his : Conservation.issuesIn (reqs.map (requestMap id id fC)) ctx =
      (Conservation.issuesIn reqs ctx).map fun ir =>
        { ir with commitment := fC ir.commitment } := by
    rw [Conservation.issuesIn, Conservation.issuesIn, List.filterMap_map, List.map_filterMap]
    congr 1
    funext r
    cases r with
    | issue ir => by_cases h : ir.ctx = ctx <;> simp [requestMap, h]
    | spend _ => rfl
  have hsp : Conservation.spends (reqs.map (requestMap id id fC)) =
      (Conservation.spends reqs).map fun s =>
        { s with changeCommitment := fC s.changeCommitment } := by
    rw [Conservation.spends, Conservation.spends, List.filterMap_map, List.map_filterMap]
    congr 1
    funext r
    cases r <;> rfl
  simp [Conservation.issuedAmount, Conservation.spentDebit, Conservation.grantedRefund,
    Conservation.spendsIn, his, hsp, List.filter_map, List.map_map, Function.comp_def]

private theorem extractedConservationAccept_requestMap_com {Nf Ctx O C₁ C₂ PK Sig : Type}
    [DecidableEq Ctx] (fC : C₁ → C₂) (pk : PK) (ctx : Ctx)
    (l : List (Conservation.Request Nf Ctx O C₁ Sig × Option Sig)) :
    Conservation.extractedConservationAccept ⟨pk, ctx, l.map (Prod.map (requestMap id id fC) id)⟩ =
      Conservation.extractedConservationAccept ⟨pk, ctx, l⟩ := by
  have hmap : (l.map (Prod.map (requestMap id id fC) id)).map Prod.fst =
      (l.map Prod.fst).map (requestMap id id fC) := by
    simp [List.map_map, Function.comp_def]
  have ht := requestMap_totals fC ctx (l.map Prod.fst)
  simp only [Conservation.extractedConservationAccept, hmap, ht.1, ht.2.1, ht.2.2]

private theorem pmf_bind_eq_of_map_eq {α β γ : Type} {p₁ : PMF α} {p₂ : PMF β} (f : α → β)
    {g₁ : α → PMF γ} {g₂ : β → PMF γ} (hp : p₁.map f = p₂) (hg : ∀ a, g₁ a = g₂ (f a)) :
    p₁.bind g₁ = p₂.bind g₂ := by
  rw [← hp, PMF.bind_map]
  exact congrArg (p₁.bind ·) (funext hg)

private theorem prodMap_id_inl_injective {M T : Type} :
    Function.Injective (Prod.map (id : M → M) (Sum.inl : T → T ⊕ List Bool)) :=
  Function.Injective.prodMap Function.injective_id Sum.inl_injective

private theorem runWith_rangeBounded_liftCom_eq {Nf Ctx M T PK Sig S₁ S₂ : Type}
    (bound : ℕ) (v : List Bool → Bool)
    (A : Conservation.ExtractedAdversary Nf Ctx (List Bool) (M × T) PK Sig)
    (O₁ : Conservation.Request Nf Ctx (List Bool) (M × (T ⊕ List Bool)) Sig → S₁ →
      PMF (Option Sig × S₁))
    (O₂ : Conservation.Request Nf Ctx (List Bool) (M × T) Sig → S₂ → PMF (Option Sig × S₂))
    (rep : S₁ → S₂) (pk : PK) (s₀ : S₁) (s₀' : S₂) (hs₀ : rep s₀ = s₀')
    (hstep : ∀ req s₁, requestOpenValid v req = true → requestInRange bound req = true →
      (O₁ (requestMap id id (Prod.map id Sum.inl) req) s₁).map (fun x => (x.1, rep x.2)) =
        O₂ req (rep s₁)) :
    (ProbOracleComp.runWith O₁
      (rangeBoundedAdversary bound (liftComOpenValidAdversary v A) pk) s₀).map
        (fun x => (x.1, rep x.2)) =
      ProbOracleComp.runWith O₂
        (rangeBoundedAdversary bound (openValidAdversary v A) pk) s₀' := by
  subst hs₀
  unfold rangeBoundedAdversary liftComOpenValidAdversary openValidAdversary
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate,
    ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate]
  refine ProbOracleComp.runWith_map_state _ _ rep (fun req s₁ => ?_) (A pk) s₀
  by_cases hv : requestOpenValid v req = true
  · simp only [hv, ↓reduceIte, ProbOracleComp.runWith_query, requestMap_requestInRange]
    split_ifs with hrange
    · simpa only [ProbOracleComp.runWith_query] using hstep req s₁ hv hrange
    · simp [ProbOracleComp.runWith_pure, PMF.pure_map]
  · simp only [eq_false hv, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]

variable {Nf Ctx M T PK SK Sig : Type}
  [DecidableEq Nf] [DecidableEq Ctx] [DecidableEq M] [DecidableEq T]
  [AddCommGroup M] [Inhabited Sig]
  (bound : ℕ) (v : List Bool → Bool) (F : List Bool → M) (G : List Bool → T)
  (encodeState : Nf → Ctx → ℕ → M) (refundEmbed : ℕ → M)
  (S : Signature.Scheme PK SK (M × T) Sig)

private theorem acceptRequest_liftCom (pk : PK) (dT : T)
    (acc : List (Conservation.Request Nf Ctx (List Bool) (M × (T ⊕ List Bool)) Sig))
    (req : Conservation.Request Nf Ctx (List Bool) (M × T) Sig)
    (h : requestOpenValid v req = true) :
    Conservation.acceptRequest
        (actCom F (guardedOpeningG G v) encodeState) (actTag refundEmbed)
        (guardedTailScheme S) pk acc (requestMap id id (Prod.map id Sum.inl) req) =
      Conservation.acceptRequest (actCom F G encodeState) (actTag refundEmbed) S pk
        (acc.map (requestMap id id (unliftCom dT))) req := by
  cases req with
  | issue ir =>
    simp only [requestOpenValid] at h
    simp [Conservation.acceptRequest, Conservation.acceptLocal, requestMap, actCom, guardedOpeningG,
      h, Prod.ext_iff]
  | spend sr =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have hnf := hasSpentNullifier_map_requestMap id id (unliftCom dT)
      Function.injective_id Function.injective_id acc sr.ctx sr.nullifier
    simp only [id_eq] at hnf
    simp [Conservation.acceptRequest, Conservation.acceptLocal, Conservation.SpendRequest.inputNote,
      requestMap, actCom, actTag, Credit.target, guardedOpeningG, guardedTailScheme, h1, h2, hnf,
      Prod.ext_iff]

private theorem eval_actMQConservation_guardedTailScheme_eq
    (A : Conservation.ExtractedAdversary Nf Ctx (List Bool) (M × T) PK Sig) :
    ProbComp.eval (actMQConservationExperiment bound
        (actCom F (guardedOpeningG G v) encodeState) (actTag refundEmbed) (guardedTailScheme S)
        (liftComOpenValidAdversary v A)) =
      ProbComp.eval (actMQConservationExperiment bound (actCom F G encodeState)
        (actTag refundEmbed) S (openValidAdversary v A)) := by
  simp only [actMQConservationExperiment, Conservation.extractedConservationExperiment,
    Conservation.runExtractedConservation, ProbOracleComp.runLogWith, ProbOracleComp.eval_runState,
    pmf_norm]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun keys _ => pmf_bind_eq_of_map_eq _
    (runWith_rangeBounded_liftCom_eq bound v A _ _ (List.map (Prod.map (requestMap id id
      (unliftCom (G []))) id)) keys.1 [] [] rfl fun req log hv _ => by
        simp only [ProbOracleComp.logOracle, Conservation.extractedIssuerOracle, List.map_map,
          Function.comp_def, Prod.map, acceptRequest_liftCom v F G encodeState refundEmbed S _
            (G []) _ _ hv]
        split_ifs <;> simp [pmf_norm]
        cases req <;> simp [Conservation.Request.signedMessage, actTag, guardedTailScheme,
          unliftCom_lift, requestMap, pmf_norm])
    fun ⟨ctx, log⟩ =>
      congrArg PMF.pure (extractedConservationAccept_requestMap_com _ keys.1 ctx log).symm

private theorem eval_runExtracted_guardedTailScheme_eq [Inhabited Nf] [Inhabited Ctx]
    (A : Conservation.ExtractedAdversary Nf Ctx (List Bool) (M × T) PK Sig) :
    ProbComp.eval (runExtracted (guardedTailScheme S)
        (Credit.target (actCom F (guardedOpeningG G v) encodeState) (actTag refundEmbed))
        (Conservation.noteForger (actCom F (guardedOpeningG G v) encodeState) (actTag refundEmbed)
          (guardedTailScheme S) (rangeBoundedAdversary bound (liftComOpenValidAdversary v A)))) =
      ProbComp.eval (runExtracted S
        (Credit.target (actCom F G encodeState) (actTag refundEmbed))
        (Conservation.noteForger (actCom F G encodeState) (actTag refundEmbed) S
          (rangeBoundedAdversary bound (openValidAdversary v A)))) := by
  simp only [runExtracted, Conservation.noteForger, ProbOracleComp.runLog, ProbOracleComp.runState,
    runWith_norm, pmf_norm]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => pmf_bind_eq_of_map_eq _
    (runWith_rangeBounded_liftCom_eq bound v A _ _ (Prod.map (List.map (requestMap id id
      (unliftCom (G [])))) id) pk ([], []) ([], []) rfl fun req ⟨acc, log⟩ hv _ => by
        simp only [StateT.run, Conservation.noteForgerHandler, Prod.map, id_eq,
          acceptRequest_liftCom v F G encodeState refundEmbed S pk (G []) acc req hv]
        split_ifs <;> simp [runWith_norm, pmf_norm]
        cases req <;> simp [requestOpenValid] at hv <;> simp [Conservation.Request.outputPayload,
          Credit.target, actCom, actTag, guardedOpeningG, guardedTailScheme, unliftCom_lift,
          requestMap, noteMap_id, hv, runWith_norm, pmf_norm])
    fun ⟨_, acc, _⟩ => by
      simp [runWith_norm, pmf_norm, findNoteForgery_map_requestMap id id (unliftCom (G []))
        Function.injective_id Function.injective_id acc, noteMap_id]

private theorem runExtracted_guardedTailScheme_log_valid [Inhabited Nf] [Inhabited Ctx]
    (A : Conservation.ExtractedAdversary Nf Ctx (List Bool) (M × T) PK Sig)
    {run : Execution PK (Credit.Note Nf Ctx) (List Bool) Sig}
    (hrun : run ∈ (ProbComp.eval (runExtracted (guardedTailScheme S)
        (Credit.target (actCom F (guardedOpeningG G v) encodeState) (actTag refundEmbed))
        (Conservation.noteForger (actCom F (guardedOpeningG G v) encodeState) (actTag refundEmbed)
          (guardedTailScheme S)
          (rangeBoundedAdversary bound (liftComOpenValidAdversary v A))))).support) :
    ∀ p σ, (p, σ) ∈ run.log → v p.opening = true := by
  supp_cases hrun [runExtracted, Conservation.noteForger, rangeBoundedAdversary,
    liftComOpenValidAdversary, ProbOracleComp.runLog, ProbOracleComp.runState] with
    ⟨keys, _, res, hres, rfl⟩
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_simulate,
    ProbOracleComp.runWith_simulate] at hres
  supp_cases hres [ProbOracleComp.runWith_pure] with ⟨⟨⟨_, acc⟩, log⟩, hsteps, rfl⟩
  obtain ⟨⟨a', acc', log'⟩, hsteps', heq⟩ := hsteps
  simp only [Prod.mk.injEq] at heq
  obtain ⟨⟨_, rfl⟩, rfl⟩ := heq
  exact ProbOracleComp.runWith_invariant _
    (fun st : List _ × List (Payload (Credit.Note Nf Ctx) (List Bool) × Sig) =>
      ∀ p σ, (p, σ) ∈ st.2 → v p.opening = true)
    (fun req ⟨acc₀, log₀⟩ hlog _ ⟨acc₁, log₁⟩ hstep => by
      by_cases hv : requestOpenValid v req = true
      · simp only [hv, ↓reduceIte, ProbOracleComp.runWith_query] at hstep
        split_ifs at hstep with hrange
        · simp only [ProbOracleComp.runWith_query, StateT.run, Conservation.noteForgerHandler]
            at hstep
          split_ifs at hstep with hacc
          · supp_cases hstep [runWith_norm, pmf_norm] with ⟨σ, _, _, hst⟩
            rw [hst.2]
            intro p τ hp
            rcases List.mem_append.mp hp with hp | hp
            · exact hlog p τ hp
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hp)
              cases req with
              | issue _ => exact hv
              | spend _ => exact (Bool.and_eq_true_iff.mp hv).2
          · supp_cases hstep [runWith_norm, pmf_norm]
            exact hlog
        · supp_cases hstep [runWith_norm, pmf_norm]
          exact hlog
      · supp_cases hstep [eq_false hv, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
        exact hlog)
    (A keys.1) ([], []) (by simp) a' (acc', log') hsteps'

omit [DecidableEq Nf] [DecidableEq Ctx] [DecidableEq M] [DecidableEq T] in
private theorem guardedTailScheme_verify_of_sign (hS : S.Correct) {keys}
    (hkeys : keys ∈ (ProbComp.eval S.keyGen).support)
    (p : Payload (Credit.Note Nf Ctx) (List Bool)) (σ : Sig)
    (hσ : σ ∈ (ProbComp.eval ((guardedTailScheme S).sign keys.2
      (Credit.target (actCom F (guardedOpeningG G v) encodeState) (actTag refundEmbed)
        p.message p.opening))).support)
    (hp : v p.opening = true) :
    (guardedTailScheme S).verify keys.1
      (Credit.target (actCom F (guardedOpeningG G v) encodeState) (actTag refundEmbed)
        p.message p.opening) σ = true := by
  simpa [Credit.target, actCom, actTag, guardedOpeningG, guardedTailScheme, hp] using
    hS keys hkeys _ σ (by simpa [Credit.target, actCom, actTag, guardedOpeningG,
      guardedTailScheme, hp] using hσ)

private theorem invalidReplyExperiment_guardedTailScheme_eq_zero [Inhabited Nf] [Inhabited Ctx]
    (hS : S.Correct) (A : Conservation.ExtractedAdversary Nf Ctx (List Bool) (M × T) PK Sig) :
    Experiment.succProbability (invalidReplyExperiment (guardedTailScheme S)
        (Credit.target (actCom F (guardedOpeningG G v) encodeState) (actTag refundEmbed))
        (Conservation.noteForger (actCom F (guardedOpeningG G v) encodeState) (actTag refundEmbed)
          (guardedTailScheme S)
          (rangeBoundedAdversary bound (liftComOpenValidAdversary v A)))) = 0 := by
  rw [Experiment.succProbability, Game.succProbability, invalidReplyExperiment, ProbComp.eval_map]
  refine (congrArg (fun p : PMF Bool => (p true).toNNReal)
    (?_ : _ = PMF.pure false)).trans (by simp [PMF.pure_apply])
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
    fun run hrun => congrArg PMF.pure ?_).trans (PMF.bind_const _ _)
  have hval := runExtracted_guardedTailScheme_log_valid bound v F G encodeState refundEmbed S A hrun
  supp_cases hrun [runExtracted] with ⟨keys, hkeys, res, hres, rfl⟩
  simp only [anyInvalidReply, List.any_eq_false, Bool.not_eq_true', Bool.not_eq_false]
  exact fun ⟨p, σ⟩ he => ProbOracleComp.forall_mem_runLog
    (P := fun e => v e.1.opening = true → (guardedTailScheme S).verify keys.1 (Credit.target
      (actCom F (guardedOpeningG G v) encodeState) (actTag refundEmbed) e.1.message e.1.opening)
      e.2 = true) (guardedTailScheme_verify_of_sign v F G encodeState refundEmbed S hS hkeys)
    _ hres (p, σ) he (hval p σ he)

private theorem stepValidClaim_foldl_guardedTailScheme {M' : Type} (embed : M' → M) (pk : PK)
    (xs : List (Payload M' (List Bool) × Sig)) (acc : List (ClawClaim M (List Bool) Sig))
    (hxs : ∀ p σ, (p, σ) ∈ xs → v p.opening = true) (haccV : ∀ c ∈ acc, v c.opening = true) :
    xs.foldl (stepValidClaim (guardedTailScheme S) (UOV.structuredTarget F (guardedOpeningG G v))
        embed pk) acc =
      xs.foldl (stepValidClaim S (UOV.structuredTarget F G) embed pk) acc ∧
    ∀ c ∈ xs.foldl (stepValidClaim S (UOV.structuredTarget F G) embed pk) acc,
      v c.opening = true := by
  induction xs generalizing acc with
  | nil => exact ⟨rfl, haccV⟩
  | cons hd tl ih =>
    have hp := hxs hd.1 hd.2 List.mem_cons_self
    have hstep := show stepValidClaim (guardedTailScheme S)
        (UOV.structuredTarget F (guardedOpeningG G v)) embed pk acc hd =
        stepValidClaim S (UOV.structuredTarget F G) embed pk acc hd by
      simp only [stepValidClaim, structuredTarget_guarded_eq v F G _ _ hp,
        map_structuredTarget_guarded v F G ClawClaim.message ClawClaim.opening acc haccV,
        guardedTailScheme_verify_lift, list_contains_map_of_injective prodMap_id_inl_injective]
    simpa only [List.foldl_cons, hstep] using ih _ (fun q τ hq => hxs q τ (.tail _ hq)) fun c hc =>
      (show c ∈ acc ∨ c = ⟨embed hd.1.message, hd.1.opening, hd.2⟩ by
        simp only [stepValidClaim] at hc
        split_ifs at hc <;> simp_all).elim (haccV c) (· ▸ hp)

private theorem clawAccept_of_guardedTailScheme {M' : Type} (embed : M' → M)
    (run : Execution PK M' (List Bool) Sig)
    (hvalid : ∀ p σ, (p, σ) ∈ run.log → v p.opening = true)
    (hacc : clawAccept (guardedTailScheme S) (UOV.structuredTarget F (guardedOpeningG G v))
      (clawExecutionOfExtracted (guardedTailScheme S)
        (UOV.structuredTarget F (guardedOpeningG G v)) embed run) = true) :
    clawAccept S (UOV.structuredTarget F G)
      (clawExecutionOfExtracted S (UOV.structuredTarget F G) embed run) = true := by
  by_cases hvout : v run.output.payload.opening = true
  · obtain ⟨hlogEq, hlogV⟩ := stepValidClaim_foldl_guardedTailScheme v F G S embed run.publicKey
      run.log [] hvalid (by simp)
    have hexec : clawExecutionOfExtracted (guardedTailScheme S)
        (UOV.structuredTarget F (guardedOpeningG G v)) embed run =
        clawExecutionOfExtracted S (UOV.structuredTarget F G) embed run := by
      simp only [clawExecutionOfExtracted, hlogEq, structuredTarget_guarded_eq v F G _ _ hvout,
        map_structuredTarget_guarded v F G ClawClaim.message ClawClaim.opening _ hlogV,
        guardedTailScheme_verify_lift, list_contains_map_of_injective prodMap_id_inl_injective]
    rw [hexec] at hacc
    set ex := clawExecutionOfExtracted S (UOV.structuredTarget F G) embed run
    have hclaimsV : ∀ c ∈ ex.claims, v c.opening = true := fun c hc => by
      dsimp only [ex, clawExecutionOfExtracted] at hc
      split_ifs at hc
      · exact (List.mem_cons.mp hc).elim (· ▸ hvout) (hlogV c)
      · cases hc
    have hqT := map_structuredTarget_guarded v F G (fun e => e.1.1) (fun e => e.1.2) ex.log
      fun e he => (List.mem_map.mp he).elim fun ⟨p, σ⟩ ⟨hp, h⟩ => h ▸ hvalid p σ hp
    have hcT := map_structuredTarget_guarded v F G ClawClaim.message ClawClaim.opening ex.claims
      hclaimsV
    simp only [clawAccept, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hacc ⊢
    refine ⟨⟨by simpa only [hqT, list_dedup_length_map_of_injective prodMap_id_inl_injective] using
        hacc.1.1, (List.nodup_map_iff prodMap_id_inl_injective).mp (by
          simpa only [hcT] using hacc.1.2)⟩, fun c hc => ?_⟩
    simpa [structuredTarget_guarded_eq v F G _ _ (hclaimsV c hc), guardedTailScheme_verify_lift]
      using hacc.2 c hc
  · simp [clawAccept, clawExecutionOfExtracted, UOV.structuredTarget, guardedOpeningG,
      guardedTailScheme, eq_false hvout] at hacc

private theorem gCollisionAccept_guardedOpeningG_iff {Param : Type}
    {Tail : Param → Type} [∀ d, DecidableEq (Tail d)]
    (G : ∀ d, List Bool → Tail d) (validOpen : ℕ → Param → List Bool → Bool) (n : ℕ) (d : Param)
    (opt : Option (List Bool × List Bool)) :
    gCollisionAccept (guardedOpeningG (G d) (validOpen n d)) opt = true ↔
      opt.any (fun p => isCollisionFor G validOpen n d p.1 p.2) = true := by
  cases opt with
  | none => simp [gCollisionAccept]
  | some p =>
    rcases p with ⟨r₁, r₂⟩
    simp only [gCollisionAccept, Option.any_some, isCollisionFor_eq_true_iff, decide_eq_true_eq]
    cases h1 : validOpen n d r₁ <;> cases h2 : validOpen n d r₂ <;>
      simp [guardedOpeningG, h1, h2]

omit [Inhabited Sig] in
private theorem isCollisionFor_of_guardedTailScheme {Param : Type}
    {Tail : Param → Type} [∀ d, DecidableEq (Tail d)]
    (G : ∀ d, List Bool → Tail d) (validOpen : ℕ → Param → List Bool → Bool) (n : ℕ) (d : Param)
    {M' : Type} (embed : M' → M) (target : M' → List Bool → M × Tail d)
    (htarget : ∀ m r, target m r = UOV.structuredTarget F (G d) (embed m) r)
    (target' : M' → List Bool → M × (Tail d ⊕ List Bool))
    (htarget' : ∀ m r, target' m r =
      UOV.structuredTarget F (guardedOpeningG (G d) (validOpen n d)) (embed m) r)
    (run : Execution PK M' (List Bool) Sig)
    (hvalid : ∀ p σ, (p, σ) ∈ run.log → validOpen n d p.opening = true)
    (hcol : gCollisionAccept (guardedOpeningG (G d) (validOpen n d))
        ((findBindingWitness target' run.output.payload run.log).map fun w =>
          (w.first.opening, w.second.opening)) = true) :
    ((findBindingWitness target run.output.payload run.log).map fun w =>
        (w.first.opening, w.second.opening)).any
      (fun p => isCollisionFor G validOpen n d p.1 p.2) = true := by
  rw [findBindingWitness] at hcol ⊢
  by_cases hvout : validOpen n d run.output.payload.opening = true
  · rw [list_find?_congr_of_mem (q := fun e => decide
        (target e.1.message e.1.opening =
          target run.output.payload.message run.output.payload.opening)) fun e he =>
      decide_eq_decide.mpr (by
        simp [htarget, htarget', UOV.structuredTarget, guardedOpeningG,
          hvalid e.1 e.2 he, hvout, Prod.ext_iff])] at hcol
    exact (gCollisionAccept_guardedOpeningG_iff G validOpen n d _).mp hcol
  · rw [List.find?_eq_none.mpr fun e he => by
      simp only [decide_eq_true_eq, htarget', UOV.structuredTarget, guardedOpeningG,
        hvalid e.1 e.2 he, eq_false hvout, ↓reduceIte, Prod.ext_iff, not_and]
      exact fun _ h => by cases h] at hcol
    simp [gCollisionAccept] at hcol

end GuardedOpening

public section

/-- Single-parameter advantage bound for opening-domain-guarded `actMQConservationExperiment`
with `openValidAdversary`: reduces conservation wins to `clawExperiment` and domain-restricted
`isCollisionFor G validOpen n d`. -/
theorem actMQConservationOn_succProbability_le
    {Param : Type} {Nullifier Context Message Tail : Param → Type}
    [∀ d, DecidableEq (Nullifier d)] [∀ d, DecidableEq (Context d)]
    [∀ d, AddCommGroup (Message d)]
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    (F : ∀ d, List Bool → Message d) (G : ∀ d, List Bool → Tail d)
    (encodeState : ∀ d, Nullifier d → Context d → ℕ → Message d)
    (refundEmbed : ∀ d, ℕ → Message d)
    (validOpen : ℕ → Param → List Bool → Bool) (n : ℕ) (d : Param)
    [Inhabited (Nullifier d)] [Inhabited (Context d)]
    (bound : ℕ)
    (hembed : Set.InjOn (actEmbed (encodeState d) (refundEmbed d))
      {note : Credit.Note (Nullifier d) (Context d) | NoteInRange bound note})
    (S : Signature.Scheme (List Bool) (List Bool) (Message d × Tail d) (List Bool))
    (hS : S.Correct)
    (A : Conservation.ExtractedAdversary (Nullifier d) (Context d) (List Bool)
      (Message d × Tail d) (List Bool) (List Bool)) :
    Experiment.succProbability
        (actMQConservationExperiment bound (actCom (F d) (G d) (encodeState d))
          (actTag (refundEmbed d)) S (openValidAdversary (validOpen n d) A)) ≤
      Experiment.succProbability
          (clawExperiment S (UOV.structuredTarget (F d) (G d))
            (clawReduction S (UOV.structuredTarget (F d) (G d))
              (actEmbed (encodeState d) (refundEmbed d))
              (Conservation.noteForger (actCom (F d) (G d) (encodeState d))
                (actTag (refundEmbed d)) S
                (rangeBoundedAdversary bound (openValidAdversary (validOpen n d) A))))) +
        (((ProbComp.eval
            (gCollisionReduction S
              (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
              (Conservation.noteForger (actCom (F d) (G d) (encodeState d))
                (actTag (refundEmbed d)) S
                (rangeBoundedAdversary bound (openValidAdversary (validOpen n d) A))))).map
          fun opt => opt.any fun p => isCollisionFor G validOpen n d p.1 p.2) true).toNNReal := by
  let v := validOpen n d
  let G' := guardedOpeningG (G d) v
  have hcons : Experiment.succProbability (actMQConservationExperiment bound
        (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)) S (openValidAdversary v A)) =
      Experiment.succProbability (actMQConservationExperiment bound
        (actCom (F d) G' (encodeState d)) (actTag (refundEmbed d)) (guardedTailScheme S)
        (liftComOpenValidAdversary v A)) := by
    simp only [Experiment.succProbability, Game.succProbability, G',
      eval_actMQConservation_guardedTailScheme_eq]
  have hsplit := actMQConservation_succProbability_le bound (F d) G' (encodeState d) (refundEmbed d)
    hembed (guardedTailScheme S) (liftComOpenValidAdversary v A)
  rw [invalidReplyExperiment_guardedTailScheme_eq_zero bound v (F d) (G d) (encodeState d)
    (refundEmbed d) S hS A, add_zero] at hsplit
  have hrunEq := eval_runExtracted_guardedTailScheme_eq bound v (F d) (G d) (encodeState d)
    (refundEmbed d) S A
  refine hcons.le.trans (hsplit.trans (add_le_add ?_ ?_))
  · simp only [Experiment.succProbability, Game.succProbability, clawExperiment, ProbComp.eval_map,
      eval_runClaw_clawReduction_eq _ _ _ _ (credit_target_actCom_actTag _ _ _ _), G', PMF.map_comp]
    rw [← hrunEq]
    exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) (Cslib.Probability.PMF.map_true_mono _
      fun run hr h => clawAccept_of_guardedTailScheme v (F d) (G d) S _ run
        (runExtracted_guardedTailScheme_log_valid bound v (F d) (G d) (encodeState d)
          (refundEmbed d) S A hr) h)
  · simp only [Experiment.succProbability, Game.succProbability, gCollisionExperiment,
      gCollisionReduction, bindingReduction, ProbComp.eval_map, G', PMF.map_comp]
    rw [← hrunEq]
    exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) (Cslib.Probability.PMF.map_true_mono _
      fun run hr h => isCollisionFor_of_guardedTailScheme (F d) G validOpen n d _ _
        (credit_target_actCom_actTag _ _ _ _) _ (credit_target_actCom_actTag _ _ _ _) run
        (runExtracted_guardedTailScheme_log_valid bound v (F d) (G d) (encodeState d)
          (refundEmbed d) S A hr) h)

end

/-! ### Note-forgery instantiation `actNoteForgerWord` and unified `PMF` law bridges -/

private theorem runWith_interpret_map_state_simulate
    {Q₁ Q₂ Q₃ Q₄ α S₁ S₂ Ext : Type}
    {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type} {spec₃ : Q₃ → Type} {spec₄ : Q₄ → Type}
    (O₁ : (q : Q₁) → StateT Ext PMF (spec₁ q)) (O₂ : (q : Q₂) → StateT Ext PMF (spec₂ q))
    (h₁ : (q : Q₃) → StateT S₁ (ProbOracleComp spec₁) (spec₃ q))
    (h₂ : (q : Q₄) → StateT S₂ (ProbOracleComp spec₂) (spec₄ q))
    (adapter : (q : Q₃) → ProbOracleComp spec₄ (spec₃ q)) (rep : S₁ → S₂)
    (hstep : ∀ q s₁ ext,
      (ProbOracleComp.runWith O₁ (h₁ q s₁) ext).map (fun ⟨⟨r, s₁'⟩, ext'⟩ => (r, rep s₁', ext')) =
        ProbOracleComp.runWith
          (fun q₄ (st : S₂ × Ext) =>
            (ProbOracleComp.runWith O₂ (h₂ q₄ st.1) st.2).map fun ⟨⟨r, s₂'⟩, ext'⟩ =>
              (r, s₂', ext'))
          (adapter q) (rep s₁, ext))
    (prog : ProbOracleComp spec₃ α) (s₁ : S₁) (ext : Ext) :
    (ProbOracleComp.runWith O₁
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h₁)
        prog).run s₁) ext).map (fun ⟨⟨a, s₁'⟩, ext'⟩ => ((a, rep s₁'), ext')) =
      ProbOracleComp.runWith O₂
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h₂)
          (ProbOracleComp.simulate adapter prog)).run (rep s₁)) ext := by
  rw [ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_simulate]
  have hsim := ProbOracleComp.runWith_map_state
    (fun q (st : S₁ × Ext) =>
      (ProbOracleComp.runWith O₁ (h₁ q st.1) st.2).map fun ⟨⟨r, s₁'⟩, ext'⟩ => (r, s₁', ext'))
    (fun q (st : S₂ × Ext) =>
      ProbOracleComp.runWith (fun q₄ (st' : S₂ × Ext) =>
        (ProbOracleComp.runWith O₂ (h₂ q₄ st'.1) st'.2).map fun ⟨⟨r, s₂'⟩, ext'⟩ =>
          (r, s₂', ext'))
        (adapter q) st)
    (fun st : S₁ × Ext => (rep st.1, st.2))
    (fun q ⟨s, e⟩ => by
      rw [PMF.map_comp]
      exact (congrArg (PMF.map · _) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)).trans (hstep q s e))
    prog (s₁, ext)
  have h := congrArg (PMF.map fun ⟨a, s₂', ext'⟩ => ((a, s₂'), ext')) hsim
  rw [PMF.map_comp] at h
  dsimp only [StateT.run]
  refine (PMF.map_comp _ _ _).trans (Eq.trans ?_ h)
  exact congrArg (PMF.map · _) (funext fun ⟨_, _, _⟩ => rfl)

namespace WordActMQOps

section NoteForger

variable {Param : Type} {encParam : Param ↪ List Bool}
  {Nullifier Context Message Tail : Param → Type} [∀ d, AddCommGroup (Message d)]
  {encNf : ∀ d, Nullifier d ↪ List Bool} {decNf : ∀ d, Decoder (encNf d)}
  {encCtx : ∀ d, Context d ↪ List Bool} {decCtx : ∀ d, Decoder (encCtx d)}
  {encMsg : ∀ d, Message d ↪ List Bool} {decMsg : ∀ d, Decoder (encMsg d)}
  {encTail : ∀ d, Tail d ↪ List Bool} {decTail : ∀ d, Decoder (encTail d)}
  {F : ∀ d, List Bool → Message d} {G : ∀ d, List Bool → Tail d}
  {encodeState : ∀ d, Nullifier d → Context d → ℕ → Message d}
  {refundEmbed : ∀ d, ℕ → Message d}
  (ops : WordActMQOps encParam decNf decCtx decMsg decTail F G encodeState refundEmbed)

private def actNoteForgerHandlerWord (sigBound : ℕ → ℕ → ℕ) (S : WordSignatureScheme)
    (n : ℕ) (keys : List Bool) (req : Unit × List Bool)
    (accepted : List (Conservation.Request (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool))) :
    FunctionOracleComp Unit
      (List Bool ×
        List (Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))) :=
  let (spk, paramWord) := wordPairDecoder.decode keys
  let decReq := ops.canonRequestWord paramWord (Conservation.wordRequestDecoder.decode req.2)
  if ops.actAcceptRequestWord S paramWord spk accepted decReq then do
    let out := decReq.outputPayload
    let tgt := ops.targetWord paramWord (ops.embedWord paramWord out.message) out.opening
    let sig ← List.take (sigBound n tgt.length) <$>
      ProbOracleComp.query ((), Conservation.encNotePayload out)
    return (encSilentOption encBits (some sig), accepted ++ [decReq])
  else
    return (encSilentOption encBits none, accepted)

private theorem isOraclePPTOn_actNoteForgerHandlerWord (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (S : WordSignatureScheme) :
    IsOraclePPTOn Conservation.encRequestCall Conservation.encRequestReply
      (fun ⟨caller, req, accepted⟩ =>
        ops.actNoteForgerHandlerWord sigBound S caller.1 caller.2 req accepted) := by
  have := ops.canonRequestWord_polyTime
  have := ops.actAcceptRequestWord_polyTime S
  have := Conservation.computableInPolyTime_requestOutputPayload
  have := ops.targetWord_polyTime
  have := ops.embedWord_polyTime
  realize_ppt [actNoteForgerHandlerWord]

public section

/-- Word-level semantic note-forgery reduction corresponding to `Conservation.noteForger` on
VOLE-ACT-MQ: instantiates `Conservation.noteForgerWordOf` with `actNoteForgerHandlerWord`. -/
def actNoteForgerWord (sigBound : ℕ → ℕ → ℕ) (S : WordSignatureScheme)
    (A : Conservation.WordExtractedAdversary) :
    WordExtractedForgerOf (Credit.Note (List Bool) (List Bool)) :=
  Conservation.noteForgerWordOf (ops.actNoteForgerHandlerWord sigBound S) A

/-- `actNoteForgerWord` is uniform strict oracle PPT whenever `sigBound`, `ops`, and `A` are
efficient. -/
theorem isOraclePPTOn_actNoteForgerWord {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (S : WordSignatureScheme)
    {A : Conservation.WordExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsOraclePPTOn encParamInput Conservation.encNoteToken
      (fun p => ops.actNoteForgerWord sigBound S A p.1 p.2) := by
  have hcanonDec : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        ops.canonRequestWord (wordPairDecoder.decode p.1.2).2
          (Conservation.wordRequestDecoder.decode p.2))
      (encProd encParamInput encBits) Conservation.encWordRequest := by
    have := ops.canonRequestWord_polyTime
    realize_ppt
  obtain ⟨dc, dd, hdecBound⟩ := hcanonDec.polyBounded_length.exists_le
  have hhandler := ops.isOraclePPTOn_actNoteForgerHandlerWord sigBound hsigBound S
  have hrun : IsOraclePPTOn encParamInput (encProd encBits Conservation.encRequestLog)
      (fun p =>
        Conservation.noteForgerRunOf (ops.actNoteForgerHandlerWord sigBound S) A p.1 p.2) := by
    dsimp only [Conservation.noteForgerRunOf]
    refine hA.run_interpret_preprocess_open_of_bounded_growth
      (input := encParamInput) (stateEncoding := Conservation.encRequestLog)
      (operationEncoding := encFinEnum Unit)
      (handler := fun caller => ops.actNoteForgerHandlerWord sigBound S caller.1 caller.2)
      (prepare := fun p : ℕ × List Bool => (p.1, p.2)) (initial := fun _ => [])
      (growth := fun c w =>
        2 * (dc * ((encProd encParamInput encBits (c, w)).length + 1) ^ dd) + 2)
      (by fun_prop) hhandler (ComputableInPolyTime.const [])
      (fun _ _ => True) (fun _ => trivial) (by growth_poly)
      fun caller req accepted _ res hres => ⟨trivial, by
        supp_cases hres [actNoteForgerHandlerWord, OracleComp.support]
        · dsimp only
          rw [Conservation.encRequestLog, length_encList_append_singleton]
          exact Nat.add_le_add_left
            (Nat.add_le_add (Nat.mul_le_mul_left 2 (hdecBound (caller, req.2))) (by decide)) _
        · exact Nat.le_add_right _ _⟩
  have _ := Conservation.computableInPolyTime_findNoteForgery
  exact hrun.map (by realize_ppt)

end

private noncomputable def targetSignLogOracle (S : WordSignatureScheme)
    (d : Param) (sk : List Bool)
    (p : Payload (Credit.Note (Nullifier d) (Context d)) (List Bool))
    (log : List (Payload (Credit.Note (Nullifier d) (Context d)) (List Bool) × List Bool)) :
    PMF (List Bool ×
      List (Payload (Credit.Note (Nullifier d) (Context d)) (List Bool) × List Bool)) :=
  (ProbComp.eval (S.sign sk (encProd (encMsg d) (encTail d)
    (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
      p.message p.opening)))).map fun sig => (sig, log ++ [(p, sig)])

private theorem mem_support_targetSignLogOracle_length_le (S : WordSignatureScheme)
    (sk : List Bool) (d : Param)
    (p : Payload (Credit.Note (List Bool) (List Bool)) (List Bool))
    (log : List (Payload (Credit.Note (Nullifier d) (Context d)) (List Bool) × List Bool))
    {boundVal : ℕ}
    (hb : ∀ sig, sig ∈ (ProbComp.eval (S.sign sk (ops.targetWord (encParam d)
      (ops.embedWord (encParam d) p.message) p.opening))).support →
        sig.length ≤ boundVal)
    {r : List Bool ×
      List (Payload (Credit.Note (Nullifier d) (Context d)) (List Bool) × List Bool)}
    (hr : r ∈ (targetSignLogOracle (encMsg := encMsg) (encTail := encTail)
      (F := F) (G := G) (encodeState := encodeState) (refundEmbed := refundEmbed)
      S d sk ⟨noteMap (decNf d).decode (decCtx d).decode p.message, p.opening⟩ log).support) :
    r.1.length ≤ boundVal := by
  supp_cases hr [targetSignLogOracle] with ⟨sig, hsig, rfl⟩
  have hmsg : encProd (encMsg d) (encTail d)
      (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
        (noteMap (decNf d).decode (decCtx d).decode p.message) p.opening) =
      ops.targetWord (encParam d) (ops.embedWord (encParam d) p.message) p.opening := by
    rw [credit_target_actCom_actTag, ops.targetWord_eq, ops.embedWord_eq, (decMsg d).decode_enc]
  rw [hmsg] at hsig
  exact hb sig hsig

private theorem runWith_targetSignLogOracle_map (S : WordSignatureScheme) (d : Param)
    (sk : List Bool)
    (prog : FunctionOracleComp Unit (Token (Credit.Note (List Bool) (List Bool)) (List Bool)
      (List Bool))) :
    (ProbOracleComp.runWith
        (fun (req : Unit × List Bool)
            (log : List (Payload (Credit.Note (List Bool) (List Bool)) (List Bool) × List Bool)) =>
          let p := Conservation.notePayloadDecoder.decode req.2
          (ProbComp.eval (S.sign sk (encProd (encMsg d) (encTail d)
            (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
              (noteMap (decNf d).decode (decCtx d).decode p.message) p.opening)))).map
            fun sig => (sig, log ++ [(p, sig)]))
        prog []).map (Prod.map id (List.map fun (p, sig) =>
          (⟨noteMap (decNf d).decode (decCtx d).decode p.message, p.opening⟩, sig))) =
      ProbOracleComp.runWith
        (fun req log =>
          let p := Conservation.notePayloadDecoder.decode req.2
          targetSignLogOracle (encMsg := encMsg) (encTail := encTail)
            (F := F) (G := G) (encodeState := encodeState) (refundEmbed := refundEmbed) S d sk
            ⟨noteMap (decNf d).decode (decCtx d).decode p.message, p.opening⟩ log)
        prog [] :=
  ProbOracleComp.runWith_map_state _ _ _
    (fun req log => by
      simp only [targetSignLogOracle, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun sig => by
        simp only [Function.comp_def, List.map_append, List.map_singleton]))
    prog []

section TypedNoteForger

variable [∀ d, DecidableEq (Nullifier d)] [∀ d, DecidableEq (Context d)]
  [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]

private theorem runWith_actNoteForgerWord_eq {State : Type}
    (d : Param) [Inhabited (Nullifier d)] [Inhabited (Context d)]
    (hdefNf : (decNf d).decode [] = default) (hdefCtx : (decCtx d).decode [] = default)
    (O : Payload (Credit.Note (Nullifier d) (Context d)) (List Bool) → State →
      PMF (List Bool × State))
    (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ)
    (B : Conservation.WordExtractedAdversary) (n : ℕ) (pk : List Bool) (s₀ : State)
    (hreply : ∀ (p : Payload (Credit.Note (List Bool) (List Bool)) (List Bool)) s,
      ∀ r ∈ (O ⟨noteMap (decNf d).decode (decCtx d).decode p.message, p.opening⟩ s).support,
        r.1.length ≤ sigBound n (ops.targetWord (encParam d)
          (ops.embedWord (encParam d) p.message) p.opening).length) :
    (ProbOracleComp.runWith
        (fun req s =>
          let p := Conservation.notePayloadDecoder.decode req.2
          O ⟨noteMap (decNf d).decode (decCtx d).decode p.message, p.opening⟩ s)
        (ops.actNoteForgerWord sigBound S B n (encWordPair (pk, encParam d))) s₀).map
          (Prod.map (fun tok => ⟨⟨noteMap (decNf d).decode (decCtx d).decode tok.payload.message,
            tok.payload.opening⟩, tok.signature⟩) id) =
      ProbOracleComp.runWith O
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (toActTyped (decNf d) (decCtx d) (decMsg d) (decTail d) B n (encParam d)) pk) s₀ := by
  unfold actNoteForgerWord Conservation.noteForgerWordOf Conservation.noteForgerRunOf
    Conservation.noteForger toActTyped
  simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
    OracleComp.interpret_map, StateT.run_map, PMF.map_comp, PMF.bind_map]
  let fReq : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      _ :=
    requestMap (decNf d).decode (decCtx d).decode (Decoder.pair (decMsg d) (decTail d)).decode
  let O₁ : Unit × List Bool → State → PMF (List Bool × State) := fun req s =>
    let p := Conservation.notePayloadDecoder.decode req.2
    O ⟨noteMap (decNf d).decode (decCtx d).decode p.message, p.opening⟩ s
  have hinner := runWith_interpret_map_state_simulate O₁ O
    (ops.actNoteForgerHandlerWord sigBound S n (encWordPair (pk, encParam d)))
    (Conservation.noteForgerHandler (actCom (F d) (G d) (encodeState d))
      (actTag (refundEmbed d)) (targetScheme S (encProd (encMsg d) (encTail d)) n) pk)
    (fun req : Unit × List Bool => encSilentOption encBits <$> ProbOracleComp.query
      (fReq (Conservation.wordRequestDecoder.decode req.2))) (List.map fReq)
    (fun req acc ext => by
      unfold actNoteForgerHandlerWord Conservation.noteForgerHandler
      simp only [wordPairDecoder.decode_enc, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, fReq, ops.actAcceptRequestWord_eq S n d pk acc,
        ops.requestMap_canonRequestWord]
      split_ifs
      · simp only [O₁, Conservation.notePayloadDecoder.decode_enc, requestMap_outputPayload,
          ops.noteMap_canonRequestWord_outputPayload, ops.canonRequestWord_outputPayload_opening,
          runWith_norm, pmf_norm]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
        have hlen := hreply (ops.canonRequestWord (encParam d)
            (Conservation.wordRequestDecoder.decode req.2)).outputPayload ext r (by simpa using hr)
        simp only [ops.canonRequestWord_outputPayload_opening] at hlen
        simp only [List.take_of_length_le hlen, List.map_append, List.map_singleton,
          ops.requestMap_canonRequestWord]
      · simp only [runWith_norm, pmf_norm])
    (B n (encWordPair (pk, encParam d))) [] s₀
  rw [List.map_nil] at hinner
  rw [← hinner, PMF.bind_map, ← PMF.bind_pure_comp]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨a, acc⟩, ext⟩ hx => ?_
  have hcanon : ∀ r ∈ acc, ops.canonRequestWord (encParam d) r = r := by
    rw [ProbOracleComp.runWith_run_interpret] at hx
    supp_cases hx with ⟨⟨a', acc', ext'⟩, hx', ⟨rfl, rfl⟩, rfl⟩
    exact ProbOracleComp.runWith_invariant _
      (fun st : List _ × State => ∀ r ∈ st.1, ops.canonRequestWord (encParam d) r = r)
      (fun req ⟨acc₀, ext₀⟩ hacc _ ⟨acc₁, ext₁⟩ hstep => by
        simp only [StateT.run, actNoteForgerHandlerWord, wordPairDecoder.decode_enc] at hstep
        split_ifs at hstep
        · supp_cases hstep [runWith_norm, pmf_norm] with ⟨_, _, _, rfl, rfl⟩
          exact fun r hr => (List.mem_append.mp hr).elim (hacc r) fun h =>
            List.mem_singleton.mp h ▸ ops.canonRequestWord_idempotent d _
        · supp_cases hstep [runWith_norm, pmf_norm]
          exact hacc)
      (B n (encWordPair (pk, encParam d))) ([], s₀) (by simp) a' (acc', ext') hx'
  simp only [Function.comp_def, Prod.map, id_eq, fReq]
  refine congrArg PMF.pure (Prod.ext ?_ rfl)
  rw [← ops.findNoteForgery_map_of_canon d (Decoder.pair (decMsg d) (decTail d)).decode hcanon]
  cases Conservation.findNoteForgery acc with
  | none =>
    have hnil : (default : List Bool) = [] := rfl
    simp only [Option.map_none, Option.getD_none, noteMap, hnil, hdefNf, hdefCtx]
  | some _ => rfl

private theorem runWith_rangeBoundedAdversaryWord_eq_on {State : Type}
    (replyBound : ℕ → ℕ → ℕ) (bound : ℕ → ℕ) (A : Conservation.WordExtractedAdversary)
    (n : ℕ) (keys : List Bool) (oracle : Unit × List Bool → StateT State PMF (List Bool))
    (s : State) :
    ProbOracleComp.runWith oracle (rangeBoundedAdversaryWord replyBound bound A n keys) s =
      ProbOracleComp.runWith oracle
        (rangeAndOpenBoundedAdversaryWord replyBound bound (fun _ _ _ => true) A n keys) s := by
  dsimp only [rangeBoundedAdversaryWord, rangeAndOpenBoundedAdversaryWord, rangeBoundedAdversary]
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate,
    ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate]
  congr 1
  funext ⟨⟨⟩, raw⟩ st
  simp only [requestMap_requestInRange, requestOpenValid_true, Bool.and_true, runWith_norm]
  split_ifs
  · cases Conservation.wordRequestDecoder.decode raw <;>
      simp only [requestMap, id_eq, runWith_norm, pmf_norm, Function.comp_def] <;>
      exact congrArg (PMF.map · _) (funext fun ⟨_, _⟩ => rfl)
  · simp [runWith_norm, pmf_norm]

private theorem runWith_noteForger_rangeAndOpenBoundedAdversaryWord_eq {State : Type}
    (d : Param) [Inhabited (Nullifier d)] [Inhabited (Context d)]
    (O : Payload (Credit.Note (Nullifier d) (Context d)) (List Bool) → State →
      PMF (List Bool × State))
    (S : WordSignatureScheme) (replyBound : ℕ → ℕ → ℕ) (bound : ℕ → ℕ)
    (validOpen : ℕ → Param → List Bool → Bool)
    (validOpenWord : ℕ → List Bool → List Bool → Bool)
    (hvalidOpenEq : ∀ n d r, validOpenWord n (encParam d) r = validOpen n d r)
    (A : Conservation.WordExtractedAdversary) (n : ℕ) (pk : List Bool) (s₀ : State)
    (hreply : ∀ (req : Unit × List Bool) s,
      ∀ r ∈ (O ⟨noteMap (decNf d).decode (decCtx d).decode
          (Conservation.wordRequestDecoder.decode req.2).outputPayload.message,
        (Conservation.wordRequestDecoder.decode req.2).outputPayload.opening⟩ s).support,
        r.1.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length)) :
    ProbOracleComp.runWith O
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (toActTyped (decNf d) (decCtx d) (decMsg d) (decTail d)
            (rangeAndOpenBoundedAdversaryWord replyBound bound validOpenWord A) n (encParam d)) pk)
        s₀ =
      ProbOracleComp.runWith O
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (rangeBoundedAdversary (bound n)
            (openValidAdversary (validOpen n d)
              (toActTyped (decNf d) (decCtx d) (decMsg d) (decTail d) A n (encParam d)))) pk)
        s₀ := by
  unfold Conservation.noteForger toActTyped rangeAndOpenBoundedAdversaryWord
    rangeBoundedAdversary openValidAdversary
  simp only [ProbOracleComp.simulate_map, OracleComp.interpret_map, StateT.run_map,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
    PMF.bind_map, wordPairDecoder.decode_enc]
  refine congrArg (PMF.bind · _) ?_
  rw [ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate,
    ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate,
    ProbOracleComp.runWith_simulate]
  congr 2
  funext req ⟨acc, ext⟩
  have hvo : validOpenWord n (encParam d) = validOpen n d := funext (hvalidOpenEq n d)
  simp only [hvo, runWith_norm]
  by_cases hv : requestOpenValid (validOpen n d) (Conservation.wordRequestDecoder.decode req.2) =
      true
  · have hv' : requestOpenValid (validOpen n d)
        (requestMap (decNf d).decode (decCtx d).decode (Decoder.pair (decMsg d) (decTail d)).decode
          (Conservation.wordRequestDecoder.decode req.2)) = true := by
      rwa [requestMap_requestOpenValid]
    simp only [hv, hv', Bool.and_true, ↓reduceIte, runWith_norm, requestMap_requestInRange]
    split_ifs with hr
    · simp only [StateT.run, Conservation.noteForgerHandler, runWith_norm, pmf_norm]
      split_ifs
      · simp only [runWith_norm, pmf_norm, requestMap_outputPayload]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr' => ?_
        have hlen : (encSilentOption encBits (some r.1)).length ≤
            replyBound n ((encWordPair (pk, encParam d)).length + req.2.length) + 1 := by
          simp only [encSilentOption, encBits_apply]
          exact Nat.add_le_add_right (hreply req ext r (by simpa using hr')) 1
        simp only [List.take_of_length_le hlen]
      · simp only [runWith_norm, pmf_norm]
        rw [List.take_of_length_le (by simp [encSilentOption])]
    · simp only [runWith_norm, pmf_norm]
  · have hv0 := Bool.eq_false_iff.mpr hv
    have hv' : requestOpenValid (validOpen n d)
        (requestMap (decNf d).decode (decCtx d).decode (Decoder.pair (decMsg d) (decTail d)).decode
          (Conservation.wordRequestDecoder.decode req.2)) = false := by
      rw [requestMap_requestOpenValid]
      exact hv0
    simp only [hv0, hv', Bool.and_false, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]

section OfRunWith

variable (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ)
  (hbound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
    ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
      sig.length ≤ sigBound n msg.length)
  (n : ℕ) (d : Param) [Inhabited (Nullifier d)] [Inhabited (Context d)]
  (hdefNf : (decNf d).decode [] = default) (hdefCtx : (decCtx d).decode [] = default)
  (B : Conservation.WordExtractedAdversary)
  (B' : Conservation.ExtractedAdversary (Nullifier d) (Context d) (List Bool)
    (Message d × Tail d) (List Bool) (List Bool))
  (hrunWith : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
    ProbOracleComp.runWith
        (targetSignLogOracle (encMsg := encMsg) (encTail := encTail)
          (F := F) (G := G) (encodeState := encodeState) (refundEmbed := refundEmbed) S d sk)
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (toActTyped (decNf d) (decCtx d) (decMsg d) (decTail d) B n (encParam d)) pk) [] =
      ProbOracleComp.runWith
        (targetSignLogOracle (encMsg := encMsg) (encTail := encTail)
          (F := F) (G := G) (encodeState := encodeState) (refundEmbed := refundEmbed) S d sk)
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encProd (encMsg d) (encTail d)) n) B' pk) [])

include hbound hdefNf hdefCtx hrunWith

private theorem eval_runExtracted_actNoteForgerWord_of_runWith_eq :
    (ProbComp.eval (runExtracted (targetScheme S (encProd (encMsg d) (encTail d)) n)
      (fun note r => Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
        (noteMap (decNf d).decode (decCtx d).decode note) r)
      (WordExtractedForgerOf.toTyped Conservation.creditNoteDecoder
        ((ops.actNoteForgerWord sigBound S B).atKey (encParam d)) n))).map
        (executionMapMessage (noteMap (decNf d).decode (decCtx d).decode)) =
      ProbComp.eval (runExtracted (targetScheme S (encProd (encMsg d) (encTail d)) n)
        (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encProd (encMsg d) (encTail d)) n) B')) := by
  unfold runExtracted WordExtractedForgerOf.toTyped WordExtractedForgerOf.atKey
    ProbOracleComp.runLog ProbOracleComp.runState
  simp only [targetScheme_keyGen, targetScheme_sign, pmf_norm]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  simp only [runWith_norm, pmf_norm]
  let O := targetSignLogOracle (encMsg := encMsg) (encTail := encTail)
    (F := F) (G := G) (encodeState := encodeState) (refundEmbed := refundEmbed) S d sk
  have hcomb := ((congrArg (PMF.map (Prod.map
      (fun tok : Token (Credit.Note (List Bool) (List Bool)) (List Bool) (List Bool) =>
        (⟨⟨noteMap (decNf d).decode (decCtx d).decode tok.payload.message, tok.payload.opening⟩,
          tok.signature⟩ : Token (Credit.Note (Nullifier d) (Context d)) (List Bool) (List Bool)))
      id))
      (runWith_targetSignLogOracle_map (encMsg := encMsg) (encTail := encTail)
        (decNf := decNf) (decCtx := decCtx) (F := F) (G := G)
        (encodeState := encodeState) (refundEmbed := refundEmbed) S d sk
        (ops.actNoteForgerWord sigBound S B n (encWordPair (pk, encParam d))))).trans
    (ops.runWith_actNoteForgerWord_eq d hdefNf hdefCtx O S sigBound B n pk [] fun p log r hr =>
      ops.mem_support_targetSignLogOracle_length_le S sk d p log
        (hbound n pk sk hkeys _) hr)).trans
    (hrunWith pk sk hkeys)
  have hmap := congrArg
    (PMF.map fun a => ({ publicKey := pk, output := a.1, log := a.2 } :
      Execution (List Bool) (Credit.Note (Nullifier d) (Context d)) (List Bool) (List Bool)))
    hcomb
  rw [PMF.map_comp, PMF.map_comp] at hmap
  dsimp only [O] at hmap
  unfold targetSignLogOracle at hmap
  simpa only [← PMF.bind_pure_comp, executionMapMessage, Function.comp_def, Prod.map, id_eq] using
    hmap

private theorem eval_clawExperiment_actNoteForgerWord_of_runWith_eq :
    ProbComp.eval (clawExperiment (targetScheme S (encProd (encMsg d) (encTail d)) n)
      (UOV.structuredTarget (F d) (G d))
      ((clawReductionWord Conservation.creditNoteDecoder S sigBound
        ops.targetWord ops.embedWord (ops.actNoteForgerWord sigBound S B)).toTyped
          (decMsg d) n (encParam d))) =
      ProbComp.eval (clawExperiment (targetScheme S (encProd (encMsg d) (encTail d)) n)
        (UOV.structuredTarget (F d) (G d))
        (clawReduction (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (UOV.structuredTarget (F d) (G d)) (actEmbed (encodeState d) (refundEmbed d))
          (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
            (targetScheme S (encProd (encMsg d) (encTail d)) n) B'))) := by
  let decNote := noteMap (decNf d).decode (decCtx d).decode
  let St := targetScheme S (encProd (encMsg d) (encTail d)) n
  let J := UOV.structuredTarget (F d) (G d)
  rw [eval_clawExperiment_clawReductionWord_eq Conservation.creditNoteDecoder (decMsg d) S
    sigBound ops.targetWord ops.embedWord J
    (fun note => actEmbed (encodeState d) (refundEmbed d) (decNote note)) n (encParam d)
    (ops.embedWord_eq d) (ops.targetWord_eq d) (hbound n)]
  simp only [clawExperiment, ProbComp.eval_map]
  rw [eval_runClaw_clawReduction_eq St J
        (fun note => actEmbed (encodeState d) (refundEmbed d) (decNote note))
        (fun note r => Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (decNote note) r)
        (fun note r => credit_target_actCom_actTag (F d) (G d) (encodeState d) (refundEmbed d)
          (decNote note) r),
      eval_runClaw_clawReduction_eq St J (actEmbed (encodeState d) (refundEmbed d))
        (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
        (credit_target_actCom_actTag (F d) (G d) (encodeState d) (refundEmbed d)),
      ← ops.eval_runExtracted_actNoteForgerWord_of_runWith_eq S sigBound hbound n d hdefNf hdefCtx
        B B' hrunWith,
      PMF.map_comp, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun run => ?_)
  simp only [Function.comp_def, clawExecutionOfExtracted, executionMapMessage, List.foldl_map,
    List.map_map]
  rfl

private theorem eval_collisionExperiment_actNoteForgerWord_of_runWith_eq
    (validOpen : ℕ → Param → List Bool → Bool) :
    ProbComp.eval (collisionExperiment G validOpen
      (gCollisionFinderWord encParam S
        (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
        Conservation.creditNoteDecoder (ops.actNoteForgerWord sigBound S B)) n d) =
      (ProbComp.eval (gCollisionReduction (targetScheme S (encProd (encMsg d) (encTail d)) n)
        (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encProd (encMsg d) (encTail d)) n) B'))).map
        fun opt => opt.any fun p => isCollisionFor G validOpen n d p.1 p.2 := by
  let decNote := noteMap (decNf d).decode (decCtx d).decode
  rw [eval_collisionExperiment_gCollisionFinderWord_on_eq,
    eval_gCollisionReductionWord_eq S (encProd (encMsg d) (encTail d))
      (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
      Conservation.creditNoteDecoder
      (fun note r => Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
        (decNote note) r) n (encParam d)
      (fun note r => by
        rw [ops.embedWord_eq d note, ops.targetWord_eq d, (decMsg d).decode_enc,
          credit_target_actCom_actTag])]
  simp only [gCollisionReduction, bindingReduction, ProbComp.eval_map, PMF.map_comp]
  rw [← ops.eval_runExtracted_actNoteForgerWord_of_runWith_eq S sigBound hbound n d hdefNf hdefCtx
    B B' hrunWith, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun run => ?_)
  simp only [Function.comp_def, findBindingWitness, executionMapMessage, List.find?_map,
    Option.map_map]
  rfl

end OfRunWith

public section

/-- Exact `runExtracted` `PMF` law equality between `actNoteForgerWord` (mapped along `noteMap`)
and `Conservation.noteForger` on `targetScheme` at `(actCom, actTag)`. -/
theorem eval_runExtracted_actNoteForgerWord_eq
    (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ)
    (hbound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (B : Conservation.WordExtractedAdversary) (n : ℕ) (d : Param)
    [Inhabited (Nullifier d)] [Inhabited (Context d)]
    (hdefNf : (decNf d).decode [] = default) (hdefCtx : (decCtx d).decode [] = default) :
    (ProbComp.eval (runExtractedWord S
      (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
      Conservation.creditNoteDecoder (ops.actNoteForgerWord sigBound S B) n (encParam d))).map
        (executionMapMessage (noteMap (decNf d).decode (decCtx d).decode)) =
      ProbComp.eval (runExtracted (targetScheme S (encProd (encMsg d) (encTail d)) n)
        (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (toActTyped (decNf d) (decCtx d) (decMsg d) (decTail d) B n (encParam d)))) := by
  have hword :
      ProbComp.eval (runExtractedWord S
        (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
        Conservation.creditNoteDecoder (ops.actNoteForgerWord sigBound S B) n (encParam d)) =
      ProbComp.eval (runExtracted (targetScheme S (encProd (encMsg d) (encTail d)) n)
        (fun note r => Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (noteMap (decNf d).decode (decCtx d).decode note) r)
        (WordExtractedForgerOf.toTyped Conservation.creditNoteDecoder
          ((ops.actNoteForgerWord sigBound S B).atKey (encParam d)) n)) := by
    unfold runExtractedWord runExtracted WordExtractedForgerOf.toTyped WordExtractedForgerOf.atKey
      ProbOracleComp.runLog ProbOracleComp.runState
    simp only [targetScheme_keyGen, targetScheme_sign, pmf_norm]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun keys _ => ?_
    simp only [runWith_norm, pmf_norm]
    congr 2
    funext req acc
    simp only [ops.embedWord_eq d, ops.targetWord_eq d, (decMsg d).decode_enc,
      ← credit_target_actCom_actTag]
  rw [hword]
  exact ops.eval_runExtracted_actNoteForgerWord_of_runWith_eq S sigBound hbound n d hdefNf hdefCtx
    B _ fun _ _ _ => rfl

end

private theorem runWith_noteForger_rangeBoundedAdversaryWord_eq
    (S : WordSignatureScheme) (replyBound : ℕ → ℕ → ℕ) (bound : ℕ → ℕ)
    (hreplyBound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ (d : Param) (req : Unit × List Bool) sig,
        sig ∈ (ProbComp.eval (S.sign sk
          (ops.requestTargetWord (encParam d)
            (Conservation.wordRequestDecoder.decode req.2)))).support →
        sig.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length))
    (A : Conservation.WordExtractedAdversary) (n : ℕ) (d : Param)
    [Inhabited (Nullifier d)] [Inhabited (Context d)]
    (pk sk : List Bool) (hkeys : (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support) :
    ProbOracleComp.runWith
        (targetSignLogOracle (encMsg := encMsg) (encTail := encTail)
          (F := F) (G := G) (encodeState := encodeState) (refundEmbed := refundEmbed) S d sk)
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (toActTyped (decNf d) (decCtx d) (decMsg d) (decTail d)
            (rangeBoundedAdversaryWord replyBound bound A) n (encParam d)) pk) [] =
      ProbOracleComp.runWith
        (targetSignLogOracle (encMsg := encMsg) (encTail := encTail)
          (F := F) (G := G) (encodeState := encodeState) (refundEmbed := refundEmbed) S d sk)
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (rangeBoundedAdversary (bound n)
            (toActTyped (decNf d) (decCtx d) (decMsg d) (decTail d) A n (encParam d))) pk) [] := by
  refine Eq.trans ?_
    ((runWith_noteForger_rangeAndOpenBoundedAdversaryWord_eq (encParam := encParam) d _ S
      replyBound bound (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ => rfl) A n pk []
      fun req log _ hr =>
        ops.mem_support_targetSignLogOracle_length_le S sk d _ log (hreplyBound n pk sk hkeys d req)
          hr).trans (by rw [openValidAdversary_true]))
  unfold Conservation.noteForger toActTyped
  simp only [OracleComp.interpret_map, StateT.run_map, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, PMF.bind_map]
  refine congrArg (PMF.bind · _) ?_
  rw [ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate]
  exact congrArg (PMF.map _)
    (runWith_rangeBoundedAdversaryWord_eq_on replyBound bound A n _ _ _)

public section

/-- Under `clawExperiment`, running `clawReductionWord` on `ops.actNoteForgerWord` and
`rangeBoundedAdversaryWord` matches `ACTMQ.clawReduction` on `Conservation.noteForger` and
`ACTMQ.rangeBoundedAdversary`. -/
theorem eval_clawExperiment_actNoteForgerWord_rangeBounded_eq
    (S : WordSignatureScheme) (sigBound replyBound : ℕ → ℕ → ℕ) (bound : ℕ → ℕ)
    (hbound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (hreplyBound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ (d : Param) (req : Unit × List Bool) sig,
        sig ∈ (ProbComp.eval (S.sign sk
          (ops.requestTargetWord (encParam d)
            (Conservation.wordRequestDecoder.decode req.2)))).support →
        sig.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length))
    (A : Conservation.WordExtractedAdversary) (n : ℕ) (d : Param)
    [Inhabited (Nullifier d)] [Inhabited (Context d)]
    (hdefNf : (decNf d).decode [] = default) (hdefCtx : (decCtx d).decode [] = default) :
    ProbComp.eval (clawExperiment (targetScheme S (encProd (encMsg d) (encTail d)) n)
      (UOV.structuredTarget (F d) (G d))
      ((clawReductionWord Conservation.creditNoteDecoder S sigBound
        ops.targetWord ops.embedWord
        (ops.actNoteForgerWord sigBound S
          (rangeBoundedAdversaryWord replyBound bound A))).toTyped (decMsg d) n (encParam d))) =
      ProbComp.eval (clawExperiment (targetScheme S (encProd (encMsg d) (encTail d)) n)
        (UOV.structuredTarget (F d) (G d))
        (clawReduction (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (UOV.structuredTarget (F d) (G d)) (actEmbed (encodeState d) (refundEmbed d))
          (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
            (targetScheme S (encProd (encMsg d) (encTail d)) n)
            (rangeBoundedAdversary (bound n)
              (toActTyped (decNf d) (decCtx d) (decMsg d) (decTail d) A n (encParam d)))))) :=
  ops.eval_clawExperiment_actNoteForgerWord_of_runWith_eq S sigBound hbound n d hdefNf hdefCtx
    (rangeBoundedAdversaryWord replyBound bound A) _
    (ops.runWith_noteForger_rangeBoundedAdversaryWord_eq S replyBound bound hreplyBound A n d)

/-- Under `collisionExperiment` (`CollisionResistantFor`), running `gCollisionFinderWord` on
`ops.actNoteForgerWord` and `rangeBoundedAdversaryWord` matches `ACTMQ.gCollisionExperiment` on
`ACTMQ.gCollisionReduction` applied to `Conservation.noteForger` and `rangeBoundedAdversary`. -/
theorem eval_gCollisionExperiment_actNoteForgerWord_rangeBounded_eq
    (S : WordSignatureScheme) (sigBound replyBound : ℕ → ℕ → ℕ) (bound : ℕ → ℕ)
    (hbound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (hreplyBound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ (d : Param) (req : Unit × List Bool) sig,
        sig ∈ (ProbComp.eval (S.sign sk
          (ops.requestTargetWord (encParam d)
            (Conservation.wordRequestDecoder.decode req.2)))).support →
        sig.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length))
    (A : Conservation.WordExtractedAdversary) (n : ℕ) (d : Param)
    [Inhabited (Nullifier d)] [Inhabited (Context d)]
    (hdefNf : (decNf d).decode [] = default) (hdefCtx : (decCtx d).decode [] = default) :
    ProbComp.eval (collisionExperiment G (fun _ _ _ => true)
      (gCollisionFinderWord encParam S
        (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
        Conservation.creditNoteDecoder
        (ops.actNoteForgerWord sigBound S (rangeBoundedAdversaryWord replyBound bound A)))
      n d) =
      ProbComp.eval (gCollisionExperiment (G d)
        (gCollisionReduction (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
          (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
            (targetScheme S (encProd (encMsg d) (encTail d)) n)
            (rangeBoundedAdversary (bound n)
              (toActTyped (decNf d) (decCtx d) (decMsg d) (decTail d) A n (encParam d)))))) := by
  rw [ops.eval_collisionExperiment_actNoteForgerWord_of_runWith_eq S sigBound hbound n d hdefNf
    hdefCtx (rangeBoundedAdversaryWord replyBound bound A) _
    (ops.runWith_noteForger_rangeBoundedAdversaryWord_eq S replyBound bound hreplyBound A n d)
    (fun _ _ _ => true)]
  unfold gCollisionExperiment
  simp only [ProbComp.eval_map]
  refine congrArg (PMF.map · _) (funext fun opt => ?_)
  cases opt with
  | none => rfl
  | some p =>
    simp only [Option.any_some]
    rw [Bool.eq_iff_iff]
    simp [isCollisionFor_eq_true_iff, gCollisionAccept]

end

end TypedNoteForger

private theorem exists_sig_reply_bounds (S : WordSignatureScheme) :
    ∃ (sigBound replyBound : ℕ → ℕ → ℕ),
      ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary ∧
      ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2) encNatPair encUnary ∧
      (∀ n keys, keys ∈ (ProbComp.eval (S.keyGen n)).support →
        ∀ msg sig, sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support →
          sig.length ≤ sigBound n msg.length) ∧
      (∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
        ∀ (dParam : Param) (req : Unit × List Bool) sig,
          sig ∈ (ProbComp.eval (S.sign sk
            (ops.requestTargetWord (encParam dParam)
              (Conservation.wordRequestDecoder.decode req.2)))).support →
          sig.length ≤
            replyBound n ((encWordPair (pk, encParam dParam)).length + req.2.length)) := by
  obtain ⟨sigBound, hsigPoly, hbound⟩ := S.toSignatureScheme.exists_sign_length_bound
  simp only [WordSignatureScheme.toSignatureScheme_keyGen,
    WordSignatureScheme.toSignatureScheme_sign] at hbound
  obtain ⟨sc, sd, hsc⟩ := hsigPoly.polyBounded_length.exists_le
  obtain ⟨c, d, hc⟩ := ops.decodedRequestTargetWord_polyTime.polyBounded_length.exists_le
  let replyBound : ℕ → ℕ → ℕ := fun n L => sc * (2 * n + c * (3 * L + 3) ^ d + 3) ^ sd
  have hreplyPoly :
      ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2) encNatPair encUnary := by
    dsimp only [replyBound]
    fun_prop
  refine ⟨sigBound, replyBound, hsigPoly, hreplyPoly, hbound, ?_⟩
  intro n pk sk hkeys dParam req sig hsig
  set msg := ops.requestTargetWord (encParam dParam)
    (Conservation.wordRequestDecoder.decode req.2)
  have hsigLen : sigBound n msg.length ≤ sc * (2 * n + msg.length + 3) ^ sd := by
    have hpair : (encNatPair (n, msg.length)).length + 1 ≤ 2 * n + msg.length + 3 := by
      enc_len [encNatPair]
    simpa only [encUnary_apply, List.length_replicate] using
      (hsc (n, msg.length)).trans (Nat.mul_le_mul_left sc (Nat.pow_le_pow_left hpair sd))
  have hmsgLen : msg.length ≤
      c * (3 * ((encWordPair (pk, encParam dParam)).length + req.2.length) + 3) ^ d := by
    simpa only [encBits_apply] using (hc (encParam dParam, req.2)).trans
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by enc_len [encWordPair]) d))
  exact (hbound n (pk, sk) hkeys msg sig hsig).trans
    (hsigLen.trans (Nat.mul_le_mul_left sc (Nat.pow_le_pow_left (by omega) sd)))

end NoteForger

end WordActMQOps

/-! ### Word-level conservation games and headline theorems -/

section WordGameDefs

@[expose] public section

variable {Param : Type} (encParam : Param ↪ List Bool)
  (setup : ℕ → PMF Param) (bound : ℕ → ℕ)

/-- Domain-restricted word-level `(V4)` range-bounded extracted credit-conservation game for
VOLE-ACT-MQ: enforces both `requestInRange (bound n)` and `requestOpenValid (validOpen n d)` on
every adversary request so commitment openings stay in the valid domain of `G d` (supporting
fixed-width or canonical finite-field openings via `CollisionResistantForOn`). -/
noncomputable def actMQConservationWordGameOn (validOpen : ℕ → Param → List Bool → Bool)
    {Nullifier Context Message Tail : Param → Type}
    [∀ d, DecidableEq (Nullifier d)] [∀ d, DecidableEq (Context d)]
    [∀ d, AddCommGroup (Message d)]
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    {encNf : ∀ d, Nullifier d ↪ List Bool} (decNf : ∀ d, Decoder (encNf d))
    {encCtx : ∀ d, Context d ↪ List Bool} (decCtx : ∀ d, Decoder (encCtx d))
    {encMsg : ∀ d, Message d ↪ List Bool} (decMsg : ∀ d, Decoder (encMsg d))
    {encTail : ∀ d, Tail d ↪ List Bool} (decTail : ∀ d, Decoder (encTail d))
    (F : ∀ d, List Bool → Message d) (G : ∀ d, List Bool → Tail d)
    (encodeState : ∀ d, Nullifier d → Context d → ℕ → Message d)
    (refundEmbed : ∀ d, ℕ → Message d)
    (S : WordSignatureScheme) (A : Conservation.WordExtractedAdversary) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d =>
    actMQConservationExperiment (bound n)
      (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
      (targetScheme S (encProd (encMsg d) (encTail d)) n)
      (openValidAdversary (validOpen n d)
        (toActTyped (decNf d) (decCtx d) (decMsg d) (decTail d) A n (encParam d)))

/-- Word-level `(V4)` range-bounded extracted credit-conservation game for VOLE-ACT-MQ over
parameter setup `setup`, range bound `bound`, typed nullifier/context/message/tail domains with
total decoders `(decNf, decCtx, decMsg, decTail)`, domain maps `(F, G, encodeState, refundEmbed)`,
and word signature scheme `S` (unrestricted raw `List Bool` opening domain; see
`actMQConservationWordGameOn` for opening-domain-guarded conservation). -/
noncomputable def actMQConservationWordGame
    {Nullifier Context Message Tail : Param → Type}
    [∀ d, DecidableEq (Nullifier d)] [∀ d, DecidableEq (Context d)]
    [∀ d, AddCommGroup (Message d)]
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    {encNf : ∀ d, Nullifier d ↪ List Bool} (decNf : ∀ d, Decoder (encNf d))
    {encCtx : ∀ d, Context d ↪ List Bool} (decCtx : ∀ d, Decoder (encCtx d))
    {encMsg : ∀ d, Message d ↪ List Bool} (decMsg : ∀ d, Decoder (encMsg d))
    {encTail : ∀ d, Tail d ↪ List Bool} (decTail : ∀ d, Decoder (encTail d))
    (F : ∀ d, List Bool → Message d) (G : ∀ d, List Bool → Tail d)
    (encodeState : ∀ d, Nullifier d → Context d → ℕ → Message d)
    (refundEmbed : ∀ d, ℕ → Message d)
    (S : WordSignatureScheme) (A : Conservation.WordExtractedAdversary) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d =>
    actMQConservationExperiment (bound n)
      (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
      (targetScheme S (encProd (encMsg d) (encTail d)) n)
      (toActTyped (decNf d) (decCtx d) (decMsg d) (decTail d) A n (encParam d))

end

end WordGameDefs

section WordGameBounds

public section

variable {Param : Type} {encParam : Param ↪ List Bool}
  (setup : ℕ → PMF Param) (bound : ℕ → ℕ)
  {Nullifier Context Message Tail : Param → Type}
  [∀ d, DecidableEq (Nullifier d)] [∀ d, DecidableEq (Context d)]
  [∀ d, AddCommGroup (Message d)]
  [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
  {encNf : ∀ d, Nullifier d ↪ List Bool} {decNf : ∀ d, Decoder (encNf d)}
  {encCtx : ∀ d, Context d ↪ List Bool} {decCtx : ∀ d, Decoder (encCtx d)}
  {encMsg : ∀ d, Message d ↪ List Bool} {decMsg : ∀ d, Decoder (encMsg d)}
  {encTail : ∀ d, Tail d ↪ List Bool} {decTail : ∀ d, Decoder (encTail d)}
  {F : ∀ d, List Bool → Message d} {G : ∀ d, List Bool → Tail d}
  {encodeState : ∀ d, Nullifier d → Context d → ℕ → Message d}
  {refundEmbed : ∀ d, ℕ → Message d}
  (ops : WordActMQOps encParam decNf decCtx decMsg decTail F G encodeState refundEmbed)
  (hembed : ∀ n d, d ∈ (setup n).support →
    Set.InjOn (actEmbed (encodeState d) (refundEmbed d))
      {note : Credit.Note (Nullifier d) (Context d) | NoteInRange (bound n) note})
  (S : WordSignatureScheme) (sigBound replyBound : ℕ → ℕ → ℕ)
  (hreplyOut : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
    ∀ (d : Param) (req : Unit × List Bool) sig,
      sig ∈ (ProbComp.eval (S.sign sk
        (ops.requestTargetWord (encParam d)
          (Conservation.wordRequestDecoder.decode req.2)))).support →
      sig.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length))
  (hbound : ∀ n keys, keys ∈ (ProbComp.eval (S.keyGen n)).support →
    ∀ msg sig, sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support →
      sig.length ≤ sigBound n msg.length)
  (A : Conservation.WordExtractedAdversary) (n : ℕ)

include hembed hreplyOut hbound

/-- Concrete single-parameter advantage reduction from `actMQConservationWordGameOn` to
`clawWordGame` and domain-restricted `collisionGameFor setup G validOpen`. -/
theorem WordActMQOps.actMQConservationWordGameOn_succProbability_le
    (validOpen : ℕ → Param → List Bool → Bool)
    (validOpenWord : ℕ → List Bool → List Bool → Bool)
    (hvalidOpenEq : ∀ n d r, validOpenWord n (encParam d) r = validOpen n d r) :
    Game.succProbability
        (actMQConservationWordGameOn encParam setup bound validOpen decNf decCtx decMsg decTail
          F G encodeState refundEmbed S A n) ≤
      Game.succProbability
          (clawWordGame encParam setup S Message Tail encMsg decMsg encTail
            (fun d => UOV.structuredTarget (F d) (G d))
            (clawReductionWord Conservation.creditNoteDecoder S sigBound ops.targetWord
              ops.embedWord (ops.actNoteForgerWord sigBound S
                (rangeAndOpenBoundedAdversaryWord replyBound bound validOpenWord A)))
            n) +
        Game.succProbability
          (collisionGameFor setup G validOpen
            (gCollisionFinderWord encParam S
              (fun _ paramWord note r =>
                ops.targetWord paramWord (ops.embedWord paramWord note) r)
              Conservation.creditNoteDecoder
              (ops.actNoteForgerWord sigBound S
                (rangeAndOpenBoundedAdversaryWord replyBound bound validOpenWord A)))
            n) := by
  simp only [actMQConservationWordGameOn, clawWordGame, collisionGameFor, Game.withSetup]
  refine Game.succProbability_bind_le_add_on_support (setup n) fun d hd => ?_
  let _ : Inhabited (Nullifier d) := ⟨(decNf d).decode []⟩
  let _ : Inhabited (Context d) := ⟨(decCtx d).decode []⟩
  have hsplit := actMQConservationOn_succProbability_le F G encodeState refundEmbed validOpen n d
    (bound n) (hembed n d hd) (targetScheme S (encProd (encMsg d) (encTail d)) n)
    (targetScheme_correct S _ n)
    (toActTyped (decNf d) (decCtx d) (decMsg d) (decTail d) A n (encParam d))
  have hrun := fun pk sk (hkeys : (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support) =>
    runWith_noteForger_rangeAndOpenBoundedAdversaryWord_eq (encParam := encParam) (decNf := decNf)
      (decCtx := decCtx) (decMsg := decMsg) (decTail := decTail) (F := F) (G := G)
      (encodeState := encodeState) (refundEmbed := refundEmbed) d
      (targetSignLogOracle (encMsg := encMsg) (encTail := encTail) (F := F) (G := G)
        (encodeState := encodeState) (refundEmbed := refundEmbed) S d sk)
      S replyBound bound validOpen validOpenWord hvalidOpenEq A n pk [] fun req log _ hr =>
        ops.mem_support_targetSignLogOracle_length_le S sk d _ log
          (hreplyOut n pk sk hkeys d req) hr
  simp only [Experiment.succProbability] at hsplit
  rw [← ops.eval_clawExperiment_actNoteForgerWord_of_runWith_eq S sigBound
      (fun m pk sk hkeys => hbound m (pk, sk) hkeys) n d rfl rfl _ _ hrun,
    ← ops.eval_collisionExperiment_actNoteForgerWord_of_runWith_eq S sigBound
      (fun m pk sk hkeys => hbound m (pk, sk) hkeys) n d rfl rfl _ _ hrun validOpen] at hsplit
  exact hsplit

/-- Concrete single-parameter advantage reduction from `actMQConservationWordGame` to
`clawWordGame` and `collisionGameFor`. -/
theorem WordActMQOps.actMQConservationWordGame_succProbability_le :
    Game.succProbability
        (actMQConservationWordGame encParam setup bound decNf decCtx decMsg decTail F G encodeState
          refundEmbed S A n) ≤
      Game.succProbability
          (clawWordGame encParam setup S Message Tail encMsg decMsg encTail
            (fun d => UOV.structuredTarget (F d) (G d))
            (clawReductionWord Conservation.creditNoteDecoder S sigBound ops.targetWord
              ops.embedWord (ops.actNoteForgerWord sigBound S
                (rangeBoundedAdversaryWord replyBound bound A)))
            n) +
        Game.succProbability
          (collisionGameFor setup G (fun _ _ _ => true)
            (gCollisionFinderWord encParam S
              (fun _ paramWord note r =>
                ops.targetWord paramWord (ops.embedWord paramWord note) r)
              Conservation.creditNoteDecoder
              (ops.actNoteForgerWord sigBound S
                (rangeBoundedAdversaryWord replyBound bound A)))
            n) := by
  simp only [actMQConservationWordGame, clawWordGame, collisionGameFor, Game.withSetup]
  refine Game.succProbability_bind_le_add_on_support (setup n) fun d hd => ?_
  let _ : Inhabited (Nullifier d) := ⟨(decNf d).decode []⟩
  let _ : Inhabited (Context d) := ⟨(decCtx d).decode []⟩
  have hsplit :=
    actMQConservation_succProbability_le (bound n) (F d) (G d) (encodeState d) (refundEmbed d)
      (hembed n d hd) (targetScheme S (encProd (encMsg d) (encTail d)) n)
      (toActTyped (decNf d) (decCtx d) (decMsg d) (decTail d) A n (encParam d))
  rw [invalidReplyExperiment_eq_zero_of_correct (targetScheme_correct S _ n) _ _,
    add_zero] at hsplit
  simp only [Experiment.succProbability] at hsplit
  rw [← ops.eval_clawExperiment_actNoteForgerWord_rangeBounded_eq S sigBound replyBound bound
    (fun m pk sk hkeys => hbound m (pk, sk) hkeys) hreplyOut A n d rfl rfl,
    ← ops.eval_gCollisionExperiment_actNoteForgerWord_rangeBounded_eq S sigBound replyBound
      bound (fun m pk sk hkeys => hbound m (pk, sk) hkeys) hreplyOut A n d rfl rfl] at hsplit
  exact hsplit

end

end WordGameBounds

section NegligibleBounds

public section

variable {Param : Type} {encParam : Param ↪ List Bool}
  (hencParam : ComputableInPolyTime encParam encParam encBits)
  (setup : ℕ → PMF Param) (bound : ℕ → ℕ)
  (hboundPoly : ComputableInPolyTime bound encUnary encNat)
  {Nullifier Context Message Tail : Param → Type}
  [∀ d, DecidableEq (Nullifier d)] [∀ d, DecidableEq (Context d)]
  [∀ d, AddCommGroup (Message d)]
  [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
  {encNf : ∀ d, Nullifier d ↪ List Bool} (decNf : ∀ d, Decoder (encNf d))
  {encCtx : ∀ d, Context d ↪ List Bool} (decCtx : ∀ d, Decoder (encCtx d))
  {encMsg : ∀ d, Message d ↪ List Bool} (decMsg : ∀ d, Decoder (encMsg d))
  {encTail : ∀ d, Tail d ↪ List Bool} (decTail : ∀ d, Decoder (encTail d))
  (F : ∀ d, List Bool → Message d) (G : ∀ d, List Bool → Tail d)
  (encodeState : ∀ d, Nullifier d → Context d → ℕ → Message d)
  (refundEmbed : ∀ d, ℕ → Message d)
  (ops : WordActMQOps encParam decNf decCtx decMsg decTail F G encodeState refundEmbed)
  (hembed : ∀ n d, d ∈ (setup n).support →
    Set.InjOn (actEmbed (encodeState d) (refundEmbed d))
      {note : Credit.Note (Nullifier d) (Context d) | NoteInRange (bound n) note})
  (S : WordSignatureScheme)

include hencParam hboundPoly ops hembed

/-- Domain-restricted asymptotic credit conservation for VOLE-ACT-MQ in the extracted model:
assuming `WordStructuredClawUnforgeable` on `UOV.structuredTarget F G`, domain-restricted
`CollisionResistantForOn encParam setup G validOpen`, polynomial-time opening-validity checker
`validOpenWord`, efficient `encParam`, binary-encoded range bound `bound`, efficient domain ops
`ops`, and `(V4)`-range injectivity `hembed`, every oracle-PPT adversary `A` has negligible
winning probability in `actMQConservationWordGameOn`. Unlike the unrestricted-opening theorem
`negligible_actMQConservationWordGame_of_wordStructuredClawUnforgeable`, this theorem applies
non-vacuously to fixed-width or canonical finite-field maps `G` where arbitrary-length raw
`List Bool` openings trivially collide via truncation or zero-padding. -/
theorem negligible_actMQConservationWordGameOn_of_wordStructuredClawUnforgeable
    (hClaw : WordStructuredClawUnforgeable encParam setup S Message Tail encMsg decMsg encTail
      (fun d => UOV.structuredTarget (F d) (G d)))
    (validOpen : ℕ → Param → List Bool → Bool)
    (validOpenWord : ℕ → List Bool → List Bool → Bool)
    (hvalidOpenPoly : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validOpenWord p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) encBool)
    (hvalidOpenEq : ∀ n d r, validOpenWord n (encParam d) r = validOpen n d r)
    (hG : CollisionResistantForOn encParam setup G validOpen)
    (A : Conservation.WordExtractedAdversary) (hA : IsOraclePPT encBits A) :
    Negligible
      (fun n => Game.succProbability
        (actMQConservationWordGameOn encParam setup bound validOpen decNf decCtx decMsg decTail
          F G encodeState refundEmbed S A n)) := by
  obtain ⟨sigBound, replyBound, hsigPoly, hreplyPoly, hbound, hreplyOut⟩ :=
    ops.exists_sig_reply_bounds S
  have hForgePPT : IsOraclePPT Conservation.encNoteToken
      (ops.actNoteForgerWord sigBound S
        (rangeAndOpenBoundedAdversaryWord replyBound bound validOpenWord A)) :=
    (ops.isOraclePPTOn_actNoteForgerWord hsigPoly S
      (isOraclePPT_rangeAndOpenBoundedAdversaryWord hreplyPoly hboundPoly hvalidOpenPoly hA)
      ).isOraclePPT
  have hClawNeg := Game.Indistinguishable.negligible_succProbability hClaw _
    (isOraclePPT_clawReductionWord Conservation.creditNoteDecoder S hsigPoly
      ops.targetWord_polyTime ops.embedWord_polyTime hForgePPT)
  have hColNeg := hG.negligible
    (gCollisionFinderWord encParam S
      (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
      Conservation.creditNoteDecoder
      (ops.actNoteForgerWord sigBound S
        (rangeAndOpenBoundedAdversaryWord replyBound bound validOpenWord A)))
    (isPPTOn_gCollisionFinderWord hencParam S
      (targetWord := fun _ paramWord note r =>
        ops.targetWord paramWord (ops.embedWord paramWord note) r)
      ops.noteTargetWord_polyTime Conservation.creditNoteDecoder hForgePPT)
  negligible using fun n =>
    ops.actMQConservationWordGameOn_succProbability_le setup bound hembed S sigBound replyBound
      hreplyOut hbound A n validOpen validOpenWord hvalidOpenEq

/-- Legacy unrestricted-opening asymptotic credit conservation for VOLE-ACT-MQ in the extracted
model (`#7068`): assumes unrestricted `CollisionResistantFor` on arbitrary raw `List Bool`
openings (which fails for fixed-width, truncated, or zero-padded finite-field maps `G`; prefer
`negligible_actMQConservationWordGameOn_of_wordStructuredClawUnforgeable` with
`CollisionResistantForOn` for realistic finite-field openings). Because
`WordStructuredClawUnforgeable` fails when zero-opening rescaling applies, this bound is
informative only for `(F, G, S)` instantiations where zero-opening rescaling is blocked. -/
theorem negligible_actMQConservationWordGame_of_wordStructuredClawUnforgeable
    (hClaw : WordStructuredClawUnforgeable encParam setup S Message Tail encMsg decMsg encTail
      (fun d => UOV.structuredTarget (F d) (G d)))
    (hG : CollisionResistantFor encParam setup G)
    (A : Conservation.WordExtractedAdversary) (hA : IsOraclePPT encBits A) :
    Negligible
      (fun n => Game.succProbability
        (actMQConservationWordGame encParam setup bound decNf decCtx decMsg decTail F G encodeState
          refundEmbed S A n)) := by
  have heq : ∀ n,
      actMQConservationWordGame encParam setup bound decNf decCtx decMsg decTail F G encodeState
          refundEmbed S A n =
        actMQConservationWordGameOn encParam setup bound (fun _ _ _ => true) decNf decCtx decMsg
          decTail F G encodeState refundEmbed S A n := fun n => by
    simp only [actMQConservationWordGame, actMQConservationWordGameOn, openValidAdversary_true]
  simpa only [heq] using
    negligible_actMQConservationWordGameOn_of_wordStructuredClawUnforgeable hencParam setup bound
      hboundPoly decNf decCtx decMsg decTail F G encodeState refundEmbed ops hembed S hClaw
      (fun _ _ _ => true) (fun _ _ _ => true) (ComputableInPolyTime.const true)
      (fun _ _ _ => rfl) hG A hA

end

end NegligibleBounds

/-! ### Regression witnesses for domain-restricted `actMQConservationWordGameOn` -/

private structure Bit2 where
  fst : Bool
  snd : Bool
  deriving DecidableEq

private instance : Zero Bit2 := ⟨⟨false, false⟩⟩
private instance : Add Bit2 := ⟨fun a b => ⟨xor a.fst b.fst, xor a.snd b.snd⟩⟩
private instance : Neg Bit2 := ⟨id⟩

private instance : AddCommGroup Bit2 where
  add_assoc := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ =>
    congrArg₂ Bit2.mk (Bool.xor_assoc a1 b1 c1) (Bool.xor_assoc a2 b2 c2)
  zero_add := fun ⟨a1, a2⟩ => congrArg₂ Bit2.mk (Bool.false_xor a1) (Bool.false_xor a2)
  add_zero := fun ⟨a1, a2⟩ => congrArg₂ Bit2.mk (Bool.xor_false a1) (Bool.xor_false a2)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := fun ⟨a1, a2⟩ => congrArg₂ Bit2.mk (Bool.xor_self a1) (Bool.xor_self a2)
  add_comm := fun ⟨a1, a2⟩ ⟨b1, b2⟩ =>
    congrArg₂ Bit2.mk (Bool.xor_comm a1 b1) (Bool.xor_comm a2 b2)

private def bit2Equiv : Bit2 ≃ Bool × Bool :=
  ⟨fun b => (b.fst, b.snd), fun p => ⟨p.1, p.2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

private abbrev bit2EncW : Bit2 ↪ List Bool :=
  bit2Equiv.toEmbedding.trans (encProd encBool encBool)

private def bit2DecW : Decoder bit2EncW :=
  (Decoder.pair Decoder.bool Decoder.bool).mapEquiv bit2Equiv

private def fixedWidthG (_ : Unit) (r : List Bool) : Bit2 := ⟨r.getD 0 false, r.getD 1 false⟩
private def validLen2 (_ : ℕ) (_ : Unit) (r : List Bool) : Bool := decide (r.length = 2)
private def validLen2Word (_ : ℕ) (_ r : List Bool) : Bool := decide (r.length = 2)

private def bit2WordOps :
    WordActMQOps encUnit (fun _ => Decoder.unit) (fun _ => Decoder.unit) (fun _ => bit2DecW)
      (fun _ => bit2DecW) (fun _ _ => (0 : Bit2)) fixedWidthG
      (fun _ _ _ t => ⟨decide (t % 2 = 1), false⟩)
      (fun _ x => ⟨false, decide (x % 2 = 1)⟩) where
  canonNullifierWord _ _ := []
  canonContextWord _ _ := []
  canonMsgWord _ w := encProd encBool encBool ((Decoder.pair Decoder.bool Decoder.bool).decode w)
  canonTailWord _ w := encProd encBool encBool ((Decoder.pair Decoder.bool Decoder.bool).decode w)
  addMsgWord _ w₁ w₂ :=
    let a := (Decoder.pair Decoder.bool Decoder.bool).decode w₁
    let b := (Decoder.pair Decoder.bool Decoder.bool).decode w₂
    encProd encBool encBool (xor a.1 b.1, xor a.2 b.2)
  fWord _ _ := encProd encBool encBool (false, false)
  gWord _ r := encProd encBool encBool (r.getD 0 false, r.getD 1 false)
  encodeStateWord _ _ _ t := encProd encBool encBool (decide (t % 2 = 1), false)
  refundEmbedWord _ x := encProd encBool encBool (false, decide (x % 2 = 1))
  canonNullifierWord_polyTime := by realize_ppt
  canonContextWord_polyTime := by realize_ppt
  canonMsgWord_polyTime := by realize_ppt
  canonTailWord_polyTime := by realize_ppt
  addMsgWord_polyTime := by realize_ppt
  fWord_polyTime := by realize_ppt
  gWord_polyTime := by realize_ppt
  encodeStateWord_polyTime := by realize_ppt
  refundEmbedWord_polyTime := by realize_ppt
  canonNullifierWord_eq _ _ := rfl
  canonContextWord_eq _ _ := rfl
  canonMsgWord_eq _ _ := rfl
  canonTailWord_eq _ _ := rfl
  addMsgWord_eq _ _ _ := rfl
  fWord_eq _ _ := rfl
  gWord_eq _ _ := rfl
  encodeStateWord_eq _ _ _ _ := rfl
  refundEmbedWord_eq _ _ := rfl

private noncomputable abbrev bit2Game (S : WordSignatureScheme)
    (A : Conservation.WordExtractedAdversary) (n : ℕ) : Game :=
  actMQConservationWordGameOn encUnit (fun _ => PMF.pure ()) (fun _ => 2) validLen2
    (fun _ => Decoder.unit) (fun _ => Decoder.unit) (fun _ => bit2DecW) (fun _ => bit2DecW)
    (fun _ _ => (0 : Bit2)) fixedWidthG
    (fun _ _ _ t => ⟨decide (t % 2 = 1), false⟩) (fun _ x => ⟨false, decide (x % 2 = 1)⟩) S A n

private theorem fixedWidthG_collisionResistantForOn :
    CollisionResistantForOn encUnit (fun _ => PMF.pure ()) fixedWidthG validLen2 := by
  refine CollisionResistantForOn.of_negligible fun F _ => negligible_zero.congr fun n => ?_
  have hpure : collisionGameFor (fun _ => PMF.pure ()) fixedWidthG validLen2 F n =
      PMF.pure false := by
    simp only [collisionGameFor, Game.withSetup, collisionExperiment, PMF.pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨r₁, r₂⟩ _ =>
      congrArg PMF.pure ?_).trans (PMF.bind_const _ _)
    rw [Bool.eq_false_iff]
    intro hcol
    obtain ⟨h1, h2, hne, hG⟩ := isCollisionFor_eq_true_iff.mp hcol
    simp only [validLen2, decide_eq_true_eq] at h1 h2
    rcases List.length_eq_two.mp h1 with ⟨_, _, rfl⟩
    rcases List.length_eq_two.mp h2 with ⟨_, _, rfl⟩
    simp only [fixedWidthG, Bit2.mk.injEq, List.getD_cons_zero, List.getD_cons_succ] at hG
    exact hne (by rw [hG.1, hG.2])
  simp [Game.succProbability, hpure]

private def echoWordSig : WordSignatureScheme where
  keyGen _ := pure ([], [])
  sign _ msg := pure msg
  verify _ msg sig := decide (msg = sig)
  keyGen_ppt := by realize_ppt
  sign_ppt := by realize_ppt
  verify_polyTime := by realize_ppt
  verify_sign _ _ _ _ _ _ hsig := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    subst hsig
    simp

-- Negative witness: fixed-width `fixedWidthG` violates unrestricted `CollisionResistantFor` with
-- probability `1` via the zero-padded colliding pair `([], [false])`.
private example : ¬ CollisionResistantFor encUnit (fun _ => PMF.pure ()) fixedWidthG := by
  intro hCR
  let F : CollisionFinderFor Unit := fun _ _ => pure ([], [false])
  have hF : IsPPTOn (encProd encUnary encUnit) (encProd encBits encBits) (fun p => F p.1 p.2) := by
    realize_ppt [F]
  have hneg1 : Negligible fun _ => (1 : ℝ≥0) := (hCR.negligible F hF).congr fun n => by
    simp [collisionGameFor, Game.withSetup, collisionExperiment, Game.succProbability, F,
      isCollisionFor, fixedWidthG]
  have h0 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 0) := by
    simpa using hneg1 0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

-- Positive witness: `negligible_actMQConservationWordGameOn_of_wordStructuredClawUnforgeable`
-- instantiates cleanly on fixed-width `fixedWidthG` with `validLen2` and finite group `Bit2`.
private example (S : WordSignatureScheme)
    (hClaw : WordStructuredClawUnforgeable encUnit (fun _ => PMF.pure ()) S
      (fun _ => Bit2) (fun _ => Bit2) (fun _ => bit2EncW) (fun _ => bit2DecW) (fun _ => bit2EncW)
      (fun d => UOV.structuredTarget (fun _ => (0 : Bit2)) (fixedWidthG d)))
    (A : Conservation.WordExtractedAdversary) (hA : IsOraclePPT encBits A) :
    Negligible (fun n => Game.succProbability (bit2Game S A n)) := by
  have hbit2_add : ∀ a b : Bit2, a + b = ⟨xor a.fst b.fst, xor a.snd b.snd⟩ := fun _ _ => rfl
  have hembed : ∀ (n : ℕ) (d : Unit), d ∈ (PMF.pure ()).support →
      Set.InjOn (actEmbed (fun (_ : Unit) (_ : Unit) t => (⟨decide (t % 2 = 1), false⟩ : Bit2))
        (fun x => ⟨false, decide (x % 2 = 1)⟩))
        {note : Credit.Note Unit Unit | NoteInRange 2 note} := by
    intro _ _ _ ⟨_, _, c₁, r₁⟩ ⟨hc₁, hr₁⟩ ⟨_, _, c₂, r₂⟩ ⟨hc₂, hr₂⟩ heq
    dsimp only [NoteInRange] at hc₁ hr₁ hc₂ hr₂
    have h1 : decide (c₁ % 2 = 1) = decide (c₂ % 2 = 1) := by
      simpa [actEmbed, hbit2_add] using congrArg Bit2.fst heq
    have h2 : decide (r₁ % 2 = 1) = decide (r₂ % 2 = 1) := by
      simpa [actEmbed, hbit2_add] using congrArg Bit2.snd heq
    rw [decide_eq_decide] at h1 h2
    exact congrArg₂ (Credit.Note.mk () ()) (by omega) (by omega)
  exact negligible_actMQConservationWordGameOn_of_wordStructuredClawUnforgeable
    (ComputableInPolyTime.const []) (fun _ => PMF.pure ()) (fun _ => 2)
    (ComputableInPolyTime.const 2) (fun _ => Decoder.unit) (fun _ => Decoder.unit)
    (fun _ => bit2DecW) (fun _ => bit2DecW) (fun _ _ => (0 : Bit2)) fixedWidthG
    (fun _ _ _ t => ⟨decide (t % 2 = 1), false⟩) (fun _ x => ⟨false, decide (x % 2 = 1)⟩)
    bit2WordOps hembed S hClaw validLen2 validLen2Word (by realize_ppt [validLen2Word])
    (fun _ _ _ => rfl) fixedWidthG_collisionResistantForOn A hA

-- Guard-rejection (`prob = 0` on invalid opening `[]`) and negative (`prob = 1` on valid length-2
-- openings against `echoWordSig`) witnesses for `actMQConservationWordGameOn`.
private example (n : ℕ) :
    let badSig : List Bool := encProd bit2EncW bit2EncW (⟨true, false⟩, ⟨false, false⟩)
    let badSpend : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) :=
      .spend ⟨[], [], 1, 0, encProd bit2EncW bit2EncW (⟨false, false⟩, ⟨false, false⟩),
        1, [], 0, badSig, [], 0, []⟩
    let goodSpend : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) :=
      .spend ⟨[], [], 1, 0, encProd bit2EncW bit2EncW (⟨false, false⟩, ⟨false, true⟩),
        1, [false, false], 0, badSig, [], 0, [false, true]⟩
    let mkAdv (req : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool)) : Conservation.WordExtractedAdversary := fun _ _ => do
      let _ ← ProbOracleComp.query ((), Conservation.encWordRequest req)
      return []
    Game.succProbability (bit2Game echoWordSig (mkAdv badSpend) n) = 0 ∧
    Game.succProbability
      (actMQConservationWordGameOn encUnit (fun _ => PMF.pure ()) (fun _ => 2) validLen2
        (fun _ => Decoder.unit) (fun _ => Decoder.unit) (fun _ => bit2DecW) (fun _ => bit2DecW)
        (fun _ _ => (0 : Bit2)) fixedWidthG (fun _ _ _ t => ⟨decide (t % 2 = 1), false⟩)
        (fun _ x => ⟨false, decide (x % 2 = 1)⟩) echoWordSig (mkAdv goodSpend) n) = 1 := by
  intro badSig badSpend goodSpend mkAdv
  have hbad : bit2Game echoWordSig (mkAdv badSpend) n = PMF.pure false := by
    unfold bit2Game actMQConservationWordGameOn Game.withSetup actMQConservationExperiment
      Conservation.extractedConservationExperiment Conservation.runExtractedConservation
      rangeBoundedAdversary openValidAdversary toActTyped mkAdv
    simp only [ProbOracleComp.runLogWith, ProbOracleComp.eval_runState, runWith_norm, pmf_norm,
      Prod.map, id_eq, echoWordSig, targetScheme, Conservation.wordRequestDecoder.decode_enc,
      requestMap, requestOpenValid, validLen2, badSpend, List.length_nil, OfNat.zero_ne_ofNat,
      decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Conservation.extractedConservationAccept, Conservation.spentDebit, Conservation.spendsIn,
      Conservation.spends, List.map_nil, List.filterMap_nil, List.filter_nil, List.sum_nil,
      Nat.not_lt_zero]
  have hgood : bit2Game echoWordSig (mkAdv goodSpend) n = PMF.pure true := by
    let reqT := requestMap Decoder.unit.decode Decoder.unit.decode
      (Decoder.pair bit2DecW bit2DecW).decode goodSpend
    have hacc : Conservation.acceptRequest
        (actCom (fun _ => (0 : Bit2)) (fixedWidthG ()) (fun _ _ t => ⟨decide (t % 2 = 1), false⟩))
        (actTag (fun x => ⟨false, decide (x % 2 = 1)⟩))
        (targetScheme echoWordSig (encProd bit2EncW bit2EncW) n) [] [] reqT = true := by
      simp only [reqT, requestMap, goodSpend, badSig, (Decoder.pair bit2DecW bit2DecW).decode_enc,
        Conservation.acceptRequest, Conservation.acceptLocal, Conservation.hasSpentNullifier,
        targetScheme_verify, echoWordSig]
      decide
    have hopen : requestOpenValid (validLen2 n ()) reqT = true := by
      simp only [reqT, requestMap, goodSpend, requestOpenValid, validLen2]
      decide
    have hrange : requestInRange 2 reqT = true := by
      simp only [reqT, requestMap, goodSpend, requestInRange]
      decide
    dsimp only [reqT] at hacc hopen hrange
    have hkg : echoWordSig.keyGen n = pure ([], []) := rfl
    have hsg : ∀ sk msg, echoWordSig.sign sk msg = pure msg := fun _ _ => rfl
    unfold bit2Game actMQConservationWordGameOn Game.withSetup actMQConservationExperiment
      Conservation.extractedConservationExperiment Conservation.runExtractedConservation
      rangeBoundedAdversary openValidAdversary toActTyped mkAdv
    simp only [ProbOracleComp.runLogWith, ProbOracleComp.eval_runState, ProbOracleComp.logOracle,
      runWith_norm, pmf_norm, Prod.map, id_eq, Conservation.wordRequestDecoder.decode_enc,
      targetScheme_keyGen, hkg, hopen, hrange, ↓reduceIte, Conservation.extractedIssuerOracle,
      List.map_nil, hacc, targetScheme_sign, hsg, map_pure, List.nil_append]
    simp only [Conservation.extractedConservationAccept, Conservation.issuedAmount,
      Conservation.issuesIn, Conservation.grantedRefund, Conservation.spentDebit,
      Conservation.spendsIn, Conservation.spends, requestMap, goodSpend, List.map_cons,
      List.map_nil, List.filterMap_cons, List.filterMap_nil, List.filter_cons, List.filter_nil,
      ↓reduceIte, List.sum_cons, List.sum_nil, Nat.add_zero, decide_true, Nat.zero_lt_one]
  simp [Game.succProbability, hbad, hgood]

end Cslib.Crypto.AnonymousToken.ACTMQ
