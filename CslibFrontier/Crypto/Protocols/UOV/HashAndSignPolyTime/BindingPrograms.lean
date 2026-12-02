/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.ConservationForger
public import CslibFrontier.Foundations.Control.Monad.Memoize
-- Reads unexposed target-sampling and binding-reduction bodies (`lookupOrSampleTarget`,
-- `detCommitmentBindingReduction`, `saltedCommitmentBindingReduction`, `romFindBindingCollision`)
-- from the unmodified typed `HashAndSign.lean` module.
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSign
-- Reads internal `Basic.lean` bounded-word, cache-splitting, and length-bound helpers.
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Basic
-- Reads private `ConservationForger.lean` `WordIssueReq` alias and local polytime bridges
-- (`computableInPolyTime_reqToSpendDefault`, `computableInPolyTime_wordIssueReq`,
-- `computableInPolyTime_wordSpendReq`, `computableInPolyTime_com_prod`,
-- `computableInPolyTime_wordTag_app`, `computableInPolyTime_hasSpentNullifier_app`,
-- `computableInPolyTime_decide_eq_nat`).
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.ConservationForger
import CslibFrontier.Computability.Probabilistic.Oracle.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Languages.Probabilistic.Memoize
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PPT

/-!
# Verify predicates, tag parsers, and commitment-binding word reductions

Certifies deterministic and salted verification query/check algorithms, strict tag
parsers (`parseWordTag?`, `parseSaltedTagQuery?`), the PPT commitment-binding word
reductions `detCommitmentBindingReductionWord` and
`saltedCommitmentBindingReductionWord`, and shared adversary-lifting and
cache-splitting lemmas used by `Conservation`.
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols Turing.MultiTapeTM Cslib.Crypto.AnonymousToken
open scoped ENNReal NNReal

attribute [local fun_prop]
  AnonymousToken.Conservation.computableInPolyTime_findNoteForgery
  AnonymousToken.Conservation.computableInPolyTime_requestOutputPayload
  computableInPolyTime_reqToSpendDefault
  computableInPolyTime_wordIssueReq
  computableInPolyTime_wordSpendReq
  computableInPolyTime_wordTag_app
  computableInPolyTime_hasSpentNullifier_app

attribute [local aesop safe apply (rule_sets := [PolyTime])] ComputableInPolyTime.bool_and'
attribute [local aesop unsafe 90% apply (rule_sets := [PolyTime])]
  computableInPolyTime_decide_eq_nat

@[local fun_prop]
private theorem computableInPolyTime_wordCheck_app {γ : Type} {encIn : γ ↪ List Bool}
    (sys : WordTrapdoorPreimageSystem)
    {n : γ → ℕ} {pk y : γ → List Bool} {xOpt : γ → Option (List Bool)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hpk : ComputableInPolyTime pk encIn encBits)
    (hy : ComputableInPolyTime y encIn encBits)
    (hx : ComputableInPolyTime xOpt encIn (encOption encBits)) :
    ComputableInPolyTime (fun a => sys.wordCheck (n a) (pk a) (y a) (xOpt a)) encIn encBool := by
  refine sys.computableInPolyTime_wordCheck.comp (g := fun a => ((n a, pk a, y a), xOpt a)) ?_
  fun_prop

/-! ### Verify-query / check certificates, tag parsing, and commitment-binding reductions -/

@[fun_prop]
theorem computableInPolyTime_detVerifyQuery :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × List Bool =>
        detVerifyQuery p.1.1 p.1.2 p.2.1 p.2.2)
      encVerifyQueryInput encBits := by
  unfold detVerifyQuery
  fun_prop

@[fun_prop]
theorem computableInPolyTime_detVerifyCheck (sys : WordTrapdoorPreimageSystem) :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool × List Bool) × List Bool =>
        detVerifyCheck sys p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      encVerifyCheckInput
      encBool := by
  dsimp only [detVerifyCheck, encVerifyCheckInput, encVerifyQueryInput,
    AnonymousToken.encParamInput]
  fun_prop

@[fun_prop]
theorem computableInPolyTime_saltedVerifyQuery {saltLen : ℕ → ℕ}
    (hsaltLen : ComputableInPolyTime saltLen encUnary encUnary) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × List Bool =>
        saltedVerifyQuery saltLen p.1.1 p.1.2 p.2.1 p.2.2)
      encVerifyQueryInput encBits := by
  unfold saltedVerifyQuery
  simp only [encVerifyQueryInput, AnonymousToken.encParamInput]
  fun_prop

@[fun_prop]
theorem computableInPolyTime_saltedVerifyCheck (sys : WordTrapdoorPreimageSystem)
    {saltLen : ℕ → ℕ} (hsaltLen : ComputableInPolyTime saltLen encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool × List Bool) × List Bool =>
        saltedVerifyCheck sys saltLen p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      encVerifyCheckInput
      encBool := by
  dsimp only [saltedVerifyCheck, encVerifyCheckInput, encVerifyQueryInput,
    AnonymousToken.encParamInput]
  fun_prop

/-- Keyless word-level commitment scheme evaluating `AnonymousToken.Conservation.wordNoteCom H`. -/
@[expose] def wordNoteComScheme (H : List Bool → List Bool → List Bool) (n : ℕ) (ck : List Bool) :
    Crypto.Commitment.Scheme Unit (List Bool × List Bool × ℕ) (List Bool) (List Bool) where
  keyGen := pure ()
  commit _ m :=
    let (nf, ctx, cr) := m
    (pure (AnonymousToken.Conservation.wordNoteCom H n ck nf ctx cr [], []) :
      ProbComp (List Bool × List Bool))
  verify _ m c o :=
    let (nf, ctx, cr) := m
    decide (AnonymousToken.Conservation.wordNoteCom H n ck nf ctx cr o = c)

private theorem isCollision_noteCollisionToPair (H : List Bool → List Bool → List Bool)
    (n : ℕ) (ck : List Bool)
    (col : Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ) (List Bool) (List Bool))
    (hbind : (wordNoteComScheme H n ck).isBindingCollision () col = true) :
    Crypto.isCollision H (fun _ _ => true) n ck
      (AnonymousToken.Conservation.noteCollisionToPair col).1
      (AnonymousToken.Conservation.noteCollisionToPair col).2 = true := by
  simp only [wordNoteComScheme, Crypto.Commitment.Scheme.isBindingCollision,
    Bool.and_eq_true, decide_eq_true_eq] at hbind
  rcases hbind with ⟨⟨hne, hc0⟩, hc1⟩
  simp only [Crypto.isCollision, AnonymousToken.Conservation.noteCollisionToPair,
    Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  refine ⟨fun heq => hne ?_, hc0.trans hc1.symm⟩
  have hinj := AnonymousToken.Conservation.encComInput.injective heq
  exact Prod.ext (congrArg AnonymousToken.Conservation.ComInput.nullifier hinj)
    (Prod.ext (congrArg AnonymousToken.Conservation.ComInput.context hinj)
      (congrArg AnonymousToken.Conservation.ComInput.credit hinj))

/-- Checked parser for `AnonymousToken.Conservation.wordTag` words (`encProd encBits encNat`). -/
@[expose] def parseWordTag? (w : List Bool) : Option (List Bool × ℕ) :=
  if isValidWordPair w &&
      decide (encNat (Decoder.nat.decode (dropDelimited w)) = dropDelimited w) then
    some (undelimit w, Decoder.nat.decode (dropDelimited w))
  else none

@[fun_prop]
theorem computableInPolyTime_parseWordTag? :
    ComputableInPolyTime parseWordTag? encBits (encOption (encProd encBits encNat)) := by
  unfold parseWordTag?
  have hdec : ComputableInPolyTime Decoder.nat.decode encBits encNat :=
    Decoder.computableInPolyTime Decoder.nat
  have henc : ComputableInPolyTime encNat encNat encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  fun_prop

theorem parseWordTag?_wordTag (c : List Bool) (x : ℕ) :
    parseWordTag? (AnonymousToken.Conservation.wordTag c x) = some (c, x) := by
  have hw :
      AnonymousToken.Conservation.wordTag c x =
        encProd encBits encBits (c, encNat x) := rfl
  rw [hw]
  have hvp : isValidWordPair (encProd encBits encBits (c, encNat x)) = true :=
    isValidWordPair_encProd c (encNat x)
  have huf : undelimit (encProd encBits encBits (c, encNat x)) = c := by
    simp [encProd_apply, encBits_apply, undelimit_delimit_append]
  have hdf : dropDelimited (encProd encBits encBits (c, encNat x)) = encNat x := by
    simp [encProd_apply, encBits_apply, dropDelimited_delimit_append]
  simp only [parseWordTag?, hvp, Bool.true_and, huf, hdf, Decoder.nat.decode_enc,
    decide_true, ↓reduceIte]

theorem parseWordTag?_eq_some_iff (w c : List Bool) (x : ℕ) :
    parseWordTag? w = some (c, x) ↔ w = AnonymousToken.Conservation.wordTag c x := by
  constructor
  · intro h
    cases hv :
        isValidWordPair w &&
          decide (encNat (Decoder.nat.decode (dropDelimited w)) = dropDelimited w) with
    | false =>
      simp only [parseWordTag?, hv, Bool.false_eq_true, ↓reduceIte] at h
      cases h
    | true =>
      simp only [parseWordTag?, hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rcases Bool.and_eq_true _ _ |>.mp hv with ⟨hvp, hnat⟩
      unfold isValidWordPair at hvp
      have hvp' : w = encProd encBits encBits (undelimit w, dropDelimited w) :=
        (of_decide_eq_true hvp).symm
      have hnat' : encNat (Decoder.nat.decode (dropDelimited w)) = dropDelimited w :=
        of_decide_eq_true hnat
      calc
        w = encProd encBits encBits (undelimit w, dropDelimited w) := hvp'
        _ = encProd encBits encBits
              (undelimit w, encNat (Decoder.nat.decode (dropDelimited w))) := by rw [hnat']
        _ = AnonymousToken.Conservation.wordTag (undelimit w)
              (Decoder.nat.decode (dropDelimited w)) := rfl
  · rintro rfl
    exact parseWordTag?_wordTag c x

/-- Checked parser for salted tag random-oracle queries `((c, t), r)` encoded as
`encProd encBits encBits (wordTag c t, encBitString sLen r)`. -/
@[expose] def parseSaltedTagQuery? (sLen : ℕ) (w : List Bool) :
    Option ((List Bool × ℕ) × BitString sLen) :=
  match parseSaltedQuery? sLen w with
  | none => none
  | some (m, r) => (parseWordTag? m).map fun tag => (tag, r)

theorem parseSaltedTagQuery?_eq_some_iff (sLen : ℕ) (w c : List Bool) (t : ℕ)
    (r : BitString sLen) :
    parseSaltedTagQuery? sLen w = some ((c, t), r) ↔
      w = encProd encBits encBits
        (AnonymousToken.Conservation.wordTag c t, encBitString sLen r) := by
  constructor
  · intro h
    dsimp only [parseSaltedTagQuery?] at h
    cases hq : parseSaltedQuery? sLen w with
    | none => simp [hq] at h
    | some mr =>
      simp only [hq, Option.map_eq_some_iff] at h
      rcases h with ⟨tag, htag, hpair⟩
      have heq : mr = (AnonymousToken.Conservation.wordTag c t, r) := by
        cases hpair
        simp only [parseWordTag?_eq_some_iff] at htag
        exact Prod.ext htag rfl
      rw [heq] at hq
      exact (parseSaltedQuery?_eq_some_iff sLen w _ r).mp hq
  · rintro rfl
    dsimp only [parseSaltedTagQuery?]
    rw [parseSaltedQuery?_encProd]
    dsimp only
    rw [parseWordTag?_wordTag]
    rfl

private def filterGoodWordCache {Q : Type} (parse : List Bool → Option Q) (tLen : ℕ)
    (cache : List (List Bool × List Bool)) : List (Q × BitString tLen) :=
  filterGoodCache parse (BitString.ofList tLen) cache

private def filterBadWordCache {Q : Type} (parse : List Bool → Option Q) (tLen : ℕ)
    (cache : List (List Bool × List Bool)) : List (List Bool × BitString tLen) :=
  filterBadCache parse (BitString.ofList tLen) cache

private theorem lookup_filterGoodWordCache {Q : Type} [DecidableEq Q]
    (parse : List Bool → Option Q) (encodeQ : Q ↪ List Bool)
    (hparse : ∀ w q, parse w = some q ↔ w = encodeQ q)
    (tLen : ℕ) (cache : List (List Bool × List Bool)) (q : Q) :
    (filterGoodWordCache parse tLen cache).lookup q =
      (cache.lookup (encodeQ q)).map (BitString.ofList tLen) :=
  lookup_filterGoodCache parse encodeQ hparse (BitString.ofList tLen) cache q

private theorem lookup_filterBadWordCache {Q : Type}
    (parse : List Bool → Option Q) (tLen : ℕ)
    (cache : List (List Bool × List Bool)) {w : List Bool} (hw : parse w = none) :
    (filterBadWordCache parse tLen cache).lookup w =
      (cache.lookup w).map (BitString.ofList tLen) :=
  lookup_filterBadCache parse (BitString.ofList tLen) cache hw

/-- Word-level lazy random oracle step returning `tLen`-bit digests from `BitString.sampleList`. -/
@[expose] noncomputable def lookupOrSampleWord (tLen : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) :
    ProbComp (List Bool × List (List Bool × List Bool)) :=
  memoize (fun _ => BitString.sampleList tLen) q cache

private theorem isPPTOn_lookupOrSampleWord :
    IsPPTOn
      (encProd encUnary (encProd encBits (encList (encProd encBits encBits))))
      (encProd encBits (encList (encProd encBits encBits)))
      (fun x => lookupOrSampleWord x.1 x.2.1 x.2.2) := by
  unfold lookupOrSampleWord
  let eRest := encProd encBits (encMemoCache encBits encBits)
  have hparams := ComputableInPolyTime.snd encUnary eRest
  exact IsPPTOn.memoize
    (compute := fun (x : ℕ × List Bool × List (List Bool × List Bool)) _ =>
      BitString.sampleList x.1)
    (Probability.isPPTOn_sampleList.preprocess (ComputableInPolyTime.fst encUnary eRest))
    hparams.fst' hparams.snd'

/-- Lazy memoized `sys.invert` step for deterministic word-level commitment binding. -/
@[expose] noncomputable def lazyInvertWord (sys : WordTrapdoorPreimageSystem) (n : ℕ)
    (sk y : List Bool) (invCache : List (List Bool × Option (List Bool))) :
    ProbComp (Option (List Bool) × List (List Bool × Option (List Bool))) :=
  memoize (sys.invert n sk) y invCache

private theorem isPPTOn_lazyInvertWord (sys : WordTrapdoorPreimageSystem) :
    IsPPTOn
      (encProd (encProd encUnary (encProd encBits encBits))
        (encList (encProd encBits (encOption encBits))))
      (encProd (encOption encBits) (encList (encProd encBits (encOption encBits))))
      (fun x => lazyInvertWord sys x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  unfold lazyInvertWord
  let eCache := encMemoCache encBits (encOption encBits)
  have hinput := ComputableInPolyTime.fst encTrapdoorInput eCache
  exact IsPPTOn.memoize
    (compute := fun (x : (ℕ × List Bool × List Bool) × List (List Bool × Option (List Bool))) y =>
      sys.invert x.1.1 x.1.2.1 y)
    (sys.invert_ppt.preprocess hinput) hinput.snd'.snd'
    (ComputableInPolyTime.snd encTrapdoorInput eCache)

@[local fun_prop]
private theorem computableInPolyTime_requestSignedMessage :
    ComputableInPolyTime
      (fun r : WordConservationRequest => r.signedMessage Prod.mk)
      AnonymousToken.Conservation.encWordRequest (encProd encBits encNat) :=
  AnonymousToken.Conservation.computableInPolyTime_requestElim
    (fun _ i => (i.commitment, 0)) (fun _ s => (s.changeCommitment, s.refund))
    ComputableInPolyTime.id' (by fun_prop) (by fun_prop) fun r => by cases r <;> rfl

private theorem computableInPolyTime_romFindBindingCollision
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      AnonymousToken.Conservation.encComArgs encBits) :
    ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List WordConservationRequest =>
        romFindBindingCollision (com x.1.1 x.1.2) x.2)
      (encProd AnonymousToken.encParamInput (encList AnonymousToken.Conservation.encWordRequest))
      AnonymousToken.Conservation.encWordBindingCollision := by
  have hcom' := computableInPolyTime_com_prod hcom
  let eIn :=
    encProd AnonymousToken.encParamInput (encList AnonymousToken.Conservation.encWordRequest)
  have hWit : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List WordConservationRequest =>
        (AnonymousToken.Conservation.findNoteForgery x.2).elim none fun tok =>
          let tgt := AnonymousToken.Credit.target (com x.1.1 x.1.2) Prod.mk
            tok.payload.message tok.payload.opening
          (x.2.find? fun r => decide (r.signedMessage Prod.mk = tgt)).map
            fun r => (⟨tok.payload, r.outputPayload⟩ :
              AnonymousToken.BindingWitness
                (AnonymousToken.Credit.Note (List Bool) (List Bool)) (List Bool)))
      eIn (encOption
        (AnonymousToken.encBindingWitnessOf AnonymousToken.Conservation.encCreditNote)) := by
    refine ComputableInPolyTime.optionElimWithInput (by fun_prop) (.const none) ?_
    refine ComputableInPolyTime.optionMapWithInput
      (ComputableInPolyTime.findWithInput (by fun_prop)
        (ComputableInPolyTime.decide_eq' (encB := encProd encBits encNat) (by fun_prop)
          (by
            dsimp only [eIn, AnonymousToken.encParamInput, AnonymousToken.Credit.target]
            polytime)))
      (by fun_prop)
  dsimp only [romFindBindingCollision, AnonymousToken.Conservation.noteBindingCollisionOrTrivial,
    AnonymousToken.Conservation.noteBindingCollision]
  option_match_to_elim
  refine ComputableInPolyTime.optionElimWithInput hWit ?_ ?_
  · dsimp only [eIn, AnonymousToken.encParamInput, AnonymousToken.Conservation.encWordComMessage]
    polytime
  · dsimp only [eIn, AnonymousToken.encParamInput, AnonymousToken.Conservation.encWordComMessage]
    polytime

/-- Word-level stateful handler for `detCommitmentBindingReductionWord`. -/
@[expose] noncomputable def detBindingHandlerWord (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (caller : (ℕ × List Bool) × (List Bool × List Bool))
    (q : Bool × List Bool)
    (st : (List (List Bool × List Bool) × List (List Bool × Option (List Bool))) ×
      List WordConservationRequest) :
    ProbComp (List Bool ×
      ((List (List Bool × List Bool) × List (List Bool × Option (List Bool))) ×
        List WordConservationRequest)) :=
  let ((n, ck), (pk, sk)) := caller
  let ((roCache, invCache), accepted) := st
  let (isHash, word) := q
  if isHash then do
    let (y, roCache') ← lookupOrSampleWord (sys.targetLen n) word roCache
    return (y, ((roCache', invCache), accepted))
  else
    match AnonymousToken.Conservation.wordRequestDecoder.decode word with
    | .issue ir =>
      if decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then do
        let msg := AnonymousToken.Conservation.wordTag ir.commitment 0
        let (y, roCache') ← lookupOrSampleWord (sys.targetLen n) msg roCache
        let (xOpt, invCache') ← lazyInvertWord sys n sk y invCache
        return (encOption encBits (some (encOption encBits xOpt)),
          ((roCache', invCache'), accepted ++ [.issue ir]))
      else
        return (encOption encBits none, ((roCache, invCache), accepted))
    | .spend sr =>
      let tgtCom := com n ck sr.inputNote.nullifier sr.inputNote.context
        sr.inputNote.credit sr.oldOpening
      if decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
          sr.changeCommitment) &&
          decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
          !AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier then do
        let m₁ := AnonymousToken.Conservation.wordTag tgtCom sr.inputNote.refund
        let (y₁, roCache₁) ← lookupOrSampleWord (sys.targetLen n) m₁ roCache
        if sys.wordCheck n pk y₁ (decodePreimageWord sr.signature) then do
          let m₂ := AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund
          let (y₂, roCache₂) ← lookupOrSampleWord (sys.targetLen n) m₂ roCache₁
          let (xOpt, invCache') ← lazyInvertWord sys n sk y₂ invCache
          return (encOption encBits (some (encOption encBits xOpt)),
            ((roCache₂, invCache'), accepted ++ [.spend sr]))
        else
          return (encOption encBits none, ((roCache₁, invCache), accepted))
      else
        return (encOption encBits none, ((roCache, invCache), accepted))

/-- Word-level PPT commitment-binding reduction corresponding to
`HashAndSign.detCommitmentBindingReduction`. -/
noncomputable def detCommitmentBindingReductionWord
    (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp (Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ)
      (List Bool) (List Bool)) := do
  let keys ← sys.keyGen n
  let (_, _, accepted) ←
    (A n (AnonymousToken.encWordPair (keys.1, ck))).runState
      (detBindingHandlerWord sys com ((n, ck), keys)) (([], []), [])
  return romFindBindingCollision (com n ck) accepted


private theorem lookupOrSampleWord_support {tLen : ℕ} {q : List Bool}
    {cache : List (List Bool × List Bool)}
    (hinv : ∀ e ∈ cache, e.2.length ≤ tLen)
    {y : List Bool} {cache' : List (List Bool × List Bool)}
    (hsupp : (y, cache') ∈ (lookupOrSampleWord tLen q cache).eval.support) :
    y.length ≤ tLen ∧ (∀ e ∈ cache', e.2.length ≤ tLen) ∧
      (encList (encProd encBits encBits) cache').length ≤
        (encList (encProd encBits encBits) cache).length +
          (2 * (2 * q.length + 1 + tLen) + 1) := by
  rw [lookupOrSampleWord, ProbComp.eval_memoize] at hsupp
  have hvalues : ∀ value ∈ (ProbComp.eval (BitString.sampleList tLen)).support,
      (encBits value).length ≤ tLen :=
    fun _ hv => (support_sampleList_length hv).le
  obtain ⟨hy, hinv', hsize⟩ :=
    memoize_call_size_le encBits encBits _ q cache tLen hinv hvalues (y, cache') hsupp
  refine ⟨hy, hinv', ?_⟩
  simp only [encBits_apply] at hsize
  replace hsize : (encList (encProd encBits encBits) cache').length ≤
      (encList (encProd encBits encBits) cache).length + 4 * q.length + 2 * tLen + 3 := hsize
  omega

private theorem lazyInvertWord_support {sys : WordTrapdoorPreimageSystem} {n invB : ℕ}
    {sk y : List Bool} {invCache : List (List Bool × Option (List Bool))}
    (hInvMax : ∀ xOpt ∈ (sys.invert n sk y).eval.support,
      (encOption encBits xOpt).length ≤ invB)
    {xOpt : Option (List Bool)} {invCache' : List (List Bool × Option (List Bool))}
    (hsupp : (xOpt, invCache') ∈ (lazyInvertWord sys n sk y invCache).eval.support) :
    (encList (encProd encBits (encOption encBits)) invCache').length ≤
      (encList (encProd encBits (encOption encBits)) invCache).length +
        (2 * (2 * y.length + 1 + invB) + 1) := by
  rw [lazyInvertWord, ProbComp.eval_memoize] at hsupp
  have hsize := memoize_cache_growth_le encBits (encOption encBits) _ y invCache invB
    hInvMax (xOpt, invCache') hsupp
  simp only [encBits_apply] at hsize
  replace hsize : (encList (encProd encBits (encOption encBits)) invCache').length ≤
      (encList (encProd encBits (encOption encBits)) invCache).length + 4 * y.length +
        2 * invB + 3 := hsize
  omega

private abbrev BindingCaller := (ℕ × List Bool) × (List Bool × List Bool)

private abbrev bindingCallerEnc : BindingCaller ↪ List Bool :=
  encProd AnonymousToken.encParamInput (encProd encBits encBits)

private theorem isPPTOn_requestCases {Caller β : Type}
    {encIn : Caller ↪ List Bool} {encOut : β ↪ List Bool}
    {req : Caller → WordConservationRequest}
    (hreq : ComputableInPolyTime req encIn AnonymousToken.Conservation.encWordRequest)
    {onIssue : Caller → WordIssueReq → ProbComp β}
    {onSpend : Caller → WordSpendReq → ProbComp β}
    (hIssue : IsPPTOn (encProd encIn AnonymousToken.Conservation.encIssueRequest)
      encOut (fun p => onIssue p.1 p.2))
    (hSpend : IsPPTOn (encProd encIn AnonymousToken.Conservation.encSpendRequest)
      encOut (fun p => onSpend p.1 p.2)) :
    IsPPTOn encIn encOut fun a => match req a with
      | .issue ir => onIssue a ir
      | .spend sr => onSpend a sr := by
  have hsum : ComputableInPolyTime (fun a => AnonymousToken.Conservation.requestEquiv (req a))
      encIn AnonymousToken.Conservation.encRequestSum :=
    (ComputableInPolyTime.of_eq (f := AnonymousToken.Conservation.requestEquiv)
      (encOut := AnonymousToken.Conservation.encRequestSum) fun _ => rfl).comp hreq
  refine (IsPPTOn.cond
    (condition := fun a => (AnonymousToken.Conservation.requestEquiv (req a)).getLeft?.isSome)
    (by fun_prop)
    (hIssue.preprocess
      (prepare := fun a => (a, ((AnonymousToken.Conservation.requestEquiv (req a)).getLeft?).getD
        ⟨[], 0, [], [], []⟩)) (by fun_prop))
    (hSpend.preprocess
      (prepare := fun a => (a, ((AnonymousToken.Conservation.requestEquiv (req a)).getRight?).getD
        defaultWordSpendReq)) (by fun_prop))).congr fun a => ?_
  cases req a <;> rfl

private theorem isPPTOn_bindingReduction_of_run {Cache : Type} (cacheEnc : Cache ↪ List Bool)
    (sys : WordTrapdoorPreimageSystem)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      AnonymousToken.Conservation.encComArgs encBits)
    (A : WordROMExtractedAdversary) (initCache : Cache)
    (handler : BindingCaller → Bool × List Bool → Cache × List WordConservationRequest →
      ProbComp (List Bool × (Cache × List WordConservationRequest)))
    (reduction : ℕ → List Bool →
      ProbComp (Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ)
        (List Bool) (List Bool)))
    (hRun :
      IsPPTOn bindingCallerEnc
        (encProd encBits (encProd cacheEnc (encList AnonymousToken.Conservation.encWordRequest)))
        fun a =>
          (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) (handler a))
            (A a.1.1 (AnonymousToken.encWordPair (a.2.1, a.1.2)))).run (initCache, []))
    (hred : ∀ n ck, reduction n ck = do
      let keys ← sys.keyGen n
      let (_, _, accepted) ←
        (A n (AnonymousToken.encWordPair (keys.1, ck))).runState
          (handler ((n, ck), keys)) (initCache, [])
      return romFindBindingCollision (com n ck) accepted) :
    IsPPTOn AnonymousToken.encParamInput AnonymousToken.Conservation.encWordBindingCollision
      (fun p => reduction p.1 p.2) := by
  let stateEnc := encProd cacheEnc (encList AnonymousToken.Conservation.encWordRequest)
  have hFind : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × (List Bool × (Cache × List WordConservationRequest)) =>
        romFindBindingCollision (com x.1.1 x.1.2) x.2.2.2)
      (encProd AnonymousToken.encParamInput (encProd encBits stateEnc))
      AnonymousToken.Conservation.encWordBindingCollision := by
    refine (computableInPolyTime_romFindBindingCollision hcom).comp
      (g := fun x : (ℕ × List Bool) × (List Bool × (Cache × List WordConservationRequest)) =>
        (x.1, x.2.2.2)) ?_
    fun_prop
  have hBody :
      IsPPTOn AnonymousToken.encParamInput (encProd encBits stateEnc) (fun p => do
        let keys ← sys.keyGen p.1
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (handler (p, keys)))
          (A p.1 (AnonymousToken.encWordPair (keys.1, p.2)))).run (initCache, [])) :=
    (sys.keyGen_ppt.preprocess (by fun_prop)).bind_with hRun
  refine (hBody.map_with (f := fun p out => romFindBindingCollision (com p.1 p.2) out.2.2)
    hFind).congr fun p => ?_
  simp only [hred, ProbOracleComp.runState, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.map_bind]
  rfl

section
attribute [-simp] Cslib.Encoding.encProd_apply

private theorem isPPTOn_detBindingHandlerWord (sys : WordTrapdoorPreimageSystem)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      AnonymousToken.Conservation.encComArgs encBits) :
    let Cache := List (List Bool × List Bool) × List (List Bool × Option (List Bool))
    let cacheEnc : Cache ↪ List Bool :=
      encProd (encList (encProd encBits encBits)) (encList (encProd encBits (encOption encBits)))
    let stateEnc := encProd cacheEnc (encList AnonymousToken.Conservation.encWordRequest)
    IsPPTOn (encHandlerCall bindingCallerEnc encBool stateEnc)
      (encProd encBits stateEnc) (fun x => detBindingHandlerWord sys com x.1 x.2.1 x.2.2) := by
  intro Cache cacheEnc stateEnc
  have hcom' := computableInPolyTime_com_prod hcom
  have hro := isPPTOn_lookupOrSampleWord
  have hinv := isPPTOn_lazyInvertWord sys
  dsimp only [detBindingHandlerWord, encHandlerCall, bindingCallerEnc,
    AnonymousToken.encParamInput, AnonymousToken.Conservation.SpendRequest.inputNote]
  refine IsPPTOn.cond (by fun_prop) (by ppt) ?_
  refine isPPTOn_requestCases (by fun_prop) ?_ ?_
  · refine IsPPTOn.cond (by polytime) ?_ (by ppt)
    refine IsPPTOn.bind_with (by ppt) ?_
    refine IsPPTOn.bind_with (by ppt) (by ppt)
  · refine IsPPTOn.cond (by polytime) ?_ (by ppt)
    refine IsPPTOn.bind_with (by ppt) ?_
    refine IsPPTOn.cond (by polytime) ?_ (by ppt)
    refine IsPPTOn.bind_with (by ppt) ?_
    refine IsPPTOn.bind_with (by ppt) (by ppt)

end

private theorem bindingIssue_wordTag_len_le {ir : WordIssueReq} {decB : ℕ}
    (hDec : (AnonymousToken.Conservation.encWordRequest (.issue ir)).length ≤ decB) :
    (AnonymousToken.Conservation.wordTag ir.commitment 0).length ≤ 2 * decB + 1 := by
  have h0 : (encNat 0).length = 0 := rfl
  change (encSum AnonymousToken.Conservation.encIssueRequest
    AnonymousToken.Conservation.encSpendRequest (.inl ir)).length ≤ decB at hDec
  enc_len [AnonymousToken.Conservation.encIssueRequest_apply,
    AnonymousToken.Conservation.wordTag, AnonymousToken.Conservation.encTagPair,
    length_encProd] at hDec ⊢

private theorem bindingSpend_wordTag_len_le
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    {cCom dCom L decB n : ℕ} {ck : List Bool} {sr : WordSpendReq}
    (hn : n ≤ L) (hck : ck.length ≤ L)
    (hDec : (AnonymousToken.Conservation.encWordRequest (.spend sr)).length ≤ decB)
    (hComB : ∀ a : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput,
      (encBits (com a.1.1 a.1.2 a.2.nullifier a.2.context a.2.credit a.2.opening)).length ≤
        cCom * ((AnonymousToken.Conservation.encComArgs a).length + 1) ^ dCom) :
    (AnonymousToken.Conservation.wordTag
      (com n ck sr.inputNote.nullifier sr.inputNote.context
        sr.inputNote.credit sr.oldOpening) sr.inputNote.refund).length ≤
      2 * (cCom * (8 * L + 8 * decB + 20) ^ dCom) + 1 + decB ∧
    (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund).length ≤ 2 * decB + 1 := by
  change (encSum AnonymousToken.Conservation.encIssueRequest
    AnonymousToken.Conservation.encSpendRequest (.inr sr)).length ≤ decB at hDec
  have hsr : sr.nullifier.length + sr.ctx.length + (encNat sr.oldCredit).length +
      sr.oldOpening.length + (encNat sr.oldRefund).length + sr.changeCommitment.length +
      (encNat sr.refund).length ≤ decB := by
    enc_len [AnonymousToken.Conservation.encSpendRequest_apply, length_encProd] at hDec ⊢
  have hcomT : (com n ck sr.nullifier sr.ctx sr.oldCredit sr.oldOpening).length ≤
      cCom * (8 * L + 8 * decB + 20) ^ dCom := by
    have h := hComB ((n, ck), ⟨sr.nullifier, sr.ctx, sr.oldCredit, sr.oldOpening⟩)
    simp only [encBits_apply] at h
    refine h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    enc_len [AnonymousToken.Conservation.encComArgs, AnonymousToken.encParamInput,
      AnonymousToken.Conservation.encComInput_apply, length_encProd]
  refine ⟨?_, ?_⟩
  · enc_len [AnonymousToken.Conservation.wordTag, AnonymousToken.Conservation.encTagPair,
      AnonymousToken.Conservation.SpendRequest.inputNote]
  · enc_len [AnonymousToken.Conservation.wordTag, AnonymousToken.Conservation.encTagPair]

/-- Uniform strict PPT certificate for `detCommitmentBindingReductionWord`. -/
@[program_certificate]
theorem isPPT_detCommitmentBindingReductionWord (sys : WordTrapdoorPreimageSystem)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      AnonymousToken.Conservation.encComArgs encBits)
    {A : WordROMExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsPPTOn AnonymousToken.encParamInput AnonymousToken.Conservation.encWordBindingCollision
      (fun p => detCommitmentBindingReductionWord sys com A p.1 p.2) := by
  let Cache := List (List Bool × List Bool) × List (List Bool × Option (List Bool))
  let cacheEnc : Cache ↪ List Bool :=
    encProd (encList (encProd encBits encBits)) (encList (encProd encBits (encOption encBits)))
  let stateEnc := encProd cacheEnc (encList AnonymousToken.Conservation.encWordRequest)
  obtain ⟨cDec, dDec, hDecB⟩ :=
    AnonymousToken.Conservation.wordRequestDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨cCom, dCom, hComB⟩ := hcom.polyBounded_length.exists_le
  obtain ⟨cT, dT, hTB⟩ := sys.targetLen_poly.polyBounded_length.exists_le
  obtain ⟨cInv, dInv, hInvB⟩ := sys.invert_ppt.length_le
  let polyG (L : ℕ) : ℕ :=
    let decB := cDec * (L + 1) ^ dDec
    let tB := cT * (L + 1) ^ dT
    let comB := cCom * (8 * L + 8 * decB + 20) ^ dCom
    let invB := cInv * (4 * L + 2 * tB + 10) ^ dInv
    64 * (L + decB + comB + tB + invB + 16)
  let growth (a : BindingCaller) (w : List Bool) : ℕ :=
    polyG (encProd bindingCallerEnc encBits (a, w)).length
  have hRun :
      IsPPTOn bindingCallerEnc (encProd encBits stateEnc) fun a =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (detBindingHandlerWord sys com a))
          (A a.1.1 (AnonymousToken.encWordPair (a.2.1, a.1.2)))).run (([], []), []) := by
    refine IsOraclePPT.run_interpret_preprocess_of_bounded_growth
      (input := bindingCallerEnc) (output := encBits) (operationEncoding := encBool)
      (stateEncoding := stateEnc) (growth := growth)
      (prepare := fun a : BindingCaller => (a.1.1, AnonymousToken.encWordPair (a.2.1, a.1.2)))
      (initial := fun _ => (([], []), [])) hA
      (by dsimp only [bindingCallerEnc, AnonymousToken.encParamInput, AnonymousToken.encWordPair]
          fun_prop)
      (isPPTOn_detBindingHandlerWord sys hcom) (ComputableInPolyTime.const _)
      (fun a st => ∀ e ∈ st.1.1, e.2.length ≤ sys.targetLen a.1.1)
      (fun _ _ h => by cases h)
      (by dsimp only [growth, polyG]; growth_poly) ?_
    rintro ⟨⟨n, ck⟩, ⟨pk, sk⟩⟩ ⟨isHash, word⟩ ⟨⟨roCache, invCache⟩, accepted⟩ hinv
      ⟨out, ⟨⟨ro', inv'⟩, acc'⟩⟩ hsupp
    dsimp only at hinv
    let L := (encProd bindingCallerEnc encBits (((n, ck), (pk, sk)), word)).length
    have hL : n ≤ L ∧ ck.length ≤ L ∧ pk.length ≤ L ∧ sk.length ≤ L ∧ word.length ≤ L := by
      dsimp only [L, bindingCallerEnc, AnonymousToken.encParamInput]; enc_len
    have htLen : sys.targetLen n ≤ cT * (L + 1) ^ dT := by
      have h := hTB n; simp only [encUnary_apply, List.length_replicate] at h
      exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hDec : (AnonymousToken.Conservation.encWordRequest
        (AnonymousToken.Conservation.wordRequestDecoder.decode word)).length ≤
        cDec * (L + 1) ^ dDec := by
      have h := hDecB word; simp only [encBits_apply] at h
      exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hInvOf : ∀ y : List Bool, y.length ≤ sys.targetLen n →
        ∀ xOpt ∈ (sys.invert n sk y).eval.support,
          (encOption encBits xOpt).length ≤ cInv * (4 * L + 2 * (cT * (L + 1) ^ dT) + 10) ^ dInv :=
      fun y hy xOpt hx => (hInvB (n, sk, y) xOpt hx).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len) _))
    have hPairGrowth (r₁ i₁ a₁ Δr Δi Δa : _)
        (hr : (encList (encProd encBits encBits) r₁).length ≤
          (encList (encProd encBits encBits) roCache).length + Δr)
        (hi : (encList (encProd encBits (encOption encBits)) i₁).length ≤
          (encList (encProd encBits (encOption encBits)) invCache).length + Δi)
        (ha : (encList AnonymousToken.Conservation.encWordRequest a₁).length ≤
          (encList AnonymousToken.Conservation.encWordRequest accepted).length + Δa) :
        (stateEnc ((r₁, i₁), a₁)).length ≤
          (stateEnc ((roCache, invCache), accepted)).length + (4 * Δr + 2 * Δi + Δa) := by
      dsimp only [stateEnc, cacheEnc]
      rw [length_encProd, length_encProd, length_encProd, length_encProd]; dsimp only; omega
    dsimp only [detBindingHandlerWord] at hsupp
    cases isHash
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsupp
      cases hreq : AnonymousToken.Conservation.wordRequestDecoder.decode word with
      | issue ir =>
        rw [hreq] at hsupp hDec; dsimp only at hsupp
        have htag := bindingIssue_wordTag_len_le hDec
        split_ifs at hsupp
        · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
          rcases hsupp with ⟨⟨y, ro₁⟩, hy, ⟨xOpt, inv₁⟩, hx, _, ⟨rfl, rfl⟩, rfl⟩
          rcases lookupOrSampleWord_support hinv hy with ⟨hyL, hroInv, hroL⟩
          have hinvL := lazyInvertWord_support (hInvOf y hyL) hx
          have haccL := AnonymousToken.length_encList_append_singleton
            AnonymousToken.Conservation.encWordRequest accepted (.issue ir)
          refine ⟨hroInv, (hPairGrowth _ _ _ _ _ _ hroL hinvL haccL.le).trans ?_⟩
          change _ ≤ _ + polyG L; dsimp only [polyG]; omega
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
          rcases hsupp with ⟨_, ⟨rfl, rfl⟩, rfl⟩
          exact ⟨hinv, Nat.le_add_right _ _⟩
      | spend sr =>
        rw [hreq] at hsupp hDec; dsimp only at hsupp
        obtain ⟨hm1L, hm2L⟩ := bindingSpend_wordTag_len_le hL.1 hL.2.1 hDec hComB
        split_ifs at hsupp
        · rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsupp
          rcases hsupp with ⟨⟨y₁, ro₁⟩, hy₁, hrest⟩
          rcases lookupOrSampleWord_support hinv hy₁ with ⟨_, hro₁Inv, hro₁L⟩
          split_ifs at hrest
          · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at hrest
            rcases hrest with ⟨⟨y₂, ro₂⟩, hy₂, ⟨xOpt, inv₁⟩, hx, _, ⟨rfl, rfl⟩, rfl⟩
            rcases lookupOrSampleWord_support hro₁Inv hy₂ with ⟨hy₂L, hro₂Inv, hro₂L⟩
            have hinvL := lazyInvertWord_support (hInvOf y₂ hy₂L) hx
            have haccL := AnonymousToken.length_encList_append_singleton
              AnonymousToken.Conservation.encWordRequest accepted (.spend sr)
            have hroTot := (hro₂L.trans (Nat.add_le_add_right hro₁L _)).trans_eq
              (Nat.add_assoc _ _ _)
            refine ⟨hro₂Inv, (hPairGrowth _ _ _ _ _ _ hroTot hinvL haccL.le).trans ?_⟩
            change _ ≤ _ + polyG L; dsimp only [polyG]; omega
          · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hrest
            rcases hrest with ⟨_, ⟨rfl, rfl⟩, rfl⟩
            refine ⟨hro₁Inv, (hPairGrowth _ _ _ _ 0 0 hro₁L le_rfl le_rfl).trans ?_⟩
            change _ ≤ _ + polyG L; dsimp only [polyG]; omega
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
          rcases hsupp with ⟨_, ⟨rfl, rfl⟩, rfl⟩
          exact ⟨hinv, Nat.le_add_right _ _⟩
    · simp only [↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
      rcases hsupp with ⟨⟨y, ro₁⟩, hy, _, ⟨rfl, rfl⟩, rfl⟩
      rcases lookupOrSampleWord_support hinv hy with ⟨_, hroInv, hroL⟩
      refine ⟨hroInv, (hPairGrowth _ _ _ _ 0 0 hroL le_rfl le_rfl).trans ?_⟩
      change _ ≤ _ + polyG L; dsimp only [polyG]; omega
  exact isPPTOn_bindingReduction_of_run cacheEnc sys hcom A ([], [])
    (detBindingHandlerWord sys com) (detCommitmentBindingReductionWord sys com A) hRun
    (fun _ _ => rfl)

/-- Word-level stateful handler for `saltedCommitmentBindingReductionWord`. -/
@[expose] noncomputable def saltedBindingHandlerWord (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (caller : (ℕ × List Bool) × (List Bool × List Bool))
    (q : Bool × List Bool)
    (st : List (List Bool × List Bool) × List WordConservationRequest) :
    ProbComp (List Bool × (List (List Bool × List Bool) × List WordConservationRequest)) :=
  let ((n, ck), (pk, sk)) := caller
  let (roCache, accepted) := st
  let (isHash, word) := q
  if isHash then do
    let (y, roCache') ← lookupOrSampleWord (sys.targetLen n) word roCache
    return (y, (roCache', accepted))
  else
    match AnonymousToken.Conservation.wordRequestDecoder.decode word with
    | .issue ir =>
      if decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then do
        let r ← BitString.sampleList (saltLen n)
        let msg := AnonymousToken.Conservation.wordTag ir.commitment 0
        let (y, roCache') ← lookupOrSampleWord (sys.targetLen n) (encProd encBits encBits (msg, r))
          roCache
        let xOpt ← sys.invert n sk y
        return (encOption encBits (some (encProd encBits (encOption encBits) (r, xOpt))),
          (roCache', accepted ++ [.issue ir]))
      else
        return (encOption encBits none, (roCache, accepted))
    | .spend sr =>
      let tgtCom := com n ck sr.inputNote.nullifier sr.inputNote.context
        sr.inputNote.credit sr.oldOpening
      if decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
          sr.changeCommitment) &&
          decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
          !AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier then do
        let sigPair := parseSaltedSigWord (saltLen n) sr.signature
        let m₁ := AnonymousToken.Conservation.wordTag tgtCom sr.inputNote.refund
        let (y₁, roCache₁) ←
          lookupOrSampleWord (sys.targetLen n) (encProd encBits encBits (m₁, sigPair.1)) roCache
        if sys.wordCheck n pk y₁ sigPair.2 then do
          let r ← BitString.sampleList (saltLen n)
          let m₂ := AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund
          let (y₂, roCache₂) ←
            lookupOrSampleWord (sys.targetLen n) (encProd encBits encBits (m₂, r)) roCache₁
          let xOpt ← sys.invert n sk y₂
          return (encOption encBits (some (encProd encBits (encOption encBits) (r, xOpt))),
            (roCache₂, accepted ++ [.spend sr]))
        else
          return (encOption encBits none, (roCache₁, accepted))
      else
        return (encOption encBits none, (roCache, accepted))

/-- Word-level PPT commitment-binding reduction corresponding to
`HashAndSign.saltedCommitmentBindingReduction`. -/
noncomputable def saltedCommitmentBindingReductionWord
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp (Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ)
      (List Bool) (List Bool)) := do
  let keys ← sys.keyGen n
  let (_, _, accepted) ←
    (A n (AnonymousToken.encWordPair (keys.1, ck))).runState
      (saltedBindingHandlerWord sys saltLen com ((n, ck), keys)) ([], [])
  return romFindBindingCollision (com n ck) accepted

section
attribute [-simp] Cslib.Encoding.encProd_apply

private theorem isPPTOn_saltedBindingHandlerWord (sys : WordTrapdoorPreimageSystem)
    {saltLen : ℕ → ℕ} (hsaltLen : ComputableInPolyTime saltLen encUnary encUnary)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      AnonymousToken.Conservation.encComArgs encBits) :
    let Cache := List (List Bool × List Bool)
    let cacheEnc : Cache ↪ List Bool := encList (encProd encBits encBits)
    let stateEnc := encProd cacheEnc (encList AnonymousToken.Conservation.encWordRequest)
    IsPPTOn (encHandlerCall bindingCallerEnc encBool stateEnc)
      (encProd encBits stateEnc)
      (fun x => saltedBindingHandlerWord sys saltLen com x.1 x.2.1 x.2.2) := by
  intro Cache cacheEnc stateEnc
  have hcom' := computableInPolyTime_com_prod hcom
  have hro := isPPTOn_lookupOrSampleWord
  dsimp only [saltedBindingHandlerWord, encHandlerCall, bindingCallerEnc,
    AnonymousToken.encParamInput, AnonymousToken.Conservation.SpendRequest.inputNote]
  refine IsPPTOn.cond (by fun_prop) (by ppt) ?_
  refine isPPTOn_requestCases (by fun_prop) ?_ ?_
  · refine IsPPTOn.cond (by polytime) ?_ (by ppt)
    refine IsPPTOn.bind_with (by ppt) ?_
    refine IsPPTOn.bind_with (by ppt) ?_
    refine IsPPTOn.bind_with (by ppt) (by ppt)
  · refine IsPPTOn.cond (by polytime) ?_ (by ppt)
    refine IsPPTOn.bind_with (by ppt) ?_
    refine IsPPTOn.cond (by polytime) ?_ (by ppt)
    refine IsPPTOn.bind_with (by ppt) ?_
    refine IsPPTOn.bind_with (by ppt) ?_
    refine IsPPTOn.bind_with (by ppt) (by ppt)

end

/-- Uniform strict PPT certificate for `saltedCommitmentBindingReductionWord`. -/
@[program_certificate]
theorem isPPT_saltedCommitmentBindingReductionWord (sys : WordTrapdoorPreimageSystem)
    {saltLen : ℕ → ℕ} (hsaltLen : ComputableInPolyTime saltLen encUnary encUnary)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × AnonymousToken.Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      AnonymousToken.Conservation.encComArgs encBits)
    {A : WordROMExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsPPTOn AnonymousToken.encParamInput AnonymousToken.Conservation.encWordBindingCollision
      (fun p => saltedCommitmentBindingReductionWord sys saltLen com A p.1 p.2) := by
  let Cache := List (List Bool × List Bool)
  let cacheEnc : Cache ↪ List Bool := encList (encProd encBits encBits)
  let stateEnc := encProd cacheEnc (encList AnonymousToken.Conservation.encWordRequest)
  obtain ⟨cDec, dDec, hDecB⟩ :=
    AnonymousToken.Conservation.wordRequestDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨cCom, dCom, hComB⟩ := hcom.polyBounded_length.exists_le
  obtain ⟨cT, dT, hTB⟩ := sys.targetLen_poly.polyBounded_length.exists_le
  obtain ⟨cS, dS, hSB⟩ := hsaltLen.polyBounded_length.exists_le
  let polyG (L : ℕ) : ℕ :=
    let decB := cDec * (L + 1) ^ dDec
    let tB := cT * (L + 1) ^ dT
    let sB := cS * (L + 1) ^ dS
    let comB := cCom * (8 * L + 8 * decB + 20) ^ dCom
    64 * (L + decB + comB + tB + sB + 16)
  let growth (a : BindingCaller) (w : List Bool) : ℕ :=
    polyG (encProd bindingCallerEnc encBits (a, w)).length
  have hRun :
      IsPPTOn bindingCallerEnc (encProd encBits stateEnc) fun a =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (saltedBindingHandlerWord sys saltLen com a))
          (A a.1.1 (AnonymousToken.encWordPair (a.2.1, a.1.2)))).run ([], []) := by
    refine IsOraclePPT.run_interpret_preprocess_of_bounded_growth
      (input := bindingCallerEnc) (output := encBits) (operationEncoding := encBool)
      (stateEncoding := stateEnc) (growth := growth)
      (prepare := fun a : BindingCaller => (a.1.1, AnonymousToken.encWordPair (a.2.1, a.1.2)))
      (initial := fun _ => ([], [])) hA
      (by dsimp only [bindingCallerEnc, AnonymousToken.encParamInput, AnonymousToken.encWordPair]
          fun_prop)
      (isPPTOn_saltedBindingHandlerWord sys hsaltLen hcom) (ComputableInPolyTime.const _)
      (fun a st => ∀ e ∈ st.1, e.2.length ≤ sys.targetLen a.1.1)
      (fun _ _ h => by cases h)
      (by dsimp only [growth, polyG]; growth_poly) ?_
    rintro ⟨⟨n, ck⟩, ⟨pk, sk⟩⟩ ⟨isHash, word⟩ ⟨roCache, accepted⟩ hinv ⟨out, ⟨ro', acc'⟩⟩ hsupp
    dsimp only at hinv
    let L := (encProd bindingCallerEnc encBits (((n, ck), (pk, sk)), word)).length
    have hL : n ≤ L ∧ ck.length ≤ L ∧ pk.length ≤ L ∧ sk.length ≤ L ∧ word.length ≤ L := by
      dsimp only [L, bindingCallerEnc, AnonymousToken.encParamInput]; enc_len
    have htLen : sys.targetLen n ≤ cT * (L + 1) ^ dT := by
      have h := hTB n
      simp only [encUnary_apply, List.length_replicate] at h
      exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hsLen : saltLen n ≤ cS * (L + 1) ^ dS := by
      have h := hSB n
      simp only [encUnary_apply, List.length_replicate] at h
      exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hDec : (AnonymousToken.Conservation.encWordRequest
        (AnonymousToken.Conservation.wordRequestDecoder.decode word)).length ≤
        cDec * (L + 1) ^ dDec := by
      have h := hDecB word
      simp only [encBits_apply] at h
      exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hPairGrowth (r₁ a₁ Δr Δa : _)
        (hr : (encList (encProd encBits encBits) r₁).length ≤
          (encList (encProd encBits encBits) roCache).length + Δr)
        (ha : (encList AnonymousToken.Conservation.encWordRequest a₁).length ≤
          (encList AnonymousToken.Conservation.encWordRequest accepted).length + Δa) :
        (stateEnc (r₁, a₁)).length ≤ (stateEnc (roCache, accepted)).length + (2 * Δr + Δa) := by
      dsimp only [stateEnc, cacheEnc]; enc_len [length_encProd]
    dsimp only [saltedBindingHandlerWord] at hsupp
    cases isHash
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsupp
      cases hreq : AnonymousToken.Conservation.wordRequestDecoder.decode word with
      | issue ir =>
        rw [hreq] at hsupp hDec; dsimp only at hsupp
        have htag := bindingIssue_wordTag_len_le hDec
        split_ifs at hsupp
        · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
          rcases hsupp with ⟨r, hr, ⟨y, ro₁⟩, hy, _, _, _, rfl, rfl⟩
          have hrLen : r.length = saltLen n := support_sampleList_length hr
          rcases lookupOrSampleWord_support hinv hy with ⟨_, hroInv, hroL⟩
          have haccL := AnonymousToken.length_encList_append_singleton
            AnonymousToken.Conservation.encWordRequest accepted (.issue ir)
          have hqL : (encProd encBits encBits
              (AnonymousToken.Conservation.wordTag ir.commitment 0, r)).length ≤
              4 * (cDec * (L + 1) ^ dDec) + saltLen n + 3 := by enc_len
          refine ⟨hroInv, (hPairGrowth _ _ _ _ hroL haccL.le).trans ?_⟩
          change _ ≤ _ + polyG L; dsimp only [polyG]; omega
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
          rcases hsupp with ⟨_, rfl, rfl⟩
          exact ⟨hinv, Nat.le_add_right _ _⟩
      | spend sr =>
        rw [hreq] at hsupp hDec; dsimp only at hsupp
        obtain ⟨hm1L, hm2L⟩ := bindingSpend_wordTag_len_le hL.1 hL.2.1 hDec hComB
        split_ifs at hsupp
        · rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsupp
          rcases hsupp with ⟨⟨y₁, ro₁⟩, hy₁, hrest⟩
          rcases lookupOrSampleWord_support hinv hy₁ with ⟨_, hro₁Inv, hro₁L⟩
          have hq1L : (encProd encBits encBits
              (AnonymousToken.Conservation.wordTag
                (com n ck sr.inputNote.nullifier sr.inputNote.context
                  sr.inputNote.credit sr.oldOpening) sr.inputNote.refund,
                (parseSaltedSigWord (saltLen n) sr.signature).1)).length ≤
              4 * (cCom * (8 * L + 8 * (cDec * (L + 1) ^ dDec) + 20) ^ dCom) +
                2 * (cDec * (L + 1) ^ dDec) + saltLen n + 5 := by
            have hsp := parseSaltedSigWord_length (saltLen n) sr.signature; enc_len
          split_ifs at hrest
          · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at hrest
            rcases hrest with ⟨r, hr, ⟨y₂, ro₂⟩, hy₂, _, _, _, rfl, rfl⟩
            have hrLen : r.length = saltLen n := support_sampleList_length hr
            rcases lookupOrSampleWord_support hro₁Inv hy₂ with ⟨_, hro₂Inv, hro₂L⟩
            have haccL := AnonymousToken.length_encList_append_singleton
              AnonymousToken.Conservation.encWordRequest accepted (.spend sr)
            have hq2L : (encProd encBits encBits
                (AnonymousToken.Conservation.wordTag sr.changeCommitment sr.refund, r)).length ≤
                4 * (cDec * (L + 1) ^ dDec) + saltLen n + 3 := by enc_len
            have hroTot := (hro₂L.trans (Nat.add_le_add_right hro₁L _)).trans_eq
              (Nat.add_assoc _ _ _)
            refine ⟨hro₂Inv, (hPairGrowth _ _ _ _ hroTot haccL.le).trans ?_⟩
            change _ ≤ _ + polyG L; dsimp only [polyG]; omega
          · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hrest
            rcases hrest with ⟨_, rfl, rfl⟩
            refine ⟨hro₁Inv, (hPairGrowth _ _ _ 0 hro₁L le_rfl).trans ?_⟩
            change _ ≤ _ + polyG L; dsimp only [polyG]; omega
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
          rcases hsupp with ⟨_, rfl, rfl⟩
          exact ⟨hinv, Nat.le_add_right _ _⟩
    · simp only [↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
      rcases hsupp with ⟨⟨y, ro₁⟩, hy, _, rfl, rfl⟩
      rcases lookupOrSampleWord_support hinv hy with ⟨_, hroInv, hroL⟩
      refine ⟨hroInv, (hPairGrowth _ _ _ 0 hroL le_rfl).trans ?_⟩
      change _ ≤ _ + polyG L; dsimp only [polyG]; omega
  exact isPPTOn_bindingReduction_of_run cacheEnc sys hcom A []
    (saltedBindingHandlerWord sys saltLen com)
    (saltedCommitmentBindingReductionWord sys saltLen com A) hRun (fun _ _ => rfl)

/-! ### Shared cache-splitting and adversary-lifting helpers -/

private def mapWordRequestSig {Sig : Type} (f : List Bool → Sig) :
    WordConservationRequest →
      AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) Sig
  | .issue ir => .issue ir
  | .spend sr => .spend
      { ctx := sr.ctx
        nullifier := sr.nullifier
        debit := sr.debit
        refund := sr.refund
        changeCommitment := sr.changeCommitment
        oldCredit := sr.oldCredit
        oldOpening := sr.oldOpening
        oldRefund := sr.oldRefund
        signature := f sr.signature
        newNullifier := sr.newNullifier
        newCredit := sr.newCredit
        newOpening := sr.newOpening }

private theorem mapWordRequestSig_outputPayload {Sig : Type} (f : List Bool → Sig)
    (r : WordConservationRequest) :
    (mapWordRequestSig f r).outputPayload = r.outputPayload := by
  cases r <;> rfl

private theorem mapWordRequestSig_signedMessage {Sig Target : Type} (f : List Bool → Sig)
    (tag : List Bool → ℕ → Target) (r : WordConservationRequest) :
    (mapWordRequestSig f r).signedMessage tag = r.signedMessage tag := by
  cases r <;> rfl

private theorem hasSpentNullifier_map_mapWordRequestSig {Sig : Type} (f : List Bool → Sig)
    (reqs : List WordConservationRequest) (ctx nf : List Bool) :
    AnonymousToken.Conservation.hasSpentNullifier (reqs.map (mapWordRequestSig f)) ctx nf =
      AnonymousToken.Conservation.hasSpentNullifier reqs ctx nf := by
  simp only [AnonymousToken.Conservation.hasSpentNullifier, List.any_map, Function.comp_def]
  congr 1
  funext r
  cases r <;> rfl

private theorem spends_map_mapWordRequestSig {Sig : Type} (f : List Bool → Sig)
    (reqs : List WordConservationRequest) :
    AnonymousToken.Conservation.spends (reqs.map (mapWordRequestSig f)) =
      (AnonymousToken.Conservation.spends reqs).map (fun s =>
        { ctx := s.ctx
          nullifier := s.nullifier
          debit := s.debit
          refund := s.refund
          changeCommitment := s.changeCommitment
          oldCredit := s.oldCredit
          oldOpening := s.oldOpening
          oldRefund := s.oldRefund
          signature := f s.signature
          newNullifier := s.newNullifier
          newCredit := s.newCredit
          newOpening := s.newOpening }) := by
  induction reqs with
  | nil => rfl
  | cons r tl ih =>
    cases r with
    | issue ir =>
      change AnonymousToken.Conservation.spends (tl.map (mapWordRequestSig f)) =
        (AnonymousToken.Conservation.spends tl).map _
      rw [ih]
    | spend sr =>
      change _ :: AnonymousToken.Conservation.spends (tl.map (mapWordRequestSig f)) =
        _ :: (AnonymousToken.Conservation.spends tl).map _
      rw [ih]

private theorem findSome_spends_map {Sig : Type} (f : List Bool → Sig)
    (cert : List (AnonymousToken.Credit.Note (List Bool) (List Bool)))
    (xs : List (AnonymousToken.Conservation.SpendRequest (List Bool) (List Bool)
      (List Bool) (List Bool) (List Bool))) :
    List.findSome?
        (fun s : AnonymousToken.Conservation.SpendRequest (List Bool) (List Bool)
            (List Bool) (List Bool) Sig =>
          if s.inputNote ∈ cert then none
          else some ({ payload := s.inputPayload, signature := s.signature } :
            AnonymousToken.Token (AnonymousToken.Credit.Note (List Bool) (List Bool))
              (List Bool) Sig))
        (xs.map fun s =>
          ({ ctx := s.ctx
             nullifier := s.nullifier
             debit := s.debit
             refund := s.refund
             changeCommitment := s.changeCommitment
             oldCredit := s.oldCredit
             oldOpening := s.oldOpening
             oldRefund := s.oldRefund
             signature := f s.signature
             newNullifier := s.newNullifier
             newCredit := s.newCredit
             newOpening := s.newOpening } :
            AnonymousToken.Conservation.SpendRequest (List Bool) (List Bool)
              (List Bool) (List Bool) Sig)) =
      (List.findSome?
        (fun s =>
          if s.inputNote ∈ cert then none
          else some ({ payload := s.inputPayload, signature := s.signature } :
            AnonymousToken.Token (AnonymousToken.Credit.Note (List Bool) (List Bool))
              (List Bool) (List Bool)))
        xs).map (fun tok => { tok with signature := f tok.signature }) := by
  induction xs with
  | nil => rfl
  | cons s tl ih =>
    rw [List.map_cons, List.findSome?_cons, List.findSome?_cons]
    dsimp only
    have hsIn :
        ({ ctx := s.ctx
           nullifier := s.nullifier
           debit := s.debit
           refund := s.refund
           changeCommitment := s.changeCommitment
           oldCredit := s.oldCredit
           oldOpening := s.oldOpening
           oldRefund := s.oldRefund
           signature := f s.signature
           newNullifier := s.newNullifier
           newCredit := s.newCredit
           newOpening := s.newOpening } :
          AnonymousToken.Conservation.SpendRequest (List Bool) (List Bool) (List Bool)
            (List Bool) Sig).inputNote = s.inputNote := rfl
    have hsPay :
        ({ ctx := s.ctx
           nullifier := s.nullifier
           debit := s.debit
           refund := s.refund
           changeCommitment := s.changeCommitment
           oldCredit := s.oldCredit
           oldOpening := s.oldOpening
           oldRefund := s.oldRefund
           signature := f s.signature
           newNullifier := s.newNullifier
           newCredit := s.newCredit
           newOpening := s.newOpening } :
          AnonymousToken.Conservation.SpendRequest (List Bool) (List Bool) (List Bool)
            (List Bool) Sig).inputPayload = s.inputPayload := rfl
    rw [hsIn, hsPay]
    by_cases hmem : s.inputNote ∈ cert
    · simp only [hmem, ↓reduceIte]
      exact ih
    · simp only [hmem, ↓reduceIte, Option.map_some]

private theorem findNoteForgery_map_mapWordRequestSig {Sig : Type} (f : List Bool → Sig)
    (reqs : List WordConservationRequest) :
    AnonymousToken.Conservation.findNoteForgery (reqs.map (mapWordRequestSig f)) =
      (AnonymousToken.Conservation.findNoteForgery reqs).map
        (fun tok => { tok with signature := f tok.signature }) := by
  unfold AnonymousToken.Conservation.findNoteForgery
  have hcert :
      List.map (fun r => r.outputPayload.message) (reqs.map (mapWordRequestSig f)) =
        List.map (fun r => r.outputPayload.message) reqs := by
    simp [List.map_map, Function.comp_def, mapWordRequestSig_outputPayload]
  dsimp only
  rw [hcert, spends_map_mapWordRequestSig]
  exact findSome_spends_map f _ (AnonymousToken.Conservation.spends reqs)

private theorem list_find_mapWordRequestSig {Sig Target : Type} (f : List Bool → Sig)
    (tag : List Bool → ℕ → Target) (tgt : Target) [DecidableEq Target]
    (reqs : List WordConservationRequest) :
    List.find? (fun r => decide (r.signedMessage tag = tgt)) (reqs.map (mapWordRequestSig f)) =
      (List.find? (fun r => decide (r.signedMessage tag = tgt)) reqs).map
        (mapWordRequestSig f) := by
  induction reqs with
  | nil => rfl
  | cons r tl ih =>
    simp only [List.map_cons, List.find?_cons, mapWordRequestSig_signedMessage]
    by_cases hdec : decide (r.signedMessage tag = tgt) = true
    · simp [hdec]
    · simp [hdec, ih]

private theorem romFindBindingCollision_map_mapWordRequestSig {Sig : Type}
    (f : List Bool → Sig) (com : List Bool → List Bool → ℕ → List Bool → List Bool)
    (reqs : List WordConservationRequest) :
    romFindBindingCollision com (reqs.map (mapWordRequestSig f)) =
      romFindBindingCollision com reqs := by
  unfold romFindBindingCollision
  rw [findNoteForgery_map_mapWordRequestSig]
  cases h : AnonymousToken.Conservation.findNoteForgery reqs with
  | none => rfl
  | some tok =>
    simp only [Option.map_some, Option.bind_some]
    rw [list_find_mapWordRequestSig f Prod.mk
      (AnonymousToken.Credit.target com Prod.mk tok.payload.message tok.payload.opening) reqs]
    cases List.find? _ reqs with
    | none => rfl
    | some r => simp [mapWordRequestSig_outputPayload]

private theorem eval_sampleList_map_ofList (n : ℕ) :
    (ProbComp.eval (BitString.sampleList n)).map (BitString.ofList n) =
      Probability.PMF.uniformOfFintype (BitString n) := by
  rw [BitString.eval_sampleList, BitString.uniformList, PMF.map_comp]
  convert PMF.map_id _
  funext b
  exact BitString.ofList_ofFn b

private theorem lookupOrSampleWord_map_ofList {Q : Type} [DecidableEq Q]
    (tLen : ℕ) (parse : List Bool → Option Q) (embed : Q ↪ List Bool)
    (hiff : ∀ w q, parse w = some q ↔ w = embed q)
    (roCache : List (List Bool × List Bool)) (w : List Bool) :
    match parse w with
    | some q =>
      (ProbComp.eval (lookupOrSampleWord tLen w roCache)).map
        (fun yr => (BitString.ofList tLen yr.1,
          (filterGoodWordCache parse tLen yr.2, filterBadWordCache parse tLen yr.2))) =
      (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen) q
        (filterGoodWordCache parse tLen roCache))).map
        (fun yg => (yg.1, (yg.2, filterBadWordCache parse tLen roCache)))
    | none =>
      (ProbComp.eval (lookupOrSampleWord tLen w roCache)).map
        (fun yr => (BitString.ofList tLen yr.1,
          (filterGoodWordCache parse tLen yr.2, filterBadWordCache parse tLen yr.2))) =
      (match (filterBadWordCache parse tLen roCache).lookup w with
       | some y => PMF.pure (y, (filterGoodWordCache parse tLen roCache,
           filterBadWordCache parse tLen roCache))
       | none => (Probability.PMF.uniformOfFintype (BitString tLen)).map fun y =>
           (y, (filterGoodWordCache parse tLen roCache,
             (w, y) :: filterBadWordCache parse tLen roCache))) := by
  cases hp : parse w with
  | some q =>
    dsimp only
    rw [lookupOrSampleWord, memoize, lookupOrSampleTarget,
      lookup_filterGoodWordCache parse embed hiff tLen]
    rw [← (hiff w q).mp hp]
    cases hlu : List.lookup w roCache with
    | some y =>
      simp [ProbComp.eval_pure, PMF.pure_map]
    | none =>
      dsimp only
      simp only [Option.map_none,
        ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
        PMF.map_bind, PMF.pure_map]
      simp only [filterGoodWordCache, filterBadWordCache, filterGoodCache, filterBadCache,
        List.filterMap_cons, hp, Option.map_some, Option.isNone_some, Bool.false_eq_true,
        ↓reduceIte]
      rw [← eval_sampleList_map_ofList tLen, PMF.bind_map]
      rfl
  | none =>
    dsimp only
    rw [lookupOrSampleWord, memoize, lookup_filterBadWordCache parse tLen roCache hp]
    cases hlu : List.lookup w roCache with
    | some y =>
      simp [ProbComp.eval_pure, PMF.pure_map]
    | none =>
      dsimp only
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
        filterGoodWordCache, filterBadWordCache, filterGoodCache, filterBadCache,
        List.filterMap_cons, hp, Option.map_none, Option.isNone_none, ↓reduceIte]
      rw [← eval_sampleList_map_ofList tLen, PMF.map_comp]
      rfl

private noncomputable def wordAdversaryToTyped {Sig Q : Type} (tLen : ℕ)
    (parse : List Bool → Option Q) (sigToWord : Sig → List Bool)
    (wordToSig : List Bool → Sig) (A : WordROMExtractedAdversary) (n : ℕ) (ck : List Bool) :
    ROMExtractedAdversary (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      Sig Q (BitString tLen) :=
  fun pk => do
    let res ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (fun (q : Bool × List Bool)
            (badCache : List (List Bool × BitString tLen)) =>
          match q with
          | (true, w) =>
            match parse w with
            | some mr => do
              let y ← ProbOracleComp.query
                (spec := (fun _ : AnonymousToken.Conservation.Request (List Bool) (List Bool)
                    (List Bool) (List Bool) Sig => Option Sig) ⊕ₒ
                  fun _ : Q => BitString tLen)
                (Sum.inr mr)
              pure (encBitString tLen y, badCache)
            | none =>
              match badCache.lookup w with
              | some y => pure (encBitString tLen y, badCache)
              | none => do
                let y ← ProbOracleComp.sample (ProbComp.uniform (BitString tLen))
                pure (encBitString tLen y, (w, y) :: badCache)
          | (false, w) => do
            let req := AnonymousToken.Conservation.wordRequestDecoder.decode w
            let sig? ← ProbOracleComp.query (Sum.inl (mapWordRequestSig wordToSig req))
            pure (encOption encBits (sig?.map sigToWord), badCache)))
      (A n (AnonymousToken.encWordPair (pk, ck)))).run []
    pure res.1

private noncomputable def detTypedAdversary (sys : WordTrapdoorPreimageSystem) (bound : ℕ)
    (A : WordROMExtractedAdversary) (n : ℕ) (ck : List Bool) :
    ROMExtractedAdversary (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (Option (BoundedWord bound)) (List Bool × ℕ) (BitString (sys.targetLen n)) :=
  wordAdversaryToTyped (sys.targetLen n) parseWordTag?
    (fun xOpt => encOption encBits (xOpt.map Subtype.val))
    (fun sigWord => clipPreimageWord bound (decodePreimageWord sigWord)) A n ck

private noncomputable def saltedTypedAdversary (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (bound : ℕ) (A : WordROMExtractedAdversary) (n : ℕ) (ck : List Bool) :
    ROMExtractedAdversary (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString (saltLen n) × Option (BoundedWord bound))
      ((List Bool × ℕ) × BitString (saltLen n)) (BitString (sys.targetLen n)) :=
  wordAdversaryToTyped (sys.targetLen n) (parseSaltedTagQuery? (saltLen n))
    (fun sx => encProd encBits (encOption encBits)
      (encBitString (saltLen n) sx.1, sx.2.map Subtype.val))
    (fun sigWord =>
      let d := decodeSaltedSig (saltLen n) sigWord
      (d.1, clipPreimageWord bound d.2))
    A n ck

private theorem runWith_interpret_word {Query : Type} {spec : Query → Type}
    {State₁ State₂ α : Type}
    (inner : Bool × List Bool → StateT State₁ (ProbOracleComp spec) (List Bool))
    (outer : (q : Query) → State₂ → PMF (spec q × State₂))
    (prog : WordOracleComp Bool α) (s₁ : State₁) (s₂ : State₂) :
    ProbOracleComp.runWith outer
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          inner) prog).run s₁) s₂ =
    (ProbOracleComp.runWith
      (fun (q : Bool × List Bool) (st : State₁ × State₂) =>
        (ProbOracleComp.runWith outer (inner q st.1) st.2).map
          fun p => (p.1.1, (p.1.2, p.2)))
      prog (s₁, s₂)).map (fun p => ((p.1, p.2.1), p.2.2)) := by
  induction prog using PFunctor.FreeM.induction generalizing s₁ s₂ with
  | pure a =>
    simp [ProbOracleComp.runWith]
  | lift_bind q cont ih =>
    change ProbOracleComp.runWith outer
        (StateT.run (OracleComp.interpret (m := StateT State₁ (ProbOracleComp spec))
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            inner)
          (OracleComp.query q >>= cont)) s₁) s₂ =
      (ProbOracleComp.runWith _ (OracleComp.query q >>= cont) (s₁, s₂)).map _
    cases q with
    | inl m =>
      have hlhs :
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) inner
            (Sum.inl m)).run s₁ =
            OracleComp.query (Sum.inl m) >>= fun a => pure (a, s₁) := by
        rw [OracleComp.sumHandler_inl, ProbOracleComp.sample, ProbComp.unifFin,
          OracleComp.substitute_query]
        rfl
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind, hlhs,
        ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
        OracleComp.runWith_pure, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def]
      rw [PMF.map_bind]
      refine congrArg (PMF.bind (ProbComp.unifOracle m)) (funext fun a => ih a s₁ s₂)
    | inr wq =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query,
        StateT.run_bind, ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
        PMF.bind_map, PMF.map_bind, Function.comp_def]
      congr 1
      funext p
      exact ih p.1.1 p.1.2 p.2

private theorem eval_runWith_wordAdversaryToTyped {Sig Q State : Type} (tLen : ℕ)
    (parse : List Bool → Option Q) (sigToWord : Sig → List Bool)
    (wordToSig : List Bool → Sig) (A : WordROMExtractedAdversary) (n : ℕ) (ck pk : List Bool)
    (outer :
      ((q : AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
          Sig ⊕ Q) →
        State → PMF (((fun _ => Option Sig) ⊕ₒ fun _ => BitString tLen) q × State)))
    (s₀ : State) :
    ProbOracleComp.runWith outer
      (wordAdversaryToTyped tLen parse sigToWord wordToSig A n ck pk) s₀ =
    (ProbOracleComp.runWith
      (fun (q : Bool × List Bool) (st : List (List Bool × BitString tLen) × State) =>
        match q with
        | (true, w) =>
          match parse w with
          | some mr =>
            (outer (Sum.inr mr) st.2).map fun ys => (encBitString tLen ys.1, (st.1, ys.2))
          | none =>
            match st.1.lookup w with
            | some y => PMF.pure (encBitString tLen y, st)
            | none =>
              (Probability.PMF.uniformOfFintype (BitString tLen)).map fun y =>
                (encBitString tLen y, ((w, y) :: st.1, st.2))
        | (false, w) =>
          let req := AnonymousToken.Conservation.wordRequestDecoder.decode w
          (outer (Sum.inl (mapWordRequestSig wordToSig req)) st.2).map fun rs =>
            (encOption encBits (rs.1.map sigToWord), (st.1, rs.2)))
      (A n (AnonymousToken.encWordPair (pk, ck))) ([], s₀)).map
      (fun rst => (rst.1, rst.2.2)) := by
  dsimp only [wordAdversaryToTyped]
  rw [ProbOracleComp.runWith, OracleComp.runWith_bind]
  have hrun := runWith_interpret_word
    (fun (q : Bool × List Bool) (badCache : List (List Bool × BitString tLen)) =>
      match q with
      | (true, w) =>
        match parse w with
        | some mr => do
          let y ← ProbOracleComp.query (Sum.inr mr)
          pure (encBitString tLen y, badCache)
        | none =>
          match badCache.lookup w with
          | some y => pure (encBitString tLen y, badCache)
          | none => do
            let y ← ProbOracleComp.sample (ProbComp.uniform (BitString tLen))
            pure (encBitString tLen y, (w, y) :: badCache)
      | (false, w) => do
        let req := AnonymousToken.Conservation.wordRequestDecoder.decode w
        let sig? ← ProbOracleComp.query (Sum.inl (mapWordRequestSig wordToSig req))
        pure (encOption encBits (sig?.map sigToWord), badCache))
    outer (A n (AnonymousToken.encWordPair (pk, ck))) [] s₀
  rw [ProbOracleComp.runWith] at hrun
  rw [hrun, PMF.bind_map]
  simp only [Function.comp_def, OracleComp.runWith_pure]
  refine congrArg
    (PMF.map (fun rst : List Bool × (List (List Bool × BitString tLen) × State) =>
      (rst.1, rst.2.2)))
    (congrArg (fun h => ProbOracleComp.runWith h
        (A n (AnonymousToken.encWordPair (pk, ck))) ([], s₀))
      (funext fun q => funext fun st => ?_))
  rcases q with ⟨isHash, w⟩
  cases isHash
  · dsimp only [ProbOracleComp.runWith]
    simp only [ProbOracleComp.query, OracleComp.runWith_bind, OracleComp.runWith_query,
      OracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
    rfl
  · dsimp only
    cases hp : parse w with
    | some mr =>
      dsimp only [ProbOracleComp.runWith]
      simp only [ProbOracleComp.query, OracleComp.runWith_bind, OracleComp.runWith_query,
        OracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
      rfl
    | none =>
      dsimp only
      cases hlu : st.1.lookup w with
      | some y =>
        dsimp only [ProbOracleComp.runWith]
        simp only [OracleComp.runWith_pure, PMF.pure_map]
      | none =>
        dsimp only [ProbOracleComp.runWith]
        rw [OracleComp.runWith_bind, ProbOracleComp.sample_eq_liftLeft,
          OracleComp.runWith_sumHandler_liftLeft, OracleComp.runWith_memoryless,
          ← ProbComp.eval_eq_evalWith, ProbComp.eval_uniform]
        simp only [OracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, Function.comp_def,
          PMF.pure_map]
        rfl

private theorem exists_wordAdv_spendSig_bound (sys : WordTrapdoorPreimageSystem)
    {A : WordROMExtractedAdversary} (hA : IsOraclePPT encBits A) (n : ℕ) (ck : List Bool) :
    ∃ bound : ℕ, sysInvBound sys n ≤ bound ∧
      ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support →
        (A n (AnonymousToken.encWordPair (pk, ck))).QueriesSatisfy fun q =>
          (reqToSpendDefault
            (AnonymousToken.Conservation.wordRequestDecoder.decode q.2)).signature.length ≤
            bound := by
  obtain ⟨cA, dA, hqA⟩ := IsOraclePPTOn.query_bounds hA
  obtain ⟨keyC, keyD, hkey⟩ := invTable_len_of_keyGen (sys := sys)
  have hSig :
      ComputableInPolyTime
        (fun w =>
          (reqToSpendDefault (AnonymousToken.Conservation.wordRequestDecoder.decode w)).signature)
        encBits encBits :=
    AnonymousToken.Conservation.encSpendRequest_signature_polyTime
      (computableInPolyTime_reqToSpendDefault.comp
        AnonymousToken.Conservation.wordRequestDecoder.computableInPolyTime)
  obtain ⟨sigBoundFn, hSigPoly, hSigLe⟩ := hSig.polyBounded_length
  obtain ⟨cs, ds, hSigLen⟩ := polynomiallyBounded_iff_le.mp hSigPoly
  let qBound : ℕ :=
    cA * (2 * n + 1 + (2 * (keyC * (n + 1) ^ keyD) + 1 + ck.length) + 1) ^ dA
  refine ⟨max (sysInvBound sys n) (cs * (qBound + 1) ^ ds), le_max_left _ _, fun pk sk hkeys => ?_⟩
  refine ProbOracleComp.QueriesSatisfy.mono (hqA (n, AnonymousToken.encWordPair (pk, ck))).2 ?_
  intro q hq
  have hpk : pk.length ≤ keyC * (n + 1) ^ keyD := hkey n (pk, sk) hkeys
  have hinLen :
      (encProd encUnary encBits (n, AnonymousToken.encWordPair (pk, ck))).length ≤
        2 * n + 1 + (2 * (keyC * (n + 1) ^ keyD) + 1 + ck.length) := by
    simp only [length_encProd, encUnary_apply, List.length_replicate,
      AnonymousToken.encWordPair, encBits_apply]
    omega
  have hqLen : q.2.length ≤ qBound :=
    hq.trans (Nat.mul_le_mul_left cA (Nat.pow_le_pow_left (Nat.add_le_add_right hinLen 1) dA))
  have hs := (hSigLe q.2).trans (hSigLen _)
  simp only [encBits_apply] at hs
  have hsBound :
      (reqToSpendDefault
        (AnonymousToken.Conservation.wordRequestDecoder.decode q.2)).signature.length ≤
        cs * (qBound + 1) ^ ds :=
    hs.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (Nat.add_le_add_right hqLen 1) ds))
  exact hsBound.trans (le_max_right _ _)

private theorem runWith_map_of_queriesSatisfy {Query : Type} {spec : Query → Type}
    {S₁ S₂ α : Type}
    (h₁ : (q : Query) → S₁ → PMF (spec q × S₁))
    (h₂ : (q : Query) → S₂ → PMF (spec q × S₂))
    (Inv : S₁ → Prop) (f : S₁ → S₂) (QPred : Query → Prop)
    (hstep : ∀ q s₁, QPred q → Inv s₁ →
      (h₁ q s₁).map (fun p => (p.1, f p.2)) = h₂ q (f s₁) ∧
      ∀ a s₁', (a, s₁') ∈ (h₁ q s₁).support → Inv s₁')
    {prog : ProbOracleComp spec α}
    (hQ : prog.QueriesSatisfy QPred)
    {s₁ : S₁} (hs₁ : Inv s₁) :
    (ProbOracleComp.runWith h₁ prog s₁).map (fun p => (p.1, f p.2)) =
      ProbOracleComp.runWith h₂ prog (f s₁) := by
  induction prog using OracleComp.induction generalizing s₁ with
  | pure a =>
    simp [ProbOracleComp.runWith, PMF.pure_map]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      have hQ' :
          OracleComp.QueriesSatisfy (spec := probOracleSpec spec)
            (Sum.elim (fun _ => True) QPred)
            (PFunctor.FreeM.liftBind (Sum.inl m) cont) := hQ
      rw [OracleComp.QueriesSatisfy.liftBind_iff] at hQ'
      have hcont := hQ'.2
      change (ProbOracleComp.runWith h₁
          (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont) s₁).map
          (fun p => (p.1, f p.2)) =
        ProbOracleComp.runWith h₂
          (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont) (f s₁)
      rw [ProbOracleComp.runWith, OracleComp.runWith_freeMBind, OracleComp.runWith_query,
        OracleComp.sumHandler_inl]
      rw [ProbOracleComp.runWith, OracleComp.runWith_freeMBind, OracleComp.runWith_query,
        OracleComp.sumHandler_inl]
      simp only [PMF.map_bind, PMF.bind_map, Function.comp_def]
      refine congrArg (PMF.bind (ProbComp.unifOracle m)) (funext fun a => ?_)
      exact ih a (hcont a) hs₁
    | inr wq =>
      have hQ' :
          OracleComp.QueriesSatisfy (spec := probOracleSpec spec)
            (Sum.elim (fun _ => True) QPred)
            (PFunctor.FreeM.liftBind (Sum.inr wq) cont) := hQ
      rw [OracleComp.QueriesSatisfy.liftBind_iff] at hQ'
      rcases hQ' with ⟨hQwq, hcont⟩
      obtain ⟨hmap, hinv⟩ := hstep wq s₁ hQwq hs₁
      change (ProbOracleComp.runWith h₁
          (PFunctor.FreeM.bind (OracleComp.query (Sum.inr wq)) cont) s₁).map
          (fun p => (p.1, f p.2)) =
        ProbOracleComp.runWith h₂
          (PFunctor.FreeM.bind (OracleComp.query (Sum.inr wq)) cont) (f s₁)
      rw [ProbOracleComp.runWith, OracleComp.runWith_freeMBind, OracleComp.runWith_query,
        OracleComp.sumHandler_inr, PMF.map_bind]
      rw [ProbOracleComp.runWith, OracleComp.runWith_freeMBind, OracleComp.runWith_query,
        OracleComp.sumHandler_inr, ← hmap, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
      exact ih x.1 (hcont x.1) (hinv x.1 x.2 hx)

private def filterGoodBitCache {Q : Type} {tLen : ℕ} (parse : List Bool → Option Q)
    (cache : List (List Bool × BitString tLen)) : List (Q × BitString tLen) :=
  filterGoodCache parse id cache

private def filterBadBitCache {Q : Type} {tLen : ℕ} (parse : List Bool → Option Q)
    (cache : List (List Bool × BitString tLen)) : List (List Bool × BitString tLen) :=
  filterBadCache parse id cache

private theorem lookup_filterGoodBitCache {Q : Type} [DecidableEq Q] {tLen : ℕ}
    (parse : List Bool → Option Q) (encodeQ : Q ↪ List Bool)
    (hparse : ∀ w q, parse w = some q ↔ w = encodeQ q)
    (cache : List (List Bool × BitString tLen)) (q : Q) :
    (filterGoodBitCache parse cache).lookup q = cache.lookup (encodeQ q) := by
  simpa [filterGoodBitCache] using lookup_filterGoodCache parse encodeQ hparse id cache q

private theorem lookup_filterBadBitCache {Q : Type} {tLen : ℕ}
    (parse : List Bool → Option Q) (cache : List (List Bool × BitString tLen))
    {w : List Bool} (hw : parse w = none) :
    (filterBadBitCache parse cache).lookup w = cache.lookup w := by
  simpa [filterBadBitCache] using lookup_filterBadCache parse id cache hw

private theorem lookupOrSampleTarget_map_split {Q : Type} [DecidableEq Q] (tLen : ℕ)
    (parse : List Bool → Option Q) (embed : Q ↪ List Bool)
    (hiff : ∀ w q, parse w = some q ↔ w = embed q)
    (roCache : List (List Bool × BitString tLen)) (w : List Bool) :
    match parse w with
    | some q =>
      (ProbComp.eval (lookupOrSampleTarget w roCache)).map
        (fun yr => (yr.1, (filterGoodBitCache parse yr.2, filterBadBitCache parse yr.2))) =
      (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen) q
        (filterGoodBitCache parse roCache))).map
        (fun yg => (yg.1, (yg.2, filterBadBitCache parse roCache)))
    | none =>
      (ProbComp.eval (lookupOrSampleTarget w roCache)).map
        (fun yr => (yr.1, (filterGoodBitCache parse yr.2, filterBadBitCache parse yr.2))) =
      (match (filterBadBitCache parse roCache).lookup w with
       | some y => PMF.pure (y, (filterGoodBitCache parse roCache,
           filterBadBitCache parse roCache))
       | none => (Probability.PMF.uniformOfFintype (BitString tLen)).map fun y =>
           (y, (filterGoodBitCache parse roCache,
             (w, y) :: filterBadBitCache parse roCache))) := by
  have hluEq :
      @List.lookup _ _ (@instBEqOfDecidableEq _ inferInstance) w roCache = roCache.lookup w :=
    List.lookup_beq_congr (@instBEqOfDecidableEq (List Bool) inferInstance)
      List.instBEq w roCache
  cases hp : parse w with
  | some q =>
    dsimp only
    rw [lookupOrSampleTarget, lookupOrSampleTarget, hluEq,
      lookup_filterGoodBitCache parse embed hiff]
    rw [← (hiff w q).mp hp]
    cases hlu : roCache.lookup w with
    | some y =>
      simp [ProbComp.eval_pure, PMF.pure_map]
    | none =>
      simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        PMF.map_bind, PMF.pure_map, filterGoodBitCache, filterBadBitCache,
        filterGoodCache, filterBadCache, List.filterMap_cons, hp, Option.map_some,
        Option.isNone_some, Bool.false_eq_true, ↓reduceIte, id_eq]
  | none =>
    dsimp only
    rw [lookupOrSampleTarget, hluEq, lookup_filterBadBitCache parse roCache hp]
    cases hlu : roCache.lookup w with
    | some y =>
      simp [ProbComp.eval_pure, PMF.pure_map]
    | none =>
      simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        PMF.map_bind, PMF.pure_map, filterGoodBitCache, filterBadBitCache,
        filterGoodCache, filterBadCache, List.filterMap_cons, hp, Option.map_none,
        Option.isNone_none, ↓reduceIte]
      rfl

private def WordRoCacheInv (tLen : ℕ) (roCache : List (List Bool × List Bool)) : Prop :=
  ∀ e ∈ roCache, e.2.length = tLen

private theorem lookupOrSampleWord_support_eq {tLen : ℕ} {q : List Bool}
    {cache : List (List Bool × List Bool)} (hinv : WordRoCacheInv tLen cache)
    {y : List Bool} {cache' : List (List Bool × List Bool)}
    (hsupp : (y, cache') ∈ (lookupOrSampleWord tLen q cache).eval.support) :
    y.length = tLen ∧ WordRoCacheInv tLen cache' := by
  rw [lookupOrSampleWord, ProbComp.eval_memoize] at hsupp
  exact RandomOracle.memoize_invariant _ (fun _ (value : List Bool) => value.length = tLen)
    q cache hinv (fun _ => support_sampleList_length) (y, cache') hsupp

private def WordInvCacheInv (tLen bound : ℕ)
    (invCache : List (List Bool × Option (List Bool))) : Prop :=
  ∀ e ∈ invCache, e.1.length = tLen ∧ ∀ x, e.2 = some x → x.length ≤ bound

private theorem lookup_map_bitStringInvCache (tLen bound : ℕ)
    (invCache : List (List Bool × Option (List Bool))) {yWord : List Bool}
    (hy : yWord.length = tLen) (hInv : WordInvCacheInv tLen bound invCache) :
    (invCache.map fun p => (BitString.ofList tLen p.1, clipPreimageWord bound p.2)).lookup
        (BitString.ofList tLen yWord) =
      (invCache.lookup yWord).map (clipPreimageWord bound) := by
  induction invCache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have hkLen : k.length = tLen := (hInv (k, v) List.mem_cons_self).1
    have htl : WordInvCacheInv tLen bound tl :=
      fun e he => hInv e (List.mem_cons_of_mem _ he)
    simp only [List.map_cons, List.lookup_cons]
    by_cases heq : k = yWord
    · subst heq
      simp only [beq_self_eq_true, Option.map_some]
    · have h1 : (yWord == k) = false := beq_false_of_ne (Ne.symm heq)
      have h2 : (BitString.ofList tLen yWord == BitString.ofList tLen k) = false := by
        rw [beq_eq_false_iff_ne]
        intro hof
        have hfn := congrArg List.ofFn hof
        rw [BitString.ofFn_ofList hy, BitString.ofFn_ofList hkLen] at hfn
        exact heq hfn.symm
      rw [h1, h2]
      exact ih htl

private theorem eval_runWith_toTyped {Digest State : Type}
    (digestEncoding : Digest ↪ List Bool) (A : WordROMExtractedAdversary) (n : ℕ)
    (ck pk : List Bool)
    (outer :
      (q : AnonymousToken.Conservation.Request (List Bool) (List Bool) (List Bool)
          (List Bool) (List Bool) ⊕ List Bool) →
        State → PMF (((fun _ => Option (List Bool)) ⊕ₒ fun _ => Digest) q × State))
    (s₀ : State) :
    ProbOracleComp.runWith outer (A.toTyped digestEncoding n ck pk) s₀ =
      ProbOracleComp.runWith
        (fun q st =>
          match q with
          | (true, w) => (outer (Sum.inr w) st).map fun yd => (digestEncoding yd.1, yd.2)
          | (false, w) =>
            (outer (Sum.inl (AnonymousToken.Conservation.wordRequestDecoder.decode w)) st).map
              fun rs => (encOption encBits rs.1, rs.2))
        (A n (AnonymousToken.encWordPair (pk, ck))) s₀ := by
  dsimp only [WordROMExtractedAdversary.toTyped]
  rw [ProbOracleComp.runWith_simulate]
  congr 1
  funext ⟨isHash, w⟩ st
  cases isHash <;> rfl

end Cslib.Crypto.UOV.HashAndSign
