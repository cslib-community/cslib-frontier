/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Messaging.TreeKEM
import CslibFrontier.Crypto.Computational.PseudorandomFunction.ToPRG
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# IETF MLS Epoch Key Schedule and Group Session

Formalization of the IETF Messaging Layer Security (MLS) epoch key schedule and group session
execution after [RFC9420], connecting `TreeKEM` commit secrets, previous `init_secret`, and
`GroupContext` into `joiner_secret`, `epoch_secret`, `application_secret`, `confirmation_key`, and
next `init_secret`.

Scope: correctness and algebraic binding are proved on typed records (`GroupContext`,
`EpochSecrets`, `MLSSchedule`, `MLSGroupState`), while epoch Forward Secrecy, end-to-end
TreeKEM + MLS PCS healing, and computational group-context domain separation are proved on the
corresponding word-level `ProbComp` games under passive epoch-boundary compromise and honest
healing commits. PSK injection, external commits, confirmation-tag MAC verification, and Welcome
messages of [RFC9420] are out of scope.

## References

* [R. Barnes, B. Beurdouche, R. Robert, J. Millican, E. Omara, K. Cohn-Gordon, *The Messaging
  Layer Security (MLS) Protocol*][RFC9420], RFC 9420, July 2023.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Messaging.MLS

open Cslib.Crypto Cslib.Crypto.Encryption Cslib.Crypto.Protocols.Messaging.TreeKEM
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### MLS Group Context, Key Schedule, and Session State -/

/-- MLS `GroupContext` binding group identity, epoch counter, ratchet-tree hash, and confirmed
transcript hash (after [RFC9420]). -/
@[ext]
structure GroupContext (GroupId TreeHash TranscriptHash : Type) where
  /-- Unique identifier of the MLS group. -/
  groupId : GroupId
  /-- Monotonically increasing epoch counter. -/
  epoch : ℕ
  /-- Hash commitment to the current ratchet tree. -/
  treeHash : TreeHash
  /-- Running hash of the confirmed commit transcript. -/
  confirmedTranscriptHash : TranscriptHash
  deriving DecidableEq

/-- Complete set of intermediate and output secrets derived during one MLS epoch ([RFC9420]). -/
structure EpochSecrets (Key : Type) where
  /-- Joiner secret combining previous `init_secret` and TreeKEM `commit_secret`. -/
  joinerSecret : Key
  /-- Epoch secret binding `joiner_secret` to `GroupContext` (erased after expansion). -/
  epochSecret : Key
  /-- Application secret used to encrypt group messages in this epoch. -/
  applicationSecret : Key
  /-- Confirmation key used to authenticate the commit transcript. -/
  confirmationKey : Key
  /-- Next epoch's `init_secret` carried forward across the epoch boundary. -/
  nextInitSecret : Key

/-- Deterministic MLS epoch key schedule parameterized by key and context types ([RFC9420]). -/
structure MLSSchedule (Key Context : Type) where
  /-- Combine previous `init_secret` and TreeKEM `commit_secret` into `joiner_secret`. -/
  extractJoiner : Key → Key → Key
  /-- Bind `joiner_secret` and `GroupContext` into `epoch_secret`. -/
  extractEpoch : Key → Context → Key
  /-- Derive `application_secret` from `epoch_secret`. -/
  deriveApplication : Key → Key
  /-- Derive `confirmation_key` from `epoch_secret`. -/
  deriveConfirmation : Key → Key
  /-- Derive next epoch's `init_secret` from `epoch_secret`. -/
  deriveNextInit : Key → Key

namespace MLSSchedule

variable {Key Context : Type}

/-- Evaluate one full epoch of the MLS key schedule from `(prevInitSecret, commitSecret, ctx)`. -/
def deriveEpoch (sched : MLSSchedule Key Context) (prevInitSecret commitSecret : Key)
    (ctx : Context) : EpochSecrets Key :=
  let joiner := sched.extractJoiner prevInitSecret commitSecret
  let epochSec := sched.extractEpoch joiner ctx
  ⟨joiner, epochSec, sched.deriveApplication epochSec, sched.deriveConfirmation epochSec,
    sched.deriveNextInit epochSec⟩

/-- `joinerSecret` field of `deriveEpoch`. -/
@[simp, scoped grind =]
theorem deriveEpoch_joinerSecret (sched : MLSSchedule Key Context)
    (prevInit commitSec : Key) (ctx : Context) :
    (sched.deriveEpoch prevInit commitSec ctx).joinerSecret =
      sched.extractJoiner prevInit commitSec := rfl

/-- `epochSecret` field of `deriveEpoch`. -/
@[simp, scoped grind =]
theorem deriveEpoch_epochSecret (sched : MLSSchedule Key Context)
    (prevInit commitSec : Key) (ctx : Context) :
    (sched.deriveEpoch prevInit commitSec ctx).epochSecret =
      sched.extractEpoch (sched.extractJoiner prevInit commitSec) ctx := rfl

/-- `applicationSecret` field of `deriveEpoch`. -/
@[simp, scoped grind =]
theorem deriveEpoch_applicationSecret (sched : MLSSchedule Key Context)
    (prevInit commitSec : Key) (ctx : Context) :
    (sched.deriveEpoch prevInit commitSec ctx).applicationSecret =
      sched.deriveApplication (sched.extractEpoch (sched.extractJoiner prevInit commitSec) ctx) :=
  rfl

/-- `confirmationKey` field of `deriveEpoch`. -/
@[simp, scoped grind =]
theorem deriveEpoch_confirmationKey (sched : MLSSchedule Key Context)
    (prevInit commitSec : Key) (ctx : Context) :
    (sched.deriveEpoch prevInit commitSec ctx).confirmationKey =
      sched.deriveConfirmation (sched.extractEpoch (sched.extractJoiner prevInit commitSec) ctx) :=
  rfl

/-- `nextInitSecret` field of `deriveEpoch`. -/
@[simp, scoped grind =]
theorem deriveEpoch_nextInitSecret (sched : MLSSchedule Key Context)
    (prevInit commitSec : Key) (ctx : Context) :
    (sched.deriveEpoch prevInit commitSec ctx).nextInitSecret =
      sched.deriveNextInit (sched.extractEpoch (sched.extractJoiner prevInit commitSec) ctx) :=
  rfl

end MLSSchedule

/-- Persistent MLS group state held across epoch boundaries (after [RFC9420]): stores the ratchet
tree, `GroupContext`, carried `init_secret`, and derived epoch keys while erasing `joiner_secret`
and `epoch_secret`. -/
structure MLSGroupState (h : ℕ) (PK SK Secret GroupId TreeHash TranscriptHash : Type) where
  /-- Current TreeKEM ratchet tree. -/
  tree : RatchetTree h PK SK Secret
  /-- Current MLS `GroupContext`. -/
  context : GroupContext GroupId TreeHash TranscriptHash
  /-- Carried `init_secret` for deriving the next epoch. -/
  initSecret : Secret
  /-- Active `application_secret` for the current epoch. -/
  currentAppSecret : Secret
  /-- Active `confirmation_key` for the current epoch. -/
  currentConfirmationKey : Secret

section GroupSession

variable {h : ℕ} {PK SK CT Secret GroupId TreeHash TranscriptHash : Type}

/-- Execute an MLS commit epoch: run `treeKEMCreateCommit`, advance `GroupContext.epoch`, evaluate
`sched.deriveEpoch`, and erase intermediate `joinerSecret` and `epochSecret` in the new state. -/
def mlsCommitEpoch (S : TreeKEMScheme PK SK CT Secret)
    (sched : MLSSchedule Secret (GroupContext GroupId TreeHash TranscriptHash))
    (st : MLSGroupState h PK SK Secret GroupId TreeHash TranscriptHash)
    (sender : LeafIndex h) (s0 : Secret) (nextTreeHash : TreeHash)
    (nextTranscriptHash : TranscriptHash) :
    ProbComp (MLSGroupState h PK SK Secret GroupId TreeHash TranscriptHash ×
      TreeCommit h PK CT Secret × GroupContext GroupId TreeHash TranscriptHash) := do
  let (newTree, commit) ← treeKEMCreateCommit S st.tree sender s0
  let nextCtx : GroupContext GroupId TreeHash TranscriptHash :=
    ⟨st.context.groupId, st.context.epoch + 1, nextTreeHash, nextTranscriptHash⟩
  let sec := sched.deriveEpoch st.initSecret commit.commitSecret nextCtx
  let nextSt : MLSGroupState h PK SK Secret GroupId TreeHash TranscriptHash :=
    ⟨newTree, nextCtx, sec.nextInitSecret, sec.applicationSecret, sec.confirmationKey⟩
  return (nextSt, commit, nextCtx)

/-- Process an incoming MLS commit as active member `member`, recovering `commitSecret` via
`treeKEMProcessCommit` and evaluating `sched.deriveEpoch` under `nextCtx`. -/
def mlsProcessCommit (S : TreeKEMScheme PK SK CT Secret)
    (sched : MLSSchedule Secret (GroupContext GroupId TreeHash TranscriptHash))
    (st : MLSGroupState h PK SK Secret GroupId TreeHash TranscriptHash)
    (member : LeafIndex h) (upd : UpdatePath h PK CT)
    (nextCtx : GroupContext GroupId TreeHash TranscriptHash) :
    Option (EpochSecrets Secret) :=
  (treeKEMProcessCommit S st.tree member upd).map fun commitSec =>
    sched.deriveEpoch st.initSecret commitSec nextCtx

/-- **End-to-End MLS Group Session Agreement**: if `S` is a correct `TreeKEMScheme` and `st.tree`
satisfies `TreeInvariant S`, then every active non-sender member processing a commit produced by
`mlsCommitEpoch` derives the exact same `applicationSecret`, `confirmationKey`, and
`nextInitSecret` as the committing member, and the updated tree preserves `TreeInvariant S`. -/
theorem mlsCommitEpoch_group_agreement {S : TreeKEMScheme PK SK CT Secret}
    {sched : MLSSchedule Secret (GroupContext GroupId TreeHash TranscriptHash)}
    {st : MLSGroupState h PK SK Secret GroupId TreeHash TranscriptHash}
    (hS : S.Correct) (hinv : TreeInvariant S st.tree)
    (sender member : LeafIndex h) (hne : sender ≠ member)
    (hact : (st.tree.node (leafPos member)).isBlank = false)
    (s0 : Secret) (nextTreeHash : TreeHash) (nextTranscriptHash : TranscriptHash)
    {nextSt : MLSGroupState h PK SK Secret GroupId TreeHash TranscriptHash}
    {commit : TreeCommit h PK CT Secret}
    {nextCtx : GroupContext GroupId TreeHash TranscriptHash}
    (hcomm : (nextSt, commit, nextCtx) ∈ (ProbComp.eval
      (mlsCommitEpoch S sched st sender s0 nextTreeHash nextTranscriptHash)).support) :
    (∃ sec, mlsProcessCommit S sched st member commit.updatePath nextCtx = some sec ∧
      sec.applicationSecret = nextSt.currentAppSecret ∧
      sec.confirmationKey = nextSt.currentConfirmationKey ∧
      sec.nextInitSecret = nextSt.initSecret) ∧
    nextSt.context.epoch = st.context.epoch + 1 ∧
    TreeInvariant S nextSt.tree := by
  simp only [mlsCommitEpoch, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hcomm
  obtain ⟨⟨newTree, comm⟩, htk, rfl, rfl, rfl⟩ := hcomm
  obtain ⟨hproc, hinvNext⟩ := treeKEM_group_key_agreement hS hinv sender member hne hact s0 htk
  refine ⟨⟨sched.deriveEpoch st.initSecret commit.commitSecret _, ?_, rfl, rfl, rfl⟩, rfl, hinvNext⟩
  simp only [mlsProcessCommit, hproc, Option.map_some]

/-- **Algebraic Group-Context Binding**: when `extractEpoch` is injective in the context and
`deriveApplication` is injective, distinct `GroupContext`s always yield distinct
`applicationSecret`s. -/
theorem mls_groupContext_binding_of_injective {Key Context : Type}
    (sched : MLSSchedule Key Context)
    (hctxInj : ∀ joiner, Function.Injective (sched.extractEpoch joiner))
    (happInj : Function.Injective sched.deriveApplication)
    (prevInit commitSec : Key) {ctx₁ ctx₂ : Context} (hne : ctx₁ ≠ ctx₂) :
    (sched.deriveEpoch prevInit commitSec ctx₁).applicationSecret ≠
      (sched.deriveEpoch prevInit commitSec ctx₂).applicationSecret := by
  intro heq
  exact hne (hctxInj _ (happInj heq))

end GroupSession

/-! ### Computational MLS Epoch Forward Secrecy, TreeKEM+MLS PCS Healing, and Context Separation -/

/-- Three pairwise distinct 2-bit labels for expanding `epoch_secret` into
`(application_secret, confirmation_key, next_init_secret)`. -/
def mlsExpandTags : Fin 3 ↪ BitString 2 where
  toFun
    | ⟨0, _⟩ => BitString.ofList 2 [false, false]
    | ⟨1, _⟩ => BitString.ofList 2 [false, true]
    | ⟨2, _⟩ => BitString.ofList 2 [true, false]
  inj' := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

/-- Single-point context embedding for binding a fixed `ctxLen n`-bit `GroupContext` encoding. -/
def singleCtxTag {ctxLen : ℕ} (ctx : List Bool) : Fin 1 ↪ BitString ctxLen where
  toFun _ := BitString.ofList ctxLen ctx
  inj' := fun a b _ => Subsingleton.elim a b

/-- Two-point context embedding for two distinct `ctxLen n`-bit `GroupContext` encodings. -/
def pairCtxTags {ctxLen : ℕ} (ctx₁ ctx₂ : List Bool)
    (h1 : ctx₁.length = ctxLen) (h2 : ctx₂.length = ctxLen) (hne : ctx₁ ≠ ctx₂) :
    Fin 2 ↪ BitString ctxLen where
  toFun
    | ⟨0, _⟩ => BitString.ofList ctxLen ctx₁
    | ⟨1, _⟩ => BitString.ofList ctxLen ctx₂
  inj' := by
    intro a b h
    have hneBit : BitString.ofList ctxLen ctx₁ ≠ BitString.ofList ctxLen ctx₂ := fun heq =>
      hne (by rw [← BitString.ofFn_ofList h1, ← BitString.ofFn_ofList h2, heq])
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h hneBit
    · exact absurd h.symm hneBit
    · rfl

/-- Encoding of the MLS epoch Forward Secrecy view
`(confirmationKey, (nextInitSecret, challengeAppSecret))`. -/
abbrev encMLSEpochFSView : List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Encoding of the end-to-end TreeKEM + MLS PCS healing view
`(prevInitSecret, (leakedTreeSecret, (copathCts, (confirmationKey, (nextInitSecret,
challengeAppSecret)))))`. -/
abbrev encMLSPCSView :
    List Bool × List Bool × List (List Bool) × List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBits (encProd encBits (encProd (encList encBits)
    (encProd encBits (encProd encBits encBits))))

/-- Encoding of the MLS group-context separation view `(epochSecret₁, epochSecret₂)`. -/
abbrev encMLSContextSepView : List Bool × List Bool ↪ List Bool :=
  encProd encBits encBits

/-- MLS Epoch Forward Secrecy game: `epoch_secret` is erased after expansion, `(confirmationKey,
nextInitSecret)` are leaked, and `challengeAppSecret` is real (`false`) or uniform (`true`). -/
noncomputable def mlsEpochFSGame (expandKDF : List Bool → List Bool → List Bool)
    (useIdeal : Bool) (A : Distinguisher) (n : ℕ) : ProbComp Bool := do
  let epochSec ← BitString.sampleList n
  let confKey := expandKDF epochSec [false, true]
  let nextInit := expandKDF epochSec [true, false]
  if useIdeal then
    let appIdeal ← BitString.sampleList n
    A n (encMLSEpochFSView (confKey, (nextInit, appIdeal)))
  else
    A n (encMLSEpochFSView (confKey, (nextInit, expandKDF epochSec [false, false])))

/-- MLS Epoch Forward Secrecy real game (`useIdeal = false`). -/
noncomputable abbrev mlsEpochFSRealGame (expandKDF : List Bool → List Bool → List Bool)
    (A : Distinguisher) (n : ℕ) : ProbComp Bool :=
  mlsEpochFSGame expandKDF false A n

/-- MLS Epoch Forward Secrecy ideal game (`useIdeal = true`). -/
noncomputable abbrev mlsEpochFSIdealGame (expandKDF : List Bool → List Bool → List Bool)
    (A : Distinguisher) (n : ℕ) : ProbComp Bool :=
  mlsEpochFSGame expandKDF true A n

private noncomputable def mlsEpochFSPostproc (useIdeal : Bool) (A : Distinguisher) :
    Distinguisher := fun n triple => do
  let appSec := triple.take n
  let rest := triple.drop n
  if useIdeal then
    let appIdeal ← BitString.sampleList n
    A n (encMLSEpochFSView (rest.take n, (rest.drop n, appIdeal)))
  else
    A n (encMLSEpochFSView (rest.take n, (rest.drop n, appSec)))

private theorem isPPT_mlsEpochFSPostproc (useIdeal : Bool) {A : Distinguisher}
    (hA : IsPPT encBool A) : IsPPT encBool (mlsEpochFSPostproc useIdeal A) := by
  realize_ppt [mlsEpochFSPostproc]

private theorem prgFromPRF_mlsExpandTags_split {expandKDF : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = 2 → (expandKDF key query).length = key.length)
    {n : ℕ} {seed : List Bool} (hseed : seed.length = n) :
    let w := prgFromPRF expandKDF (fun _ => 3) (fun _ => 2) (fun _ => mlsExpandTags) seed
    w.take n = expandKDF seed [false, false] ∧
    (w.drop n).take n = expandKDF seed [false, true] ∧
    (w.drop n).drop n = expandKDF seed [true, false] := by
  have h0 : (expandKDF seed [false, false]).length = n := by
    simpa [hseed] using hlen seed [false, false] rfl
  have h1 : (expandKDF seed [false, true]).length = n := by
    simpa [hseed] using hlen seed [false, true] rfl
  have ht0 : List.ofFn (mlsExpandTags 0) = [false, false] := by decide
  have ht1 : List.ofFn (mlsExpandTags (Fin.succ 0)) = [false, true] := by decide
  have ht2 : List.ofFn (mlsExpandTags (Fin.succ (Fin.succ 0))) = [true, false] := by decide
  have hw : prgFromPRF expandKDF (fun _ => 3) (fun _ => 2) (fun _ => mlsExpandTags) seed =
      expandKDF seed [false, false] ++
        (expandKDF seed [false, true] ++ expandKDF seed [true, false]) := by
    rw [prgFromPRF, List.ofFn_succ, ht0, List.ofFn_succ, ht1, List.ofFn_succ, ht2, List.ofFn_zero]
    simp
  exact ⟨by rw [hw, List.take_left' h0], by rw [hw, List.drop_left' h0, List.take_left' h1],
    by rw [hw, List.drop_left' h0, List.drop_left' h1]⟩

private theorem eval_mlsEpochFSGame_eq_prg {expandKDF : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = 2 → (expandKDF key query).length = key.length)
    (useIdeal : Bool) (A : Distinguisher) (n : ℕ) :
    ProbComp.eval (mlsEpochFSGame expandKDF useIdeal A n) =
      distinguishingGame (generatorEnsemble (prgFromPRF expandKDF (fun _ => 3) (fun _ => 2)
        (fun _ => mlsExpandTags)) n) (mlsEpochFSPostproc useIdeal A n) := by
  cases useIdeal <;>
    (simp only [mlsEpochFSGame, mlsEpochFSPostproc, distinguishingGame_eq_bind, generatorEnsemble,
      Bool.false_eq_true, ↓reduceIte, pmf_norm, BitString.eval_sampleList]
     refine Probability.PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_
     obtain ⟨h0, h1, h2⟩ := prgFromPRF_mlsExpandTags_split hlen
       (BitString.length_of_mem_support_uniformList hseed)
     simp only [h0, h1, h2])

private theorem eval_mlsEpochFSPostproc_uniform_eq (A : Distinguisher) (n : ℕ) :
    distinguishingGame (BitString.uniformList (3 * n)) (mlsEpochFSPostproc false A n) =
      distinguishingGame (BitString.uniformList (3 * n)) (mlsEpochFSPostproc true A n) := by
  have hsplit {β : Type} (f : List Bool → List Bool → List Bool → PMF β) :
      (BitString.uniformList (3 * n)).bind (fun w =>
        f (w.take n) ((w.drop n).take n) ((w.drop n).drop n)) =
      (BitString.uniformList n).bind fun a => (BitString.uniformList n).bind fun b =>
        (BitString.uniformList n).bind fun c => f a b c := by
    rw [show 3 * n = n + (n + n) by omega, BitString.uniformList_bind_split n (n + n)
      (fun a rest => f a (rest.take n) (rest.drop n))]
    exact congrArg _ (funext fun a => BitString.uniformList_bind_split n n (fun b c => f a b c))
  simp only [distinguishingGame_eq_bind, mlsEpochFSPostproc, Bool.false_eq_true, ↓reduceIte,
    ProbComp.eval_bind, BitString.eval_sampleList, PMF.monad_bind_eq_bind]
  rw [hsplit (fun app conf next => ProbComp.eval (A n (encMLSEpochFSView (conf, (next, app))))),
    hsplit (fun _ conf next => (BitString.uniformList n).bind fun appIdeal =>
      ProbComp.eval (A n (encMLSEpochFSView (conf, (next, appIdeal))))), PMF.bind_const]
  pmf_swap

/-- **MLS Epoch Forward Secrecy**: under `PseudorandomFunctionOver (fun _ => 2) id expandKDF`,
erasing `epoch_secret` after expanding `(application_secret, confirmation_key, next_init_secret)`
ensures that compromising `(confirmation_key, next_init_secret)` yields negligible advantage on
`application_secret` against every uniform strict PPT distinguisher (`IsPPT encBool`). -/
theorem mls_epoch_forwardSecret {expandKDF : List Bool → List Bool → List Bool}
    (hexpand : PseudorandomFunctionOver (fun _ => 2) id expandKDF) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsEpochFSRealGame expandKDF A n))
      (fun A n => ProbComp.eval (mlsEpochFSIdealGame expandKDF A n))
      (IsPPT encBool) := by
  have hprg := indistinguishable_prgFromPRF hexpand (fun _ => mlsExpandTags)
    (ComputableInPolyTime.const _) ComputableInPolyTime.id'
  have hstep (b : Bool) : Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsEpochFSGame expandKDF b A n))
      (fun A n => distinguishingGame (BitString.uniformList (3 * n))
        (mlsEpochFSPostproc b A n)) (IsPPT encBool) := fun A hA =>
    (hprg _ (isPPT_mlsEpochFSPostproc b hA)).congr fun n => by
      simp only [id_eq]
      rw [eval_mlsEpochFSGame_eq_prg hexpand.length_eq b A n]
  have hmid : Game.Indistinguishable
      (fun A n => distinguishingGame (BitString.uniformList (3 * n))
        (mlsEpochFSPostproc false A n))
      (fun A n => distinguishingGame (BitString.uniformList (3 * n))
        (mlsEpochFSPostproc true A n)) (IsPPT encBool) := fun A _ =>
    negligible_zero.congr fun n => by
      dsimp only
      rw [eval_mlsEpochFSPostproc_uniform_eq, Game.advantage_self]
  exact ((hstep false).trans hmid).trans (hstep true).symm

/-! ### End-to-End TreeKEM + MLS Epoch PCS Healing -/

/-- End-to-end TreeKEM + MLS PCS healing game: compromises epoch `t`'s `(prevInitSecret,
leakedTreeSecret)`, executes an uncorrupted `m`-copath TreeKEM commit encrypting `freshLeaf` across
`m` copath KEM public keys, runs the MLS epoch key schedule bound to `ctxBits n`, leaks
`(confirmationKey, nextInitSecret)`, and challenges epoch `(t + 1)`'s `applicationSecret` (real if
`useIdeal = false`, uniform if `useIdeal = true`). -/
noncomputable def mlsTreeKEMPCSGame (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) (useIdeal : Bool) (A : Distinguisher) (n : ℕ) : ProbComp Bool := do
  let prevInit ← BitString.sampleList n
  let leakedTree ← BitString.sampleList n
  let freshLeaf ← BitString.sampleList n
  let copathCts ← sampleCopathEncryptions keyGen encaps n freshLeaf m 0
  let joinerSec := BitString.listXor n [prevInit, treeKDF freshLeaf [true, false]]
  let epochSec := ctxKDF joinerSec (ctxBits n)
  let confKey := expandKDF epochSec [false, true]
  let nextInit := expandKDF epochSec [true, false]
  if useIdeal then
    let appIdeal ← BitString.sampleList n
    A n (encMLSPCSView (prevInit, (leakedTree, (copathCts, (confKey, (nextInit, appIdeal))))))
  else
    A n (encMLSPCSView (prevInit, (leakedTree, (copathCts,
      (confKey, (nextInit, expandKDF epochSec [false, false]))))))

/-- End-to-end TreeKEM + MLS PCS real game (`useIdeal = false`). -/
noncomputable abbrev mlsTreeKEMPCSRealGame (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) (A : Distinguisher) (n : ℕ) : ProbComp Bool :=
  mlsTreeKEMPCSGame m keyGen encaps treeKDF ctxKDF expandKDF ctxBits false A n

/-- End-to-end TreeKEM + MLS PCS ideal game (`useIdeal = true`). -/
noncomputable abbrev mlsTreeKEMPCSIdealGame (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) (A : Distinguisher) (n : ℕ) : ProbComp Bool :=
  mlsTreeKEMPCSGame m keyGen encaps treeKDF ctxKDF expandKDF ctxBits true A n

/-- Explicit PPT reduction lifting an MLS PCS distinguisher into a `TreeKEM` PCS distinguisher. -/
noncomputable def mlsToTreeKEMDistinguisher
    (ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) (useIdeal : Bool) (A : Distinguisher) :
    Distinguisher := fun n treeView => do
  let leakedTree := undelimit treeView
  let rest := dropDelimited treeView
  let copathEnc := undelimit rest
  let commitSec := dropDelimited rest
  let prevInit ← BitString.sampleList n
  let epochSec := ctxKDF (BitString.listXor n [prevInit, commitSec]) (ctxBits n)
  let confKey := expandKDF epochSec [false, true]
  let nextInit := expandKDF epochSec [true, false]
  if useIdeal then
    let appIdeal ← BitString.sampleList n
    A n (encProd encBits (encProd encBits (encProd encBits (encProd encBits (encProd encBits
      encBits)))) (prevInit, (leakedTree, (copathEnc, (confKey, (nextInit, appIdeal))))))
  else
    A n (encProd encBits (encProd encBits (encProd encBits (encProd encBits (encProd encBits
      encBits)))) (prevInit, (leakedTree, (copathEnc,
        (confKey, (nextInit, expandKDF epochSec [false, false]))))))

/-- `mlsToTreeKEMDistinguisher` is uniform strict PPT whenever `ctxKDF`, `expandKDF`, `ctxBits`,
and `A` are. -/
theorem isPPT_mlsToTreeKEMDistinguisher
    {ctxKDF expandKDF : List Bool → List Bool → List Bool} {ctxBits : ℕ → List Bool}
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxBits : ComputableInPolyTime ctxBits encUnary encBits)
    (useIdeal : Bool) {A : Distinguisher} (hA : IsPPT encBool A) :
    IsPPT encBool (mlsToTreeKEMDistinguisher ctxKDF expandKDF ctxBits useIdeal A) := by
  realize_ppt [mlsToTreeKEMDistinguisher]

private noncomputable def mlsCtxPostproc (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (expandKDF : List Bool → List Bool → List Bool)
    (useIdeal : Bool) (A : Distinguisher) : Distinguisher := fun n epochSec => do
  let prevInit ← BitString.sampleList n
  let leakedTree ← BitString.sampleList n
  let freshLeaf ← BitString.sampleList n
  let copathCts ← sampleCopathEncryptions keyGen encaps n freshLeaf m 0
  let confKey := expandKDF epochSec [false, true]
  let nextInit := expandKDF epochSec [true, false]
  if useIdeal then
    let appIdeal ← BitString.sampleList n
    A n (encMLSPCSView (prevInit, (leakedTree, (copathCts, (confKey, (nextInit, appIdeal))))))
  else
    A n (encMLSPCSView (prevInit, (leakedTree, (copathCts,
      (confKey, (nextInit, expandKDF epochSec [false, false]))))))

private theorem isPPT_mlsCtxPostproc (m : ℕ)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {expandKDF : List Bool → List Bool → List Bool}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (useIdeal : Bool) {A : Distinguisher} (hA : IsPPT encBool A) :
    IsPPT encBool (mlsCtxPostproc m keyGen encaps expandKDF useIdeal A) := by
  have _ := isPPTOn_sampleCopathEncryptions hkeyGen hencaps 0 m
  realize_ppt [mlsCtxPostproc]

/-- Explicit PPT reduction wrapping the MLS Epoch FS game into the post-TreeKEM/post-context
MLS PCS hybrid. -/
noncomputable def mlsPostTreeKEMToFSDistinguisher (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (A : Distinguisher) : Distinguisher := fun n fsView => do
  let confKey := undelimit fsView
  let rest := dropDelimited fsView
  let nextInit := undelimit rest
  let appSec := dropDelimited rest
  let prevInit ← BitString.sampleList n
  let leakedTree ← BitString.sampleList n
  let freshLeaf ← BitString.sampleList n
  let copathCts ← sampleCopathEncryptions keyGen encaps n freshLeaf m 0
  A n (encMLSPCSView (prevInit, (leakedTree, (copathCts, (confKey, (nextInit, appSec))))))

/-- `mlsPostTreeKEMToFSDistinguisher` is uniform strict PPT. -/
theorem isPPT_mlsPostTreeKEMToFSDistinguisher (m : ℕ)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    {A : Distinguisher} (hA : IsPPT encBool A) :
    IsPPT encBool (mlsPostTreeKEMToFSDistinguisher m keyGen encaps A) := by
  have _ := isPPTOn_sampleCopathEncryptions hkeyGen hencaps 0 m
  realize_ppt [mlsPostTreeKEMToFSDistinguisher]

private theorem eval_treeKEMReal_mlsToTreeKEM (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) (useIdeal : Bool) (A : Distinguisher) (n : ℕ) :
    ProbComp.eval (treeKEMPCSRealGame keyGen encaps m treeKDF
      (mlsToTreeKEMDistinguisher ctxKDF expandKDF ctxBits useIdeal A) n) =
      ProbComp.eval (mlsTreeKEMPCSGame m keyGen encaps treeKDF ctxKDF expandKDF
        ctxBits useIdeal A n) := by
  cases useIdeal <;>
    (simp only [treeKEMPCSRealGame, treeKEMHybridGame, mlsToTreeKEMDistinguisher, mlsTreeKEMPCSGame,
      encTreeKEMPCSView, encMLSPCSView, encProd_apply, encBits_apply, undelimit_delimit_append,
      dropDelimited_delimit_append, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
      BitString.eval_sampleList]
     pmf_swap)

private theorem eval_treeKEMIdeal_mlsToTreeKEM_eq_prg (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    {ctxLen : ℕ → ℕ} {ctxBits : ℕ → List Bool} (hctxLen : ∀ n, (ctxBits n).length = ctxLen n)
    (useIdeal : Bool) (A : Distinguisher) (n : ℕ) :
    ProbComp.eval (treeKEMPCSIdealGame keyGen encaps m treeKDF
      (mlsToTreeKEMDistinguisher ctxKDF expandKDF ctxBits useIdeal A) n) =
      distinguishingGame (generatorEnsemble (prgFromPRF ctxKDF (fun _ => 1) ctxLen
        (fun k => singleCtxTag (ctxBits k))) n)
        (mlsCtxPostproc m keyGen encaps expandKDF useIdeal A n) := by
  have htag : List.ofFn (singleCtxTag (ctxBits n) 0) = ctxBits n :=
    BitString.ofFn_ofList (hctxLen n)
  have hprgEq (seed : List Bool) (hseed : seed.length = n) :
      prgFromPRF ctxKDF (fun _ => 1) ctxLen (fun k => singleCtxTag (ctxBits k)) seed =
        ctxKDF seed (ctxBits n) := by
    rw [prgFromPRF, hseed, List.ofFn_succ, List.ofFn_zero, htag]
    simp
  have hxor (prevInit : List Bool) {β : Type} (f : List Bool → PMF β) :
      (BitString.uniformList n).bind (fun c => f (BitString.listXor n [prevInit, c])) =
        (BitString.uniformList n).bind f := by
    have hmap : (BitString.uniformList n).map (fun c => BitString.listXor n [prevInit, c]) =
        BitString.uniformList n := by
      simpa only [BitString.listXor_pair_comm n prevInit] using
        BitString.uniformList_map_listXor n prevInit
    nth_rw 2 [← hmap]
    rw [PMF.bind_map]
    rfl
  let tail (prevInit leaked : List Bool) (cts : List (List Bool)) (epochSec : List Bool) :
      PMF Bool :=
    if useIdeal then
      (BitString.uniformList n).bind fun appIdeal =>
        ProbComp.eval (A n (encMLSPCSView (prevInit, (leaked, (cts,
          (expandKDF epochSec [false, true], (expandKDF epochSec [true, false], appIdeal)))))))
    else
      ProbComp.eval (A n (encMLSPCSView (prevInit, (leaked, (cts,
        (expandKDF epochSec [false, true],
          (expandKDF epochSec [true, false], expandKDF epochSec [false, false])))))))
  let sc (fresh : List Bool) :=
    ProbComp.eval (sampleCopathEncryptions keyGen encaps n fresh m 0)
  trans ((BitString.uniformList n).bind fun leaked => (BitString.uniformList n).bind fun fresh =>
    (sc fresh).bind fun cts => (BitString.uniformList n).bind fun prevInit =>
      (BitString.uniformList n).bind fun seed => tail prevInit leaked cts
        (ctxKDF seed (ctxBits n)))
  · cases useIdeal <;>
      (simp only [sc, treeKEMPCSIdealGame, treeKEMHybridGame, mlsToTreeKEMDistinguisher,
        encTreeKEMPCSView, encProd_apply, encBits_apply, undelimit_delimit_append,
        dropDelimited_delimit_append, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
        BitString.eval_sampleList]
       refine congrArg _ (funext fun leaked => congrArg _ (funext fun fresh =>
         congrArg _ (funext fun cts => ?_)))
       rw [PMF.bind_comm]
       exact congrArg _ (funext fun prevInit => hxor prevInit fun seed =>
         tail prevInit leaked cts (ctxKDF seed (ctxBits n))))
  · symm
    trans ((BitString.uniformList n).bind fun seed => (BitString.uniformList n).bind fun prevInit =>
      (BitString.uniformList n).bind fun leaked => (BitString.uniformList n).bind fun fresh =>
        (sc fresh).bind fun cts => tail prevInit leaked cts (ctxKDF seed (ctxBits n)))
    · cases useIdeal <;>
        (simp only [sc, distinguishingGame_eq_bind, generatorEnsemble, mlsCtxPostproc,
          Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList,
          PMF.bind_map, Function.comp_def, PMF.monad_bind_eq_bind]
         refine Probability.PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_
         rw [hprgEq seed (BitString.length_of_mem_support_uniformList hseed)]
         rfl)
    · pmf_swap

private theorem eval_mlsCtxPostproc_uniform_eq_fs (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (expandKDF : List Bool → List Bool → List Bool)
    (useIdeal : Bool) (A : Distinguisher) (n : ℕ) :
    distinguishingGame (BitString.uniformList (1 * n))
      (mlsCtxPostproc m keyGen encaps expandKDF useIdeal A n) =
    ProbComp.eval (mlsEpochFSGame expandKDF useIdeal
      (mlsPostTreeKEMToFSDistinguisher m keyGen encaps A) n) := by
  cases useIdeal
  · simp only [one_mul, distinguishingGame_eq_bind, mlsCtxPostproc, mlsEpochFSGame,
      mlsPostTreeKEMToFSDistinguisher, encMLSEpochFSView, encProd_apply, encBits_apply,
      undelimit_delimit_append, dropDelimited_delimit_append, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_bind, BitString.eval_sampleList, PMF.monad_bind_eq_bind]
  · simp only [one_mul, distinguishingGame_eq_bind, mlsCtxPostproc, mlsEpochFSGame,
      mlsPostTreeKEMToFSDistinguisher, encMLSEpochFSView, encProd_apply, encBits_apply,
      undelimit_delimit_append, dropDelimited_delimit_append, ↓reduceIte, ProbComp.eval_bind,
      BitString.eval_sampleList, PMF.monad_bind_eq_bind]
    pmf_swap

/-- **End-to-End TreeKEM + MLS PCS Healing**: after full compromise of epoch `t`'s `init_secret`
and tree secret, executing an uncorrupted `m`-copath TreeKEM healing commit and advancing the
MLS epoch key schedule restores indistinguishability of epoch `(t + 1)`'s `application_secret`
against all uniform strict PPT distinguishers (`IsPPT encBool`), even when epoch `(t + 1)`'s
`(confirmation_key, next_init_secret)` are also compromised. -/
theorem mls_treeKEM_pcsHealing_secure (m : ℕ)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxLen : ℕ → ℕ} {ctxBits : ℕ → List Bool}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hkem : KEMINDCPA id keyGen encaps)
    (htreeKDF : PseudorandomFunctionOver (fun _ => 2) id treeKDF)
    (hctxBitsPoly : ComputableInPolyTime ctxBits encUnary encBits)
    (hctxBitsLen : ∀ n, (ctxBits n).length = ctxLen n)
    (hctxKDF : PseudorandomFunctionOver ctxLen id ctxKDF)
    (hexpandKDF : PseudorandomFunctionOver (fun _ => 2) id expandKDF) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsTreeKEMPCSRealGame m keyGen encaps treeKDF ctxKDF
        expandKDF ctxBits A n))
      (fun A n => ProbComp.eval (mlsTreeKEMPCSIdealGame m keyGen encaps treeKDF ctxKDF
        expandKDF ctxBits A n))
      (IsPPT encBool) := by
  have htk := treeKEM_pcsHealing_secure m hkeyGen hencaps hkem htreeKDF
  have hxPoly : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin 1 =>
        List.ofFn (singleCtxTag (ctxLen := ctxLen n) (ctxBits n) i))
      encUnary (encList encBits) := by
    have heq : (fun n => List.ofFn fun i : Fin 1 =>
        List.ofFn (singleCtxTag (ctxLen := ctxLen n) (ctxBits n) i)) =
        fun n => [ctxBits n] := by
      funext n
      have htag : List.ofFn (singleCtxTag (ctxLen := ctxLen n) (ctxBits n) 0) = ctxBits n :=
        BitString.ofFn_ofList (hctxBitsLen n)
      rw [List.ofFn_succ, List.ofFn_zero, htag]
    rw [heq]
    realize_ppt
  have hctxPRG := indistinguishable_prgFromPRF hctxKDF (fun n => singleCtxTag (ctxBits n))
    hxPoly ComputableInPolyTime.id'
  have hfs := mls_epoch_forwardSecret hexpandKDF
  have hstep (b : Bool) : Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsTreeKEMPCSGame m keyGen encaps treeKDF ctxKDF
        expandKDF ctxBits b A n))
      (fun A n => ProbComp.eval (mlsEpochFSGame expandKDF b
        (mlsPostTreeKEMToFSDistinguisher m keyGen encaps A) n)) (IsPPT encBool) :=
    Game.Indistinguishable.trans (middle := fun A n => ProbComp.eval (treeKEMPCSIdealGame keyGen
      encaps m treeKDF (mlsToTreeKEMDistinguisher ctxKDF expandKDF ctxBits b A) n))
      (fun A hA => (htk _ (isPPT_mlsToTreeKEMDistinguisher hctxKDF.polyTime hexpandKDF.polyTime
        hctxBitsPoly b hA)).congr fun n => by
          dsimp only
          rw [eval_treeKEMReal_mlsToTreeKEM])
      (fun A hA => (hctxPRG _ (isPPT_mlsCtxPostproc m hkeyGen hencaps
        hexpandKDF.polyTime b hA)).congr fun n => by
          simp only [id_eq]
          rw [eval_treeKEMIdeal_mlsToTreeKEM_eq_prg m keyGen encaps treeKDF ctxKDF expandKDF
            hctxBitsLen b A n,
            eval_mlsCtxPostproc_uniform_eq_fs m keyGen encaps expandKDF b A n])
  have hmid : Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsEpochFSGame expandKDF false
        (mlsPostTreeKEMToFSDistinguisher m keyGen encaps A) n))
      (fun A n => ProbComp.eval (mlsEpochFSGame expandKDF true
        (mlsPostTreeKEMToFSDistinguisher m keyGen encaps A) n)) (IsPPT encBool) :=
    fun A hA => hfs _ (isPPT_mlsPostTreeKEMToFSDistinguisher m hkeyGen hencaps hA)
  exact ((hstep false).trans hmid).trans (hstep true).symm

/-! ### Computational Group-Context Domain Separation -/

/-- MLS group-context domain-separation game: given a uniform `joinerSecret` and two distinct
context encodings `ctx₁ n ≠ ctx₂ n`, challenges `(ctxKDF joinerSecret (ctx₁ n),
ctxKDF joinerSecret (ctx₂ n))` (`useIdeal = false`) against two independent uniform keys
(`useIdeal = true`). -/
noncomputable def mlsContextSepGame (ctxKDF : List Bool → List Bool → List Bool)
    (ctx₁ ctx₂ : ℕ → List Bool) (useIdeal : Bool) (A : Distinguisher) (n : ℕ) : ProbComp Bool := do
  if useIdeal then
    let e1 ← BitString.sampleList n
    let e2 ← BitString.sampleList n
    A n (encMLSContextSepView (e1, e2))
  else
    let joiner ← BitString.sampleList n
    A n (encMLSContextSepView (ctxKDF joiner (ctx₁ n), ctxKDF joiner (ctx₂ n)))

/-- MLS group-context domain-separation real game (`useIdeal = false`). -/
noncomputable abbrev mlsContextSepRealGame (ctxKDF : List Bool → List Bool → List Bool)
    (ctx₁ ctx₂ : ℕ → List Bool) (A : Distinguisher) (n : ℕ) : ProbComp Bool :=
  mlsContextSepGame ctxKDF ctx₁ ctx₂ false A n

/-- MLS group-context domain-separation ideal game (`useIdeal = true`). -/
noncomputable abbrev mlsContextSepIdealGame (ctxKDF : List Bool → List Bool → List Bool)
    (ctx₁ ctx₂ : ℕ → List Bool) (A : Distinguisher) (n : ℕ) : ProbComp Bool :=
  mlsContextSepGame ctxKDF ctx₁ ctx₂ true A n

private noncomputable def mlsContextSepPostproc (A : Distinguisher) : Distinguisher :=
  fun n pair => A n (encMLSContextSepView (pair.take n, pair.drop n))

private theorem isPPT_mlsContextSepPostproc {A : Distinguisher} (hA : IsPPT encBool A) :
    IsPPT encBool (mlsContextSepPostproc A) := by
  realize_ppt [mlsContextSepPostproc]

/-- **Computational Group-Context Domain Separation**: under `PseudorandomFunctionOver ctxLen id
ctxKDF`, for any two polynomial-time families of distinct `ctxLen n`-bit `GroupContext` encodings
`ctx₁ n ≠ ctx₂ n`, deriving epoch secrets from the same `joiner_secret` under `ctx₁` and `ctx₂`
produces computationally independent pseudorandom keys. -/
theorem mls_groupContext_domainSeparation
    {ctxKDF : List Bool → List Bool → List Bool} {ctxLen : ℕ → ℕ}
    {ctx₁ ctx₂ : ℕ → List Bool}
    (hctxKDF : PseudorandomFunctionOver ctxLen id ctxKDF)
    (hctx₁Poly : ComputableInPolyTime ctx₁ encUnary encBits)
    (hctx₂Poly : ComputableInPolyTime ctx₂ encUnary encBits)
    (h1 : ∀ n, (ctx₁ n).length = ctxLen n) (h2 : ∀ n, (ctx₂ n).length = ctxLen n)
    (hne : ∀ n, ctx₁ n ≠ ctx₂ n) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsContextSepRealGame ctxKDF ctx₁ ctx₂ A n))
      (fun A n => ProbComp.eval (mlsContextSepIdealGame ctxKDF ctx₁ ctx₂ A n))
      (IsPPT encBool) := by
  let tags (n : ℕ) : Fin 2 ↪ BitString (ctxLen n) :=
    pairCtxTags (ctx₁ n) (ctx₂ n) (h1 n) (h2 n) (hne n)
  have hxPoly : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin 2 => List.ofFn (tags n i)) encUnary (encList encBits) := by
    have heq : (fun n => List.ofFn fun i : Fin 2 => List.ofFn (tags n i)) =
        fun n => [ctx₁ n, ctx₂ n] := by
      funext n
      have htag0 : List.ofFn (tags n 0) = ctx₁ n := BitString.ofFn_ofList (h1 n)
      have htag1 : List.ofFn (tags n (Fin.succ 0)) = ctx₂ n := BitString.ofFn_ofList (h2 n)
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, htag0, htag1]
    rw [heq]
    realize_ppt
  have hprg := indistinguishable_prgFromPRF hctxKDF tags hxPoly ComputableInPolyTime.id'
  intro A hA
  refine (hprg _ (isPPT_mlsContextSepPostproc hA)).congr fun n => ?_
  simp only [id_eq]
  have hreal : ProbComp.eval (mlsContextSepRealGame ctxKDF ctx₁ ctx₂ A n) =
      distinguishingGame (generatorEnsemble (prgFromPRF ctxKDF (fun _ => 2) ctxLen tags) n)
        (mlsContextSepPostproc A n) := by
    simp only [mlsContextSepRealGame, mlsContextSepGame, mlsContextSepPostproc,
      distinguishingGame_eq_bind, generatorEnsemble, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_bind, BitString.eval_sampleList, PMF.bind_map, Function.comp_def,
      PMF.monad_bind_eq_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_
    have hseedLen := BitString.length_of_mem_support_uniformList hseed
    have htag0 : List.ofFn (tags n 0) = ctx₁ n := BitString.ofFn_ofList (h1 n)
    have htag1 : List.ofFn (tags n (Fin.succ 0)) = ctx₂ n := BitString.ofFn_ofList (h2 n)
    have hw : prgFromPRF ctxKDF (fun _ => 2) ctxLen tags seed =
        ctxKDF seed (ctx₁ n) ++ ctxKDF seed (ctx₂ n) := by
      rw [prgFromPRF, hseedLen, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, htag0, htag1]
      simp
    have hl1 : (ctxKDF seed (ctx₁ n)).length = n := by
      simpa [hseedLen] using hctxKDF.length_eq seed (ctx₁ n) (by simpa [hseedLen] using h1 n)
    rw [hw, List.take_left' hl1, List.drop_left' hl1]
  have hideal : ProbComp.eval (mlsContextSepIdealGame ctxKDF ctx₁ ctx₂ A n) =
      distinguishingGame (BitString.uniformList (2 * n)) (mlsContextSepPostproc A n) := by
    simp only [mlsContextSepIdealGame, mlsContextSepGame, mlsContextSepPostproc,
      distinguishingGame_eq_bind, ↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList,
      PMF.monad_bind_eq_bind]
    rw [show 2 * n = n + n by omega, BitString.uniformList_bind_split n n
      (fun a b => ProbComp.eval (A n (encMLSContextSepView (a, b))))]
  rw [hreal, hideal]

/-! ### Non-Vacuity Witnesses (`Game.advantage = 0 < 1`) -/

/-- Idealized expand-KDF for MLS FS and PCS non-vacuity witnesses: outputs the seed only on
`[false, false]` (`application_secret`), zeroing out other labels. -/
def idealMLSExpandKDF (seed tag : List Bool) : List Bool :=
  if tag = [false, false] then seed else []

/-- **Non-vacuity witness 1 (`mlsEpochFSRealGame`, `Game.advantage = 0 < 1`)**: with
`idealMLSExpandKDF`, every distinguisher has exact `Game.advantage = 0` in MLS Epoch FS. -/
theorem advantage_mlsEpochFS_ideal_eq_zero (A : Distinguisher) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (mlsEpochFSRealGame idealMLSExpandKDF A n))
      (ProbComp.eval (mlsEpochFSIdealGame idealMLSExpandKDF A n)) = 0 := by
  suffices ProbComp.eval (mlsEpochFSRealGame idealMLSExpandKDF A n) =
      ProbComp.eval (mlsEpochFSIdealGame idealMLSExpandKDF A n) by
    rw [this, Game.advantage_self]
  simp only [mlsEpochFSRealGame, mlsEpochFSIdealGame, mlsEpochFSGame, idealMLSExpandKDF,
    Bool.false_eq_true, ↓reduceIte,
    ite_eq_right (by decide : ([false, true] : List Bool) ≠ [false, false]),
    ite_eq_right (by decide : ([true, false] : List Bool) ≠ [false, false]),
    ProbComp.eval_bind, BitString.eval_sampleList, PMF.bind_const]

/-- **Non-vacuity witness 2 (`mlsTreeKEMPCSRealGame`, `Game.advantage = 0 < 1`)**: with idealized
TreeKEM keys (`idealTreeKeyGen`, `idealTreeEncaps`), identity tree/context KDFs, and
`idealMLSExpandKDF`, every distinguisher has exact `Game.advantage = 0` in
`mlsTreeKEMPCSRealGame`. -/
theorem advantage_mlsTreeKEMPCS_ideal_eq_zero (m : ℕ) (ctxBits : ℕ → List Bool)
    (A : Distinguisher) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (mlsTreeKEMPCSRealGame m idealTreeKeyGen idealTreeEncaps
        (fun s _ => s) (fun j _ => j) idealMLSExpandKDF ctxBits A n))
      (ProbComp.eval (mlsTreeKEMPCSIdealGame m idealTreeKeyGen idealTreeEncaps
        (fun s _ => s) (fun j _ => j) idealMLSExpandKDF ctxBits A n)) = 0 := by
  suffices ProbComp.eval (mlsTreeKEMPCSRealGame m idealTreeKeyGen idealTreeEncaps
        (fun s _ => s) (fun j _ => j) idealMLSExpandKDF ctxBits A n) =
      ProbComp.eval (mlsTreeKEMPCSIdealGame m idealTreeKeyGen idealTreeEncaps
        (fun s _ => s) (fun j _ => j) idealMLSExpandKDF ctxBits A n) by
    rw [this, Game.advantage_self]
  simp only [mlsTreeKEMPCSRealGame, mlsTreeKEMPCSIdealGame, mlsTreeKEMPCSGame, idealMLSExpandKDF,
    Bool.false_eq_true, ↓reduceIte,
    ite_eq_right (by decide : ([false, true] : List Bool) ≠ [false, false]),
    ite_eq_right (by decide : ([true, false] : List Bool) ≠ [false, false]),
    ProbComp.eval_bind, BitString.eval_sampleList]
  simp_rw [eval_sampleCopathEncryptions_ideal n _ m]
  have hxor (prevInit : List Bool) {β : Type} (f : List Bool → PMF β) :
      (BitString.uniformList n).bind (fun c => f (BitString.listXor n [prevInit, c])) =
        (BitString.uniformList n).bind f := by
    have hmap : (BitString.uniformList n).map (fun c => BitString.listXor n [prevInit, c]) =
        BitString.uniformList n := by
      simpa only [BitString.listXor_pair_comm n prevInit] using
        BitString.uniformList_map_listXor n prevInit
    nth_rw 2 [← hmap]
    rw [PMF.bind_map]
    rfl
  let sc := ProbComp.eval (sampleCopathEncryptions idealTreeKeyGen idealTreeEncaps n [] m 0)
  trans ((BitString.uniformList n).bind fun prevInit => (BitString.uniformList n).bind fun leaked =>
    sc.bind fun cts => (BitString.uniformList n).bind fun fresh => ProbComp.eval (A n
      (encMLSPCSView (prevInit, (leaked, (cts,
        ([], ([], BitString.listXor n [prevInit, fresh]))))))))
  · pmf_swap
  · trans ((BitString.uniformList n).bind fun prevInit => (BitString.uniformList n).bind
      fun leaked => sc.bind fun cts => (BitString.uniformList n).bind fun app =>
        ProbComp.eval (A n (encMLSPCSView (prevInit, (leaked, (cts, ([], ([], app))))))))
    · exact congrArg _ (funext fun prevInit => congrArg _ (funext fun leaked =>
        congrArg _ (funext fun cts => hxor prevInit fun app =>
          ProbComp.eval (A n (encMLSPCSView (prevInit, (leaked, (cts, ([], ([], app))))))))))
    · pmf_swap

/-! ### Negative Attack Witnesses (`advantage = 1` and `¬ Game.Indistinguishable`) -/

private theorem not_negligible_one_sub_inv_two_pow {f : ℕ → ℝ≥0}
    (hf : ∀ n, f n = 1 - (2 ^ n : ℝ≥0)⁻¹) : ¬ Negligible f := by
  intro hneg
  have hlim : Filter.Tendsto f Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using hneg 0
  have hge : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ≥0) ≤ f n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hinv : (2 ^ n : ℝ≥0)⁻¹ ≤ (1 / 2 : ℝ≥0) := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_self_pow (by omega : n ≠ 0) 2)
    rw [hf n]
    exact le_tsub_of_add_le_right ((add_le_add le_rfl hinv).trans_eq (by norm_num))
  have hle0 : (1 / 2 : ℝ≥0) ≤ 0 := ge_of_tendsto hlim hge
  norm_num at hle0

private theorem succProbability_bind_uniformList_target {α : Type} (n : ℕ) (μ : PMF α)
    (target : α → List Bool) (htarget : ∀ x ∈ μ.support, (target x).length = n) :
    Game.succProbability (μ.bind fun x => (BitString.uniformList n).bind fun y =>
      PMF.pure (decide (y = target x))) = (2 ^ n : ℝ≥0)⁻¹ := by
  rw [Game.succProbability, PMF.bind_apply]
  have hcongr (x : α) :
      μ x * ((BitString.uniformList n).bind fun y => PMF.pure (decide (y = target x))) true =
      μ x * (((2 ^ n : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) := by
    by_cases hx : x ∈ μ.support
    · rw [PMF.bind_apply, tsum_eq_single (target x) (fun y hy => by simp [hy])]
      simp [BitString.uniformList_apply, htarget x hx]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hx, zero_mul, zero_mul]
  simp_rw [hcongr]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toNNReal_coe]

private theorem beq_eq_decide_comm {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a b : α) :
    (a == b) = decide (b = a) := by
  by_cases h : b = a
  · subst h
    simp
  · simp [h, Ne.symm h]

private theorem not_indistinguishable_of_pure_true_uniform {α : Type}
    {R I : Distinguisher → ℕ → ProbComp Bool} {A : Distinguisher} (hA : IsPPT encBool A)
    (μ : ℕ → PMF α) (target : ℕ → α → List Bool)
    (htarget : ∀ n x, x ∈ (μ n).support → (target n x).length = n)
    (hreal : ∀ n, ProbComp.eval (R A n) = PMF.pure true)
    (hideal : ∀ n, ProbComp.eval (I A n) = (μ n).bind fun x =>
      (BitString.uniformList n).bind fun y => PMF.pure (decide (y = target n x))) :
    ¬ Game.Indistinguishable (fun D n => ProbComp.eval (R D n))
      (fun D n => ProbComp.eval (I D n)) (IsPPT encBool) := fun hsec =>
  not_negligible_one_sub_inv_two_pow (fun n => by
    dsimp only
    rw [hreal n, hideal n, Game.advantage_pure_true_left, Game.failProbability_eq,
      succProbability_bind_uniformList_target n (μ n) (target n) (htarget n)]) (hsec A hA)

private theorem listXor_nil_right {n : ℕ} {x : List Bool} (hx : x.length = n) :
    BitString.listXor n [x, []] = x := by
  rw [BitString.listXor_pair, show BitString.ofList n [] = 0 from funext fun _ => rfl,
    add_zero, BitString.ofFn_ofList hx]

/-- Uniform strict PPT attacker refuting `mlsEpochFSRealGame` on an unseparated expand-KDF. -/
def brokenMLSEpochFSAttacker : Distinguisher := fun _ view =>
  pure (undelimit view == dropDelimited (dropDelimited view))

/-- `brokenMLSEpochFSAttacker` is uniform strict PPT. -/
theorem isPPT_brokenMLSEpochFSAttacker : IsPPT encBool brokenMLSEpochFSAttacker := by
  realize_ppt [brokenMLSEpochFSAttacker]

/-- **Negative attack witness for `mlsEpochFSRealGame`**: with leaking KDF `fun s _ => s`,
`brokenMLSEpochFSAttacker` breaks MLS Epoch Forward Secrecy with advantage `1 - (2 ^ n)⁻¹ ≥ 1/2`. -/
theorem not_mlsEpochFS_leakingKDF :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsEpochFSRealGame (fun s _ => s) A n))
      (fun A n => ProbComp.eval (mlsEpochFSIdealGame (fun s _ => s) A n))
      (IsPPT encBool) := by
  refine not_indistinguishable_of_pure_true_uniform isPPT_brokenMLSEpochFSAttacker
    BitString.uniformList (fun _ => id)
    (fun _ _ hx => BitString.length_of_mem_support_uniformList hx) (fun n => ?_) (fun n => ?_)
  · simp only [mlsEpochFSRealGame, mlsEpochFSGame, brokenMLSEpochFSAttacker, encMLSEpochFSView,
      encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, pmf_norm, PMF.bind_const]
  · simp only [mlsEpochFSIdealGame, mlsEpochFSGame, brokenMLSEpochFSAttacker, encMLSEpochFSView,
      encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
      ↓reduceIte, pmf_norm, BitString.eval_sampleList]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg PMF.pure (beq_eq_decide_comm _ _)))

/-- Broken MLS schedule omitting `commitSecret` (`extractJoiner prevInit _ := prevInit`). -/
def brokenNoCommitSecretSchedule (Context : Type) : MLSSchedule (List Bool) Context :=
  ⟨fun prevInit _ => prevInit, fun joiner _ => joiner, id, id, id⟩

/-- Key-recovery experiment against `brokenNoCommitSecretSchedule`: leaks `prevInit`, samples fresh
`commitSecret`, runs the schedule, and checks whether the attacker predicts `applicationSecret`. -/
noncomputable def brokenNoCommitSecretRecoveryGame {Context : Type} (ctx : Context)
    (A : List Bool → ProbComp (List Bool)) (n : ℕ) : Experiment := do
  let prevInit ← BitString.sampleList n
  let commitSec ← BitString.sampleList n
  let sec := (brokenNoCommitSecretSchedule Context).deriveEpoch prevInit commitSec ctx
  let guess ← A prevInit
  return decide (guess = sec.applicationSecret)

/-- **Negative attack witness (`Game.advantage = 1` key recovery)**: omitting `commitSecret` from
`extractJoiner` breaks MLS PCS completely: knowing only epoch `t`'s `prevInit`, the attacker
recovers epoch `(t + 1)`'s exact `applicationSecret` with advantage `1`. -/
theorem brokenNoCommitSecret_recovery_advantage_eq_one {Context : Type} (ctx : Context) (n : ℕ) :
    Game.advantage (ProbComp.eval (brokenNoCommitSecretRecoveryGame ctx pure n))
      (PMF.pure false) = 1 := by
  suffices ProbComp.eval (brokenNoCommitSecretRecoveryGame ctx pure n) = PMF.pure true by
    rw [this, Game.advantage_pure_false, Game.succProbability]
    simp
  simp only [brokenNoCommitSecretRecoveryGame, brokenNoCommitSecretSchedule,
    MLSSchedule.deriveEpoch_applicationSecret, id_eq, pmf_norm, decide_true, PMF.bind_const]

/-- Real-valued probability corollary: `Pr[brokenNoCommitSecretRecoveryGame ...] = 1`. -/
theorem brokenNoCommitSecret_recovery_prob_eq_one {Context : Type} (ctx : Context) (n : ℕ) :
    Pr[brokenNoCommitSecretRecoveryGame ctx pure n] = 1 := by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (brokenNoCommitSecret_recovery_advantage_eq_one ctx n)
  simpa only [Game.advantage_pure_false, Game.coe_succProbability, NNReal.coe_one] using h

/-- Uniform strict PPT attacker breaking `mlsTreeKEMPCSRealGame` when `commitSecret` is omitted. -/
def brokenNoCommitSecretAttacker (ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) : Distinguisher := fun n view =>
  let prevInit := undelimit view
  let r5 := dropDelimited (dropDelimited (dropDelimited (dropDelimited (dropDelimited view))))
  pure (expandKDF (ctxKDF prevInit (ctxBits n)) [false, false] == r5)

/-- `brokenNoCommitSecretAttacker` is uniform strict PPT. -/
theorem isPPT_brokenNoCommitSecretAttacker
    {ctxKDF expandKDF : List Bool → List Bool → List Bool} {ctxBits : ℕ → List Bool}
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxBits : ComputableInPolyTime ctxBits encUnary encBits) :
    IsPPT encBool (brokenNoCommitSecretAttacker ctxKDF expandKDF ctxBits) := by
  realize_ppt [brokenNoCommitSecretAttacker]

/-- **Negative attack witness on canonical `mlsTreeKEMPCSRealGame` (omitting `commitSecret`)**:
when `treeKDF := fun _ _ => []` omits `commitSecret`, `mlsTreeKEMPCSRealGame` is NOT
indistinguishable from `mlsTreeKEMPCSIdealGame` for any polytime length-preserving `ctxKDF`,
`expandKDF` and polytime `ctxBits` (advantage `1 - (2 ^ n)⁻¹ ≥ 1/2`). -/
theorem not_mlsPCS_noCommitSecret (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    {ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxLen : ℕ → ℕ} {ctxBits : ℕ → List Bool}
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxLen : ∀ k q, q.length = ctxLen k.length → (ctxKDF k q).length = k.length)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (hctxBitsPoly : ComputableInPolyTime ctxBits encUnary encBits)
    (hctxBitsLen : ∀ n, (ctxBits n).length = ctxLen n) :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsTreeKEMPCSRealGame m keyGen encaps (fun _ _ => []) ctxKDF
        expandKDF ctxBits A n))
      (fun A n => ProbComp.eval (mlsTreeKEMPCSIdealGame m keyGen encaps (fun _ _ => []) ctxKDF
        expandKDF ctxBits A n))
      (IsPPT encBool) := by
  refine not_indistinguishable_of_pure_true_uniform
    (isPPT_brokenNoCommitSecretAttacker hctxKDF hexpandKDF hctxBitsPoly) BitString.uniformList
    (fun n prevInit => expandKDF (ctxKDF prevInit (ctxBits n)) [false, false])
    (fun n prevInit hsupp => ?_) (fun n => ?_) (fun n => ?_)
  · have hl := BitString.length_of_mem_support_uniformList hsupp
    have h1 : (ctxKDF prevInit (ctxBits n)).length = n := by
      simpa [hl] using hctxLen prevInit (ctxBits n) (by simpa [hl] using hctxBitsLen n)
    simpa [h1] using hexpandLen (ctxKDF prevInit (ctxBits n)) [false, false] rfl
  · simp only [mlsTreeKEMPCSRealGame, mlsTreeKEMPCSGame, brokenNoCommitSecretAttacker,
      encMLSPCSView, encProd_apply, encBits_apply, undelimit_delimit_append,
      dropDelimited_delimit_append, Bool.false_eq_true, ↓reduceIte, pmf_norm,
      BitString.eval_sampleList, PMF.bind_const]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun p hp => ?_).trans
      (PMF.bind_const _ _)
    rw [listXor_nil_right (BitString.length_of_mem_support_uniformList hp), beq_self_eq_true]
  · simp only [mlsTreeKEMPCSIdealGame, mlsTreeKEMPCSGame, brokenNoCommitSecretAttacker,
      encMLSPCSView, encProd_apply, encBits_apply, undelimit_delimit_append,
      dropDelimited_delimit_append, ↓reduceIte, pmf_norm, BitString.eval_sampleList, PMF.bind_const]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg PMF.pure (beq_eq_decide_comm _ _)))

/-- Uniform strict PPT attacker breaking canonical `mlsTreeKEMPCSRealGame 1` under static copath
KEM keys (`brokenTreeKeyGen`, `brokenTreeEncaps`). -/
def brokenMLSPCSStaticKEMAttacker (treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) : Distinguisher := fun n view =>
  let prevInit := undelimit view
  let r2 := dropDelimited (dropDelimited view)
  let maskedLeaf := dropDelimited (dropDelimited (undelimit (undelimit r2)))
  let leaf := BitString.listXor n [List.replicate n false, maskedLeaf]
  let joiner := BitString.listXor n [prevInit, treeKDF leaf [true, false]]
  let r5 := dropDelimited (dropDelimited (dropDelimited r2))
  pure (expandKDF (ctxKDF joiner (ctxBits n)) [false, false] == r5)

/-- `brokenMLSPCSStaticKEMAttacker` is uniform strict PPT. -/
theorem isPPT_brokenMLSPCSStaticKEMAttacker
    {treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool} {ctxBits : ℕ → List Bool}
    (htreeKDF : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxBits : ComputableInPolyTime ctxBits encUnary encBits) :
    IsPPT encBool (brokenMLSPCSStaticKEMAttacker treeKDF ctxKDF expandKDF ctxBits) := by
  realize_ppt [brokenMLSPCSStaticKEMAttacker]

/-- **Negative attack witness on canonical `mlsTreeKEMPCSRealGame 1` (broken static copath KEM)**:
under `brokenTreeKeyGen` and `brokenTreeEncaps`, `mlsTreeKEMPCSRealGame 1` is NOT indistinguishable
from `mlsTreeKEMPCSIdealGame 1` for arbitrary polytime `treeKDF`, polytime length-preserving
`ctxKDF` and `expandKDF`, and polytime `ctxBits` (advantage `1 - (2 ^ n)⁻¹ ≥ 1/2`). -/
theorem not_mlsTreeKEMPCS_staticKEM
    {treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxLen : ℕ → ℕ} {ctxBits : ℕ → List Bool}
    (htreeKDF : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxLen : ∀ k q, q.length = ctxLen k.length → (ctxKDF k q).length = k.length)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (hctxBitsPoly : ComputableInPolyTime ctxBits encUnary encBits)
    (hctxBitsLen : ∀ n, (ctxBits n).length = ctxLen n) :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsTreeKEMPCSRealGame 1 brokenTreeKeyGen brokenTreeEncaps
        treeKDF ctxKDF expandKDF ctxBits A n))
      (fun A n => ProbComp.eval (mlsTreeKEMPCSIdealGame 1 brokenTreeKeyGen brokenTreeEncaps
        treeKDF ctxKDF expandKDF ctxBits A n))
      (IsPPT encBool) := by
  refine not_indistinguishable_of_pure_true_uniform
    (isPPT_brokenMLSPCSStaticKEMAttacker htreeKDF hctxKDF hexpandKDF hctxBitsPoly)
    (fun n => (BitString.uniformList n).bind fun p => (BitString.uniformList n).map fun f => (p, f))
    (fun n pf => expandKDF (ctxKDF (BitString.listXor n [pf.1, treeKDF pf.2 [true, false]])
      (ctxBits n)) [false, false])
    (fun n pf _ => ?_) (fun n => ?_) (fun n => ?_)
  · let j := BitString.listXor n [pf.1, treeKDF pf.2 [true, false]]
    have hj : j.length = n := BitString.length_listXor n _
    have h1 : (ctxKDF j (ctxBits n)).length = n := by
      simpa [hj] using hctxLen j (ctxBits n) (by simpa [hj] using hctxBitsLen n)
    simpa [h1] using hexpandLen (ctxKDF j (ctxBits n)) [false, false] rfl
  · simp only [mlsTreeKEMPCSRealGame, mlsTreeKEMPCSGame, sampleCopathEncryptions, copathEntry,
      brokenTreeKeyGen, brokenTreeEncaps, brokenMLSPCSStaticKEMAttacker, encMLSPCSView,
      encProd_apply, encBits_apply, encList_cons, encList_nil, undelimit_delimit_append,
      dropDelimited_delimit_append, Nat.not_lt_zero, Bool.false_eq_true, ↓reduceIte, pmf_norm,
      BitString.eval_sampleList, PMF.bind_const]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun f hf => by
        rw [BitString.listXor_pair_self_left_of_length _
          (BitString.length_of_mem_support_uniformList hf), beq_self_eq_true]).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  · simp only [mlsTreeKEMPCSIdealGame, mlsTreeKEMPCSGame, sampleCopathEncryptions, copathEntry,
      brokenTreeKeyGen, brokenTreeEncaps, brokenMLSPCSStaticKEMAttacker, encMLSPCSView,
      encProd_apply, encBits_apply, encList_cons, encList_nil, undelimit_delimit_append,
      dropDelimited_delimit_append, Nat.not_lt_zero, ↓reduceIte, pmf_norm,
      BitString.eval_sampleList, PMF.bind_const]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun p _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun f hf => ?_
    rw [BitString.listXor_pair_self_left_of_length _
      (BitString.length_of_mem_support_uniformList hf)]
    exact congrArg _ (funext fun _ => congrArg PMF.pure (beq_eq_decide_comm _ _))

/-- Broken MLS schedule omitting `GroupContext` (`extractEpoch joiner _ := joiner`). -/
def brokenNoContextSchedule (Context : Type) (n : ℕ) : MLSSchedule (List Bool) Context :=
  ⟨fun prevInit commitSec => BitString.listXor n [prevInit, commitSec],
    fun joiner _ => joiner, id, id, id⟩

/-- **Negative attack witness (`Game.advantage = 1` context collision)**: when `extractEpoch`
ignores `GroupContext`, any two distinct contexts `ctx₁ ≠ ctx₂` yield identical `applicationSecret`
with `Game.advantage ... (PMF.pure false) = 1`. -/
theorem brokenNoContext_collision_advantage_eq_one {Context : Type} {ctx₁ ctx₂ : Context}
    (_hne : ctx₁ ≠ ctx₂) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (do
        let prevInit ← BitString.sampleList n
        let commitSec ← BitString.sampleList n
        let s1 := (brokenNoContextSchedule Context n).deriveEpoch prevInit commitSec ctx₁
        let s2 := (brokenNoContextSchedule Context n).deriveEpoch prevInit commitSec ctx₂
        return decide (s1.applicationSecret = s2.applicationSecret)))
      (PMF.pure false) = 1 := by
  suffices ProbComp.eval (do
      let prevInit ← BitString.sampleList n
      let commitSec ← BitString.sampleList n
      let s1 := (brokenNoContextSchedule Context n).deriveEpoch prevInit commitSec ctx₁
      let s2 := (brokenNoContextSchedule Context n).deriveEpoch prevInit commitSec ctx₂
      return decide (s1.applicationSecret = s2.applicationSecret)) = PMF.pure true by
    rw [this, Game.advantage_pure_false, Game.succProbability]
    simp
  simp only [brokenNoContextSchedule, MLSSchedule.deriveEpoch_applicationSecret, id_eq, pmf_norm,
    decide_true, PMF.bind_const]

/-- Uniform strict PPT attacker refuting `mlsContextSepRealGame` when `ctxKDF` ignores context. -/
def brokenNoContextAttacker : Distinguisher := fun _ view =>
  pure (undelimit view == dropDelimited view)

/-- `brokenNoContextAttacker` is uniform strict PPT. -/
theorem isPPT_brokenNoContextAttacker : IsPPT encBool brokenNoContextAttacker := by
  realize_ppt [brokenNoContextAttacker]

/-- **Negative attack witness (direct refutation of `mlsContextSepRealGame`)**: when `ctxKDF`
ignores the `GroupContext` (`fun joiner _ => joiner`), `mlsContextSepRealGame` is NOT
indistinguishable from `mlsContextSepIdealGame`, achieving advantage `1 - (2 ^ n)⁻¹ ≥ 1/2`. -/
theorem not_mlsContextSep_noContext (ctx₁ ctx₂ : ℕ → List Bool) :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsContextSepRealGame (fun joiner _ => joiner) ctx₁ ctx₂ A n))
      (fun A n => ProbComp.eval (mlsContextSepIdealGame (fun joiner _ => joiner) ctx₁ ctx₂ A n))
      (IsPPT encBool) := by
  refine not_indistinguishable_of_pure_true_uniform isPPT_brokenNoContextAttacker
    BitString.uniformList (fun _ => id)
    (fun _ _ hx => BitString.length_of_mem_support_uniformList hx) (fun n => ?_) (fun n => ?_)
  · simp only [mlsContextSepRealGame, mlsContextSepGame, brokenNoContextAttacker,
      encMLSContextSepView, encProd_apply, encBits_apply, undelimit_delimit_append,
      dropDelimited_delimit_append, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, pmf_norm,
      PMF.bind_const]
  · simp only [mlsContextSepIdealGame, mlsContextSepGame, brokenNoContextAttacker,
      encMLSContextSepView, encProd_apply, encBits_apply, undelimit_delimit_append,
      dropDelimited_delimit_append, ↓reduceIte, pmf_norm, BitString.eval_sampleList]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg PMF.pure (beq_eq_decide_comm _ _)))

/-- Context-binding XOR KDF witnessing non-vacuity of `mlsContextSepRealGame`. -/
def xorCtxKDF (joiner ctx : List Bool) : List Bool := BitString.listXor joiner.length [joiner, ctx]

/-- **Non-vacuity witness 3 (`mlsContextSepRealGame`, exact advantage `(2 ^ n)⁻¹`)**: with
context-binding `xorCtxKDF` and distinct `n`-bit contexts `ctx₁ n ≠ ctx₂ n`,
`brokenNoContextAttacker` achieves exact advantage `(2 ^ n : ℝ≥0)⁻¹` (`< 1` for `n ≥ 1`), in
contrast to `1 - (2 ^ n)⁻¹` when `GroupContext` is omitted. -/
theorem advantage_mlsContextSep_xor_brokenAttacker_eq {ctx₁ ctx₂ : ℕ → List Bool} {n : ℕ}
    (h1 : (ctx₁ n).length = n) (h2 : (ctx₂ n).length = n) (hne : ctx₁ n ≠ ctx₂ n) :
    Game.advantage
      (ProbComp.eval (mlsContextSepRealGame xorCtxKDF ctx₁ ctx₂ brokenNoContextAttacker n))
      (ProbComp.eval (mlsContextSepIdealGame xorCtxKDF ctx₁ ctx₂ brokenNoContextAttacker n)) =
      (2 ^ n : ℝ≥0)⁻¹ := by
  have hreal : ProbComp.eval (mlsContextSepRealGame xorCtxKDF ctx₁ ctx₂
      brokenNoContextAttacker n) = PMF.pure false := by
    simp only [mlsContextSepRealGame, mlsContextSepGame, xorCtxKDF, brokenNoContextAttacker,
      encMLSContextSepView, encProd_apply, encBits_apply, undelimit_delimit_append,
      dropDelimited_delimit_append, Bool.false_eq_true, ↓reduceIte, pmf_norm,
      BitString.eval_sampleList]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun j hj =>
      ?_).trans (PMF.bind_const _ _)
    have hneq :
        BitString.listXor j.length [j, ctx₁ n] ≠ BitString.listXor j.length [j, ctx₂ n] := by
      rw [BitString.length_of_mem_support_uniformList hj, BitString.listXor_pair_comm n j (ctx₁ n),
        BitString.listXor_pair_comm n j (ctx₂ n)]
      exact mt (BitString.listXor_pair_left_inj h1 h2 j).mp hne
    exact congrArg PMF.pure (beq_eq_false_iff_ne.mpr hneq)
  have hideal : ProbComp.eval (mlsContextSepIdealGame xorCtxKDF ctx₁ ctx₂
      brokenNoContextAttacker n) = (BitString.uniformList n).bind fun e1 =>
        (BitString.uniformList n).bind fun e2 => PMF.pure (decide (e2 = e1)) := by
    simp only [mlsContextSepIdealGame, mlsContextSepGame, brokenNoContextAttacker,
      encMLSContextSepView, encProd_apply, encBits_apply, undelimit_delimit_append,
      dropDelimited_delimit_append, ↓reduceIte, pmf_norm, BitString.eval_sampleList]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg PMF.pure (beq_eq_decide_comm _ _)))
  rw [hreal, hideal, Game.advantage_comm, Game.advantage_pure_false]
  exact succProbability_bind_uniformList_target n (BitString.uniformList n) id
    (fun _ hx => BitString.length_of_mem_support_uniformList hx)

/-- Strict `< 1` non-vacuity corollary for `mlsContextSepRealGame` at every `n ≥ 1`. -/
theorem advantage_mlsContextSep_xor_brokenAttacker_lt_one {ctx₁ ctx₂ : ℕ → List Bool} {n : ℕ}
    (hn : 1 ≤ n) (h1 : (ctx₁ n).length = n) (h2 : (ctx₂ n).length = n) (hne : ctx₁ n ≠ ctx₂ n) :
    Game.advantage
      (ProbComp.eval (mlsContextSepRealGame xorCtxKDF ctx₁ ctx₂ brokenNoContextAttacker n))
      (ProbComp.eval (mlsContextSepIdealGame xorCtxKDF ctx₁ ctx₂ brokenNoContextAttacker n)) <
      1 := by
  rw [advantage_mlsContextSep_xor_brokenAttacker_eq h1 h2 hne]
  have hgt : (1 : ℝ≥0) < (2 ^ n : ℝ≥0) := by
    exact_mod_cast (show 1 < 2 ^ n from lt_of_lt_of_le (by decide : 1 < 2)
      (Nat.le_self_pow (by omega : n ≠ 0) 2))
  exact inv_lt_one_of_one_lt₀ hgt

end Cslib.Crypto.Protocols.Messaging.MLS
