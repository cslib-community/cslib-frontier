/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.Composition
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Time
public import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators

/-!
# Native costs of the tagged guessing stage

An active encrypted-link guess separates the splice prefix from the adversary's suffix.
Only the prefix, the saved link context and the primitive parameters enter the polynomial
overhead of the encryption traversal.
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Turing.MultiTapeTM

/-- Primitive part of an active guess, after removing the adversary seed suffix. -/
structure ModLinkGuessJob where
  /-- Primitive parameter and encryption allocation. -/
  primitive : ModLeveledPrimitiveParameters
  /-- Saved link context after the two outer tags. -/
  saved : List Bool
  /-- Actual challenge ciphertext. -/
  challenge : List Bool
  /-- Seed prefix reserved for the encrypted-link splice. -/
  seed : List Bool

/-- Primitive parameters, saved word and challenge are framed, followed by the raw splice seed. -/
enc_structure encModLinkGuessJob : ModLinkGuessJob where
  primitive : encModLeveledPrimitiveParameters, saved : encBits, challenge : encBits, seed : encBits

namespace ModLinkGuessJob

/-- The replacement secret key is an all-zero word of the predecessor secret key's length. -/
@[expose] def replacement (ctx : Scheme.LinkState) : List Bool × List Bool :=
  let (_, _, pred, target, _, _) := ctx
  (target, List.replicate pred.2.length false)

/-- The chain passed to the adaptive game, including the challenge public key. -/
@[expose] def keys (ctx : Scheme.LinkState) : List (List Bool × List Bool) :=
  let (_, before, pred, _, after, _) := ctx
  before ++ pred :: replacement ctx :: after

/-- The original splice and public-key list used in either encrypted-link world. -/
@[expose] def artifact (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (j : ModLinkGuessJob) : List (List Bool) × List (List (List Bool)) :=
  let ctx := Scheme.linkStateDecoder.decode j.saved
  let (_, before, pred, _, after, cut) := ctx
  ((keys ctx).map Prod.fst, Scheme.spliceEncryptedKeyLinkCoins evalE j.primitive.n
    j.primitive.encCoins j.primitive.capacity before pred (replacement ctx) after cut
    j.challenge j.seed)

/-- The row traversal and the selected split row each retain their encryption clocks. -/
@[expose] def countBound (ctx : Scheme.LinkState) (W : ℕ) : ℕ :=
  let (_, before, pred, _, after, cut) := ctx
  (before.length + after.length + 2) * (W + 1) + (cut + (pred.2.drop (cut + 1)).length + 2)

/-- A fixed preprocessing polynomial suffices for the spliced artifact. Its argument is the
encoded primitive job, which excludes the subsequent adversary tape and its allocations. -/
theorem exists_artifact_time_bound :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧
      ∀ (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
        (TE SE : (ℕ × List Bool × Bool) × List Bool → ℕ),
      ComputableInO (fun p => evalE p.1 p.2) (encProd (encKeyedInput encBool) encBits)
        encBits TE SE →
      ∀ R Q L W : ModLinkGuessJob → ℕ,
      (∀ j, ∀ k ∈ keys (Scheme.linkStateDecoder.decode j.saved), k.2.length ≤ W j) →
      (∀ j, ∀ k ∈ keys (Scheme.linkStateDecoder.decode j.saved), ∀ b, ∀ tape : List Bool,
        tape.length = j.primitive.encCoins → TE ((j.primitive.n, k.1, b), tape) ≤ R j) →
      (∀ j, ∀ k ∈ keys (Scheme.linkStateDecoder.decode j.saved), ∀ b, ∀ tape : List Bool,
        tape.length = j.primitive.encCoins → SE ((j.primitive.n, k.1, b), tape) ≤ Q j) →
      (∀ j, ∀ k ∈ keys (Scheme.linkStateDecoder.decode j.saved), ∀ b, ∀ tape : List Bool,
        tape.length = j.primitive.encCoins → (evalE (j.primitive.n, k.1, b) tape).length ≤ L j) →
      ComputableInO (artifact evalE) encModLinkGuessJob encPublicKey
        (fun j => P (encModLinkGuessJob j).length * (L j + 1) +
          countBound (Scheme.linkStateDecoder.decode j.saved) (W j) * R j)
        (fun j => P (encModLinkGuessJob j).length * (L j + 1) + Q j) := by
  let ctx := fun j : ModLinkGuessJob => Scheme.linkStateDecoder.decode j.saved
  have hctx : ComputableInPolyTime ctx encModLinkGuessJob Scheme.encLinkState :=
    Scheme.linkStateDecoder.computableInPolyTime.comp (by fun_prop)
  dsimp only [Scheme.encLinkState] at hctx
  have htarget := hctx.snd'.snd'.snd'.fst'.prod ((ComputableInPolyTime.bitsReplicate false).comp
    (ComputableInPolyTime.length_bits.comp hctx.snd'.snd'.fst'.snd'))
  have hpublic : ComputableInPolyTime (fun j => (keys (ctx j)).map Prod.fst)
      encModLinkGuessJob (encList encBits) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.fst encBits encBits)).comp
      ((ComputableInPolyTime.listAppend (encProd encBits encBits)).comp
        (hctx.snd'.fst'.prod (ComputableInPolyTime.cons' hctx.snd'.snd'.fst'
          (ComputableInPolyTime.cons' htarget hctx.snd'.snd'.snd'.snd'.fst'))))
  obtain ⟨P, hP, hsplice⟩ := exists_spliceEncryptedKeyLinkCoins_time_bound
    (n := fun j : ModLinkGuessJob => j.primitive.n) (width := fun j => j.primitive.encCoins)
    (capacity := fun j => j.primitive.capacity) (by fun_prop) (by fun_prop) (by fun_prop)
    hctx.snd'.snd'.snd'.snd'.snd' hctx.snd'.fst' hctx.snd'.snd'.snd'.snd'.fst'
    hctx.snd'.snd'.fst' htarget (challenge := ModLinkGuessJob.challenge)
    (tape := ModLinkGuessJob.seed) (by fun_prop) (by fun_prop)
  obtain ⟨T, S, ⟨U, hU, hT⟩, ⟨V, hV, hS⟩, hpub⟩ := hpublic.exists_computableInO
  refine ⟨fun x => P x + U x + V x, by fun_prop, ?_⟩
  intro evalE TE SE he R Q L W hw ht hs hl
  have h := hpub.prod (hsplice evalE TE SE he R Q L W hw ht hs hl)
  apply h.mono 1
  · intro j
    have := hT j
    dsimp only [artifact, countBound, ctx, Function.comp_apply] at *
    nlinarith
  · intro j
    have := hS j
    dsimp only [artifact, countBound, ctx, Function.comp_apply] at *
    nlinarith

/-- Maximum of a primitive clock over the keys of the actual job, both messages and the exact
encryption tapes. This is a mathematical bound on the machine; the evaluator does not enumerate. -/
@[expose] def encryptionMax (F : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (j : ModLinkGuessJob) : ℕ :=
  listMax (fun k => listMax (fun tape => max (F ((j.primitive.n, k.1, false), tape))
    (F ((j.primitive.n, k.1, true), tape))) (BitString.enumList j.primitive.encCoins))
    (keys (Scheme.linkStateDecoder.decode j.saved))

/-- Characterize the maximum by exactly the encryption inputs available to the traversal. -/
theorem encryptionMax_le_iff {F : (ℕ × List Bool × Bool) × List Bool → ℕ}
    {j : ModLinkGuessJob} {B : ℕ} :
    encryptionMax F j ≤ B ↔ ∀ k ∈ keys (Scheme.linkStateDecoder.decode j.saved),
      ∀ b, ∀ tape : List Bool, tape.length = j.primitive.encCoins →
        F ((j.primitive.n, k.1, b), tape) ≤ B := by
  constructor
  · intro h k hk b tape ht
    have hm := le_listMax (f := fun t => max (F ((j.primitive.n, k.1, false), t))
      (F ((j.primitive.n, k.1, true), t))) (BitString.mem_enumList.mpr ht)
    have hkey := le_listMax (f := fun k : List Bool × List Bool => listMax (fun t =>
      max (F ((j.primitive.n, k.1, false), t)) (F ((j.primitive.n, k.1, true), t)))
      (BitString.enumList j.primitive.encCoins)) hk
    have hbit : F ((j.primitive.n, k.1, b), tape) ≤
        max (F ((j.primitive.n, k.1, false), tape)) (F ((j.primitive.n, k.1, true), tape)) := by
      cases b <;> first | exact le_max_left _ _ | exact le_max_right _ _
    exact hbit.trans (hm.trans (hkey.trans h))
  · intro h
    apply listMax_le
    intro k hk
    exact listMax_le fun t ht =>
      max_le (h k hk false t (BitString.mem_enumList.mp ht))
        (h k hk true t (BitString.mem_enumList.mp ht))

/-- Maximum secret width in the reconstructed key chain. -/
@[expose] def keyWidth (j : ModLinkGuessJob) : ℕ :=
  listMax (fun k => k.2.length) (keys (Scheme.linkStateDecoder.decode j.saved))

open Probability

/-- On either supported encrypted-link world the reconstructed keys are bounded by genuine
key-generation support. The selected secret bit bounds the split traversal. -/
theorem supported_link_context (E : Scheme) (coins depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (j : ModLinkGuessJob) (pkBound : ℕ) (target : List Bool × List Bool)
    (choice : (Bool × Bool) × List Bool)
    (hsaved : j.saved = choice.2)
    (hchoice : choice ∈ (ProbComp.eval ((E.modLinkAdversary coins depth capacity test).choose
      j.primitive.n target.1)).support)
    (htarget : target ∈ (ProbComp.eval (E.keyGen j.primitive.n)).support)
    (hkeys : ∀ key ∈ (ProbComp.eval (E.keyGen j.primitive.n)).support,
      key.1.length ≤ pkBound ∧ key.2.length ≤ capacity j.primitive.n)
    (henabled : (Scheme.linkStateDecoder.decode j.saved).1 = true) :
    let ctx := Scheme.linkStateDecoder.decode j.saved
    let D := depth j.primitive.n
    let C := capacity j.primitive.n
    let (_, before, pred, _, after, cut) := ctx
    before.length + after.length + 1 = D ∧ cut < pred.2.length ∧
      j.saved.length ≤ Scheme.linkStateLengthBound D C pkBound ∧
      (∀ k ∈ keys ctx, k.1.length ≤ pkBound ∧ k.2.length ≤ C) ∧
      j.keyWidth ≤ C ∧ countBound ctx j.keyWidth ≤ 8 * (D * C + 1) := by
  rcases E.modLinkAdversary_choose_support coins depth capacity test j.primitive.n target.1
      choice hchoice with rfl | ⟨before, pred, after, cut, hlen, hknown, hcap, hcut, rfl⟩
  · simp [hsaved, Scheme.rejectLinkChoice] at henabled
  simp only [hsaved, Scheme.linkStateDecoder_decode_active]
  have known k (hk : k ∈ before ++ pred :: after) := hkeys k (hknown k hk)
  have hpred := known pred (by simp)
  have bound (k) (hk : k ∈ keys (true, before, pred, target.1, after, cut)) :
      k.1.length ≤ pkBound ∧ k.2.length ≤ capacity j.primitive.n := by
    simp only [keys, List.mem_append, List.mem_cons] at hk
    rcases hk with h | rfl | rfl | h
    · exact known _ (by simp [h])
    · exact hpred
    · exact ⟨(hkeys _ htarget).1, by simpa [replacement] using hpred.2⟩
    · exact known _ (by simp [h])
  have hw : j.keyWidth ≤ capacity j.primitive.n := by
    unfold keyWidth
    rw [hsaved]
    simp only [Scheme.linkStateDecoder_decode_active]
    exact listMax_le fun k hk => (bound k hk).2
  refine ⟨hlen, hcut, Scheme.length_activeLinkState_le _ _ _ _ _ _ _ _ hlen.le
    (fun k hk => known k (by simp [hk])) hpred (hkeys _ htarget).1
    (fun k hk => known k (by simp [hk])) hcap.le, bound, hw, ?_⟩
  have hd : 1 ≤ depth j.primitive.n := by omega
  have hc : 1 ≤ capacity j.primitive.n := by omega
  have hprod := Nat.mul_le_mul (show before.length + after.length + 2 ≤ depth j.primitive.n + 1
    by omega) (Nat.succ_le_succ hw)
  have hdc := Nat.mul_le_mul_left (depth j.primitive.n) hc
  have hcd := Nat.mul_le_mul_right (capacity j.primitive.n) hd
  simp only [countBound, List.length_drop]
  nlinarith only [hprod, hdc, hcd, hcap, hpred.2, Nat.sub_le pred.2.length (cut + 1)]

/-- On the exact splice prefix the replayed artifact comes from the actual splice distribution.
In particular both its encoding and its first public key satisfy the bounds required by the
two adaptive callback stages. -/
theorem artifact_size_of_exact_seed (E : Scheme)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (j : ModLinkGuessJob) (pkBound ctBound : ℕ)
    (hkeys : ∀ k ∈ keys (Scheme.linkStateDecoder.decode j.saved),
      k.1.length ≤ pkBound ∧ k.2.length ≤ j.primitive.capacity)
    (hcut : let (_, _, pred, _, _, cut) := Scheme.linkStateDecoder.decode j.saved
      cut < pred.2.length)
    (hdepth : let (_, before, _, _, after, _) := Scheme.linkStateDecoder.decode j.saved
      before.length + after.length + 1 = j.primitive.depth)
    (hcipher : j.challenge.length ≤ ctBound)
    (hseed : j.seed.length = (j.primitive.depth * j.primitive.capacity - 1) * j.primitive.encCoins)
    (hencrypt : ∀ pk, pk.length ≤ pkBound → ∀ bit,
      ProbComp.eval (E.encrypt j.primitive.n pk bit) =
        (BitString.uniformList j.primitive.encCoins).map (evalE (j.primitive.n, pk, bit)) ∧
      ∀ ct ∈ (ProbComp.eval (E.encrypt j.primitive.n pk bit)).support, ct.length ≤ ctBound) :
    (encPublicKey (j.artifact evalE)).length ≤
        publicKeyLengthBound j.primitive.depth j.primitive.capacity pkBound ctBound ∧
      ((j.artifact evalE).1.getD 0 []).length ≤ pkBound := by
  let ctx := Scheme.linkStateDecoder.decode j.saved
  have law := E.eval_spliceEncryptedKeyLink_eq_map_coins evalE j.primitive.n j.primitive.encCoins
    j.primitive.capacity ctx.2.1 ctx.2.2.1 (replacement ctx) ctx.2.2.2.2.1 ctx.2.2.2.2.2
    j.challenge hcut (fun k hk => (hkeys k hk).2) (fun k hk b => (hencrypt _ (hkeys k hk).1 b).1)
  have hmem : (j.artifact evalE).2 ∈ (ProbComp.eval (E.spliceEncryptedKeyLink j.primitive.n
      ctx.2.1 ctx.2.2.1 (replacement ctx) ctx.2.2.2.2.1 ctx.2.2.2.2.2 j.challenge)).support := by
    rw [law, PMF.mem_support_map_iff]
    exact ⟨j.seed, BitString.mem_support_uniformList_iff.mpr
      (by simpa only [ctx, hdepth] using hseed), rfl⟩
  constructor
  · rw [← hdepth]
    exact length_encPublicKey_support_splice_le hcut hkeys
      (fun k hk b => (hencrypt _ (hkeys k hk).1 b).2) hcipher hmem
  · change (((keys ctx).map Prod.fst).getD 0 []).length ≤ pkBound
    have hkeys' : ∀ k ∈ keys ctx, k.1.length ≤ pkBound ∧ k.2.length ≤ j.primitive.capacity := hkeys
    cases hbefore : ctx.2.1 with
    | nil =>
      have h := (hkeys' ctx.2.2.1 (by simp [keys, hbefore])).1
      simpa [keys, hbefore] using h
    | cons k ks =>
      have h := (hkeys' k (by simp [keys, hbefore])).1
      simpa [keys, hbefore] using h

end ModLinkGuessJob

/-- Raw input of the original tagged guessing stage. -/
abbrev ModLeveledGuessInput := ModLeveledGameParameters × List Bool × List Bool × List Bool

/-- The artifact and suffix supplied to the adaptive public-key game. -/
abbrev ModLeveledGuessTestInput :=
  (ℕ × List (List Bool) × List (List (List Bool))) × ℕ × ℕ × List Bool

/-- Encoding expected by the charged adaptive public-key game. -/
abbrev encModLeveledGuessTestInput := encProd (encProd encUnary encPublicKey)
  (encProd encUnary (encProd encUnary encBits))

namespace ModLeveledGuessInput

/-- Only primitive parameters and the untagged saved link state enter the decoder's polynomial. -/
@[expose] def core (x : ModLeveledGuessInput) :=
  let (p, state, _, _) := x
  (p.primitive, state.tail.tail)

/-- Enabled flag and encryption prefix length decoded from the saved link context. -/
@[expose] def spliceLayout (p : ModLeveledPrimitiveParameters × List Bool) : Bool × ℕ :=
  let (m, saved) := p
  let (enabled, before, _, _, after, _) := Scheme.linkStateDecoder.decode saved
  (enabled, ((before.length + after.length + 1) * m.capacity - 1) * m.encCoins)

/-- The splice consumes the designated prefix of the actual tape. -/
@[expose] def job (x : ModLeveledGuessInput) : ModLinkGuessJob :=
  let (p, state, challenge, tape) := x
  ⟨p.primitive, state.tail.tail, challenge, tape.take (spliceLayout (core x)).2⟩

/-- Active-world input retains the adversary suffix after the actual splice. -/
@[expose] def testArg (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (x : ModLeveledGuessInput) : ModLeveledGuessTestInput :=
  let (p, _, _, tape) := x
  ((p.primitive.n, (job x).artifact evalE), p.chooseCoins, p.primitive.encCoins,
    tape.drop (spliceLayout (core x)).2)

/-- The zero-link branch sends only the designated guessing prefix to the adversary. -/
@[expose] def directArg (x : ModLeveledGuessInput) :=
  let (p, state, challenge, tape) := x
  ((p.primitive.n, state.tail.tail, false :: challenge), tape.take p.guessCoins)

/-- Branch-sensitive resource bound. The decoder runs only on link tags, and each enabled
link charges the actual spliced artifact and the matching adaptive game. -/
@[expose] def cost (P : ℕ → ℕ) (A : ModLinkGuessJob → ℕ)
    (G : (ℕ × List Bool × List Bool) × List Bool → ℕ) (H : Bool → ModLeveledGuessTestInput → ℕ)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool) (x : ModLeveledGuessInput) : ℕ :=
  let (_, state, _, _) := x
  (encModLeveledGuessReplay x).length +
    if state.headD true then (if state.tail.headD true then 0 else G (directArg x))
    else P (encProd encModLeveledPrimitiveParameters encBits (core x)).length +
      if (spliceLayout (core x)).1 then A (job x) + H (state.tail.headD true) (testArg evalE x)
      else 0

/-- Native tag dispatch. Only an enabled encrypted link computes its artifact, and the direct
guess uses the original untagged saved state and the prescribed guessing prefix. -/
theorem exists_dispatch_time_bound :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧
      ∀ (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
        (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
        (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool)
        (TA SA : ModLinkGuessJob → ℕ)
        (TG SG : (ℕ × List Bool × List Bool) × List Bool → ℕ)
        (TH SH : Bool → ModLeveledGuessTestInput → ℕ),
      ComputableInO (ModLinkGuessJob.artifact evalE) encModLinkGuessJob encPublicKey TA SA →
      ComputableInO (fun p => evalGu p.1 p.2) (encProd (encKeyedInput encBits) encBits)
        encBool TG SG →
      (∀ bit, ComputableInO (fun p : ModLeveledGuessTestInput =>
        publicKeyGameCoins evalCh evalE evalGu bit p.2.1 p.2.2.1 p.1 p.2.2.2)
        encModLeveledGuessTestInput encBool (TH bit) (SH bit)) →
      ComputableInO (fun x : ModLeveledGuessInput => x.1.guess evalCh evalE evalGu
        x.2.1 x.2.2.1 x.2.2.2) encModLeveledGuessReplay encBool
        (cost P TA TG TH evalE) (cost P SA SG SH evalE) := by
  let coreEnc := encProd encModLeveledPrimitiveParameters encBits
  let ctx := fun p : ModLeveledPrimitiveParameters × List Bool => Scheme.linkStateDecoder.decode p.2
  have hd : ComputableInPolyTime ctx coreEnc Scheme.encLinkState :=
    Scheme.linkStateDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
  dsimp only [Scheme.encLinkState] at hd
  have hb := (ComputableInPolyTime.length (encProd encBits encBits)).comp hd.snd'.fst'
  have ha := (ComputableInPolyTime.length (encProd encBits encBits)).comp
    hd.snd'.snd'.snd'.snd'.fst'
  have hcap : ComputableInPolyTime (fun p => p.1.capacity) coreEnc encUnary := by
    dsimp [coreEnc]
    fun_prop
  have hec : ComputableInPolyTime (fun p => p.1.encCoins) coreEnc encUnary := by
    dsimp [coreEnc]
    fun_prop
  have hcount : ComputableInPolyTime
      (fun p => (((ctx p).2.1.length + (ctx p).2.2.2.2.1.length + 1) * p.1.capacity - 1) *
        p.1.encCoins) coreEnc encUnary := by fun_prop
  have hlayout : ComputableInPolyTime spliceLayout coreEnc (encProd encBool encUnary) :=
    hd.fst'.prod hcount
  obtain ⟨T, S, ⟨U, hU, ht⟩, ⟨V, hV, hs⟩, hl⟩ := hlayout.exists_computableInO
  let P := fun n => U n + V n
  have hl' := hl.mono 1
    (T' := fun p => P (coreEnc p).length) (S' := fun p => P (coreEnc p).length)
    (fun p => by have h := ht p; dsimp only [Function.comp_apply] at h; dsimp [P]; omega)
    (fun p => by have h := hs p; dsimp only [Function.comp_apply] at h; dsimp [P]; omega)
  refine ⟨P, by dsimp [P]; fun_prop, ?_⟩
  intro evalCh evalE evalGu TA SA TG SG TH SH hart hg htest
  let payload := encProd encBits (encProd encBits encBits)
  have hm := ComputableInO.fst encModLeveledGameParameters payload
  have hrest := ComputableInO.snd encModLeveledGameParameters payload
  have hp := encModLeveledGameParameters_primitive_inO.comp_linear hm
  have hn := encModLeveledPrimitiveParameters_n_inO.comp_linear hp
  have hqe := encModLeveledPrimitiveParameters_encCoins_inO.comp_linear hp
  have hch := encModLeveledGameParameters_chooseCoins_inO.comp_linear hm
  have hgu := encModLeveledGameParameters_guessCoins_inO.comp_linear hm
  have hhead := ComputableInO.of_linear
    (ComputableInDegree.headD (enc₁ := encBool) (enc := encBits) true)
  have htail := ComputableInO.of_linear (ComputableInDegree.tail (enc₁ := encBool) (enc := encBits))
  have hfirst := hhead.comp_linear hrest.fst'
  have htail1 := htail.comp_linear hrest.fst'
  have hsecond := hhead.comp_linear htail1
  have hsaved := htail.comp_linear htail1
  have hct := hrest.snd'.fst'
  have htape := hrest.snd'.snd'
  have htake := ComputableInO.of_linear ComputableInDegree.bitsTake
  have hdrop := ComputableInO.of_linear ComputableInDegree.bitsDrop
  have hlc := hl'.comp (hp.prod hsaved)
  have hjob := encModLinkGuessJob_mk_inO hp hsaved hct (htake.comp_linear (htape.prod hlc.snd'))
  have harg := (hn.prod (hart.comp hjob)).prod
    (hch.prod (hqe.prod (hdrop.comp_linear (htape.prod hlc.snd'))))
  have htag := (ComputableInO.constZero (encMid := encBits) [false]).append (encOut := encBits)
    (g := fun x => false :: x.2.2.1) hct (fun _ => rfl)
  have hdirect := hg.comp ((hn.prod (hsaved.prod htag)).prod (htake.comp_linear (htape.prod hgu)))
  have hfalse := ComputableInO.constZero
    (encIn := encModLeveledGuessReplay) (encMid := encBool) false
  have hlink (bit : Bool) := hlc.fst'.ite ((htest bit).comp harg) hfalse
  have hall := hfirst.ite (hsecond.ite hfalse hdirect) (hsecond.ite (hlink true) (hlink false))
  apply hall.mono 32 <;> rintro ⟨p, state, challenge, tape⟩ <;>
    dsimp only [Function.comp_apply, cost, core, job, testArg, directArg, encModLeveledGuessReplay,
      coreEnc, payload] <;>
    by_cases h₁ : state.headD true = true <;> by_cases h₂ : state.tail.headD true = true <;>
    by_cases h₃ : (spliceLayout (p.primitive, state.tail.tail)).1 = true <;>
    simp (config := { failIfUnchanged := false }) only [Bool.not_eq_true] at h₁ h₂ h₃ <;>
    simp only [h₁, h₂, h₃, Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- The three dependent callback arguments of the adaptive public-key test, in call order. -/
@[expose] def withTestArgs {α : Type*}
    (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (bit : Bool) (p : ModLeveledGuessTestInput)
    (use : ((ℕ × List Bool) × List Bool) → ((ℕ × List Bool × Bool) × List Bool) →
      ((ℕ × List Bool × List Bool) × List Bool) → α) : α :=
  let ((n, artifact), qCh, qE, tape) := p
  let c := ((n, encPublicKey artifact), tape.take qCh)
  let (messages, saved) := evalCh c.1 c.2
  let rest := tape.drop qCh
  let e := ((n, artifact.1.getD 0 [], if bit then messages.2 else messages.1), rest.take qE)
  let g := ((n, saved, false :: evalE e.1 e.2), rest.drop qE)
  use c e g

/-- Adaptive primitive, choice and guess clocks at the inputs actually evaluated in one
public-key test. -/
@[expose] def testCost (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (C : (ℕ × List Bool) × List Bool → ℕ) (E : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (G : (ℕ × List Bool × List Bool) × List Bool → ℕ)
    (bit : Bool) (p : ModLeveledGuessTestInput) : ℕ :=
  withTestArgs evalCh evalE bit p fun c e g =>
    (encModLeveledGuessTestInput p).length + C c + E e + G g

/-- Time pays for the traversal; workspace only stores the largest individual primitive call. -/
@[expose] def artifactCost (time : Bool) (P : ℕ → ℕ)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (E : (ℕ × List Bool × Bool) × List Bool → ℕ) (j : ModLinkGuessJob) : ℕ :=
  P (encModLinkGuessJob j).length * (j.encryptionMax (fun p => (evalE p.1 p.2).length) + 1) +
    if time then ModLinkGuessJob.countBound (Scheme.linkStateDecoder.decode j.saved) j.keyWidth *
      j.encryptionMax E else j.encryptionMax E

/-- The original guess's native splice and adaptive test costs in either resource. -/
@[expose] noncomputable def componentCost (P D : ℕ → ℕ) (time : Bool)
    (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (C : (ℕ × List Bool) × List Bool → ℕ) (E : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (G : (ℕ × List Bool × List Bool) × List Bool → ℕ) (x : ModLeveledGuessInput) : ℕ :=
  cost D (artifactCost time P evalE E) G (testCost evalCh evalE C E G) evalE x

/-- The original tagged guessing stage has a native certificate from its three actual callbacks.
The fixed polynomials take only primitive data, and the actual tape and adversary state enter
the dispatch bound linearly. -/
theorem exists_guess_time_bound :
    ∃ P D : ℕ → ℕ, PolynomiallyBounded P ∧ PolynomiallyBounded D ∧
      ∀ (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
        (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
        (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool)
        (TC SC : (ℕ × List Bool) × List Bool → ℕ)
        (TE SE : (ℕ × List Bool × Bool) × List Bool → ℕ)
        (TG SG : (ℕ × List Bool × List Bool) × List Bool → ℕ),
      ComputableInO (fun p => evalCh p.1 p.2) encChooseCoinsInput
        (Encryption.encChoiceOut encBool) TC SC →
      ComputableInO (fun p => evalE p.1 p.2) (encProd (encKeyedInput encBool) encBits)
        encBits TE SE →
      ComputableInO (fun p => evalGu p.1 p.2) (encProd (encKeyedInput encBits) encBits)
        encBool TG SG →
      ComputableInO (fun x : ModLeveledGuessInput => x.1.guess evalCh evalE evalGu
        x.2.1 x.2.2.1 x.2.2.2) encModLeveledGuessReplay encBool
        (componentCost P D true evalCh evalE TC TE TG)
        (componentCost P D false evalCh evalE SC SE SG) := by
  obtain ⟨P, hP, ha⟩ := ModLinkGuessJob.exists_artifact_time_bound
  obtain ⟨D, hD, hd⟩ := exists_dispatch_time_bound
  refine ⟨P, D, hP, hD, ?_⟩
  intro evalCh evalE evalGu TC SC TE SE TG SG hc he hg
  refine hd evalCh evalE evalGu _ _ TG SG _ _ ?_ hg ?_
  · apply ha evalE TE SE he (ModLinkGuessJob.encryptionMax TE) (ModLinkGuessJob.encryptionMax SE)
      (ModLinkGuessJob.encryptionMax (fun p => (evalE p.1 p.2).length)) ModLinkGuessJob.keyWidth
    · exact fun _ _ hk => le_listMax (f := fun k : List Bool × List Bool => k.2.length) hk
    · exact fun j => (ModLinkGuessJob.encryptionMax_le_iff (F := TE) (j := j)).mp le_rfl
    · exact fun j => (ModLinkGuessJob.encryptionMax_le_iff (F := SE) (j := j)).mp le_rfl
    · exact fun j => (ModLinkGuessJob.encryptionMax_le_iff
        (F := fun p => (evalE p.1 p.2).length) (j := j)).mp le_rfl
  · exact computableInO_publicKeyGameCoins evalCh evalE evalGu TC SC TE SE TG SG hc he hg

end ModLeveledGuessInput

end Cslib.Crypto.Homomorphic.Leveled
