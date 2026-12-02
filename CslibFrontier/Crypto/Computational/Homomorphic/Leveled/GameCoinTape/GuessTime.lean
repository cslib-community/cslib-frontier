/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.Composition
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Time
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
  (ctx.2.2.2.1, List.replicate ctx.2.2.1.2.length false)

/-- The chain passed to the adaptive game, including the challenge public key. -/
@[expose] def keys (ctx : Scheme.LinkState) : List (List Bool × List Bool) :=
  ctx.2.1 ++ ctx.2.2.1 :: replacement ctx :: ctx.2.2.2.2.1

/-- The original splice and public-key list used in either encrypted-link world. -/
@[expose] def artifact (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (j : ModLinkGuessJob) : List (List Bool) × List (List (List Bool)) :=
  let ctx := Scheme.linkStateDecoder.decode j.saved
  ((keys ctx).map Prod.fst, Scheme.spliceEncryptedKeyLinkCoins evalE j.primitive.n
    j.primitive.encCoins j.primitive.capacity ctx.2.1 ctx.2.2.1 (replacement ctx)
    ctx.2.2.2.2.1 ctx.2.2.2.2.2 j.challenge j.seed)

/-- The row traversal and the selected split row each retain their encryption clocks. -/
@[expose] def countBound (ctx : Scheme.LinkState) (W : ℕ) : ℕ :=
  (ctx.2.1.length + ctx.2.2.2.2.1.length + 2) * (W + 1) +
    (ctx.2.2.2.2.2 + (ctx.2.2.1.2.drop (ctx.2.2.2.2.2 + 1)).length + 2)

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
@[expose] def core (x : ModLeveledGuessInput) := (x.1.primitive, x.2.1.tail.tail)

/-- Enabled flag and encryption prefix length decoded from the saved link context. -/
@[expose] def spliceLayout (p : ModLeveledPrimitiveParameters × List Bool) : Bool × ℕ :=
  let ctx := Scheme.linkStateDecoder.decode p.2
  (ctx.1, ((ctx.2.1.length + ctx.2.2.2.2.1.length + 1) * p.1.capacity - 1) * p.1.encCoins)

/-- The splice consumes the designated prefix of the actual tape. -/
@[expose] def job (x : ModLeveledGuessInput) : ModLinkGuessJob :=
  ⟨x.1.primitive, x.2.1.tail.tail, x.2.2.1, x.2.2.2.take (spliceLayout (core x)).2⟩

/-- Active-world input retains the adversary suffix after the actual splice. -/
@[expose] def testArg (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (x : ModLeveledGuessInput) : ModLeveledGuessTestInput :=
  ((x.1.primitive.n, (job x).artifact evalE), x.1.chooseCoins, x.1.primitive.encCoins,
    x.2.2.2.drop (spliceLayout (core x)).2)

/-- The zero-link branch sends only the designated guessing prefix to the adversary. -/
@[expose] def directArg (x : ModLeveledGuessInput) :=
  ((x.1.primitive.n, x.2.1.tail.tail, false :: x.2.2.1), x.2.2.2.take x.1.guessCoins)

/-- Branch-sensitive resource bound. The decoder runs only on link tags, and each enabled
link charges the actual spliced artifact and the matching adaptive game. -/
@[expose] def cost (P : ℕ → ℕ) (A : ModLinkGuessJob → ℕ)
    (G : (ℕ × List Bool × List Bool) × List Bool → ℕ) (H : Bool → ModLeveledGuessTestInput → ℕ)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool) (x : ModLeveledGuessInput) : ℕ :=
  (encModLeveledGuessReplay x).length +
    if x.2.1.headD true then (if x.2.1.tail.headD true then 0 else G (directArg x))
    else P (encProd encModLeveledPrimitiveParameters encBits (core x)).length +
      if (spliceLayout (core x)).1 then A (job x) + H (x.2.1.tail.headD true) (testArg evalE x)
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
  have ha := (ComputableInPolyTime.length (encProd encBits encBits)).comp hd.snd'.snd'.snd'.snd'.fst'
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
  have hm := ComputableInO.fst encModLeveledGameParameters (encProd encBits (encProd encBits encBits))
  have hrest := ComputableInO.snd encModLeveledGameParameters (encProd encBits (encProd encBits encBits))
  have hp := encModLeveledGameParameters_primitive_inO.comp_linear hm
  have hn := encModLeveledPrimitiveParameters_n_inO.comp_linear hp
  have hqe := encModLeveledPrimitiveParameters_encCoins_inO.comp_linear hp
  have hch := encModLeveledGameParameters_chooseCoins_inO.comp_linear hm
  have hgu := encModLeveledGameParameters_guessCoins_inO.comp_linear hm
  have hhead := ComputableInO.of_linear (ComputableInDegree.headD (enc₁ := encBool) (enc := encBits) true)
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
  have htag := (ComputableInO.constZero (encMid := encBits) [false]).append (encOut := encBits) (g := fun x => false :: x.2.2.1) hct (fun _ => rfl)
  have hdirect := hg.comp ((hn.prod (hsaved.prod htag)).prod (htake.comp_linear (htape.prod hgu)))
  have hfalse := ComputableInO.constZero (encIn := encModLeveledGuessReplay) (encMid := encBool) false
  have hlink (bit : Bool) := hlc.fst'.ite ((htest bit).comp harg) hfalse
  have hall := hfirst.ite (hsecond.ite hfalse hdirect) (hsecond.ite (hlink true) (hlink false))
  apply hall.mono 32 <;> intro x <;>
    dsimp only [Function.comp_apply, cost, core, job, testArg, directArg, encModLeveledGuessReplay,
      coreEnc] <;>
    by_cases h₁ : x.2.1.headD true = true <;> by_cases h₂ : x.2.1.tail.headD true = true <;>
    by_cases h₃ : (spliceLayout (x.1.primitive, x.2.1.tail.tail)).1 = true <;>
    simp (config := { failIfUnchanged := false }) only [Bool.not_eq_true] at h₁ h₂ h₃ <;>
    simp only [h₁, h₂, h₃, Bool.false_eq_true, ite_false, ite_true] <;> omega

end ModLeveledGuessInput

end Cslib.Crypto.Homomorphic.Leveled
