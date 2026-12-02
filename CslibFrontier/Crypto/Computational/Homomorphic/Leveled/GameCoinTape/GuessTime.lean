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

end Cslib.Crypto.Homomorphic.Leveled
