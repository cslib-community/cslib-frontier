/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Hybrid
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.Encryption.PolyTime
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Traverse.CoinTape
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Security of an acyclic encrypted-key chain: reduction, saved tapes, games and runtime

Base IND-CPA security hides every secret-key bit encrypted in the public acyclic chain. The
reduction embeds the challenge public key immediately after a freshly generated predecessor
key, saving only keys it generated itself, the challenge public key, and the selected bit index.
It replaces links from the end of the chain and bits from the beginning of each secret, sampling
both coordinates uniformly from polynomially bounded dyadic ranges.

This module packages the ordered primitive encryption calls, the two-stage reduction algorithms,
saved-tape replay for encrypted links and the guessing stage, exact game simulation identities,
uniform strict PPT certificates, and the resulting asymptotic indistinguishability theorem. The
secret-width function need not be computable: a native key-generation certificate supplies an
executable polynomial cap, while equality of supported secret lengths justifies the unknown
target-secret substitution. No decryption correctness or bootstrappability assumption is used.

## Main definitions

* `Cslib.Crypto.Homomorphic.Leveled.bitEncryptionCalls`: primitive calls for one plaintext row.
* `Cslib.Crypto.Homomorphic.Leveled.keyLinkEncryptionCalls`: primitive calls on adjacent links.
* `Cslib.Crypto.Homomorphic.Leveled.spliceEncryptionCalls`: primitive calls of an active splice.
* `Cslib.Crypto.Homomorphic.Scheme.LinkState`: the explicitly encoded simulation context.
* `Cslib.Crypto.Homomorphic.Scheme.chooseLinkAt`: generate the known keys and challenge messages.
* `Cslib.Crypto.Homomorphic.Scheme.guessLink`: splice the challenge into the public artifact.
* `Cslib.Crypto.Homomorphic.Scheme.linkAdversaryAt`: the reduction at supplied index families.
* `Cslib.Crypto.Homomorphic.Scheme.linkAdversary`: select link and bit indices uniformly.
* `Cslib.Crypto.Homomorphic.Scheme.encryptKeyLinksCoins`: replay real or zero encrypted links.
* `Cslib.Crypto.Homomorphic.Scheme.spliceEncryptedKeyLinkCoins`: replay the active boundary.
* `Cslib.Crypto.Homomorphic.Scheme.guessLinkCoins`: deterministic replay of the original guess.

## Main results

* `Cslib.Crypto.Homomorphic.Scheme.guessLink_active`: the exact response to an encoded context.
* `Cslib.Crypto.Homomorphic.Scheme.guessLink_reject`: a rejected coordinate always returns false.
* `Cslib.Crypto.Homomorphic.Scheme.eval_encryptKeyLinks_eq_map_coins`: exact padded link law.
* `Cslib.Crypto.Homomorphic.Scheme.eval_spliceEncryptedKeyLink_eq_map_coins`: one fewer
  component seed at the challenge.
* `Cslib.Crypto.Homomorphic.Scheme.spliceEncryptedKeyLinkCoins_congr_of_calls`: replacing
  encryption replies outside the executed calls preserves the replayed splice.
* `Cslib.Crypto.Homomorphic.Scheme.chooseLinkAt_support`: supported choices retain valid keys
  and a valid selected secret bit, or are the original rejection.
* `Cslib.Crypto.Homomorphic.Scheme.eval_guessLink_active_eq_map_coins`: the active guess law.
* `Cslib.Crypto.Homomorphic.Scheme.computableInPolyTime_guessLinkCoins`: total native replay.
* `Cslib.Crypto.Homomorphic.Scheme.eval_guessLink_active`: exact simulation after inserting a
  challenge ciphertext.
* `Cslib.Crypto.Homomorphic.Scheme.eval_linkAdversaryAt`: the complete base encryption game at a
  supplied link and bit coordinate, including rejection of padding coordinates.
* `Cslib.Crypto.Homomorphic.Scheme.eval_linkAdversary`: exact uniform averaging of the concrete
  two-stage adversary.
* `Cslib.Crypto.Homomorphic.Scheme.publicKeyChainHybrid_advantage_linkAdversary`: the exact
  unsigned reduction loss for the complete public artifact.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_chooseLinkAt`: sample a complete reduction context.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_guessLink`: run the response on arbitrary saved words.
* `Cslib.Crypto.Homomorphic.Scheme.isPPT_linkAdversaryAt`: admissibility at efficient indices.
* `Cslib.Crypto.Homomorphic.Scheme.isPPT_linkAdversary`: admissibility of uniform dyadic selection.
* `Cslib.Crypto.Homomorphic.Scheme.negligible_publicKeyChainHybrid`: every native uniform test
  has negligible advantage between the actual public chain and its all-zero-link hybrid.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*, Section 2][Gentry2009]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Section 11.2][BonehShoup2023]
-/

public section

section

namespace Cslib.Crypto.Homomorphic.Leveled

/-- Primitive encryption arguments for one plaintext row, in traversal order. -/
@[expose] def bitEncryptionCalls (n width : ℕ) (pk bits tape : List Bool) :
    List ((ℕ × List Bool × Bool) × List Bool) :=
  (bits.zip (BitString.listRows bits.length width tape)).map fun (b, seed) => ((n, pk, b), seed)

private theorem bitEncryptionCalls_input {n width : ℕ} {pk bits tape : List Bool} {arg}
    (h : arg ∈ bitEncryptionCalls n width pk bits tape) :
    ∃ b ∈ bits, ∃ seed : List Bool, seed.length = width ∧ arg = ((n, pk, b), seed) := by
  obtain ⟨⟨b, seed⟩, hr, rfl⟩ := List.mem_map.mp h
  obtain ⟨hb, hs⟩ := List.of_mem_zip hr
  exact ⟨b, hb, seed, BitString.length_of_mem_listRows hs, rfl⟩

/-- Primitive encryption arguments on the adjacent key links, with their allocated seed slices. -/
@[expose] def keyLinkEncryptionCalls (n width capacity : ℕ) (zero : Bool)
    (keys : List (List Bool × List Bool)) (tape : List Bool) :
    List ((ℕ × List Bool × Bool) × List Bool) :=
  let edges := keys.zip keys.tail
  (edges.zip (BitString.listRows edges.length (capacity * width) tape)).flatMap
    fun ((source, target), edgeSeed) =>
      let bits := if zero then List.replicate source.2.length false else source.2
      bitEncryptionCalls n width target.1 bits (edgeSeed.take (bits.length * width))

/-- Every actual call is addressed to the next key, with a bit from the corresponding
plaintext row and a seed of the prescribed width. -/
theorem keyLinkEncryptionCalls_input {n width capacity : ℕ} {zero : Bool}
    {keys : List (List Bool × List Bool)} {tape : List Bool} {arg}
    (h : arg ∈ keyLinkEncryptionCalls n width capacity zero keys tape) :
    ∃ edge ∈ keys.zip keys.tail,
      let ((_, secret), pk, _) := edge
      ∃ b ∈ (if zero then List.replicate secret.length false else secret),
        ∃ seed : List Bool, seed.length = width ∧ arg = ((n, pk, b), seed) := by
  obtain ⟨⟨edge, chunk⟩, hedge, hc⟩ := List.mem_flatMap.mp h
  exact ⟨edge, (List.of_mem_zip hedge).1, bitEncryptionCalls_input hc⟩

/-- Primitive calls surrounding the already supplied challenge at one splice. -/
@[expose] def spliceBitEncryptionCalls (n width : ℕ) (pk : List Bool) (cut : ℕ)
    (suffix tape : List Bool) : List ((ℕ × List Bool × Bool) × List Bool) :=
  bitEncryptionCalls n width pk (List.replicate cut false) (tape.take (cut * width)) ++
    bitEncryptionCalls n width pk suffix (tape.drop (cut * width))

/-- Encryption arguments on the prefix, middle and suffix of the active splice, in call order. -/
@[expose] def spliceEncryptionCalls (n width capacity : ℕ)
    (before : List (List Bool × List Bool)) (predecessor next : List Bool × List Bool)
    (after : List (List Bool × List Bool)) (cut : ℕ) (tape : List Bool) :
    List ((ℕ × List Bool × Bool) × List Bool) :=
  let frontSize := before.length * (capacity * width)
  let rest := tape.drop frontSize
  let suffix := predecessor.2.drop (cut + 1)
  let midSize := (capacity - 1) * width
  keyLinkEncryptionCalls n width capacity false (before ++ [predecessor]) (tape.take frontSize) ++
    (spliceBitEncryptionCalls n width next.1 cut suffix
      ((rest.take midSize).take ((cut + suffix.length) * width)) ++
    keyLinkEncryptionCalls n width capacity true (next :: after) (rest.drop midSize))

/-- The active splice uses only the participating keys and correctly sized primitive seeds.
A challenge ciphertext inserted at the cut generates no primitive encryption call. -/
theorem spliceEncryptionCalls_input {n width capacity cut : ℕ}
    {before after : List (List Bool × List Bool)} {predecessor next : List Bool × List Bool}
    {tape : List Bool} {arg}
    (h : arg ∈ spliceEncryptionCalls n width capacity before predecessor next after cut tape) :
    ∃ key ∈ before ++ predecessor :: next :: after,
      ∃ b, ∃ seed : List Bool, seed.length = width ∧ arg = ((n, key.1, b), seed) := by
  let all := before ++ predecessor :: next :: after
  have linked {keys : List (List Bool × List Bool)} {zero : Bool} {word : List Bool}
      (hc : arg ∈ keyLinkEncryptionCalls n width capacity zero keys word)
      (hk : ∀ k ∈ keys, k ∈ all) :
      ∃ key ∈ all, ∃ b, ∃ seed : List Bool, seed.length = width ∧ arg = ((n, key.1, b), seed) := by
    obtain ⟨edge, he, b, _, seed, hs, ha⟩ := keyLinkEncryptionCalls_input hc
    exact ⟨edge.2, hk _ (List.mem_of_mem_tail (List.of_mem_zip he).2), b, seed, hs, ha⟩
  rcases List.mem_append.mp h with hf | hrest
  · apply linked hf
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact List.mem_append_left _ hk
    · rw [List.mem_singleton.mp hk]
      simp [all]
  rcases List.mem_append.mp hrest with hm | hb
  · have middle {bits word : List Bool} (hc : arg ∈ bitEncryptionCalls n width next.1 bits word) :
        ∃ key ∈ all, ∃ b, ∃ seed : List Bool,
          seed.length = width ∧ arg = ((n, key.1, b), seed) := by
      obtain ⟨b, _, seed, hs, ha⟩ := bitEncryptionCalls_input hc
      exact ⟨next, by simp [all], b, seed, hs, ha⟩
    exact (List.mem_append.mp hm).elim middle middle
  · exact linked hb fun k hk => List.mem_append_right _ (List.mem_cons_of_mem _ hk)

end Cslib.Crypto.Homomorphic.Leveled

end

end

@[expose] public section

section

namespace Cslib.Crypto.Homomorphic.Scheme

open ProbComp Probability Turing.MultiTapeTM

/-- Active flag, earlier keys, predecessor, challenge public key, later keys, and unary bit index.
Every saved secret belongs to a key generated by the reduction itself. -/
abbrev LinkState := Bool × List (List Bool × List Bool) × (List Bool × List Bool) ×
  List Bool × List (List Bool × List Bool) × ℕ

/-- Frame every saved component, including all simulator-generated secret keys. -/
def encLinkState : LinkState ↪ List Bool :=
  encProd encBool (encProd (encList (encProd encBits encBits))
    (encProd (encProd encBits encBits)
      (encProd encBits (encProd (encList (encProd encBits encBits)) encUnary))))

/-- Total saved-state parsing, reusing the standard component decoders. -/
def linkStateDecoder : Decoder encLinkState :=
  Decoder.bool.pair ((Decoder.bits.pair Decoder.bits).list.pair
    ((Decoder.bits.pair Decoder.bits).pair
      (Decoder.bits.pair ((Decoder.bits.pair Decoder.bits).list.pair Decoder.unary))))

/-- Serialize an active simulation context. -/
def activeLinkState (before : List (List Bool × List Bool))
    (predecessor : List Bool × List Bool) (challengePk : List Bool)
    (after : List (List Bool × List Bool)) (bitIndex : ℕ) : List Bool :=
  encLinkState (true, before, predecessor, challengePk, after, bitIndex)

/-- A fixed inactive saved state. -/
def rejectLinkState : List Bool := encLinkState (false, [], ([], []), [], [], 0)

/-- Both challenge messages are equal when the coordinate is rejected. -/
def rejectLinkChoice : (Bool × Bool) × List Bool := ((false, false), rejectLinkState)

@[simp] theorem linkStateDecoder_decode_active (before : List (List Bool × List Bool))
    (predecessor : List Bool × List Bool) (challengePk : List Bool)
    (after : List (List Bool × List Bool)) (bitIndex : ℕ) :
    linkStateDecoder.decode (activeLinkState before predecessor challengePk after bitIndex) =
      (true, before, predecessor, challengePk, after, bitIndex) :=
  linkStateDecoder.decode_enc _

@[simp] theorem linkStateDecoder_decode_reject :
    linkStateDecoder.decode rejectLinkState = (false, [], ([], []), [], [], 0) :=
  linkStateDecoder.decode_enc _

variable (E : Scheme)

/-- Sample every known key before choosing the predecessor's selected bit against zero.
Out-of-range bit indices return the fixed reject state. -/
def chooseLinkAt (n beforeCount afterCount bitIndex : ℕ) (challengePk : List Bool) :
    ProbComp ((Bool × Bool) × List Bool) := do
  let before ← OracleComp.replicate beforeCount (E.keyGen n)
  let predecessor ← E.keyGen n
  let after ← OracleComp.replicate afterCount (E.keyGen n)
  if bitIndex < predecessor.2.length then
    pure ((predecessor.2.getD bitIndex false, false),
      activeLinkState before predecessor challengePk after bitIndex)
  else pure rejectLinkChoice

/-- Decode the saved state and run the actual public-artifact test. The replacement secret is
used only to supply the already-zeroed outgoing link's length. -/
def guessLink
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n : ℕ) (state challengeCiphertext : List Bool) : ProbComp Bool := do
  let context := linkStateDecoder.decode state
  if context.1 then
    let (before, predecessor, targetKey, after, bitIndex) := context.2
    let target := (targetKey, List.replicate predecessor.2.length false)
    let links ← E.spliceEncryptedKeyLink n before predecessor target after bitIndex
      challengeCiphertext
    test n ((before ++ predecessor :: target :: after).map Prod.fst, links)
  else pure false

/-- An encoded active context executes the concrete splicing sampler and exposes only public
keys and encrypted links to the test. -/
@[simp] theorem guessLink_active
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n : ℕ) (before : List (List Bool × List Bool)) (predecessor : List Bool × List Bool)
    (challengePk : List Bool) (after : List (List Bool × List Bool))
    (bitIndex : ℕ) (challengeCiphertext : List Bool) :
    E.guessLink test n (activeLinkState before predecessor challengePk after bitIndex)
      challengeCiphertext = (do
        let target := (challengePk, List.replicate predecessor.2.length false)
        let links ← E.spliceEncryptedKeyLink n before predecessor target after bitIndex
          challengeCiphertext
        test n ((before ++ predecessor :: target :: after).map Prod.fst, links)) := by
  simp only [guessLink, linkStateDecoder_decode_active, ↓reduceIte]

/-- Rejecting a coordinate discards the ciphertext and never invokes the test. -/
@[simp] theorem guessLink_reject
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n : ℕ) (challengeCiphertext : List Bool) :
    E.guessLink test n rejectLinkState challengeCiphertext = pure false := by
  simp only [guessLink, linkStateDecoder_decode_reject, Bool.false_eq_true, ↓reduceIte]

/-- The complete two-stage reduction at parameter-dependent link and bit positions. -/
def linkAdversaryAt (beforeCount afterCount bitIndex : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool) :
    Encryption.Adversary where
  choose n pk := E.chooseLinkAt n (beforeCount n) (afterCount n) (bitIndex n) pk
  guess := E.guessLink test

/-- Select a reverse link index and a bit index with exact dyadic samplers. Padding link
indices reject immediately; padding bit indices are rejected by `chooseLinkAt`. -/
noncomputable def linkAdversary (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool) :
    Encryption.Adversary where
  choose n pk := do
    let reverseIndex ← sampleDyadicIndex (depth n)
    let bitIndex ← sampleDyadicIndex (capacity n)
    if reverseIndex < depth n then
      E.chooseLinkAt n (depth n - reverseIndex - 1) reverseIndex bitIndex pk
    else pure rejectLinkChoice
  guess := E.guessLink test

end Cslib.Crypto.Homomorphic.Scheme

end

end

public section

section

namespace Cslib.Crypto.Homomorphic.Scheme

open Probability Turing.MultiTapeTM Leveled

/-- Replay real (`zero = false`) or zero (`zero = true`) links. Each adjacent key pair gets
one `capacity * encCoins`-bit row, including repeated keys and repeated plaintexts. -/
@[expose] def encryptKeyLinksCoins
    (evaluate : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (n encCoins capacity : ℕ) (zero : Bool) (keys : List (List Bool × List Bool))
    (tape : List Bool) : List (List (List Bool)) :=
  List.zipWith (fun ((_, prevSk), (nextPk, _)) row =>
    let bits := if zero then List.replicate prevSk.length false else prevSk
    encryptBitsCoins evaluate n encCoins nextPk bits (row.take (bits.length * encCoins)))
    (keys.zip keys.tail) (BitString.listRows (keys.zip keys.tail).length (capacity * encCoins) tape)

private theorem exists_seed_of_mem_zip_rows {α : Type*} {a : α} {l : List α} (ha : a ∈ l)
    (width : ℕ) (tape : List Bool) :
    ∃ t, (a, t) ∈ l.zip (BitString.listRows l.length width tape) := by
  have h := List.map_fst_zip (l₁ := l) (l₂ := BitString.listRows l.length width tape) (by simp)
  obtain ⟨⟨b, t⟩, ht, rfl⟩ := List.mem_map.mp (h.symm ▸ ha)
  exact ⟨t, ht⟩

private theorem bit_call_of_mem (n width : ℕ) (pk bits tape : List Bool) {b : Bool}
    (hb : b ∈ bits) : ∃ seed, ((n, pk, b), seed) ∈ bitEncryptionCalls n width pk bits tape := by
  obtain ⟨seed, hs⟩ := exists_seed_of_mem_zip_rows hb width tape
  exact ⟨seed, List.mem_map.mpr ⟨(b, seed), hs, rfl⟩⟩

/-- The exact link sampler needs the component law only at an edge's executed plaintexts.
The recorded seed identifies the operand; its sampler uses a fresh independent block. -/
theorem eval_encryptKeyLinks_eq_map_coins_of_calls (E : Scheme)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool) (n w C : ℕ) (zero : Bool)
    (keys : List (List Bool × List Bool)) (tape : List Bool)
    (hcap : ∀ k ∈ keys, k.2.length ≤ C)
    (h : ∀ a ∈ keyLinkEncryptionCalls n w C zero keys tape,
      let ((k, pk, b), _) := a
      ProbComp.eval (E.encrypt k pk b) = (BitString.uniformList w).map (evalE (k, pk, b))) :
    ProbComp.eval (if zero then E.encryptZeroKeyLinks n keys else E.encryptKeyLinks n keys) =
      (BitString.uniformList ((keys.zip keys.tail).length * (C * w))).map
        (Scheme.encryptKeyLinksCoins evalE n w C zero keys) := by
  have hp : (if zero then E.encryptZeroKeyLinks n keys else E.encryptKeyLinks n keys) =
      (keys.zip keys.tail).mapM fun edge => E.encryptBits n edge.2.1
        (if zero then List.replicate edge.1.2.length false else edge.1.2) := by
    cases zero <;> rfl
  rw [hp]
  apply ProbComp.eval_mapM_of_uniformList
  intro edge he
  obtain ⟨row, hr⟩ := exists_seed_of_mem_zip_rows he (C * w) tape
  apply E.eval_encryptBits_eq_map_coins_of_le
  · intro b hb
    obtain ⟨seed, hs⟩ := bit_call_of_mem n w edge.2.1 _ _ hb
    exact h ((n, edge.2.1, b), seed) (List.mem_flatMap.mpr ⟨(edge, row), hr, hs⟩)
  · exact Nat.mul_le_mul_right w (by cases zero <;> simpa using hcap _ (List.of_mem_zip he).1)

/-- Every surrounding link uses an independent padded row. Component laws are required only
at the supplied keys, and only their secret lengths need fit the capacity. -/
theorem eval_encryptKeyLinks_eq_map_coins (E : Scheme)
    (evaluate : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (n encCoins capacity : ℕ) (zero : Bool) (keys : List (List Bool × List Bool))
    (hwidth : ∀ key ∈ keys, key.2.length ≤ capacity)
    (hencrypt : ∀ key ∈ keys, ∀ bit, ProbComp.eval (E.encrypt n key.1 bit) =
      (BitString.uniformList encCoins).map (evaluate (n, key.1, bit))) :
    ProbComp.eval (if zero then E.encryptZeroKeyLinks n keys else E.encryptKeyLinks n keys) =
      (BitString.uniformList ((keys.zip keys.tail).length * (capacity * encCoins))).map
        (encryptKeyLinksCoins evaluate n encCoins capacity zero keys) := by
  apply E.eval_encryptKeyLinks_eq_map_coins_of_calls evaluate n encCoins capacity zero keys []
    hwidth
  intro arg h
  obtain ⟨edge, he, bit, _, seed, _, rfl⟩ := keyLinkEncryptionCalls_input h
  exact hencrypt edge.2 (List.mem_of_mem_tail (List.of_mem_zip he).2) bit

/-- Replay the surrounding links and the active boundary splice. The middle row reserves one
fewer component seed; extra capacity within any row is ignored. -/
@[expose] def spliceEncryptedKeyLinkCoins
    (evaluate : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (n encCoins capacity : ℕ) (before : List (List Bool × List Bool))
    (predecessor next : List Bool × List Bool) (after : List (List Bool × List Bool))
    (cut : ℕ) (challenge tape : List Bool) : List (List (List Bool)) :=
  let frontSize := before.length * (capacity * encCoins)
  let middleSize := (capacity - 1) * encCoins
  let remaining := tape.drop frontSize
  let front := encryptKeyLinksCoins evaluate n encCoins capacity false (before ++ [predecessor])
    (tape.take frontSize)
  let suffix := predecessor.2.drop (cut + 1)
  let middle := spliceEncryptedBitCoins evaluate n encCoins next.1 cut suffix challenge
    ((remaining.take middleSize).take ((cut + suffix.length) * encCoins))
  let back := encryptKeyLinksCoins evaluate n encCoins capacity true (next :: after)
    (remaining.drop middleSize)
  front ++ middle :: back

variable {evalE altE : (ℕ × List Bool × Bool) → List Bool → List Bool}

private theorem encryptBits_congr {n w : ℕ} {pk bits tape : List Bool}
    (h : ∀ a ∈ bitEncryptionCalls n w pk bits tape, evalE a.1 a.2 = altE a.1 a.2) :
    Scheme.encryptBitsCoins evalE n w pk bits tape =
      Scheme.encryptBitsCoins altE n w pk bits tape := by
  simp only [Scheme.encryptBitsCoins, ← List.map_uncurry_zip_eq_zipWith]
  apply List.map_congr_left
  intro pair hp
  exact h _ (List.mem_map_of_mem hp)

/-- Replace the bit encryptor on one key chain when its replies agree on that chain's actual
plaintexts and seed slices. -/
theorem encryptKeyLinksCoins_congr_of_calls {n w cap : ℕ} {zero : Bool}
    {keys : List (List Bool × List Bool)} {tape : List Bool}
    (h : ∀ a ∈ keyLinkEncryptionCalls n w cap zero keys tape, evalE a.1 a.2 = altE a.1 a.2) :
    Scheme.encryptKeyLinksCoins evalE n w cap zero keys tape =
      Scheme.encryptKeyLinksCoins altE n w cap zero keys tape := by
  simp only [Scheme.encryptKeyLinksCoins, ← List.map_uncurry_zip_eq_zipWith]
  apply List.map_congr_left
  intro pair hp
  apply encryptBits_congr
  exact fun a ha => h a (List.mem_flatMap.mpr ⟨pair, hp, ha⟩)

/-- A splice preserves its output when the replacement evaluator agrees on each actual
encryption. The inserted challenge passes through unchanged in both executions. -/
theorem spliceEncryptedKeyLinkCoins_congr_of_calls {n w cap cut : ℕ}
    {before after : List (List Bool × List Bool)} {pred next : List Bool × List Bool}
    {challenge tape : List Bool}
    (h : ∀ a ∈ spliceEncryptionCalls n w cap before pred next after cut tape,
      evalE a.1 a.2 = altE a.1 a.2) :
    Scheme.spliceEncryptedKeyLinkCoins evalE n w cap before pred next after cut challenge tape =
      Scheme.spliceEncryptedKeyLinkCoins altE n w cap before pred next after cut
        challenge tape := by
  simp only [spliceEncryptionCalls, spliceBitEncryptionCalls, List.forall_mem_append] at h
  obtain ⟨hf, ⟨hl, hr⟩, hb⟩ := h
  simp only [Scheme.spliceEncryptedKeyLinkCoins, Scheme.spliceEncryptedBitCoins,
    encryptKeyLinksCoins_congr_of_calls hf, encryptKeyLinksCoins_congr_of_calls hb,
    encryptBits_congr hl, encryptBits_congr hr]

private theorem splice_bit_law (E : Scheme)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (n w budget : ℕ) (pk : List Bool) (cut : ℕ)
    (suffix challenge tape : List Bool)
    (h : ∀ a ∈ spliceBitEncryptionCalls n w pk cut suffix tape,
      let ((k, pk, b), _) := a
      ProbComp.eval (E.encrypt k pk b) = (BitString.uniformList w).map (evalE (k, pk, b)))
    (hbudget : (cut + suffix.length) * w ≤ budget) :
    ProbComp.eval (E.spliceEncryptedBit n pk cut suffix challenge) =
      (BitString.uniformList budget).map fun t => Scheme.spliceEncryptedBitCoins evalE n w pk
        cut suffix challenge (t.take ((cut + suffix.length) * w)) := by
  trans (BitString.uniformList ((cut + suffix.length) * w)).map
    (spliceEncryptedBitCoins evalE n w pk cut suffix challenge)
  · apply E.eval_spliceEncryptedBit_eq_map_coins
    intro b hb
    rcases List.mem_append.mp hb with hf | hs
    · obtain ⟨t, ht⟩ := bit_call_of_mem n w pk _ _ hf
      exact h _ (List.mem_append_left _ ht)
    · obtain ⟨t, ht⟩ := bit_call_of_mem n w pk _ _ hs
      exact h _ (List.mem_append_right _ ht)
  · rw [← BitString.uniformList_take hbudget, PMF.map_comp]
    rfl

/-- The exact splice law from the primitive encryptions reached before and after the supplied
challenge, with one fresh block for each executed bit. -/
theorem eval_spliceEncryptedKeyLink_eq_map_coins_of_calls (E : Scheme)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (n encCoins capacity : ℕ) (before : List (List Bool × List Bool))
    (predecessor next : List Bool × List Bool) (after : List (List Bool × List Bool))
    (cut : ℕ) (challenge tape : List Bool)
    (hcut : cut < predecessor.2.length)
    (hwidth : ∀ key ∈ before ++ predecessor :: next :: after, key.2.length ≤ capacity)
    (h : ∀ a ∈ spliceEncryptionCalls n encCoins capacity before predecessor next after cut tape,
      let ((k, pk, b), _) := a
      ProbComp.eval (E.encrypt k pk b) = (BitString.uniformList encCoins).map (evalE (k, pk, b))) :
    ProbComp.eval (E.spliceEncryptedKeyLink n before predecessor next after cut challenge) =
      (BitString.uniformList (((before.length + after.length + 1) * capacity - 1) * encCoins)).map
        (Scheme.spliceEncryptedKeyLinkCoins evalE n encCoins capacity before predecessor next after
          cut challenge) := by
  have hpred := hwidth predecessor (by simp)
  have hmemF {key} (hkey : key ∈ before ++ [predecessor]) :
      key ∈ before ++ predecessor :: next :: after := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hkey ⊢
    exact hkey.elim Or.inl (Or.inr ∘ Or.inl)
  have hmemB {key} (hkey : key ∈ next :: after) :
      key ∈ before ++ predecessor :: next :: after :=
    List.mem_append_right _ (List.mem_cons_of_mem _ hkey)
  have hfront := E.eval_encryptKeyLinks_eq_map_coins_of_calls evalE n encCoins capacity false
    (before ++ [predecessor]) _ (fun key hk => hwidth key (hmemF hk))
    (fun _ ha => h _ (List.mem_append_left _ ha))
  have hback := E.eval_encryptKeyLinks_eq_map_coins_of_calls evalE n encCoins capacity true
    (next :: after) _ (fun key hk => hwidth key (hmemB hk))
    (fun _ ha => h _ (List.mem_append_right _ (List.mem_append_right _ ha)))
  have hfrontLength : ((before ++ [predecessor]).zip (before ++ [predecessor]).tail).length =
      before.length := by simp
  have hbackLength : ((next :: after).zip (next :: after).tail).length = after.length := by simp
  simp only [Bool.false_eq_true, ↓reduceIte, hfrontLength] at hfront
  simp only [↓reduceIte, hbackLength] at hback
  have hmiddle := splice_bit_law E evalE n encCoins
    ((capacity - 1) * encCoins) next.1 cut (predecessor.2.drop (cut + 1)) challenge _
    (fun _ ha => h _ (List.mem_append_right _ (List.mem_append_left _ ha)))
    (Nat.mul_le_mul_right encCoins (by simp only [List.length_drop]; omega))
  have hsize : ((before.length + after.length + 1) * capacity - 1) * encCoins =
      before.length * (capacity * encCoins) +
        ((capacity - 1) * encCoins + after.length * (capacity * encCoins)) := by
    have : (before.length + after.length + 1) * capacity =
        before.length * capacity + after.length * capacity + capacity := by ring
    have hsub : (before.length + after.length + 1) * capacity - 1 =
        before.length * capacity + (capacity - 1) + after.length * capacity := by omega
    rw [hsub]
    ring
  simp only [pmf_norm, Scheme.spliceEncryptedKeyLink, hfront, hmiddle, hback]
  rw [hsize]
  unfold Scheme.spliceEncryptedKeyLinkCoins
  simpa only [PMF.map, Function.comp_def] using
    (BitString.uniformList_map_split3 _ _ _ _).symm

/-- The actual splice fits one fewer encryption block than the complete padded chain. The
challenge ciphertext is retained verbatim, and the selected bit must be a real secret bit. -/
theorem eval_spliceEncryptedKeyLink_eq_map_coins (E : Scheme)
    (evaluate : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (n encCoins capacity : ℕ) (before : List (List Bool × List Bool))
    (predecessor next : List Bool × List Bool) (after : List (List Bool × List Bool))
    (cut : ℕ) (challenge : List Bool)
    (hcut : cut < predecessor.2.length)
    (hwidth : ∀ key ∈ before ++ predecessor :: next :: after, key.2.length ≤ capacity)
    (hencrypt : ∀ key ∈ before ++ predecessor :: next :: after, ∀ bit,
      ProbComp.eval (E.encrypt n key.1 bit) =
        (BitString.uniformList encCoins).map (evaluate (n, key.1, bit))) :
    ProbComp.eval (E.spliceEncryptedKeyLink n before predecessor next after cut challenge) =
      (BitString.uniformList (((before.length + after.length + 1) * capacity - 1) * encCoins)).map
        (spliceEncryptedKeyLinkCoins evaluate n encCoins capacity before predecessor next after
          cut challenge) := by
  apply E.eval_spliceEncryptedKeyLink_eq_map_coins_of_calls evaluate n encCoins capacity before
    predecessor next after cut challenge [] hcut hwidth
  intro arg h
  obtain ⟨k, hk, bit, seed, _, rfl⟩ := spliceEncryptionCalls_input h
  exact hencrypt k hk bit

/-- Real and zero link replay is native polynomial time in the keys, tape, unary capacity,
and unary per-encryption seed budget. -/
@[fun_prop] theorem computableInPolyTime_encryptKeyLinksCoins
    {evaluate : (ℕ × List Bool × Bool) → List Bool → List Bool}
    (hevaluate : ComputableInPolyTime (fun (input, tape) => evaluate input tape)
      (encProd (encKeyedInput encBool) encBits) encBits)
    {α : Type} {input : α ↪ List Bool} {n encCoins capacity : α → ℕ}
    (zero : Bool) {keys : α → List (List Bool × List Bool)} {tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hcoins : ComputableInPolyTime encCoins input encUnary)
    (hcapacity : ComputableInPolyTime capacity input encUnary)
    (hkeys : ComputableInPolyTime keys input encKeyChainKeys)
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => encryptKeyLinksCoins evaluate (n a) (encCoins a)
      (capacity a) zero (keys a) (tape a)) input encKeyChainLinks := by
  unfold encryptKeyLinksCoins
  simp_rw [← List.map_uncurry_zip_eq_zipWith, Function.uncurry_def]
  cases zero <;> polytime

/-- Native boundary replay charges every saved key and the full supplied challenge ciphertext.
The certificate holds on every input; the smaller seed law additionally needs a valid bit index. -/
@[fun_prop] theorem computableInPolyTime_spliceEncryptedKeyLinkCoins
    {evaluate : (ℕ × List Bool × Bool) → List Bool → List Bool}
    (hevaluate : ComputableInPolyTime (fun (input, tape) => evaluate input tape)
      (encProd (encKeyedInput encBool) encBits) encBits)
    {α : Type} {input : α ↪ List Bool} {n encCoins capacity cut : α → ℕ}
    {before after : α → List (List Bool × List Bool)}
    {predecessor next : α → List Bool × List Bool} {challenge tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hcoins : ComputableInPolyTime encCoins input encUnary)
    (hcapacity : ComputableInPolyTime capacity input encUnary)
    (hbefore : ComputableInPolyTime before input encKeyChainKeys)
    (hpredecessor : ComputableInPolyTime predecessor input (encProd encBits encBits))
    (hnext : ComputableInPolyTime next input (encProd encBits encBits))
    (hafter : ComputableInPolyTime after input encKeyChainKeys)
    (hcut : ComputableInPolyTime cut input encUnary)
    (hchallenge : ComputableInPolyTime challenge input encBits)
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => spliceEncryptedKeyLinkCoins evaluate (n a) (encCoins a)
      (capacity a) (before a) (predecessor a) (next a) (after a) (cut a) (challenge a) (tape a))
      input encKeyChainLinks := by
  polytime [spliceEncryptedKeyLinkCoins]

end Cslib.Crypto.Homomorphic.Scheme

end

section

namespace Cslib.Crypto.Homomorphic.Scheme

open Probability Turing.MultiTapeTM

/-- Every original choice is rejected or records the sampled keys and a genuine secret bit.
In particular, validity is derived from the sampler rather than assumed of every decoded word. -/
theorem chooseLinkAt_support (E : Scheme) (n beforeCount afterCount cut : ℕ)
    (challengePk : List Bool) (choice : (Bool × Bool) × List Bool)
    (hchoice : choice ∈ (ProbComp.eval
      (E.chooseLinkAt n beforeCount afterCount cut challengePk)).support) :
    choice = rejectLinkChoice ∨ ∃ before predecessor after,
      before.length = beforeCount ∧ after.length = afterCount ∧
      (∀ key ∈ before ++ predecessor :: after, key ∈ (ProbComp.eval (E.keyGen n)).support) ∧
      cut < predecessor.2.length ∧
      choice = ((predecessor.2.getD cut false, false),
        activeLinkState before predecessor challengePk after cut) := by
  supp_cases hchoice [chooseLinkAt, ProbComp.mem_support_replicate_iff,
      apply_ite ProbComp.eval] with
    ⟨before, ⟨hbeforeLength, hbeforeKeys⟩, predecessor, hpredecessor, after,
      ⟨hafterLength, hafterKeys⟩, ⟨hcut, rfl⟩ | ⟨_, rfl⟩⟩
  · exact Or.inr ⟨before, predecessor, after, hbeforeLength, hafterLength,
      fun key hkey => by grind, hcut, rfl⟩
  · exact Or.inl rfl

/-- Replay the actual guess, including total saved-state decoding and the inactive branch.
The test receives the original public artifact and its own independent suffix of the tape. -/
@[expose] def guessLinkCoins
    (evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evaluateTest : (ℕ × List (List Bool) × List (List (List Bool))) → List Bool → Bool)
    (n encCoins capacity : ℕ) (state challenge tape : List Bool) : Bool :=
  let context := linkStateDecoder.decode state
  if context.1 then
    let (before, predecessor, targetKey, after, cut) := context.2
    let target := (targetKey, List.replicate predecessor.2.length false)
    let linkCoins := ((before.length + after.length + 1) * capacity - 1) * encCoins
    let links := spliceEncryptedKeyLinkCoins evaluateEncrypt n encCoins capacity
      before predecessor target after cut challenge (tape.take linkCoins)
    evaluateTest (n, (before ++ predecessor :: target :: after).map Prod.fst, links)
      (tape.drop linkCoins)
  else false

/-- Exact replay on a valid active context. The test law is required only on public artifacts
that can arise from the actual splice, with no simulation conclusion among the hypotheses. -/
theorem eval_guessLink_active_eq_map_coins (E : Scheme)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evaluateTest : (ℕ × List (List Bool) × List (List (List Bool))) → List Bool → Bool)
    (n encCoins testCoins capacity : ℕ) (before : List (List Bool × List Bool))
    (predecessor : List Bool × List Bool) (targetKey : List Bool)
    (after : List (List Bool × List Bool)) (cut : ℕ) (challenge : List Bool)
    (hcut : cut < predecessor.2.length)
    (hwidth : ∀ key ∈ before ++ predecessor :: after, key.2.length ≤ capacity)
    (hencrypt : ∀ pk ∈ targetKey :: (before ++ predecessor :: after).map Prod.fst, ∀ bit,
      ProbComp.eval (E.encrypt n pk bit) =
        (BitString.uniformList encCoins).map (evaluateEncrypt (n, pk, bit)))
    (htest : ∀ links ∈ (ProbComp.eval (E.spliceEncryptedKeyLink n before predecessor
        (targetKey, List.replicate predecessor.2.length false) after cut challenge)).support,
      ProbComp.eval (test n
        ((before ++ predecessor :: (targetKey, List.replicate predecessor.2.length false) ::
          after).map Prod.fst, links)) = (BitString.uniformList testCoins).map
        (evaluateTest (n, (before ++ predecessor ::
          (targetKey, List.replicate predecessor.2.length false) :: after).map Prod.fst, links))) :
    ProbComp.eval (E.guessLink test n
      (activeLinkState before predecessor targetKey after cut) challenge) =
      (BitString.uniformList
        (((before.length + after.length + 1) * capacity - 1) * encCoins + testCoins)).map
        (guessLinkCoins evaluateEncrypt evaluateTest n encCoins capacity
          (activeLinkState before predecessor targetKey after cut) challenge) := by
  let target := (targetKey, List.replicate predecessor.2.length false)
  have hmem : ∀ key ∈ before ++ predecessor :: target :: after,
      key = target ∨ key ∈ before ++ predecessor :: after := fun key hkey => by grind
  have hsplice := E.eval_spliceEncryptedKeyLink_eq_map_coins evaluateEncrypt n encCoins
    capacity before predecessor target after cut challenge hcut
    (fun key hkey => (hmem key hkey).elim
      (fun h => by simpa [h, target] using hwidth predecessor (by simp)) (hwidth key))
    (fun key hkey bit => hencrypt key.1 ((hmem key hkey).elim
      (fun h => by simp [h, target]) (fun h => List.mem_cons_of_mem _ (List.mem_map_of_mem h))) bit)
  rw [guessLink_active, ProbComp.eval_bind,
    PMF.bind_congr_on_support _ _ _ htest, hsplice, PMF.bind_map]
  unfold guessLinkCoins
  simp only [Function.comp_def, linkStateDecoder_decode_active, ↓reduceIte]
  exact (BitString.uniformList_map_split _ _ _).symm

/-- Rejected coordinates ignore every tape and the supplied challenge. -/
@[simp] theorem guessLinkCoins_reject
    (evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evaluateTest : (ℕ × List (List Bool) × List (List (List Bool))) → List Bool → Bool)
    (n encCoins capacity : ℕ) (challenge tape : List Bool) :
    guessLinkCoins evaluateEncrypt evaluateTest n encCoins capacity rejectLinkState
      challenge tape = false := by
  simp [guessLinkCoins]

/-- Deterministic replay is native polynomial time in the entire saved word, challenge, tape,
and unary budgets. This total certificate does not assume that the saved context is valid. -/
@[fun_prop] theorem computableInPolyTime_guessLinkCoins
    {evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool}
    {evaluateTest : (ℕ × List (List Bool) × List (List (List Bool))) → List Bool → Bool}
    (hencrypt : ComputableInPolyTime (fun (input, tape) => evaluateEncrypt input tape)
      (encProd (encKeyedInput encBool) encBits) encBits)
    (htest : ComputableInPolyTime (fun (input, tape) => evaluateTest input tape)
      (encProd (encProd encUnary (encProd (encList encBits) encKeyChainLinks))
        encBits) encBool)
    {α : Type} {input : α ↪ List Bool} {n encCoins capacity : α → ℕ}
    {state challenge tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hcoins : ComputableInPolyTime encCoins input encUnary)
    (hcapacity : ComputableInPolyTime capacity input encUnary)
    (hstate : ComputableInPolyTime state input encBits)
    (hchallenge : ComputableInPolyTime challenge input encBits)
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => guessLinkCoins evaluateEncrypt evaluateTest (n a)
      (encCoins a) (capacity a) (state a) (challenge a) (tape a)) input encBool := by
  polytime [guessLinkCoins]

end Cslib.Crypto.Homomorphic.Scheme

end

section

namespace Cslib.Crypto.Homomorphic.Scheme

open ProbComp Probability
open scoped NNReal

variable (E : Scheme)

/-- An active reduction reconstructs the corresponding complete bit hybrid. The target secret
is used only in this specification; the algorithm knows its length from the predecessor. -/
theorem eval_guessLink_active
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n : ℕ) (before : List (List Bool × List Bool))
    (predecessor next : List Bool × List Bool) (after : List (List Bool × List Bool))
    (cut : ℕ) (bit : Bool) (hcut : cut < predecessor.2.length)
    (hlength : next.2.length = predecessor.2.length) :
    ProbComp.eval (do
      let challenge ← E.encrypt n next.1 (if bit then false else predecessor.2.getD cut false)
      E.guessLink test n (activeLinkState before predecessor next.1 after cut) challenge) =
      ProbComp.eval (do
        let links ← E.encryptKeyLinkHybrid n before predecessor next after
          (cut + if bit then 1 else 0)
        test n ((before ++ predecessor :: next :: after).map Prod.fst, links)) := by
  have hsecret : E.encryptKeyLinkHybrid n before predecessor
      (next.1, List.replicate predecessor.2.length false) after
      (cut + if bit then 1 else 0) =
        E.encryptKeyLinkHybrid n before predecessor next after
          (cut + if bit then 1 else 0) :=
    (E.encryptKeyLinkHybrid_secret_congr n before predecessor next.1 next.2
      (List.replicate predecessor.2.length false) after _ (by simpa using hlength)).symm
  simp only [guessLink_active, ProbComp.eval_bind]
  rw [← PMF.bind_bind, ← ProbComp.eval_bind]
  cases bit <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsecret ⊢
  · rw [E.eval_spliceEncryptedKeyLink_original n before predecessor
      (next.1, List.replicate predecessor.2.length false) after cut hcut, hsecret]
    simp
  · rw [E.eval_spliceEncryptedKeyLink_zero n before predecessor
      (next.1, List.replicate predecessor.2.length false) after cut hcut, hsecret]
    simp

/-- The real single-challenge encryption game equals the chosen bit hybrid. The fixed-width
hypothesis ranges only over honestly generated keys; no decryption correctness is assumed. -/
theorem eval_linkAdversaryAt (beforeCount afterCount bitIndex : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n width : ℕ) (bit : Bool)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width) :
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.linkAdversaryAt beforeCount afterCount bitIndex test) bit n) =
      if bitIndex n < width then
        ProbComp.eval (E.publicKeyLinkHybrid n (beforeCount n) (afterCount n)
          (bitIndex n + if bit then 1 else 0) >>= test n)
      else PMF.pure false := by
  simp only [Encryption.game, Encryption.gameOn, ↓reduceIte,
    linkAdversaryAt, chooseLinkAt, bind_assoc, ProbComp.eval_bind]
  by_cases hi : bitIndex n < width
  · rw [ite_eq_left hi]
    simp only [pmf_norm, publicKeyLinkHybrid]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun next hnext => ?_
    congr 1 with before : 1
    refine Probability.PMF.bind_congr_on_support _ _ _ fun predecessor hpredecessor => ?_
    congr 1 with after : 1
    simpa only [hwidth predecessor hpredecessor, hi, ↓reduceIte, ProbComp.eval_pure,
      PMF.pure_bind, ProbComp.eval_bind] using
      E.eval_guessLink_active test n before predecessor next after (bitIndex n) bit
        (by rwa [hwidth predecessor hpredecessor])
        ((hwidth next hnext).trans (hwidth predecessor hpredecessor).symm)
  · rw [ite_eq_right hi, ← PMF.bind_const (ProbComp.eval (E.keyGen n)) (PMF.pure false)]
    congr 1 with next : 1
    rw [← PMF.bind_const
      (ProbComp.eval (OracleComp.replicate (beforeCount n) (E.keyGen n))) (PMF.pure false)]
    congr 1 with before : 1
    rw [← PMF.bind_const (ProbComp.eval (E.keyGen n)) (PMF.pure false)]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun predecessor hpredecessor => by
      simp [hwidth predecessor hpredecessor, hi, rejectLinkChoice]

/-- The actual uniformly sampled two-stage reduction realizes the exact two-coordinate game.
Every random choice and every saved-state computation is part of the concrete adversary. -/
theorem eval_linkAdversary (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n width : ℕ) (bit : Bool)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width) :
    ProbComp.eval (Encryption.game E.keyGen E.encrypt
      (E.linkAdversary depth capacity test) bit n) =
        E.keyChainHybridGame n (depth n) width (capacity n) (test n) bit := by
  simp only [pmf_norm, Encryption.game, Encryption.gameOn, ↓reduceIte, linkAdversary, bind_assoc,
    eval_sampleDyadicIndex, keyChainHybridGame]
  pmf_swap with i
  by_cases hi : i.val < depth n
  · simp only [hi, ↓reduceIte]
    pmf_swap with j
    simpa only [Encryption.game, Encryption.gameOn, ↓reduceIte,
      linkAdversaryAt, ProbComp.eval_bind, PMF.monad_pure_eq_pure] using
      E.eval_linkAdversaryAt (fun _ => depth n - i.val - 1) (fun _ => i.val)
        (fun _ => j.val) test n width bit hwidth
  · simp [hi, rejectLinkChoice]

/-- The public key-chain gap is exactly the concrete base adversary's signed gap, with the
explicit dyadic sampling loss. No maximizing coordinate or nonuniform advice is selected. -/
theorem publicKeyChainHybrid_gap_linkAdversary (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    (Game.succProbability (ProbComp.eval
      (E.publicKeyChainHybrid n (depth n) (depth n) >>= test n)) : ℝ) -
      Game.succProbability (ProbComp.eval
        (E.publicKeyChainHybrid n (depth n) 0 >>= test n)) =
      (dyadicSize (depth n) : ℝ) * dyadicSize (capacity n) *
        (Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
          (E.linkAdversary depth capacity test) false n)) -
          Game.succProbability (ProbComp.eval (Encryption.game E.keyGen E.encrypt
            (E.linkAdversary depth capacity test) true n))) := by
  rw [E.eval_linkAdversary depth capacity test n width false hwidth,
    E.eval_linkAdversary depth capacity test n width true hwidth]
  exact E.publicKeyChainHybrid_gap n (depth n) width (capacity n) hwidth hcapacity (test n)

/-- The exact unsigned reduction loss for the full public artifact. Padding contributes no
gap, including when there are no links or no secret bits. -/
theorem publicKeyChainHybrid_advantage_linkAdversary (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    Game.advantage
      (ProbComp.eval (E.publicKeyChainHybrid n (depth n) (depth n) >>= test n))
      (ProbComp.eval (E.publicKeyChainHybrid n (depth n) 0 >>= test n)) =
      (dyadicSize (depth n) : ℝ≥0) * dyadicSize (capacity n) *
        Encryption.advantage (Encryption.game E.keyGen E.encrypt
          (E.linkAdversary depth capacity test)) n := by
  exact Game.advantage_eq_mul_of_sub_eq <| by
    simpa only [NNReal.coe_mul, NNReal.coe_natCast, mul_assoc] using
      E.publicKeyChainHybrid_gap_linkAdversary depth capacity test n width hwidth hcapacity

end Cslib.Crypto.Homomorphic.Scheme

end

section

namespace Cslib.Crypto.Homomorphic.Scheme

open Probability Turing.MultiTapeTM

variable {E : Scheme}
  (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
  (hencrypt : IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits
    (fun p => E.encrypt p.1 p.2.1 p.2.2))
  {test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool}
  (htest : IsPPTOn
    (encProd encUnary (encProd (encList encBits) (encList (encList encBits)))) encBool
    (fun p => test p.1 p.2))
  {α : Type} {input : α ↪ List Bool}

include hkeyGen in
/-- Sample all known keys and encode the actual context, charging every saved secret bit. -/
@[fun_prop]
theorem isPPTOn_chooseLinkAt {n beforeCount afterCount bitIndex : α → ℕ}
    {challengePk : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hbefore : ComputableInPolyTime beforeCount input encUnary)
    (hafter : ComputableInPolyTime afterCount input encUnary)
    (hindex : ComputableInPolyTime bitIndex input encUnary)
    (hpk : ComputableInPolyTime challengePk input encBits) :
    IsPPTOn input (encProd (encProd encBool encBool) encBits)
      (fun a => E.chooseLinkAt (n a) (beforeCount a) (afterCount a) (bitIndex a)
        (challengePk a)) := by
  realize_ppt [chooseLinkAt, activeLinkState, encLinkState]

include hencrypt htest in
/-- The guessing stage is native strict PPT on every saved string, including malformed ones. -/
@[fun_prop]
theorem isPPTOn_guessLink {n : α → ℕ} {state challengeCiphertext : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hstate : ComputableInPolyTime state input encBits)
    (hchallenge : ComputableInPolyTime challengeCiphertext input encBits) :
    IsPPTOn input encBool
      (fun a => E.guessLink test (n a) (state a) (challengeCiphertext a)) := by
  have _ := linkStateDecoder.computableInPolyTime
  realize_ppt [guessLink, encLinkState]

include hkeyGen hencrypt htest

/-- Efficient unary index families give one admissible chosen-message adversary. -/
theorem isPPT_linkAdversaryAt {beforeCount afterCount bitIndex : ℕ → ℕ}
    (hbefore : ComputableInPolyTime beforeCount encUnary encUnary)
    (hafter : ComputableInPolyTime afterCount encUnary encUnary)
    (hindex : ComputableInPolyTime bitIndex encUnary encUnary) :
    (E.linkAdversaryAt beforeCount afterCount bitIndex test).IsPPT := by
  constructor <;> realize_ppt [linkAdversaryAt]

/-- Uniform dyadic link and bit selection remains strict PPT, including rejected padding. -/
theorem isPPT_linkAdversary {depth capacity : ℕ → ℕ}
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    (E.linkAdversary depth capacity test).IsPPT := by
  constructor <;> realize_ppt [linkAdversary]

end Cslib.Crypto.Homomorphic.Scheme

end

section

namespace Cslib.Crypto.Homomorphic.Scheme

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- Encrypting an acyclic chain of fixed-length secrets is indistinguishable from encrypting
zero words. The complete public keys and every encrypted link are given to the native test. -/
theorem negligible_publicKeyChainHybrid {E : Scheme}
    (hsecure : Encryption.INDCPA E.keyGen E.encrypt)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    {width depth : ℕ → ℕ}
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support →
      keys.2.length = width n)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    {test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool}
    (htest : IsPPTOn
      (encProd encUnary (encProd (encList encBits) encKeyChainLinks)) encBool
      (fun p => test p.1 p.2)) :
    Negligible (fun n => Game.advantage
      (ProbComp.eval (E.publicKeyChainHybrid n (depth n) (depth n) >>= test n))
      (ProbComp.eval (E.publicKeyChainHybrid n (depth n) 0 >>= test n))) := by
  obtain ⟨c, d, hcapacity, hbound⟩ := Encryption.exists_keyLength_bound hkeyGen
  have hwidth_le (n : ℕ) : width n ≤ c * (n + 1) ^ d := by
    obtain ⟨keys, hkeys⟩ := (ProbComp.eval (E.keyGen n)).support_nonempty
    exact (Nat.le_add_left _ _).trans (hwidth n keys hkeys ▸ hbound n keys hkeys)
  have hneg := hsecure _ (isPPT_linkAdversary hkeyGen hencrypt htest hdepth hcapacity)
  negligible using fun n => (E.publicKeyChainHybrid_advantage_linkAdversary depth
    (fun n => c * (n + 1) ^ d) test n (width n) (hwidth n) (hwidth_le n)).le

end Cslib.Crypto.Homomorphic.Scheme

end

end
