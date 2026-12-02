/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Calls
public import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Reduction
public import CslibFrontier.Crypto.Computational.Homomorphic.BitEncryption.CoinTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.BitString.UniformSplit

/-!
# Saved tapes for encrypted key links

Each surrounding link reserves `capacity` independent encryption seeds. Its actual secret
width can be smaller, in which case unused bits are discarded. The boundary splice reserves
one fewer seed because its challenge ciphertext is supplied by the caller.

## Main definitions

* `Cslib.Crypto.Homomorphic.Scheme.encryptKeyLinksCoins`: replay real or zero encrypted links.
* `Cslib.Crypto.Homomorphic.Scheme.spliceEncryptedKeyLinkCoins`: replay the active boundary.

## Main results

* `Cslib.Crypto.Homomorphic.Scheme.eval_encryptKeyLinks_eq_map_coins`: exact padded link law.
* `Cslib.Crypto.Homomorphic.Scheme.eval_spliceEncryptedKeyLink_eq_map_coins`: one fewer
  component seed at the challenge.
* `Cslib.Crypto.Homomorphic.Scheme.spliceEncryptedKeyLinkCoins_congr_of_calls`: replacing
  encryption replies outside the executed calls preserves the replayed splice.
-/

public section

namespace Cslib.Crypto.Homomorphic.Scheme

open Probability Turing.MultiTapeTM Leveled

/-- Replay real (`zero = false`) or zero (`zero = true`) links. Each adjacent key pair gets
one `capacity * encCoins`-bit row, including repeated keys and repeated plaintexts. -/
@[expose] def encryptKeyLinksCoins
    (evaluate : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (n encCoins capacity : ℕ) (zero : Bool) (keys : List (List Bool × List Bool))
    (tape : List Bool) : List (List (List Bool)) :=
  List.zipWith (fun adjacent row =>
    let prev := adjacent.1
    let next := adjacent.2
    let bits := if zero then List.replicate prev.2.length false else prev.2
    encryptBitsCoins evaluate n encCoins next.1 bits (row.take (bits.length * encCoins)))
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
      (encProd (encProd encUnary (encProd encBits encBool)) encBits) encBits)
    {α : Type} {input : α ↪ List Bool} {n encCoins capacity : α → ℕ}
    (zero : Bool) {keys : α → List (List Bool × List Bool)} {tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hcoins : ComputableInPolyTime encCoins input encUnary)
    (hcapacity : ComputableInPolyTime capacity input encUnary)
    (hkeys : ComputableInPolyTime keys input (encList (encProd encBits encBits)))
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => encryptKeyLinksCoins evaluate (n a) (encCoins a)
      (capacity a) zero (keys a) (tape a)) input (encList (encList encBits)) := by
  have hadjacent : ComputableInPolyTime (fun a => (keys a).zip (keys a).tail)
      input (encList (encProd (encProd encBits encBits) (encProd encBits encBits))) :=
    (ComputableInPolyTime.zip (encProd encBits encBits) (encProd encBits encBits)).comp
      (hkeys.prod ((ListEncoding.tail (enc₁ := encProd encBits encBits)
        (enc := encList (encProd encBits encBits))).computableInPolyTime.comp hkeys))
  have hpairs := (ComputableInPolyTime.zip
    (encProd (encProd encBits encBits) (encProd encBits encBits)) encBits).comp
      (hadjacent.prod (by fun_prop : ComputableInPolyTime (fun a =>
        BitString.listRows ((keys a).zip (keys a).tail).length (capacity a * encCoins a) (tape a))
        input (encList encBits)))
  convert ComputableInPolyTime.mapWithInput (f := fun a pair =>
    let bits := if zero then List.replicate pair.1.1.2.length false else pair.1.1.2
    encryptBitsCoins evaluate (n a) (encCoins a) pair.1.2.1 bits
      (pair.2.take (bits.length * encCoins a))) hpairs
    (by apply computableInPolyTime_encryptBitsCoins hevaluate <;> cases zero <;> fun_prop) using 1
  funext a
  exact List.map_uncurry_zip_eq_zipWith.symm

/-- Native boundary replay charges every saved key and the full supplied challenge ciphertext.
The certificate holds on every input; the smaller seed law additionally needs a valid bit index. -/
@[fun_prop] theorem computableInPolyTime_spliceEncryptedKeyLinkCoins
    {evaluate : (ℕ × List Bool × Bool) → List Bool → List Bool}
    (hevaluate : ComputableInPolyTime (fun (input, tape) => evaluate input tape)
      (encProd (encProd encUnary (encProd encBits encBool)) encBits) encBits)
    {α : Type} {input : α ↪ List Bool} {n encCoins capacity cut : α → ℕ}
    {before after : α → List (List Bool × List Bool)}
    {predecessor next : α → List Bool × List Bool} {challenge tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hcoins : ComputableInPolyTime encCoins input encUnary)
    (hcapacity : ComputableInPolyTime capacity input encUnary)
    (hbefore : ComputableInPolyTime before input (encList (encProd encBits encBits)))
    (hpredecessor : ComputableInPolyTime predecessor input (encProd encBits encBits))
    (hnext : ComputableInPolyTime next input (encProd encBits encBits))
    (hafter : ComputableInPolyTime after input (encList (encProd encBits encBits)))
    (hcut : ComputableInPolyTime cut input encUnary)
    (hchallenge : ComputableInPolyTime challenge input encBits)
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => spliceEncryptedKeyLinkCoins evaluate (n a) (encCoins a)
      (capacity a) (before a) (predecessor a) (next a) (after a) (cut a) (challenge a) (tape a))
      input (encList (encList encBits)) := by
  unfold spliceEncryptedKeyLinkCoins
  fun_prop

end Cslib.Crypto.Homomorphic.Scheme
