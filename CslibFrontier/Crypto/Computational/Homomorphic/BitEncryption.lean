/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Basic
public import CslibFrontier.Probability.BitString.List
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Crypto.Computational.Homomorphic.Efficiency
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Languages.Probabilistic.Traverse.CoinTape
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.List.GetD

/-!
# Bitwise encryption hybrids, supported sizes, saved tapes and native runtime

Replace an initial segment of a word by zeros before encrypting its bits. A simulator samples
the surrounding ciphertexts and inserts one challenge ciphertext at the selected coordinate.
The exact distributional identities retain every other ciphertext and its independent
encryption randomness. They also apply inside a larger randomized context.

Supported-size bounds charge each ciphertext occurring under a participating public key and
explicitly charge the supplied challenge in a splice. Saved-tape replay assigns each plaintext
bit its own fixed-width seed block while inserting the supplied challenge without consuming a
seed. Uniform strict PPT certificates charge all supplied data and every output ciphertext with
no semantic correctness or width assumption.

## Main definitions

* `Cslib.Crypto.Homomorphic.Scheme.encryptBitsHybrid`: encrypt a word with a zero prefix.
* `Cslib.Crypto.Homomorphic.Scheme.spliceEncryptedBit`: insert a bit-encryption challenge.
* `Cslib.Crypto.Homomorphic.Scheme.encryptBitsCoins`: replay independent bit encryptions.
* `Cslib.Crypto.Homomorphic.Scheme.spliceEncryptedBitCoins`: replay the encrypted surroundings
  of a supplied challenge.

## Main results

* `Cslib.Crypto.Homomorphic.Scheme.eval_spliceEncryptedBit_original`: the original bit gives
  the earlier adjacent hybrid.
* `Cslib.Crypto.Homomorphic.Scheme.eval_spliceEncryptedBit_zero`: a zero bit gives the next
  adjacent hybrid.
* `Cslib.Crypto.Homomorphic.Scheme.length_and_mem_of_mem_support_encryptBits`: one bounded
  ciphertext per input bit.
* `Cslib.Crypto.Homomorphic.Scheme.length_and_mem_of_mem_support_spliceEncryptedBit`: the
  inserted challenge and every sampled ciphertext obey the supplied bound.
* `Cslib.Crypto.Homomorphic.Scheme.eval_encryptBits_eq_map_coins`: exact bit-encryption law.
* `Cslib.Crypto.Homomorphic.Scheme.eval_spliceEncryptedBit_eq_map_coins`: exact splice law on the
  actual plaintext bits.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_encryptBitsHybrid`: encrypt the actual mixed word.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_spliceEncryptedBit`: insert an encrypted challenge
  between independently encrypted surrounding words.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*, Section 2][Gentry2009]
-/

@[expose] public section

namespace Cslib.Crypto.Homomorphic.Scheme

variable (E : Scheme)

/-- Encrypt a word after replacing its first `cut` bits by zeros. The word's length is
preserved even when the requested cut is beyond its end. -/
def encryptBitsHybrid (n : ℕ) (pk bits : List Bool) (cut : ℕ) :
    ProbComp (List (List Bool)) :=
  E.encryptBits n pk (List.replicate (min cut bits.length) false ++ bits.drop cut)

/-- Encrypt the zero prefix and the original suffix, inserting the supplied ciphertext between
them. The challenge is already encrypted and is not encrypted again. -/
def spliceEncryptedBit (n : ℕ) (pk : List Bool) (before : ℕ) (after challenge : List Bool) :
    ProbComp (List (List Bool)) := do
  let front ← E.encryptBits n pk (List.replicate before false)
  let back ← E.encryptBits n pk after
  pure (front ++ challenge :: back)

/-- The initial bit hybrid is the actual bitwise encryption sampler. -/
@[simp] theorem encryptBitsHybrid_zero (n : ℕ) (pk bits : List Bool) :
    E.encryptBitsHybrid n pk bits 0 = E.encryptBits n pk bits := by
  simp [encryptBitsHybrid]

/-- The final bit hybrid encrypts an equal-length zero word. -/
theorem encryptBitsHybrid_length (n : ℕ) (pk bits : List Bool) :
    E.encryptBitsHybrid n pk bits bits.length =
      E.encryptBits n pk (List.replicate bits.length false) := by
  simp [encryptBitsHybrid]

/-- An encryption of the selected original bit supplies the earlier adjacent hybrid. -/
theorem eval_spliceEncryptedBit_original (n : ℕ) (pk bits : List Bool) (cut : ℕ)
    (hcut : cut < bits.length) :
    ProbComp.eval (do
      let challenge ← E.encrypt n pk (bits.getD cut false)
      E.spliceEncryptedBit n pk cut (bits.drop (cut + 1)) challenge) =
        ProbComp.eval (E.encryptBitsHybrid n pk bits cut) := by
  simp only [spliceEncryptedBit, encryptBits, encryptBitsHybrid,
    Nat.min_eq_left hcut.le, List.getD_eq_getElem _ _ hcut, List.drop_eq_getElem_cons hcut]
  exact ProbComp.eval_mapM_splice (E.encrypt n pk) (List.replicate cut false)
    bits[cut] (bits.drop (cut + 1))

/-- An encryption of zero supplies the next adjacent hybrid. -/
theorem eval_spliceEncryptedBit_zero (n : ℕ) (pk bits : List Bool) (cut : ℕ)
    (hcut : cut < bits.length) :
    ProbComp.eval (do
      let challenge ← E.encrypt n pk false
      E.spliceEncryptedBit n pk cut (bits.drop (cut + 1)) challenge) =
        ProbComp.eval (E.encryptBitsHybrid n pk bits (cut + 1)) := by
  simpa only [spliceEncryptedBit, encryptBits, encryptBitsHybrid,
    Nat.min_eq_left (Nat.succ_le_iff.mpr hcut), List.replicate_succ',
    List.append_assoc, List.singleton_append] using
    ProbComp.eval_mapM_splice (E.encrypt n pk) (List.replicate cut false)
      false (bits.drop (cut + 1))

end Cslib.Crypto.Homomorphic.Scheme

end

public section

section

namespace Cslib.Crypto.Homomorphic.Scheme

/-- The supported bit vector has exactly one ciphertext per plaintext, each obeying the
component bound. Only the actual input bits need satisfy that bound. -/
theorem length_and_mem_of_mem_support_encryptBits {E : Scheme} {n ctBound : ℕ}
    {pk bits : List Bool} {ciphertexts : List (List Bool)}
    (henc : ∀ bit ∈ bits, ∀ ct ∈ (ProbComp.eval (E.encrypt n pk bit)).support,
      ct.length ≤ ctBound)
    (hciphertexts : ciphertexts ∈ (ProbComp.eval (E.encryptBits n pk bits)).support) :
    ciphertexts.length = bits.length ∧ ∀ ct ∈ ciphertexts, ct.length ≤ ctBound := by
  have h := (E.mem_support_encryptBits_iff n pk bits ciphertexts).mp hciphertexts
  refine ⟨h.length_eq.symm, fun ct hct => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hct
  exact henc _ (List.get_mem _ ⟨i.val, i.isLt.trans_eq h.length_eq.symm⟩) _
    (h.get (i.isLt.trans_eq h.length_eq.symm) i.isLt)

/-- The splice contains the zero prefix, the supplied challenge, and the original suffix.
Every one of those ciphertexts is charged by `ctBound`. -/
theorem length_and_mem_of_mem_support_spliceEncryptedBit {E : Scheme} {n before ctBound : ℕ}
    {pk after challenge : List Bool} {ciphertexts : List (List Bool)}
    (henc : ∀ bit ct, ct ∈ (ProbComp.eval (E.encrypt n pk bit)).support → ct.length ≤ ctBound)
    (hchallenge : challenge.length ≤ ctBound)
    (hciphertexts : ciphertexts ∈
      (ProbComp.eval (E.spliceEncryptedBit n pk before after challenge)).support) :
    ciphertexts.length = before + 1 + after.length ∧
      ∀ ct ∈ ciphertexts, ct.length ≤ ctBound := by
  supp_cases hciphertexts [spliceEncryptedBit] with ⟨front, hfront, back, hback, rfl⟩
  have hf := length_and_mem_of_mem_support_encryptBits (fun bit _ => henc bit) hfront
  have hb := length_and_mem_of_mem_support_encryptBits (fun bit _ => henc bit) hback
  refine ⟨by simp [hf.1, hb.1]; omega, fun ct hct => ?_⟩
  rcases List.mem_append.mp hct with h | h
  · exact hf.2 _ h
  · exact (List.mem_cons.mp h).elim (· ▸ hchallenge) (hb.2 _)

end Cslib.Crypto.Homomorphic.Scheme

end

section

namespace Cslib.Crypto.Homomorphic.Scheme

open Probability Turing.MultiTapeTM

/-- Give each plaintext bit its own component seed, retaining the original bit order. -/
@[expose] def encryptBitsCoins
    (evaluate : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (n encCoins : ℕ) (pk bits tape : List Bool) : List (List Bool) :=
  List.zipWith (fun bit seed => evaluate (n, pk, bit) seed) bits
    (BitString.listRows bits.length encCoins tape)

/-- Replay the zero prefix and original suffix from disjoint seed blocks. The supplied
challenge is inserted as-is between them. -/
@[expose] def spliceEncryptedBitCoins
    (evaluate : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (n encCoins : ℕ) (pk : List Bool) (before : ℕ) (after challenge tape : List Bool) :
    List (List Bool) :=
  let front := encryptBitsCoins evaluate n encCoins pk (List.replicate before false)
    (tape.take (before * encCoins))
  let back := encryptBitsCoins evaluate n encCoins pk after (tape.drop (before * encCoins))
  front ++ challenge :: back

/-- The component realization is needed only for the bits actually encrypted. -/
theorem eval_encryptBits_eq_map_coins (E : Scheme)
    (evaluate : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (n encCoins : ℕ) (pk bits : List Bool)
    (hencrypt : ∀ bit ∈ bits, ProbComp.eval (E.encrypt n pk bit) =
      (BitString.uniformList encCoins).map (evaluate (n, pk, bit))) :
    ProbComp.eval (E.encryptBits n pk bits) =
      (BitString.uniformList (bits.length * encCoins)).map
        (encryptBitsCoins evaluate n encCoins pk bits) :=
  ProbComp.eval_mapM_of_uniformList (E.encrypt n pk)
    (fun bit => evaluate (n, pk, bit)) encCoins bits hencrypt

/-- A longer seed can supply the same encryptions by discarding its unused suffix. -/
theorem eval_encryptBits_eq_map_coins_of_le (E : Scheme)
    (evaluate : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (n encCoins budget : ℕ) (pk bits : List Bool)
    (hencrypt : ∀ bit ∈ bits, ProbComp.eval (E.encrypt n pk bit) =
      (BitString.uniformList encCoins).map (evaluate (n, pk, bit)))
    (hbudget : bits.length * encCoins ≤ budget) :
    ProbComp.eval (E.encryptBits n pk bits) =
      (BitString.uniformList budget).map (fun tape =>
        encryptBitsCoins evaluate n encCoins pk bits (tape.take (bits.length * encCoins))) := by
  rw [E.eval_encryptBits_eq_map_coins evaluate n encCoins pk bits hencrypt,
    ← BitString.uniformList_take hbudget, PMF.map_comp]
  rfl

/-- Coupling the splice requires sampler identities only for the zero prefix and actual suffix. -/
theorem eval_spliceEncryptedBit_eq_map_coins (E : Scheme)
    (evaluate : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (n encCoins : ℕ) (pk : List Bool) (before : ℕ) (after challenge : List Bool)
    (hencrypt : ∀ bit ∈ List.replicate before false ++ after, ProbComp.eval (E.encrypt n pk bit) =
      (BitString.uniformList encCoins).map (evaluate (n, pk, bit))) :
    ProbComp.eval (E.spliceEncryptedBit n pk before after challenge) =
      (BitString.uniformList ((before + after.length) * encCoins)).map
        (spliceEncryptedBitCoins evaluate n encCoins pk before after challenge) := by
  simp only [spliceEncryptedBit, ProbComp.eval_bind, ProbComp.eval_pure,
    E.eval_encryptBits_eq_map_coins evaluate n encCoins pk (List.replicate before false)
      (fun bit h => hencrypt bit (List.mem_append_left _ h)),
    E.eval_encryptBits_eq_map_coins evaluate n encCoins pk after
      (fun bit h => hencrypt bit (List.mem_append_right _ h)),
    List.length_replicate, PMF.bind_map, Function.comp_def, Nat.add_mul]
  simpa only [spliceEncryptedBitCoins, PMF.map, Function.comp_def] using
    (BitString.uniformList_map_split _ _ _).symm

/-- Native replay charges all supplied words and the unary component budget. -/
@[fun_prop] theorem computableInPolyTime_encryptBitsCoins
    {evaluate : (ℕ × List Bool × Bool) → List Bool → List Bool}
    (hevaluate : ComputableInPolyTime (fun (input, tape) => evaluate input tape)
      (encProd (encProd encUnary (encProd encBits encBool)) encBits) encBits)
    {α : Type} {input : α ↪ List Bool} {n encCoins : α → ℕ}
    {pk bits tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hcoins : ComputableInPolyTime encCoins input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hbits : ComputableInPolyTime bits input encBits)
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => encryptBitsCoins evaluate (n a) (encCoins a)
      (pk a) (bits a) (tape a)) input (encList encBits) := by
  have _ : ComputableInPolyTime bits input (encList encBool) :=
    ComputableInPolyTime.bitsToList.comp hbits
  unfold encryptBitsCoins
  simp_rw [← List.map_uncurry_zip_eq_zipWith, Function.uncurry_def]
  polytime

/-- Native splice replay retains the actual supplied challenge and charges its full length. -/
@[fun_prop] theorem computableInPolyTime_spliceEncryptedBitCoins
    {evaluate : (ℕ × List Bool × Bool) → List Bool → List Bool}
    (hevaluate : ComputableInPolyTime (fun (input, tape) => evaluate input tape)
      (encProd (encProd encUnary (encProd encBits encBool)) encBits) encBits)
    {α : Type} {input : α ↪ List Bool} {n encCoins before : α → ℕ}
    {pk after challenge tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hcoins : ComputableInPolyTime encCoins input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hbefore : ComputableInPolyTime before input encUnary)
    (hafter : ComputableInPolyTime after input encBits)
    (hchallenge : ComputableInPolyTime challenge input encBits)
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => spliceEncryptedBitCoins evaluate (n a) (encCoins a)
      (pk a) (before a) (after a) (challenge a) (tape a)) input (encList encBits) := by
  fun_prop [spliceEncryptedBitCoins]

end Cslib.Crypto.Homomorphic.Scheme

end

section

namespace Cslib.Crypto.Homomorphic.Scheme

open Probability Turing.MultiTapeTM

variable {E : Scheme}
  (hencrypt : IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits
    (fun p => E.encrypt p.1 p.2.1 p.2.2))
  {α : Type} {input : α ↪ List Bool} {n cut before : α → ℕ}
  {pk bits after challenge : α → List Bool}

include hencrypt

/-- Encrypt the mixed word, preserving its length even when the unary cut exceeds it. -/
@[fun_prop]
theorem isPPTOn_encryptBitsHybrid
    (hn : ComputableInPolyTime n input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hbits : ComputableInPolyTime bits input encBits)
    (hcut : ComputableInPolyTime cut input encUnary) :
    IsPPTOn input (encList encBits)
      (fun a => E.encryptBitsHybrid (n a) (pk a) (bits a) (cut a)) := by
  ppt [encryptBitsHybrid]

/-- Copy the full supplied ciphertext between independently encrypted zero and original words. -/
@[fun_prop]
theorem isPPTOn_spliceEncryptedBit
    (hn : ComputableInPolyTime n input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hbefore : ComputableInPolyTime before input encUnary)
    (hafter : ComputableInPolyTime after input encBits)
    (hchallenge : ComputableInPolyTime challenge input encBits) :
    IsPPTOn input (encList encBits)
      (fun a => E.spliceEncryptedBit (n a) (pk a) (before a) (after a) (challenge a)) := by
  ppt [spliceEncryptedBit]

end Cslib.Crypto.Homomorphic.Scheme

end

end
