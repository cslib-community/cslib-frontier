/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain
public import CslibFrontier.Crypto.Computational.Homomorphic.BitEncryption
public import CslibFrontier.Crypto.Game.Hybrid
public import CslibFrontier.Probability.UniformNat
import CslibFrontier.Crypto.Computational.Homomorphic.Efficiency
import CslibFrontier.Foundations.Data.List.Append
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PPT

/-!
# Hybrids, averaging games and native runtime for an acyclic encrypted-key chain

The link hybrid retains real secret-key encryptions before a boundary and encrypts zero words
after it. Moving the boundary towards the initial key erases links from the end of the chain.
This order is essential: when a reduction embeds a challenge public key, the outgoing link
that would contain its unknown secret has already been replaced by an encryption of zeros.

The signed gap of a key-chain experiment telescopes over links, then over secret-key bits, with
both coordinates averaged over fixed dyadic ranges where unused coordinates reject in both worlds.
The hybrid samplers also carry uniform strict PPT certificates requiring only base key-generation
and encryption certificates, with no correctness, fixed-width or security assumptions.

## Main definitions

* `Cslib.Crypto.Homomorphic.Scheme.encryptZeroKeyLinks`: encrypt equal-length zero words.
* `Cslib.Crypto.Homomorphic.Scheme.encryptKeyLinksHybrid`: retain a prefix of real links.
* `Cslib.Crypto.Homomorphic.Scheme.publicKeyChainHybrid`: sample the complete public artifact.
* `Cslib.Crypto.Homomorphic.Scheme.publicKeyLinkHybrid`: refine one boundary link bit by bit.
* `Cslib.Crypto.Homomorphic.Scheme.spliceEncryptedKeyLink`: insert the base challenge ciphertext.
* `Cslib.Crypto.Homomorphic.Scheme.keyChainHybridGame`: the two-coordinate hybrid average.

## Main results

* `Cslib.Crypto.Homomorphic.Scheme.eval_generateKeys_splice`: sampling the challenge key first
  preserves the complete joint key distribution.
* `Cslib.Crypto.Homomorphic.Scheme.eval_spliceEncryptedKeyLink_original`,
  `Cslib.Crypto.Homomorphic.Scheme.eval_spliceEncryptedKeyLink_zero`: exact laws for the two
  challenge worlds.
* `Cslib.Crypto.Homomorphic.Scheme.eval_publicKeyLinkHybrid_zero`,
  `Cslib.Crypto.Homomorphic.Scheme.eval_publicKeyLinkHybrid_length`: bit-hybrid endpoints are the
  adjacent link hybrids.
* `Cslib.Crypto.Homomorphic.Scheme.publicKeyLinkHybrid_gap`: signed bitwise telescoping.
* `Cslib.Crypto.Homomorphic.Scheme.publicKeyChainHybrid_gap`: the full signed two-coordinate
  identity with its explicit dyadic loss.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_encryptZeroKeyLinks`: encrypt zero words of the
  supplied secret keys' actual lengths.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_encryptKeyLinksHybrid`: sample the real prefix and
  zero suffix.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_publicKeyChainHybrid`: generate keys and return only
  the public keys and hybrid links.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_encryptKeyLinkHybrid`: refine the boundary link
  one bit at a time while sampling both surrounding link segments.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_spliceEncryptedKeyLink`: insert a supplied ciphertext
  into the boundary link while sampling the surrounding bits and links.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*, Section 2][Gentry2009]
-/

@[expose] public section

section

namespace Cslib.Crypto.Homomorphic.Scheme

variable (E : Scheme)

/-- Draw the target key first, then independently draw the keys before and after its
predecessor. Splicing them restores the complete original key-generation distribution. -/
theorem eval_generateKeys_splice (n beforeCount afterCount : ℕ) :
    ProbComp.eval (do
      let next ← E.keyGen n
      let before ← OracleComp.replicate beforeCount (E.keyGen n)
      let predecessor ← E.keyGen n
      let after ← OracleComp.replicate afterCount (E.keyGen n)
      pure (before ++ predecessor :: next :: after)) =
        ProbComp.eval (E.generateKeys n (beforeCount + afterCount + 1)) := by
  calc
    _ = ProbComp.eval (do
        let next ← E.keyGen n
        let front ← OracleComp.replicate (beforeCount + 1) (E.keyGen n)
        let after ← OracleComp.replicate afterCount (E.keyGen n)
        pure (front ++ next :: after)) := by
      simp [OracleComp.replicate_snoc, bind_assoc, List.append_assoc]
    _ = _ := by
      have hcount : beforeCount + 1 + (afterCount + 1) = (beforeCount + afterCount + 1) + 1 := by
        omega
      simpa only [generateKeys, hcount] using
        ProbComp.eval_replicate_splice (E.keyGen n) (beforeCount + 1) afterCount

/-- Replace every secret-key plaintext by a zero word of the same length. The public keys,
number of links and number of bit encryptions in each link are retained. -/
def encryptZeroKeyLinks (n : ℕ) (keys : List (List Bool × List Bool)) :
    ProbComp (List (List (List Bool))) :=
  (keys.zip keys.tail).mapM (fun ((_, prevSk), (nextPk, _)) =>
    E.encryptBits n nextPk (List.replicate prevSk.length false))

/-- Encrypt real secrets in the first `cut` links, and zero words in the remaining links.
The two key segments overlap at their boundary key; each link is sampled exactly once. -/
def encryptKeyLinksHybrid (n cut : ℕ) (keys : List (List Bool × List Bool)) :
    ProbComp (List (List (List Bool))) := do
  let front ← E.encryptKeyLinks n (keys.take (cut + 1))
  let back ← E.encryptZeroKeyLinks n (keys.drop cut)
  pure (front ++ back)

/-- Splitting a real-link traversal keeps its shared boundary key in both segments. -/
theorem encryptKeyLinks_append_cons (n : ℕ) (before : List (List Bool × List Bool))
    (middle : List Bool × List Bool) (after : List (List Bool × List Bool)) :
    E.encryptKeyLinks n (before ++ middle :: after) = (do
      let front ← E.encryptKeyLinks n (before ++ [middle])
      let back ← E.encryptKeyLinks n (middle :: after)
      pure (front ++ back)) := by
  simp only [encryptKeyLinks]
  rw [List.zip_tail_append_cons, List.mapM_append, List.tail_cons]

/-- Splitting a zero-link traversal also keeps the shared boundary key. -/
theorem encryptZeroKeyLinks_append_cons (n : ℕ) (before : List (List Bool × List Bool))
    (middle : List Bool × List Bool) (after : List (List Bool × List Bool)) :
    E.encryptZeroKeyLinks n (before ++ middle :: after) = (do
      let front ← E.encryptZeroKeyLinks n (before ++ [middle])
      let back ← E.encryptZeroKeyLinks n (middle :: after)
      pure (front ++ back)) := by
  simp only [encryptZeroKeyLinks]
  rw [List.zip_tail_append_cons, List.mapM_append, List.tail_cons]

@[simp] theorem encryptZeroKeyLinks_nil (n : ℕ) :
    E.encryptZeroKeyLinks n [] = pure [] := rfl

@[simp] theorem encryptZeroKeyLinks_singleton (n : ℕ) (key : List Bool × List Bool) :
    E.encryptZeroKeyLinks n [key] = pure [] := rfl

/-- Expose the first zero link, retaining ordinary independent bit encryption. -/
theorem encryptZeroKeyLinks_cons_cons (n : ℕ) (first second : List Bool × List Bool)
    (rest : List (List Bool × List Bool)) :
    E.encryptZeroKeyLinks n (first :: second :: rest) = (do
      let link ← E.encryptBits n second.1 (List.replicate first.2.length false)
      List.cons link <$> E.encryptZeroKeyLinks n (second :: rest)) := by
  simp [encryptZeroKeyLinks, List.mapM_cons, bind_pure_comp]

/-- The first zero link uses only the length of the first secret. Its public key is unused. -/
theorem encryptZeroKeyLinks_cons_congr (n : ℕ) (first replacement : List Bool × List Bool)
    (rest : List (List Bool × List Bool)) (hlength : first.2.length = replacement.2.length) :
    E.encryptZeroKeyLinks n (first :: rest) =
      E.encryptZeroKeyLinks n (replacement :: rest) := by
  cases rest with
  | nil => simp
  | cons second rest => rw [encryptZeroKeyLinks_cons_cons, encryptZeroKeyLinks_cons_cons, hlength]

/-- A boundary at zero erases every secret-key plaintext. -/
@[simp] theorem encryptKeyLinksHybrid_zero (n : ℕ) (keys : List (List Bool × List Bool)) :
    E.encryptKeyLinksHybrid n 0 keys = E.encryptZeroKeyLinks n keys := by
  cases keys <;> simp [encryptKeyLinksHybrid, encryptKeyLinks]

/-- A boundary after the last link also retains every original link. -/
theorem encryptKeyLinksHybrid_of_length_le_succ (n cut : ℕ)
    (keys : List (List Bool × List Bool)) (hcut : keys.length ≤ cut + 1) :
    E.encryptKeyLinksHybrid n cut keys = E.encryptKeyLinks n keys := by
  have htail : (keys.drop cut).length ≤ 1 := by
    rw [List.length_drop]
    omega
  have hzero : E.encryptZeroKeyLinks n (keys.drop cut) = pure [] := by
    match h : keys.drop cut with
    | [] | [_] => rfl
    | _ :: _ :: _ =>
      simp only [h, List.length_cons] at htail
      omega
  simp [encryptKeyLinksHybrid, List.take_of_length_le hcut, hzero]

/-- Sample the independent keys and a link hybrid, returning only public data. -/
def publicKeyChainHybrid (n depth cut : ℕ) :
    ProbComp (List (List Bool) × List (List (List Bool))) := do
  let keys ← E.generateKeys n depth
  let links ← E.encryptKeyLinksHybrid n cut keys
  pure (keys.map Prod.fst, links)

/-- The final boundary is the exact public marginal of the original key-chain sampler. -/
theorem eval_publicKeyChainHybrid_depth (n depth : ℕ) :
    ProbComp.eval (E.publicKeyChainHybrid n depth depth) =
      (ProbComp.eval (E.generateKeyChain n depth)).map
        (fun chain => (chain.1.map Prod.fst, chain.2)) := by
  simp only [pmf_norm, publicKeyChainHybrid, generateKeyChain]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have := ((E.mem_support_generateKeys_iff n depth keys).mp hkeys).1
  rw [E.encryptKeyLinksHybrid_of_length_le_succ n depth keys (by omega)]

/-- The initial boundary samples the same public keys with zero plaintexts in every link. -/
theorem publicKeyChainHybrid_zero (n depth : ℕ) :
    E.publicKeyChainHybrid n depth 0 = (do
      let keys ← E.generateKeys n depth
      let links ← E.encryptZeroKeyLinks n keys
      pure (keys.map Prod.fst, links)) := by
  simp only [publicKeyChainHybrid, encryptKeyLinksHybrid_zero]

/-- Refine the boundary link bit by bit, leaving earlier links real and later links zeroed.
`predecessor` is the key whose secret is encrypted under `next.1`. -/
def encryptKeyLinkHybrid (n : ℕ) (before : List (List Bool × List Bool))
    (predecessor next : List Bool × List Bool) (after : List (List Bool × List Bool))
    (cut : ℕ) : ProbComp (List (List (List Bool))) := do
  let front ← E.encryptKeyLinks n (before ++ [predecessor])
  let middle ← E.encryptBitsHybrid n next.1 predecessor.2 cut
  let back ← E.encryptZeroKeyLinks n (next :: after)
  pure (front ++ middle :: back)

/-- Before erasing any bit, the boundary link is still real. -/
theorem encryptKeyLinkHybrid_zero (n : ℕ) (before : List (List Bool × List Bool))
    (predecessor next : List Bool × List Bool) (after : List (List Bool × List Bool)) :
    E.encryptKeyLinkHybrid n before predecessor next after 0 =
      E.encryptKeyLinksHybrid n (before.length + 1) (before ++ predecessor :: next :: after) := by
  simp only [encryptKeyLinksHybrid, Nat.add_assoc, List.take_length_add_append,
    List.take_succ_cons, List.take_zero, List.drop_length_add_append, List.drop_succ_cons,
    List.drop_zero]
  rw [E.encryptKeyLinks_append_cons n before predecessor [next]]
  have happend (front : List (List (List Bool))) (middle : List (List Bool)) :
      (fun back => front ++ middle :: back) = HAppend.hAppend (front ++ [middle]) := by
    funext back
    simp
  simp [encryptKeyLinkHybrid, encryptKeyLinks, List.mapM_cons, bind_assoc,
    happend]

/-- After erasing every bit, the boundary link is part of the zeroed suffix. -/
theorem encryptKeyLinkHybrid_length (n : ℕ) (before : List (List Bool × List Bool))
    (predecessor next : List Bool × List Bool) (after : List (List Bool × List Bool)) :
    E.encryptKeyLinkHybrid n before predecessor next after predecessor.2.length =
      E.encryptKeyLinksHybrid n before.length (before ++ predecessor :: next :: after) := by
  simp only [encryptKeyLinksHybrid, List.take_length_add_append, List.take_succ_cons,
    List.take_zero, List.drop_append_length, encryptZeroKeyLinks_cons_cons]
  simp [encryptKeyLinkHybrid, encryptBitsHybrid_length]

/-- Once its outgoing link is zeroed, replacing the target key's secret by an equal-length
word does not change the intermediate sampler. Its public key is retained. -/
theorem encryptKeyLinkHybrid_secret_congr (n : ℕ) (before : List (List Bool × List Bool))
    (predecessor : List Bool × List Bool) (pk secret replacement : List Bool)
    (after : List (List Bool × List Bool)) (cut : ℕ)
    (hlength : secret.length = replacement.length) :
    E.encryptKeyLinkHybrid n before predecessor (pk, secret) after cut =
      E.encryptKeyLinkHybrid n before predecessor (pk, replacement) after cut := by
  simp only [encryptKeyLinkHybrid]
  rw [E.encryptZeroKeyLinks_cons_congr n (pk, secret) (pk, replacement) after hlength]

/-- Sample the surrounding encrypted links and insert one ciphertext into the boundary link. -/
def spliceEncryptedKeyLink (n : ℕ) (before : List (List Bool × List Bool))
    (predecessor next : List Bool × List Bool) (after : List (List Bool × List Bool))
    (cut : ℕ) (challenge : List Bool) : ProbComp (List (List (List Bool))) := do
  let front ← E.encryptKeyLinks n (before ++ [predecessor])
  let middle ← E.spliceEncryptedBit n next.1 cut (predecessor.2.drop (cut + 1)) challenge
  let back ← E.encryptZeroKeyLinks n (next :: after)
  pure (front ++ middle :: back)

/-- The bit challenge is sampled independently of every surrounding link. An original-bit
challenge recovers the full earlier hybrid distribution. -/
theorem eval_spliceEncryptedKeyLink_original (n : ℕ) (before : List (List Bool × List Bool))
    (predecessor next : List Bool × List Bool) (after : List (List Bool × List Bool))
    (cut : ℕ) (hcut : cut < predecessor.2.length) :
    ProbComp.eval (do
      let challenge ← E.encrypt n next.1 (predecessor.2.getD cut false)
      E.spliceEncryptedKeyLink n before predecessor next after cut challenge) =
        ProbComp.eval (E.encryptKeyLinkHybrid n before predecessor next after cut) := by
  have hmiddle := E.eval_spliceEncryptedBit_original n next.1 predecessor.2 cut hcut
  simp only [ProbComp.eval_bind] at hmiddle
  simp only [spliceEncryptedKeyLink, encryptKeyLinkHybrid, pmf_norm]
  pmf_swap with front
  rw [← PMF.bind_bind, hmiddle]

/-- A zero-bit challenge recovers the full next hybrid distribution, retaining all other
encrypted links and their randomness. -/
theorem eval_spliceEncryptedKeyLink_zero (n : ℕ) (before : List (List Bool × List Bool))
    (predecessor next : List Bool × List Bool) (after : List (List Bool × List Bool))
    (cut : ℕ) (hcut : cut < predecessor.2.length) :
    ProbComp.eval (do
      let challenge ← E.encrypt n next.1 false
      E.spliceEncryptedKeyLink n before predecessor next after cut challenge) =
        ProbComp.eval (E.encryptKeyLinkHybrid n before predecessor next after (cut + 1)) := by
  have hmiddle := E.eval_spliceEncryptedBit_zero n next.1 predecessor.2 cut hcut
  simp only [ProbComp.eval_bind] at hmiddle
  simp only [spliceEncryptedKeyLink, encryptKeyLinkHybrid, pmf_norm]
  pmf_swap with front
  rw [← PMF.bind_bind, hmiddle]

/-- Sample an intermediate bit hybrid with the target key drawn first. Only public keys and
encrypted links are returned. This sampling order matches the single-challenge reduction. -/
def publicKeyLinkHybrid (n beforeCount afterCount cut : ℕ) :
    ProbComp (List (List Bool) × List (List (List Bool))) := do
  let next ← E.keyGen n
  let before ← OracleComp.replicate beforeCount (E.keyGen n)
  let predecessor ← E.keyGen n
  let after ← OracleComp.replicate afterCount (E.keyGen n)
  let links ← E.encryptKeyLinkHybrid n before predecessor next after cut
  pure ((before ++ predecessor :: next :: after).map Prod.fst, links)

/-- The initial bit boundary is the corresponding real-link boundary in the original key
sampling order. This is an equality of complete public distributions. -/
theorem eval_publicKeyLinkHybrid_zero (n beforeCount afterCount : ℕ) :
    ProbComp.eval (E.publicKeyLinkHybrid n beforeCount afterCount 0) =
      ProbComp.eval (E.publicKeyChainHybrid n (beforeCount + afterCount + 1)
        (beforeCount + 1)) := by
  simp only [publicKeyLinkHybrid, publicKeyChainHybrid, ProbComp.eval_bind]
  rw [← E.eval_generateKeys_splice n beforeCount afterCount]
  simp only [pmf_norm]
  congr 1 with next : 1
  refine Probability.PMF.bind_congr_on_support _ _ _ fun before hbefore => ?_
  have hlen := ((ProbComp.mem_support_replicate_iff beforeCount (E.keyGen n) before).mp hbefore).1
  congr 1 with predecessor : 1
  congr 1 with after : 1
  rw [← hlen, ← E.encryptKeyLinkHybrid_zero]

/-- With a fixed supported secret length, the final bit boundary is the preceding link
boundary. No efficiency or ciphertext-width assumption is needed for this exact law. -/
theorem eval_publicKeyLinkHybrid_length (n beforeCount afterCount width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width) :
    ProbComp.eval (E.publicKeyLinkHybrid n beforeCount afterCount width) =
      ProbComp.eval (E.publicKeyChainHybrid n (beforeCount + afterCount + 1) beforeCount) := by
  simp only [publicKeyLinkHybrid, publicKeyChainHybrid, ProbComp.eval_bind]
  rw [← E.eval_generateKeys_splice n beforeCount afterCount]
  simp only [pmf_norm]
  congr 1 with next : 1
  refine Probability.PMF.bind_congr_on_support _ _ _ fun before hbefore => ?_
  have hlen := ((ProbComp.mem_support_replicate_iff beforeCount (E.keyGen n) before).mp hbefore).1
  refine Probability.PMF.bind_congr_on_support _ _ _ fun pred hpred => ?_
  congr 1 with after : 1
  rw [← hlen, ← hwidth pred hpred, ← E.encryptKeyLinkHybrid_length]

end Cslib.Crypto.Homomorphic.Scheme

end

section

namespace Cslib.Crypto.Homomorphic.Scheme

open Probability

variable (E : Scheme)

/-- Telescope the bit hybrids of one link. The cap can be any upper bound on the common
supported secret length; it need not equal that length. -/
theorem publicKeyLinkHybrid_gap (n beforeCount afterCount width capacity : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity)
    (test : (List (List Bool) × List (List (List Bool))) → ProbComp Bool) :
    (Game.succProbability (ProbComp.eval
      (E.publicKeyChainHybrid n (beforeCount + afterCount + 1) (beforeCount + 1) >>= test)) : ℝ) -
      Game.succProbability (ProbComp.eval
        (E.publicKeyChainHybrid n (beforeCount + afterCount + 1) beforeCount >>= test)) =
      (dyadicSize capacity : ℝ) *
        (Game.succProbability ((PMF.uniformOfFintype (Fin (dyadicSize capacity))).bind
          (fun j => if j.val < width then ProbComp.eval
            (E.publicKeyLinkHybrid n beforeCount afterCount j.val >>= test) else PMF.pure false)) -
        Game.succProbability ((PMF.uniformOfFintype (Fin (dyadicSize capacity))).bind
          (fun j => if j.val < width then ProbComp.eval
            (E.publicKeyLinkHybrid n beforeCount afterCount (j.val + 1) >>= test)
            else PMF.pure false))) := by
  have h := Game.succProbability_hybrid_average
    (fun j => ProbComp.eval (E.publicKeyLinkHybrid n beforeCount afterCount j >>= test))
    width (dyadicSize capacity) (hcapacity.trans (lt_dyadicSize capacity).le)
  simpa only [ProbComp.eval_bind, E.eval_publicKeyLinkHybrid_zero,
    E.eval_publicKeyLinkHybrid_length n beforeCount afterCount width hwidth] using h

/-- Average reverse link indices and forward bit indices. Inactive coordinates return the same
constant in both worlds. This is a distributional definition, not an unchecked sampler. -/
noncomputable def keyChainHybridGame (n depth width capacity : ℕ)
    (test : (List (List Bool) × List (List (List Bool))) → ProbComp Bool) (bit : Bool) : Game := do
  let i ← PMF.uniformOfFintype (Fin (dyadicSize depth))
  if i.val < depth then
    let j ← PMF.uniformOfFintype (Fin (dyadicSize capacity))
    if j.val < width then
      ProbComp.eval (E.publicKeyLinkHybrid n (depth - i.val - 1) i.val
        (j.val + if bit then 1 else 0) >>= test)
    else pure false
  else pure false

/-- The real-to-zero public-key gap is the signed gap of one uniformly selected link/bit
hybrid, multiplied by the two dyadic range sizes. -/
theorem publicKeyChainHybrid_gap (n depth width capacity : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity)
    (test : (List (List Bool) × List (List (List Bool))) → ProbComp Bool) :
    (Game.succProbability (ProbComp.eval (E.publicKeyChainHybrid n depth depth >>= test)) : ℝ) -
      Game.succProbability (ProbComp.eval (E.publicKeyChainHybrid n depth 0 >>= test)) =
      (dyadicSize depth : ℝ) * dyadicSize capacity *
        (Game.succProbability (E.keyChainHybridGame n depth width capacity test false) -
          Game.succProbability (E.keyChainHybridGame n depth width capacity test true)) := by
  let games := fun i => ProbComp.eval (E.publicKeyChainHybrid n depth (depth - i) >>= test)
  let original := fun i => (PMF.uniformOfFintype (Fin (dyadicSize capacity))).bind
    (fun j => if j.val < width then ProbComp.eval
      (E.publicKeyLinkHybrid n (depth - i - 1) i j.val >>= test) else PMF.pure false)
  let replacement := fun i => (PMF.uniformOfFintype (Fin (dyadicSize capacity))).bind
    (fun j => if j.val < width then ProbComp.eval
      (E.publicKeyLinkHybrid n (depth - i - 1) i (j.val + 1) >>= test) else PMF.pure false)
  have hstep (i : ℕ) (hi : i < depth) :
      (Game.succProbability (games i) : ℝ) - Game.succProbability (games (i + 1)) =
        (dyadicSize capacity : ℝ) *
          (Game.succProbability (original i) - Game.succProbability (replacement i)) := by
    have hdepth : depth - i - 1 + i + 1 = depth := by omega
    have hbefore : depth - i - 1 + 1 = depth - i := by omega
    have h := E.publicKeyLinkHybrid_gap n (depth - i - 1) i width capacity
      hwidth hcapacity test
    rw [hdepth, hbefore] at h
    simpa only [games, original, replacement, Nat.sub_sub] using h
  have h := Game.succProbability_hybrid_reduction games original replacement
    depth (dyadicSize depth) (lt_dyadicSize depth).le (dyadicSize capacity) hstep
  simpa only [games, original, replacement, keyChainHybridGame, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure,
    Nat.sub_zero, Nat.sub_self, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using h

end Cslib.Crypto.Homomorphic.Scheme

end

end

public section

section

namespace Cslib.Crypto.Homomorphic.Scheme

open Probability Turing.MultiTapeTM

variable {E : Scheme}
  (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
  (hencrypt : IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits
    (fun p => E.encrypt p.1 p.2.1 p.2.2))
  {α : Type} {input : α ↪ List Bool} {n depth cut : α → ℕ}
  {keys : α → List (List Bool × List Bool)}

include hencrypt

/-- Encrypt every zero link, using the actual length of each supplied secret key. -/
@[fun_prop]
theorem isPPTOn_encryptZeroKeyLinks
    (hn : ComputableInPolyTime n input encUnary)
    (hkeys : ComputableInPolyTime keys input encKeyChainKeys) :
    IsPPTOn input encKeyChainLinks (fun a => E.encryptZeroKeyLinks (n a) (keys a)) := by
  ppt [encryptZeroKeyLinks]

/-- Sample the actual real-prefix/zero-suffix hybrid for every unary boundary, including
boundaries beyond the supplied list. -/
@[fun_prop]
theorem isPPTOn_encryptKeyLinksHybrid
    (hn : ComputableInPolyTime n input encUnary)
    (hcut : ComputableInPolyTime cut input encUnary)
    (hkeys : ComputableInPolyTime keys input encKeyChainKeys) :
    IsPPTOn input encKeyChainLinks (fun a => E.encryptKeyLinksHybrid (n a) (cut a) (keys a)) := by
  ppt [encryptKeyLinksHybrid]

include hkeyGen in
/-- Generate independent keys and hybrid links, charging the full public artifact. -/
@[fun_prop]
theorem isPPTOn_publicKeyChainHybrid
    (hn : ComputableInPolyTime n input encUnary)
    (hdepth : ComputableInPolyTime depth input encUnary)
    (hcut : ComputableInPolyTime cut input encUnary) :
    IsPPTOn input (encProd (encList encBits) encKeyChainLinks)
      (fun a => E.publicKeyChainHybrid (n a) (depth a) (cut a)) := by
  ppt [publicKeyChainHybrid]

/-- Refine one link's plaintext while sampling the real prefix and zero suffix. -/
@[fun_prop]
theorem isPPTOn_encryptKeyLinkHybrid
    {before after : α → List (List Bool × List Bool)}
    {predecessor next : α → List Bool × List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hbefore : ComputableInPolyTime before input encKeyChainKeys)
    (hpredecessor : ComputableInPolyTime predecessor input (encProd encBits encBits))
    (hnext : ComputableInPolyTime next input (encProd encBits encBits))
    (hafter : ComputableInPolyTime after input encKeyChainKeys)
    (hcut : ComputableInPolyTime cut input encUnary) :
    IsPPTOn input encKeyChainLinks
      (fun a => E.encryptKeyLinkHybrid (n a) (before a) (predecessor a) (next a)
        (after a) (cut a)) := by
  ppt [encryptKeyLinkHybrid]

/-- Insert the full challenge ciphertext into the actual boundary-link simulation. -/
@[fun_prop]
theorem isPPTOn_spliceEncryptedKeyLink
    {before after : α → List (List Bool × List Bool)}
    {predecessor next : α → List Bool × List Bool} {challenge : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hbefore : ComputableInPolyTime before input encKeyChainKeys)
    (hpredecessor : ComputableInPolyTime predecessor input (encProd encBits encBits))
    (hnext : ComputableInPolyTime next input (encProd encBits encBits))
    (hafter : ComputableInPolyTime after input encKeyChainKeys)
    (hcut : ComputableInPolyTime cut input encUnary)
    (hchallenge : ComputableInPolyTime challenge input encBits) :
    IsPPTOn input encKeyChainLinks
      (fun a => E.spliceEncryptedKeyLink (n a) (before a) (predecessor a) (next a)
        (after a) (cut a) (challenge a)) := by
  ppt [spliceEncryptedKeyLink]

end Cslib.Crypto.Homomorphic.Scheme

end

end
