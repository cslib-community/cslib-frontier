/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.GapCDH.Assumption
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Probability.Product
public import Mathlib.Data.FinEnum
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level random-oracle DH-KEM and certified Gap-CDH reduction

Over a `DecodablePrimeOrderGroupFamily`, this module states the fair-coin word-level random-oracle
Diffie–Hellman key-encapsulation mechanism ([KatzLindell2020], Construction 12.19, p. 431) and its
word-level ROM IND-CCA security notion ([KatzLindell2020], Definition 12.13, p. 425), together with
the explicit word-level Gap-CDH reduction `dhKEMToGapCDHWord` of Theorem 12.22 (p. 435) and its
uniform strict oracle-PPT certificate `isOraclePPTOn_dhKEMToGapCDHWord`.

Honest key generation `dhKEMKeyGenWordProb` and encapsulation `dhKEMEncapsWordProb` sample their
exponents in uniform strict (oracle) PPT over fair coins via `PrimeOrderGroupFamily.sampleExp`
(within statistical distance `1 / 2 ^ n` of uniform on `ZMod (F.order d)`), and
`dhKEMDecapsWordOracle` validates canonical group membership via `F.isElem` before evaluating the
random oracle, rejecting words outside `Set.range (F.encode d)` with `none` following the
ciphertext-validation remark of [KatzLindell2020], Construction 12.23 (pp. 435–436). In
`dhKEMCCAWordGame`, the random oracle `H : F.Carrier d → BitString (keyLen n)` is drawn uniformly,
key generation, challenge encapsulation, and non-challenge decapsulation queries execute
`dhKEMKeyGenWordProb`, `dhKEMEncapsWordProb`, and `dhKEMDecapsWordOracle` against `dhKEMROAnswer`,
hash queries outside `Set.range (F.encode d)` return `[]`, and decapsulation refuses `c = cStar`
with `[]`.

`dhKEMToGapCDHWord` mirrors `PrimeOrderGroupFamily.dhKEMToGapCDH` on words: when the public key
word equals `F.encode d 0` it outputs `F.encode d 0`; otherwise it samples a uniform `keyLen n`-bit
challenge key, answers the KEM adversary's `hash` and `decaps` queries from a list of
`DHKEMSimEntry` records using `F.isElem` and `queryDDHWord`, and extracts the first hash entry `z`
satisfying `queryDDHWord cStar z`. Its oracle-PPT certificate uses only `IsOraclePPT encBool A` and
`ComputableInPolyTime keyLen encUnary encUnary`.

## Main definitions

* `Cslib.Crypto.DHKEMOp`, `Cslib.Crypto.DHKEMChallenge`, `Cslib.Crypto.encDHKEMChallenge`: oracle
  operations and encoded challenge input `(d, h, c⋆, k̂)` of a word-level ROM IND-CCA adversary.
* `Cslib.Crypto.DHKEMSimEntry`, `Cslib.Crypto.encDHKEMSimEntry`: query-table entry record and
  encoding for the word reduction's `List.findSomeM?` scans.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DHKEMKeyPair`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.encDHKEMKeyPair`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DHKEMEncapsOutput`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.encDHKEMEncapsOutput`: key-pair and encapsulation
  output records and their encodings.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.dhKEMEncapsWord`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.dhKEMDecapsWord`: fixed-oracle word-level
  encapsulation and subgroup-validating decapsulation specifications.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.dhKEMKeyGenWordProb`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.dhKEMEncapsWordProb`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.dhKEMDecapsWordOracle`: fair-coin honest word-level
  key generation, ROM encapsulation, and subgroup-validating ROM decapsulation of Construction
  12.19.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.dhKEMROAnswer`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.dhKEMCCAWordAnswer`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.dhKEMCCAWordGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DHKEMROMINDCCA`: word-level ROM IND-CCA oracles,
  fair-coin experiment and security definition.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.simWordHandler`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.extractDHWord`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.dhKEMToGapCDHWord`: word-level query simulator,
  table extractor, and Gap-CDH reduction.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.dhKEMDecapsWord_encapsWord`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.dhKEMDecapsWord_of_not_isElem`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.run_dhKEMDecapsWordOracle_of_mem_support`:
  decapsulation recovers honest keys and rejects malformed ciphertexts.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_dhKEMKeyGenWordProb`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isOraclePPTOn_dhKEMEncapsWordProb`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isOraclePPTOn_dhKEMDecapsWordOracle`: uniform
  strict-(oracle-)PPT certificates for the honest algorithms of Construction 12.19.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isOraclePPTOn_dhKEMToGapCDHWord`: uniform strict
  oracle-PPT certificate for `dhKEMToGapCDHWord`.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], 3rd edition,
  Definition 12.13 (p. 425), Construction 12.19 (p. 431), §12.4.4 (p. 434), Theorem 12.22
  (p. 435), and Construction 12.23 (pp. 435–436).
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

/-- Oracle operations of a word-level ROM IND-CCA adversary against Construction 12.19: random-
oracle hash queries (`hash`) and decapsulation queries (`decaps`). -/
inductive DHKEMOp where
  /-- Evaluate the random oracle `H` at a candidate group-element word. -/
  | hash
  /-- Decapsulate a candidate ciphertext word. -/
  | decaps
  deriving DecidableEq

instance : FinEnum DHKEMOp := FinEnum.ofList [.hash, .decaps] (by intro x; cases x <;> simp)

instance : Finite DHKEMOp :=
  Finite.of_injective (fun | .hash => false | .decaps => true) (by rintro (_ | _) (_ | _) <;> simp)

/-- Challenge input `(d, h, c⋆, k̂)` of a word-level ROM IND-CCA adversary against Construction
12.19 ([KatzLindell2020], Definition 12.13, p. 425, and Construction 12.19, p. 431). -/
structure DHKEMChallenge (F : PrimeOrderGroupFamily) where
  /-- Public parameters selecting the group, its prime order, and its generator. -/
  groupParameters : F.Desc
  /-- Encoded public key element (`F.encode d (x • g)` in the experiment). -/
  publicPoint : List Bool
  /-- Encoded challenge ciphertext (`F.encode d (y • g)` in the experiment). -/
  ciphertext : List Bool
  /-- Challenge symmetric key word (`kReal` or uniform `kRand` of length `keyLen n`). -/
  key : List Bool

/-- Encoding of `DHKEMChallenge F` as the framed tuple of its four fields. -/
enc_structure encDHKEMChallenge (F : PrimeOrderGroupFamily) : DHKEMChallenge F where
  groupParameters : F.encDesc, publicPoint : encBits, ciphertext : encBits, key : encBits

/-- One entry in the word-level reduction's query table: `isDecaps = false` records a random-oracle
query `elem = z`, and `isDecaps = true` records a decapsulation query `elem = c`, paired with the
sampled `key` returned for it. -/
structure DHKEMSimEntry where
  /-- `false` for a hash entry (`.inl z`), `true` for a decapsulation entry (`.inr c`). -/
  isDecaps : Bool
  /-- Encoded group element (`z` or `c`). -/
  elem : List Bool
  /-- Key word returned for this entry. -/
  key : List Bool
  deriving DecidableEq

/-- Encoding of `DHKEMSimEntry` as the framed triple `(isDecaps, elem, key)`. -/
enc_structure encDHKEMSimEntry : DHKEMSimEntry where
  isDecaps : encBool, elem : encBits, key : encBits

/-- Match a table entry against a hash query `z`: hash entries compare `e.elem == z`, while
decapsulation entries ask the external DDH oracle whether `z = x • e.elem`. -/
def hashSelectWord (z : List Bool) (e : DHKEMSimEntry) :
    WordOracleComp Unit (Option (List Bool)) :=
  if e.isDecaps then
    (fun b => if b then some e.key else none) <$> queryDDHWord e.elem z
  else
    pure (if e.elem == z then some e.key else none)

/-- Match a table entry against a decapsulation query `c`: decapsulation entries compare
`e.elem == c`, while hash entries ask the external DDH oracle whether `e.elem = x • c`. -/
def decapsSelectWord (c : List Bool) (e : DHKEMSimEntry) :
    WordOracleComp Unit (Option (List Bool)) :=
  if e.isDecaps then
    pure (if e.elem == c then some e.key else none)
  else
    (fun b => if b then some e.key else none) <$> queryDDHWord c e.elem

/-- Return the key of the first matching entry in `table`, or sample a fresh uniform `m`-bit key
and prepend `⟨isDecaps, elem, key⟩`. -/
noncomputable def simLookupWord (m : ℕ)
    (select : DHKEMSimEntry → WordOracleComp Unit (Option (List Bool)))
    (isDecaps : Bool) (elem : List Bool) (table : List DHKEMSimEntry) :
    WordOracleComp Unit (List Bool × List DHKEMSimEntry) := do
  match ← table.findSomeM? select with
  | some key => return (key, table)
  | none =>
    let key ← ProbOracleComp.sample (BitString.sampleList m)
    return (key, ⟨isDecaps, elem, key⟩ :: table)

/-- Test whether a table entry is a hash entry `z` satisfying `z = x • cStar`. -/
def extractSelectWord (cStar : List Bool) (e : DHKEMSimEntry) :
    WordOracleComp Unit (Option (List Bool)) :=
  if e.isDecaps then
    pure none
  else
    (fun b => if b then some e.elem else none) <$> queryDDHWord cStar e.elem

namespace DecodablePrimeOrderGroupFamily

/-- Output of fair-coin word-level DH-KEM key generation: encoded public key element paired with
the sampled secret exponent residue `secretKey < F.order d`. -/
structure DHKEMKeyPair where
  /-- Encoded public key `F.encode d ((secretKey : ZMod (F.order d)) • F.generator d)`. -/
  publicKey : List Bool
  /-- Secret exponent residue sampled by `PrimeOrderGroupFamily.sampleExp`. -/
  secretKey : ℕ
  deriving DecidableEq

/-- Encoding of `DHKEMKeyPair` as the framed pair `(publicKey, secretKey)` with binary
`secretKey`. -/
enc_structure encDHKEMKeyPair : DHKEMKeyPair where
  publicKey : encBits, secretKey : encNat

/-- Output of word-level DH-KEM encapsulation: encoded group-element ciphertext and key word. -/
structure DHKEMEncapsOutput where
  /-- Encoded ciphertext `F.encode d (y • g)`. -/
  ciphertext : List Bool
  /-- Encapsulated symmetric key word `List.ofFn (H (y • h))`. -/
  key : List Bool
  deriving DecidableEq

/-- Encoding of `DHKEMEncapsOutput` as the framed pair `(ciphertext, key)`. -/
enc_structure encDHKEMEncapsOutput : DHKEMEncapsOutput where
  ciphertext : encBits, key : encBits

variable (F : DecodablePrimeOrderGroupFamily)

/-- Canonical `Fintype` instance on `F.Carrier d` induced by the bijection
`α ↦ α • F.generator d` from `ZMod (F.order d)`. -/
@[instance_reducible]
noncomputable def fintypeCarrier (d : F.Desc) : Fintype (F.Carrier d) :=
  Fintype.ofBijective _ (F.toPrimeOrderGroupFamily.smul_generator_bijective d)

/-- Word-level encapsulation of [KatzLindell2020], Construction 12.19 (p. 431), for random oracle
`H`, public key element `h`, and ephemeral exponent `y`: outputs the encoded ciphertext
`F.encode d (y • g)` and the key word `List.ofFn (H (y • h))`. -/
def dhKEMEncapsWord (d : F.Desc) {m : ℕ} (H : F.Carrier d → BitString m) (h : F.Carrier d)
    (y : ZMod (F.order d)) : DHKEMEncapsOutput :=
  ⟨F.encode d (y • F.generator d), List.ofFn (H (y • h))⟩

/-- Word-level decapsulation of [KatzLindell2020], Construction 12.19 (p. 431), with explicit group
membership validation ([KatzLindell2020], Construction 12.23, pp. 435–436): decodes `ciphertext` via
`F.decode d` and returns `some (List.ofFn (H (x • c)))` on valid group encodings, or `none` when
`¬ F.isElem (d, ciphertext)`. -/
def dhKEMDecapsWord (d : F.Desc) {m : ℕ} (H : F.Carrier d → BitString m) (x : ZMod (F.order d))
    (ciphertext : List Bool) : Option (List Bool) :=
  (F.decode d ciphertext).map fun c => List.ofFn (H (x • c))

/-- Decapsulating an honestly generated encapsulation under the matching secret key recovers its
symmetric key word. -/
@[simp] theorem dhKEMDecapsWord_encapsWord (d : F.Desc) {m : ℕ} (H : F.Carrier d → BitString m)
    (x y : ZMod (F.order d)) :
    F.dhKEMDecapsWord d H x (F.dhKEMEncapsWord d H (x • F.generator d) y).ciphertext =
      some (F.dhKEMEncapsWord d H (x • F.generator d) y).key := by
  simp [dhKEMDecapsWord, dhKEMEncapsWord, F.decode_encode, smul_smul, mul_comm]

/-- Decapsulation rejects any candidate ciphertext word outside `Set.range (F.encode d)`. -/
theorem dhKEMDecapsWord_of_not_isElem (d : F.Desc) {m : ℕ} (H : F.Carrier d → BitString m)
    (x : ZMod (F.order d)) {ciphertext : List Bool} (hc : F.isElem (d, ciphertext) = false) :
    F.dhKEMDecapsWord d H x ciphertext = none := by
  have hnone : F.decode d ciphertext = none :=
    F.decode_eq_none_iff.mpr ((F.isElem_eq_false_iff d ciphertext).mp hc)
  simp [dhKEMDecapsWord, hnone]

/-- Fair-coin word-level key generation of [KatzLindell2020], Construction 12.19 (p. 431), at
security parameter `n` and group `d`: samples `x ← F.toPrimeOrderGroupFamily.sampleExp n d`
(within statistical distance `1 / 2 ^ n` of uniform on `ZMod (F.order d)`) and outputs the encoded
public key `F.smul (d, x, F.encode d (F.generator d))` paired with `x`. -/
noncomputable def dhKEMKeyGenWordProb (n : ℕ) (d : F.Desc) : ProbComp DHKEMKeyPair := do
  let x ← F.toPrimeOrderGroupFamily.sampleExp n d
  return ⟨F.smul (d, x, F.encode d (F.generator d)), x⟩

/-- Fair-coin word-level random-oracle encapsulation of [KatzLindell2020], Construction 12.19
(p. 431), at security parameter `n`, group `d`, and symmetric key length `keyLen`: samples
`y ← F.toPrimeOrderGroupFamily.sampleExp n d`, computes the ciphertext word
`F.smul (d, y, F.encode d (F.generator d))` and shared Diffie–Hellman word
`F.smul (d, y, publicKey)`, and reads `keyLen n` bits from the random-oracle reply at that shared
word. -/
noncomputable def dhKEMEncapsWordProb (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (publicKey : List Bool) : WordOracleComp Unit DHKEMEncapsOutput := do
  let y ← ProbOracleComp.sample (F.toPrimeOrderGroupFamily.sampleExp n d)
  let ciphertext := F.smul (d, y, F.encode d (F.generator d))
  let shared := F.smul (d, y, publicKey)
  let key ← List.take (keyLen n) <$> ProbOracleComp.query ((), shared)
  return ⟨ciphertext, key⟩

/-- Word-level random-oracle decapsulation of [KatzLindell2020], Construction 12.19 (p. 431), with
explicit subgroup validation ([KatzLindell2020], Construction 12.23, pp. 435–436): rejects words
failing `F.isElem (d, ciphertext)` with `none`, and otherwise computes
`F.smul (d, secretKey, ciphertext)` and reads `keyLen n` bits from the random-oracle reply. -/
def dhKEMDecapsWordOracle (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc) (secretKey : ℕ)
    (ciphertext : List Bool) : WordOracleComp Unit (Option (List Bool)) :=
  if F.isElem (d, ciphertext) then do
    let shared := F.smul (d, secretKey, ciphertext)
    let key ← List.take (keyLen n) <$> ProbOracleComp.query ((), shared)
    return some key
  else
    return none

/-- Word-level random-oracle reply for `H : F.Carrier d → BitString m`: evaluates `H` on canonical
group encodings (`F.decode d w = some z`) and returns `[]` outside `Set.range (F.encode d)`. -/
def dhKEMROAnswer (d : F.Desc) {m : ℕ} (H : F.Carrier d → BitString m) (w : List Bool) :
    List Bool :=
  match F.decode d w with
  | some z => List.ofFn (H z)
  | none => []

/-- Running `dhKEMEncapsWordProb` on an encoded group element `F.encode d h` against
`dhKEMROAnswer d H` evaluates `dhKEMEncapsWord d H h` at the sampled exponent
`y ← F.toPrimeOrderGroupFamily.sampleExp n d`. -/
theorem run_dhKEMEncapsWordProb (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (H : F.Carrier d → BitString (keyLen n)) (h : F.Carrier d) :
    (F.dhKEMEncapsWordProb keyLen n d (F.encode d h)).run
        (fun req => pure (F.dhKEMROAnswer d H req.2)) =
      (fun y : ℕ => F.dhKEMEncapsWord d H h (y : ZMod (F.order d))) <$>
        F.toPrimeOrderGroupFamily.sampleExp n d := by
  simp only [dhKEMEncapsWordProb, dhKEMEncapsWord, dhKEMROAnswer, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbOracleComp.run_map, ProbOracleComp.run_query,
    map_pure, bind_pure_comp, F.smul_encode, F.decode_encode]
  refine congrArg (· <$> _) (funext fun y => ?_)
  simp [List.take_of_length_le (by simp : (List.ofFn (H _)).length ≤ keyLen n)]

/-- Running `dhKEMDecapsWordOracle` against `dhKEMROAnswer d H` computes
`F.dhKEMDecapsWord d H (secretKey : ZMod (F.order d)) ciphertext` on every candidate word,
including malformed ciphertexts outside `Set.range (F.encode d)`. -/
@[simp] theorem run_dhKEMDecapsWordOracle (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (H : F.Carrier d → BitString (keyLen n)) (secretKey : ℕ) (ciphertext : List Bool) :
    (F.dhKEMDecapsWordOracle keyLen n d secretKey ciphertext).run
        (fun req => pure (F.dhKEMROAnswer d H req.2)) =
      pure (F.dhKEMDecapsWord d H (secretKey : ZMod (F.order d)) ciphertext) := by
  cases hdec : F.decode d ciphertext with
  | none =>
    have his : F.isElem (d, ciphertext) = false := by simp [isElem, hdec]
    simp [dhKEMDecapsWordOracle, dhKEMDecapsWord, his, hdec]
  | some C =>
    have hw : ciphertext = F.encode d C := F.encode_eq_of_decode_eq_some hdec
    subst hw
    simp [dhKEMDecapsWordOracle, dhKEMDecapsWord, dhKEMROAnswer, F.smul_encode, F.decode_encode,
      List.take_of_length_le (by simp : (List.ofFn (H _)).length ≤ keyLen n)]

/-- **Decapsulation correctness for the fair-coin word-level DH-KEM**: for every key pair `keys`
generated by `dhKEMKeyGenWordProb n d` and every encapsulation `out` produced by
`dhKEMEncapsWordProb keyLen n d keys.publicKey` against `dhKEMROAnswer d H`, running
`dhKEMDecapsWordOracle keyLen n d keys.secretKey out.ciphertext` against the same random oracle
returns `pure (some out.key)`. -/
theorem run_dhKEMDecapsWordOracle_of_mem_support (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (H : F.Carrier d → BitString (keyLen n)) {keys : DHKEMKeyPair}
    (hkeys : keys ∈ (ProbComp.eval (F.dhKEMKeyGenWordProb n d)).support)
    {out : DHKEMEncapsOutput}
    (hout : out ∈ (ProbComp.eval ((F.dhKEMEncapsWordProb keyLen n d keys.publicKey).run
      fun req => pure (F.dhKEMROAnswer d H req.2))).support) :
    (F.dhKEMDecapsWordOracle keyLen n d keys.secretKey out.ciphertext).run
        (fun req => pure (F.dhKEMROAnswer d H req.2)) =
      pure (some out.key) := by
  simp only [dhKEMKeyGenWordProb, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, F.smul_encode] at hkeys
  obtain ⟨x, -, rfl⟩ := hkeys
  rw [F.run_dhKEMEncapsWordProb, ProbComp.eval_map, PMF.mem_support_map_iff] at hout
  obtain ⟨y, -, rfl⟩ := hout
  simp

/-- Word-level ROM IND-CCA oracle answer for Construction 12.19: `.hash w` replies via
`F.dhKEMROAnswer d H w`; `.decaps c` refuses `c = cStar` with `[]` (`encSilentOption encBits none`)
and otherwise encodes `F.dhKEMDecapsWord d H x c` via `encSilentOption encBits`. -/
def dhKEMCCAWordAnswer (d : F.Desc) {m : ℕ} (H : F.Carrier d → BitString m)
    (x : ZMod (F.order d)) (cStar : List Bool) : DHKEMOp × List Bool → List Bool
  | (.hash, w) => F.dhKEMROAnswer d H w
  | (.decaps, c) =>
    if c = cStar then []
    else encSilentOption encBits (F.dhKEMDecapsWord d H x c)

/-- Fixed-group fair-coin word-level ROM IND-CCA game for Construction 12.19 at security parameter
`n` and group `d`: draws the random oracle `H : F.Carrier d → BitString (keyLen n)` uniformly, runs
the fair-coin key generator `dhKEMKeyGenWordProb n d` and challenge encapsulator
`dhKEMEncapsWordProb keyLen n d` against `dhKEMROAnswer d H`, supplies the real encapsulated key
when `bit = true` (`b = 0` in [KatzLindell2020], Definition 12.13, p. 425) and an independent
uniform `keyLen n`-bit key when `bit = false` (`b = 1`), and answers random-oracle and
non-challenge decapsulation queries via `dhKEMROAnswer` and `dhKEMDecapsWordOracle`. -/
noncomputable def dhKEMCCAWordGameAt (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → WordOracleComp DHKEMOp Bool) (bit : Bool) (n : ℕ)
    (d : F.Desc) : Game :=
  letI : Fintype (F.Carrier d) := F.fintypeCarrier d
  do
    let H ← Probability.PMF.pi fun _ : F.Carrier d =>
      ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))
    let keys ← ProbComp.eval (F.dhKEMKeyGenWordProb n d)
    let ⟨cStar, kReal⟩ ← ProbComp.eval
      ((F.dhKEMEncapsWordProb keyLen n d keys.publicKey).run
        fun req => pure (F.dhKEMROAnswer d H req.2))
    let random ← ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))
    let challenge := encDHKEMChallenge F.toPrimeOrderGroupFamily
      ⟨d, keys.publicKey, cStar, if bit then kReal else List.ofFn random⟩
    ProbComp.eval ((adversary n challenge).run fun
      | (.hash, w) => pure (F.dhKEMROAnswer d H w)
      | (.decaps, c) =>
        if c = cStar then pure []
        else encSilentOption encBits <$>
          (F.dhKEMDecapsWordOracle keyLen n d keys.secretKey c).run
            fun req => pure (F.dhKEMROAnswer d H req.2))

/-- **Fair-coin word-level ROM IND-CCA game** for Construction 12.19 ([KatzLindell2020], Definition
12.13, p. 425, and Construction 12.19, p. 431) over `setup` and symmetric key length `keyLen`. -/
noncomputable def dhKEMCCAWordGame (setup : ℕ → PMF F.Desc) (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → WordOracleComp DHKEMOp Bool) (bit : Bool) (n : ℕ) : Game :=
  (setup n).bind (F.dhKEMCCAWordGameAt keyLen adversary bit n)

/-- **Random-oracle IND-CCA security** of the fair-coin word-level DH-KEM (Construction 12.19, with
subgroup-validating decapsulation as in Construction 12.23) with key length `keyLen`: every uniform
strict oracle-PPT adversary has negligible distinguishing advantage between the real-key
(`bit = true`) and random-key (`bit = false`) worlds of `dhKEMCCAWordGame`.

Encapsulation, decapsulation and the adversary share one random function in this game.
The generic `Cslib.Crypto.KEM.cpaExperiment` runs closed honest algorithms and gives the
distinguisher a single challenge. -/
def DHKEMROMINDCCA (setup : ℕ → PMF F.Desc) (keyLen : ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (fun A n => F.dhKEMCCAWordGame setup keyLen A true n)
    (fun A n => F.dhKEMCCAWordGame setup keyLen A false n)
    (IsOraclePPT encBool)

/-- Stateful query simulator of `dhKEMToGapCDHWord` at parameter `n`, group `d`, and challenge
ciphertext word `cStar`: answers valid `.hash z` and non-challenge valid `.decaps c` queries
consistently from its `DHKEMSimEntry` table via `queryDDHWord`, and answers out-of-group or
challenge-decapsulation queries with `[]` without modifying the table. -/
noncomputable def simWordHandler (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc) (cStar : List Bool)
    (req : DHKEMOp × List Bool) (table : List DHKEMSimEntry) :
    WordOracleComp Unit (List Bool × List DHKEMSimEntry) :=
  match req with
  | (.hash, z) =>
    if F.isElem (d, z) then
      simLookupWord (keyLen n) (hashSelectWord z) false z table
    else
      pure ([], table)
  | (.decaps, c) =>
    if !F.isElem (d, c) || c == cStar then
      pure ([], table)
    else
      (fun (key, nextTable) => (encSilentOption encBits (some key), nextTable)) <$>
        simLookupWord (keyLen n) (decapsSelectWord c) true c table

/-- Extract the first hash entry `z` in `table` satisfying `queryDDHWord cStar z`, falling back to
`F.encode d 0` when none matches. -/
def extractDHWord (d : F.Desc) (cStar : List Bool) (table : List DHKEMSimEntry) :
    WordOracleComp Unit (List Bool) :=
  (fun r => r.getD (F.encode d 0)) <$> table.findSomeM? (extractSelectWord cStar)

/-- **Word-level Gap-CDH reduction** of [KatzLindell2020], Theorem 12.22 (p. 435), mirroring
`PrimeOrderGroupFamily.dhKEMToGapCDH`: on `input = ⟨n, d, cStar, h⟩`, outputs `F.encode d 0` when
`h == F.encode d 0`; otherwise samples a uniform `keyLen n`-bit challenge key, runs `adversary n`
against `simWordHandler`, and extracts the first hash query matching `x • cStar` via
`extractDHWord`. -/
noncomputable def dhKEMToGapCDHWord (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → WordOracleComp DHKEMOp Bool) : F.GapCDHAdversary :=
  fun input =>
    if input.rightPublic == F.encode input.groupParameters 0 then
      pure (F.encode input.groupParameters 0)
    else do
      let key ← ProbOracleComp.sample (BitString.sampleList (keyLen input.secParam))
      let challenge := encDHKEMChallenge F.toPrimeOrderGroupFamily
        ⟨input.groupParameters, input.rightPublic, input.leftPublic, key⟩
      let (_, finalTable) ← (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (F.simWordHandler keyLen input.secParam input.groupParameters input.leftPublic))
        (adversary input.secParam challenge)).run []
      F.extractDHWord input.groupParameters input.leftPublic finalTable

/-! ### Uniform strict oracle-PPT certificate for `dhKEMToGapCDHWord` -/

end DecodablePrimeOrderGroupFamily

private structure SearchState where
  remaining : List DHKEMSimEntry
  found : Option (List Bool)

private enc_structure encSearchState : SearchState where
  remaining : (encList encDHKEMSimEntry), found : (encSilentOption encBits)

private def searchStep {α : Type}
    (select : α → DHKEMSimEntry → WordOracleComp Unit (Option (List Bool))) (a : α)
    (s : SearchState) : WordOracleComp Unit SearchState :=
  if s.found.isSome || s.remaining.isEmpty then
    pure ⟨[], s.found⟩
  else
    let e := s.remaining.headD ⟨false, [], []⟩
    (fun r => if r.isSome then SearchState.mk [] r else ⟨s.remaining.tail, none⟩) <$> select a e

private theorem iterate_searchStep_eq_findSomeM? {α : Type}
    (select : α → DHKEMSimEntry → WordOracleComp Unit (Option (List Bool))) (a : α)
    (t : List DHKEMSimEntry) :
    SearchState.found <$> OracleComp.iterate t.length (searchStep select a) ⟨t, none⟩ =
      t.findSomeM? (select a) := by
  induction t with
  | nil => simp [List.findSomeM?_nil]
  | cons e rest ih =>
    rw [List.length_cons, OracleComp.iterate_succ_bind]
    simp only [searchStep, Option.isSome_none, List.isEmpty_cons, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte, List.headD_cons, List.tail_cons, List.findSomeM?_cons, map_bind, bind_map_left]
    refine congrArg (Bind.bind (select a e)) (funext fun r => ?_)
    cases r with
    | none => simpa using ih
    | some v =>
      have hpure : searchStep select a ⟨[], some v⟩ = pure ⟨[], some v⟩ := by simp [searchStep]
      simp [OracleComp.iterate_eq_pure rest.length _ _ hpure]

-- Dedicated bounded-iteration certificate rather than `IsOraclePPTOn.foldlM_of_bounded_growth`,
-- which requires constant step growth whereas `Option (List Bool)` grows by up to `keyLen n` bits.
private theorem isOraclePPTOn_findSomeM? {α : Type} {input : α ↪ List Bool}
    {table : α → List DHKEMSimEntry}
    {select : α → DHKEMSimEntry → WordOracleComp Unit (Option (List Bool))}
    (htable : ComputableInPolyTime table input (encList encDHKEMSimEntry))
    (hselect : IsOraclePPTOn (encProd input encDHKEMSimEntry) (encSilentOption encBits)
      (fun p => select p.1 p.2))
    (hval : ∀ a e v, some v ∈ OracleComp.support (select a e) →
      v.length ≤ e.elem.length + e.key.length) :
    IsOraclePPTOn input (encSilentOption encBits)
      (fun a => (table a).findSomeM? (select a)) := by
  have hstep : IsOraclePPTOn (encProd input encSearchState) encSearchState
      (fun p => searchStep select p.1 p.2) := by
    realize_ppt [searchStep]
  have hloop : IsOraclePPTOn input encSearchState
      (fun a => OracleComp.iterate (table a).length (searchStep select a) ⟨table a, none⟩) := by
    refine IsOraclePPTOn.iterateWith_of_bounded_growth
      (hcount := by realize_ppt) (hinitial := by realize_ppt) hstep (PolyBounded.const 0) ?_
    intro a s next hnext
    simp only [searchStep, OracleComp.support] at hnext
    by_cases hc : (s.found.isSome || s.remaining.isEmpty) = true
    · simp only [hc, ↓reduceIte, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hnext
      subst hnext
      enc_len [encSearchState_apply]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, OracleComp.mem_supportWith_map_iff] at hnext
      obtain ⟨r, hr, hnext⟩ := hnext
      subst hnext
      obtain ⟨hf, hne⟩ : s.found = none ∧ s.remaining ≠ [] := by
        cases h1 : s.found <;> cases h2 : s.remaining <;> simp_all
      cases hrem : s.remaining with
      | nil => exact absurd hrem hne
      | cons e rest =>
        cases r with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          enc_len [encSearchState_apply, hrem, hf]
        | some v =>
          have hv := hval a e v (by simpa [OracleComp.support, hrem] using hr)
          simp only [Option.isSome_some, ↓reduceIte]
          enc_len [encSearchState_apply, encDHKEMSimEntry_apply, hrem, hf]
  refine (IsOraclePPTOn.map hloop (f := SearchState.found) (by realize_ppt)).congr
    fun a State oracle s => ?_
  rw [iterate_searchStep_eq_findSomeM?]

theorem mem_support_findSomeM?
    {select : DHKEMSimEntry → WordOracleComp Unit (Option (List Bool))}
    {table : List DHKEMSimEntry} {v : List Bool}
    (h : some v ∈ OracleComp.support (table.findSomeM? select)) :
    ∃ e ∈ table, some v ∈ OracleComp.support (select e) := by
  induction table with
  | nil => simp [List.findSomeM?_nil, OracleComp.support] at h
  | cons e rest ih =>
    simp only [List.findSomeM?_cons, OracleComp.support, OracleComp.mem_supportWith_bind_iff] at h
    obtain ⟨r, hr, h'⟩ := h
    cases r with
    | some w =>
      simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff, Option.some.injEq] at h'
      exact ⟨e, List.mem_cons_self, h' ▸ hr⟩
    | none =>
      obtain ⟨e', he', hse'⟩ := ih h'
      exact ⟨e', List.mem_cons_of_mem e he', hse'⟩

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

private theorem isOraclePPTOn_simLookup {α : Type} {input : α ↪ List Bool}
    {m : α → ℕ} {elem : α → List Bool} {table : α → List DHKEMSimEntry}
    {select : α → DHKEMSimEntry → WordOracleComp Unit (Option (List Bool))}
    (hm : ComputableInPolyTime m input encUnary)
    (helem : ComputableInPolyTime elem input encBits)
    (htable : ComputableInPolyTime table input (encList encDHKEMSimEntry))
    (isDecaps : Bool)
    (hselect : IsOraclePPTOn (encProd input encDHKEMSimEntry) (encSilentOption encBits)
      (fun p => select p.1 p.2))
    (hval : ∀ c e v, some v ∈ OracleComp.support (select c e) →
      v.length ≤ e.elem.length + e.key.length) :
    IsOraclePPTOn input (encProd encBits (encList encDHKEMSimEntry))
      (fun c => simLookupWord (m c) (select c) isDecaps (elem c) (table c)) := by
  have hfind := isOraclePPTOn_findSomeM? htable hselect hval
  realize_ppt [simLookupWord]

private theorem dhkem_eq_key_of_mem_support_select {w : List Bool} {e : DHKEMSimEntry}
    {v : List Bool}
    (h : some v ∈ OracleComp.support (hashSelectWord w e) ∨
      some v ∈ OracleComp.support (decapsSelectWord w e)) : v = e.key := by
  have hpure {b : Bool} (hv : some v ∈ OracleComp.support
      (pure (if b then some e.key else none) : WordOracleComp Unit (Option (List Bool)))) :
      v = e.key := by
    simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hv
    split_ifs at hv
    exact Option.some.inj hv
  have hmap {q : WordOracleComp Unit Bool}
      (hv : some v ∈ OracleComp.support ((fun b => if b then some e.key else none) <$> q)) :
      v = e.key := by
    simp only [OracleComp.support, OracleComp.mem_supportWith_map_iff] at hv
    obtain ⟨(_ | _), _, hb⟩ := hv
    · simp at hb
    · exact Option.some.inj hb.symm
  rcases h with h | h <;> by_cases hd : e.isDecaps <;>
    simp only [hashSelectWord, decapsSelectWord, hd, Bool.false_eq_true, ↓reduceIte] at h
  · exact hmap h
  · exact hpure h
  · exact hpure h
  · exact hmap h

private theorem isOraclePPTOn_simWordHandler {keyLen : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    IsOraclePPTOn
      (encHandlerCall (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encBits)
        (encFinEnum DHKEMOp) (encList encDHKEMSimEntry))
      (encProd encBits (encList encDHKEMSimEntry))
      (fun call => F.simWordHandler keyLen call.1.1.secParam
        call.1.1.groupParameters call.1.1.leftPublic call.2.1 call.2.2) := by
  let ECall := encHandlerCall (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encBits)
    (encFinEnum DHKEMOp) (encList encDHKEMSimEntry)
  have hhashLookup := isOraclePPTOn_simLookup (input := ECall)
    (m := fun call => keyLen call.1.1.secParam) (elem := fun call => call.2.1.2)
    (table := fun call => call.2.2) (select := fun call e => hashSelectWord call.2.1.2 e)
    (by realize_ppt [ECall]) (by realize_ppt [ECall]) (by realize_ppt [ECall]) false
    (by realize_ppt [ECall, hashSelectWord])
    fun _ _ _ hv => dhkem_eq_key_of_mem_support_select (.inl hv) ▸ Nat.le_add_left _ _
  have hdecLookup := isOraclePPTOn_simLookup (input := ECall)
    (m := fun call => keyLen call.1.1.secParam) (elem := fun call => call.2.1.2)
    (table := fun call => call.2.2) (select := fun call e => decapsSelectWord call.2.1.2 e)
    (by realize_ppt [ECall]) (by realize_ppt [ECall]) (by realize_ppt [ECall]) true
    (by realize_ppt [ECall, decapsSelectWord])
    fun _ _ _ hv => dhkem_eq_key_of_mem_support_select (.inr hv) ▸ Nat.le_add_left _ _
  refine IsOraclePPTOn.finite_cases (Operation := Unit) (input := ECall)
    (tagEncoding := encFinEnum DHKEMOp) (tag := fun call => call.2.1.1)
    (branch := fun choice call =>
      F.simWordHandler keyLen call.1.1.secParam call.1.1.groupParameters call.1.1.leftPublic
        (choice, call.2.1.2) call.2.2)
    (by realize_ppt [ECall]) fun choice => ?_
  cases choice <;> realize_ppt [ECall, simWordHandler]

private theorem simWordHandler_preserve (keyLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (cStar : List Bool) (req : DHKEMOp × List Bool)
    (table : List DHKEMSimEntry) (hinv : ∀ e ∈ table, e.key.length ≤ keyLen n)
    (res : List Bool × List DHKEMSimEntry)
    (hmem : res ∈ OracleComp.support (F.simWordHandler keyLen n d cStar req table)) :
    (∀ e ∈ res.2, e.key.length ≤ keyLen n) ∧
      res.1.length ≤ 4 * req.2.length + 2 * keyLen n + 16 ∧
      (encList encDHKEMSimEntry res.2).length ≤
        (encList encDHKEMSimEntry table).length +
          (4 * req.2.length + 2 * keyLen n + 16) := by
  obtain ⟨op, w⟩ := req
  obtain ⟨resKey, resTable⟩ := res
  dsimp only
  have hlookup (isDec : Bool) (select : DHKEMSimEntry → WordOracleComp Unit (Option (List Bool)))
      (hsel : ∀ e v, some v ∈ OracleComp.support (select e) → v = e.key)
      {key : List Bool} {t' : List DHKEMSimEntry}
      (hm : (key, t') ∈ OracleComp.support (simLookupWord (keyLen n) select isDec w table)) :
      (∀ e ∈ t', e.key.length ≤ keyLen n) ∧
        key.length ≤ keyLen n ∧
        (encList encDHKEMSimEntry t').length ≤
          (encList encDHKEMSimEntry table).length +
            (4 * w.length + 2 * keyLen n + 16) := by
    simp only [simLookupWord, OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hm
    obtain ⟨found, hfound, hm⟩ := hm
    cases found with
    | some k =>
      simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      obtain ⟨e, he, hse⟩ := mem_support_findSomeM? hfound
      exact ⟨hinv, hsel e _ hse ▸ hinv e he, by omega⟩
    | none =>
      have hm' : (key, t') ∈ OracleComp.support (do
          let k ← ProbOracleComp.sample (BitString.sampleList (keyLen n))
          pure (k, DHKEMSimEntry.mk isDec w k :: table)) := hm
      simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm'
      obtain ⟨_, hk, rfl, rfl⟩ := hm'
      have hks : key ∈ OracleComp.support
          (ProbOracleComp.sample (BitString.sampleList (keyLen n))) := hk
      have hlen : key.length = keyLen n := by
        simpa only [ProbOracleComp.support_sample, BitString.eval_sampleList,
          BitString.mem_support_uniformList_iff] using hks
      refine ⟨List.forall_mem_cons.mpr ⟨by simp [hlen], hinv⟩, hlen.le, ?_⟩
      enc_len [encDHKEMSimEntry_apply, hlen]
  cases op with
  | hash =>
    by_cases helem : F.isElem (d, w) = true
    · simp only [simWordHandler, helem, ↓reduceIte] at hmem
      obtain ⟨h1, h2, h3⟩ := hlookup false (hashSelectWord w)
        (fun _ _ hv => dhkem_eq_key_of_mem_support_select (.inl hv)) hmem
      exact ⟨h1, by omega, h3⟩
    · simp only [simWordHandler, helem, Bool.false_eq_true, ↓reduceIte, OracleComp.support,
        OracleComp.supportWith_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨hinv, by simp,
        by omega⟩
  | decaps =>
    by_cases hbad : (!F.isElem (d, w) || w == cStar) = true
    · simp only [simWordHandler, hbad, ↓reduceIte, OracleComp.support,
        OracleComp.supportWith_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨hinv, by simp,
        by omega⟩
    · simp only [simWordHandler, hbad, Bool.false_eq_true, ↓reduceIte, OracleComp.support,
        OracleComp.mem_supportWith_map_iff, Prod.mk.injEq] at hmem
      obtain ⟨⟨key, t'⟩, hlk, rfl, rfl⟩ := hmem
      obtain ⟨h1, h2, h3⟩ := hlookup true (decapsSelectWord w)
        (fun _ _ hv => dhkem_eq_key_of_mem_support_select (.inr hv)) hlk
      exact ⟨h1, by simp [encSilentOption]; omega, h3⟩

private theorem isOraclePPTOn_extractDHWord {α : Type} {input : α ↪ List Bool}
    {d : α → F.Desc} {cStar : α → List Bool} {table : α → List DHKEMSimEntry}
    (hd : ComputableInPolyTime d input F.encDesc)
    (hcStar : ComputableInPolyTime cStar input encBits)
    (htable : ComputableInPolyTime table input (encList encDHKEMSimEntry)) :
    IsOraclePPTOn input encBits (fun a => F.extractDHWord (d a) (cStar a) (table a)) := by
  have hextSel : IsOraclePPTOn (encProd input encDHKEMSimEntry) (encSilentOption encBits)
      (fun p => extractSelectWord (cStar p.1) p.2) := by
    realize_ppt [extractSelectWord]
  have hextFind := isOraclePPTOn_findSomeM? (select := fun a e => extractSelectWord (cStar a) e)
    htable hextSel fun _ e v hv => by
    by_cases hd : e.isDecaps
    · simp [extractSelectWord, hd, OracleComp.support] at hv
    · simp only [extractSelectWord, hd, Bool.false_eq_true, ↓reduceIte, OracleComp.support,
        OracleComp.mem_supportWith_map_iff] at hv
      obtain ⟨b, _, hb⟩ := hv
      cases b <;> simp only [↓reduceIte, reduceCtorEq, Option.some.injEq] at hb
      exact hb ▸ Nat.le_add_right _ _
  realize_ppt [extractDHWord]

/-- **Uniform strict oracle-PPT certificate** for `dhKEMToGapCDHWord`, derived solely from
`IsOraclePPT encBool adversary` and `ComputableInPolyTime keyLen encUnary encUnary`. -/
theorem isOraclePPTOn_dhKEMToGapCDHWord {keyLen : ℕ → ℕ}
    {adversary : ℕ → List Bool → WordOracleComp DHKEMOp Bool}
    (hA : IsOraclePPT encBool adversary)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    IsOraclePPTOn (encGapCDHInput F.toPrimeOrderGroupFamily) encBits
      (F.dhKEMToGapCDHWord keyLen adversary) := by
  have hrun := hA.run_interpret_preprocess_open
    (input := encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encBits)
    (handler := fun c req table => F.simWordHandler keyLen c.1.secParam
      c.1.groupParameters c.1.leftPublic req table)
    (prepare := fun c : GapCDHInput F.toPrimeOrderGroupFamily × List Bool =>
      (c.1.secParam, encDHKEMChallenge F.toPrimeOrderGroupFamily
        ⟨c.1.groupParameters, c.1.rightPublic, c.1.leftPublic, c.2⟩))
    (resources := fun c w => 4 * w.length + 2 * keyLen c.1.secParam + 16)
    (stateEncoding := encList encDHKEMSimEntry)
    (by realize_ppt) (F.isOraclePPTOn_simWordHandler hkeyLen)
    (initial := fun _ => ([] : List DHKEMSimEntry)) (by realize_ppt)
    (fun c table => ∀ e ∈ table, e.key.length ≤ keyLen c.1.secParam) (by simp)
    (by realize_ppt)
    (fun c => F.simWordHandler_preserve keyLen c.1.secParam c.1.groupParameters c.1.leftPublic)
  have := F.isOraclePPTOn_extractDHWord
    (input := encProd (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encBits)
      (encProd encBool (encList encDHKEMSimEntry)))
    (d := fun p => p.1.1.groupParameters) (cStar := fun p => p.1.1.leftPublic)
    (table := fun p => p.2.2) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [dhKEMToGapCDHWord]

/-- Specialization of `isOraclePPTOn_dhKEMToGapCDHWord` to `keyLen = id`. -/
theorem isOraclePPTOn_dhKEMToGapCDHWord_id
    {adversary : ℕ → List Bool → WordOracleComp DHKEMOp Bool}
    (hA : IsOraclePPT encBool adversary) :
    IsOraclePPTOn (encGapCDHInput F.toPrimeOrderGroupFamily) encBits
      (F.dhKEMToGapCDHWord id adversary) :=
  F.isOraclePPTOn_dhKEMToGapCDHWord hA ComputableInPolyTime.id'

/-! ### Uniform strict-(oracle-)PPT certificates for honest Construction 12.19 algorithms -/

/-- `dhKEMKeyGenWordProb` is uniform strict PPT whenever `n` and `d` are computable in polynomial
time. -/
theorem isPPTOn_dhKEMKeyGenWordProb {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc) :
    IsPPTOn encIn encDHKEMKeyPair (fun a => F.dhKEMKeyGenWordProb (n a) (d a)) := by
  realize_ppt [dhKEMKeyGenWordProb]

/-- `dhKEMEncapsWordProb` is uniform strict oracle-PPT whenever `keyLen`, `n`, `d`, and
`publicKey` are computable in polynomial time. -/
theorem isOraclePPTOn_dhKEMEncapsWordProb {γ : Type} {encIn : γ ↪ List Bool}
    {keyLen : ℕ → ℕ} {n : γ → ℕ} {d : γ → F.Desc} {publicKey : γ → List Bool}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpk : ComputableInPolyTime publicKey encIn encBits) :
    IsOraclePPTOn encIn encDHKEMEncapsOutput
      (fun a => F.dhKEMEncapsWordProb keyLen (n a) (d a) (publicKey a)) := by
  realize_ppt [dhKEMEncapsWordProb]

/-- `dhKEMDecapsWordOracle` is uniform strict oracle-PPT whenever `keyLen`, `n`, `d`, `secretKey`,
and `ciphertext` are computable in polynomial time. -/
theorem isOraclePPTOn_dhKEMDecapsWordOracle {γ : Type} {encIn : γ ↪ List Bool}
    {keyLen : ℕ → ℕ} {n : γ → ℕ} {d : γ → F.Desc}
    {secretKey : γ → ℕ} {ciphertext : γ → List Bool}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsk : ComputableInPolyTime secretKey encIn encNat)
    (hct : ComputableInPolyTime ciphertext encIn encBits) :
    IsOraclePPTOn encIn (encSilentOption encBits)
      (fun a => F.dhKEMDecapsWordOracle keyLen (n a) (d a) (secretKey a) (ciphertext a)) := by
  realize_ppt [dhKEMDecapsWordOracle]

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
