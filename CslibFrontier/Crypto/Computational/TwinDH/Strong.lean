/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Computational.TwinDH
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Strong Twin Diffie–Hellman to Computational Diffie–Hellman reduction

Over a `DecodablePrimeOrderGroupFamily`, this module defines the word-level Strong Twin
Diffie–Hellman (`StrongTwinDH`) game and hardness notion, the explicit trapdoor-simulation CDH
reduction `strongTwinDHToCDHWord` (and its typed lift `strongTwinDHToTypedCDH`), and proves:

1. **Direct efficiency certificates (`isPPTOn_strongTwinDHToCDHWord`,
   `isPPT_strongTwinDHToTypedCDH`):** whenever the word-level Strong Twin-DH adversary is uniform
   strict oracle-PPT on `encStrongTwinDHInput`, the CDH reduction `strongTwinDHToCDHWord` is
   uniform strict PPT (`IsPPTOn`), reusing the finite-group Trapdoor Test oracle from
   `CslibFrontier.Crypto.Computational.TwinDH` via `F.add`, `F.smul`, `F.isElem`, and
   `F.sampleExp`.
2. **Concrete `Q`-query bounds (`succProbability_strongTwinDHWordExp_le`,
   `succProbability_strongTwinDHWordGame_le`, `succProbability_strongTwinDHWordGame_le_cdhGame`):**
   for any `Q`-query-bounded adversary on a group of order `q` (or setup with minimum supported
   order `m`), the Strong Twin-DH success probability exceeds the reduction's CDH success
   probability by at most `Q / q + 2 / 2 ^ n` (or `Q / m + 2 / 2 ^ n`).
3. **Asymptotic reductions (`WordCDH.strongTwinDH`, `CDH.strongTwinDH`):** when setup group
   descriptions have polynomially bounded bit-length and `1 / m n` is negligible across supported
   group orders `≥ m n > 0`, `F.WordCDH setup` (and `F.CDH setup`) implies `F.StrongTwinDH setup`.
4. **Zero-query guessing lower bound (`inv_le_succProbability_strongTwinDHWordGame_zeroGuesser`):**
   a concrete `0`-query oracle-PPT guesser succeeds with probability at least `(M : ℝ≥0)⁻¹` when
   supported group orders are at most `M`.

## Main definitions

* `Cslib.Crypto.TwinOracleQuery`, `Cslib.Crypto.encTwinOracleQuery`,
  `Cslib.Crypto.twinOracleQueryDecoder`: framed `(Y, Z₁, Z₂)` word-level Twin-DH query wire
  layout and total decoder.
* `Cslib.Crypto.TwinDHResponse`, `Cslib.Crypto.encTwinDHResponse`,
  `Cslib.Crypto.twinDHResponseDecoder`: framed `(Z₁, Z₂)` answer pair and total decoder.
* `Cslib.Crypto.StrongTwinDHInput`, `Cslib.Crypto.encStrongTwinDHInput`: word-level Strong
  Twin-DH challenge `(1^n, d, encode X₁, encode X₂, encode Y)`.
* `Cslib.Crypto.queryTwinDHWord`: query helper for the word-level Twin-DH decision oracle.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.twinDHFunctionOracle`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.trapdoorSecondWord`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.trapdoorFunctionOracle`: word-level real Twin-DH
  oracle, trapdoor second public key word, and polynomial-time trapdoor test oracle.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.strongTwinDHWordGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.StrongTwinDH`: word-level Strong Twin-DH game and
  asymptotic hardness property.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.strongTwinDHToCDHWord`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.strongTwinDHToTypedCDH`: certified word-level and
  typed CDH reductions from Strong Twin-DH.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.strongTwinDHZeroGuesser`: deterministic `0`-query
  Strong Twin-DH guesser.

## Main results

* `Cslib.Crypto.isOraclePPTOn_queryTwinDHWord`: `queryTwinDHWord` preserves `IsOraclePPTOn`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.trapdoorSecondWord_encode`: `trapdoorSecondWord`
  implements `TwinDH.trapdoorSecond` on canonical encodings.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_strongTwinDHToCDHWord`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPT_strongTwinDHToTypedCDH`: direct uniform
  strict-PPT reduction certificates.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.succProbability_strongTwinDHWordExp_le`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.succProbability_strongTwinDHWordGame_le`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.succProbability_strongTwinDHWordGame_le_cdhGame`:
  concrete `Q`-query Strong Twin-DH to CDH reduction bounds.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.WordCDH.strongTwinDH`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.CDH.strongTwinDH`: asymptotic Strong Twin-DH
  hardness from `WordCDH` and `CDH`.
* `DecodablePrimeOrderGroupFamily.inv_le_succProbability_strongTwinDHWordGame_zeroGuesser`:
  concrete `0`-query lower bound.

## References

* Mathematical background context: D. Cash, E. Kiltz, and V. Shoup, *The Twin Diffie–Hellman
  Problem and Applications*, EUROCRYPT 2008 / *J. Cryptology* 2009.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- A word-level Twin Diffie–Hellman oracle query `(Y, Z₁, Z₂)`. -/
structure TwinOracleQuery where
  /-- Encoded candidate challenge element `Y`. -/
  base : List Bool
  /-- Encoded first candidate Diffie–Hellman element `Z₁`. -/
  first : List Bool
  /-- Encoded second candidate Diffie–Hellman element `Z₂`. -/
  second : List Bool
  deriving DecidableEq

/-- Framed word encoding and total decoder for `TwinOracleQuery`. -/
dec_structure encTwinOracleQuery twinOracleQueryDecoder : TwinOracleQuery where
  base : Decoder.bits, first : Decoder.bits, second : Decoder.bits

/-- A word-level Strong Twin Diffie–Hellman response `(Z₁, Z₂)`. -/
structure TwinDHResponse where
  /-- Encoded first response element `Z₁`. -/
  first : List Bool
  /-- Encoded second response element `Z₂`. -/
  second : List Bool
  deriving DecidableEq

/-- Framed word encoding and total decoder for `TwinDHResponse`. -/
dec_structure encTwinDHResponse twinDHResponseDecoder : TwinDHResponse where
  first : Decoder.bits, second : Decoder.bits

/-- Input `(1^n, d, X₁, X₂, Y)` of a word-level Strong Twin-DH adversary over `F`. -/
structure StrongTwinDHInput (F : PrimeOrderGroupFamily) where
  /-- The security parameter, passed in unary. -/
  secParam : ℕ
  /-- Public group description selecting carrier, prime order, and generator. -/
  groupParameters : F.Desc
  /-- Encoded first public key `X₁`. -/
  leftPublic : List Bool
  /-- Encoded second public key `X₂`. -/
  rightPublic : List Bool
  /-- Encoded challenge element `Y`. -/
  challengePublic : List Bool

/-- Encoding of `StrongTwinDHInput F` with unary `secParam`, `F.encDesc`, and `encBits`. -/
enc_structure encStrongTwinDHInput (F : PrimeOrderGroupFamily) : StrongTwinDHInput F where
  secParam : encUnary,
  groupParameters : F.encDesc,
  leftPublic : encBits,
  rightPublic : encBits,
  challengePublic : encBits

/-- Query the external Twin-DH decision function oracle on `(y, z₁, z₂)` and decode its Boolean
reply bit via `Decoder.bool`. -/
def queryTwinDHWord (y z₁ z₂ : List Bool) : FunctionOracleComp Unit Bool :=
  Decoder.bool.decode <$> ProbOracleComp.query ((), encTwinOracleQuery ⟨y, z₁, z₂⟩)

/-- `queryTwinDHWord` is uniform strict oracle-PPT whenever its three word arguments are
computable in polynomial time. -/
@[fun_prop]
theorem isOraclePPTOn_queryTwinDHWord {α : Type} {input : α ↪ List Bool}
    {y z₁ z₂ : α → List Bool}
    (hy : ComputableInPolyTime y input encBits)
    (hz₁ : ComputableInPolyTime z₁ input encBits)
    (hz₂ : ComputableInPolyTime z₂ input encBits) :
    IsOraclePPTOn input encBool (fun a => queryTwinDHWord (y a) (z₁ a) (z₂ a)) := by
  have hreq := (encTwinOracleQuery_mk_polyTime hy hz₁ hz₂).encoding_comp
  have htake : IsOraclePPTOn input encBits (fun a =>
      List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encTwinOracleQuery ⟨y a, z₁ a, z₂ a⟩)) :=
    IsOraclePPTOn.query_take () hreq (ComputableInPolyTime.const 1)
  refine (IsOraclePPTOn.map htake Decoder.bool.computableInPolyTime).congr
    fun a State oracle s => ?_
  have hhead : ∀ w : List Bool, Decoder.bool.decode (List.take 1 w) = Decoder.bool.decode w := by
    intro w; cases w <;> rfl
  simp only [queryTwinDHWord, Functor.map_map, hhead]

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-- Canonical `Fintype` instance on `F.Carrier d` via `smul_generator_bijective`. -/
@[instance_reducible]
private noncomputable def carrierFintype (d : F.Desc) : Fintype (F.Carrier d) :=
  Fintype.ofBijective _ (F.toPrimeOrderGroupFamily.smul_generator_bijective d)

private theorem card_carrierFintype (d : F.Desc) :
    @Fintype.card (F.Carrier d) (F.carrierFintype d) = F.order d := by
  let _ := F.carrierFintype d
  simpa only [Nat.card_eq_fintype_card] using F.card_carrier d

/-! ### Word-level Twin-DH and Trapdoor Oracles -/

/-- Word-level Twin-DH predicate on `(yWord, z₁Word, z₂Word)` relative to `(X₁, X₂)`.
Returns `false` whenever any argument fails canonical group-element decoding. -/
noncomputable def twinDHOraclePred (d : F.Desc) (X₁ X₂ : F.Carrier d)
    (yWord z₁Word z₂Word : List Bool) : Bool :=
  match F.decode d yWord, F.decode d z₁Word, F.decode d z₂Word with
  | some Y, some Z₁, some Z₂ =>
      TwinDH.realTwinDHOracle (F.order d) (F.generator d) X₁ X₂ ⟨Y, Z₁, Z₂⟩
  | _, _, _ => false

/-- On canonical encodings, `twinDHOraclePred` agrees with `TwinDH.realTwinDHOracle`. -/
@[simp] theorem twinDHOraclePred_encode (d : F.Desc) (X₁ X₂ Y Z₁ Z₂ : F.Carrier d) :
    F.twinDHOraclePred d X₁ X₂ (F.encode d Y) (F.encode d Z₁) (F.encode d Z₂) =
      TwinDH.realTwinDHOracle (F.order d) (F.generator d) X₁ X₂ ⟨Y, Z₁, Z₂⟩ := by
  simp [twinDHOraclePred, F.decode_encode]

/-- Word-level real Twin-DH oracle: on framed `encTwinOracleQuery ⟨y, z₁, z₂⟩`, decides whether
`(y, z₁, z₂)` decodes to a valid `TwinDH.isTwinDH` tuple relative to `(X₁, X₂)`; all malformed or
out-of-group queries return `encBool false`. -/
noncomputable def twinDHFunctionOracle (d : F.Desc) (X₁ X₂ : F.Carrier d)
    (w : List Bool) : List Bool :=
  let q := twinOracleQueryDecoder.decode w
  encBool (encTwinOracleQuery q == w && F.twinDHOraclePred d X₁ X₂ q.base q.first q.second)

/-- On a framed `TwinOracleQuery`, `twinDHFunctionOracle` decides `twinDHOraclePred`. -/
theorem twinDHFunctionOracle_encTwinOracleQuery (d : F.Desc) (X₁ X₂ : F.Carrier d)
    (y z₁ z₂ : List Bool) :
    F.twinDHFunctionOracle d X₁ X₂ (encTwinOracleQuery ⟨y, z₁, z₂⟩) =
      encBool (F.twinDHOraclePred d X₁ X₂ y z₁ z₂) := by
  unfold twinDHFunctionOracle
  rw [twinOracleQueryDecoder.decode_enc]
  simp only [beq_self_eq_true, Bool.true_and]

@[simp] theorem run_queryTwinDHWord_real (d : F.Desc) (X₁ X₂ : F.Carrier d)
    (y z₁ z₂ : List Bool) :
    (queryTwinDHWord y z₁ z₂).run
        (fun req => pure (F.twinDHFunctionOracle d X₁ X₂ req.2)) =
      pure (F.twinDHOraclePred d X₁ X₂ y z₁ z₂) := by
  simp only [queryTwinDHWord, ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure,
    twinDHFunctionOracle_encTwinOracleQuery, Decoder.bool.decode_enc]

/-- Polynomial-time word-level computation of the trapdoor second public key
`X₂ = s • g - r • X₁ = s • g + (q - r % q) • X₁`. -/
def trapdoorSecondWord (d : F.Desc) (x₁Word : List Bool) (rNat sNat : ℕ) : List Bool :=
  F.add (d, F.smul (d, sNat, F.encode d (F.generator d)),
    F.smul (d, F.order d - rNat % F.order d, x₁Word))

/-- On canonical encodings, `trapdoorSecondWord` computes `TwinDH.trapdoorSecond`. -/
theorem trapdoorSecondWord_encode (d : F.Desc) (X₁ : F.Carrier d) (rNat sNat : ℕ) :
    F.trapdoorSecondWord d (F.encode d X₁) rNat sNat =
      F.encode d (TwinDH.trapdoorSecond (F.generator d) X₁
        (rNat : ZMod (F.order d)) (sNat : ZMod (F.order d))) := by
  have hmod_lt : rNat % F.order d < F.order d := Nat.mod_lt rNat (F.prime_order d).pos
  have hneg : (((F.order d - rNat % F.order d : ℕ) : ZMod (F.order d))) =
      -(rNat : ZMod (F.order d)) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← ZMod.natCast_mod rNat (F.order d), ← Nat.cast_add, Nat.sub_add_cancel hmod_lt.le,
      ZMod.natCast_self]
  unfold trapdoorSecondWord TwinDH.trapdoorSecond
  rw [F.smul_encode, F.smul_encode, F.add_encode, hneg, neg_smul, sub_eq_add_neg]

/-- Word-level Trapdoor Test predicate checking canonical group membership of all three query
words via `F.isElem` and verifying `Z₂ + r • Z₁ = s • Y` on words via `F.add` and `F.smul`. -/
def trapdoorOraclePred (d : F.Desc) (rNat sNat : ℕ) (yWord z₁Word z₂Word : List Bool) : Bool :=
  F.isElem (d, yWord) && F.isElem (d, z₁Word) && F.isElem (d, z₂Word) &&
    (F.add (d, z₂Word, F.smul (d, rNat, z₁Word)) == F.smul (d, sNat, yWord))

/-- On canonical encodings, `trapdoorOraclePred` agrees with `TwinDH.trapdoorTestBool`. -/
@[simp] theorem trapdoorOraclePred_encode (d : F.Desc) (rNat sNat : ℕ)
    (Y Z₁ Z₂ : F.Carrier d) :
    F.trapdoorOraclePred d rNat sNat (F.encode d Y) (F.encode d Z₁) (F.encode d Z₂) =
      TwinDH.trapdoorTestBool (rNat : ZMod (F.order d)) (sNat : ZMod (F.order d))
        ⟨Y, Z₁, Z₂⟩ := by
  simp only [trapdoorOraclePred, F.isElem_encode, Bool.true_and, F.add_encode, F.smul_encode,
    TwinDH.trapdoorTestBool]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, (F.encode_injective d).eq_iff]

/-- Word-level Trapdoor Test oracle matching `twinDHFunctionOracle`'s framing and `F.isElem`
validation. -/
def trapdoorFunctionOracle (d : F.Desc) (rNat sNat : ℕ) (w : List Bool) : List Bool :=
  let q := twinOracleQueryDecoder.decode w
  encBool (encTwinOracleQuery q == w && F.trapdoorOraclePred d rNat sNat q.base q.first q.second)

/-- On a framed `TwinOracleQuery`, `trapdoorFunctionOracle` decides `trapdoorOraclePred`. -/
theorem trapdoorFunctionOracle_encTwinOracleQuery (d : F.Desc) (rNat sNat : ℕ)
    (y z₁ z₂ : List Bool) :
    F.trapdoorFunctionOracle d rNat sNat (encTwinOracleQuery ⟨y, z₁, z₂⟩) =
      encBool (F.trapdoorOraclePred d rNat sNat y z₁ z₂) := by
  unfold trapdoorFunctionOracle
  rw [twinOracleQueryDecoder.decode_enc]
  simp only [beq_self_eq_true, Bool.true_and]

@[simp] theorem run_queryTwinDHWord_trapdoor (d : F.Desc) (rNat sNat : ℕ)
    (y z₁ z₂ : List Bool) :
    (queryTwinDHWord y z₁ z₂).run
        (fun req => pure (F.trapdoorFunctionOracle d rNat sNat req.2)) =
      pure (F.trapdoorOraclePred d rNat sNat y z₁ z₂) := by
  simp only [queryTwinDHWord, ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure,
    trapdoorFunctionOracle_encTwinOracleQuery, Decoder.bool.decode_enc]

/-! ### Strong Twin-DH experiment, assumption, and CDH reductions -/

/-- A word-level Strong Twin-DH adversary over `F` receives `StrongTwinDHInput` and queries a
single `Unit` channel representing the Twin-DH decision oracle. -/
abbrev StrongTwinDHAdversary : Type :=
  StrongTwinDHInput F.toPrimeOrderGroupFamily → FunctionOracleComp Unit (List Bool)

/-- Fixed-group word-level Strong Twin-DH experiment at `(n, d)`. -/
noncomputable def strongTwinDHWordExperiment (n : ℕ) (d : F.Desc)
    (adversary : F.StrongTwinDHAdversary) : Game := ProbComp.eval do
  let x₁ ← $ᵗ ZMod (F.order d)
  let x₂ ← $ᵗ ZMod (F.order d)
  let y ← $ᵗ ZMod (F.order d)
  let g := F.generator d
  let guess ← (adversary ⟨n, d, F.encode d (x₁ • g), F.encode d (x₂ • g), F.encode d (y • g)⟩).run
    fun req => pure (F.twinDHFunctionOracle d (x₁ • g) (x₂ • g) req.2)
  return decide
    (guess = encTwinDHResponse ⟨F.encode d ((x₁ * y) • g), F.encode d ((x₂ * y) • g)⟩)

/-- Word-level Strong Twin Diffie–Hellman game over `(F, setup)`: draw `d ← setup n`, sample
uniform exponents `(x₁, x₂, y)`, answer Twin-DH oracle queries via `twinDHFunctionOracle`, and
accept when the adversary outputs
`encTwinDHResponse ⟨encode ((x₁ * y) • g), encode ((x₂ * y) • g)⟩`.
-/
noncomputable def strongTwinDHWordGame (setup : ℕ → PMF F.Desc)
    (adversary : F.StrongTwinDHAdversary) (n : ℕ) : Game :=
  (setup n).bind (F.strongTwinDHWordExperiment n · adversary)

@[simp] theorem strongTwinDHWordGame_pure (d : F.Desc) (adversary : F.StrongTwinDHAdversary)
    (n : ℕ) :
    F.strongTwinDHWordGame (fun _ => PMF.pure d) adversary n =
      F.strongTwinDHWordExperiment n d adversary :=
  PMF.pure_bind _ _

/-- The asymptotic word-level Strong Twin Diffie–Hellman assumption over `(F, setup)`: every
uniform strict oracle-PPT adversary on `encStrongTwinDHInput` wins `strongTwinDHWordGame` with
negligible probability. -/
def StrongTwinDH (setup : ℕ → PMF F.Desc) : Prop :=
  ∀ adversary : F.StrongTwinDHAdversary,
    IsOraclePPTOn (encStrongTwinDHInput F.toPrimeOrderGroupFamily) encBits adversary →
      Negligible fun n => Game.succProbability (F.strongTwinDHWordGame setup adversary n)

/-- Word-level CDH reduction from Strong Twin-DH: given `(n, d, X₁Word, YWord)`, sample trapdoor
scalars `(r, s)` via `F.sampleExp n d`, synthesize `X₂Word = F.trapdoorSecondWord d X₁Word r s`,
run `adversary` against `F.trapdoorFunctionOracle d r s`, and return the decoded first component
`Z₁Word`. -/
noncomputable def strongTwinDHToCDHWord (adversary : F.StrongTwinDHAdversary)
    (n : ℕ) (input : F.Desc × List Bool × List Bool) : ProbComp (List Bool) := do
  let (d, X₁Word, YWord) := input
  let r ← F.sampleExp n d
  let s ← F.sampleExp n d
  let x₂Word := F.trapdoorSecondWord d X₁Word r s
  let out ← (adversary ⟨n, d, X₁Word, x₂Word, YWord⟩).run
    fun req => pure (F.trapdoorFunctionOracle d r s req.2)
  return (twinDHResponseDecoder.decode out).first

/-- Typed CDH reduction obtained by decoding `strongTwinDHToCDHWord`'s output into `F.Carrier d`.
-/
noncomputable def strongTwinDHToTypedCDH (adversary : F.StrongTwinDHAdversary) :
    F.toPrimeOrderGroupFamily.CDHAdversary :=
  F.wordToTypedCDHAdversary (F.strongTwinDHToCDHWord adversary)

/-! ### Direct efficiency certificates (`IsPPTOn` / `CDHAdversary.IsPPT`) -/

private structure TwinCDHCaller (F : PrimeOrderGroupFamily) where
  secParam : ℕ
  groupParameters : F.Desc
  leftPublic : List Bool
  challengePublic : List Bool
  trapdoorR : ℕ
  trapdoorS : ℕ

private enc_structure encTwinCDHCaller (F : PrimeOrderGroupFamily) : TwinCDHCaller F where
  secParam : encUnary,
  groupParameters : F.encDesc,
  leftPublic : encBits,
  challengePublic : encBits,
  trapdoorR : encNat,
  trapdoorS : encNat

@[fun_prop]
private theorem computableInPolyTime_trapdoorSecondWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {x₁Word : α → List Bool} {rNat sNat : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hx₁ : ComputableInPolyTime x₁Word enc encBits)
    (hr : ComputableInPolyTime rNat enc encNat)
    (hs : ComputableInPolyTime sNat enc encNat) :
    ComputableInPolyTime (fun a => F.trapdoorSecondWord (d a) (x₁Word a) (rNat a) (sNat a))
      enc encBits := by
  have hmod : ComputableInPolyTime (fun a => rNat a % F.order (d a)) enc encNat :=
    ComputableInPolyTime.binary_mod.comp (hr.prod (F.computableInPolyTime_order_comp hd))
  have _ : ComputableInPolyTime (fun a => F.order (d a) - rNat a % F.order (d a)) enc encNat :=
    ComputableInPolyTime.binary_sub.comp ((F.computableInPolyTime_order_comp hd).prod hmod)
  polytime [trapdoorSecondWord]

@[fun_prop]
private theorem computableInPolyTime_trapdoorOraclePred {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {rNat sNat : α → ℕ} {yWord z₁Word z₂Word : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hr : ComputableInPolyTime rNat enc encNat)
    (hs : ComputableInPolyTime sNat enc encNat)
    (hy : ComputableInPolyTime yWord enc encBits)
    (hz₁ : ComputableInPolyTime z₁Word enc encBits)
    (hz₂ : ComputableInPolyTime z₂Word enc encBits) :
    ComputableInPolyTime
      (fun a => F.trapdoorOraclePred (d a) (rNat a) (sNat a) (yWord a) (z₁Word a) (z₂Word a))
      enc encBool := by
  have _ := F.computableInPolyTime_isElem_app hd hy
  have _ := F.computableInPolyTime_isElem_app hd hz₁
  have _ := F.computableInPolyTime_isElem_app hd hz₂
  polytime [trapdoorOraclePred]

@[fun_prop]
private theorem computableInPolyTime_trapdoorFunctionOracle {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {rNat sNat : α → ℕ} {w : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hr : ComputableInPolyTime rNat enc encNat)
    (hs : ComputableInPolyTime sNat enc encNat)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => F.trapdoorFunctionOracle (d a) (rNat a) (sNat a) (w a))
      enc encBits := by
  have hdec := twinOracleQueryDecoder.computableInPolyTime
  have henc : ComputableInPolyTime encTwinOracleQuery (dec_enc% twinOracleQueryDecoder) encBits :=
    ComputableInPolyTime.id'.encoding_comp
  have _ : ComputableInPolyTime (fun q : TwinOracleQuery => q.base)
      (encTwinOracleQuery) encBits := by
    polytime
  have _ : ComputableInPolyTime (fun q : TwinOracleQuery => q.first)
      (encTwinOracleQuery) encBits := by
    polytime
  have _ : ComputableInPolyTime (fun q : TwinOracleQuery => q.second)
      (encTwinOracleQuery) encBits := by
    polytime
  polytime [trapdoorFunctionOracle]

private theorem isPPTOn_strongTwinDHRun {adversary : F.StrongTwinDHAdversary}
    (hA : IsOraclePPTOn (encStrongTwinDHInput F.toPrimeOrderGroupFamily) encBits adversary) :
    IsPPTOn (encTwinCDHCaller F.toPrimeOrderGroupFamily) (encProd encBits (encFinEnum Unit))
      (fun c => (OracleComp.interpret (OracleComp.sumHandler
        (fun n => StateT.lift (ProbComp.unifFin n))
        (fun req (_ : Unit) =>
          pure (F.trapdoorFunctionOracle c.groupParameters c.trapdoorR c.trapdoorS req.2, ())))
        (adversary ⟨c.secParam, c.groupParameters, c.leftPublic,
          F.trapdoorSecondWord c.groupParameters c.leftPublic c.trapdoorR c.trapdoorS,
          c.challengePublic⟩)).run ()) := by
  let prepare (c : TwinCDHCaller F.toPrimeOrderGroupFamily) :
      StrongTwinDHInput F.toPrimeOrderGroupFamily :=
    ⟨c.secParam, c.groupParameters, c.leftPublic,
      F.trapdoorSecondWord c.groupParameters c.leftPublic c.trapdoorR c.trapdoorS,
      c.challengePublic⟩
  let handler (c : TwinCDHCaller F.toPrimeOrderGroupFamily) (req : Unit × List Bool) (_ : Unit) :
      ProbComp (List Bool × Unit) :=
    pure (F.trapdoorFunctionOracle c.groupParameters c.trapdoorR c.trapdoorS req.2, ())
  have hprepare : ComputableInPolyTime prepare (encTwinCDHCaller F.toPrimeOrderGroupFamily)
      (encStrongTwinDHInput F.toPrimeOrderGroupFamily) := by
    polytime [prepare]
  have hhandler : IsPPTOn
      (encProd (encTwinCDHCaller F.toPrimeOrderGroupFamily)
        (encProd (encProd (encFinEnum Unit) encBits) (encFinEnum Unit)))
      (encProd encBits (encFinEnum Unit))
      (fun ⟨caller, request, state⟩ => handler caller request state) :=
    (by realize_ppt [handler] : IsPPTOn
      (encProd (encTwinCDHCaller F.toPrimeOrderGroupFamily)
        (encProd (encProd (encFinEnum Unit) encBits) (encFinEnum Unit)))
      (encProd encBits (encFinEnum Unit))
      (fun x => handler x.1 x.2.1 x.2.2))
  have hrun := hA.run_interpret_preprocess (operationEncoding := encFinEnum Unit)
    (stateEncoding := encFinEnum Unit) (handler := handler)
    hprepare hhandler (ComputableInPolyTime.const ()) (fun _ _ => True) (fun _ => trivial)
    (resources := fun _ _ => 1) (ComputableInPolyTime.const 1)
    fun c req _ _ result hmem => by
      dsimp only [handler] at hmem
      rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hmem
      subst result
      refine ⟨trivial, ?_, Nat.le_add_right _ _⟩
      simp only [trapdoorFunctionOracle, encBool_apply, List.length_singleton, le_refl]
  exact hrun

/-- **Direct efficiency certificate for `strongTwinDHToCDHWord`**: if `adversary` is uniform
strict oracle-PPT on `encStrongTwinDHInput`, then `strongTwinDHToCDHWord adversary` is uniform
strict PPT on `F.toPrimeOrderGroupFamily.encWordCDHInput`. -/
theorem isPPTOn_strongTwinDHToCDHWord {adversary : F.StrongTwinDHAdversary}
    (hA : IsOraclePPTOn (encStrongTwinDHInput F.toPrimeOrderGroupFamily) encBits adversary) :
    IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput encBits
      (fun x => F.strongTwinDHToCDHWord adversary x.1 x.2) := by
  let stepRun (n : ℕ) (d : F.Desc) (x₁Word yWord : List Bool) (r s : ℕ) :
      ProbComp (List Bool × Unit) :=
    (OracleComp.interpret (OracleComp.sumHandler
      (fun m => StateT.lift (ProbComp.unifFin m))
      (fun req (_ : Unit) =>
        pure (F.trapdoorFunctionOracle d r s req.2, ())))
      (adversary ⟨n, d, x₁Word, F.trapdoorSecondWord d x₁Word r s, yWord⟩)).run ()
  have hrun : IsPPTOn (encTwinCDHCaller F.toPrimeOrderGroupFamily)
      (encProd encBits (encFinEnum Unit))
      (fun c => stepRun c.secParam c.groupParameters c.leftPublic c.challengePublic
        c.trapdoorR c.trapdoorS) :=
    F.isPPTOn_strongTwinDHRun hA
  have _ := twinDHResponseDecoder.computableInPolyTime
  have _ : IsPPTOn
      (encProd (encProd F.toPrimeOrderGroupFamily.encWordCDHInput encNat) encNat)
      (encProd encBits (encFinEnum Unit))
      (fun z => stepRun z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 z.1.1.2.2.2 z.1.2 z.2) :=
    hrun.preprocess (prepare := fun z :
        ((ℕ × F.Desc × List Bool × List Bool) × ℕ) × ℕ =>
        (⟨z.1.1.1, z.1.1.2.1, z.1.1.2.2.1, z.1.1.2.2.2, z.1.2, z.2⟩ :
          TwinCDHCaller F.toPrimeOrderGroupFamily)) (by polytime)
  have hword : IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput encBits (fun x => do
      let r ← F.toPrimeOrderGroupFamily.sampleExp x.1 x.2.1
      let s ← F.toPrimeOrderGroupFamily.sampleExp x.1 x.2.1
      let p ← stepRun x.1 x.2.1 x.2.2.1 x.2.2.2 r s
      return (twinDHResponseDecoder.decode p.1).first) := by
    realize_ppt
  refine hword.congr fun ⟨n, d, x₁W, yW⟩ => ?_
  simp only [strongTwinDHToCDHWord, stepRun, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun s => ?_))
  have hlift : (fun (req : Unit × List Bool) (_ : Unit) =>
        pure (F.trapdoorFunctionOracle d r s req.2, ())) =
      (fun req => StateT.lift (m := ProbComp)
        (pure (F.trapdoorFunctionOracle d r s req.2) : ProbComp (List Bool))) := by
    funext req st
    cases st
    simp [StateT.lift]
  have hstate :
      (OracleComp.interpret (OracleComp.sumHandler
        (fun m => StateT.lift (ProbComp.unifFin m))
        (fun req (_ : Unit) => pure (F.trapdoorFunctionOracle d r s req.2, ())))
        (adversary ⟨n, d, x₁W, F.trapdoorSecondWord d x₁W r s, yW⟩)).run () =
      (·, ()) <$> (adversary ⟨n, d, x₁W, F.trapdoorSecondWord d x₁W r s, yW⟩).run
        (fun req => pure (F.trapdoorFunctionOracle d r s req.2)) := by
    rw [hlift]
    exact ProbOracleComp.runState_lift
      (adversary ⟨n, d, x₁W, F.trapdoorSecondWord d x₁W r s, yW⟩)
      (fun req => pure (F.trapdoorFunctionOracle d r s req.2)) ()
  rw [hstate, ProbComp.eval_map, PMF.bind_map]
  rfl

/-- **Direct efficiency certificate for `strongTwinDHToTypedCDH`**: `strongTwinDHToTypedCDH` is
uniform strict PPT (`CDHAdversary.IsPPT`) whenever `adversary` is uniform strict oracle-PPT. -/
theorem isPPT_strongTwinDHToTypedCDH {adversary : F.StrongTwinDHAdversary}
    (hA : IsOraclePPTOn (encStrongTwinDHInput F.toPrimeOrderGroupFamily) encBits adversary) :
    (F.strongTwinDHToTypedCDH adversary).IsPPT :=
  F.isPPT_wordToTypedCDHAdversary (F.isPPTOn_strongTwinDHToCDHWord hA)

/-! ### Query translation and concrete `Q`-query Strong 2DH → CDH reduction -/

/-- Translate a word-level Twin-DH oracle computation to a typed `TwinQuery (F.Carrier d)`
oracle computation by decoding canonical framed triples via `F.decode d` and answering
malformed or out-of-group queries immediately with `encBool false`. -/
noncomputable def liftToTypedTwinOracle (d : F.Desc) :
    FunctionOracleComp Unit (List Bool) →
      ProbOracleComp (fun _ : TwinDH.TwinQuery (F.Carrier d) => Bool) (List Bool) :=
  ProbOracleComp.simulate fun req =>
    let q := twinOracleQueryDecoder.decode req.2
    if encTwinOracleQuery q == req.2 then
      match F.decode d q.base, F.decode d q.first, F.decode d q.second with
      | some Y, some Z₁, some Z₂ => encBool <$> ProbOracleComp.query ⟨Y, Z₁, Z₂⟩
      | _, _, _ => pure (encBool false)
    else pure (encBool false)

private theorem isQueryBounded_liftToTypedTwinOracle (d : F.Desc)
    {prog : FunctionOracleComp Unit (List Bool)} {Q : ℕ} (hQ : prog.IsQueryBounded Q) :
    (F.liftToTypedTwinOracle d prog).IsQueryBounded Q := by
  unfold liftToTypedTwinOracle ProbOracleComp.simulate
  rw [OracleComp.substitute_eq_interpret]
  refine hQ.interpret fun q => ?_
  rcases q with m | req
  · simpa [OracleComp.sumHandler] using
      ProbOracleComp.IsQueryBounded.sample
        (spec := fun _ : TwinDH.TwinQuery (F.Carrier d) => Bool) (ProbComp.unifFin m)
  · dsimp only [OracleComp.sumHandler]
    split_ifs
    · cases F.decode d (twinOracleQueryDecoder.decode req.2).base with
      | none => exact .pure _ 1
      | some Y =>
        cases F.decode d (twinOracleQueryDecoder.decode req.2).first with
        | none => exact .pure _ 1
        | some Z₁ =>
          cases F.decode d (twinOracleQueryDecoder.decode req.2).second with
          | none => exact .pure _ 1
          | some Z₂ =>
            exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
              (ProbOracleComp.IsQueryBounded.query
                (spec := fun _ : TwinDH.TwinQuery (F.Carrier d) => Bool) ⟨Y, Z₁, Z₂⟩)
    · exact .pure _ 1

private theorem eval_run_liftToTypedTwinOracle_eq (d : F.Desc)
    (typedOracle : TwinDH.TwinQuery (F.Carrier d) → Bool)
    (wordPred : List Bool → List Bool → List Bool → Bool)
    (wordOracle : List Bool → List Bool)
    (hdef : ∀ w, wordOracle w =
      let q := twinOracleQueryDecoder.decode w
      encBool (encTwinOracleQuery q == w && wordPred q.base q.first q.second))
    (henc : ∀ Y Z₁ Z₂, wordPred (F.encode d Y) (F.encode d Z₁) (F.encode d Z₂) =
      typedOracle ⟨Y, Z₁, Z₂⟩)
    (hnone : ∀ y z₁ z₂,
      (F.decode d y = none ∨ F.decode d z₁ = none ∨ F.decode d z₂ = none) →
        wordPred y z₁ z₂ = false)
    (prog : FunctionOracleComp Unit (List Bool)) :
    ProbComp.eval ((F.liftToTypedTwinOracle d prog).run fun qry => pure (typedOracle qry)) =
      ProbComp.eval (prog.run fun req => pure (wordOracle req.2)) := by
  rw [liftToTypedTwinOracle, ProbOracleComp.run_simulate]
  congr 2
  funext req
  rw [hdef]
  dsimp only
  split_ifs with hcanon
  · cases h1 : F.decode d (twinOracleQueryDecoder.decode req.2).base <;>
      cases h2 : F.decode d (twinOracleQueryDecoder.decode req.2).first <;>
      cases h3 : F.decode d (twinOracleQueryDecoder.decode req.2).second
    case some.some.some Y Z₁ Z₂ =>
      rw [F.encode_eq_of_decode_eq_some h1, F.encode_eq_of_decode_eq_some h2,
        F.encode_eq_of_decode_eq_some h3]
      simp only [ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure, hcanon,
        Bool.true_and, henc]
    all_goals
      have hwp := hnone (twinOracleQueryDecoder.decode req.2).base
        (twinOracleQueryDecoder.decode req.2).first
        (twinOracleQueryDecoder.decode req.2).second (by simp [h1, h2, h3])
      simp [hwp]
  · have hfalse : (encTwinOracleQuery (twinOracleQueryDecoder.decode req.2) == req.2) = false :=
      Bool.eq_false_iff.mpr hcanon
    simp only [hfalse, Bool.false_and, ProbOracleComp.run_pure]

private theorem eval_run_liftToTypedTwinOracle_real (d : F.Desc) (X₁ X₂ : F.Carrier d)
    (prog : FunctionOracleComp Unit (List Bool)) :
    ProbComp.eval ((F.liftToTypedTwinOracle d prog).run fun qry =>
        pure (TwinDH.realTwinDHOracle (F.order d) (F.generator d) X₁ X₂ qry)) =
      ProbComp.eval (prog.run fun req => pure (F.twinDHFunctionOracle d X₁ X₂ req.2)) :=
  F.eval_run_liftToTypedTwinOracle_eq d _ (F.twinDHOraclePred d X₁ X₂)
    (F.twinDHFunctionOracle d X₁ X₂) (fun _ => rfl) (F.twinDHOraclePred_encode d X₁ X₂)
    (fun _ _ _ h => by rcases h with h | h | h <;> simp [twinDHOraclePred, h]) prog

private theorem eval_run_liftToTypedTwinOracle_trapdoor (d : F.Desc) (rNat sNat : ℕ)
    (prog : FunctionOracleComp Unit (List Bool)) :
    ProbComp.eval ((F.liftToTypedTwinOracle d prog).run fun qry =>
        pure (TwinDH.trapdoorTestBool (rNat : ZMod (F.order d)) (sNat : ZMod (F.order d)) qry)) =
      ProbComp.eval (prog.run fun req => pure (F.trapdoorFunctionOracle d rNat sNat req.2)) := by
  classical
  exact F.eval_run_liftToTypedTwinOracle_eq d _ (F.trapdoorOraclePred d rNat sNat)
    (F.trapdoorFunctionOracle d rNat sNat) (fun _ => rfl) (F.trapdoorOraclePred_encode d rNat sNat)
    (fun _ _ _ h => by rcases h with h | h | h <;> simp [trapdoorOraclePred, isElem, h]) prog

private theorem succProbability_strongTwinDHWordExp_ideal_le (n : ℕ) (d : F.Desc)
    (adversary : F.StrongTwinDHAdversary) {Q : ℕ}
    (hQ : ∀ x₁ x₂ y : ZMod (F.order d),
      (adversary ⟨n, d, F.encode d (x₁ • F.generator d), F.encode d (x₂ • F.generator d),
        F.encode d (y • F.generator d)⟩).IsQueryBounded Q) :
    Game.succProbability (F.strongTwinDHWordExperiment n d adversary) ≤
      Game.succProbability
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₁ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun s =>
                ProbComp.eval (do
                  let x₂W := F.trapdoorSecondWord d (F.encode d (x₁ • F.generator d)) r.val s.val
                  let out ← (adversary ⟨n, d, F.encode d (x₁ • F.generator d), x₂W,
                    F.encode d (y • F.generator d)⟩).run
                    fun req => pure (F.trapdoorFunctionOracle d r.val s.val req.2)
                  return decide ((twinDHResponseDecoder.decode out).first =
                    F.encode d ((x₁ * y) • F.generator d)))) +
      (Q : ℝ≥0) / (F.order d : ℝ≥0) := by
  classical
  let _ : Fintype (F.Carrier d) := F.carrierFintype d
  let g := F.generator d
  let dist (x₁ y : ZMod (F.order d)) (X₁ X₂ : F.Carrier d) :
      ProbOracleComp (fun _ : TwinDH.TwinQuery (F.Carrier d) => Bool) Bool := do
    let out ← F.liftToTypedTwinOracle d
      (adversary ⟨n, d, F.encode d X₁, F.encode d X₂, F.encode d (y • g)⟩)
    return decide ((twinDHResponseDecoder.decode out).first = F.encode d ((x₁ * y) • g))
  have hstep1 :
      Game.succProbability (F.strongTwinDHWordExperiment n d adversary) ≤
      Game.succProbability
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₁ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₂ =>
              ProbComp.eval ((dist x₁ y (x₁ • g) (x₂ • g)).run fun qry =>
                pure (TwinDH.realTwinDHOracle (F.order d) g (x₁ • g) (x₂ • g) qry))) := by
    refine Game.succProbability_mono ?_
    simp only [strongTwinDHWordExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    refine PMF.bind_apply_mono_on_support _ _ fun x₁ _ => ?_
    let body (x₂ y : ZMod (F.order d)) : Game :=
      (ProbComp.eval ((adversary ⟨n, d, F.encode d (x₁ • g), F.encode d (x₂ • g),
        F.encode d (y • g)⟩).run
        fun req => pure (F.twinDHFunctionOracle d (x₁ • g) (x₂ • g) req.2))).bind
        fun guess => PMF.pure (decide (guess =
          encTwinDHResponse ⟨F.encode d ((x₁ * y) • g), F.encode d ((x₂ * y) • g)⟩))
    have hswap : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₂ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y => body x₂ y) =
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₂ => body x₂ y) := by
      pmf_swap
    change ((((PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₂ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y => body x₂ y) true)) ≤ _
    rw [hswap]
    refine PMF.bind_apply_mono_on_support _ _ fun y _ =>
      PMF.bind_apply_mono_on_support _ _ fun x₂ _ => ?_
    simp only [dist, ProbOracleComp.run_bind, ProbOracleComp.run_pure, ProbComp.eval_bind,
      ProbComp.eval_pure]
    rw [eval_run_liftToTypedTwinOracle_real]
    refine PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
    by_cases heq : out =
        encTwinDHResponse ⟨F.encode d ((x₁ * y) • g), F.encode d ((x₂ * y) • g)⟩
    · rw [heq, twinDHResponseDecoder.decode_enc]
      simp only [decide_true, PMF.pure_apply, ↓reduceIte, le_refl]
    · have hne : out ≠ encTwinDHResponse
          ⟨F.encode d ((x₁ * y) • F.generator d), F.encode d ((x₂ * y) • F.generator d)⟩ := heq
      rw [decide_eq_false hne]
      simp
  have hstep2 (x₁ y : ZMod (F.order d)) :
      Game.advantage
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₂ =>
          ProbComp.eval ((dist x₁ y (x₁ • g) (x₂ • g)).run fun qry =>
            pure (TwinDH.realTwinDHOracle (F.order d) g (x₁ • g) (x₂ • g) qry)))
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun s =>
            ProbComp.eval ((dist x₁ y (x₁ • g)
              (TwinDH.trapdoorSecond g (x₁ • g) r s)).run fun qry =>
              pure (TwinDH.trapdoorTestBool r s qry))) ≤
        (Q : ℝ≥0) / (F.order d : ℝ≥0) := by
    refine TwinDH.advantage_adaptive_fullKey_le (F.card_carrierFintype d) (F.generator_ne_zero d)
      x₁ (dist x₁ y) fun X₂ => ?_
    obtain ⟨x₂, rfl⟩ := F.smul_generator_surjective d X₂
    exact (F.isQueryBounded_liftToTypedTwinOracle d (hQ x₁ x₂ y)).bind fun _ => .pure _ 0
  have havg :
      Game.advantage
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₁ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₂ =>
              ProbComp.eval ((dist x₁ y (x₁ • g) (x₂ • g)).run fun qry =>
                pure (TwinDH.realTwinDHOracle (F.order d) g (x₁ • g) (x₂ • g) qry)))
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₁ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun s =>
                ProbComp.eval ((dist x₁ y (x₁ • g)
                  (TwinDH.trapdoorSecond g (x₁ • g) r s)).run fun qry =>
                  pure (TwinDH.trapdoorTestBool r s qry))) ≤
        (Q : ℝ≥0) / (F.order d : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]
    peel_binds x₁ y
    exact NNReal.coe_le_coe.mpr (hstep2 x₁ y)
  have hreal_eq :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₁ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun s =>
              ProbComp.eval ((dist x₁ y (x₁ • g)
                (TwinDH.trapdoorSecond g (x₁ • g) r s)).run fun qry =>
                pure (TwinDH.trapdoorTestBool r s qry))) =
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₁ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun s =>
              ProbComp.eval (do
                let x₂W := F.trapdoorSecondWord d (F.encode d (x₁ • g)) r.val s.val
                let out ← (adversary ⟨n, d, F.encode d (x₁ • g), x₂W,
                  F.encode d (y • g)⟩).run
                  fun req => pure (F.trapdoorFunctionOracle d r.val s.val req.2)
                return decide ((twinDHResponseDecoder.decode out).first =
                  F.encode d ((x₁ * y) • g)))) := by
    refine congrArg (PMF.bind _) (funext fun x₁ =>
      congrArg (PMF.bind _) (funext fun y =>
        congrArg (PMF.bind _) (funext fun r =>
          congrArg (PMF.bind _) (funext fun s => ?_))))
    simp only [dist, ProbOracleComp.run_bind, ProbOracleComp.run_pure, ProbComp.eval_bind]
    conv_lhs =>
      rw [← ZMod.natCast_zmod_val r, ← ZMod.natCast_zmod_val s,
        ← F.trapdoorSecondWord_encode d (x₁ • g) r.val s.val,
        eval_run_liftToTypedTwinOracle_trapdoor]
  rw [hreal_eq] at havg
  exact hstep1.trans (Game.succProbability_le_add_of_advantage_le havg)

/-- **Fixed-group concrete `Q`-query Strong Twin-DH → CDH reduction bound**: for any fixed
`(n, d)` and any word-level Strong Twin-DH adversary making at most `Q` oracle queries on valid
challenges, the fixed-group Strong Twin-DH success probability is at most the CDH success
probability of `F.strongTwinDHToCDHWord adversary` at `d` plus `Q / F.order d + 2 / 2 ^ n`. -/
theorem succProbability_strongTwinDHWordExp_le (n : ℕ) (d : F.Desc)
    (adversary : F.StrongTwinDHAdversary) {Q : ℕ}
    (hQ : ∀ x₁ x₂ y : ZMod (F.order d),
      (adversary ⟨n, d, F.encode d (x₁ • F.generator d), F.encode d (x₂ • F.generator d),
        F.encode d (y • F.generator d)⟩).IsQueryBounded Q) :
    Game.succProbability (F.strongTwinDHWordExperiment n d adversary) ≤
      Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
        (F.strongTwinDHToCDHWord adversary) n) +
      (Q : ℝ≥0) / (F.order d : ℝ≥0) + 2 / 2 ^ n := by
  let g := F.generator d
  let trapGame (x₁ y r s : ZMod (F.order d)) : Game :=
    ProbComp.eval (do
      let x₂W := F.trapdoorSecondWord d (F.encode d (x₁ • g)) r.val s.val
      let out ← (adversary ⟨n, d, F.encode d (x₁ • g), x₂W, F.encode d (y • g)⟩).run
        fun req => pure (F.trapdoorFunctionOracle d r.val s.val req.2)
      return decide ((twinDHResponseDecoder.decode out).first = F.encode d ((x₁ * y) • g)))
  have hcdh_eq :
      F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
        (F.strongTwinDHToCDHWord adversary) n =
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₁ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
          (ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)).bind fun r =>
            (ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)).bind fun s =>
              ProbComp.eval (do
                let x₂W := F.trapdoorSecondWord d (F.encode d (x₁ • g)) r s
                let out ← (adversary ⟨n, d, F.encode d (x₁ • g), x₂W, F.encode d (y • g)⟩).run
                  fun req => pure (F.trapdoorFunctionOracle d r s req.2)
                return decide ((twinDHResponseDecoder.decode out).first =
                  F.encode d ((x₁ * y) • g)))) := by
    simp only [PrimeOrderGroupFamily.cdhWordGame, Game.withSetup_pure, strongTwinDHToCDHWord,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind, bind_assoc]
    rfl
  have htrap_cast (x₁ y : ZMod (F.order d)) {r s : ℕ}
      (hr : r ∈ (ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)).support)
      (hs : s ∈ (ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)).support) :
      trapGame x₁ y (r : ZMod (F.order d)) (s : ZMod (F.order d)) =
        ProbComp.eval (do
          let x₂W := F.trapdoorSecondWord d (F.encode d (x₁ • g)) r s
          let out ← (adversary ⟨n, d, F.encode d (x₁ • g), x₂W, F.encode d (y • g)⟩).run
            fun req => pure (F.trapdoorFunctionOracle d r s req.2)
          return decide ((twinDHResponseDecoder.decode out).first =
            F.encode d ((x₁ * y) • g))) := by
    have hr_val : ((r : ZMod (F.order d))).val = r :=
      ZMod.val_cast_of_lt (F.toPrimeOrderGroupFamily.lt_order_of_mem_support_sampleExp hr)
    have hs_val : ((s : ZMod (F.order d))).val = s :=
      ZMod.val_cast_of_lt (F.toPrimeOrderGroupFamily.lt_order_of_mem_support_sampleExp hs)
    simp only [trapGame, hr_val, hs_val]
  have hsamp (x₁ y : ZMod (F.order d)) :
      Game.advantage
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun s => trapGame x₁ y r s)
        ((ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)).bind fun r =>
          (ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)).bind fun s =>
            ProbComp.eval (do
              let x₂W := F.trapdoorSecondWord d (F.encode d (x₁ • g)) r s
              let out ← (adversary ⟨n, d, F.encode d (x₁ • g), x₂W, F.encode d (y • g)⟩).run
                fun req => pure (F.trapdoorFunctionOracle d r s req.2)
              return decide ((twinDHResponseDecoder.decode out).first =
                F.encode d ((x₁ * y) • g)))) ≤ 2 / 2 ^ n := by
    have hcongr :
        ((ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)).bind fun r =>
          (ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)).bind fun s =>
            trapGame x₁ y (r : ZMod (F.order d)) (s : ZMod (F.order d))) =
        ((ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)).bind fun r =>
          (ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)).bind fun s =>
            ProbComp.eval (do
              let x₂W := F.trapdoorSecondWord d (F.encode d (x₁ • g)) r s
              let out ← (adversary ⟨n, d, F.encode d (x₁ • g), x₂W, F.encode d (y • g)⟩).run
                fun req => pure (F.trapdoorFunctionOracle d r s req.2)
              return decide ((twinDHResponseDecoder.decode out).first =
                F.encode d ((x₁ * y) • g)))) := by
      refine PMF.bind_congr_on_support _ _ _ fun r hr =>
        PMF.bind_congr_on_support _ _ _ fun s hs => htrap_cast x₁ y hr hs
    rw [← hcongr, Game.advantage_comm]
    exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d (trapGame x₁ y)
  have havg_samp :
      Game.advantage
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₁ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun s => trapGame x₁ y r s)
        (F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
          (F.strongTwinDHToCDHWord adversary) n) ≤ 2 / 2 ^ n := by
    rw [hcdh_eq, ← NNReal.coe_le_coe]
    peel_binds x₁ y
    exact NNReal.coe_le_coe.mpr (hsamp x₁ y)
  have hideal := F.succProbability_strongTwinDHWordExp_ideal_le n d adversary hQ
  have h2 := Game.succProbability_le_add_of_advantage_le havg_samp
  calc Game.succProbability (F.strongTwinDHWordExperiment n d adversary)
      ≤ _ := hideal
    _ ≤ (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
          (F.strongTwinDHToCDHWord adversary) n) + 2 / 2 ^ n) +
        (Q : ℝ≥0) / (F.order d : ℝ≥0) :=
      add_le_add h2 le_rfl
    _ = _ := by ring

/-- **Setup-averaged concrete `Q`-query Strong Twin-DH → Word-CDH bound**: when every supported
group at parameter `n` has order at least `m > 0` and `adversary` makes at most `Q` oracle queries
on valid challenges, `strongTwinDHWordGame` success is at most `cdhWordGame` success of
`F.strongTwinDHToCDHWord adversary` plus `Q / m + 2 / 2 ^ n`. -/
theorem succProbability_strongTwinDHWordGame_le (setup : ℕ → PMF F.Desc)
    (adversary : F.StrongTwinDHAdversary) {n m Q : ℕ}
    (hm0 : 0 < m) (hm : ∀ d ∈ (setup n).support, m ≤ F.order d)
    (hQ : ∀ d ∈ (setup n).support, ∀ x₁ x₂ y : ZMod (F.order d),
      (adversary ⟨n, d, F.encode d (x₁ • F.generator d), F.encode d (x₂ • F.generator d),
        F.encode d (y • F.generator d)⟩).IsQueryBounded Q) :
    Game.succProbability (F.strongTwinDHWordGame setup adversary n) ≤
      Game.succProbability
        (F.toPrimeOrderGroupFamily.cdhWordGame setup (F.strongTwinDHToCDHWord adversary) n) +
      (Q : ℝ≥0) / (m : ℝ≥0) + 2 / 2 ^ n := by
  have hpt : ∀ d ∈ (setup n).support,
      Game.succProbability (F.strongTwinDHWordExperiment n d adversary) ≤
        Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
          (F.strongTwinDHToCDHWord adversary) n) +
        (Q : ℝ≥0) / (m : ℝ≥0) + 2 / 2 ^ n := fun d hd => by
    have h1 := F.succProbability_strongTwinDHWordExp_le n d adversary (hQ d hd)
    have hdiv : (Q : ℝ≥0) / (F.order d : ℝ≥0) ≤ (Q : ℝ≥0) / (m : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]
      push_cast
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg Q)
        (by exact_mod_cast hm0) (by exact_mod_cast hm d hd)
    exact h1.trans (by gcongr)
  have hcdh_withSetup :
      F.toPrimeOrderGroupFamily.cdhWordGame setup (F.strongTwinDHToCDHWord adversary) n =
        (setup n).bind fun d =>
          F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
            (F.strongTwinDHToCDHWord adversary) n := by
    simp only [PrimeOrderGroupFamily.cdhWordGame, Game.withSetup, PMF.pure_bind]
  rw [← ENNReal.coe_le_coe]
  simp only [strongTwinDHWordGame, hcdh_withSetup, Game.succProbability, ENNReal.coe_add]
  rw [ENNReal.coe_toNNReal (PMF.apply_ne_top _ true),
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ true), add_assoc]
  refine Probability.PMF.bind_apply_le_add_const_on_support (setup n) true fun d hd => ?_
  have hd_le := ENNReal.coe_le_coe.mpr (hpt d hd)
  simp only [Game.succProbability, ENNReal.coe_add] at hd_le
  rw [ENNReal.coe_toNNReal (PMF.apply_ne_top _ true),
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ true), add_assoc] at hd_le
  exact hd_le

/-- **Setup-averaged concrete `Q`-query Strong Twin-DH → typed CDH bound** using
`F.strongTwinDHToTypedCDH adversary`. -/
theorem succProbability_strongTwinDHWordGame_le_cdhGame (setup : ℕ → PMF F.Desc)
    (adversary : F.StrongTwinDHAdversary) {n m Q : ℕ}
    (hm0 : 0 < m) (hm : ∀ d ∈ (setup n).support, m ≤ F.order d)
    (hQ : ∀ d ∈ (setup n).support, ∀ x₁ x₂ y : ZMod (F.order d),
      (adversary ⟨n, d, F.encode d (x₁ • F.generator d), F.encode d (x₂ • F.generator d),
        F.encode d (y • F.generator d)⟩).IsQueryBounded Q) :
    Game.succProbability (F.strongTwinDHWordGame setup adversary n) ≤
      Game.succProbability
        (F.toPrimeOrderGroupFamily.cdhGame setup (F.strongTwinDHToTypedCDH adversary) n) +
      (Q : ℝ≥0) / (m : ℝ≥0) + 2 / 2 ^ n := by
  have h1 := F.succProbability_strongTwinDHWordGame_le setup adversary hm0 hm hQ
  have h2 := F.succProbability_cdhWordGame_le_cdhGame setup (F.strongTwinDHToCDHWord adversary) n
  exact h1.trans (by gcongr; exact h2)

/-! ### Asymptotic Strong Twin-DH security from `WordCDH` and `CDH` -/

private theorem length_encStrongTwinDHInput_le (setup : ℕ → PMF F.Desc) {L : ℕ → ℕ}
    (hDesc : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ L n) :
    ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support, ∀ x₁ x₂ y : ZMod (F.order d),
      (encStrongTwinDHInput F.toPrimeOrderGroupFamily
        ⟨n, d, F.encode d (x₁ • F.generator d), F.encode d (x₂ • F.generator d),
          F.encode d (y • F.generator d)⟩).length ≤ c * (L n + n + 1) ^ k := by
  obtain ⟨ce, ke, hlen⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  have hpoly : PolynomiallyBounded (fun M =>
      2 * M + 2 * M + 4 * (ce * (M + 1) ^ ke) + 4 * (ce * (M + 1) ^ ke) +
        ce * (M + 1) ^ ke + 8) := by
    fun_prop
  obtain ⟨c, k, hck⟩ := polynomiallyBounded_iff_le.mp hpoly
  refine ⟨c, k, fun n d hd x₁ x₂ y => ?_⟩
  let M := L n + n
  have hdn : (F.encDesc d).length ≤ M := (hDesc n d hd).trans (Nat.le_add_right _ _)
  have he1 : (F.encode d (x₁ • F.generator d)).length ≤ ce * (M + 1) ^ ke :=
    (hlen d _).trans (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (Nat.add_le_add_right hdn 1) ke))
  have he2 : (F.encode d (x₂ • F.generator d)).length ≤ ce * (M + 1) ^ ke :=
    (hlen d _).trans (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (Nat.add_le_add_right hdn 1) ke))
  have he3 : (F.encode d (y • F.generator d)).length ≤ ce * (M + 1) ^ ke :=
    (hlen d _).trans (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (Nat.add_le_add_right hdn 1) ke))
  have htotal :
      (encStrongTwinDHInput F.toPrimeOrderGroupFamily
        ⟨n, d, F.encode d (x₁ • F.generator d), F.encode d (x₂ • F.generator d),
          F.encode d (y • F.generator d)⟩).length ≤
        2 * M + 2 * M + 4 * (ce * (M + 1) ^ ke) + 4 * (ce * (M + 1) ^ ke) +
          ce * (M + 1) ^ ke + 8 := by
    enc_len [encStrongTwinDHInput_apply]
  exact htotal.trans (hck M)

/-- **Asymptotic Strong Twin-DH hardness from `WordCDH`**: whenever `setup n` produces group
descriptions of polynomially bounded bit-length `≤ L n` and orders `≥ m n > 0` with `1 / m n`
negligible, `F.toPrimeOrderGroupFamily.WordCDH setup` implies `F.StrongTwinDH setup`. -/
theorem WordCDH.strongTwinDH {F : DecodablePrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc}
    (hWordCDH : F.toPrimeOrderGroupFamily.WordCDH setup)
    {L m : ℕ → ℕ} (hL : PolynomiallyBounded L)
    (hDesc : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ L n)
    (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    (hinv : Negligible fun n => (1 / m n : ℝ≥0)) :
    F.StrongTwinDH setup := by
  intro adversary hA
  obtain ⟨cQ, kQ, hqb⟩ := hA.query_bounds
  obtain ⟨cI, kI, hlen⟩ := F.length_encStrongTwinDHInput_le setup hDesc
  let Q (n : ℕ) : ℕ := cQ * (cI * (L n + n + 1) ^ kI + 1) ^ kQ
  have hQpoly : PolynomiallyBounded Q := by
    dsimp only [Q]
    fun_prop
  have hQ_bound (n : ℕ) (d : F.Desc) (hd : d ∈ (setup n).support)
      (x₁ x₂ y : ZMod (F.order d)) :
      (adversary ⟨n, d, F.encode d (x₁ • F.generator d), F.encode d (x₂ • F.generator d),
        F.encode d (y • F.generator d)⟩).IsQueryBounded (Q n) :=
    (hqb _).1.mono (Nat.mul_le_mul_left cQ
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hlen n d hd x₁ x₂ y) 1) kQ))
  have hcdh : Negligible fun n => Game.succProbability
      (F.toPrimeOrderGroupFamily.cdhWordGame setup (F.strongTwinDHToCDHWord adversary) n) :=
    hWordCDH _ (F.isPPTOn_strongTwinDHToCDHWord hA)
  have htrap : Negligible fun n => (Q n : ℝ≥0) / (m n : ℝ≥0) := by
    simpa only [div_eq_mul_inv, one_mul] using hinv.polynomiallyBounded_mul hQpoly
  negligible using fun n =>
    F.succProbability_strongTwinDHWordGame_le setup adversary (hm0 n) (hm n) (hQ_bound n)

/-- **Asymptotic Strong Twin-DH hardness from `CDH`**: for any `DecodablePrimeOrderGroupFamily`,
`F.toPrimeOrderGroupFamily.CDH setup` implies `F.StrongTwinDH setup` under polynomially bounded
group descriptions and superpolynomial minimum group order `m n`. -/
theorem CDH.strongTwinDH {F : DecodablePrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc}
    (hCDH : F.toPrimeOrderGroupFamily.CDH setup)
    {L m : ℕ → ℕ} (hL : PolynomiallyBounded L)
    (hDesc : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ L n)
    (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    (hinv : Negligible fun n => (1 / m n : ℝ≥0)) :
    F.StrongTwinDH setup :=
  WordCDH.strongTwinDH ((F.cdh_iff_encoded setup).mp hCDH) hL hDesc hm0 hm hinv

/-! ### Zero-query guessing bound and refutation helper -/

/-- Deterministic `0`-query Strong Twin-DH adversary guessing `(0, 0) = (encode 0, encode 0)`. -/
def strongTwinDHZeroGuesser : F.StrongTwinDHAdversary := fun x =>
  pure (encTwinDHResponse
    ⟨F.encode x.groupParameters 0, F.encode x.groupParameters 0⟩)

/-- `F.strongTwinDHZeroGuesser` is uniform strict oracle-PPT. -/
theorem isOraclePPTOn_strongTwinDHZeroGuesser :
    IsOraclePPTOn (encStrongTwinDHInput F.toPrimeOrderGroupFamily) encBits
      F.strongTwinDHZeroGuesser := by
  have _ := F.toPrimeOrderGroupFamily.computableInPolyTime_encode_zero
    (enc := encStrongTwinDHInput F.toPrimeOrderGroupFamily)
    (d := fun x => x.groupParameters) (by fun_prop)
  have hdet : ComputableInPolyTime
      (fun x : StrongTwinDHInput F.toPrimeOrderGroupFamily =>
        encTwinDHResponse ⟨F.encode x.groupParameters 0, F.encode x.groupParameters 0⟩)
      (encStrongTwinDHInput F.toPrimeOrderGroupFamily) encBits := by
    polytime
  exact hdet.isPPTOn.isOraclePPTOn

/-- `F.strongTwinDHZeroGuesser` makes `0` oracle queries on every input. -/
theorem isQueryBounded_strongTwinDHZeroGuesser
    (x : StrongTwinDHInput F.toPrimeOrderGroupFamily) :
    (F.strongTwinDHZeroGuesser x).IsQueryBounded 0 :=
  .pure _ 0

/-- Exact acceptance probability of `F.strongTwinDHZeroGuesser` in `strongTwinDHWordExperiment`:
`(q ^ 2 + q - 1) / q ^ 3` where `q = F.order d` (winning iff `y = 0` or `x₁ = x₂ = 0`). -/
theorem succProbability_strongTwinDHWordExp_zeroGuesser (n : ℕ) (d : F.Desc) :
    Game.succProbability (F.strongTwinDHWordExperiment n d F.strongTwinDHZeroGuesser) =
      (((F.order d : ℝ≥0) ^ 2 + F.order d - 1) / (F.order d : ℝ≥0) ^ 3) := by
  classical
  let q := F.order d
  have hq : 1 ≤ q := (F.prime_order d).one_le
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  have hzero_enc : F.encode d (0 : F.Carrier d) = F.encode d ((0 : ZMod q) • F.generator d) := by
    rw [zero_smul]
  have hinner (y : ZMod q) :
      ((PMF.uniformOfFintype (ZMod q)).bind fun x₁ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun x₂ =>
          PMF.pure (decide (F.encode d 0 = F.encode d ((x₁ * y) • F.generator d) ∧
            F.encode d 0 = F.encode d ((x₂ * y) • F.generator d)))) true =
        if y = 0 then (1 : ℝ≥0∞) else ((q : ℝ≥0∞) ^ 2)⁻¹ := by
    simp only [hzero_enc, (F.encode_injective d).eq_iff,
      (F.toPrimeOrderGroupFamily.smul_generator_injective d).eq_iff]
    by_cases hy : y = 0
    · simp [hy, PMF.bind_const]
    · simp only [hy, ↓reduceIte, zero_eq_mul, or_false]
      rw [PMF.bind_apply, tsum_fintype,
        Finset.sum_eq_single (0 : ZMod q)
          (fun x₁ _ hx₁ => by simp [PMF.pure_apply, hx₁])
          (fun h => (h (Finset.mem_univ _)).elim)]
      rw [PMF.bind_apply, tsum_fintype,
        Finset.sum_eq_single (0 : ZMod q)
          (fun x₂ _ hx₂ => by simp [PMF.pure_apply, hx₂])
          (fun h => (h (Finset.mem_univ _)).elim)]
      simp [PMF.uniformOfFintype_apply, hcard, PMF.pure_apply, ENNReal.mul_inv, pow_two]
  have hsum :
      (F.strongTwinDHWordExperiment n d F.strongTwinDHZeroGuesser) true =
        (q : ℝ≥0∞)⁻¹ * (1 + ((q - 1 : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) ^ 2)⁻¹) := by
    have hcomm :
        (F.strongTwinDHWordExperiment n d F.strongTwinDHZeroGuesser) true =
          ((PMF.uniformOfFintype (ZMod q)).bind fun y =>
            (PMF.uniformOfFintype (ZMod q)).bind fun x₁ =>
              (PMF.uniformOfFintype (ZMod q)).bind fun x₂ =>
                PMF.pure (decide (F.encode d 0 = F.encode d ((x₁ * y) • F.generator d) ∧
                  F.encode d 0 = F.encode d ((x₂ * y) • F.generator d)))) true := by
      simp only [strongTwinDHWordExperiment, strongTwinDHZeroGuesser, ProbOracleComp.run_pure,
        ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind,
        encTwinDHResponse.injective.eq_iff, TwinDHResponse.mk.injEq]
      congr 1
      pmf_swap
    rw [hcomm, PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, hcard, hinner, ← Finset.mul_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)), ↓reduceIte]
    have hrest : ∀ y ∈ Finset.univ.erase (0 : ZMod q),
        (if y = 0 then (1 : ℝ≥0∞) else ((q : ℝ≥0∞) ^ 2)⁻¹) = ((q : ℝ≥0∞) ^ 2)⁻¹ :=
      fun _ hy => ite_eq_right_iff.mpr fun h0 => ((Finset.mem_erase.mp hy).left h0).elim
    rw [Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard, nsmul_eq_mul]
    ring
  apply NNReal.eq
  dsimp only [q] at hsum ⊢
  rw [Game.coe_succProbability, hsum]
  ennreal_to_real
  rw [Nat.cast_sub hq, Nat.cast_one]
  rw [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_sub (show (1 : ℝ≥0) ≤
      (F.order d : ℝ≥0) ^ 2 + F.order d by
    have : 1 ≤ F.order d ^ 2 + F.order d := by nlinarith
    exact_mod_cast this)]
  push_cast
  have hqr : (F.order d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
  field_simp
  ring

/-- When every group in `(setup n).support` has order at most `M`, `F.strongTwinDHZeroGuesser`
wins `F.strongTwinDHWordGame setup` with probability at least `(M : ℝ≥0)⁻¹`. -/
theorem inv_le_succProbability_strongTwinDHWordGame_zeroGuesser (setup : ℕ → PMF F.Desc)
    {n M : ℕ} (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ ≤
      Game.succProbability (F.strongTwinDHWordGame setup F.strongTwinDHZeroGuesser n) := by
  classical
  refine Game.le_succProbability_iff_le_apply_true.mpr (ENNReal.coe_inv_le.trans ?_)
  simp only [strongTwinDHWordGame]
  refine Probability.PMF.le_bind_apply_on_support _ fun d hd => ?_
  simp only [strongTwinDHWordExperiment, strongTwinDHZeroGuesser, ProbOracleComp.run_pure,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind,
    encTwinDHResponse.injective.eq_iff, TwinDHResponse.mk.injEq]
  have hy0 : (F.order d : ℝ≥0∞)⁻¹ ≤
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₁ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₂ =>
            PMF.pure (decide (F.encode d 0 = F.encode d ((x₁ * y) • F.generator d) ∧
              F.encode d 0 = F.encode d ((x₂ * y) • F.generator d)))) true := by
    rw [PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (0 : ZMod (F.order d)))
    simp [PMF.uniformOfFintype_apply, ZMod.card, PMF.bind_const]
  suffices hswap :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₁ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₂ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
            PMF.pure (decide (F.encode d 0 = F.encode d ((x₁ * y) • F.generator d) ∧
              F.encode d 0 = F.encode d ((x₂ * y) • F.generator d)))) =
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₁ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₂ =>
            PMF.pure (decide (F.encode d 0 = F.encode d ((x₁ * y) • F.generator d) ∧
              F.encode d 0 = F.encode d ((x₂ * y) • F.generator d)))) by
    rw [hswap]
    exact (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hM d hd))).trans hy0
  pmf_swap

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
