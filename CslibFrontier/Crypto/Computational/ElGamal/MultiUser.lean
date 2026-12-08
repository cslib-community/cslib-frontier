/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH.Concrete
public import CslibFrontier.Crypto.Computational.ElGamal.Decodable
public import CslibFrontier.Crypto.Computational.ElGamal.ProbComp
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Crypto.Game.Repeat
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime

/-!
# Tight Multi-User, Multi-Challenge ElGamal IND-CPA Security

Original Lean formalization of multi-user, multi-challenge IND-CPA security for multiplicative
group-element ElGamal over any `DecodablePrimeOrderGroupFamily`, building on the Multi-DDH (I)
random self-reduction of [BonehShoup2023] (Section 10.11, Exercises 10.8, 10.9, and 10.11,
pp. 425–426) and the single-user group-element ElGamal formulation of `ElGamal.Decodable`
([BonehShoup2023], Section 11.5, Exercise 11.5(a), p. 459), motivated by the tight multi-user
DDH paradigm of [BellareBoldyrevaMicali2000] (no numbered theorem locator is claimed from
[BellareBoldyrevaMicali2000], whose proceedings PDF was not inspected locally).

Both formulations achieve **factor-`1`** tight reductions to `MultiDDH` and single-instance `DDH`
(factor `2` on left-vs-right two-world `Game.advantage`, factor `1` on random-bit
`Game.guessingAdvantage`, with zero `users n * challenges n` hybrid-argument loss):

1. **Batch multi-user, multi-challenge IND-CPA (`MultiUserBatchAdversary`):** a two-stage closed
   adversary `(choose, guess)` receives `users n` independent public keys, outputs up to
   `challenges n` challenge triples `(userIdx, m₀, m₁)` validated on the fly via `F.isElem`, and
   distinguishes all resulting left/right ciphertexts. We prove unconditional advantage bounds to
   `MultiDDH` and `DDH` (`advantage_multiUserBatchGame_le_multiDDH`,
   `advantage_multiUserBatchGame_le_ddh`, `guessingAdvantage_multiUserBatchGuessGame_le_ddh`),
   bridge via `F.sampleExp` and `F.elGamalEncryptProb` with additive loss
   `(users n + challenges n) / 2 ^ n` per world (`advantage_multiUserBatchProbGame_le_ddh`), and
   obtain uniform strict-PPT asymptotic security (`DDH.multiUserBatchProb_indcpa`).
2. **Adaptive LR-oracle multi-user, multi-challenge IND-CPA (`WordOracleComp Unit Bool`):** an
   oracle adversary receives `(d, pks)` and adaptively queries a left-or-right encryption oracle on
   encoded `MultiUserChallengeQuery` requests (either capped at `challenges n` queries or uncapped
   with the query cap derived from `IsOraclePPT`). We prove an exact lazy-vs-eager equivalence with
   `multiDDHRealGame` and zero left/right advantage under `multiDDHRandomGame`, bridge to the
   executable `ProbComp` oracle using `F.sampleExp` and `F.elGamalEncryptProb` with additive loss
   `(users n + challenges n) / 2 ^ n` per world, and obtain uniform `IsOraclePPT` asymptotic
   security (`DDH.multiUserAdaptiveProb_indcpa` and `DDH.multiUserAdaptiveUncappedProb_indcpa`).

## Scope and modeling differences

* Messages are encoded group elements (`F.Carrier d`), validated by `F.isElem` (matching
  `ElGamal.Decodable`), rather than arbitrary bit-strings via Hashed ElGamal.
* Executable `ProbComp` endpoints (`multiUserBatchProbGame`, `multiUserAdaptiveProbGame`,
  `multiUserAdaptiveUncappedProbGame`) sample user keys with `F.sampleExp` and encrypt with
  `F.elGamalEncryptProb` for a deterministic group-description schedule `d : ℕ → F.Desc`,
  incurring explicit `(users n + challenges n) / 2 ^ n` sampling error per world.
* The ideal-sampling theorems (`*_ideal`) draw exponents exactly uniformly from
  `PMF.uniformOfFintype (ZMod (F.order d))` for an arbitrary setup distribution `setup`.
* The `*_indistinguishableWithin_of_reduction*` lemmas are conditional step helpers carrying caller
  hypotheses mapping adversary resource predicates across the explicit reductions (`#5293`); any
  computational instantiation of those `Within` predicates must bound encoded machine description
  size (`#5285`).

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.MultiUserPKInput`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.MultiUserChallengeQuery`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.MultiUserChoiceOut`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.MultiUserGuessInput`: typed adversary interface
  records with named `enc_structure` encodings.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.MultiUserBatchAdversary`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserBatchProbGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.batchToMultiDDH`: batch adversary interface,
  executable `ProbComp` batch IND-CPA game, and `MultiDDH` reduction.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserAdaptiveProbGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserAdaptiveUncappedProbGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.adaptiveToMultiDDH`: executable `ProbComp` capped
  and uncapped adaptive LR-oracle IND-CPA games and `MultiDDH` reduction.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserBatchGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserBatchGuessGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserAdaptiveGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserAdaptiveGuessGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserAdaptiveUncappedGame`: ideal-sampling
  intermediate games using `PMF.uniformOfFintype`.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.multiUserBatchProb_indcpa`: uniform strict-PPT
  IND-CPA security of executable `multiUserBatchProbGame` under `DDH`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.multiUserAdaptiveProb_indcpa`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.multiUserAdaptiveUncappedProb_indcpa`: uniform
  `IsOraclePPT` IND-CPA security of executable capped and uncapped adaptive multi-user ElGamal
  under `DDH`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_multiUserBatchProbGame_le_ddh`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_multiUserAdaptiveProbGame_le_ddh`:
  unconditional tight concrete advantage bounds from the executable `ProbComp` batch and adaptive
  games to single-instance `DDH`.

## Ideal-sampling and conditional reduction steps

The following lemmas either operate on exact-uniform `PMF.uniformOfFintype` intermediate games
(`*_ideal`, intermediate steps toward the `ProbComp` theorems above, not executable-scheme
endpoints) or transfer arbitrary `Game.IndistinguishableWithin` predicates across caller-supplied
reduction-mapping hypotheses (`*_of_reduction*`, `#5293`, `#5285`):

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.multiUserBatch_indcpa_ideal`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.multiUserAdaptive_indcpa_ideal`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.multiUserAdaptiveUncapped_indcpa_ideal`:
  ideal-sampling asymptotic steps for arbitrary `setup : ℕ → PMF F.Desc`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_multiUserBatchGame_le_ddh`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.guessingAdvantage_multiUserBatchGuessGame_le_ddh`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_multiUserAdaptiveGame_le_ddh`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.guessingAdvantage_multiUserAdaptiveGuessGame_le_ddh`:
  unconditional tight concrete reduction inequalities for the ideal-sampling games.
* `DecodablePrimeOrderGroupFamily.DDH.multiUserBatch_indistinguishableWithin_of_reduction_ideal`,
  `DecodablePrimeOrderGroupFamily.DDH.multiUserBatchProb_indistinguishableWithin_of_reduction`,
  `DecodablePrimeOrderGroupFamily.DDH.multiUserAdaptive_indistinguishableWithin_of_reduction_ideal`,
  `DecodablePrimeOrderGroupFamily.DDH.multiUserAdaptiveProb_indistinguishableWithin_of_reduction`:
  conditional `Game.IndistinguishableWithin` reduction transfer steps.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.11, Exercises 10.8, 10.9, and 10.11 (pp. 425–426);
  Section 11.5, Exercise 11.5(a) (p. 459).
* [M. Bellare, A. Boldyreva, S. Micali, *Public-Key Encryption in a Multi-User Setting: Security
  Proofs and Improvements*, EUROCRYPT 2000][BellareBoldyrevaMicali2000], background motivation for
  tight multi-user ElGamal IND-CPA security under DDH.
-/

public section

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Game PrimeOrderGroupFamily
open scoped ENNReal NNReal

section Encodings

/-- First-stage input to a batch multi-user ElGamal adversary: unary security parameter, public
group description `d`, and `users n` public keys `List (F.Carrier d)`. -/
structure MultiUserPKInput (F : PrimeOrderGroupFamily) where
  /-- The unary security parameter. -/
  secParam : ℕ
  /-- The group parameters. -/
  groupParameters : F.Desc
  /-- Public keys of all users. -/
  publicKeys : List (F.Carrier groupParameters)

/-- Named encoding of `MultiUserPKInput`. -/
enc_structure encMultiUserPKInput (F : PrimeOrderGroupFamily) :
    MultiUserPKInput F where
  secParam : encUnary,
  groupParameters : F.encDesc,
  publicKeys : (encList ⟨F.encode groupParameters, F.encode_injective groupParameters⟩) using
    ((encList ⟨F.encode groupParameters, F.encode_injective groupParameters⟩).injective)

/-- A single left/right multi-user encryption challenge query `(userIdx, leftMsg, rightMsg)`. -/
structure MultiUserChallengeQuery where
  /-- Target user index `i < users n` in binary. -/
  userIdx : ℕ
  /-- Left challenge message word. -/
  leftMsg : List Bool
  /-- Right challenge message word. -/
  rightMsg : List Bool

/-- Named encoding of `MultiUserChallengeQuery`. -/
enc_structure encMultiUserChallengeQuery : MultiUserChallengeQuery where
  userIdx : encNat,
  leftMsg : encBits,
  rightMsg : encBits

/-- Output of the batch adversary's choice phase: challenge queries and private state word. -/
structure MultiUserChoiceOut where
  /-- List of left/right challenge queries. -/
  queries : List MultiUserChallengeQuery
  /-- Opaque state forwarded to `guess`. -/
  advState : List Bool

/-- Named encoding of `MultiUserChoiceOut`. -/
enc_structure encMultiUserChoiceOut : MultiUserChoiceOut where
  queries : (encList encMultiUserChallengeQuery),
  advState : encBits

/-- Second-stage input to a batch multi-user ElGamal adversary: unary security parameter, saved
state, and encoded challenge ciphertexts. -/
structure MultiUserGuessInput where
  /-- The unary security parameter. -/
  secParam : ℕ
  /-- State saved from the choice phase. -/
  advState : List Bool
  /-- List of encoded challenge ciphertexts. -/
  ciphertexts : List (List Bool)

/-- Named encoding of `MultiUserGuessInput`. -/
enc_structure encMultiUserGuessInput : MultiUserGuessInput where
  secParam : encUnary,
  advState : encBits,
  ciphertexts : (encList encBits)

/-- Canonical polynomial-time decoder for `encMultiUserChallengeQuery` requests. -/
@[expose] def decodeQueryWord (w : List Bool) : Option MultiUserChallengeQuery :=
  let u := undelimit w
  let rest := dropDelimited w
  let m0 := undelimit rest
  let m1 := dropDelimited rest
  let q : MultiUserChallengeQuery := ⟨ofBits u, m0, m1⟩
  if encMultiUserChallengeQuery q == w then some q else none

theorem decodeQueryWord_encode (q : MultiUserChallengeQuery) :
    decodeQueryWord (encMultiUserChallengeQuery q) = some q := by
  simp [decodeQueryWord, encMultiUserChallengeQuery_apply]

@[fun_prop] theorem computableInPolyTime_decodeQueryWord :
    ComputableInPolyTime decodeQueryWord encBits (encSilentOption encMultiUserChallengeQuery) := by
  unfold decodeQueryWord
  have hb : ComputableInPolyTime (fun w : List Bool => ofBits (undelimit w)) encBits encNat :=
    ComputableInPolyTime.bitsToNat.comp' ComputableInPolyTime.undelimit
  have hq : ComputableInPolyTime
      (fun w : List Bool => (ofBits (undelimit w),
        (undelimit (dropDelimited w), dropDelimited (dropDelimited w))))
      encBits (encProd encNat (encProd encBits encBits)) := by fun_prop
  have h2 : ComputableInPolyTime
      (fun w : List Bool =>
        MultiUserChallengeQuery.mk (ofBits (undelimit w))
          (undelimit (dropDelimited w)) (dropDelimited (dropDelimited w)))
      encBits encMultiUserChallengeQuery :=
    hq.of_enc_eq fun w => by simp [encMultiUserChallengeQuery_apply]
  have hraw : ComputableInPolyTime
      (fun w : List Bool => encMultiUserChallengeQuery
        ⟨ofBits (undelimit w), undelimit (dropDelimited w), dropDelimited (dropDelimited w)⟩)
      encBits encBits :=
    h2.of_enc_eq fun _ => rfl
  have hcond := ComputableInPolyTime.beq hraw ComputableInPolyTime.id'
  have hite := hcond.ite'
    (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) hraw)
    (ComputableInPolyTime.const [])
  refine hite.of_enc_eq fun w => ?_
  dsimp only
  split_ifs with h
  · simp [encSilentOption_some, encBits_apply]
  · simp [encSilentOption_none, encBits_apply]

end Encodings

section SharedHelpers

private theorem encCarrierList_eq_map (F : PrimeOrderGroupFamily) (d : F.Desc)
    (l : List (F.Carrier d)) :
    encList ⟨F.encode d, F.encode_injective d⟩ l = encList encBits (l.map (F.encode d)) := by
  simp [encList, List.flatMap_map, Function.comp_def]

private theorem elemGuard_eq_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (m : List Bool) (hm : F.isElem (d, m) = true) :
    ∃ x : ZMod (F.order d), m = F.encode d (x • F.generator d) := by
  obtain ⟨y, _, hy⟩ := F.exists_decode_eq_some_of_isElem hm
  obtain ⟨x, rfl⟩ := F.smul_generator_surjective d y
  exact ⟨x, hy.symm⟩

private theorem add_encode_smul (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (w : F.Carrier d) (x : ZMod (F.order d)) :
    F.add (d, F.encode d w, F.encode d (x • F.generator d)) =
      F.encode d (w + x • F.generator d) :=
  F.add_encode d w (x • F.generator d)

private theorem guessingAdvantage_uniform_bool_eq (g : Bool → Game) :
    Game.guessingAdvantage
      (do let b ← PMF.uniformOfFintype Bool; let r ← g b; PMF.pure (b == r)) =
      (1 / 2 : ℝ≥0) * Game.advantage (g false) (g true) := by
  have h := Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq g
  have heq : (do let b ← PMF.uniformOfFintype Bool; let r ← g b; PMF.pure (b == r)) =
      ((PMF.uniformOfFintype Bool).bind fun bit => (g bit).map (fun guess => guess == bit)) := by
    simp only [PMF.monad_bind_eq_bind, PMF.map, Bool.beq_comm, Function.comp_def]
  rw [heq, h]
  ring

private theorem piFin_prod_uniformOfFintype (G : Type*) [Fintype G] [Nonempty G] (u q : ℕ) :
    (PMF.iid (PMF.iid (PMF.uniformOfFintype G) q) u).map
        (fun f (p : Fin u × Fin q) => f p.1 p.2) =
      PMF.uniformOfFintype (Fin u × Fin q → G) := by
  have hiid : ∀ k, PMF.iid (PMF.uniformOfFintype G) k = PMF.uniformOfFintype (Fin k → G) :=
    PMF.iid_uniformOfFintype
  rw [hiid q]
  simp_rw [PMF.iid_eq_pi, PMF.pi_uniformOfFintype]
  exact PMF.uniformOfFintype_map_equiv (Equiv.curry (Fin u) (Fin q) G).symm

end SharedHelpers

section BatchDefinitions

variable (F : DecodablePrimeOrderGroupFamily)

/-- Two-stage closed adversary in the batch multi-user, multi-challenge ElGamal IND-CPA game:
`choose` sees `users n` public keys and outputs challenge triples `(userIdx, m₀, m₁)` plus saved
state `advState`; `guess` sees `advState` and all resulting ciphertexts and outputs a bit. -/
structure MultiUserBatchAdversary (F : PrimeOrderGroupFamily) where
  /-- First stage producing challenge queries and saved state. -/
  choose : ℕ → (d : F.Desc) → List (F.Carrier d) → ProbComp MultiUserChoiceOut
  /-- Second stage distinguishing the challenge ciphertexts. -/
  guess : ℕ → List Bool → List (List Bool) → ProbComp Bool

/-- Uniform strict-PPT predicate on a `MultiUserBatchAdversary`. -/
@[expose] def MultiUserBatchAdversary.IsPPT {F : PrimeOrderGroupFamily}
    (A : MultiUserBatchAdversary F) : Prop :=
  IsPPTOn (encMultiUserPKInput F) encMultiUserChoiceOut
      (fun x => A.choose x.secParam x.groupParameters x.publicKeys) ∧
    IsPPTOn encMultiUserGuessInput encBool
      (fun x => A.guess x.secParam x.advState x.ciphertexts)

/-- On-the-fly admissibility check for batch multi-user queries: at most `q` queries, each
targeting user `i < u` with valid group-element messages checked by `F.isElem`. -/
@[expose] def batchQueriesValid (u q : ℕ) (d : F.Desc)
    (queries : List MultiUserChallengeQuery) : Bool :=
  decide (queries.length ≤ q) &&
    queries.all fun qry =>
      decide (qry.userIdx < u) && F.isElem (d, qry.leftMsg) && F.isElem (d, qry.rightMsg)

@[fun_prop] theorem computableInPolyTime_batchQueriesValid {α : Type} {enc : α ↪ List Bool}
    {u q : α → ℕ} {d : α → F.Desc} {queries : α → List MultiUserChallengeQuery}
    (hu : ComputableInPolyTime u enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hqueries : ComputableInPolyTime queries enc (encList encMultiUserChallengeQuery)) :
    ComputableInPolyTime (fun x => F.batchQueriesValid (u x) (q x) (d x) (queries x))
      enc encBool := by
  unfold batchQueriesValid
  have hlen : ComputableInPolyTime (fun x => decide ((queries x).length ≤ q x)) enc encBool :=
    ComputableInPolyTime.unary_le'
      ((ComputableInPolyTime.length encMultiUserChallengeQuery).comp hqueries) hq
  have hu_bin : ComputableInPolyTime (fun x => (u x, d x)) enc (encProd encUnary F.encDesc) :=
    hu.prod hd
  have htest : ComputableInPolyTime
      (fun pair : (ℕ × F.Desc) × MultiUserChallengeQuery =>
        decide (pair.2.userIdx < pair.1.1) &&
          F.isElem (pair.1.2, pair.2.leftMsg) &&
          F.isElem (pair.1.2, pair.2.rightMsg))
      (encProd (encProd encUnary F.encDesc) encMultiUserChallengeQuery) encBool := by
    have hidx : ComputableInPolyTime
        (fun p : (ℕ × F.Desc) × MultiUserChallengeQuery => p.2.userIdx)
        (encProd (encProd encUnary F.encDesc) encMultiUserChallengeQuery) encNat := by fun_prop
    have hu_n : ComputableInPolyTime
        (fun p : (ℕ × F.Desc) × MultiUserChallengeQuery => p.1.1)
        (encProd (encProd encUnary F.encDesc) encMultiUserChallengeQuery) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hlt := ComputableInPolyTime.binary_lt' hidx hu_n
    have he1 : ComputableInPolyTime
        (fun p : (ℕ × F.Desc) × MultiUserChallengeQuery => F.isElem (p.1.2, p.2.leftMsg))
        (encProd (encProd encUnary F.encDesc) encMultiUserChallengeQuery) encBool :=
      F.computableInPolyTime_isElem.comp (by fun_prop)
    have he2 : ComputableInPolyTime
        (fun p : (ℕ × F.Desc) × MultiUserChallengeQuery => F.isElem (p.1.2, p.2.rightMsg))
        (encProd (encProd encUnary F.encDesc) encMultiUserChallengeQuery) encBool :=
      F.computableInPolyTime_isElem.comp (by fun_prop)
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hlt.prod he1)).prod he2)
  exact ComputableInPolyTime.bool_and.comp
    (hlen.prod (ComputableInPolyTime.allWith htest hu_bin hqueries))

/-- Compute challenge ciphertexts for a batch query list given public keys `pks` and challenge
exponents `β`. -/
@[expose] def batchChallengeCts (bit : Bool) (d : F.Desc) (pks : List (F.Carrier d))
    (queries : List MultiUserChallengeQuery) (β : List (ZMod (F.order d))) : List (List Bool) :=
  queries.zipIdx.map fun (qry, k) =>
    let u := pks.getD qry.userIdx 0
    let b := β.getD k 0
    let msg := if bit then qry.rightMsg else qry.leftMsg
    encProd encBits encBits (F.encode d (b • F.generator d), F.add (d, F.encode d (b • u), msg))

/-- Ideal exact-uniform batch multi-user, multi-challenge ElGamal IND-CPA game. -/
@[expose] noncomputable def multiUserBatchGame (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily)
    (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (users n)
  let pks := List.ofFn fun i => α i • F.generator d
  let out ← ProbComp.eval (A.choose n d pks)
  if F.batchQueriesValid (users n) (challenges n) d out.queries then
    let β ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) out.queries.length
    let cts := F.batchChallengeCts bit d pks out.queries (List.ofFn β)
    ProbComp.eval (A.guess n out.advState cts)
  else
    PMF.pure false

/-- Random-bit guessing version of `multiUserBatchGame` (for factor-`1` guessing bias). -/
@[expose] noncomputable def multiUserBatchGuessGame (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily)
    (n : ℕ) : Game := do
  let b ← PMF.uniformOfFintype Bool
  let r ← F.multiUserBatchGame setup users challenges A b n
  PMF.pure (b == r)

/-- Concrete `ProbComp` batch multi-user, multi-challenge ElGamal IND-CPA game using `sampleExp`
keys and `F.elGamalEncryptProb` for every challenge query. -/
@[expose] noncomputable def multiUserBatchProbGame (d : ℕ → F.Desc)
    (users challenges : ℕ → ℕ) (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily)
    (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let α ← OracleComp.replicate (users n) (F.sampleExp n (d n))
  let pks := α.map fun a => (a : ZMod (F.order (d n))) • F.generator (d n)
  let out ← A.choose n (d n) pks
  if F.batchQueriesValid (users n) (challenges n) (d n) out.queries then
    let cts ← out.queries.mapM fun qry =>
      let pk := encProd F.encDesc encBits (d n, F.encode (d n) (pks.getD qry.userIdx 0))
      let msg := if bit then qry.rightMsg else qry.leftMsg
      F.elGamalEncryptProb (fun _ m => m) d n pk msg
    A.guess n out.advState cts
  else
    return false

/-- Multi-DDH distinguisher realizing the tight factor-`1` batch multi-user reduction
(after [BonehShoup2023], Exercise 10.11, and [BellareBoldyrevaMicali2000]). -/
@[expose] noncomputable def batchToMultiDDH (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (bit : Bool) :
    F.toPrimeOrderGroupFamily.MultiDDHDistinguisher :=
  fun n d blocks => do
    let pks := blocks.map Prod.fst
    let out ← A.choose n d pks
    let ok := blocks.length == users n &&
      blocks.all (fun b => b.2.length == challenges n) &&
      F.batchQueriesValid (users n) (challenges n) d out.queries
    let cts := if ok then
      out.queries.zipIdx.map fun (qry, k) =>
        let pair := (blocks.getD qry.userIdx (0, [])).2.getD k (0, 0)
        let msg := if bit then qry.rightMsg else qry.leftMsg
        encProd encBits encBits (F.encode d pair.1, F.add (d, F.encode d pair.2, msg))
    else []
    let ans ← A.guess n (if ok then out.advState else []) cts
    return ok && ans

end BatchDefinitions

section BatchReductions

variable {F : DecodablePrimeOrderGroupFamily}

private def batchPKInput (F : DecodablePrimeOrderGroupFamily) (x : F.MultiDDHInput) :
    MultiUserPKInput F.toPrimeOrderGroupFamily :=
  ⟨x.secParam, x.groupParameters, x.blocks.map Prod.fst⟩

private theorem computableInPolyTime_batchPKInput (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (batchPKInput F) F.encMultiDDHInput
      (encMultiUserPKInput F.toPrimeOrderGroupFamily) := by
  let encRaw : ℕ × F.Desc × List (List Bool × List (List Bool × List Bool)) ↪ List Bool :=
    encProd encUnary
      (encProd F.encDesc (encList (encProd encBits (encList (encProd encBits encBits)))))
  let proj : ℕ × F.Desc × List (List Bool × List (List Bool × List Bool)) →
      ℕ × F.Desc × List (List Bool) :=
    fun p => (p.1, p.2.1, p.2.2.map Prod.fst)
  have hproj : ComputableInPolyTime proj encRaw
      (encProd encUnary (encProd F.encDesc (encList encBits))) := by
    dsimp only [proj]; fun_prop
  let toRaw : F.MultiDDHInput → ℕ × F.Desc × List (List Bool × List (List Bool × List Bool)) :=
    fun x => (x.secParam, x.groupParameters, x.blocks.map fun b =>
      (F.encode x.groupParameters b.1,
        b.2.map fun pr => (F.encode x.groupParameters pr.1, F.encode x.groupParameters pr.2)))
  have hraw : ComputableInPolyTime toRaw F.encMultiDDHInput encRaw :=
    ComputableInPolyTime.of_eq fun x => by
      simp [toRaw, encRaw, F.encMultiDDHInput_apply, encProd_apply, F.encList_encMultiDDHBlock]
  exact (hproj.comp hraw).of_enc_eq fun x => by
    simp [batchPKInput, encMultiUserPKInput_apply, encProd_apply,
      encCarrierList_eq_map, proj, toRaw]

private def batchPostChooseDet (F : DecodablePrimeOrderGroupFamily)
    (users challenges : ℕ → ℕ) (bit : Bool)
    (p : F.MultiDDHInput × MultiUserChoiceOut) : Bool × MultiUserGuessInput :=
  let x := p.1
  let out := p.2
  let ok := x.blocks.length == users x.secParam &&
    x.blocks.all (fun b => b.2.length == challenges x.secParam) &&
    F.batchQueriesValid (users x.secParam) (challenges x.secParam) x.groupParameters out.queries
  let cts := if ok then
    out.queries.zipIdx.map fun (qry, k) =>
      let pair := (x.blocks.getD qry.userIdx (0, [])).2.getD k (0, 0)
      let msg := if bit then qry.rightMsg else qry.leftMsg
      encProd encBits encBits
        (F.encode x.groupParameters pair.1,
          F.add (x.groupParameters, F.encode x.groupParameters pair.2, msg))
  else []
  (ok, ⟨x.secParam, if ok then out.advState else [], cts⟩)

private def rawBatchPostChooseDet (F : DecodablePrimeOrderGroupFamily)
    (users challenges : ℕ → ℕ) (bit : Bool)
    (p : (ℕ × F.Desc × List (List Bool × List (List Bool × List Bool))) × MultiUserChoiceOut) :
    Bool × MultiUserGuessInput :=
  let n := p.1.1
  let d := p.1.2.1
  let rawBlocks := p.1.2.2
  let out := p.2
  let ok := rawBlocks.length == users n &&
    rawBlocks.all (fun b => b.2.length == challenges n) &&
    F.batchQueriesValid (users n) (challenges n) d out.queries
  let cts := if ok then
    out.queries.zipIdx.map fun (qry, k) =>
      let pair := (rawBlocks.getD qry.userIdx ([], [])).2.getD k ([], [])
      let msg := if bit then qry.rightMsg else qry.leftMsg
      encProd encBits encBits (pair.1, F.add (d, pair.2, msg))
  else []
  (ok, ⟨n, if ok then out.advState else [], cts⟩)

private theorem batchPostChooseDet_eq_raw (F : DecodablePrimeOrderGroupFamily)
    (users challenges : ℕ → ℕ) (bit : Bool) (p : F.MultiDDHInput × MultiUserChoiceOut) :
    batchPostChooseDet F users challenges bit p =
      rawBatchPostChooseDet F users challenges bit
        ((p.1.secParam, p.1.groupParameters,
          p.1.blocks.map fun b =>
            (F.encode p.1.groupParameters b.1,
              b.2.map fun pr => (F.encode p.1.groupParameters pr.1,
                F.encode p.1.groupParameters pr.2))), p.2) := by
  rcases p with ⟨x, out⟩
  have hok_eq :
      (x.blocks.length == users x.secParam &&
        x.blocks.all (fun b => b.2.length == challenges x.secParam) &&
        F.batchQueriesValid (users x.secParam) (challenges x.secParam)
          x.groupParameters out.queries) =
      ((x.blocks.map fun b =>
          (F.encode x.groupParameters b.1,
            b.2.map fun pr => (F.encode x.groupParameters pr.1,
              F.encode x.groupParameters pr.2))).length == users x.secParam &&
        (x.blocks.map fun b =>
          (F.encode x.groupParameters b.1,
            b.2.map fun pr => (F.encode x.groupParameters pr.1,
              F.encode x.groupParameters pr.2))).all
            (fun b => b.2.length == challenges x.secParam) &&
        F.batchQueriesValid (users x.secParam) (challenges x.secParam)
          x.groupParameters out.queries) := by
    simp [List.all_map, Function.comp_def]
  unfold batchPostChooseDet rawBatchPostChooseDet
  dsimp only
  rw [← hok_eq]
  cases hok :
      (x.blocks.length == users x.secParam &&
        x.blocks.all (fun b => b.2.length == challenges x.secParam) &&
        F.batchQueriesValid (users x.secParam) (challenges x.secParam)
          x.groupParameters out.queries)
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
    rcases hok with ⟨⟨hlen, hall⟩, hval⟩
    simp only [batchQueriesValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval
    refine congrArg
      (fun cts => (true, (⟨x.secParam, out.advState, cts⟩ : MultiUserGuessInput))) ?_
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_map, List.length_zipIdx] at hi
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    have hq_mem : out.queries[i] ∈ out.queries := List.getElem_mem hi
    have hu : out.queries[i].userIdx < x.blocks.length := by
      have hv := (hval.2 _ hq_mem).1.1
      omega
    have hk : i < (x.blocks[out.queries[i].userIdx]).2.length := by
      have hb := hall _ (List.getElem_mem hu)
      omega
    simp [List.getD_eq_getElem?_getD, hu, hk]

private abbrev RawBatchPostIn (F : PrimeOrderGroupFamily) : Type :=
  (ℕ × F.Desc × List (List Bool × List (List Bool × List Bool))) × MultiUserChoiceOut

private def encRawBatchPostIn (F : PrimeOrderGroupFamily) : RawBatchPostIn F ↪ List Bool :=
  encProd (encProd encUnary (encProd F.encDesc
    (encList (encProd encBits (encList (encProd encBits encBits)))))) encMultiUserChoiceOut

private theorem computableInPolyTime_rawBatchOk (F : DecodablePrimeOrderGroupFamily)
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ComputableInPolyTime
      (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily =>
        p.1.2.2.length == users p.1.1 &&
          p.1.2.2.all (fun b => b.2.length == challenges p.1.1) &&
          F.batchQueriesValid (users p.1.1) (challenges p.1.1) p.1.2.1 p.2.queries)
      (encRawBatchPostIn F.toPrimeOrderGroupFamily) encBool := by
  let encIn := encRawBatchPostIn F.toPrimeOrderGroupFamily
  have hn : ComputableInPolyTime (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily => p.1.1)
      encIn encUnary := by fun_prop
  have hd : ComputableInPolyTime (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily => p.1.2.1)
      encIn F.encDesc := by fun_prop
  have hblocks : ComputableInPolyTime (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily => p.1.2.2)
      encIn (encList (encProd encBits (encList (encProd encBits encBits)))) := by fun_prop
  have hlen1 : ComputableInPolyTime
      (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily => p.1.2.2.length == users p.1.1)
      encIn encBool := by
    have heq : (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily => p.1.2.2.length == users p.1.1) =
        fun p => decide (encUnary p.1.2.2.length = encUnary (users p.1.1)) := by
      funext p; exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq])
    rw [heq]
    exact ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.encoding_comp (by fun_prop))
      (ComputableInPolyTime.encoding_comp (husers.comp hn))
  have hlen2 : ComputableInPolyTime
      (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily =>
        p.1.2.2.all (fun b => b.2.length == challenges p.1.1)) encIn encBool := by
    have htest : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List (List Bool × List Bool)) => q.2.2.length == q.1)
        (encProd encUnary (encProd encBits (encList (encProd encBits encBits)))) encBool := by
      have heq : (fun q : ℕ × (List Bool × List (List Bool × List Bool)) => q.2.2.length == q.1) =
          fun q => decide (encUnary q.2.2.length = encUnary q.1) := by
        funext q; exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq])
      rw [heq]
      exact ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.encoding_comp (by fun_prop))
        (ComputableInPolyTime.encoding_comp (by fun_prop))
    exact ComputableInPolyTime.allWith htest (hchallenges.comp hn) hblocks
  have hval : ComputableInPolyTime
      (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily =>
        F.batchQueriesValid (users p.1.1) (challenges p.1.1) p.1.2.1 p.2.queries)
      encIn encBool := by fun_prop
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (hlen1.prod hlen2)).prod hval)

private theorem computableInPolyTime_rawBatchCts (F : DecodablePrimeOrderGroupFamily)
    (bit : Bool) :
    ComputableInPolyTime
      (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily =>
        p.2.queries.zipIdx.map fun (qry, k) =>
          let pair := (p.1.2.2.getD qry.userIdx ([], [])).2.getD k ([], [])
          let msg := if bit then qry.rightMsg else qry.leftMsg
          encProd encBits encBits (pair.1, F.add (p.1.2.1, pair.2, msg)))
      (encRawBatchPostIn F.toPrimeOrderGroupFamily) (encList encBits) := by
  let encIn := encRawBatchPostIn F.toPrimeOrderGroupFamily
  let encPar := encProd F.encDesc (encList (encProd encBits (encList (encProd encBits encBits))))
  let encItem := encProd encMultiUserChallengeQuery encUnary
  have hd : ComputableInPolyTime (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily => p.1.2.1)
      encIn F.encDesc := by fun_prop
  have hblocks : ComputableInPolyTime (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily => p.1.2.2)
      encIn (encList (encProd encBits (encList (encProd encBits encBits)))) := by fun_prop
  have hout : ComputableInPolyTime (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily => p.2)
      encIn encMultiUserChoiceOut := by fun_prop
  have hstep : ComputableInPolyTime
      (fun q : (F.Desc × List (List Bool × List (List Bool × List Bool))) ×
          (MultiUserChallengeQuery × ℕ) =>
        let pair := (q.1.2.getD q.2.1.userIdx ([], [])).2.getD q.2.2 ([], [])
        let msg := if bit then q.2.1.rightMsg else q.2.1.leftMsg
        encProd encBits encBits (pair.1, F.add (q.1.1, pair.2, msg)))
      (encProd encPar encItem) encBits := by
    have hidx : ComputableInPolyTime
        (fun q : (F.Desc × List (List Bool × List (List Bool × List Bool))) ×
            (MultiUserChallengeQuery × ℕ) => q.2.1.userIdx)
        (encProd encPar encItem) encNat := by fun_prop
    have hblk := ComputableInPolyTime.listGetD_binary
      (encA := encProd encBits (encList (encProd encBits encBits))) ([], [])
      (encL := encList (encProd encBits (encList (encProd encBits encBits))))
      (hl := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      (hi := hidx)
    have hkIdx : ComputableInPolyTime
        (fun q : (F.Desc × List (List Bool × List (List Bool × List Bool))) ×
            (MultiUserChallengeQuery × ℕ) => q.2.2)
        (encProd encPar encItem) encNat := by fun_prop
    have hpr := ComputableInPolyTime.listGetD_binary
      (encA := encProd encBits encBits) ([], [])
      (encL := encList (encProd encBits encBits))
      (hl := hblk.snd') (hi := hkIdx)
    have hmsg : ComputableInPolyTime
        (fun q : (F.Desc × List (List Bool × List (List Bool × List Bool))) ×
            (MultiUserChallengeQuery × ℕ) =>
          if bit then q.2.1.rightMsg else q.2.1.leftMsg)
        (encProd encPar encItem) encBits := by
      cases bit <;> fun_prop
    have hadd : ComputableInPolyTime
        (fun q : (F.Desc × List (List Bool × List (List Bool × List Bool))) ×
            (MultiUserChallengeQuery × ℕ) =>
          ((q.1.2.getD q.2.1.userIdx ([], [])).2.getD q.2.2 ([], []) |>.1,
            F.add (q.1.1, ((q.1.2.getD q.2.1.userIdx ([], [])).2.getD q.2.2 ([], [])).2,
              if bit then q.2.1.rightMsg else q.2.1.leftMsg)))
        (encProd encPar encItem) (encProd encBits encBits) :=
      (hpr.fst').prod (F.computableInPolyTime_add_comp (by fun_prop) hpr.snd' hmsg)
    exact ComputableInPolyTime.encoding_comp hadd
  exact ComputableInPolyTime.mapWith hstep (hd.prod hblocks) (by fun_prop)

private theorem computableInPolyTime_rawBatchPostChooseDet (F : DecodablePrimeOrderGroupFamily)
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) (bit : Bool) :
    ComputableInPolyTime (rawBatchPostChooseDet F users challenges bit)
      (encRawBatchPostIn F.toPrimeOrderGroupFamily) (encProd encBool encMultiUserGuessInput) := by
  let encIn := encRawBatchPostIn F.toPrimeOrderGroupFamily
  have hok := computableInPolyTime_rawBatchOk F husers hchallenges
  have hmap := computableInPolyTime_rawBatchCts F bit
  have hn : ComputableInPolyTime (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily => p.1.1)
      encIn encUnary := by fun_prop
  have hcts := hok.ite' hmap (ComputableInPolyTime.const [])
  have hadvRaw : ComputableInPolyTime
      (fun p : RawBatchPostIn F.toPrimeOrderGroupFamily => p.2.advState) encIn encBits := by
    fun_prop
  have hadv := hok.ite' hadvRaw (ComputableInPolyTime.const [])
  have htuple := hok.prod (hn.prod (hadv.prod hcts))
  refine htuple.of_enc_eq fun p => ?_
  simp [rawBatchPostChooseDet, encProd_apply, encMultiUserGuessInput_apply]

private theorem computableInPolyTime_batchPostChooseDet (F : DecodablePrimeOrderGroupFamily)
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) (bit : Bool) :
    ComputableInPolyTime (batchPostChooseDet F users challenges bit)
      (encProd F.encMultiDDHInput encMultiUserChoiceOut)
      (encProd encBool encMultiUserGuessInput) := by
  let toRaw : F.MultiDDHInput × MultiUserChoiceOut → RawBatchPostIn F.toPrimeOrderGroupFamily :=
    fun p => ((p.1.secParam, p.1.groupParameters, p.1.blocks.map fun b =>
      (F.encode p.1.groupParameters b.1, b.2.map fun pr =>
        (F.encode p.1.groupParameters pr.1, F.encode p.1.groupParameters pr.2))), p.2)
  have hraw : ComputableInPolyTime toRaw (encProd F.encMultiDDHInput encMultiUserChoiceOut)
      (encRawBatchPostIn F.toPrimeOrderGroupFamily) :=
    ComputableInPolyTime.of_eq fun p => by
      simp [toRaw, encRawBatchPostIn, encProd_apply, F.encMultiDDHInput_apply,
        F.encList_encMultiDDHBlock]
  exact ((computableInPolyTime_rawBatchPostChooseDet F husers hchallenges bit).comp hraw).of_enc_eq
    fun p => congrArg (encProd encBool encMultiUserGuessInput)
      (batchPostChooseDet_eq_raw F users challenges bit p)

private theorem computableInPolyTime_guessAnd :
    ComputableInPolyTime
      (fun q : (Bool × MultiUserGuessInput) × Bool => q.1.1 && q.2)
      (encProd (encProd encBool encMultiUserGuessInput) encBool) encBool := by
  fun_prop

theorem MultiUserBatchAdversary.isPPT_batchToMultiDDH
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary)
    {A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) (bit : Bool) :
    (F.batchToMultiDDH users challenges A bit).IsPPT := by
  rw [MultiDDHDistinguisher.isPPT_iff]
  have hchoose : IsPPTOn F.encMultiDDHInput encMultiUserChoiceOut
      (fun x => A.choose x.secParam x.groupParameters (x.blocks.map Prod.fst)) :=
    hA.1.preprocess (computableInPolyTime_batchPKInput F)
  have hguess : IsPPTOn (encProd encBool encMultiUserGuessInput) encBool
      (fun q => (fun ans => q.1 && ans) <$>
        A.guess q.2.secParam q.2.advState q.2.ciphertexts) :=
    (hA.2.preprocess (ComputableInPolyTime.snd encBool encMultiUserGuessInput)).map_with
      computableInPolyTime_guessAnd
  have hpost : IsPPTOn (encProd F.encMultiDDHInput encMultiUserChoiceOut) encBool
      (fun p =>
        let q := batchPostChooseDet F users challenges bit p
        (fun ans => q.1 && ans) <$> A.guess q.2.secParam q.2.advState q.2.ciphertexts) :=
    hguess.preprocess (computableInPolyTime_batchPostChooseDet F husers hchallenges bit)
  have hbind := hchoose.bind_with (second := fun x out =>
    let q := batchPostChooseDet F users challenges bit (x, out)
    (fun ans => q.1 && ans) <$> A.guess q.2.secParam q.2.advState q.2.ciphertexts) hpost
  exact hbind.congr fun x => by
    simp [batchToMultiDDH, batchPostChooseDet, bind_pure_comp]

private theorem iid_multiDDHRealBlockLaw_eq (d : F.Desc) (u q : ℕ) :
    PMF.iid (F.multiDDHRealBlockLaw d q) u =
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) u).bind fun α =>
        (PMF.uniformOfFintype (Fin u × Fin q → ZMod (F.order d))).map fun β i =>
          (α i • F.generator d,
            List.ofFn fun j => (β (i, j) • F.generator d, (α i * β (i, j)) • F.generator d)) := by
  let expLaw : PMF (ZMod (F.order d) × (Fin q → ZMod (F.order d))) :=
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) q).map fun β => (a, β)
  have hlaw : F.multiDDHRealBlockLaw d q =
      expLaw.map fun p => (p.1 • F.generator d,
        List.ofFn fun j => (p.2 j • F.generator d, (p.1 * p.2 j) • F.generator d)) := by
    unfold multiDDHRealBlockLaw multiDDHRealTupleLaw
    simp only [expLaw, PMF.iid_uniformOfFintype, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rw [hlaw, PMF.iid_map]
  have hiid : PMF.iid expLaw u =
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) u).bind fun α =>
        (PMF.uniformOfFintype (Fin u × Fin q → ZMod (F.order d))).map fun β i =>
          (α i, fun j => β (i, j)) := by
    simp only [expLaw, PMF.iid_bind]
    congr 1; funext α
    have hpi : Probability.PMF.pi (fun i : Fin u =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) q).map fun β => (α i, β)) =
        (Probability.PMF.pi (fun _ : Fin u =>
          PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) q)).map
          fun β i => (α i, β i) := by
      rw [Probability.PMF.pi_map]
    rw [hpi, ← PMF.iid_eq_pi, ← piFin_prod_uniformOfFintype (ZMod (F.order d)) u q, PMF.map_comp]
    rfl
  rw [hiid, PMF.map_bind]
  congr 1; funext α
  rw [PMF.map_comp]
  rfl

private theorem iid_multiDDHRandomBlockLaw_eq (d : F.Desc) (u q : ℕ) :
    PMF.iid (F.multiDDHRandomBlockLaw d q) u =
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) u).bind fun α =>
        (PMF.uniformOfFintype (Fin u × Fin q → ZMod (F.order d))).bind fun β =>
          (PMF.uniformOfFintype (Fin u × Fin q → ZMod (F.order d))).map fun γ i =>
            (α i • F.generator d,
              List.ofFn fun j => (β (i, j) • F.generator d, γ (i, j) • F.generator d)) := by
  let expLaw :
      PMF (ZMod (F.order d) × (Fin q → ZMod (F.order d)) × (Fin q → ZMod (F.order d))) :=
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) q).bind fun β =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) q).map fun γ => (a, β, γ)
  let e : (Fin q → ZMod (F.order d)) × (Fin q → ZMod (F.order d)) ≃
      (Fin q → ZMod (F.order d) × ZMod (F.order d)) :=
    ⟨fun p j => (p.1 j, p.2 j), fun f => (fun j => (f j).1, fun j => (f j).2),
      fun ⟨_, _⟩ => rfl, fun _ => rfl⟩
  have hlaw : F.multiDDHRandomBlockLaw d q =
      expLaw.map fun p => (p.1 • F.generator d,
        List.ofFn fun j => (p.2.1 j • F.generator d, p.2.2 j • F.generator d)) := by
    unfold multiDDHRandomBlockLaw multiDDHRandomTupleLaw
    simp only [expLaw, PMF.iid_uniformOfFintype,
      ← PMF.uniformOfFintype_map_equiv e, ← PMF.uniformOfFintype_prod,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Equiv.coe_fn_mk,
      Function.comp_def, e]
  rw [hlaw, PMF.iid_map]
  have hiid : PMF.iid expLaw u =
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) u).bind fun α =>
        (PMF.uniformOfFintype (Fin u × Fin q → ZMod (F.order d))).bind fun β =>
          (PMF.uniformOfFintype (Fin u × Fin q → ZMod (F.order d))).map fun γ i =>
            (α i, (fun j => β (i, j)), (fun j => γ (i, j))) := by
    simp only [expLaw, PMF.iid_bind]
    congr 1; funext α
    have hpi : Probability.PMF.pi (fun i : Fin u =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) q).bind fun β =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) q).map fun γ =>
            (α i, β, γ)) =
        (Probability.PMF.pi (fun _ : Fin u =>
          PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) q)).bind fun β =>
          (Probability.PMF.pi (fun _ : Fin u =>
            PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) q)).map fun γ i =>
            (α i, β i, γ i) := by
      rw [Probability.PMF.pi_bind]
      congr 1; funext β
      rw [Probability.PMF.pi_map]
    rw [hpi, ← PMF.iid_eq_pi, ← piFin_prod_uniformOfFintype (ZMod (F.order d)) u q]
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [hiid, PMF.map_bind]
  congr 1; funext α
  rw [PMF.map_bind]
  congr 1; funext β
  rw [PMF.map_comp]
  rfl

private theorem batchBlockCts_real_eq (F : DecodablePrimeOrderGroupFamily)
    (u q : ℕ) (d : F.Desc) (α : Fin u → ZMod (F.order d))
    (β : Fin u × Fin q → ZMod (F.order d)) (out : MultiUserChoiceOut) (bit : Bool)
    (hvalid : F.batchQueriesValid u q d out.queries = true) :
    let blocks : List (F.Carrier d × List (F.Carrier d × F.Carrier d)) :=
      List.ofFn fun i => (α i • F.generator d,
        List.ofFn fun j => (β (i, j) • F.generator d, (α i * β (i, j)) • F.generator d))
    let pks := List.ofFn fun i => α i • F.generator d
    (out.queries.zipIdx.map fun (qry, k) =>
      let pair := (blocks.getD qry.userIdx (0, [])).2.getD k (0, 0)
      let msg := if bit then qry.rightMsg else qry.leftMsg
      encProd encBits encBits (F.encode d pair.1, F.add (d, F.encode d pair.2, msg))) =
    F.batchChallengeCts bit d pks out.queries
      (List.ofFn fun k : Fin out.queries.length =>
        let qry := out.queries[k.val]
        have hu : qry.userIdx < u := by
          have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hvalid).2 qry
            (List.getElem_mem k.isLt)
          exact decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
        have hk : k.val < q := Nat.lt_of_lt_of_le k.isLt
          (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hvalid).1)
        β (⟨qry.userIdx, hu⟩, ⟨k.val, hk⟩)) := by
  dsimp only [batchChallengeCts]
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_map, List.length_zipIdx] at hi
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  have hval := Bool.and_eq_true_iff.mp hvalid
  have hu : out.queries[i].userIdx < u :=
    decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp hval.2 _ (List.getElem_mem hi))).1).1
  have hk : i < q := Nat.lt_of_lt_of_le hi (decide_eq_true_eq.mp hval.1)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, List.length_ofFn,
    hi, hu, hk, Option.getD_some, List.getElem_ofFn, smul_smul]
  simp only [mul_comm (α ⟨out.queries[i].userIdx, hu⟩)]

theorem multiDDHRealGame_batchToMultiDDH (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (bit : Bool) (n : ℕ) :
    F.multiDDHRealGame setup users challenges (F.batchToMultiDDH users challenges A bit) n =
      F.multiUserBatchGame setup users challenges A bit n := by
  unfold multiDDHRealGame multiUserBatchGame
  simp only [PMF.monad_bind_eq_bind]
  congr 1; funext d
  rw [iid_multiDDHRealBlockLaw_eq]
  simp only [pmf_norm]
  congr 1; funext α
  simp only [batchToMultiDDH, ProbComp.eval_bind, ProbComp.eval_pure, List.map_ofFn,
    Function.comp_def]
  rw [PMF.bind_comm]
  congr 1; funext out
  have hlen_u : ((List.ofFn (α · • F.generator d)).length == users n) = true := by simp
  have hall_q : ∀ β : Fin (users n) × Fin (challenges n) → ZMod (F.order d),
      (List.ofFn fun i : Fin (users n) => (α i • F.generator d,
        List.ofFn fun j : Fin (challenges n) =>
          (β (i, j) • F.generator d, (α i * β (i, j)) • F.generator d))).all
        (fun b => b.2.length == challenges n) = true := fun _ => by
    simp [List.all_eq_true]
  by_cases hvalid : F.batchQueriesValid (users n) (challenges n) d out.queries = true
  · let idx : Fin out.queries.length ↪ Fin (users n) × Fin (challenges n) :=
      ⟨fun k =>
        have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hvalid).2 _
          (List.getElem_mem k.isLt)
        have hu := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp h).1).1
        have hk := Nat.lt_of_lt_of_le k.isLt
          (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hvalid).1)
        (⟨out.queries[k.val].userIdx, hu⟩, ⟨k.val, hk⟩),
       fun _ _ hk => Fin.ext (Fin.mk.inj (Prod.ext_iff.mp hk).2)⟩
    have hcts (β : Fin (users n) × Fin (challenges n) → ZMod (F.order d)) :=
      batchBlockCts_real_eq F (users n) (challenges n) d α β out bit hvalid
    have hres :
        (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
          (fun β => (ProbComp.eval (A.guess n out.advState (F.batchChallengeCts bit d
            (List.ofFn fun i => α i • F.generator d) out.queries
            (List.ofFn fun k => β (idx k))))).bind PMF.pure) =
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) out.queries.length).bind fun β =>
          ProbComp.eval (A.guess n out.advState (F.batchChallengeCts bit d
            (List.ofFn fun i => α i • F.generator d) out.queries (List.ofFn β))) := by
      simp only [PMF.bind_pure]
      rw [PMF.iid_uniformOfFintype (α := ZMod (F.order d)) out.queries.length,
        ← PMF.uniformOfFintype_pi_map_comp_embedding (α := ZMod (F.order d)) idx, PMF.bind_map]
      rfl
    simp only [hvalid, ite_true, Bool.true_and, List.length_ofFn, beq_self_eq_true,
      hall_q, hcts, PMF.bind_pure]
    convert hres
    simp only [PMF.bind_pure]
    rfl
  · have hfalse : F.batchQueriesValid (users n) (challenges n) d out.queries = false :=
      Bool.eq_false_iff.mpr hvalid
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.and_false,
      List.length_ofFn, beq_self_eq_true, Bool.true_and, hall_q, PMF.bind_const]

private theorem multiDDHRandomGame_batchToMultiDDH_valid_eq (u q : ℕ) (d : F.Desc)
    (α : Fin u → ZMod (F.order d)) (β : Fin u × Fin q → ZMod (F.order d))
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (n : ℕ) (out : MultiUserChoiceOut)
    (hvalid : F.batchQueriesValid u q d out.queries = true) :
    (PMF.uniformOfFintype (Fin u × Fin q → ZMod (F.order d))).bind (fun γ =>
      (ProbComp.eval (A.guess n out.advState (out.queries.zipIdx.map fun (qry, k) =>
        let pair := ((List.ofFn fun i : Fin u => (α i • F.generator d,
          List.ofFn fun j : Fin q =>
            (β (i, j) • F.generator d, γ (i, j) • F.generator d))).getD qry.userIdx (0, [])).2.getD
            k (0, 0)
        encProd encBits encBits
          (F.encode d pair.1, F.add (d, F.encode d pair.2, qry.leftMsg))))).bind PMF.pure) =
    (PMF.uniformOfFintype (Fin u × Fin q → ZMod (F.order d))).bind (fun γ =>
      (ProbComp.eval (A.guess n out.advState (out.queries.zipIdx.map fun (qry, k) =>
        let pair := ((List.ofFn fun i : Fin u => (α i • F.generator d,
          List.ofFn fun j : Fin q =>
            (β (i, j) • F.generator d, γ (i, j) • F.generator d))).getD qry.userIdx (0, [])).2.getD
            k (0, 0)
        encProd encBits encBits
          (F.encode d pair.1, F.add (d, F.encode d pair.2, qry.rightMsg))))).bind PMF.pure) := by
  have hval := Bool.and_eq_true_iff.mp hvalid
  have hx0 : ∀ k : Fin out.queries.length, ∃ x : ZMod (F.order d),
      out.queries[k.val].leftMsg = F.encode d (x • F.generator d) := fun k =>
    elemGuard_eq_encode F d _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp hval.2 _ (List.getElem_mem k.isLt))).1).2
  have hx1 : ∀ k : Fin out.queries.length, ∃ x : ZMod (F.order d),
      out.queries[k.val].rightMsg = F.encode d (x • F.generator d) := fun k =>
    elemGuard_eq_encode F d _ (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp hval.2 _ (List.getElem_mem k.isLt))).2
  choose x0 hx0_eq using hx0
  choose x1 hx1_eq using hx1
  let shift (p : Fin u × Fin q) : ZMod (F.order d) :=
    if h1 : p.2.val < out.queries.length then
      if p.1.val = out.queries[p.2.val].userIdx then
        x0 ⟨p.2.val, h1⟩ - x1 ⟨p.2.val, h1⟩
      else 0
    else 0
  let σ : (Fin u × Fin q → ZMod (F.order d)) ≃ (Fin u × Fin q → ZMod (F.order d)) :=
    Equiv.piCongrRight fun p => Equiv.addRight (shift p)
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv σ, PMF.bind_map]
  congr 1; funext γ
  congr 2; congr 1
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_map, List.length_zipIdx] at hi
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  have hu : out.queries[i].userIdx < u := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hval.2 _ (List.getElem_mem hi))).1).1
  have hk : i < q := Nat.lt_of_lt_of_le hi (decide_eq_true_eq.mp hval.1)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, List.length_ofFn,
    hu, hk, Option.getD_some, List.getElem_ofFn]
  rw [hx0_eq ⟨i, hi⟩, hx1_eq ⟨i, hi⟩, add_encode_smul, add_encode_smul]
  have hshift : σ γ (⟨out.queries[i].userIdx, hu⟩, ⟨i, hk⟩) =
      γ (⟨out.queries[i].userIdx, hu⟩, ⟨i, hk⟩) + (x0 ⟨i, hi⟩ - x1 ⟨i, hi⟩) := by
    simp [σ, shift, hi]
  rw [hshift]
  congr 2; apply congrArg (F.encode d)
  rw [← add_smul, ← add_smul]
  exact congrArg (· • F.generator d) (by ring)

theorem multiDDHRandomGame_batchToMultiDDH_false_eq_true (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (n : ℕ) :
    F.multiDDHRandomGame setup users challenges
        (F.batchToMultiDDH users challenges A false) n =
      F.multiDDHRandomGame setup users challenges
        (F.batchToMultiDDH users challenges A true) n := by
  unfold multiDDHRandomGame
  simp only [PMF.monad_bind_eq_bind]
  congr 1; funext d
  rw [iid_multiDDHRandomBlockLaw_eq]
  simp only [pmf_norm]
  congr 1; funext α
  congr 1; funext β
  simp only [batchToMultiDDH, ProbComp.eval_bind, ProbComp.eval_pure, List.map_ofFn,
    Function.comp_def]
  rw [PMF.bind_comm, PMF.bind_comm (PMF.uniformOfFintype _)]
  congr 1; funext out
  by_cases hvalid : F.batchQueriesValid (users n) (challenges n) d out.queries = true
  · have hok_len :
        ∀ γ : Fin (users n) × Fin (challenges n) → ZMod (F.order d),
        (List.ofFn fun i : Fin (users n) => (α i • F.generator d,
            List.ofFn fun j : Fin (challenges n) =>
              (β (i, j) • F.generator d, γ (i, j) • F.generator d))).all
            (fun b => b.2.length == challenges n) = true := fun _ => by
      simp [List.all_eq_true]
    simp only [List.length_ofFn, beq_self_eq_true, Bool.true_and, hok_len, hvalid, ite_true]
    exact multiDDHRandomGame_batchToMultiDDH_valid_eq (users n) (challenges n) d α β A n out hvalid
  · have hfalse : F.batchQueriesValid (users n) (challenges n) d out.queries = false :=
      Bool.eq_false_iff.mpr hvalid
    simp [hfalse]

theorem advantage_multiUserBatchGame_le_multiDDH (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.advantage
        (F.multiUserBatchGame setup users challenges A false n)
        (F.multiUserBatchGame setup users challenges A true n) ≤
      Game.advantage
        (F.multiDDHRealGame setup users challenges (F.batchToMultiDDH users challenges A false) n)
        (F.multiDDHRandomGame setup users challenges
          (F.batchToMultiDDH users challenges A false) n) +
      Game.advantage
        (F.multiDDHRealGame setup users challenges (F.batchToMultiDDH users challenges A true) n)
        (F.multiDDHRandomGame setup users challenges
          (F.batchToMultiDDH users challenges A true) n) := by
  rw [← F.multiDDHRealGame_batchToMultiDDH setup users challenges A false n,
      ← F.multiDDHRealGame_batchToMultiDDH setup users challenges A true n]
  refine (Game.advantage_triangle _
    (F.multiDDHRandomGame setup users challenges (F.batchToMultiDDH users challenges A false) n)
    _).trans (add_le_add le_rfl ?_)
  rw [F.multiDDHRandomGame_batchToMultiDDH_false_eq_true, Game.advantage_comm]

theorem advantage_multiUserBatchGame_le_ddh (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.advantage
        (F.multiUserBatchGame setup users challenges A false n)
        (F.multiUserBatchGame setup users challenges A true n) ≤
      Game.advantage
        (F.ddhRealGame setup (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A false)) n)
        (F.ddhRandomGame setup (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A false)) n) +
      Game.advantage
        (F.ddhRealGame setup (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A true)) n)
        (F.ddhRandomGame setup (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A true)) n) +
      2 * ((∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        (2 * users n * (1 + 2 * challenges n) : ℝ≥0) / 2 ^ n) := by
  have h0 := F.advantage_multiDDHGame_le setup users challenges
    (F.batchToMultiDDH users challenges A false) n
  have h1 := F.advantage_multiDDHGame_le setup users challenges
    (F.batchToMultiDDH users challenges A true) n
  refine (F.advantage_multiUserBatchGame_le_multiDDH setup users challenges A n).trans ?_
  calc _ ≤ _ := add_le_add h0 h1
    _ = _ := by ring

private theorem advantage_single_elGamalEncryptProb_le (d : ℕ → F.Desc) (n : ℕ)
    (u : F.Carrier (d n)) (msg : List Bool) (hm : F.isElem (d n, msg) = true)
    (k : List Bool → Game) :
    Game.advantage
      ((ProbComp.eval (F.elGamalEncryptProb (fun _ m => m) d n
        (encProd F.encDesc encBits (d n, F.encode (d n) u)) msg)).bind k)
      ((PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun b =>
        k (encProd encBits encBits
          (F.encode (d n) (b • F.generator (d n)), F.add (d n, F.encode (d n) (b • u), msg)))) ≤
      (1 : ℝ≥0) / 2 ^ n := by
  obtain ⟨mx, hmx⟩ := elemGuard_eq_encode F (d n) msg hm
  have henc := F.eval_elGamalEncryptProb_encode d n u (mx • F.generator (d n))
  rw [hmx, henc]
  simp only [elGamalExplicitCoinPKEWith, Protocols.ExplicitCoinPKE.encrypt,
    pmf_norm, Function.comp_def, ← F.add_encode]
  let k' : ZMod (F.order (d n)) → Game := fun b =>
    k (encProd encBits encBits (F.encode (d n) (b • F.generator (d n)),
      F.add (d n, F.encode (d n) (b • u), F.encode (d n) (mx • F.generator (d n)))))
  exact F.advantage_bind_sampleExp_le n (d n) k'

private theorem advantage_mapM_elGamalEncryptProb_le (d : ℕ → F.Desc) (n : ℕ)
    (pks : List (F.Carrier (d n))) (bit : Bool) (queries : List MultiUserChallengeQuery)
    (hval : queries.all
      (fun qry => F.isElem (d n, qry.leftMsg) && F.isElem (d n, qry.rightMsg)) = true)
    (k : List (List Bool) → Game) :
    Game.advantage
      ((ProbComp.eval (queries.mapM fun qry =>
        F.elGamalEncryptProb (fun _ m => m) d n
          (encProd F.encDesc encBits (d n, F.encode (d n) (pks.getD qry.userIdx 0)))
          (if bit then qry.rightMsg else qry.leftMsg))).bind k)
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order (d n)))) queries.length).bind fun β =>
        k (queries.zipIdx.map fun (qry, j) =>
          let u := pks.getD qry.userIdx 0
          let b := (List.ofFn β).getD j 0
          let msg := if bit then qry.rightMsg else qry.leftMsg
          encProd encBits encBits
            (F.encode (d n) (b • F.generator (d n)), F.add (d n, F.encode (d n) (b • u), msg)))) ≤
      (queries.length : ℝ≥0) / 2 ^ n := by
  induction queries generalizing k with
  | nil => simp [PMF.iid]
  | cons qry rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hval
    rcases hval with ⟨⟨hl, hr⟩, hrest⟩
    have hm : F.isElem (d n, if bit then qry.rightMsg else qry.leftMsg) = true := by
      cases bit <;> simp [hl, hr]
    have hstep := advantage_single_elGamalEncryptProb_le d n (pks.getD qry.userIdx 0) _ hm
      fun ct0 => (ProbComp.eval (rest.mapM fun q => F.elGamalEncryptProb (fun _ m => m) d n
        (encProd F.encDesc encBits (d n, F.encode (d n) (pks.getD q.userIdx 0)))
        (if bit then q.rightMsg else q.leftMsg))).bind fun cts => k (ct0 :: cts)
    have htail := Game.advantage_bind_le_nnreal
      (PMF.uniformOfFintype (ZMod (F.order (d n)))) _ _ fun b0 =>
      ih hrest fun cts => k (encProd encBits encBits (F.encode (d n) (b0 • F.generator (d n)),
        F.add (d n, F.encode (d n) (b0 • pks.getD qry.userIdx 0),
          if bit then qry.rightMsg else qry.leftMsg)) :: cts)
    simp only [List.mapM_cons, ProbComp.eval_bind, PMF.bind_bind,
      ProbComp.eval_pure, PMF.pure_bind] at hstep ⊢
    rw [List.length_cons, PMF.iid_eq_pi, Probability.PMF.pi_fin_succ, PMF.bind_bind]
    simp only [PMF.bind_map]
    calc Game.advantage _ _
        ≤ Game.advantage _
            ((PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun b0 =>
              (ProbComp.eval (rest.mapM fun q => F.elGamalEncryptProb (fun _ m => m) d n
                (encProd F.encDesc encBits (d n, F.encode (d n) (pks.getD q.userIdx 0)))
                (if bit then q.rightMsg else q.leftMsg))).bind fun cts =>
                k (encProd encBits encBits (F.encode (d n) (b0 • F.generator (d n)),
                  F.add (d n, F.encode (d n) (b0 • pks.getD qry.userIdx 0),
                    if bit then qry.rightMsg else qry.leftMsg)) :: cts)) +
          Game.advantage
            ((PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun b0 =>
              (ProbComp.eval (rest.mapM fun q => F.elGamalEncryptProb (fun _ m => m) d n
                (encProd F.encDesc encBits (d n, F.encode (d n) (pks.getD q.userIdx 0)))
                (if bit then q.rightMsg else q.leftMsg))).bind fun cts =>
                k (encProd encBits encBits (F.encode (d n) (b0 • F.generator (d n)),
                  F.add (d n, F.encode (d n) (b0 • pks.getD qry.userIdx 0),
                    if bit then qry.rightMsg else qry.leftMsg)) :: cts))
            ((PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun a =>
              ((Probability.PMF.pi fun _ : Fin rest.length =>
                  PMF.uniformOfFintype (ZMod (F.order (d n))))).bind fun b =>
                k ((qry :: rest).zipIdx.map fun (q, j) =>
                  encProd encBits encBits (F.encode (d n) ((List.ofFn (Fin.cons a b)).getD j 0 •
                      F.generator (d n)),
                    F.add (d n, F.encode (d n) ((List.ofFn (Fin.cons a b)).getD j 0 •
                      pks.getD q.userIdx 0), if bit then q.rightMsg else q.leftMsg)))) :=
          Game.advantage_triangle _ _ _
      _ ≤ (1 : ℝ≥0) / 2 ^ n + (rest.length : ℝ≥0) / 2 ^ n := by
          refine add_le_add hstep ?_
          simpa [PMF.iid_eq_pi, List.zipIdx_cons', List.zipIdx_succ, List.ofFn_succ,
            List.map_map, Function.comp_def, List.getD_cons_zero, List.getD_cons_succ] using htail
      _ = ((rest.length + 1 : ℕ) : ℝ≥0) / 2 ^ n := by push_cast; ring

private theorem advantage_multiUserBatchProbGame_rep_le (d : ℕ → F.Desc)
    (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (bit : Bool) (n : ℕ) :
    let k_α : List (ZMod (F.order (d n))) → Game := fun α =>
      let pks := α.map fun a => a • F.generator (d n)
      (ProbComp.eval (A.choose n (d n) pks)).bind fun out =>
        if F.batchQueriesValid (users n) (challenges n) (d n) out.queries then
          (ProbComp.eval (out.queries.mapM fun qry =>
            F.elGamalEncryptProb (fun _ m => m) d n
              (encProd F.encDesc encBits (d n, F.encode (d n) (pks.getD qry.userIdx 0)))
              (if bit then qry.rightMsg else qry.leftMsg))).bind fun cts =>
            ProbComp.eval (A.guess n out.advState cts)
        else PMF.pure false
    Game.advantage (ProbComp.eval (F.multiUserBatchProbGame d users challenges A bit n))
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order (d n)))) (users n)).bind fun α =>
        k_α (List.ofFn α)) ≤
      (users n : ℝ≥0) * (1 / 2 ^ n) := by
  intro k_α
  have hmap := Game.advantage_replicate_iid_le (users n)
    ((Nat.cast : ℕ → ZMod (F.order (d n))) <$> F.sampleExp n (d n))
    (PMF.uniformOfFintype (ZMod (F.order (d n))))
    (fun k => by
      rw [ProbComp.eval_map, PMF.bind_map]
      exact F.advantage_bind_sampleExp_le n (d n) k) k_α
  have hrep_map :
      ProbComp.eval (OracleComp.replicate (users n)
        ((Nat.cast : ℕ → ZMod (F.order (d n))) <$> F.sampleExp n (d n))) =
      (ProbComp.eval (OracleComp.replicate (users n) (F.sampleExp n (d n)))).map
        (List.map Nat.cast) := by
    induction (users n) with
    | zero => simp [OracleComp.replicate_zero]
    | succ m ih =>
      simp only [OracleComp.replicate_succ, ProbComp.eval_bind, ProbComp.eval_map,
        PMF.map_bind, PMF.bind_map, Function.comp_def, ih]
      congr 1; funext a
      rw [PMF.map_comp, PMF.map_comp]
      rfl
  have hrep_eq :
      ((ProbComp.eval (OracleComp.replicate (users n)
        ((Nat.cast : ℕ → ZMod (F.order (d n))) <$> F.sampleExp n (d n)))).bind
        fun x => k_α x) =
      ProbComp.eval (F.multiUserBatchProbGame d users challenges A bit n) := by
    rw [hrep_map, PMF.bind_map]
    simp only [multiUserBatchProbGame, k_α, ProbComp.eval_bind, Function.comp_def]
    congr 1; funext α
    have hdo (x : List ℕ) :
        (do let a ← x; pure (↑a : ZMod (F.order (d n)))) = x.map Nat.cast := by
      induction x with
      | nil => rfl
      | cons a t ih => exact congrArg (List.cons (a : ZMod (F.order (d n)))) ih
    rw [hdo]
    simp [List.map_map, Function.comp_def, apply_ite ProbComp.eval, ProbComp.eval_bind,
      ProbComp.eval_pure]
  simpa [hrep_eq] using hmap

theorem advantage_multiUserBatchProbGame_multiUserBatchGame_le (d : ℕ → F.Desc)
    (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (bit : Bool) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A bit n))
        (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A bit n) ≤
      (users n + challenges n : ℝ≥0) / 2 ^ n := by
  let k_α : List (ZMod (F.order (d n))) → Game := fun α =>
    let pks := α.map fun a => a • F.generator (d n)
    (ProbComp.eval (A.choose n (d n) pks)).bind fun out =>
      if F.batchQueriesValid (users n) (challenges n) (d n) out.queries then
        (ProbComp.eval (out.queries.mapM fun qry =>
          F.elGamalEncryptProb (fun _ m => m) d n
            (encProd F.encDesc encBits (d n, F.encode (d n) (pks.getD qry.userIdx 0)))
            (if bit then qry.rightMsg else qry.leftMsg))).bind fun cts =>
          ProbComp.eval (A.guess n out.advState cts)
      else PMF.pure false
  have hrep := advantage_multiUserBatchProbGame_rep_le d users challenges A bit n
  have hq : Game.advantage
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order (d n)))) (users n)).bind fun α =>
        k_α (List.ofFn α))
      (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A bit n) ≤
      (challenges n : ℝ≥0) / 2 ^ n := by
    unfold multiUserBatchGame
    simp only [Function.comp_def, PMF.monad_bind_eq_bind, PMF.pure_bind]
    refine Game.advantage_bind_le_nnreal _ _ _ fun α => ?_
    dsimp only [k_α]; simp only [List.map_ofFn, Function.comp_def]
    refine Game.advantage_bind_le_nnreal _ _ _ fun out => ?_
    by_cases hval : F.batchQueriesValid (users n) (challenges n) (d n) out.queries = true
    · have hval' := Bool.and_eq_true_iff.mp hval
      have helem : out.queries.all (fun qry =>
          F.isElem (d n, qry.leftMsg) && F.isElem (d n, qry.rightMsg)) = true :=
        List.all_eq_true.mpr fun q hq_mem => by
          have hq := List.all_eq_true.mp hval'.2 q hq_mem
          simp only [Bool.and_eq_true] at hq ⊢
          exact ⟨hq.1.2, hq.2⟩
      simp only [hval, ite_true]
      exact (advantage_mapM_elGamalEncryptProb_le d n _ bit out.queries helem _).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (decide_eq_true_eq.mp hval'.1))
          (pow_nonneg zero_le _))
    · simp [Bool.eq_false_iff.mpr hval]
  exact (Game.advantage_triangle _ _ _).trans ((add_le_add hrep hq).trans_eq (by ring))

section ConcreteAndAsymptotic

/-- Ideal-sampling step (not an executable-scheme endpoint): unconditional tight factor-`1`
random-bit guessing reduction from `multiUserBatchGuessGame` to single-instance `DDH` with zero
`users n * challenges n` hybrid loss. -/
theorem guessingAdvantage_multiUserBatchGuessGame_le_ddh (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.guessingAdvantage (F.multiUserBatchGuessGame setup users challenges A n) ≤
      (1 / 2 : ℝ≥0) * (Game.advantage
        (F.ddhRealGame setup (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A false)) n)
        (F.ddhRandomGame setup (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A false)) n) +
      Game.advantage
        (F.ddhRealGame setup (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A true)) n)
        (F.ddhRandomGame setup (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A true)) n)) +
      (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
      (2 * users n * (1 + 2 * challenges n) : ℝ≥0) / 2 ^ n := by
  unfold multiUserBatchGuessGame
  rw [guessingAdvantage_uniform_bool_eq]
  refine (mul_le_mul_of_nonneg_left
    (F.advantage_multiUserBatchGame_le_ddh setup users challenges A n) zero_le).trans_eq ?_
  ring

private theorem advantage_multiUserBatchProbGame_le_ideal (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n)) ≤
      Game.advantage
        (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A false n)
        (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A true n) +
      2 * ((users n + challenges n : ℝ≥0) / 2 ^ n) := by
  have hp0 :=
    F.advantage_multiUserBatchProbGame_multiUserBatchGame_le d users challenges A false n
  have hp1 := F.advantage_multiUserBatchProbGame_multiUserBatchGame_le d users challenges A true n
  refine (Game.advantage_triangle _
    (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A false n) _).trans ?_
  refine (add_le_add hp0 (Game.advantage_triangle _
    (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A true n) _)).trans ?_
  rw [Game.advantage_comm (F.multiUserBatchGame (PMF.pure ∘ d) users challenges A true n)]
  exact (add_le_add le_rfl (add_le_add le_rfl hp1)).trans_eq (by ring)

/-- Unconditional tight concrete reduction from executable `ProbComp` batch multi-user ElGamal
(`multiUserBatchProbGame`, using `F.sampleExp` and `F.elGamalEncryptProb`) to single-instance
`DDH`, with factor `2` on left-vs-right `advantage`, inverse-order loss, and explicit fair-coin
sampling error (zero `users n * challenges n` hybrid loss). -/
theorem advantage_multiUserBatchProbGame_le_ddh (d : ℕ → F.Desc) (users challenges : ℕ → ℕ)
    (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n)) ≤
      Game.advantage
        (F.ddhRealGame (PMF.pure ∘ d) (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A false)) n)
        (F.ddhRandomGame (PMF.pure ∘ d) (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A false)) n) +
      Game.advantage
        (F.ddhRealGame (PMF.pure ∘ d) (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A true)) n)
        (F.ddhRandomGame (PMF.pure ∘ d) (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A true)) n) +
      2 * ((F.order (d n) : ℝ≥0)⁻¹ +
        (2 * users n * (1 + 2 * challenges n) : ℝ≥0) / 2 ^ n) +
      2 * ((users n + challenges n : ℝ≥0) / 2 ^ n) := by
  have hid := F.advantage_multiUserBatchGame_le_ddh (PMF.pure ∘ d) users challenges A n
  simp only [Function.comp_apply, PMF.pure_apply, ite_mul, one_mul, zero_mul,
    tsum_ite_eq, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] at hid
  exact (F.advantage_multiUserBatchProbGame_le_ideal d users challenges A n).trans
    (add_le_add hid le_rfl)

/-- Conditional reduction step helper for ideal-sampling `multiUserBatchGame`, **not** a standalone
concrete computational security endpoint (`#5293`) and **not** using executable `sampleExp` /
`elGamalEncryptProb`: transfers a caller-supplied `(WithinDDH, ε_ddh)` bound across
`multiDDHToDDHDistinguisher ∘ batchToMultiDDH`, assuming `hMap`. Any computational instantiation
of `WithinBatch` and `WithinDDH` must bound encoded machine description size (`#5285`). -/
theorem DDH.multiUserBatch_indistinguishableWithin_of_reduction_ideal
    {BatchRes DDHRes : Type*} {setup : ℕ → PMF F.Desc} {users challenges : ℕ → ℕ}
    {WithinBatch : ℕ → BatchRes → MultiUserBatchAdversary F.toPrimeOrderGroupFamily → Prop}
    {WithinDDH : ℕ → DDHRes → F.DDHDistinguisher → Prop}
    {mapRes : ℕ → BatchRes → DDHRes} {ε_ddh : ℕ → DDHRes → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      WithinDDH ε_ddh)
    (hMap : ∀ n r A bit, WithinBatch n r A →
      WithinDDH n (mapRes n r)
        (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A bit))) :
    IndistinguishableWithin
      (F.multiUserBatchGame setup users challenges · false)
      (F.multiUserBatchGame setup users challenges · true)
      WithinBatch
      (fun n r =>
        2 * (ε_ddh n (mapRes n r) +
          (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          (2 * users n * (1 + 2 * challenges n) : ℝ≥0) / 2 ^ n)) := by
  intro n r A hA
  have h0 := hDDH n (mapRes n r) _ (hMap n r A false hA)
  have h1 := hDDH n (mapRes n r) _ (hMap n r A true hA)
  refine (F.advantage_multiUserBatchGame_le_ddh setup users challenges A n).trans ?_
  calc _ ≤ ε_ddh n (mapRes n r) + ε_ddh n (mapRes n r) + _ :=
        add_le_add (add_le_add h0 h1) le_rfl
    _ = _ := by ring

/-- Conditional reduction step helper for executable `ProbComp` `multiUserBatchProbGame`, **not**
a standalone concrete computational security endpoint (`#5293`): transfers a caller-supplied
`(WithinDDH, ε_ddh)` bound across `multiDDHToDDHDistinguisher ∘ batchToMultiDDH`, assuming `hMap`.
Any computational instantiation of `WithinBatch` and `WithinDDH` must bound encoded machine
description size (`#5285`). -/
theorem DDH.multiUserBatchProb_indistinguishableWithin_of_reduction
    {BatchRes DDHRes : Type*} {d : ℕ → F.Desc} {users challenges : ℕ → ℕ}
    {WithinBatch : ℕ → BatchRes → MultiUserBatchAdversary F.toPrimeOrderGroupFamily → Prop}
    {WithinDDH : ℕ → DDHRes → F.DDHDistinguisher → Prop}
    {mapRes : ℕ → BatchRes → DDHRes} {ε_ddh : ℕ → DDHRes → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame (PMF.pure ∘ d))
      (F.ddhRandomGame (PMF.pure ∘ d)) WithinDDH ε_ddh)
    (hMap : ∀ n r A bit, WithinBatch n r A →
      WithinDDH n (mapRes n r)
        (F.multiDDHToDDHDistinguisher users challenges
          (F.batchToMultiDDH users challenges A bit))) :
    IndistinguishableWithin
      (fun A n => ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
      (fun A n => ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n))
      WithinBatch
      (fun n r =>
        2 * (ε_ddh n (mapRes n r) +
          (F.order (d n) : ℝ≥0)⁻¹ +
          (2 * users n * (1 + 2 * challenges n) : ℝ≥0) / 2 ^ n) +
          2 * ((users n + challenges n : ℝ≥0) / 2 ^ n)) := by
  intro n r A hA
  have h0 := hDDH n (mapRes n r) _ (hMap n r A false hA)
  have h1 := hDDH n (mapRes n r) _ (hMap n r A true hA)
  refine (F.advantage_multiUserBatchProbGame_le_ddh d users challenges A n).trans ?_
  calc _ ≤ ε_ddh n (mapRes n r) + ε_ddh n (mapRes n r) + _ + _ :=
        add_le_add (add_le_add (add_le_add h0 h1) le_rfl) le_rfl
    _ = _ := by ring

/-- Ideal-sampling step toward `DDH.multiUserBatchProb_indcpa`, **not** an executable-scheme
endpoint: `multiUserBatchGame` draws user keys and encryption exponents exactly uniformly from
`PMF.uniformOfFintype (ZMod (F.order d))` for an arbitrary `setup : ℕ → PMF F.Desc`. -/
theorem DDH.multiUserBatch_indcpa_ideal {setup : ℕ → PMF F.Desc} {users challenges : ℕ → ℕ}
    (hDDH : F.DDH setup)
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ∀ A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily, A.IsPPT →
      Negligible (fun n => Game.advantage
        (F.multiUserBatchGame setup users challenges A false n)
        (F.multiUserBatchGame setup users challenges A true n)) := by
  intro A hA
  have h0 := hDDH _ (F.isPPT_multiDDHToDDHDistinguisher husers hchallenges
    (MultiUserBatchAdversary.isPPT_batchToMultiDDH husers hchallenges hA false))
  have h1 := hDDH _ (F.isPPT_multiDDHToDDHDistinguisher husers hchallenges
    (MultiUserBatchAdversary.isPPT_batchToMultiDDH husers hchallenges hA true))
  have hord := hDDH.negligible_expected_inv_order
  have husers_poly : PolynomiallyBounded users := husers.polynomiallyBounded
  have hchall_poly : PolynomiallyBounded challenges := hchallenges.polynomiallyBounded
  negligible using F.advantage_multiUserBatchGame_le_ddh setup users challenges A

/-- Uniform strict-PPT IND-CPA security for executable `ProbComp` batch multi-user,
multi-challenge group-element ElGamal (`multiUserBatchProbGame`, sampling keys with `F.sampleExp`
and encrypting with `F.elGamalEncryptProb`) under `F.DDH (PMF.pure ∘ d)`. -/
theorem DDH.multiUserBatchProb_indcpa {d : ℕ → F.Desc} {users challenges : ℕ → ℕ}
    (hDDH : F.DDH (PMF.pure ∘ d))
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ∀ A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily, A.IsPPT →
      Negligible (fun n => Game.advantage
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
        (ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n))) := by
  intro A hA
  have hideal := DDH.multiUserBatch_indcpa_ideal hDDH husers hchallenges A hA
  have husers_poly : PolynomiallyBounded users := husers.polynomiallyBounded
  have hchall_poly : PolynomiallyBounded challenges := hchallenges.polynomiallyBounded
  negligible using F.advantage_multiUserBatchProbGame_le_ideal d users challenges A

end ConcreteAndAsymptotic

end BatchReductions

section AdaptiveDefinitions

variable (F : DecodablePrimeOrderGroupFamily)

/-- Answer one adaptive LR-encryption oracle query `(userIdx, leftMsg, rightMsg)` for `u` users,
returning `encProd encBits encBits (c₁, c₂)` for valid queries and `[]` otherwise. -/
@[expose] noncomputable def adaptiveElGamalReply (u : ℕ) (d : F.Desc)
    (pks : List (F.Carrier d)) (bit : Bool) (w : List Bool) : PMF (List Bool) :=
  match decodeQueryWord w with
  | some qry =>
    if qry.userIdx < u && F.isElem (d, qry.leftMsg) && F.isElem (d, qry.rightMsg) then
      let pk := pks.getD qry.userIdx 0
      let msg := if bit then qry.rightMsg else qry.leftMsg
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        PMF.pure (encProd encBits encBits
          (F.encode d (b • F.generator d), F.add (d, F.encode d (b • pk), msg)))
    else
      PMF.pure []
  | none => PMF.pure []

/-- Query-capped stateful LR-encryption oracle for adaptive multi-user ElGamal (`cnt < q`),
charging every call against `q` and answering with `([], cnt)` once exhausted. -/
@[expose] noncomputable def adaptiveElGamalOracle (u q : ℕ) (d : F.Desc)
    (pks : List (F.Carrier d)) (bit : Bool) (req : Unit × List Bool) (cnt : ℕ) :
    PMF (List Bool × ℕ) :=
  if cnt < q then
    (F.adaptiveElGamalReply u d pks bit req.2).map (·, cnt + 1)
  else
    PMF.pure ([], cnt)

/-- Uncapped memoryless LR-encryption oracle matching `adaptiveElGamalOracle` on adversaries
satisfying `IsQueryBounded q`. -/
@[expose] noncomputable def adaptiveElGamalUncappedOracle (u : ℕ) (d : F.Desc)
    (pks : List (F.Carrier d)) (bit : Bool) (req : Unit × List Bool) : PMF (List Bool) :=
  F.adaptiveElGamalReply u d pks bit req.2

/-- Adaptive LR-oracle multi-user, multi-challenge ElGamal IND-CPA game (`WordOracleComp Unit Bool`)
enforcing at most `challenges n` oracle queries via the stateful counter `cnt`. -/
@[expose] noncomputable def multiUserAdaptiveGame (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → WordOracleComp Unit Bool)
    (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (users n)
  let pks := List.ofFn fun i => α i • F.generator d
  let inp : MultiUserPKInput F.toPrimeOrderGroupFamily := ⟨n, d, pks⟩
  (ProbOracleComp.runWith
    (F.adaptiveElGamalOracle (users n) (challenges n) d pks bit)
    (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily inp)) 0).map Prod.fst

/-- Random-bit guessing version of `multiUserAdaptiveGame`. -/
@[expose] noncomputable def multiUserAdaptiveGuessGame (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → WordOracleComp Unit Bool) (n : ℕ) :
    Game := do
  let b ← PMF.uniformOfFintype Bool
  let r ← F.multiUserAdaptiveGame setup users challenges A b n
  PMF.pure (b == r)

/-- Uncapped memoryless variant of `multiUserAdaptiveGame`. -/
@[expose] noncomputable def multiUserAdaptiveUncappedGame (setup : ℕ → PMF F.Desc)
    (users : ℕ → ℕ) (A : ℕ → List Bool → WordOracleComp Unit Bool)
    (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (users n)
  let pks := List.ofFn fun i => α i • F.generator d
  let inp : MultiUserPKInput F.toPrimeOrderGroupFamily := ⟨n, d, pks⟩
  (ProbOracleComp.runWith
    (fun req (_ : Unit) => (F.adaptiveElGamalUncappedOracle (users n) d pks bit req).map (·, ()))
    (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily inp)) ()).map Prod.fst

/-- Stateful Multi-DDH oracle handler used by `adaptiveToMultiDDH`: answers the `cnt`-th query for
user `i` using the `cnt`-th challenge pair `(x.blocks.getD i (0, [])).2.getD cnt (0, 0)`. -/
@[expose] def adaptiveMultiDDHOracle (users challenges : ℕ → ℕ) (bit : Bool)
    (x : F.MultiDDHInput) (req : Unit × List Bool) : StateT ℕ ProbComp (List Bool) :=
  fun cnt =>
    if cnt < challenges x.secParam then
      match decodeQueryWord req.2 with
      | some qry =>
        if qry.userIdx < users x.secParam &&
            F.isElem (x.groupParameters, qry.leftMsg) &&
            F.isElem (x.groupParameters, qry.rightMsg) then
          let pair := (x.blocks.getD qry.userIdx (0, [])).2.getD cnt (0, 0)
          let msg := if bit then qry.rightMsg else qry.leftMsg
          let reply := encProd encBits encBits
            (F.encode x.groupParameters pair.1,
              F.add (x.groupParameters, F.encode x.groupParameters pair.2, msg))
          pure (reply, cnt + 1)
        else
          pure ([], cnt + 1)
      | none => pure ([], cnt + 1)
    else
      pure ([], cnt)

/-- Multi-DDH distinguisher realizing the tight factor-`1` adaptive LR-oracle reduction
(after [BonehShoup2023], Exercise 10.11, and [BellareBoldyrevaMicali2000]). -/
@[expose] noncomputable def adaptiveToMultiDDH (users challenges : ℕ → ℕ)
    (A : ℕ → List Bool → WordOracleComp Unit Bool) (bit : Bool) :
    F.toPrimeOrderGroupFamily.MultiDDHDistinguisher :=
  fun n d blocks => do
    let pks := blocks.map Prod.fst
    let inp : MultiUserPKInput F.toPrimeOrderGroupFamily := ⟨n, d, pks⟩
    let x : F.MultiDDHInput := ⟨n, d, blocks⟩
    let res ← ((A n (encMultiUserPKInput F.toPrimeOrderGroupFamily inp)).runState
      (F.adaptiveMultiDDHOracle users challenges bit x)).run 0
    return res.1

/-- Executable `ProbComp` adaptive LR-encryption oracle reply for `u` users using
`F.elGamalEncryptProb`, returning `[]` on malformed or out-of-range queries. -/
@[expose] noncomputable def adaptiveElGamalProbReply (u : ℕ) (d : ℕ → F.Desc) (n : ℕ)
    (pks : List (F.Carrier (d n))) (bit : Bool) (w : List Bool) : ProbComp (List Bool) :=
  match decodeQueryWord w with
  | some qry =>
    if qry.userIdx < u && F.isElem (d n, qry.leftMsg) && F.isElem (d n, qry.rightMsg) then
      let pk := encProd F.encDesc encBits (d n, F.encode (d n) (pks.getD qry.userIdx 0))
      let msg := if bit then qry.rightMsg else qry.leftMsg
      F.elGamalEncryptProb (fun _ m => m) d n pk msg
    else
      pure []
  | none => pure []

/-- Query-capped executable `ProbComp` adaptive LR-encryption oracle (`cnt < q`), charging every
call against `q` and answering with `([], cnt)` once exhausted. -/
@[expose] noncomputable def adaptiveElGamalProbOracle (u q : ℕ) (d : ℕ → F.Desc) (n : ℕ)
    (pks : List (F.Carrier (d n))) (bit : Bool) (req : Unit × List Bool) :
    StateT ℕ ProbComp (List Bool) :=
  fun cnt =>
    if cnt < q then do
      let reply ← F.adaptiveElGamalProbReply u d n pks bit req.2
      pure (reply, cnt + 1)
    else
      pure ([], cnt)

/-- Uncapped memoryless executable `ProbComp` adaptive LR-encryption oracle. -/
@[expose] noncomputable def adaptiveElGamalUncappedProbOracle (u : ℕ) (d : ℕ → F.Desc) (n : ℕ)
    (pks : List (F.Carrier (d n))) (bit : Bool) (req : Unit × List Bool) :
    StateT Unit ProbComp (List Bool) :=
  fun _ => do
    let reply ← F.adaptiveElGamalProbReply u d n pks bit req.2
    pure (reply, ())

/-- Executable `ProbComp` query-capped adaptive LR-oracle multi-user, multi-challenge ElGamal
IND-CPA game sampling user keys with `F.sampleExp` and encrypting via `F.elGamalEncryptProb`. -/
@[expose] noncomputable def multiUserAdaptiveProbGame (d : ℕ → F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → WordOracleComp Unit Bool)
    (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let α ← OracleComp.replicate (users n) (F.sampleExp n (d n))
  let pks := α.map fun a => (a : ZMod (F.order (d n))) • F.generator (d n)
  let inp : MultiUserPKInput F.toPrimeOrderGroupFamily := ⟨n, d n, pks⟩
  let res ← ((A n (encMultiUserPKInput F.toPrimeOrderGroupFamily inp)).runState
    (F.adaptiveElGamalProbOracle (users n) (challenges n) d n pks bit)).run 0
  return res.1

/-- Executable `ProbComp` uncapped adaptive LR-oracle multi-user, multi-challenge ElGamal IND-CPA
game sampling user keys with `F.sampleExp` and encrypting via `F.elGamalEncryptProb`. -/
@[expose] noncomputable def multiUserAdaptiveUncappedProbGame (d : ℕ → F.Desc) (users : ℕ → ℕ)
    (A : ℕ → List Bool → WordOracleComp Unit Bool) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let α ← OracleComp.replicate (users n) (F.sampleExp n (d n))
  let pks := α.map fun a => (a : ZMod (F.order (d n))) • F.generator (d n)
  let inp : MultiUserPKInput F.toPrimeOrderGroupFamily := ⟨n, d n, pks⟩
  let res ← ((A n (encMultiUserPKInput F.toPrimeOrderGroupFamily inp)).runState
    (F.adaptiveElGamalUncappedProbOracle (users n) d n pks bit)).run ()
  return res.1

end AdaptiveDefinitions

section AdaptiveReductions

variable {F : DecodablePrimeOrderGroupFamily}

private abbrev RawDDHArgs (F : PrimeOrderGroupFamily) : Type :=
  ℕ × F.Desc × List (List Bool × List (List Bool × List Bool))

private def encRawDDHArgs (F : PrimeOrderGroupFamily) : RawDDHArgs F ↪ List Bool :=
  encProd encUnary (encProd F.encDesc
    (encList (encProd encBits (encList (encProd encBits encBits)))))

private def multiDDHToRaw (F : PrimeOrderGroupFamily) (x : F.MultiDDHInput) : RawDDHArgs F :=
  (x.secParam, x.groupParameters, x.blocks.map fun b =>
    (F.encode x.groupParameters b.1,
      b.2.map fun pr => (F.encode x.groupParameters pr.1, F.encode x.groupParameters pr.2)))

private theorem computableInPolyTime_multiDDHToRaw (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (multiDDHToRaw F) F.encMultiDDHInput (encRawDDHArgs F) :=
  ComputableInPolyTime.of_eq fun x => by
    simp [multiDDHToRaw, encRawDDHArgs, F.encMultiDDHInput_apply, encProd_apply,
      F.encList_encMultiDDHBlock]

private def rawAdaptiveMultiDDHOracle (F : DecodablePrimeOrderGroupFamily)
    (users challenges : ℕ → ℕ) (bit : Bool)
    (call : RawDDHArgs F.toPrimeOrderGroupFamily × (Unit × List Bool) × ℕ) :
    List Bool × ℕ :=
  match call with
  | ((n, d, rawBlocks), (_, reqWord), cnt) =>
    if cnt < challenges n then
      let oq := decodeQueryWord reqWord
      let qry := oq.getD ⟨0, [], []⟩
      if oq.isSome && decide (qry.userIdx < users n) &&
          F.isElem (d, qry.leftMsg) && F.isElem (d, qry.rightMsg) then
        let zeroWord := F.smul (d, 0, F.encode d (F.generator d))
        let block := (rawBlocks[qry.userIdx]?).getD (zeroWord, [])
        let pair := (block.2[cnt]?).getD (zeroWord, zeroWord)
        let msg := if bit then qry.rightMsg else qry.leftMsg
        (encProd encBits encBits (pair.1, F.add (d, pair.2, msg)), cnt + 1)
      else
        ([], cnt + 1)
    else
      ([], cnt)

private theorem adaptiveMultiDDHOracle_eq_raw (F : DecodablePrimeOrderGroupFamily)
    (users challenges : ℕ → ℕ) (bit : Bool) (x : F.MultiDDHInput)
    (req : Unit × List Bool) (cnt : ℕ) :
    F.adaptiveMultiDDHOracle users challenges bit x req cnt =
      pure (rawAdaptiveMultiDDHOracle F users challenges bit
        (multiDDHToRaw F.toPrimeOrderGroupFamily x, req, cnt)) := by
  unfold adaptiveMultiDDHOracle rawAdaptiveMultiDDHOracle multiDDHToRaw
  dsimp only
  have hzero : F.smul (x.groupParameters, 0, F.encode x.groupParameters
      (F.generator x.groupParameters)) = F.encode x.groupParameters 0 := by
    rw [F.smul_encode, Nat.cast_zero, zero_smul]
  by_cases hcnt : cnt < challenges x.secParam
  · simp only [hcnt, ↓reduceIte]
    cases decodeQueryWord req.2 with
    | none => simp
    | some qry =>
      simp only [Option.isSome_some, Bool.true_and, Option.getD_some]
      by_cases hguard : (qry.userIdx < users x.secParam &&
          F.isElem (x.groupParameters, qry.leftMsg) &&
          F.isElem (x.groupParameters, qry.rightMsg)) = true
      · have hpair :
            (((x.blocks.map fun b => (F.encode x.groupParameters b.1,
              b.2.map fun pr => (F.encode x.groupParameters pr.1,
                F.encode x.groupParameters pr.2)))[qry.userIdx]?).getD
              (F.encode x.groupParameters 0, [])).2[cnt]?.getD
              (F.encode x.groupParameters 0, F.encode x.groupParameters 0) =
              (F.encode x.groupParameters
                ((x.blocks.getD qry.userIdx (0, [])).2.getD cnt (0, 0)).1,
                F.encode x.groupParameters
                  ((x.blocks.getD qry.userIdx (0, [])).2.getD cnt (0, 0)).2) := by
          rw [List.getElem?_map, List.getD_eq_getElem?_getD]
          cases hbi : x.blocks[qry.userIdx]? with
          | none => simp [hbi]
          | some b =>
            simp only [Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD,
              List.getElem?_map]
            cases hpi : b.2[cnt]? <;> simp [hbi, hpi]
        simp only [hguard, ↓reduceIte, hzero, hpair]
      · have hgf : (qry.userIdx < users x.secParam &&
            F.isElem (x.groupParameters, qry.leftMsg) &&
            F.isElem (x.groupParameters, qry.rightMsg)) = false :=
          Bool.eq_false_iff.mpr hguard
        simp only [hgf, Bool.false_eq_true, ↓reduceIte]
  · simp [hcnt]

private theorem computableInPolyTime_rawAdaptiveValid (F : DecodablePrimeOrderGroupFamily)
    {users : ℕ → ℕ} (husers : ComputableInPolyTime users encUnary encUnary) :
    ComputableInPolyTime
      (fun call : RawDDHArgs F.toPrimeOrderGroupFamily × (Unit × List Bool) × ℕ =>
        let oq := decodeQueryWord call.2.1.2
        let qry := oq.getD ⟨0, [], []⟩
        oq.isSome && decide (qry.userIdx < users call.1.1) &&
          F.isElem (call.1.2.1, qry.leftMsg) && F.isElem (call.1.2.1, qry.rightMsg))
      (encProd (encRawDDHArgs F.toPrimeOrderGroupFamily)
        (encProd (encProd encUnit encBits) encUnary))
      encBool := by
  let encCall := encProd (encRawDDHArgs F.toPrimeOrderGroupFamily)
    (encProd (encProd encUnit encBits) encUnary)
  have hn : ComputableInPolyTime (fun p : _ => p.1.1) encCall encUnary := by fun_prop
  have hd : ComputableInPolyTime (fun p : _ => p.1.2.1) encCall F.encDesc := by fun_prop
  have hreq : ComputableInPolyTime (fun p : _ => p.2.1.2) encCall encBits := by fun_prop
  have hoq : ComputableInPolyTime (fun p => decodeQueryWord p.2.1.2) encCall
      (encSilentOption encMultiUserChallengeQuery) :=
    computableInPolyTime_decodeQueryWord.comp hreq
  have hqry : ComputableInPolyTime (fun p => (decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩)
      encCall encMultiUserChallengeQuery :=
    ComputableInPolyTime.optionGetDWithInput hoq
      (ComputableInPolyTime.const (⟨0, [], []⟩ : MultiUserChallengeQuery))
  have hu_bin : ComputableInPolyTime (fun p => users p.1.1) encCall encNat :=
    ComputableInPolyTime.unary_to_binary.comp (husers.comp hn)
  have hlt := ComputableInPolyTime.binary_lt'
    (by fun_prop : ComputableInPolyTime
      (fun p => ((decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩).userIdx) encCall encNat) hu_bin
  have his := ComputableInPolyTime.optionIsSome hoq
  have he1 : ComputableInPolyTime
      (fun p => F.isElem (p.1.2.1, ((decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩).leftMsg))
      encCall encBool := F.computableInPolyTime_isElem.comp (by fun_prop)
  have he2 : ComputableInPolyTime
      (fun p => F.isElem (p.1.2.1, ((decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩).rightMsg))
      encCall encBool := F.computableInPolyTime_isElem.comp (by fun_prop)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp ((ComputableInPolyTime.bool_and.comp
      (his.prod hlt)).prod he1)).prod he2)

private theorem computableInPolyTime_rawAdaptiveReply (F : DecodablePrimeOrderGroupFamily)
    (bit : Bool) :
    ComputableInPolyTime
      (fun call : RawDDHArgs F.toPrimeOrderGroupFamily × (Unit × List Bool) × ℕ =>
        let qry := (decodeQueryWord call.2.1.2).getD ⟨0, [], []⟩
        let zeroWord := F.smul (call.1.2.1, 0, F.encode call.1.2.1 (F.generator call.1.2.1))
        let block := (call.1.2.2[qry.userIdx]?).getD (zeroWord, [])
        let pair := (block.2[call.2.2]?).getD (zeroWord, zeroWord)
        let msg := if bit then qry.rightMsg else qry.leftMsg
        encProd encBits encBits (pair.1, F.add (call.1.2.1, pair.2, msg)))
      (encProd (encRawDDHArgs F.toPrimeOrderGroupFamily)
        (encProd (encProd encUnit encBits) encUnary))
      encBits := by
  let encCall := encProd (encRawDDHArgs F.toPrimeOrderGroupFamily)
    (encProd (encProd encUnit encBits) encUnary)
  have hd : ComputableInPolyTime (fun p : _ => p.1.2.1) encCall F.encDesc := by fun_prop
  have hraw : ComputableInPolyTime (fun p : _ => p.1.2.2) encCall
      (encList (encProd encBits (encList (encProd encBits encBits)))) := by fun_prop
  have hcnt : ComputableInPolyTime (fun p : _ => p.2.2) encCall encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hqry : ComputableInPolyTime
      (fun p : _ => (decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩)
      encCall encMultiUserChallengeQuery :=
    ComputableInPolyTime.optionGetDWithInput
      (computableInPolyTime_decodeQueryWord.comp (by fun_prop))
      (ComputableInPolyTime.const (⟨0, [], []⟩ : MultiUserChallengeQuery))
  have hzero : ComputableInPolyTime
      (fun p : _ => F.smul (p.1.2.1, 0, F.encode p.1.2.1 (F.generator p.1.2.1)))
      encCall encBits := by fun_prop
  have hblock : ComputableInPolyTime
      (fun p : _ => (p.1.2.2[(decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩ |>.userIdx]?).getD
        (F.smul (p.1.2.1, 0, F.encode p.1.2.1 (F.generator p.1.2.1)), []))
      encCall (encProd encBits (encList (encProd encBits encBits))) :=
    ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.listGetElem?_binary_with hraw (by fun_prop))
      (hzero.prod (ComputableInPolyTime.const []))
  have hpair : ComputableInPolyTime
      (fun p : _ =>
        (((p.1.2.2[(decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩ |>.userIdx]?).getD
          (F.smul (p.1.2.1, 0, F.encode p.1.2.1 (F.generator p.1.2.1)), [])).2[p.2.2]?).getD
          (F.smul (p.1.2.1, 0, F.encode p.1.2.1 (F.generator p.1.2.1)),
            F.smul (p.1.2.1, 0, F.encode p.1.2.1 (F.generator p.1.2.1))))
      encCall (encProd encBits encBits) :=
    ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.listGetElem?_binary_with
        ((ComputableInPolyTime.snd _ _).comp hblock) hcnt)
      (hzero.prod hzero)
  have hmsg : ComputableInPolyTime
      (fun p : _ => if bit then ((decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩).rightMsg else
        ((decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩).leftMsg)
      encCall encBits := by
    cases bit <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> fun_prop
  have hadd : ComputableInPolyTime
      (fun p : _ => F.add (p.1.2.1,
        ((((p.1.2.2[(decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩ |>.userIdx]?).getD
          (F.smul (p.1.2.1, 0, F.encode p.1.2.1 (F.generator p.1.2.1)), [])).2[p.2.2]?).getD
          (F.smul (p.1.2.1, 0, F.encode p.1.2.1 (F.generator p.1.2.1)),
            F.smul (p.1.2.1, 0, F.encode p.1.2.1 (F.generator p.1.2.1)))).2,
        if bit then ((decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩).rightMsg else
          ((decodeQueryWord p.2.1.2).getD ⟨0, [], []⟩).leftMsg))
      encCall encBits :=
    F.computableInPolyTime_add.comp
      (hd.prod (((ComputableInPolyTime.snd _ _).comp hpair).prod hmsg))
  exact ComputableInPolyTime.encoding_comp
    (((ComputableInPolyTime.fst _ _).comp hpair).prod hadd)

private theorem computableInPolyTime_adaptiveMultiDDHOracle (F : DecodablePrimeOrderGroupFamily)
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) (bit : Bool) :
    ComputableInPolyTime
      (fun call : F.MultiDDHInput × (Unit × List Bool) × ℕ =>
        rawAdaptiveMultiDDHOracle F users challenges bit
          (multiDDHToRaw F.toPrimeOrderGroupFamily call.1, call.2.1, call.2.2))
      (encHandlerCall F.encMultiDDHInput encUnit encUnary)
      (encProd encBits encUnary) := by
  let encRaw := encProd (encRawDDHArgs F.toPrimeOrderGroupFamily)
    (encProd (encProd encUnit encBits) encUnary)
  have hprep : ComputableInPolyTime
      (fun call : F.MultiDDHInput × (Unit × List Bool) × ℕ =>
        (multiDDHToRaw F.toPrimeOrderGroupFamily call.1, call.2.1, call.2.2))
      (encHandlerCall F.encMultiDDHInput encUnit encUnary) encRaw :=
    ((computableInPolyTime_multiDDHToRaw F.toPrimeOrderGroupFamily).comp
      (ComputableInPolyTime.fst F.encMultiDDHInput
        (encProd (encProd encUnit encBits) encUnary))).prod
      (ComputableInPolyTime.snd F.encMultiDDHInput
        (encProd (encProd encUnit encBits) encUnary))
  have hcnt_lt : ComputableInPolyTime
      (fun p : RawDDHArgs F.toPrimeOrderGroupFamily × (Unit × List Bool) × ℕ =>
        decide (p.2.2 < challenges p.1.1))
      encRaw encBool :=
    ComputableInPolyTime.unary_lt' (by fun_prop) (hchallenges.comp (by fun_prop))
  have hval := computableInPolyTime_rawAdaptiveValid F husers
  have hrep := computableInPolyTime_rawAdaptiveReply F bit
  have hcnt_raw : ComputableInPolyTime
      (fun p : RawDDHArgs F.toPrimeOrderGroupFamily × (Unit × List Bool) × ℕ => p.2.2)
      encRaw encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd
      (encRawDDHArgs F.toPrimeOrderGroupFamily) (encProd (encProd encUnit encBits) encUnary))
  have hsucc : ComputableInPolyTime
      (fun p : RawDDHArgs F.toPrimeOrderGroupFamily × (Unit × List Bool) × ℕ => p.2.2 + 1)
      encRaw encUnary :=
    ComputableInPolyTime.unary_add.comp
      (hcnt_raw.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
  have hbranch := hval.ite' (hrep.prod hsucc)
    ((ComputableInPolyTime.const []).prod hsucc)
  have hfull := hcnt_lt.ite' hbranch ((ComputableInPolyTime.const []).prod hcnt_raw)
  have hraw_full : ComputableInPolyTime
      (rawAdaptiveMultiDDHOracle F users challenges bit)
      encRaw (encProd encBits encUnary) := by
    refine hfull.of_enc_eq fun p => congrArg (encProd encBits encUnary) ?_
    cases p with
    | mk rd rest =>
      cases rd with | mk n drb => cases drb with | mk d rb =>
      cases rest with | mk req cnt => cases req with | mk u rw =>
      by_cases hc : cnt < challenges n
      · by_cases hg : ((decodeQueryWord rw).isSome &&
            decide (((decodeQueryWord rw).getD ⟨0, [], []⟩).userIdx < users n) &&
            F.isElem (d, ((decodeQueryWord rw).getD ⟨0, [], []⟩).leftMsg) &&
            F.isElem (d, ((decodeQueryWord rw).getD ⟨0, [], []⟩).rightMsg)) = true
        · simp [rawAdaptiveMultiDDHOracle, hc, hg]
        · have hgf : ((decodeQueryWord rw).isSome &&
              decide (((decodeQueryWord rw).getD ⟨0, [], []⟩).userIdx < users n) &&
              F.isElem (d, ((decodeQueryWord rw).getD ⟨0, [], []⟩).leftMsg) &&
              F.isElem (d, ((decodeQueryWord rw).getD ⟨0, [], []⟩).rightMsg)) = false :=
            Bool.eq_false_iff.mpr hg
          simp [rawAdaptiveMultiDDHOracle, hc, hgf]
      · simp [rawAdaptiveMultiDDHOracle, hc]
  exact hraw_full.comp hprep

private theorem adaptiveMultiDDHOracle_preserve (F : DecodablePrimeOrderGroupFamily)
    (users challenges : ℕ → ℕ) (bit : Bool) (c k : ℕ)
    (hlen : ∀ d : F.Desc, ∀ y : F.Carrier d,
      (F.encode d y).length ≤ c * ((F.encDesc d).length + 1) ^ k)
    (x : F.MultiDDHInput) (req : Unit × List Bool) (cnt : ℕ)
    (hinv : cnt ≤ challenges x.secParam) :
    ∀ result ∈ (ProbComp.eval
        (F.adaptiveMultiDDHOracle users challenges bit x req cnt)).support,
      result.2 ≤ challenges x.secParam ∧
        result.1.length ≤ 3 * (c * ((F.encDesc x.groupParameters).length + 1) ^ k) + 2 ∧
        (encUnary result.2).length ≤
          (encUnary cnt).length +
            (3 * (c * ((F.encDesc x.groupParameters).length + 1) ^ k) + 2) := by
  intro result hres
  unfold adaptiveMultiDDHOracle at hres
  dsimp only at hres
  by_cases hcnt : cnt < challenges x.secParam
  · cases hdec : decodeQueryWord req.2 with
    | none =>
      simp only [hcnt, ite_true, hdec, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
      subst hres
      exact ⟨hcnt, Nat.zero_le _, by simp only [encUnary_apply, List.length_replicate]; omega⟩
    | some qry =>
      by_cases hguard : (qry.userIdx < users x.secParam &&
          F.isElem (x.groupParameters, qry.leftMsg) &&
          F.isElem (x.groupParameters, qry.rightMsg)) = true
      · simp only [hcnt, ite_true, hdec, hguard, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hres
        subst hres
        refine ⟨hcnt, ?_, by simp only [encUnary_apply, List.length_replicate]; omega⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
        have hm : F.isElem (x.groupParameters, if bit then qry.rightMsg else qry.leftMsg) =
            true := by cases bit <;> simp [hguard]
        obtain ⟨m, hm_eq⟩ := elemGuard_eq_encode F x.groupParameters _ hm
        set pair := (x.blocks.getD qry.userIdx (0, [])).2.getD cnt (0, 0)
        have h1 := hlen x.groupParameters pair.1
        have h2 : (F.add (x.groupParameters, F.encode x.groupParameters pair.2,
            if bit then qry.rightMsg else qry.leftMsg)).length ≤
            c * ((F.encDesc x.groupParameters).length + 1) ^ k := by
          rw [hm_eq, F.add_encode]
          exact hlen x.groupParameters (pair.2 + m • F.generator x.groupParameters)
        simp only [encProd_apply, List.length_append, length_delimit, encBits_apply]
        omega
      · have hgf : (qry.userIdx < users x.secParam && F.isElem (x.groupParameters, qry.leftMsg) &&
            F.isElem (x.groupParameters, qry.rightMsg)) = false := Bool.eq_false_iff.mpr hguard
        simp only [hcnt, ite_true, hdec, hgf, Bool.false_eq_true, ite_false, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hres
        subst hres
        exact ⟨hcnt, Nat.zero_le _, by simp only [encUnary_apply, List.length_replicate]; omega⟩
  · simp only [hcnt, ite_false, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    subst hres
    exact ⟨hinv, Nat.zero_le _, by simp only [encUnary_apply, List.length_replicate]; omega⟩

/-- Concrete polynomial-time multi-DDH reduction efficiency witness for `adaptiveToMultiDDH`. -/
theorem isPPT_adaptiveToMultiDDH {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary)
    {A : ℕ → List Bool → WordOracleComp Unit Bool} (hA : IsOraclePPT encBool A) (bit : Bool) :
    (F.adaptiveToMultiDDH users challenges A bit).IsPPT := by
  obtain ⟨c, k, hlen⟩ := F.exists_length_encode_le
  let resources : F.MultiDDHInput → List Bool → ℕ :=
    fun x _ => 3 * (c * ((F.encDesc x.groupParameters).length + 1) ^ k) + 2
  have hprepare : ComputableInPolyTime
      (fun x : F.MultiDDHInput =>
        (x.secParam, encMultiUserPKInput F.toPrimeOrderGroupFamily (batchPKInput F x)))
      F.encMultiDDHInput (encProd encUnary encBits) := by
    have hp1 : ComputableInPolyTime (fun x : F.MultiDDHInput => x.secParam)
        F.encMultiDDHInput encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        (computableInPolyTime_multiDDHToRaw F.toPrimeOrderGroupFamily)
    have hp2 : ComputableInPolyTime
        (fun x : F.MultiDDHInput =>
          encMultiUserPKInput F.toPrimeOrderGroupFamily (batchPKInput F x))
        F.encMultiDDHInput encBits :=
      (ComputableInPolyTime.of_eq (encIn := encMultiUserPKInput F.toPrimeOrderGroupFamily)
        (encOut := encBits) fun _ => rfl).comp (computableInPolyTime_batchPKInput F)
    exact hp1.prod hp2
  have horacle : IsPPTOn (encHandlerCall F.encMultiDDHInput encUnit encUnary)
      (encProd encBits encUnary)
      (fun call => F.adaptiveMultiDDHOracle users challenges bit call.1 call.2.1 call.2.2) :=
    (computableInPolyTime_adaptiveMultiDDHOracle F husers hchallenges bit).isPPTOn.congr
      fun call => by rw [adaptiveMultiDDHOracle_eq_raw]
  have hinitial : ComputableInPolyTime (fun _ : F.MultiDDHInput => 0)
      F.encMultiDDHInput encUnary := ComputableInPolyTime.const 0
  have hresources : ComputableInPolyTime
      (fun pair : F.MultiDDHInput × List Bool => resources pair.1 pair.2)
      (encProd F.encMultiDDHInput encBits) encUnary := by
    open Turing.MultiTapeTM.ComputableInPolyTime in
    have hdLen : ComputableInPolyTime
        (fun pair : F.MultiDDHInput × List Bool => (F.encDesc pair.1.groupParameters).length)
        (encProd F.encMultiDDHInput encBits) encUnary :=
      (encoding_length F.encDesc).comp ((fst _ _).comp ((snd _ _).comp
        ((computableInPolyTime_multiDDHToRaw F.toPrimeOrderGroupFamily).comp (fst _ _))))
    exact unary_add' (unary_mul' (const 3) (unary_mul' (const c)
      ((unary_pow k).comp (unary_add' hdLen (const 1))))) (const 2)
  have hrun := hA.isPPTOn_runState hprepare horacle hinitial
    (fun x cnt => cnt ≤ challenges x.secParam) (fun _ => Nat.zero_le _) hresources
    (adaptiveMultiDDHOracle_preserve F users challenges bit c k hlen)
  refine (MultiDDHDistinguisher.isPPT_iff _).mpr
    ((hrun.map (ComputableInPolyTime.fst encBool encUnary)).congr fun x => ?_)
  simp [adaptiveToMultiDDH, batchPKInput, ProbComp.eval_map]

private theorem ofFn_getD_lt {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) {i : ℕ}
    (hi : i < n) : (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem runWith_adaptiveMultiDDH_blocks_congr (users challenges : ℕ → ℕ) (bit : Bool)
    (n : ℕ) (d : F.Desc)
    (bl1 bl2 : List (F.Carrier d × List (F.Carrier d × F.Carrier d)))
    (cnt : ℕ)
    (hagree : ∀ i s, cnt ≤ s → (bl1.getD i (0, [])).2.getD s (0, 0) =
      (bl2.getD i (0, [])).2.getD s (0, 0))
    (p : WordOracleComp Unit Bool) :
    ∀ s, cnt ≤ s →
      (ProbOracleComp.runWith (fun req st =>
        ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, bl1⟩ req st)) p s) =
      (ProbOracleComp.runWith (fun req st =>
        ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, bl2⟩ req st)) p s) := by
  induction p using ProbOracleComp.induction with
  | pure a =>
    intro s _; simp [ProbOracleComp.runWith_pure]
  | sample_bind m cont ih =>
    intro s hs
    simp only [ProbOracleComp.runWith_sample_bind]
    congr 1; funext a; exact ih a s hs
  | query_bind q cont ih =>
    intro s hs
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    by_cases hlt : s < challenges n
    · cases hdec : decodeQueryWord q.2 with
      | none =>
        have h1 : ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, bl1⟩ q s) =
            PMF.pure ([], s + 1) := by simp [adaptiveMultiDDHOracle, hlt, hdec]
        have h2 : ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, bl2⟩ q s) =
            PMF.pure ([], s + 1) := by simp [adaptiveMultiDDHOracle, hlt, hdec]
        rw [h1, h2, PMF.pure_bind, PMF.pure_bind]
        exact ih [] (s + 1) (by omega)
      | some qry =>
        by_cases hguard : (qry.userIdx < users n && F.isElem (d, qry.leftMsg) &&
            F.isElem (d, qry.rightMsg)) = true
        · have h1 : ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, bl1⟩ q s) =
              PMF.pure (encProd encBits encBits
                (F.encode d ((bl1.getD qry.userIdx (0, [])).2.getD s (0, 0)).1,
                  F.add (d, F.encode d ((bl1.getD qry.userIdx (0, [])).2.getD s (0, 0)).2,
                    if bit then qry.rightMsg else qry.leftMsg)), s + 1) := by
            simp [adaptiveMultiDDHOracle, hlt, hdec, hguard]
          have h2 : ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, bl2⟩ q s) =
              PMF.pure (encProd encBits encBits
                (F.encode d ((bl2.getD qry.userIdx (0, [])).2.getD s (0, 0)).1,
                  F.add (d, F.encode d ((bl2.getD qry.userIdx (0, [])).2.getD s (0, 0)).2,
                    if bit then qry.rightMsg else qry.leftMsg)), s + 1) := by
            simp [adaptiveMultiDDHOracle, hlt, hdec, hguard]
          rw [h1, h2, PMF.pure_bind, PMF.pure_bind, hagree qry.userIdx s hs]
          exact ih _ (s + 1) (by omega)
        · have hgf : (qry.userIdx < users n && F.isElem (d, qry.leftMsg) &&
              F.isElem (d, qry.rightMsg)) = false := Bool.eq_false_iff.mpr hguard
          have h1 : ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, bl1⟩ q s) =
              PMF.pure ([], s + 1) := by simp [adaptiveMultiDDHOracle, hlt, hdec, hgf]
          have h2 : ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, bl2⟩ q s) =
              PMF.pure ([], s + 1) := by simp [adaptiveMultiDDHOracle, hlt, hdec, hgf]
          rw [h1, h2, PMF.pure_bind, PMF.pure_bind]
          exact ih [] (s + 1) (by omega)
    · have h1 : ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, bl1⟩ q s) =
          PMF.pure ([], s) := by simp [adaptiveMultiDDHOracle, hlt]
      have h2 : ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, bl2⟩ q s) =
          PMF.pure ([], s) := by simp [adaptiveMultiDDHOracle, hlt]
      rw [h1, h2, PMF.pure_bind, PMF.pure_bind]
      exact ih [] s hs

private noncomputable def realDDHBlocks (F : PrimeOrderGroupFamily) (u q : ℕ) (d : F.Desc)
    (α : Fin u → ZMod (F.order d)) (β : Fin u × Fin q → ZMod (F.order d)) :
    List (F.Carrier d × List (F.Carrier d × F.Carrier d)) :=
  List.ofFn fun i : Fin u =>
    (α i • F.generator d, List.ofFn fun j : Fin q =>
      (β (i, j) • F.generator d, (α i * β (i, j)) • F.generator d))

private noncomputable def randDDHBlocks (F : PrimeOrderGroupFamily) (u q : ℕ) (d : F.Desc)
    (α : Fin u → ZMod (F.order d)) (β γ : Fin u × Fin q → ZMod (F.order d)) :
    List (F.Carrier d × List (F.Carrier d × F.Carrier d)) :=
  List.ofFn fun i : Fin u =>
    (α i • F.generator d, List.ofFn fun j : Fin q =>
      (β (i, j) • F.generator d, γ (i, j) • F.generator d))

private theorem ofFn_blocks_agree_update_lt (F : PrimeOrderGroupFamily) (u q : ℕ) (d : F.Desc)
    (α : Fin u → ZMod (F.order d)) (f₁ f₂ : Fin u × Fin q → ZMod (F.order d))
    (g₁ g₂ : Fin u → Fin q → ZMod (F.order d) → F.Carrier d × F.Carrier d)
    (idx₀ : Fin u × Fin q)
    (hagree_fn : ∀ i j, j ≠ idx₀.2 → g₁ i j (f₁ (i, j)) = g₂ i j (f₂ (i, j))) :
    ∀ i s, idx₀.2.val + 1 ≤ s →
      ((List.ofFn fun a : Fin u =>
          (α a • F.generator d, List.ofFn fun j : Fin q => g₁ a j (f₁ (a, j)))).getD
        i (0, [])).2.getD s (0, 0) =
      ((List.ofFn fun a : Fin u =>
          (α a • F.generator d, List.ofFn fun j : Fin q => g₂ a j (f₂ (a, j)))).getD
        i (0, [])).2.getD s (0, 0) := by
  intro i s hs
  by_cases hi : i < u
  · by_cases hs' : s < q
    · rw [ofFn_getD_lt _ _ hi, ofFn_getD_lt _ _ hs',
        ofFn_getD_lt _ _ hi, ofFn_getD_lt _ _ hs']
      have hne : (⟨s, hs'⟩ : Fin q) ≠ idx₀.2 := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      exact hagree_fn ⟨i, hi⟩ ⟨s, hs'⟩ hne
    · rw [ofFn_getD_lt _ _ hi, ofFn_getD_lt _ _ hi]
      simp [List.getD_eq_getElem?_getD, Nat.le_of_not_lt hs']
  · simp [List.getD_eq_getElem?_getD, Nat.le_of_not_lt hi]

private theorem adaptiveMultiDDHOracle_real_valid_eval (users challenges : ℕ → ℕ)
    (bit : Bool) (n : ℕ) (d : F.Desc) (α : Fin (users n) → ZMod (F.order d))
    (q : Unit × List Bool) (qry : MultiUserChallengeQuery) (cnt : ℕ)
    (hu : qry.userIdx < users n) (hcnt : cnt < challenges n)
    (hdec : decodeQueryWord q.2 = some qry)
    (hguard : (qry.userIdx < users n && F.isElem (d, qry.leftMsg) &&
      F.isElem (d, qry.rightMsg)) = true)
    (β : Fin (users n) × Fin (challenges n) → ZMod (F.order d)) :
    let pk := (List.ofFn fun i => α i • F.generator d).getD qry.userIdx 0
    let msg := if bit then qry.rightMsg else qry.leftMsg
    let b := β (⟨qry.userIdx, hu⟩, ⟨cnt, hcnt⟩)
    ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
      ⟨n, d, realDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β⟩ q cnt) =
      PMF.pure (encProd encBits encBits
        (F.encode d (b • F.generator d), F.add (d, F.encode d (b • pk), msg)), cnt + 1) := by
  dsimp only
  simp only [adaptiveMultiDDHOracle, hcnt, ite_true, hdec, hguard, ProbComp.eval_pure]
  have hget : ((realDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β).getD
      qry.userIdx (0, [])).2.getD cnt (0, 0) =
      (β (⟨qry.userIdx, hu⟩, ⟨cnt, hcnt⟩) • F.generator d,
        (α ⟨qry.userIdx, hu⟩ * β (⟨qry.userIdx, hu⟩, ⟨cnt, hcnt⟩)) • F.generator d) := by
    unfold realDDHBlocks
    rw [ofFn_getD_lt _ _ hu]
    exact ofFn_getD_lt _ _ hcnt
  simp only [hget, ofFn_getD_lt _ _ hu]
  congr 3
  rw [mul_comm, mul_smul]

private theorem runWith_adaptiveMultiDDH_real_valid_step (users challenges : ℕ → ℕ)
    (bit : Bool) (n : ℕ) (d : F.Desc) (α : Fin (users n) → ZMod (F.order d))
    (q : Unit × List Bool) (qry : MultiUserChallengeQuery)
    (cont : List Bool → WordOracleComp Unit Bool) (cnt : ℕ)
    (hcnt : cnt < challenges n) (hdec : decodeQueryWord q.2 = some qry)
    (hguard : (qry.userIdx < users n && F.isElem (d, qry.leftMsg) &&
      F.isElem (d, qry.rightMsg)) = true)
    (ih : ∀ a cnt',
      ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
        fun β =>
          (ProbOracleComp.runWith (fun req st =>
            ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
              ⟨n, d, realDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β⟩
              req st)) (cont a) cnt').map Prod.fst) =
      (ProbOracleComp.runWith (F.adaptiveElGamalOracle (users n) (challenges n) d
        (List.ofFn fun i => α i • F.generator d) bit) (cont a) cnt').map Prod.fst) :
    ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
      fun β =>
        (ProbOracleComp.runWith (fun req st =>
          ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
            ⟨n, d, realDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β⟩
            req st)) (ProbOracleComp.query q >>= cont) cnt).map Prod.fst) =
    (ProbOracleComp.runWith (F.adaptiveElGamalOracle (users n) (challenges n) d
      (List.ofFn fun i => α i • F.generator d) bit)
      (ProbOracleComp.query q >>= cont) cnt).map Prod.fst := by
  have hu : qry.userIdx < users n := (Bool.and_eq_true _ _ ▸ (Bool.and_eq_true _ _ ▸ hguard).1).1 |>
    of_decide_eq_true
  let idx₀ : Fin (users n) × Fin (challenges n) := (⟨qry.userIdx, hu⟩, ⟨cnt, hcnt⟩)
  let pk := (List.ofFn fun i => α i • F.generator d).getD qry.userIdx 0
  let msg := if bit then qry.rightMsg else qry.leftMsg
  let reply : ZMod (F.order d) → List Bool := fun b =>
    encProd encBits encBits (F.encode d (b • F.generator d), F.add (d, F.encode d (b • pk), msg))
  have hstep := fun β => adaptiveMultiDDHOracle_real_valid_eval users challenges bit n d α q qry
    cnt hu hcnt hdec hguard β
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep,
    adaptiveElGamalOracle, adaptiveElGamalReply, hcnt, ite_true, hdec, hguard, pmf_norm]
  have heq_rhs :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        (ProbOracleComp.runWith (F.adaptiveElGamalOracle (users n) (challenges n) d
          (List.ofFn fun i => α i • F.generator d) bit)
          (cont (reply b)) (cnt + 1)).map Prod.fst) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
          fun β =>
            (ProbOracleComp.runWith (fun req st =>
              ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
                ⟨n, d, realDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β⟩
                req st)) (cont (reply b)) (cnt + 1)).map Prod.fst :=
    congrArg _ (funext fun b => (ih (reply b) (cnt + 1)).symm)
  change _ = (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
    (ProbOracleComp.runWith (F.adaptiveElGamalOracle (users n) (challenges n) d
      (List.ofFn fun i => α i • F.generator d) bit) (cont (reply b)) (cnt + 1)).map Prod.fst
  rw [heq_rhs, PMF.bind_comm, ← PMF.uniformOfFintype_bind_bind_adaptiveUpdate
    (fun _ => idx₀) (fun _ _ => rfl)]
  refine congrArg _ (funext fun β => congrArg _ (funext fun b => ?_))
  simp only [Function.update_self, reply, pk, msg, idx₀]
  refine congrArg (PMF.map Prod.fst) ?_
  unfold realDDHBlocks
  exact runWith_adaptiveMultiDDH_blocks_congr users challenges bit n d _ _ (cnt + 1)
    (ofFn_blocks_agree_update_lt F.toPrimeOrderGroupFamily (users n) (challenges n) d α
      (Function.update β idx₀ b) β
      (fun a _ v => (v • F.generator d, (α a * v) • F.generator d))
      (fun a _ v => (v • F.generator d, (α a * v) • F.generator d))
      idx₀ fun i j hj => by
        rw [Function.update_of_ne (fun h => hj (congrArg Prod.snd h))])
    (cont (reply b)) (cnt + 1) le_rfl

private theorem runWith_adaptiveMultiDDH_real_invalid_step (users challenges : ℕ → ℕ)
    (bit : Bool) (n : ℕ) (d : F.Desc) (α : Fin (users n) → ZMod (F.order d))
    (q : Unit × List Bool) (cont : List Bool → WordOracleComp Unit Bool) (cnt step : ℕ)
    (hor : F.adaptiveElGamalOracle (users n) (challenges n) d
      (List.ofFn fun i => α i • F.generator d) bit q cnt = PMF.pure ([], step))
    (hddh : ∀ β : Fin (users n) × Fin (challenges n) → ZMod (F.order d),
      ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
        ⟨n, d, realDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β⟩
        q cnt) = PMF.pure ([], step))
    (ih : ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
      fun β => (ProbOracleComp.runWith (fun req st =>
        ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
          ⟨n, d, realDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β⟩
          req st)) (cont []) step).map Prod.fst) =
      (ProbOracleComp.runWith (F.adaptiveElGamalOracle (users n) (challenges n) d
        (List.ofFn fun i => α i • F.generator d) bit) (cont []) step).map Prod.fst) :
    ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
      fun β => (ProbOracleComp.runWith (fun req st =>
        ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
          ⟨n, d, realDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β⟩
          req st)) (ProbOracleComp.query q >>= cont) cnt).map Prod.fst) =
      (ProbOracleComp.runWith (F.adaptiveElGamalOracle (users n) (challenges n) d
        (List.ofFn fun i => α i • F.generator d) bit)
        (ProbOracleComp.query q >>= cont) cnt).map Prod.fst := by
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    hddh, hor, PMF.pure_bind]
  exact ih

private theorem runWith_adaptiveMultiDDH_real_eq (users challenges : ℕ → ℕ) (bit : Bool)
    (n : ℕ) (d : F.Desc) (α : Fin (users n) → ZMod (F.order d))
    (p : WordOracleComp Unit Bool) :
    ∀ cnt,
      ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
        fun β =>
          (ProbOracleComp.runWith (fun req st =>
            ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
              ⟨n, d, realDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β⟩
              req st)) p cnt).map Prod.fst) =
      (ProbOracleComp.runWith
        (F.adaptiveElGamalOracle (users n) (challenges n) d
          (List.ofFn fun i => α i • F.generator d) bit) p cnt).map Prod.fst := by
  induction p using ProbOracleComp.induction with
  | pure a =>
    intro cnt; simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.bind_const]
  | sample_bind m cont ih =>
    intro cnt
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    rw [PMF.bind_comm (PMF.uniformOfFintype _)]
    congr 1; funext a; exact ih a cnt
  | query_bind q cont ih =>
    intro cnt
    by_cases hcnt : cnt < challenges n
    · cases hdec : decodeQueryWord q.2 with
      | none =>
        exact runWith_adaptiveMultiDDH_real_invalid_step users challenges bit n d α q cont cnt
          (cnt + 1) (by simp [adaptiveElGamalOracle, adaptiveElGamalReply, hcnt, hdec])
          (fun _ => by simp [adaptiveMultiDDHOracle, hcnt, hdec]) (ih [] (cnt + 1))
      | some qry =>
        by_cases hguard :
            (qry.userIdx < users n && F.isElem (d, qry.leftMsg) && F.isElem (d, qry.rightMsg))
              = true
        · exact runWith_adaptiveMultiDDH_real_valid_step users challenges bit n d α q qry cont cnt
            hcnt hdec hguard ih
        · have hgf : (qry.userIdx < users n && F.isElem (d, qry.leftMsg) &&
              F.isElem (d, qry.rightMsg)) = false := Bool.eq_false_iff.mpr hguard
          exact runWith_adaptiveMultiDDH_real_invalid_step users challenges bit n d α q cont cnt
            (cnt + 1) (by simp [adaptiveElGamalOracle, adaptiveElGamalReply, hcnt, hdec, hgf])
            (fun _ => by simp [adaptiveMultiDDHOracle, hcnt, hdec, hgf]) (ih [] (cnt + 1))
    · exact runWith_adaptiveMultiDDH_real_invalid_step users challenges bit n d α q cont cnt cnt
        (by simp [adaptiveElGamalOracle, hcnt])
        (fun _ => by simp [adaptiveMultiDDHOracle, hcnt]) (ih [] cnt)

/-- Exact distributional identity between `multiDDHRealGame` on `adaptiveToMultiDDH` and
`multiUserAdaptiveGame`. -/
theorem multiDDHRealGame_adaptiveToMultiDDH (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → WordOracleComp Unit Bool)
    (bit : Bool) (n : ℕ) :
    F.toPrimeOrderGroupFamily.multiDDHRealGame setup users challenges
      (F.adaptiveToMultiDDH users challenges A bit) n =
    F.multiUserAdaptiveGame setup users challenges A bit n := by
  unfold multiDDHRealGame adaptiveToMultiDDH multiUserAdaptiveGame
  simp only [PMF.monad_bind_eq_bind]
  congr 1; funext d
  rw [iid_multiDDHRealBlockLaw_eq]
  simp only [pmf_norm]
  congr 1; funext α
  have hpks : ∀ β : Fin (users n) × Fin (challenges n) → ZMod (F.order d),
      List.map Prod.fst
        (realDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β) =
      List.ofFn fun i => α i • F.generator d := fun _ => by
    simp [realDDHBlocks, Function.comp_def]
  simp only [show ∀ β, List.ofFn (fun i : Fin (users n) =>
      (α i • F.generator d, List.ofFn fun j : Fin (challenges n) =>
        (β (i, j) • F.generator d, (α i * β (i, j)) • F.generator d))) =
      realDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β from fun _ => rfl,
    hpks, ← PMF.bind_pure_comp,
    ProbOracleComp.eval_runState, Function.comp_def]
  exact runWith_adaptiveMultiDDH_real_eq users challenges bit n d α _ 0

private theorem uniform_add_encode_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (m : List Bool) (hm : F.isElem (d, m) = true) {α : Type*}
    (g : List Bool → PMF α) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
      g (F.add (d, F.encode d (c • F.generator d), m))) =
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
      g (F.encode d (c • F.generator d))) := by
  obtain ⟨x, rfl⟩ := elemGuard_eq_encode F d m hm
  have heq : (fun c : ZMod (F.order d) =>
      g (F.add (d, F.encode d (c • F.generator d), F.encode d (x • F.generator d)))) =
      fun c => g (F.encode d ((c + x) • F.generator d)) := by
    funext c; rw [F.add_encode, ← add_smul]
  rw [heq]
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.addRight x), PMF.bind_map]
  rfl

private noncomputable def adaptiveRandomElGamalOracle (F : DecodablePrimeOrderGroupFamily)
    (u q : ℕ) (d : F.Desc) (req : Unit × List Bool) (cnt : ℕ) : PMF (List Bool × ℕ) :=
  if cnt < q then
    match decodeQueryWord req.2 with
    | some qry =>
      if qry.userIdx < u && F.isElem (d, qry.leftMsg) && F.isElem (d, qry.rightMsg) then
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
            PMF.pure (encProd encBits encBits
              (F.encode d (b • F.generator d), F.encode d (c • F.generator d)), cnt + 1)
      else
        PMF.pure ([], cnt + 1)
    | none => PMF.pure ([], cnt + 1)
  else
    PMF.pure ([], cnt)

private theorem uniform_pi_double_swap {ι κ ε : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] (idx : ι)
    (H : κ → κ → (ι → κ) → (ι → κ) → PMF ε)
    (hcongr₁ : ∀ b c β γ v, H b c (Function.update β idx v) γ = H b c β γ)
    (hcongr₂ : ∀ b c β γ v, H b c β (Function.update γ idx v) = H b c β γ) :
    ((PMF.uniformOfFintype (ι → κ)).bind fun β =>
      (PMF.uniformOfFintype κ).bind fun b =>
        (PMF.uniformOfFintype (ι → κ)).bind fun γ =>
          (PMF.uniformOfFintype κ).bind fun c => H b c β γ) =
    (PMF.uniformOfFintype (ι → κ)).bind fun β =>
      (PMF.uniformOfFintype (ι → κ)).bind fun γ => H (β idx) (γ idx) β γ := by
  have h1 : ∀ β b,
      ((PMF.uniformOfFintype (ι → κ)).bind fun γ =>
        (PMF.uniformOfFintype κ).bind fun c => H b c β γ) =
      (PMF.uniformOfFintype (ι → κ)).bind fun γ => H b (γ idx) β γ := fun β b => by
    rw [← PMF.uniformOfFintype_bind_bind_adaptiveUpdate (fun _ => idx) (fun _ _ => rfl)
      (fun γ => H b (γ idx) β γ)]
    congr 1; funext γ; congr 1; funext c
    simp only [Function.update_self, hcongr₂]
  simp only [h1]
  rw [← PMF.uniformOfFintype_bind_bind_adaptiveUpdate (fun _ => idx) (fun _ _ => rfl)
    (fun β => (PMF.uniformOfFintype (ι → κ)).bind fun γ => H (β idx) (γ idx) β γ)]
  congr 1; funext β; congr 1; funext b; congr 1; funext γ
  simp only [Function.update_self, hcongr₁]

private theorem runWith_adaptiveMultiDDH_random_swap_prep (users challenges : ℕ → ℕ)
    (bit : Bool) (n : ℕ) (d : F.Desc) (α : Fin (users n) → ZMod (F.order d))
    (msg : List Bool) (hm : F.isElem (d, msg) = true)
    (cont : List Bool → WordOracleComp Unit Bool) (cnt : ℕ)
    (ih : ∀ a cnt',
      ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
        fun β =>
          (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
            fun γ =>
              (ProbOracleComp.runWith (fun req st =>
                ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
                  ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
                  req st)) (cont a) cnt').map Prod.fst) =
      (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d)
        (cont a) cnt').map Prod.fst) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
        (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d)
          (cont (encProd encBits encBits
            (F.encode d (b • F.generator d), F.encode d (c • F.generator d))))
          (cnt + 1)).map Prod.fst) =
    (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
      fun β => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
          fun γ => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
            (ProbOracleComp.runWith (fun req st =>
              ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
                ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
                req st))
              (cont (encProd encBits encBits (F.encode d (b • F.generator d),
                F.add (d, F.encode d (c • F.generator d), msg))))
              (cnt + 1)).map Prod.fst := by
  let reply : List Bool → List Bool → List Bool := fun w1 w2 => encProd encBits encBits (w1, w2)
  have hshift :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
          (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d)
            (cont (reply (F.encode d (b • F.generator d)) (F.encode d (c • F.generator d))))
            (cnt + 1)).map Prod.fst) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
          (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d)
            (cont (reply (F.encode d (b • F.generator d))
              (F.add (d, F.encode d (c • F.generator d), msg))))
            (cnt + 1)).map Prod.fst := by
    congr 1; funext b
    exact (uniform_add_encode_eq F d msg hm fun w2 =>
      (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d)
        (cont (reply (F.encode d (b • F.generator d)) w2)) (cnt + 1)).map Prod.fst).symm
  rw [hshift]
  simp only [← ih _ (cnt + 1)]
  have hsw1 : ∀ b : ZMod (F.order d),
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
        (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
          fun β => (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) →
            ZMod (F.order d))).bind fun γ =>
            (ProbOracleComp.runWith (fun req st =>
              ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
                ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
                req st))
              (cont (reply (F.encode d (b • F.generator d))
                (F.add (d, F.encode d (c • F.generator d), msg))))
              (cnt + 1)).map Prod.fst) =
      (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
        fun β => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
          (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
            fun γ =>
            (ProbOracleComp.runWith (fun req st =>
              ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
                ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
                req st))
              (cont (reply (F.encode d (b • F.generator d))
                (F.add (d, F.encode d (c • F.generator d), msg))))
              (cnt + 1)).map Prod.fst :=
    fun _ => PMF.bind_comm _ _ _
  simp only [hsw1]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))
    (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d)))]
  congr 1; funext β; congr 1; funext b
  exact PMF.bind_comm _ _ _

private theorem randDDHBlocks_runWith_update (users challenges : ℕ → ℕ)
    (bit : Bool) (n : ℕ) (d : F.Desc) (α : Fin (users n) → ZMod (F.order d))
    (idx₀ : Fin (users n) × Fin (challenges n))
    (f f' : Fin (users n) × Fin (challenges n) → ZMod (F.order d))
    (pair : Fin (users n) × Fin (challenges n) →
      (Fin (users n) × Fin (challenges n) → ZMod (F.order d)) →
      F.Carrier d × F.Carrier d)
    (hcongr : ∀ a j, (a, j) ≠ idx₀ → pair (a, j) f' = pair (a, j) f)
    (prog : WordOracleComp Unit Bool) (cnt : ℕ) (hidx : (idx₀.2 : ℕ) = cnt) :
    let mkBlocks := fun g =>
      List.ofFn fun a : Fin (users n) =>
        (α a • F.generator d, List.ofFn fun j : Fin (challenges n) => pair (a, j) g)
    (ProbOracleComp.runWith (fun req st =>
      ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, mkBlocks f'⟩ req st))
      prog (cnt + 1)).map Prod.fst =
    (ProbOracleComp.runWith (fun req st =>
      ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, mkBlocks f⟩ req st))
      prog (cnt + 1)).map Prod.fst :=
  congrArg (PMF.map Prod.fst) (runWith_adaptiveMultiDDH_blocks_congr users challenges bit n d _ _
    (cnt + 1) (hidx ▸ ofFn_blocks_agree_update_lt F.toPrimeOrderGroupFamily (users n)
      (challenges n) d α f' f (fun a j _ => pair (a, j) f') (fun a j _ => pair (a, j) f) idx₀
      fun i j hj => hcongr i j fun h => hj (congrArg Prod.snd h))
    prog (cnt + 1) le_rfl)

private theorem runWith_adaptiveMultiDDH_random_valid_step (users challenges : ℕ → ℕ)
    (bit : Bool) (n : ℕ) (d : F.Desc) (α : Fin (users n) → ZMod (F.order d))
    (q : Unit × List Bool) (qry : MultiUserChallengeQuery)
    (cont : List Bool → WordOracleComp Unit Bool) (cnt : ℕ)
    (hcnt : cnt < challenges n) (hdec : decodeQueryWord q.2 = some qry)
    (hguard : (qry.userIdx < users n && F.isElem (d, qry.leftMsg) &&
      F.isElem (d, qry.rightMsg)) = true)
    (ih : ∀ a cnt',
      ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
        fun β =>
          (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
            fun γ =>
              (ProbOracleComp.runWith (fun req st =>
                ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
                  ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
                  req st)) (cont a) cnt').map Prod.fst) =
      (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d)
        (cont a) cnt').map Prod.fst) :
    ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
      fun β =>
        (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
          fun γ =>
            (ProbOracleComp.runWith (fun req st =>
              ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
                ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
                req st)) (ProbOracleComp.query q >>= cont) cnt).map Prod.fst) =
    (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d)
      (ProbOracleComp.query q >>= cont) cnt).map Prod.fst := by
  have hu : qry.userIdx < users n := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard; exact hguard.1.1
  let idx₀ : Fin (users n) × Fin (challenges n) := (⟨qry.userIdx, hu⟩, ⟨cnt, hcnt⟩)
  let msg := if bit then qry.rightMsg else qry.leftMsg
  have hm : F.isElem (d, msg) = true := by
    simp only [Bool.and_eq_true] at hguard; cases bit <;> simp [msg, hguard]
  let reply : List Bool → List Bool → List Bool := fun w1 w2 => encProd encBits encBits (w1, w2)
  have hstep : ∀ β γ : Fin (users n) × Fin (challenges n) → ZMod (F.order d),
      ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
        ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
        q cnt) =
        PMF.pure (reply (F.encode d (β idx₀ • F.generator d))
          (F.add (d, F.encode d (γ idx₀ • F.generator d), msg)), cnt + 1) := fun β γ => by
    unfold adaptiveMultiDDHOracle
    simp only [hcnt, ite_true, hdec, hguard, ProbComp.eval_pure]
    have hget : ((randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ).getD
        qry.userIdx (0, [])).2.getD cnt (0, 0) =
        (β idx₀ • F.generator d, γ idx₀ • F.generator d) := by
      unfold randDDHBlocks; rw [ofFn_getD_lt _ _ hu]; exact ofFn_getD_lt _ _ hcnt
    rw [hget]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep, PMF.map_bind,
    PMF.pure_bind]
  have hrhs_step :
      F.adaptiveRandomElGamalOracle (users n) (challenges n) d q cnt =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
          PMF.pure (reply (F.encode d (b • F.generator d)) (F.encode d (c • F.generator d)),
            cnt + 1) := by
    simp only [adaptiveRandomElGamalOracle, hcnt, ite_true, hdec, hguard]; rfl
  rw [hrhs_step, PMF.bind_bind]
  simp only [PMF.bind_bind, PMF.pure_bind]
  rw [runWith_adaptiveMultiDDH_random_swap_prep users challenges bit n d α msg hm cont cnt ih]
  refine (uniform_pi_double_swap idx₀
    (fun b c β γ =>
      (ProbOracleComp.runWith (fun req st =>
        ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
          ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
          req st))
        (cont (reply (F.encode d (b • F.generator d))
          (F.add (d, F.encode d (c • F.generator d), msg)))) (cnt + 1)).map Prod.fst)
    (fun b c β γ v =>
      randDDHBlocks_runWith_update users challenges bit n d α idx₀
        β (Function.update β idx₀ v)
        (fun ij g => (g ij • F.generator d, γ ij • F.generator d))
        (fun _ _ hne => by simp [Function.update_of_ne hne]) _ cnt rfl)
    (fun b c β γ v =>
      randDDHBlocks_runWith_update users challenges bit n d α idx₀
        γ (Function.update γ idx₀ v)
        (fun ij g => (β ij • F.generator d, g ij • F.generator d))
        (fun _ _ hne => by simp [Function.update_of_ne hne]) _ cnt rfl)).symm

private theorem runWith_adaptiveMultiDDH_random_invalid_step (users challenges : ℕ → ℕ)
    (bit : Bool) (n : ℕ) (d : F.Desc) (α : Fin (users n) → ZMod (F.order d))
    (q : Unit × List Bool) (cont : List Bool → WordOracleComp Unit Bool) (cnt step : ℕ)
    (hor : F.adaptiveRandomElGamalOracle (users n) (challenges n) d q cnt = PMF.pure ([], step))
    (hddh : ∀ β γ : Fin (users n) × Fin (challenges n) → ZMod (F.order d),
      ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
        ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
        q cnt) = PMF.pure ([], step))
    (ih : ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
      fun β =>
        (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
          fun γ => (ProbOracleComp.runWith (fun req st =>
            ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
              ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
              req st)) (cont []) step).map Prod.fst) =
      (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d)
        (cont []) step).map Prod.fst) :
    ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
      fun β =>
        (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
          fun γ => (ProbOracleComp.runWith (fun req st =>
            ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
              ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
              req st)) (ProbOracleComp.query q >>= cont) cnt).map Prod.fst) =
      (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d)
        (ProbOracleComp.query q >>= cont) cnt).map Prod.fst := by
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    hddh, hor, PMF.pure_bind]
  exact ih

private theorem runWith_adaptiveMultiDDH_random_eq (users challenges : ℕ → ℕ) (bit : Bool)
    (n : ℕ) (d : F.Desc) (α : Fin (users n) → ZMod (F.order d))
    (p : WordOracleComp Unit Bool) :
    ∀ cnt,
      ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
        fun β =>
          (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
            fun γ =>
              (ProbOracleComp.runWith (fun req st =>
                ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
                  ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
                  req st)) p cnt).map Prod.fst) =
      (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d)
        p cnt).map Prod.fst := by
  induction p using ProbOracleComp.induction with
  | pure a =>
    intro cnt; simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.bind_const]
  | sample_bind m cont ih =>
    intro cnt
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    have hsw : ∀ β : Fin (users n) × Fin (challenges n) → ZMod (F.order d),
        ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
          fun γ => (ProbComp.eval (ProbComp.unifFin m)).bind fun a =>
            (ProbOracleComp.runWith (fun req st =>
              ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
                ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
                req st)) (cont a) cnt).map Prod.fst) =
        (ProbComp.eval (ProbComp.unifFin m)).bind fun a =>
          (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d))).bind
            fun γ => (ProbOracleComp.runWith (fun req st =>
              ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
                ⟨n, d, randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ⟩
                req st)) (cont a) cnt).map Prod.fst :=
      fun _ => PMF.bind_comm _ _ _
    simp only [hsw]
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → ZMod (F.order d)))
      (ProbComp.eval (ProbComp.unifFin m))]
    congr 1; funext a; exact ih a cnt
  | query_bind q cont ih =>
    intro cnt
    by_cases hcnt : cnt < challenges n
    · cases hdec : decodeQueryWord q.2 with
      | none =>
        exact runWith_adaptiveMultiDDH_random_invalid_step users challenges bit n d α q cont cnt
          (cnt + 1) (by simp [adaptiveRandomElGamalOracle, hcnt, hdec])
          (fun _ _ => by simp [adaptiveMultiDDHOracle, hcnt, hdec]) (ih [] (cnt + 1))
      | some qry =>
        by_cases hguard :
            (qry.userIdx < users n && F.isElem (d, qry.leftMsg) && F.isElem (d, qry.rightMsg))
              = true
        · exact runWith_adaptiveMultiDDH_random_valid_step users challenges bit n d α q qry cont
            cnt hcnt hdec hguard ih
        · have hgf : (qry.userIdx < users n && F.isElem (d, qry.leftMsg) &&
              F.isElem (d, qry.rightMsg)) = false := Bool.eq_false_iff.mpr hguard
          exact runWith_adaptiveMultiDDH_random_invalid_step users challenges bit n d α q cont cnt
            (cnt + 1) (by simp [adaptiveRandomElGamalOracle, hcnt, hdec, hgf])
            (fun _ _ => by simp [adaptiveMultiDDHOracle, hcnt, hdec, hgf]) (ih [] (cnt + 1))
    · exact runWith_adaptiveMultiDDH_random_invalid_step users challenges bit n d α q cont cnt cnt
        (by simp [adaptiveRandomElGamalOracle, hcnt])
        (fun _ _ => by simp [adaptiveMultiDDHOracle, hcnt]) (ih [] cnt)

/-- Exact bit-independence of `multiDDHRandomGame` on `adaptiveToMultiDDH`: challenge
ciphertexts mask the bit unconditionally when tuples come from `multiDDHRandomBlockLaw`. -/
theorem multiDDHRandomGame_adaptiveToMultiDDH_false_eq_true (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → WordOracleComp Unit Bool) (n : ℕ) :
    F.toPrimeOrderGroupFamily.multiDDHRandomGame setup users challenges
      (F.adaptiveToMultiDDH users challenges A false) n =
    F.toPrimeOrderGroupFamily.multiDDHRandomGame setup users challenges
      (F.adaptiveToMultiDDH users challenges A true) n := by
  have hbit : ∀ bit : Bool,
      F.toPrimeOrderGroupFamily.multiDDHRandomGame setup users challenges
        (F.adaptiveToMultiDDH users challenges A bit) n =
      (setup n).bind fun d =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (users n)).bind fun α =>
          (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d)
            (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily
              ⟨n, d, List.ofFn fun i => α i • F.generator d⟩)) 0).map Prod.fst := by
    intro bit
    unfold multiDDHRandomGame adaptiveToMultiDDH
    simp only [PMF.monad_bind_eq_bind]
    congr 1; funext d
    rw [iid_multiDDHRandomBlockLaw_eq]
    simp only [pmf_norm]
    congr 1; funext α
    have hpks : ∀ β γ : Fin (users n) × Fin (challenges n) → ZMod (F.order d),
        List.map Prod.fst
          (randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ) =
        List.ofFn fun i => α i • F.generator d := fun _ _ => by
      simp [randDDHBlocks, Function.comp_def]
    simp only [show ∀ β γ, List.ofFn (fun i : Fin (users n) =>
        (α i • F.generator d, List.ofFn fun j : Fin (challenges n) =>
          (β (i, j) • F.generator d, γ (i, j) • F.generator d))) =
        randDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α β γ from
          fun _ _ => rfl,
      hpks, ← PMF.bind_pure_comp,
      ProbOracleComp.eval_runState, Function.comp_def]
    exact runWith_adaptiveMultiDDH_random_eq users challenges bit n d α _ 0
  exact (hbit false).trans (hbit true).symm

private theorem runWith_capped_eq_uncapped_of_isQueryBounded
    (q : ℕ) (reply : List Bool → PMF (List Bool))
    {p : WordOracleComp Unit Bool} {k : ℕ} (hk : p.IsQueryBounded k) :
    ∀ cnt, cnt + k ≤ q →
      (ProbOracleComp.runWith
        (fun (req : Unit × List Bool) cnt =>
          if cnt < q then (reply req.2).map (·, cnt + 1) else PMF.pure ([], cnt))
        p cnt).map Prod.fst =
      (ProbOracleComp.runWith
        (fun (req : Unit × List Bool) (_ : Unit) => (reply req.2).map (·, ()))
        p ()).map Prod.fst := by
  induction hk with
  | pure a _ =>
    intro cnt _
    simp [ProbOracleComp.runWith_pure]
  | liftBind op cont m hcont ih =>
    intro cnt hle
    cases op with
    | inl n =>
      rw [← ProbOracleComp.sample_unifFin, ProbOracleComp.runWith_sample_bind,
        ProbOracleComp.runWith_sample_bind, PMF.map_bind, PMF.map_bind]
      exact congrArg _ (funext fun a => ih a cnt (by simpa using hle))
    | inr req =>
      have hcnt : cnt < q := by
        simp only [Sum.elim_inr] at hle
        omega
      rw [show OracleComp.query (Sum.inr req) >>= cont =
        ProbOracleComp.query req >>= cont from rfl]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hcnt, ite_true,
        pmf_norm]
      refine congrArg _ (funext fun ans => ih ans (cnt + 1) ?_)
      simp only [Sum.elim_inr] at hle
      omega

/-- On any adversary making at most `challenges n` oracle queries, the uncapped adaptive LR
game agrees identically with `multiUserAdaptiveGame`. -/
theorem multiUserAdaptiveUncappedGame_eq_multiUserAdaptiveGame_of_isQueryBounded
    (setup : ℕ → PMF F.Desc) (users challenges : ℕ → ℕ)
    (A : ℕ → List Bool → WordOracleComp Unit Bool) (bit : Bool) (n : ℕ)
    (hq : ∀ d ∈ (setup n).support, ∀ pks : List (F.Carrier d), pks.length = users n →
      (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, d, pks⟩)).IsQueryBounded
        (challenges n)) :
    F.multiUserAdaptiveUncappedGame setup users A bit n =
      F.multiUserAdaptiveGame setup users challenges A bit n := by
  unfold multiUserAdaptiveUncappedGame multiUserAdaptiveGame
  ext b
  simp only [PMF.monad_bind_eq_bind, PMF.bind_apply]
  refine tsum_congr fun d => ?_
  by_cases hd : setup n d = 0
  · simp [hd]
  · have hsupp : d ∈ (setup n).support := hd
    congr 2; funext α
    congr 1
    exact congrArg (fun f : PMF Bool => f b)
      ((runWith_capped_eq_uncapped_of_isQueryBounded (challenges n)
        (F.adaptiveElGamalReply (users n) d (List.ofFn fun i => α i • F.generator d) bit)
        (hq d hsupp (List.ofFn fun i => α i • F.generator d) (by simp)) 0 (by omega)).symm)

/-- Ideal-sampling step (not an executable-scheme endpoint): tight concrete adaptive
multi-user ElGamal reduction to `MultiDDH`, tight factor-`2` bound on
left-vs-right `advantage` with zero `users n * challenges n` hybrid loss. -/
theorem advantage_multiUserAdaptiveGame_le_multiDDH (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → WordOracleComp Unit Bool) (n : ℕ) :
    Game.advantage (F.multiUserAdaptiveGame setup users challenges A false n)
        (F.multiUserAdaptiveGame setup users challenges A true n) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.multiDDHRealGame setup users challenges
          (F.adaptiveToMultiDDH users challenges A false) n)
        (F.toPrimeOrderGroupFamily.multiDDHRandomGame setup users challenges
          (F.adaptiveToMultiDDH users challenges A false) n) +
      Game.advantage
        (F.toPrimeOrderGroupFamily.multiDDHRealGame setup users challenges
          (F.adaptiveToMultiDDH users challenges A true) n)
        (F.toPrimeOrderGroupFamily.multiDDHRandomGame setup users challenges
          (F.adaptiveToMultiDDH users challenges A true) n) := by
  rw [← F.multiDDHRealGame_adaptiveToMultiDDH setup users challenges A false n,
    ← F.multiDDHRealGame_adaptiveToMultiDDH setup users challenges A true n]
  calc Game.advantage
        (F.toPrimeOrderGroupFamily.multiDDHRealGame setup users challenges
          (F.adaptiveToMultiDDH users challenges A false) n)
        (F.toPrimeOrderGroupFamily.multiDDHRealGame setup users challenges
          (F.adaptiveToMultiDDH users challenges A true) n)
      ≤ Game.advantage
          (F.toPrimeOrderGroupFamily.multiDDHRealGame setup users challenges
            (F.adaptiveToMultiDDH users challenges A false) n)
          (F.toPrimeOrderGroupFamily.multiDDHRandomGame setup users challenges
            (F.adaptiveToMultiDDH users challenges A false) n) +
        Game.advantage
          (F.toPrimeOrderGroupFamily.multiDDHRandomGame setup users challenges
            (F.adaptiveToMultiDDH users challenges A false) n)
          (F.toPrimeOrderGroupFamily.multiDDHRealGame setup users challenges
            (F.adaptiveToMultiDDH users challenges A true) n) :=
        Game.advantage_triangle _ _ _
    _ = _ := by
        rw [F.multiDDHRandomGame_adaptiveToMultiDDH_false_eq_true setup users challenges A n,
          Game.advantage_comm
            (F.toPrimeOrderGroupFamily.multiDDHRandomGame setup users challenges
              (F.adaptiveToMultiDDH users challenges A true) n)]

/-- Ideal-sampling step (not an executable-scheme endpoint): tight concrete adaptive
multi-user ElGamal reduction to single-instance `DDH`, tight factor-`2`
bound on left-vs-right `advantage` with zero `users n * challenges n` hybrid loss. -/
theorem advantage_multiUserAdaptiveGame_le_ddh (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → WordOracleComp Unit Bool) (n : ℕ) :
    Game.advantage (F.multiUserAdaptiveGame setup users challenges A false n)
        (F.multiUserAdaptiveGame setup users challenges A true n) ≤
      Game.advantage
        (F.ddhRealGame setup
          (F.multiDDHToDDHDistinguisher users challenges
            (F.adaptiveToMultiDDH users challenges A false)) n)
        (F.ddhRandomGame setup
          (F.multiDDHToDDHDistinguisher users challenges
            (F.adaptiveToMultiDDH users challenges A false)) n) +
      Game.advantage
        (F.ddhRealGame setup
          (F.multiDDHToDDHDistinguisher users challenges
            (F.adaptiveToMultiDDH users challenges A true)) n)
        (F.ddhRandomGame setup
          (F.multiDDHToDDHDistinguisher users challenges
            (F.adaptiveToMultiDDH users challenges A true)) n) +
      2 * ((∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        (2 * users n * (1 + 2 * challenges n) : ℝ≥0) / 2 ^ n) := by
  have h0 := F.advantage_multiDDHGame_le setup users challenges
    (F.adaptiveToMultiDDH users challenges A false) n
  have h1 := F.advantage_multiDDHGame_le setup users challenges
    (F.adaptiveToMultiDDH users challenges A true) n
  refine (F.advantage_multiUserAdaptiveGame_le_multiDDH setup users challenges A n).trans ?_
  exact (add_le_add h0 h1).trans_eq (by ring)

/-- Ideal-sampling step (not an executable-scheme endpoint): unconditional tight factor-`1`
adaptive random-bit guessing reduction to single-instance `DDH`. -/
theorem guessingAdvantage_multiUserAdaptiveGuessGame_le_ddh (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → WordOracleComp Unit Bool) (n : ℕ) :
    Game.guessingAdvantage (F.multiUserAdaptiveGuessGame setup users challenges A n) ≤
      (1 / 2 : ℝ≥0) * (Game.advantage
        (F.ddhRealGame setup
          (F.multiDDHToDDHDistinguisher users challenges
            (F.adaptiveToMultiDDH users challenges A false)) n)
        (F.ddhRandomGame setup
          (F.multiDDHToDDHDistinguisher users challenges
            (F.adaptiveToMultiDDH users challenges A false)) n) +
      Game.advantage
        (F.ddhRealGame setup
          (F.multiDDHToDDHDistinguisher users challenges
            (F.adaptiveToMultiDDH users challenges A true)) n)
        (F.ddhRandomGame setup
          (F.multiDDHToDDHDistinguisher users challenges
            (F.adaptiveToMultiDDH users challenges A true)) n)) +
      (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
      (2 * users n * (1 + 2 * challenges n) : ℝ≥0) / 2 ^ n := by
  unfold multiUserAdaptiveGuessGame
  rw [guessingAdvantage_uniform_bool_eq]
  refine (mul_le_mul_of_nonneg_left
    (F.advantage_multiUserAdaptiveGame_le_ddh setup users challenges A n) zero_le).trans_eq ?_
  ring

/-- Ideal-sampling step toward `DDH.multiUserAdaptiveProb_indcpa`, **not** an executable-scheme
endpoint: `multiUserAdaptiveGame` draws user keys and encryption exponents exactly uniformly
from `PMF.uniformOfFintype (ZMod (F.order d))` for an arbitrary `setup : ℕ → PMF F.Desc`. -/
theorem DDH.multiUserAdaptive_indcpa_ideal {setup : ℕ → PMF F.Desc} {users challenges : ℕ → ℕ}
    (hDDH : F.DDH setup)
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ∀ A : ℕ → List Bool → WordOracleComp Unit Bool, IsOraclePPT encBool A →
      Negligible (fun n => Game.advantage
        (F.multiUserAdaptiveGame setup users challenges A false n)
        (F.multiUserAdaptiveGame setup users challenges A true n)) := by
  intro A hA
  have h0 := hDDH _ (F.isPPT_multiDDHToDDHDistinguisher husers hchallenges
    (F.isPPT_adaptiveToMultiDDH husers hchallenges hA false))
  have h1 := hDDH _ (F.isPPT_multiDDHToDDHDistinguisher husers hchallenges
    (F.isPPT_adaptiveToMultiDDH husers hchallenges hA true))
  have hord := hDDH.negligible_expected_inv_order
  have husers_poly : PolynomiallyBounded users := husers.polynomiallyBounded
  have hchall_poly : PolynomiallyBounded challenges := hchallenges.polynomiallyBounded
  negligible using F.advantage_multiUserAdaptiveGame_le_ddh setup users challenges A

private theorem isQueryBounded_uncapped_pk {F : DecodablePrimeOrderGroupFamily}
    (d : ℕ → F.Desc) (users challenges Q₀ : ℕ → ℕ)
    (A : ℕ → List Bool → WordOracleComp Unit Bool)
    {ce ke cq dq : ℕ}
    (hele : ∀ desc : F.Desc, ∀ y : F.Carrier desc,
      (F.encode desc y).length ≤ ce * ((F.encDesc desc).length + 1) ^ ke)
    (hqle : ∀ x, Q₀ x ≤ cq * (x + 1) ^ dq)
    (hbounds : ∀ n input,
      (A n input).IsQueryBounded (Q₀ (n + input.length)) ∧
        (A n input).QueriesSatisfy fun req => req.2.length ≤ Q₀ (n + input.length))
    (hchal : ∀ n, challenges n =
      cq * (n + (2 * n + 2 * (F.encDesc (d n)).length +
        users n * (2 * (ce * ((F.encDesc (d n)).length + 1) ^ ke) + 2) + 2) + 1) ^ dq) :
    ∀ n, ∀ desc ∈ (PMF.pure (d n)).support, ∀ pks : List (F.Carrier desc),
      pks.length = users n →
      (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, desc, pks⟩)).IsQueryBounded
        (challenges n) := by
  intro n desc hdesc pks hpks
  rw [PMF.mem_support_pure_iff] at hdesc
  subst hdesc
  have hlist : ∀ l : List (F.Carrier (d n)),
      (encList encBits (l.map (F.encode (d n)))).length ≤
        l.length * (2 * (ce * ((F.encDesc (d n)).length + 1) ^ ke) + 2) := by
    intro l
    induction l with
    | nil => simp [encList_nil]
    | cons hd tl ih =>
      have hhd := hele (d n) hd
      calc (encList encBits ((hd :: tl).map (F.encode (d n)))).length
          = 2 * (F.encode (d n) hd).length + 1 +
              (encList encBits (tl.map (F.encode (d n)))).length := by
            simp [encList_cons, length_delimit]
        _ ≤ (2 * (ce * ((F.encDesc (d n)).length + 1) ^ ke) + 2) +
              tl.length * (2 * (ce * ((F.encDesc (d n)).length + 1) ^ ke) + 2) :=
            Nat.add_le_add (by omega) ih
        _ = (hd :: tl).length * (2 * (ce * ((F.encDesc (d n)).length + 1) ^ ke) + 2) := by
            simp [List.length_cons, Nat.succ_mul]; ring
  have hlist_pks := hlist pks
  have hlen_inp :
      (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, d n, pks⟩).length ≤
        2 * n + 2 * (F.encDesc (d n)).length +
          users n * (2 * (ce * ((F.encDesc (d n)).length + 1) ^ ke) + 2) + 2 := by
    simp only [encMultiUserPKInput_apply, encProd_apply, List.length_append, length_delimit,
      encUnary_apply, List.length_replicate, encCarrierList_eq_map, encBits_apply]
    rw [hpks] at hlist_pks
    omega
  have hqb := (hbounds n (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, d n, pks⟩)).1
  have hq_le :
      Q₀ (n + (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, d n, pks⟩).length) ≤
        challenges n := by
    rw [hchal n]
    exact (hqle _).trans (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq))
  exact hqb.mono hq_le

/-- Ideal-sampling step toward `DDH.multiUserAdaptiveUncappedProb_indcpa`, **not** an
executable-scheme endpoint: `multiUserAdaptiveUncappedGame` draws user keys and encryption
exponents exactly uniformly from `PMF.uniformOfFintype (ZMod (F.order (d n)))`. -/
theorem DDH.multiUserAdaptiveUncapped_indcpa_ideal {d : ℕ → F.Desc} {users : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hDDH : F.DDH (PMF.pure ∘ d))
    (husers : ComputableInPolyTime users encUnary encUnary) :
    ∀ A : ℕ → List Bool → WordOracleComp Unit Bool, IsOraclePPT encBool A →
      Negligible (fun n => Game.advantage
        (F.multiUserAdaptiveUncappedGame (PMF.pure ∘ d) users A false n)
        (F.multiUserAdaptiveUncappedGame (PMF.pure ∘ d) users A true n)) := by
  intro A hA
  obtain ⟨Q₀, _, hQ₀, hbounds⟩ := hA.exists_computable_queryBound
  obtain ⟨cq, dq, hqle⟩ := polynomiallyBounded_iff_le.mp hQ₀
  obtain ⟨ce, ke, hele⟩ := F.exists_length_encode_le
  let dLen : ℕ → ℕ := fun n => (F.encDesc (d n)).length
  let pkBound : ℕ → ℕ :=
    fun n => 2 * n + 2 * dLen n + users n * (2 * (ce * (dLen n + 1) ^ ke) + 2) + 2
  let challenges : ℕ → ℕ := fun n => cq * (n + pkBound n + 1) ^ dq
  have hdLen : ComputableInPolyTime dLen encUnary encUnary :=
    (ComputableInPolyTime.encoding_length F.encDesc).comp hd
  have hpkBound : ComputableInPolyTime pkBound encUnary encUnary := by
    open Turing.MultiTapeTM.ComputableInPolyTime in
    have hp := unary_mul' (const 2) (unary_mul' (const ce)
      ((unary_pow ke).comp (unary_add' hdLen (const 1))))
    exact unary_add' (unary_add' (unary_add' (unary_mul' (const 2) id')
      (unary_mul' (const 2) hdLen)) (unary_mul' husers (unary_add' hp (const 2)))) (const 2)
  have hch : ComputableInPolyTime challenges encUnary encUnary := by
    open Turing.MultiTapeTM.ComputableInPolyTime in
    exact unary_mul' (const cq) ((unary_pow dq).comp
      (unary_add' (unary_add' id' hpkBound) (const 1)))
  have hcap := isQueryBounded_uncapped_pk d users challenges Q₀ A hele hqle hbounds (fun _ => rfl)
  have hneg := DDH.multiUserAdaptive_indcpa_ideal hDDH husers hch A hA
  refine negligible_of_le hneg fun n => le_of_eq ?_
  rw [F.multiUserAdaptiveUncappedGame_eq_multiUserAdaptiveGame_of_isQueryBounded
      (PMF.pure ∘ d) users challenges A false n (hcap n),
    F.multiUserAdaptiveUncappedGame_eq_multiUserAdaptiveGame_of_isQueryBounded
      (PMF.pure ∘ d) users challenges A true n (hcap n)]

private theorem advantage_adaptiveElGamalProbReply_le (u : ℕ) (d : ℕ → F.Desc) (n : ℕ)
    (pks : List (F.Carrier (d n))) (bit : Bool) (w : List Bool) (k : List Bool → Game) :
    Game.advantage ((ProbComp.eval (F.adaptiveElGamalProbReply u d n pks bit w)).bind k)
      ((F.adaptiveElGamalReply u (d n) pks bit w).bind k) ≤ (1 : ℝ≥0) / 2 ^ n := by
  unfold adaptiveElGamalProbReply adaptiveElGamalReply
  cases decodeQueryWord w with
  | none => simp [ProbComp.eval_pure]
  | some qry =>
    by_cases hg : (qry.userIdx < u && F.isElem (d n, qry.leftMsg) &&
        F.isElem (d n, qry.rightMsg)) = true
    · have hmsg : F.isElem (d n, if bit then qry.rightMsg else qry.leftMsg) = true := by
        simp only [Bool.and_eq_true] at hg
        cases bit
        · exact hg.1.2
        · exact hg.2
      simp only [hg, ite_true]
      simpa only [PMF.bind_bind, PMF.pure_bind] using
        F.advantage_single_elGamalEncryptProb_le d n (pks.getD qry.userIdx 0)
          (if bit then qry.rightMsg else qry.leftMsg) hmsg k
    · simp [hg, ProbComp.eval_pure]

private theorem advantage_runWith_adaptiveProb_le (u q : ℕ) (d : ℕ → F.Desc) (n : ℕ)
    (pks : List (F.Carrier (d n))) (bit : Bool) (p : WordOracleComp Unit Bool) :
    ∀ cnt ≤ q,
      Game.advantage
        ((ProbOracleComp.runWith
          (fun req st => ProbComp.eval (F.adaptiveElGamalProbOracle u q d n pks bit req st))
          p cnt).map Prod.fst)
        ((ProbOracleComp.runWith (F.adaptiveElGamalOracle u q (d n) pks bit) p cnt).map Prod.fst) ≤
        ((q - cnt : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ n) := by
  induction p with
  | pure a =>
    intro cnt _
    simp [ProbOracleComp.runWith_pure]
  | liftBind op cont ih =>
    intro cnt hle
    cases op with
    | inl m =>
      rw [show PFunctor.FreeM.liftBind (Sum.inl m) cont =
        OracleComp.query (Sum.inl m) >>= cont from rfl,
        ← ProbOracleComp.sample_unifFin, ProbOracleComp.runWith_sample_bind,
        ProbOracleComp.runWith_sample_bind, PMF.map_bind, PMF.map_bind]
      exact Game.advantage_bind_le_nnreal _ _ _ fun a => ih a cnt hle
    | inr req =>
      rw [show PFunctor.FreeM.liftBind (Sum.inr req) cont =
        ProbOracleComp.query req >>= cont from rfl]
      by_cases hlt : cnt < q
      · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          adaptiveElGamalProbOracle, adaptiveElGamalOracle, hlt, ite_true, pmf_norm]
        have hhead := F.advantage_adaptiveElGamalProbReply_le u d n pks bit req.2 fun ans =>
          (ProbOracleComp.runWith
            (fun r s => ProbComp.eval (F.adaptiveElGamalProbOracle u q d n pks bit r s))
            (cont ans) (cnt + 1)).map Prod.fst
        have htail := Game.advantage_bind_le_nnreal
          (F.adaptiveElGamalReply u (d n) pks bit req.2) _ _ fun ans => ih ans (cnt + 1) hlt
        refine (Game.advantage_triangle _ _ _).trans ((add_le_add hhead htail).trans_eq ?_)
        have hsub : q - cnt = (q - (cnt + 1)) + 1 := by omega
        rw [hsub]
        push_cast
        ring
      · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          adaptiveElGamalProbOracle, adaptiveElGamalOracle, hlt, ite_false, pmf_norm]
        exact ih [] cnt hle

/-- Explicit sampling-error distance between executable `ProbComp` `multiUserAdaptiveProbGame`
(using `F.sampleExp` and `F.elGamalEncryptProb`) and ideal `multiUserAdaptiveGame`. -/
theorem advantage_multiUserAdaptiveProbGame_multiUserAdaptiveGame_le (d : ℕ → F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → WordOracleComp Unit Bool)
    (bit : Bool) (n : ℕ) :
    Game.advantage (ProbComp.eval (F.multiUserAdaptiveProbGame d users challenges A bit n))
      (F.multiUserAdaptiveGame (PMF.pure ∘ d) users challenges A bit n) ≤
      (users n + challenges n : ℝ≥0) / 2 ^ n := by
  let k_α : List (ZMod (F.order (d n))) → Game := fun α =>
    let pks := α.map fun a => a • F.generator (d n)
    (ProbOracleComp.runWith
      (fun req st =>
        ProbComp.eval (F.adaptiveElGamalProbOracle (users n) (challenges n) d n pks bit req st))
      (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, d n, pks⟩)) 0).map Prod.fst
  have hrep_map :
      ProbComp.eval (OracleComp.replicate (users n)
        ((Nat.cast : ℕ → ZMod (F.order (d n))) <$> F.sampleExp n (d n))) =
      (ProbComp.eval (OracleComp.replicate (users n) (F.sampleExp n (d n)))).map
        (List.map Nat.cast) := by
    simp [OracleComp.replicate_map, ProbComp.eval_map]
  have hkeys : Game.advantage
      (ProbComp.eval (F.multiUserAdaptiveProbGame d users challenges A bit n))
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order (d n)))) (users n)).bind
        fun α => k_α (List.ofFn α)) ≤ (users n : ℝ≥0) * (1 / 2 ^ n) := by
    have hmap := Game.advantage_replicate_iid_le (users n)
      ((Nat.cast : ℕ → ZMod (F.order (d n))) <$> F.sampleExp n (d n))
      (PMF.uniformOfFintype (ZMod (F.order (d n))))
      (fun k => by
        rw [ProbComp.eval_map, PMF.bind_map]
        exact F.advantage_bind_sampleExp_le n (d n) k) k_α
    rw [hrep_map, PMF.bind_map] at hmap
    have hlhs : ProbComp.eval (F.multiUserAdaptiveProbGame d users challenges A bit n) =
        (ProbComp.eval (OracleComp.replicate (users n) (F.sampleExp n (d n)))).bind
          (k_α ∘ List.map Nat.cast) := by
      unfold multiUserAdaptiveProbGame
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.eval_runState,
        ← PMF.bind_pure_comp, k_α, Function.comp_def, List.map_map]
      refine congrArg _ (funext fun xs => ?_)
      have hm : (do let a ← xs; pure (a : ZMod (F.order (d n)))) = xs.map Nat.cast := by
        simp [List.map_eq_flatMap]
      rw [hm, List.map_map]
      rfl
    rw [hlhs]
    exact hmap
  have hq : Game.advantage
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order (d n)))) (users n)).bind
        fun α => k_α (List.ofFn α))
      (F.multiUserAdaptiveGame (PMF.pure ∘ d) users challenges A bit n) ≤
      (challenges n : ℝ≥0) * (1 / 2 ^ n) := by
    simp only [multiUserAdaptiveGame, Function.comp_apply, PMF.monad_bind_eq_bind, PMF.pure_bind]
    refine Game.advantage_bind_le_nnreal _ _ _ fun α => ?_
    simpa only [k_α, List.map_ofFn, Function.comp_def, Nat.sub_zero] using
      F.advantage_runWith_adaptiveProb_le (users n) (challenges n) d n
        (List.ofFn fun i => α i • F.generator (d n)) bit
        (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily
          ⟨n, d n, List.ofFn fun i => α i • F.generator (d n)⟩)) 0 (Nat.zero_le _)
  exact (Game.advantage_triangle _ _ _).trans ((add_le_add hkeys hq).trans_eq (by ring))

private theorem advantage_multiUserAdaptiveProbGame_le_ideal (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (users challenges : ℕ → ℕ)
    (A : ℕ → List Bool → WordOracleComp Unit Bool) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (F.multiUserAdaptiveProbGame d users challenges A false n))
        (ProbComp.eval (F.multiUserAdaptiveProbGame d users challenges A true n)) ≤
      Game.advantage
        (F.multiUserAdaptiveGame (PMF.pure ∘ d) users challenges A false n)
        (F.multiUserAdaptiveGame (PMF.pure ∘ d) users challenges A true n) +
      2 * ((users n + challenges n : ℝ≥0) / 2 ^ n) := by
  have hp0 :=
    F.advantage_multiUserAdaptiveProbGame_multiUserAdaptiveGame_le d users challenges A false n
  have hp1 :=
    F.advantage_multiUserAdaptiveProbGame_multiUserAdaptiveGame_le d users challenges A true n
  refine (Game.advantage_triangle _
    (F.multiUserAdaptiveGame (PMF.pure ∘ d) users challenges A false n) _).trans ?_
  refine (add_le_add hp0 (Game.advantage_triangle _
    (F.multiUserAdaptiveGame (PMF.pure ∘ d) users challenges A true n) _)).trans ?_
  rw [Game.advantage_comm (F.multiUserAdaptiveGame (PMF.pure ∘ d) users challenges A true n)]
  exact (add_le_add le_rfl (add_le_add le_rfl hp1)).trans_eq (by ring)

/-- Unconditional tight concrete reduction from executable `ProbComp` adaptive LR-oracle
multi-user ElGamal (`multiUserAdaptiveProbGame`, using `F.sampleExp` and `F.elGamalEncryptProb`)
to single-instance `DDH`, with factor `2` on left-vs-right `advantage` and zero
`users n * challenges n` hybrid loss. -/
theorem advantage_multiUserAdaptiveProbGame_le_ddh (d : ℕ → F.Desc) (users challenges : ℕ → ℕ)
    (A : ℕ → List Bool → WordOracleComp Unit Bool) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (F.multiUserAdaptiveProbGame d users challenges A false n))
        (ProbComp.eval (F.multiUserAdaptiveProbGame d users challenges A true n)) ≤
      Game.advantage
        (F.ddhRealGame (PMF.pure ∘ d) (F.multiDDHToDDHDistinguisher users challenges
          (F.adaptiveToMultiDDH users challenges A false)) n)
        (F.ddhRandomGame (PMF.pure ∘ d) (F.multiDDHToDDHDistinguisher users challenges
          (F.adaptiveToMultiDDH users challenges A false)) n) +
      Game.advantage
        (F.ddhRealGame (PMF.pure ∘ d) (F.multiDDHToDDHDistinguisher users challenges
          (F.adaptiveToMultiDDH users challenges A true)) n)
        (F.ddhRandomGame (PMF.pure ∘ d) (F.multiDDHToDDHDistinguisher users challenges
          (F.adaptiveToMultiDDH users challenges A true)) n) +
      2 * ((F.order (d n) : ℝ≥0)⁻¹ +
        (2 * users n * (1 + 2 * challenges n) : ℝ≥0) / 2 ^ n) +
      2 * ((users n + challenges n : ℝ≥0) / 2 ^ n) := by
  have hid := F.advantage_multiUserAdaptiveGame_le_ddh (PMF.pure ∘ d) users challenges A n
  simp only [Function.comp_apply, PMF.pure_apply, ite_mul, one_mul, zero_mul,
    tsum_ite_eq, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] at hid
  exact (F.advantage_multiUserAdaptiveProbGame_le_ideal d users challenges A n).trans
    (add_le_add hid le_rfl)

/-- Conditional reduction step helper for ideal-sampling `multiUserAdaptiveGame`, **not** a
standalone concrete computational security endpoint (`#5293`) and **not** using executable
`sampleExp` / `elGamalEncryptProb`: transfers a caller-supplied `(WithinDDH, ε_ddh)` bound across
`multiDDHToDDHDistinguisher ∘ adaptiveToMultiDDH`, assuming `hMap`. Any computational instantiation
of `WithinAdapt` and `WithinDDH` must bound encoded machine description size (`#5285`). -/
theorem DDH.multiUserAdaptive_indistinguishableWithin_of_reduction_ideal
    {AdaptRes DDHRes : Type*} {setup : ℕ → PMF F.Desc} {users challenges : ℕ → ℕ}
    {WithinAdapt : ℕ → AdaptRes → (ℕ → List Bool → WordOracleComp Unit Bool) → Prop}
    {WithinDDH : ℕ → DDHRes → F.DDHDistinguisher → Prop}
    {mapRes : ℕ → AdaptRes → DDHRes} {ε_ddh : ℕ → DDHRes → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      WithinDDH ε_ddh)
    (hMap : ∀ n r A bit, WithinAdapt n r A →
      WithinDDH n (mapRes n r)
        (F.multiDDHToDDHDistinguisher users challenges
          (F.adaptiveToMultiDDH users challenges A bit))) :
    IndistinguishableWithin
      (F.multiUserAdaptiveGame setup users challenges · false)
      (F.multiUserAdaptiveGame setup users challenges · true)
      WithinAdapt
      (fun n r =>
        2 * (ε_ddh n (mapRes n r) +
          (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          (2 * users n * (1 + 2 * challenges n) : ℝ≥0) / 2 ^ n)) := by
  intro n r A hA
  have h0 := hDDH n (mapRes n r) _ (hMap n r A false hA)
  have h1 := hDDH n (mapRes n r) _ (hMap n r A true hA)
  refine (F.advantage_multiUserAdaptiveGame_le_ddh setup users challenges A n).trans ?_
  calc _ ≤ ε_ddh n (mapRes n r) + ε_ddh n (mapRes n r) + _ :=
        add_le_add (add_le_add h0 h1) le_rfl
    _ = _ := by ring

/-- Conditional reduction step helper for executable `ProbComp` `multiUserAdaptiveProbGame`,
**not** a standalone concrete computational security endpoint (`#5293`): transfers a caller-supplied
`(WithinDDH, ε_ddh)` bound across `multiDDHToDDHDistinguisher ∘ adaptiveToMultiDDH`, assuming
`hMap`. Any computational instantiation of `WithinAdapt` and `WithinDDH` must bound encoded machine
description size (`#5285`). -/
theorem DDH.multiUserAdaptiveProb_indistinguishableWithin_of_reduction
    {AdaptRes DDHRes : Type*} {d : ℕ → F.Desc} {users challenges : ℕ → ℕ}
    {WithinAdapt : ℕ → AdaptRes → (ℕ → List Bool → WordOracleComp Unit Bool) → Prop}
    {WithinDDH : ℕ → DDHRes → F.DDHDistinguisher → Prop}
    {mapRes : ℕ → AdaptRes → DDHRes} {ε_ddh : ℕ → DDHRes → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame (PMF.pure ∘ d))
      (F.ddhRandomGame (PMF.pure ∘ d)) WithinDDH ε_ddh)
    (hMap : ∀ n r A bit, WithinAdapt n r A →
      WithinDDH n (mapRes n r)
        (F.multiDDHToDDHDistinguisher users challenges
          (F.adaptiveToMultiDDH users challenges A bit))) :
    IndistinguishableWithin
      (fun A n => ProbComp.eval (F.multiUserAdaptiveProbGame d users challenges A false n))
      (fun A n => ProbComp.eval (F.multiUserAdaptiveProbGame d users challenges A true n))
      WithinAdapt
      (fun n r =>
        2 * (ε_ddh n (mapRes n r) +
          (F.order (d n) : ℝ≥0)⁻¹ +
          (2 * users n * (1 + 2 * challenges n) : ℝ≥0) / 2 ^ n) +
          2 * ((users n + challenges n : ℝ≥0) / 2 ^ n)) := by
  intro n r A hA
  have h0 := hDDH n (mapRes n r) _ (hMap n r A false hA)
  have h1 := hDDH n (mapRes n r) _ (hMap n r A true hA)
  refine (F.advantage_multiUserAdaptiveProbGame_le_ddh d users challenges A n).trans ?_
  calc _ ≤ ε_ddh n (mapRes n r) + ε_ddh n (mapRes n r) + _ + _ :=
        add_le_add (add_le_add (add_le_add h0 h1) le_rfl) le_rfl
    _ = _ := by ring

private theorem length_of_eval_replicate_ne_zero {α : Type} (prog : ProbComp α) :
    ∀ (m : ℕ) (xs : List α), (ProbComp.eval (OracleComp.replicate m prog)) xs ≠ 0 →
      xs.length = m
  | 0, xs, h => by
    simp only [OracleComp.replicate_zero, ProbComp.eval_pure, PMF.pure_apply, ne_eq,
      ite_eq_right_iff, one_ne_zero, imp_false, Classical.not_not] at h
    simp [h]
  | m + 1, xs, h => by
    have hmem : xs ∈ (ProbComp.eval (OracleComp.replicate (m + 1) prog)).support := h
    simp only [OracleComp.replicate_succ, pmf_norm, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff] at hmem
    obtain ⟨_, _, _, ht, rfl⟩ := hmem
    simp [length_of_eval_replicate_ne_zero prog m _ ht]

/-- On any adversary making at most `challenges n` oracle queries, the uncapped executable
`ProbComp` adaptive LR game agrees identically with `multiUserAdaptiveProbGame`. -/
theorem multiUserAdaptiveUncappedProbGame_eq_multiUserAdaptiveProbGame_of_isQueryBounded
    (d : ℕ → F.Desc) (users challenges : ℕ → ℕ)
    (A : ℕ → List Bool → WordOracleComp Unit Bool) (bit : Bool) (n : ℕ)
    (hq : ∀ pks : List (F.Carrier (d n)), pks.length = users n →
      (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, d n, pks⟩)).IsQueryBounded
        (challenges n)) :
    ProbComp.eval (F.multiUserAdaptiveUncappedProbGame d users A bit n) =
      ProbComp.eval (F.multiUserAdaptiveProbGame d users challenges A bit n) := by
  unfold multiUserAdaptiveUncappedProbGame multiUserAdaptiveProbGame
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.eval_runState]
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun α => ?_
  by_cases hα : (ProbComp.eval (OracleComp.replicate (users n) (F.sampleExp n (d n)))) α = 0
  · simp [hα]
  · congr 1
    let pks := α.map fun a => (a : ZMod (F.order (d n))) • F.generator (d n)
    let reply : List Bool → PMF (List Bool) :=
      fun w => ProbComp.eval (F.adaptiveElGamalProbReply (users n) d n pks bit w)
    have hpks_len : pks.length = users n := by
      simp [pks, length_of_eval_replicate_ne_zero _ (users n) α hα]
    have hor : (fun req st =>
        ProbComp.eval (F.adaptiveElGamalProbOracle (users n) (challenges n) d n pks bit req st)) =
        fun req cnt => if cnt < challenges n then (reply req.2).map (·, cnt + 1)
          else PMF.pure ([], cnt) := by
      funext req cnt
      dsimp only [adaptiveElGamalProbOracle, reply]
      split_ifs <;> simp [ProbComp.eval_pure, ← PMF.bind_pure_comp]
    have hunc : (fun req st =>
        ProbComp.eval (F.adaptiveElGamalUncappedProbOracle (users n) d n pks bit req st)) =
        fun req _ => (reply req.2).map (·, ()) := by
      funext req _
      simp [adaptiveElGamalUncappedProbOracle, reply, ← PMF.bind_pure_comp]
    have heq := runWith_capped_eq_uncapped_of_isQueryBounded (challenges n) reply
      (hq pks hpks_len) 0 (by omega)
    rw [← hor, ← hunc] at heq
    have hres :
        (ProbOracleComp.runWith (fun req st => ProbComp.eval
          (F.adaptiveElGamalUncappedProbOracle (users n) d n pks bit req st))
          (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, d n, pks⟩)) ()).bind
          (fun x => PMF.pure x.1) =
        (ProbOracleComp.runWith (fun req st => ProbComp.eval
          (F.adaptiveElGamalProbOracle (users n) (challenges n) d n pks bit req st))
          (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, d n, pks⟩)) 0).bind
          (fun x => PMF.pure x.1) := by
      simpa only [← PMF.bind_pure_comp, Function.comp_def] using heq.symm
    exact congrArg (fun m : PMF Bool => m b) hres

/-- Uniform `IsOraclePPT` IND-CPA security for executable `ProbComp` query-capped adaptive
LR-oracle multi-user, multi-challenge group-element ElGamal (`multiUserAdaptiveProbGame`, using
`F.sampleExp` and `F.elGamalEncryptProb`) under `F.DDH (PMF.pure ∘ d)`. -/
theorem DDH.multiUserAdaptiveProb_indcpa {d : ℕ → F.Desc} {users challenges : ℕ → ℕ}
    (hDDH : F.DDH (PMF.pure ∘ d))
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ∀ A : ℕ → List Bool → WordOracleComp Unit Bool, IsOraclePPT encBool A →
      Negligible (fun n => Game.advantage
        (ProbComp.eval (F.multiUserAdaptiveProbGame d users challenges A false n))
        (ProbComp.eval (F.multiUserAdaptiveProbGame d users challenges A true n))) := by
  intro A hA
  have hideal := DDH.multiUserAdaptive_indcpa_ideal hDDH husers hchallenges A hA
  have husers_poly : PolynomiallyBounded users := husers.polynomiallyBounded
  have hchall_poly : PolynomiallyBounded challenges := hchallenges.polynomiallyBounded
  negligible using F.advantage_multiUserAdaptiveProbGame_le_ideal d users challenges A

/-- Uniform `IsOraclePPT` IND-CPA security for executable `ProbComp` uncapped adaptive LR-oracle
multi-user, multi-challenge group-element ElGamal (`multiUserAdaptiveUncappedProbGame`, using
`F.sampleExp` and `F.elGamalEncryptProb`) for any polynomial-time group description schedule `d`
under `F.DDH (PMF.pure ∘ d)`. -/
theorem DDH.multiUserAdaptiveUncappedProb_indcpa {d : ℕ → F.Desc} {users : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hDDH : F.DDH (PMF.pure ∘ d))
    (husers : ComputableInPolyTime users encUnary encUnary) :
    ∀ A : ℕ → List Bool → WordOracleComp Unit Bool, IsOraclePPT encBool A →
      Negligible (fun n => Game.advantage
        (ProbComp.eval (F.multiUserAdaptiveUncappedProbGame d users A false n))
        (ProbComp.eval (F.multiUserAdaptiveUncappedProbGame d users A true n))) := by
  intro A hA
  obtain ⟨Q₀, _, hQ₀, hbounds⟩ := hA.exists_computable_queryBound
  obtain ⟨cq, dq, hqle⟩ := polynomiallyBounded_iff_le.mp hQ₀
  obtain ⟨ce, ke, hele⟩ := F.exists_length_encode_le
  let dLen : ℕ → ℕ := fun n => (F.encDesc (d n)).length
  let pkBound : ℕ → ℕ :=
    fun n => 2 * n + 2 * dLen n + users n * (2 * (ce * (dLen n + 1) ^ ke) + 2) + 2
  let challenges : ℕ → ℕ := fun n => cq * (n + pkBound n + 1) ^ dq
  have hdLen : ComputableInPolyTime dLen encUnary encUnary :=
    (ComputableInPolyTime.encoding_length F.encDesc).comp hd
  have hpkBound : ComputableInPolyTime pkBound encUnary encUnary := by
    unfold pkBound
    polytime
  have hch : ComputableInPolyTime challenges encUnary encUnary := by
    unfold challenges
    polytime
  have hcap := isQueryBounded_uncapped_pk d users challenges Q₀ A hele hqle hbounds (fun _ => rfl)
  have hneg := DDH.multiUserAdaptiveProb_indcpa hDDH husers hch A hA
  refine negligible_of_le hneg fun n => le_of_eq ?_
  have hcap_n : ∀ pks : List (F.Carrier (d n)), pks.length = users n →
      (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, d n, pks⟩)).IsQueryBounded
        (challenges n) :=
    fun pks hpks => hcap n (d n) (by simp) pks hpks
  rw [F.multiUserAdaptiveUncappedProbGame_eq_multiUserAdaptiveProbGame_of_isQueryBounded
      d users challenges A false n hcap_n,
    F.multiUserAdaptiveUncappedProbGame_eq_multiUserAdaptiveProbGame_of_isQueryBounded
      d users challenges A true n hcap_n]

end AdaptiveReductions

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
