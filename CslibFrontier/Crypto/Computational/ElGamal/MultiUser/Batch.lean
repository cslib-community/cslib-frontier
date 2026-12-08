/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.ElGamal.ProbComp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Crypto.Game.Repeat
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime

/-!
# Tight Batch Multi-User, Multi-Challenge ElGamal IND-CPA Security

Original Lean formalization of batch multi-user, multi-challenge IND-CPA security for
multiplicative group-element ElGamal over any `DecodablePrimeOrderGroupFamily`, building on the
Multi-DDH (I) random self-reduction of [BonehShoup2023] (Section 10.11, Exercises 10.8, 10.9, and
10.11, pp. 425–426) and the single-user group-element ElGamal formulation of `ElGamal.Decodable`
([BonehShoup2023], Section 11.5, Exercise 11.5(a), p. 459), motivated by the tight multi-user
DDH paradigm of [BellareBoldyrevaMicali2000] (no numbered theorem locator is claimed from
[BellareBoldyrevaMicali2000], whose proceedings PDF was not inspected locally).

This module provides:
* Typed adversary interface records (`MultiUserPKInput`, `MultiUserChallengeQuery`,
  `MultiUserChoiceOut`, `MultiUserGuessInput`) with named `enc_structure` encodings and
  `decodeQueryWord`.
* Shared `ProbComp` exponent-sampling and encryption bridges
  (`advantage_single_elGamalEncryptProb_le`, `advantage_replicate_sampleExp_iid_le`) and Multi-DDH
  public-key projection (`multiDDHPKInput`).
* **Batch multi-user, multi-challenge IND-CPA (`MultiUserBatchAdversary`):** a two-stage closed
  adversary `(choose, guess)` receives `users n` independent public keys, outputs up to
  `challenges n` challenge triples `(userIdx, m₀, m₁)` validated on the fly via `F.isElem`, and
  distinguishes all resulting left/right ciphertexts. We prove an unconditional factor-`1` tight
  reduction to `MultiDDH` and `DDH` (`advantage_multiUserBatchGame_le_ddh`, with factor `2` on
  left-vs-right two-world `Game.advantage` and zero `users n * challenges n` hybrid loss),
  bridge via `F.sampleExp` and `F.elGamalEncryptProb` with additive loss
  `(users n + challenges n) / 2 ^ n` per world (`advantage_multiUserBatchProbGame_le_ddh`), and
  obtain uniform strict-PPT asymptotic security (`DDH.multiUserBatchProb_indcpa`).

## Scope and modeling differences

* Messages are encoded group elements (`F.Carrier d`), validated by `F.isElem` (matching
  `ElGamal.Decodable`), rather than arbitrary bit-strings via Hashed ElGamal.
* Executable `ProbComp` endpoints (`multiUserBatchProbGame`) sample user keys with `F.sampleExp`
  and encrypt with `F.elGamalEncryptProb` for a deterministic group-description schedule
  `d : ℕ → F.Desc`, incurring explicit `(users n + challenges n) / 2 ^ n` sampling error per world.
* The ideal-sampling theorem (`DDH.multiUserBatch_indcpa_ideal`) draws exponents exactly uniformly
  from `PMF.uniformOfFintype (ZMod (F.order d))` for an arbitrary setup distribution `setup`.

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
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserBatchGame`: ideal-sampling intermediate game
  using `PMF.uniformOfFintype`.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.multiUserBatchProb_indcpa`: uniform strict-PPT
  IND-CPA security of executable `multiUserBatchProbGame` under `DDH`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_multiUserBatchProbGame_le_ddh`:
  unconditional tight concrete advantage bound from the executable `ProbComp` batch game to
  single-instance `DDH`.

## Ideal-sampling steps

The following lemmas operate on exact-uniform `PMF.uniformOfFintype` intermediate games (`*_ideal`,
steps toward `DDH.multiUserBatchProb_indcpa`, not executable-scheme endpoints):

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.multiUserBatch_indcpa_ideal`: ideal-sampling
  asymptotic step for arbitrary `setup : ℕ → PMF F.Desc`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_multiUserBatchGame_le_ddh`: unconditional
  tight concrete reduction inequality for the ideal-sampling game.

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

theorem encCarrierList_eq_map (F : PrimeOrderGroupFamily) (d : F.Desc)
    (l : List (F.Carrier d)) :
    encList ⟨F.encode d, F.encode_injective d⟩ l = encList encBits (l.map (F.encode d)) := by
  simp [encList, List.flatMap_map, Function.comp_def]

theorem elemGuard_eq_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (m : List Bool) (hm : F.isElem (d, m) = true) :
    ∃ x : ZMod (F.order d), m = F.encode d (x • F.generator d) := by
  obtain ⟨y, _, hy⟩ := F.exists_decode_eq_some_of_isElem hm
  obtain ⟨x, rfl⟩ := F.smul_generator_surjective d y
  exact ⟨x, hy.symm⟩

private theorem piFin_prod_uniformOfFintype (G : Type*) [Fintype G] [Nonempty G] (u q : ℕ) :
    (PMF.iid (PMF.iid (PMF.uniformOfFintype G) q) u).map
        (fun f (p : Fin u × Fin q) => f p.1 p.2) =
      PMF.uniformOfFintype (Fin u × Fin q → G) := by
  have hiid : ∀ k, PMF.iid (PMF.uniformOfFintype G) k = PMF.uniformOfFintype (Fin k → G) :=
    PMF.iid_uniformOfFintype
  rw [hiid q]
  simp_rw [PMF.iid_eq_pi, PMF.pi_uniformOfFintype]
  exact PMF.uniformOfFintype_map_equiv (Equiv.curry (Fin u) (Fin q) G).symm


/-- Extract the `MultiUserPKInput` view from a `F.MultiDDHInput`. -/
@[expose] def multiDDHPKInput (F : DecodablePrimeOrderGroupFamily) (x : F.MultiDDHInput) :
    MultiUserPKInput F.toPrimeOrderGroupFamily :=
  ⟨x.secParam, x.groupParameters, x.blocks.map Prod.fst⟩

theorem computableInPolyTime_multiDDHPKInput (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (multiDDHPKInput F) F.encMultiDDHInput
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
    simp [multiDDHPKInput, encMultiUserPKInput_apply, encProd_apply,
      encCarrierList_eq_map, proj, toRaw]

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
  polytime

theorem MultiUserBatchAdversary.isPPT_batchToMultiDDH
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary)
    {A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) (bit : Bool) :
    (F.batchToMultiDDH users challenges A bit).IsPPT := by
  rw [MultiDDHDistinguisher.isPPT_iff]
  have hchoose : IsPPTOn F.encMultiDDHInput encMultiUserChoiceOut
      (fun x => A.choose x.secParam x.groupParameters (x.blocks.map Prod.fst)) :=
    hA.1.preprocess (computableInPolyTime_multiDDHPKInput F)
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

theorem iid_multiDDHRealBlockLaw_eq (d : F.Desc) (u q : ℕ) :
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

theorem iid_multiDDHRandomBlockLaw_eq (d : F.Desc) (u q : ℕ) :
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

private theorem multiDDHRealGame_batchToMultiDDH (setup : ℕ → PMF F.Desc)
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
  rw [hx0_eq ⟨i, hi⟩, hx1_eq ⟨i, hi⟩, F.add_encode, F.add_encode]
  have hshift : σ γ (⟨out.queries[i].userIdx, hu⟩, ⟨i, hk⟩) =
      γ (⟨out.queries[i].userIdx, hu⟩, ⟨i, hk⟩) + (x0 ⟨i, hi⟩ - x1 ⟨i, hi⟩) := by
    simp [σ, shift, hi]
  rw [hshift]
  congr 2; apply congrArg (F.encode d)
  rw [← add_smul, ← add_smul]
  exact congrArg (· • F.generator d) (by ring)

private theorem multiDDHRandomGame_batchToMultiDDH_false_eq_true (setup : ℕ → PMF F.Desc)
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

private theorem advantage_multiUserBatchGame_le_multiDDH (setup : ℕ → PMF F.Desc)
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

theorem advantage_single_elGamalEncryptProb_le (d : ℕ → F.Desc) (n : ℕ)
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

/-- Sampling `u` public-key exponents with `F.sampleExp` instead of exactly uniformly costs at
most `u / 2 ^ n` in advantage, for any continuation `k` on the exponent list. -/
theorem advantage_replicate_sampleExp_iid_le (d : ℕ → F.Desc) (u n : ℕ)
    (k : List (ZMod (F.order (d n))) → Game) :
    Game.advantage
      ((ProbComp.eval (OracleComp.replicate u (F.sampleExp n (d n)))).bind
        (k ∘ List.map Nat.cast))
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order (d n)))) u).bind fun α =>
        k (List.ofFn α)) ≤ (u : ℝ≥0) * (1 / 2 ^ n) := by
  have hmap := Game.advantage_replicate_iid_le u
    ((Nat.cast : ℕ → ZMod (F.order (d n))) <$> F.sampleExp n (d n))
    (PMF.uniformOfFintype (ZMod (F.order (d n))))
    (fun k => by
      rw [ProbComp.eval_map, PMF.bind_map]
      exact F.advantage_bind_sampleExp_le n (d n) k) k
  have hrep_map :
      ProbComp.eval (OracleComp.replicate u
        ((Nat.cast : ℕ → ZMod (F.order (d n))) <$> F.sampleExp n (d n))) =
      (ProbComp.eval (OracleComp.replicate u (F.sampleExp n (d n)))).map (List.map Nat.cast) := by
    simp [OracleComp.replicate_map, ProbComp.eval_map]
  rwa [hrep_map, PMF.bind_map] at hmap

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
  have hlhs : ProbComp.eval (F.multiUserBatchProbGame d users challenges A bit n) =
      (ProbComp.eval (OracleComp.replicate (users n) (F.sampleExp n (d n)))).bind
        (k_α ∘ List.map Nat.cast) := by
    simp only [multiUserBatchProbGame, k_α, ProbComp.eval_bind, Function.comp_def]
    congr 1; funext α
    have hdo : (do let a ← α; pure (↑a : ZMod (F.order (d n)))) = α.map Nat.cast := by
      simp [List.map_eq_flatMap]
    rw [hdo]
    simp [List.map_map, Function.comp_def, apply_ite ProbComp.eval, ProbComp.eval_bind,
      ProbComp.eval_pure]
  rw [hlhs]
  exact F.advantage_replicate_sampleExp_iid_le d (users n) n k_α

private theorem advantage_multiUserBatchProbGame_multiUserBatchGame_le (d : ℕ → F.Desc)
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
  exact (Game.advantage_four_hop_le
    (F.advantage_multiUserBatchProbGame_multiUserBatchGame_le d users challenges A false n)
    (F.advantage_multiUserBatchProbGame_multiUserBatchGame_le d users challenges A true n)).trans_eq
    (by ring)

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

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
