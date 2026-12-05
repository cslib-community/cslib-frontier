/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ElGamal
public import CslibFrontier.Crypto.Computational.ElGamal.ProbComp
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Probabilistic.Time.Capture
import CslibFrontier.Crypto.Game.FourHop

/-!
# Concrete security for multiplicative ElGamal encryption

This module provides explicit multi-tape TM step-count simulation bounds, exact finite advantage
inequalities, and caller-parameterized concrete reduction transfers for multiplicative ElGamal
public-key encryption (`CslibFrontier/Crypto/Computational/ElGamal.lean` and
`CslibFrontier/Crypto/Computational/ElGamal/ProbComp.lean`, [BonehShoup2023], Exercise 11.5(a),
p. 459; in contrast, Theorem 11.5, pp. 448–451, uses hashed ElGamal's KDF and symmetric-encryption
hybrid).

## Model scope and resource accounting

* **Transition budgets vs. finite-control size:** `WithinDDHTime` and `WithinDDHTimeUpTo` (and
  similarly `WithinElGamalTime`, `WithinElGamalTimeUpTo`) bound only the halting step schedule `T`
  on `ComputesInTimeOn`; at a fixed security parameter `n`, they quantify over arbitrary
  finite-control machines without bounding tape/state or description size. Over prime-order groups
  of order ≥ 2, a per-parameter finite lookup table runs in `m + 3` transitions independent of
  table size and achieves constant DDH advantage (`≥ 1/2` as recognized mass approaches `1`), so a
  concrete `DDHWithin` assumption instantiated with `WithinDDHTime` and negligible `ε` along all
  polynomial profiles is unsatisfiable. Therefore this module keeps `WithinDDHTime` /
  `WithinElGamalTime` solely for the explicit reducer simulation
  (`withinDDHTime_elGamalMsgToDDHDistinguisherWith` and
  `withinDDHTimeUpTo_elGamalMsgToDDHDistinguisher`), states finite security via unconditional
  reducer-advantage inequalities (`advantage_elGamalEncryptProb_le_ideal`) and caller-supplied
  resource predicates (`DDHWithin.indcpaWithin_*_of_reduction`), and leaves uniform asymptotic
  `INDCPAOn` / `INDCPA` to `CslibFrontier/Crypto/Computational/ElGamal/ProbComp.lean`
  (`DDH.indcpaOn_elGamalEncryptProb`, `DDH.indcpa_elGamalBitEncryptProb`).
* **Sampling loss and strict-PPT requirements:** the strict-PPT scheme `(F.elGamalKeyGenProb d,
  F.elGamalEncryptProb encodeMsg d)` draws exponents via near-uniform modular sampling
  (`sampleModNat` in `CslibFrontier/Crypto/Computational/ElGamal/ProbComp.lean`), adding a
  `4 / 2 ^ n` statistical sampling term via `Game.advantage_four_hop_le` alongside `2` times the
  DDH reduction advantage, and requires a polynomial-time group-description schedule
  `d : ℕ → F.Desc` (`ComputableInPolyTime d encUnary F.encDesc`) for strict-PPT scheme realization
  (`isPPTOn_elGamalKeyGenProb`, `isPPTOn_elGamalEncryptProb`).

## Main definitions

* `Cslib.Crypto.Encryption.WithinElGamalTime` and
  `Cslib.Crypto.Encryption.WithinElGamalTimeUpTo`: two-stage TM transition-step predicates for an
  `Encryption.AdversaryOf`.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinDDHTime` and
  `Cslib.Crypto.PrimeOrderGroupFamily.WithinDDHTimeUpTo`: TM transition-step predicates for a
  `DDHDistinguisher` (without finite-control / description-size limits).
* `Cslib.Crypto.PrimeOrderGroupFamily.DDHWithin`: concrete DDH assumption expressed via
  `Game.IndistinguishableWithin` over a caller-supplied `(Within, ε)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.elGamalDDHTimeBound`,
  `Cslib.Crypto.PrimeOrderGroupFamily.elGamalDDHScalarBound`, and
  `Cslib.Crypto.PrimeOrderGroupFamily.elGamalGuessLenBound`: explicit polynomial TM overhead maps
  from ElGamal adversary step budgets to DDH distinguisher step budgets.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.withinDDHTime_elGamalMsgToDDHDistinguisherWith` and
  `Cslib.Crypto.PrimeOrderGroupFamily.withinDDHTimeUpTo_elGamalMsgToDDHDistinguisher`: explicit TM
  step-count simulation bounds for `elGamalMsgToDDHDistinguisherWith` and
  `elGamalMsgToDDHDistinguisher`.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_elGamalEncryptProb_le_ideal`: unconditional concrete
  IND-CPA bound for `(F.elGamalKeyGenProb d, F.elGamalEncryptProb encodeMsg d)` against the two
  constructed DDH reducers' advantages plus `4 / 2 ^ n`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDHWithin.indcpaWithin_elGamalMsgCPAGameWith_of_reduction_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDHWithin.indcpaWithin_elGamalMsgCPAGameOn_of_reduction_le`,
  and
  `Cslib.Crypto.PrimeOrderGroupFamily.DDHWithin.indcpaWithin_elGamalEncryptProb_of_reduction_le`:
  concrete reduction transfers against any caller-supplied `DDHWithin` instance.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Attack Game 10.6 and Definition 10.8 (pp. 410–411), Attack Game
  11.1 (p. 436), and Exercise 11.5(a) (p. 459).
-/

@[expose] public section

namespace Cslib.Crypto

open Cslib.Encoding Cslib.Probability Turing Turing.MultiTapeTM Turing.MultiTapePTM

namespace Encryption

/-- A two-stage TM step-count bound on `adversary : Encryption.AdversaryOf Msg`: `T.1 m` bounds
`adversary.choose` transitions on encoded `(n, pk)` inputs of length `m`, and `T.2 m` bounds
`adversary.guess` transitions on `encGuessInput (n, st, ct)` inputs of length `m`. This predicate
does not restrict finite-control / description size. -/
def WithinElGamalTime {Msg : Type} (encMsg : Msg ↪ List Bool) (_n : ℕ)
    (T : (ℕ → ℕ) × (ℕ → ℕ)) (adversary : AdversaryOf Msg) : Prop :=
  ComputesInTimeOn (encProd encUnary Encoding.encBits) (encChoiceOut encMsg)
    (fun p => T.1 (encProd encUnary Encoding.encBits p).length)
    (fun p => adversary.choose p.1 p.2) ∧
  ComputesInTimeOn encGuessInput Encoding.encBool
    (fun x => T.2 (encGuessInput x).length)
    (fun (n, state, ciphertext) => adversary.guess n state ciphertext)

/-- Scalar `(n, t)` restriction of `WithinElGamalTime` bounding `adversary.choose` transitions by
`t` on encoded `(n, pk)` inputs of length at most `pkLen n` and `adversary.guess` transitions by
`t` on `encGuessInput` inputs of length at most `guessLen n t`. -/
def WithinElGamalTimeUpTo {Msg : Type} (encMsg : Msg ↪ List Bool)
    (pkLen : ℕ → ℕ) (guessLen : ℕ → ℕ → ℕ) (n t : ℕ) (adversary : AdversaryOf Msg) : Prop :=
  ∃ T : (ℕ → ℕ) × (ℕ → ℕ),
    (∀ m ≤ pkLen n, T.1 m ≤ t) ∧
    (∀ m ≤ guessLen n t, T.2 m ≤ t) ∧
    WithinElGamalTime encMsg n T adversary

end Encryption

namespace PrimeOrderGroupFamily

variable (F : PrimeOrderGroupFamily)

/-! ### Concrete DDH resource predicates -/

/-- A `F.DDHDistinguisher` runs within step budget `T : ℕ → ℕ` (a function of the encoded
`DDHInput` word length) when it is realized by a multi-tape probabilistic TM halting within
`T (F.encDDHInput x).length` transitions on every `x : F.DDHInput`. This bounds only transitions,
without restricting finite-control or description size. -/
def WithinDDHTime (_n : ℕ) (T : ℕ → ℕ) (distinguisher : F.DDHDistinguisher) : Prop :=
  ComputesInTimeOn F.encDDHInput Encoding.encBool
    (fun x => T (F.encDDHInput x).length)
    (fun x => distinguisher x.secParam x.groupParameters
      x.leftPublic x.rightPublic x.candidateShared)

/-- Scalar concrete transition-step budget for a `F.DDHDistinguisher`: on all encoded `DDHInput`
words of length at most `maxLen n`, its runtime profile `T` is bounded by `t`. -/
def WithinDDHTimeUpTo (maxLen : ℕ → ℕ) (n t : ℕ) (distinguisher : F.DDHDistinguisher) : Prop :=
  ∃ T : ℕ → ℕ, (∀ m ≤ maxLen n, T m ≤ t) ∧ F.WithinDDHTime n T distinguisher

/-- **Concrete DDH assumption** ([BonehShoup2023], Attack Game 10.6 and Definition 10.8,
pp. 410–411): every DDH distinguisher obeying caller-supplied `Within n r` has distinguishing
advantage between `ddhRealGame setup` and `ddhRandomGame setup` at most `ε n r`. Coherent
instantiations must restrict finite-control / description size or restrict to uniform machine
families rather than per-parameter transition budgets alone. -/
def DDHWithin {Resource : Type*} (setup : ℕ → PMF F.Desc)
    (Within : ℕ → Resource → F.DDHDistinguisher → Prop) (ε : ℕ → Resource → NNReal) : Prop :=
  Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup) Within ε

/-- Explicit polynomial TM overhead function mapping stage-1/stage-2 adversary step bounds
`(T.1, T.2)` to the resulting DDH distinguisher runtime bound in the encoded `DDHInput` length `m`,
parameterized by the fixed deterministic glue constants `(c, d)`. -/
def elGamalDDHTimeBound (c d : ℕ) (T : (ℕ → ℕ) × (ℕ → ℕ)) (m : ℕ) : ℕ :=
  let s1 := c * (m + 1) ^ d + Finset.sup (Finset.range (m + 1)) T.1
  s1 + c * (s1 + 1) ^ d + 2 * Finset.sup (Finset.range (c * (s1 + 1) ^ d + 1)) T.2

/-- Explicit scalar step budget mapping an ElGamal scalar budget `t` (up to `DDHInput` word length
`m`) to the resulting DDH scalar step budget with fixed deterministic glue constants `(c, d)`. -/
def elGamalDDHScalarBound (c d m t : ℕ) : ℕ :=
  let s1 := c * (m + 1) ^ d + t
  s1 + c * (s1 + 1) ^ d + 2 * t

/-- Stage-2 guess-input length bound in the scalar ElGamal predicate
`WithinElGamalTimeUpTo` at `DDHInput` word length bound `m` and step budget `t`. -/
def elGamalGuessLenBound (c d : ℕ) (maxLen : ℕ → ℕ) (n t : ℕ) : ℕ :=
  c * (c * (maxLen n + 1) ^ d + t + 1) ^ d

/-! ### Private multi-tape TM pair and timing helpers -/

section Helpers

private structure ElGamalDDHState (F : PrimeOrderGroupFamily) where
  secParam : ℕ
  groupParameters : F.Desc
  encodedPk : List Bool
  rightEncoded : List Bool
  sharedEncoded : List Bool

private enc_structure encElGamalDDHState (F : PrimeOrderGroupFamily) : ElGamalDDHState F where
  secParam : encUnary,
  groupParameters : F.encDesc,
  encodedPk : Encoding.encBits,
  rightEncoded : Encoding.encBits,
  sharedEncoded : Encoding.encBits

private def ddhPkInput (x : F.DDHInput) : ℕ × List Bool :=
  (x.secParam, encProd F.encDesc Encoding.encBits
    (x.groupParameters, F.encode x.groupParameters x.leftPublic))

private lemma length_ddhPkInput_le (x : F.DDHInput) :
    (encProd encUnary Encoding.encBits (F.ddhPkInput x)).length ≤ (F.encDDHInput x).length := by
  have henc : ∀ w : List Bool, (Encoding.encBits w).length = w.length := fun _ => rfl
  rw [F.encDDHInput_apply]
  change (encProd encUnary Encoding.encBits (F.ddhPkInput x)).length ≤
    (encProd encUnary (encProd F.encDesc (encProd Encoding.encBits
      (encProd Encoding.encBits Encoding.encBits))) _).length
  simp only [ddhPkInput, length_encProd, henc]
  omega

private lemma computableInPolyTime_ddhPkInput :
    ComputableInPolyTime F.ddhPkInput F.encDDHInput (encProd encUnary Encoding.encBits) := by
  refine (by fun_prop : ComputableInPolyTime (fun x : F.DDHInput => x.secParam)
    F.encDDHInput encUnary).prod ?_
  refine .encoding_comp ((by fun_prop : ComputableInPolyTime
      (fun x : F.DDHInput => x.groupParameters) F.encDDHInput F.encDesc).prod ?_)
  fun_prop

private def ddhKeepState (x : F.DDHInput) : ElGamalDDHState F :=
  ⟨x.secParam, x.groupParameters,
    encProd F.encDesc Encoding.encBits (x.groupParameters, F.encode x.groupParameters x.leftPublic),
    F.encode x.groupParameters x.rightPublic,
    F.encode x.groupParameters x.candidateShared⟩

private lemma computableInPolyTime_ddhKeepState :
    ComputableInPolyTime F.ddhKeepState F.encDDHInput (F.encElGamalDDHState) := by
  refine (by fun_prop : ComputableInPolyTime
    (fun s : ElGamalDDHState F => s) F.encElGamalDDHState F.encElGamalDDHState).comp ?_
  have h1 : ComputableInPolyTime (fun x : F.DDHInput => x.secParam) F.encDDHInput encUnary := by
    fun_prop
  have h2 : ComputableInPolyTime (fun x : F.DDHInput => x.groupParameters)
      F.encDDHInput F.encDesc := by fun_prop
  have hpk : ComputableInPolyTime (fun x : F.DDHInput => (F.ddhPkInput x).2) F.encDDHInput
      Encoding.encBits :=
    .encoding_comp (h2.prod (by fun_prop))
  have h4 : ComputableInPolyTime (fun x : F.DDHInput => F.encode x.groupParameters x.rightPublic)
      F.encDDHInput Encoding.encBits := by fun_prop
  have h5 : ComputableInPolyTime
      (fun x : F.DDHInput => F.encode x.groupParameters x.candidateShared)
      F.encDDHInput Encoding.encBits := by fun_prop
  exact ComputableInPolyTime.of_enc_eq (h1.prod (h2.prod (hpk.prod (h4.prod h5)))) fun x => by
    rw [encElGamalDDHState_apply]
    rfl

private def stage2Guard {Msg : Type} (guard : ℕ → F.Desc → List Bool → Msg → Msg → Bool)
    (p : F.ElGamalDDHState × Encryption.ChoiceOut Msg) : Bool :=
  guard p.1.secParam p.1.groupParameters p.1.encodedPk
    (Encryption.ChoiceOut.msg₀ p.2) (Encryption.ChoiceOut.msg₁ p.2)

private def stage2GuessInput {Msg : Type} (encodeMsg : F.Desc → Msg → List Bool) (bit : Bool)
    (p : F.ElGamalDDHState × Encryption.ChoiceOut Msg) : ℕ × List Bool × List Bool :=
  let m := if bit then Encryption.ChoiceOut.msg₁ p.2 else Encryption.ChoiceOut.msg₀ p.2
  let ct := encProd Encoding.encBits Encoding.encBits
    (p.1.rightEncoded, F.add (p.1.groupParameters, p.1.sharedEncoded,
      encodeMsg p.1.groupParameters m))
  (p.1.secParam, Encryption.ChoiceOut.state p.2, ct)

private lemma computableInPolyTime_ddhField {Msg β : Type} (encMsg : Msg ↪ List Bool)
    (encβ : β ↪ List Bool) (f : ElGamalDDHState F → β)
    (hf : ComputableInPolyTime f F.encElGamalDDHState encβ) :
    ComputableInPolyTime (fun p : F.ElGamalDDHState × Encryption.ChoiceOut Msg => f p.1)
      (encProd F.encElGamalDDHState (Encryption.encChoiceOut encMsg)) encβ :=
  hf.comp (ComputableInPolyTime.fst _ _)

private lemma computableInPolyTime_choiceMsgs {Msg : Type} (encMsg : Msg ↪ List Bool) :
    ComputableInPolyTime
      (fun p : F.ElGamalDDHState × Encryption.ChoiceOut Msg => Encryption.ChoiceOut.msgs p.2)
      (encProd F.encElGamalDDHState (Encryption.encChoiceOut encMsg))
      (encProd encMsg encMsg) :=
  (ComputableInPolyTime.snd _ _).fst'

private lemma computableInPolyTime_stage2Guard {Msg : Type} {encMsg : Msg ↪ List Bool}
    {guard : ℕ → F.Desc → List Bool → Msg → Msg → Bool}
    (hguard : ComputableInPolyTime (fun (n, d, pk, m₀, m₁) => guard n d pk m₀ m₁)
      (F.encElGamalMsgGuardInput encMsg) Encoding.encBool) :
    ComputableInPolyTime (F.stage2Guard guard)
      (encProd F.encElGamalDDHState (Encryption.encChoiceOut encMsg)) Encoding.encBool := by
  have hm01 := F.computableInPolyTime_choiceMsgs encMsg
  have hn := computableInPolyTime_ddhField F encMsg encUnary (fun s => s.secParam) (by fun_prop)
  have hd :=
    computableInPolyTime_ddhField F encMsg F.encDesc (fun s => s.groupParameters) (by fun_prop)
  have hpk :=
    computableInPolyTime_ddhField F encMsg Encoding.encBits (fun s => s.encodedPk) (by fun_prop)
  exact hguard.comp (hn.prod (hd.prod (hpk.prod (hm01.fst'.prod hm01.snd'))))

private lemma computableInPolyTime_stage2GuessInput {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encodeMsg : F.Desc → Msg → List Bool}
    (hencMsg : ComputableInPolyTime (fun p => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) Encoding.encBits) (bit : Bool) :
    ComputableInPolyTime (F.stage2GuessInput encodeMsg bit)
      (encProd F.encElGamalDDHState (Encryption.encChoiceOut encMsg)) Encryption.encGuessInput := by
  have hm01 := F.computableInPolyTime_choiceMsgs encMsg
  have hm : ComputableInPolyTime
      (fun p => if bit then Encryption.ChoiceOut.msg₁ p.2 else Encryption.ChoiceOut.msg₀ p.2)
      (encProd F.encElGamalDDHState (Encryption.encChoiceOut encMsg)) encMsg := by
    cases bit
    · exact hm01.fst'
    · exact hm01.snd'
  have hd :=
    computableInPolyTime_ddhField F encMsg F.encDesc (fun s => s.groupParameters) (by fun_prop)
  have hshared := computableInPolyTime_ddhField F encMsg Encoding.encBits
    (fun s => s.sharedEncoded) (by fun_prop)
  have hright :=
    computableInPolyTime_ddhField F encMsg Encoding.encBits (fun s => s.rightEncoded) (by fun_prop)
  have hn := computableInPolyTime_ddhField F encMsg encUnary (fun s => s.secParam) (by fun_prop)
  have hadd : ComputableInPolyTime
      (fun p => F.add (p.1.groupParameters, p.1.sharedEncoded,
        encodeMsg p.1.groupParameters
          (if bit then Encryption.ChoiceOut.msg₁ p.2 else Encryption.ChoiceOut.msg₀ p.2)))
      (encProd F.encElGamalDDHState (Encryption.encChoiceOut encMsg)) Encoding.encBits :=
    F.computableInPolyTime_add.comp (hd.prod (hshared.prod (hencMsg.comp (hd.prod hm))))
  exact hn.prod (((ComputableInPolyTime.snd _ _).snd').prod (.encoding_comp (hright.prod hadd)))

private lemma eval_and_cond_eq (ok : Bool) (prog : ProbComp Bool) :
    PMF.map (fun b => ok && b) prog.eval = (if ok then prog else pure false).eval := by
  cases ok
  · exact PMF.map_const prog.eval false
  · exact PMF.map_id prog.eval

private lemma elGamal_reduction_stage1_bounds {Msg : Type} {encMsg : Msg ↪ List Bool} :
    ∃ t₁ : ℕ → ℕ, PolynomiallyBounded t₁ ∧
      ∀ {adversary : Encryption.AdversaryOf Msg} {T₁ : ℕ → ℕ},
        ComputesInTimeOn (encProd encUnary Encoding.encBits) (Encryption.encChoiceOut encMsg)
          (fun p => T₁ (encProd encUnary Encoding.encBits p).length)
          (fun p => adversary.choose p.1 p.2) →
        ComputesInTimeOn F.encDDHInput
          (encProd F.encElGamalDDHState (Encryption.encChoiceOut encMsg))
          (fun x => t₁ (F.encDDHInput x).length + Finset.sup
            (Finset.range ((F.encDDHInput x).length + 1)) T₁)
          (fun x => (fun choice => (F.ddhKeepState x, choice)) <$>
            adversary.choose x.secParam (F.ddhPkInput x).2) := by
  obtain ⟨t_pk, _, ht_pk, _, hpk⟩ := F.computableInPolyTime_ddhPkInput.exists_bounds
  obtain ⟨t_k, ht_k, hpair⟩ := ComputesInTimeOn.pair_poly F.computableInPolyTime_ddhKeepState
  refine ⟨fun m => t_k m + (2 * t_pk m + 4), ?_, ?_⟩
  · exact ht_k.add (((PolynomiallyBounded.const 2).mul ht_pk).add (PolynomiallyBounded.const 4))
  · intro adversary T₁ hchoose
    have hpre := (hchoose.preprocess hpk).mono fun x => by
      have hlen : (encProd encUnary Encoding.encBits (F.ddhPkInput x)).length <
          (F.encDDHInput x).length + 1 := Nat.lt_succ_of_le (F.length_ddhPkInput_le x)
      exact Nat.add_le_add_right
        (Nat.add_le_add_left (Finset.le_sup (Finset.mem_range.mpr hlen)) _) 4
    exact (hpair hpre).mono fun x => by
      dsimp only
      omega

private lemma elGamal_reduction_stage2_bounds {Msg : Type} {encMsg : Msg ↪ List Bool}
    {guard : ℕ → F.Desc → List Bool → Msg → Msg → Bool}
    (hguard : ComputableInPolyTime (fun (n, d, pk, m₀, m₁) => guard n d pk m₀ m₁)
      (F.encElGamalMsgGuardInput encMsg) Encoding.encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (hencMsg : ComputableInPolyTime (fun p => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) Encoding.encBits)
    (bit : Bool) :
    ∃ t₂ len₂ : ℕ → ℕ, PolynomiallyBounded t₂ ∧ PolynomiallyBounded len₂ ∧
      ∀ {adversary : Encryption.AdversaryOf Msg} {T₂ : ℕ → ℕ},
        ComputesInTimeOn Encryption.encGuessInput Encoding.encBool
          (fun x => T₂ (Encryption.encGuessInput x).length)
          (fun (n, st, ct) => adversary.guess n st ct) →
        ComputesInTimeOn (encProd F.encElGamalDDHState (Encryption.encChoiceOut encMsg))
          Encoding.encBool
          (fun p => t₂ (encProd F.encElGamalDDHState (Encryption.encChoiceOut encMsg) p).length +
            2 * Finset.sup (Finset.range (len₂ (encProd F.encElGamalDDHState
              (Encryption.encChoiceOut encMsg) p).length + 1)) T₂)
          (fun p =>
            if F.stage2Guard guard p then
              let gi := F.stage2GuessInput encodeMsg bit p
              adversary.guess gi.1 gi.2.1 gi.2.2
            else pure false) := by
  let inp := encProd F.encElGamalDDHState (Encryption.encChoiceOut encMsg)
  have hgi := F.computableInPolyTime_stage2GuessInput hencMsg bit
  obtain ⟨t_gi, _, ht_gi, _, hcomp_gi⟩ := hgi.exists_bounds
  obtain ⟨c_gi, d_gi, hlen_gi⟩ := hgi.polyBounded_length.exists_le
  let len_gi : ℕ → ℕ := fun m => c_gi * (m + 1) ^ d_gi
  have hlen_gi_poly : PolynomiallyBounded len_gi :=
    (PolynomiallyBounded.const c_gi).mul ((PolynomiallyBounded.id.add (.const 1)).pow d_gi)
  obtain ⟨t_k, ht_k, hpair⟩ :=
    ComputesInTimeOn.pair_poly (F.computableInPolyTime_stage2Guard hguard)
  obtain ⟨t_and, _, _, _, hand⟩ := ComputableInPolyTime.bool_and.exists_bounds
  let B := Finset.sup Finset.univ fun p : Bool × Bool =>
    t_and (encProd Encoding.encBool Encoding.encBool p).length
  refine ⟨fun m => 2 * (t_k m + (2 * t_gi m + 4)) + B + 4, len_gi, ?_, hlen_gi_poly, ?_⟩
  · exact (((PolynomiallyBounded.const 2).mul (ht_k.add (((PolynomiallyBounded.const 2).mul
      ht_gi).add (PolynomiallyBounded.const 4)))).add (PolynomiallyBounded.const B)).add
      (PolynomiallyBounded.const 4)
  · intro adversary T₂ hguess
    have hpre := (hguess.preprocess hcomp_gi).mono fun p => by
      have hlen : (Encryption.encGuessInput (F.stage2GuessInput encodeMsg bit p)).length <
          len_gi (inp p).length + 1 := Nat.lt_succ_of_le (hlen_gi p)
      exact Nat.add_le_add_right
        (Nat.add_le_add_left (Finset.le_sup (Finset.mem_range.mpr hlen)) _) 4
    have hmapped := (hpair hpre).map (f := fun b : Bool × Bool => b.1 && b.2) hand
      (tf' := fun _ => B) fun _ b _ =>
        Finset.le_sup (f := fun p : Bool × Bool =>
          t_and (encProd Encoding.encBool Encoding.encBool p).length) (Finset.mem_univ b)
    have hcongr : ComputesInTimeOn inp Encoding.encBool
        (fun p => 2 * (t_k (inp p).length + (2 * t_gi (inp p).length +
          Finset.sup (Finset.range (len_gi (inp p).length + 1)) T₂ + 4)) + B + 4)
        (fun p => if F.stage2Guard guard p then
          let gi := F.stage2GuessInput encodeMsg bit p
          adversary.guess gi.1 gi.2.1 gi.2.2
        else pure false) :=
      hmapped.congr fun p => by
        simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def]
        exact eval_and_cond_eq (F.stage2Guard guard p)
          (adversary.guess (F.stage2GuessInput encodeMsg bit p).1
            (F.stage2GuessInput encodeMsg bit p).2.1
            (F.stage2GuessInput encodeMsg bit p).2.2)
    exact hcongr.mono fun p => by
      dsimp only [inp, B]
      omega

private lemma stage2_bind_bound_le {t₁ t₂ len₂ T₁ T₂ : ℕ → ℕ}
    {c₁ d₁ c₂ d₂ c_l d_l c d m lenp : ℕ}
    (hdom₁ : ∀ k, t₁ k ≤ c₁ * (k + 1) ^ d₁)
    (hdom₂ : ∀ k, t₂ k ≤ c₂ * (k + 1) ^ d₂)
    (hdom_l : ∀ k, len₂ k ≤ c_l * (k + 1) ^ d_l)
    (hc1 : c₁ ≤ c) (hc2 : c_l ≤ c) (hd1 : d₁ ≤ d) (hd2 : d_l ≤ d)
    (hlenp : lenp ≤ t₁ m + Finset.sup (Finset.range (m + 1)) T₁) :
    let s1 := c * (m + 1) ^ d + Finset.sup (Finset.range (m + 1)) T₁
    t₂ lenp + 2 * Finset.sup (Finset.range (len₂ lenp + 1)) T₂ ≤
      c₂ * (s1 + 1) ^ d₂ + 2 * Finset.sup (Finset.range (c * (s1 + 1) ^ d + 1)) T₂ := by
  intro s1
  have hmul₁ : c₁ * (m + 1) ^ d₁ ≤ c * (m + 1) ^ d :=
    Nat.mul_le_mul hc1 (Nat.pow_le_pow_right (Nat.succ_pos m) hd1)
  have hlen : lenp ≤ s1 := le_trans hlenp (Nat.add_le_add_right (le_trans (hdom₁ m) hmul₁) _)
  have ht2 : t₂ lenp ≤ c₂ * (s1 + 1) ^ d₂ :=
    le_trans (hdom₂ lenp) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hlen) _))
  have hlen2 : len₂ lenp ≤ c * (s1 + 1) ^ d :=
    le_trans (hdom_l lenp) (le_trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.succ_le_succ hlen) _))
      (Nat.mul_le_mul hc2 (Nat.pow_le_pow_right (Nat.succ_pos s1) hd2)))
  exact Nat.add_le_add ht2 (Nat.mul_le_mul_left 2
    (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hlen2))))

private lemma elGamal_combine_stages_bit {Msg : Type} {encMsg : Msg ↪ List Bool}
    {guard : ℕ → F.Desc → List Bool → Msg → Msg → Bool}
    (hguard : ComputableInPolyTime (fun (n, d, pk, m₀, m₁) => guard n d pk m₀ m₁)
      (F.encElGamalMsgGuardInput encMsg) Encoding.encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (hencMsg : ComputableInPolyTime (fun p => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) Encoding.encBits)
    (bit : Bool) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {adversary : Encryption.AdversaryOf Msg} {T : (ℕ → ℕ) × (ℕ → ℕ)},
      Encryption.WithinElGamalTime encMsg 0 T adversary →
      F.WithinDDHTime 0 (elGamalDDHTimeBound c d T)
        (F.elGamalMsgToDDHDistinguisherWith guard encodeMsg adversary bit) := by
  obtain ⟨t₁, ht₁, hstage1⟩ := F.elGamal_reduction_stage1_bounds (encMsg := encMsg)
  obtain ⟨t₂, len₂, ht₂, hlen₂, hstage2⟩ := F.elGamal_reduction_stage2_bounds hguard hencMsg bit
  obtain ⟨c₁, d₁, hdom₁⟩ := Cslib.polynomiallyBounded_iff_le.mp ht₁
  obtain ⟨c₂, d₂, hdom₂⟩ := Cslib.polynomiallyBounded_iff_le.mp ht₂
  obtain ⟨c_l, d_l, hdom_l⟩ := Cslib.polynomiallyBounded_iff_le.mp hlen₂
  let c := max (c₁ + 1) (c₂ + c_l + 6)
  let d := max d₁ (max d₂ d_l) + 1
  refine ⟨c, d, Nat.le_trans (by omega) (le_max_left _ _), by omega, fun {adversary T} hA => ?_⟩
  have h1 := hstage1 hA.1
  have h2 := hstage2 hA.2
  have hbind := h1.bind h2 (t₂' := fun x =>
    let s1 := c * ((F.encDDHInput x).length + 1) ^ d +
      Finset.sup (Finset.range ((F.encDDHInput x).length + 1)) T.1
    c₂ * (s1 + 1) ^ d₂ + 2 * Finset.sup (Finset.range (c * (s1 + 1) ^ d + 1)) T.2) fun x p hp =>
      stage2_bind_bound_le hdom₁ hdom₂ hdom_l (le_trans (by omega) (le_max_left _ _))
        (le_trans (by omega) (le_max_right _ _)) (le_trans (le_max_left _ _) (Nat.le_succ _))
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_succ _))
        (h1.length_le x hp)
  refine (hbind.congr fun x => ?_).mono fun x => ?_
  · simp [elGamalMsgToDDHDistinguisherWith, ddhPkInput, ddhKeepState, stage2Guard,
      stage2GuessInput, Encryption.ChoiceOut.msg₀, Encryption.ChoiceOut.msg₁,
      Encryption.ChoiceOut.state]
  · simp only [elGamalDDHTimeBound]
    set m := (F.encDDHInput x).length
    set s1 := c * (m + 1) ^ d + Finset.sup (Finset.range (m + 1)) T.1
    have hmul1 : t₁ m ≤ c * (m + 1) ^ d :=
      le_trans (hdom₁ m) (Nat.mul_le_mul (le_trans (by omega) (le_max_left _ _))
        (Nat.pow_le_pow_right (Nat.succ_pos m) (le_trans (le_max_left _ _) (Nat.le_succ _))))
    have hpow2 : (s1 + 1) ^ d₂ ≤ (s1 + 1) ^ d :=
      Nat.pow_le_pow_right (Nat.succ_pos s1)
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_succ _))
    have hlin : s1 + 1 ≤ (s1 + 1) ^ d :=
      le_trans (by simp) (Nat.pow_le_pow_right (Nat.succ_pos s1) (by omega : 1 ≤ d))
    have hc₂ : c₂ + 6 ≤ c := le_trans (by omega) (le_max_right _ _)
    have h2s : 2 * (t₁ m + Finset.sup (Finset.range (m + 1)) T.1) + 4 ≤
        s1 + 4 * (s1 + 1) ^ d := by
      have hs1_def : s1 = c * (m + 1) ^ d + Finset.sup (Finset.range (m + 1)) T.1 := rfl
      omega
    have hc2_mul : c₂ * (s1 + 1) ^ d₂ ≤ c₂ * (s1 + 1) ^ d := Nat.mul_le_mul_left c₂ hpow2
    have hcomb : (4 + c₂) * (s1 + 1) ^ d ≤ c * (s1 + 1) ^ d :=
      Nat.mul_le_mul_right ((s1 + 1) ^ d) (by omega)
    linarith

private lemma elGamalDDHTimeBound_mono {c₁ d₁ c₂ d₂ : ℕ} (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂)
    (T : (ℕ → ℕ) × (ℕ → ℕ)) (m : ℕ) :
    elGamalDDHTimeBound c₁ d₁ T m ≤ elGamalDDHTimeBound c₂ d₂ T m := by
  simp only [elGamalDDHTimeBound]
  have hs1 : c₁ * (m + 1) ^ d₁ + Finset.sup (Finset.range (m + 1)) T.1 ≤
      c₂ * (m + 1) ^ d₂ + Finset.sup (Finset.range (m + 1)) T.1 :=
    Nat.add_le_add_right
      (Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos m) hd)) _
  have hprep : c₁ * (c₁ * (m + 1) ^ d₁ + Finset.sup (Finset.range (m + 1)) T.1 + 1) ^ d₁ ≤
      c₂ * (c₂ * (m + 1) ^ d₂ + Finset.sup (Finset.range (m + 1)) T.1 + 1) ^ d₂ :=
    Nat.mul_le_mul hc (le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ hs1) d₁)
      (Nat.pow_le_pow_right (Nat.succ_pos _) hd))
  exact Nat.add_le_add (Nat.add_le_add hs1 hprep)
    (Nat.mul_le_mul_left 2 (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hprep))))

end Helpers

/-! ### Explicit TM step-count simulation and concrete advantage bounds -/

/-- Explicit TM step-count simulation bound: there exist fixed deterministic glue constants
`(c, d)` such that for any two-stage step profile `(T.1, T.2)` witnessing `WithinElGamalTime`, the
ElGamal-to-DDH reduction `elGamalMsgToDDHDistinguisherWith` runs in transition budget
`elGamalDDHTimeBound c d T` for both challenge bits `false` and `true`. -/
theorem withinDDHTime_elGamalMsgToDDHDistinguisherWith {Msg : Type} {encMsg : Msg ↪ List Bool}
    {guard : ℕ → F.Desc → List Bool → Msg → Msg → Bool}
    (hguard : ComputableInPolyTime (fun (n, d, pk, m₀, m₁) => guard n d pk m₀ m₁)
      (F.encElGamalMsgGuardInput encMsg) Encoding.encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (hencMsg : ComputableInPolyTime (fun p => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) Encoding.encBits) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (adversary : Encryption.AdversaryOf Msg)
      (T : (ℕ → ℕ) × (ℕ → ℕ)) (bit : Bool),
      Encryption.WithinElGamalTime encMsg 0 T adversary →
      F.WithinDDHTime 0 (elGamalDDHTimeBound c d T)
        (F.elGamalMsgToDDHDistinguisherWith guard encodeMsg adversary bit) := by
  obtain ⟨cf, df, hcf, hdf, hf⟩ := F.elGamal_combine_stages_bit hguard hencMsg false
  obtain ⟨ct, dt, _, _, ht⟩ := F.elGamal_combine_stages_bit hguard hencMsg true
  refine ⟨max cf ct, max df dt, le_trans hcf (le_max_left _ _), le_trans hdf (le_max_left _ _),
    fun adversary T bit hA => ?_⟩
  cases bit
  · exact (hf hA).mono fun x =>
      elGamalDDHTimeBound_mono (le_max_left _ _) (le_max_left _ _) T _
  · exact (ht hA).mono fun x =>
      elGamalDDHTimeBound_mono (le_max_right _ _) (le_max_right _ _) T _

/-- Scalar TM step-count simulation bound: there exist fixed deterministic glue constants
`(c, d_exp)` such that any `WithinElGamalTimeUpTo` adversary running in step budget `t` up to
`(maxLen n, elGamalGuessLenBound c d_exp maxLen n t)` maps to a `WithinDDHTimeUpTo` DDH
distinguisher running in step budget `elGamalDDHScalarBound c d_exp (maxLen n) t` up to
`maxLen n`. -/
theorem withinDDHTimeUpTo_elGamalMsgToDDHDistinguisher {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime (fun (n, pk, m₀, m₁) => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) Encoding.encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (hencMsg : ComputableInPolyTime (fun p => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) Encoding.encBits) (maxLen : ℕ → ℕ) :
    ∃ c d_exp : ℕ, 1 ≤ c ∧ 1 ≤ d_exp ∧ ∀ (n t : ℕ) (adversary : Encryption.AdversaryOf Msg)
      (bit : Bool),
      Encryption.WithinElGamalTimeUpTo encMsg maxLen
        (elGamalGuessLenBound c d_exp maxLen) n t adversary →
      F.WithinDDHTimeUpTo maxLen n (elGamalDDHScalarBound c d_exp (maxLen n) t)
        (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary bit) := by
  obtain ⟨c, d_exp, hc, hd, htime⟩ := F.withinDDHTime_elGamalMsgToDDHDistinguisherWith
    (guard := fun n _ pk m₀ m₁ => valid n pk m₀ m₁)
    (F.computableInPolyTime_liftValid hvalid) hencMsg
  refine ⟨c, d_exp, hc, hd, fun n t adversary bit ⟨T, hT1, hT2, hA⟩ =>
    ⟨elGamalDDHTimeBound c d_exp T, fun m hm => ?_, htime adversary T bit hA⟩⟩
  have hsup1 : Finset.sup (Finset.range (m + 1)) T.1 ≤ t :=
    Finset.sup_le fun k hk => hT1 k (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hm)
  have hpre1 : c * (m + 1) ^ d_exp + Finset.sup (Finset.range (m + 1)) T.1 ≤
      c * (maxLen n + 1) ^ d_exp + t :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hm) _)) hsup1
  have hpre2 : c * (c * (m + 1) ^ d_exp + Finset.sup (Finset.range (m + 1)) T.1 + 1) ^ d_exp ≤
      elGamalGuessLenBound c d_exp maxLen n t :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hpre1) _)
  have hsup2 : 2 * Finset.sup (Finset.range (c * (c * (m + 1) ^ d_exp +
      Finset.sup (Finset.range (m + 1)) T.1 + 1) ^ d_exp + 1)) T.2 ≤ 2 * t :=
    Nat.mul_le_mul_left 2 (Finset.sup_le fun k hk =>
      hT2 k (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hpre2))
  exact Nat.add_le_add (Nat.add_le_add hpre1 hpre2) hsup2

/-- **Unconditional finite IND-CPA inequality for multiplicative ElGamal** ([BonehShoup2023],
Exercise 11.5(a), p. 459): for every `adversary`, the IND-CPA advantage of the strict-PPT
scheme `(F.elGamalKeyGenProb d, F.elGamalEncryptProb encodeMsg d)` is at most the sum of the two
constructed DDH reducers' advantages plus the `4 / 2 ^ n` near-uniform modular-sampling error
(`Game.advantage_four_hop_le` over
`CslibFrontier/Crypto/Computational/ElGamal/ProbComp.lean`). -/
theorem advantage_elGamalEncryptProb_le_ideal {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (hsound : F.AdmitsGroupElements encodeMsg valid) :
    Game.advantage
      (Encryption.gameOn valid (F.elGamalKeyGenProb d)
        (F.elGamalEncryptProb encodeMsg d) adversary false n).eval
      (Encryption.gameOn valid (F.elGamalKeyGenProb d)
        (F.elGamalEncryptProb encodeMsg d) adversary true n).eval ≤
      Game.advantage
        (F.ddhRealGame (fun n => PMF.pure (d n))
          (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary false) n)
        (F.ddhRandomGame (fun n => PMF.pure (d n))
          (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary false) n) +
      Game.advantage
        (F.ddhRealGame (fun n => PMF.pure (d n))
          (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary true) n)
        (F.ddhRandomGame (fun n => PMF.pure (d n))
          (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary true) n) +
      4 / 2 ^ n := by
  have h4 := Game.advantage_four_hop_le
    (F.advantage_gameOn_elGamalMsgCPAGameOn_le valid encodeMsg d adversary false n)
    (F.advantage_gameOn_elGamalMsgCPAGameOn_le valid encodeMsg d adversary true n)
  have hid := F.advantage_elGamalMsgCPAGameOn_le_ideal valid encodeMsg
    (fun n => PMF.pure (d n)) adversary n hsound
  have hsum : (2 / 2 ^ n +
      Game.advantage
        (F.elGamalMsgCPAGameOn valid encodeMsg (fun n => PMF.pure (d n)) adversary false n)
        (F.elGamalMsgCPAGameOn valid encodeMsg (fun n => PMF.pure (d n)) adversary true n) +
      2 / 2 ^ n : NNReal) =
      Game.advantage
        (F.elGamalMsgCPAGameOn valid encodeMsg (fun n => PMF.pure (d n)) adversary false n)
        (F.elGamalMsgCPAGameOn valid encodeMsg (fun n => PMF.pure (d n)) adversary true n) +
        4 / 2 ^ n := by ring
  exact le_trans h4 (hsum ▸ add_le_add hid le_rfl)

/-- Step / helper: concrete `Game.IndistinguishableWithin` transfer for `elGamalMsgCPAGameWith`
against any caller-supplied `DDHWithin` instance whose resource predicate `DDHWithinPred`
captures `elGamalMsgToDDHDistinguisherWith` via `mapRes`. -/
theorem DDHWithin.indcpaWithin_elGamalMsgCPAGameWith_of_reduction_le {F : PrimeOrderGroupFamily}
    {DDHResource ElGamalResource : Type*} {Msg : Type} {setup : ℕ → PMF F.Desc}
    {DDHWithinPred : ℕ → DDHResource → F.DDHDistinguisher → Prop}
    {ElGamalWithinPred : ℕ → ElGamalResource → Encryption.AdversaryOf Msg → Prop}
    (mapRes : ℕ → ElGamalResource → DDHResource) {ε : ℕ → DDHResource → NNReal}
    (hDDH : F.DDHWithin setup DDHWithinPred ε)
    {guard : ℕ → F.Desc → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    (hsound : ∀ n, ∀ d ∈ (setup n).support, ∀ (u : List Bool) (m₀ m₁ : Msg),
      guard n d (encProd F.encDesc Encoding.encBits (d, u)) m₀ m₁ = true →
        (∃ x₀, encodeMsg d m₀ = F.encode d x₀) ∧ (∃ x₁, encodeMsg d m₁ = F.encode d x₁))
    (hwithin : ∀ n r adversary (bit : Bool), ElGamalWithinPred n r adversary →
      DDHWithinPred n (mapRes n r)
        (F.elGamalMsgToDDHDistinguisherWith guard encodeMsg adversary bit)) :
    Game.IndistinguishableWithin
      (fun adversary n => F.elGamalMsgCPAGameWith guard encodeMsg setup adversary false n)
      (fun adversary n => F.elGamalMsgCPAGameWith guard encodeMsg setup adversary true n)
      ElGamalWithinPred fun n r => 2 * ε n (mapRes n r) := by
  intro n r adversary hA
  have hadv := F.advantage_elGamalMsgCPAGameWith_le_ideal guard encodeMsg setup adversary n
    (hsound n)
  have hDDH' : ∀ bit : Bool,
      Game.advantage
        (F.ddhRealGame setup (F.elGamalMsgToDDHDistinguisherWith guard encodeMsg adversary bit) n)
        (F.ddhRandomGame setup
          (F.elGamalMsgToDDHDistinguisherWith guard encodeMsg adversary bit) n) ≤
        ε n (mapRes n r) :=
    fun bit => hDDH n (mapRes n r) _ (hwithin n r adversary bit hA)
  calc
    Game.advantage (F.elGamalMsgCPAGameWith guard encodeMsg setup adversary false n)
        (F.elGamalMsgCPAGameWith guard encodeMsg setup adversary true n)
      ≤ ε n (mapRes n r) + ε n (mapRes n r) :=
        le_trans hadv (add_le_add (hDDH' false) (hDDH' true))
    _ = 2 * ε n (mapRes n r) := (two_mul _).symm

/-- Step / helper: concrete `Game.IndistinguishableWithin` transfer for `elGamalMsgCPAGameOn`
against any caller-supplied `DDHWithin` instance preserving `elGamalMsgToDDHDistinguisher`. -/
theorem DDHWithin.indcpaWithin_elGamalMsgCPAGameOn_of_reduction_le {F : PrimeOrderGroupFamily}
    {DDHResource ElGamalResource : Type*} {Msg : Type} {setup : ℕ → PMF F.Desc}
    {DDHWithinPred : ℕ → DDHResource → F.DDHDistinguisher → Prop}
    {ElGamalWithinPred : ℕ → ElGamalResource → Encryption.AdversaryOf Msg → Prop}
    (mapRes : ℕ → ElGamalResource → DDHResource) {ε : ℕ → DDHResource → NNReal}
    (hDDH : F.DDHWithin setup DDHWithinPred ε)
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    (hsound : F.AdmitsGroupElements encodeMsg valid)
    (hwithin : ∀ n r adversary (bit : Bool), ElGamalWithinPred n r adversary →
      DDHWithinPred n (mapRes n r)
        (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary bit)) :
    Game.IndistinguishableWithin
      (fun adversary n => F.elGamalMsgCPAGameOn valid encodeMsg setup adversary false n)
      (fun adversary n => F.elGamalMsgCPAGameOn valid encodeMsg setup adversary true n)
      ElGamalWithinPred fun n r => 2 * ε n (mapRes n r) :=
  DDHWithin.indcpaWithin_elGamalMsgCPAGameWith_of_reduction_le mapRes hDDH
    (fun n d _ u m₀ m₁ h => hsound n d u m₀ m₁ h) hwithin

/-- Step / helper: concrete `Game.IndistinguishableWithin` transfer for strict-PPT multiplicative
ElGamal `(F.elGamalKeyGenProb d, F.elGamalEncryptProb encodeMsg d)` against any caller-supplied
`DDHWithin` instance preserving `elGamalMsgToDDHDistinguisher` via `mapRes`, with total loss
`2 * ε n (mapRes n r) + 4 / 2 ^ n` ([BonehShoup2023], Exercise 11.5(a), p. 459). -/
theorem DDHWithin.indcpaWithin_elGamalEncryptProb_of_reduction_le {F : PrimeOrderGroupFamily}
    {DDHResource ElGamalResource : Type*} {Msg : Type} {d : ℕ → F.Desc}
    {DDHWithinPred : ℕ → DDHResource → F.DDHDistinguisher → Prop}
    {ElGamalWithinPred : ℕ → ElGamalResource → Encryption.AdversaryOf Msg → Prop}
    (mapRes : ℕ → ElGamalResource → DDHResource) {ε : ℕ → DDHResource → NNReal}
    (hDDH : F.DDHWithin (fun n => PMF.pure (d n)) DDHWithinPred ε)
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    (hsound : F.AdmitsGroupElements encodeMsg valid)
    (hwithin : ∀ n r adversary (bit : Bool), ElGamalWithinPred n r adversary →
      DDHWithinPred n (mapRes n r)
        (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary bit)) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        (Encryption.gameOn valid (F.elGamalKeyGenProb d)
          (F.elGamalEncryptProb encodeMsg d) adversary false n).eval)
      (fun adversary n =>
        (Encryption.gameOn valid (F.elGamalKeyGenProb d)
          (F.elGamalEncryptProb encodeMsg d) adversary true n).eval)
      ElGamalWithinPred fun n r => 2 * ε n (mapRes n r) + 4 / 2 ^ n := by
  intro n r adversary hA
  have hDDH' : ∀ bit : Bool,
      Game.advantage
        (F.ddhRealGame (fun n => PMF.pure (d n))
          (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary bit) n)
        (F.ddhRandomGame (fun n => PMF.pure (d n))
          (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary bit) n) ≤
        ε n (mapRes n r) :=
    fun bit => hDDH n (mapRes n r) _ (hwithin n r adversary bit hA)
  calc
    Game.advantage
        (Encryption.gameOn valid (F.elGamalKeyGenProb d)
          (F.elGamalEncryptProb encodeMsg d) adversary false n).eval
        (Encryption.gameOn valid (F.elGamalKeyGenProb d)
          (F.elGamalEncryptProb encodeMsg d) adversary true n).eval
      ≤ _ := F.advantage_elGamalEncryptProb_le_ideal valid encodeMsg d adversary n hsound
    _ ≤ ε n (mapRes n r) + ε n (mapRes n r) + 4 / 2 ^ n :=
        add_le_add (add_le_add (hDDH' false) (hDDH' true)) le_rfl
    _ = 2 * ε n (mapRes n r) + 4 / 2 ^ n := by rw [two_mul]

end PrimeOrderGroupFamily

end Cslib.Crypto
