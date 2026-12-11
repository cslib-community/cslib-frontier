/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Encryption.Nonuniform
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Family

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Nonuniform Privacy for Growing Families of Single-Server cPIR Protocols

Query privacy for `SingleServerCPIRFamily` against adversaries with polynomial advice, tracked
under #13761. `SingleServerCPIRFamily.IsCompPrivate` quantifies over index sequences computable in
polynomial time from `1ⁿ`, because a uniform distinguisher cannot hard-wire an arbitrary index pair
at every parameter. `IsNonuniformPrivate` drops that restriction: along every pair of partial index
sequences whose encodings have polynomially bounded length, the server-query ensembles are
`NonuniformlyIndistinguishable`. The index sequences need not be computable; they reach the
reduction as advice.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.IsNonuniformPrivate`:
  nonuniform indistinguishability of server queries along arbitrary polynomially bounded index
  sequences.

## Main results

* `SingleServerCPIRFamily.IsNonuniformPrivate.isCompPrivate`: nonuniform privacy implies the
  uniform `IsCompPrivate`.
* `SingleServerCPIRFamily.nonuniformINDCPAOn_isNonuniformPrivate`,
  `SingleServerCPIRFamily.nonuniformWordINDCPA_isNonuniformPrivate`:
  `Encryption.NonuniformINDCPAOn` (and `Encryption.NonuniformWordINDCPA`) imply nonuniform privacy
  for every family whose server query matches `pkCiphertextQuery` on a polynomial-time encoder.

## Scope and modeling boundaries

* **Advice model**: as for `NonuniformlyIndistinguishable`, a distinguisher is one uniform strict
  PPT program reading a polynomially bounded advice word, clocked on its whole input.
* **Empty-fiber safety**: as for `IsCompPrivate`, index sequences are partial (`Option (ι n)`), and
  both ensembles are `PMF.pure []` wherever either sequence abstains, so an empty fiber `ι n₀` never
  collapses privacy across inhabited fibers.
* **Bounded index encodings**: the reduction to nonuniform IND-CPA passes the encoded indices
  `encIdx n i` as advice, so the definition asks their lengths to be polynomially bounded.

## References

This module is an **original** nonuniform counterpart of
`CslibFrontier.Crypto.Protocols.PIR.Computational.Family`, motivated by the privacy notion of
[KushilevitzOstrovsky1997] (no internal theorem numbers are claimed).

* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

namespace SingleServerCPIRFamily

variable {ι β : ℕ → Type}

/-- Nonuniform asymptotic query privacy over growing database shapes, novel to this library: along
every pair of partial index sequences `i₀, i₁ : ∀ n, Option (ι n)` whose optional `encIdx n`
encodings (under `encSilentOption encBits`) have polynomially bounded length, the server-query
ensembles at security parameters where both sequences are `some` (and `PMF.pure []` otherwise) are
`NonuniformlyIndistinguishable`. Compared with `IsCompPrivate`, the index sequences need not be
computable, matching the nonuniform adversaries of standard single-server cPIR privacy (motivated by
[KushilevitzOstrovsky1997]). Plausible: unconditionally satisfied by query-independent families,
implies `IsCompPrivate` (`IsNonuniformPrivate.isCompPrivate`), implied by
`Encryption.NonuniformWordINDCPA` via `nonuniformWordINDCPA_isNonuniformPrivate`, and falsified by
index-leaking families. -/
@[expose] def IsNonuniformPrivate (P : SingleServerCPIRFamily ι β)
    (encIdx : ∀ n, ι n ↪ List Bool) : Prop :=
  ∀ i₀ i₁ : ∀ n, Option (ι n),
    PolynomiallyBounded (fun n => (encSilentOption encBits ((i₀ n).map (encIdx n))).length) →
    PolynomiallyBounded (fun n => (encSilentOption encBits ((i₁ n).map (encIdx n))).length) →
    NonuniformlyIndistinguishable
      (fun n => match i₀ n, i₁ n with
        | some a₀, some _ => ProbComp.eval (P.serverQuery n a₀)
        | _, _ => PMF.pure [])
      (fun n => match i₀ n, i₁ n with
        | some _, some a₁ => ProbComp.eval (P.serverQuery n a₁)
        | _, _ => PMF.pure [])

/-- A sequence computable in polynomial time from `1ⁿ` has polynomially bounded encodings. -/
private theorem polynomiallyBounded_length_of_polyTime {α : Type} {enc : α ↪ List Bool}
    {f : ℕ → α} (h : ComputableInPolyTime f encUnary enc) :
    PolynomiallyBounded (fun n => (enc (f n)).length) := by
  obtain ⟨bound, hbound, hle⟩ := (ComputableInPolySpace.of_polyTime h).polyBounded_length
  exact hbound.mono_of_le fun n => by simpa [encUnary_apply] using hle n

/-- Nonuniform privacy implies uniform privacy along polynomial-time index sequences: such
sequences have polynomially bounded encodings, and a uniform distinguisher ignores empty advice. -/
theorem IsNonuniformPrivate.isCompPrivate {P : SingleServerCPIRFamily ι β}
    {encIdx : ∀ n, ι n ↪ List Bool} (h : P.IsNonuniformPrivate encIdx) :
    P.IsCompPrivate encIdx := fun i₀ i₁ h₀ h₁ =>
  (h i₀ i₁ (polynomiallyBounded_length_of_polyTime h₀)
    (polynomiallyBounded_length_of_polyTime h₁)).computationallyIndistinguishable

/-! ### Nonuniform IND-CPA implies nonuniform privacy -/

/-- The reduction's advice at `n`: the encoded index pair (when both sequences are `some`) and the
distinguisher's own advice word. -/
private def privacyAdvice (encIdx : ∀ n, ι n ↪ List Bool) (i₀ i₁ : ∀ n, Option (ι n))
    (advice : ℕ → List Bool) (n : ℕ) : List Bool :=
  encProd encBits encBits
    (encSilentOption (encProd encBits encBits)
      (match i₀ n, i₁ n with
        | some a₀, some a₁ => some (encIdx n a₀, encIdx n a₁)
        | _, _ => none),
      advice n)

private theorem polynomiallyBounded_privacyAdvice {encIdx : ∀ n, ι n ↪ List Bool}
    {i₀ i₁ : ∀ n, Option (ι n)} {advice : ℕ → List Bool}
    (h₀ : PolynomiallyBounded (fun n => (encSilentOption encBits ((i₀ n).map (encIdx n))).length))
    (h₁ : PolynomiallyBounded (fun n => (encSilentOption encBits ((i₁ n).map (encIdx n))).length))
    (hadvice : PolynomiallyBounded (fun n => (advice n).length)) :
    PolynomiallyBounded (fun n => (privacyAdvice encIdx i₀ i₁ advice n).length) := by
  refine ((((PolynomiallyBounded.const 4).mul (h₀.add h₁)).add (.const 4)).add
    hadvice).mono_of_le fun n => ?_
  simp only [privacyAdvice, length_encProd, encBits_apply]
  cases i₀ n <;> cases i₁ n <;> simp [encSilentOption]
  omega

/-- The advised word adversary that decodes the index pair from its advice, asks for encryptions
of the encoded indices, and runs `test` on the public key and challenge ciphertext. -/
private def queryTestToAdvisedWordAdversary (encodeWord : ℕ → List Bool → List Bool)
    (test : (ℕ × List Bool) × List Bool → ProbComp Bool) :
    Encryption.AdvisedAdversaryOf (List Bool) where
  choose input :=
    pure (((encodeWord input.1.1 (undelimit (undelimit input.1.2).tail),
        encodeWord input.1.1 (dropDelimited (undelimit input.1.2).tail)),
      (undelimit input.1.2).headD false ::
        encProd encBits encBits (input.2, dropDelimited input.1.2)))
  guess n st ct :=
    if st.headD false then
      test ((n, dropDelimited st.tail), encProd encBits encBits (undelimit st.tail, ct))
    else
      pure false

private theorem isPPT_queryTestToAdvisedWordAdversary {encodeWord : ℕ → List Bool → List Bool}
    {test : (ℕ × List Bool) × List Bool → ProbComp Bool}
    (henc : ComputableInPolyTime (fun p : ℕ × List Bool => encodeWord p.1 p.2)
      (encProd encUnary encBits) encBits)
    (htest : IsPPTOn encAdvisedInput encBool test) :
    (queryTestToAdvisedWordAdversary encodeWord test).IsPPT encBits := by
  unfold encAdvisedInput encAdvisedInputWith at htest
  refine ⟨?_, ?_⟩
  · unfold Encryption.encChoiceOut encAdvisedInput encAdvisedInputWith
    realize_ppt [queryTestToAdvisedWordAdversary]
  · unfold Encryption.encGuessInput
    realize_ppt [queryTestToAdvisedWordAdversary]

/-- One reduction for a fixed distinguisher advice family: IND-CPA with the advice
`privacyAdvice encIdx i₀ i₁ advice` makes the server-query ensembles along `i₀, i₁`
indistinguishable with the advice `advice`. -/
private theorem indistinguishableWithAdvice_of_indcpaOnWithAdvice
    {P : SingleServerCPIRFamily ι β} {encIdx : ∀ n, ι n ↪ List Bool}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {encodeWord : ℕ → List Bool → List Bool}
    (henc : ComputableInPolyTime (fun p : ℕ × List Bool => encodeWord p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hvalid : ∀ n pk (i₀ i₁ : ι n),
      valid n pk (encodeWord n (encIdx n i₀)) (encodeWord n (encIdx n i₁)) = true)
    (hquery : ∀ n i, ProbComp.eval (P.serverQuery n i) =
      ProbComp.eval (pkCiphertextQuery keyGen encryptWord n (encodeWord n (encIdx n i))))
    {i₀ i₁ : ∀ n, Option (ι n)} {advice : ℕ → List Bool}
    (hIND : Encryption.INDCPAOnWithAdvice valid encBits (privacyAdvice encIdx i₀ i₁ advice)
      keyGen encryptWord) :
    IndistinguishableWithAdvice advice
      (fun n => match i₀ n, i₁ n with
        | some a₀, some _ => ProbComp.eval (P.serverQuery n a₀)
        | _, _ => PMF.pure [])
      (fun n => match i₀ n, i₁ n with
        | some _, some a₁ => ProbComp.eval (P.serverQuery n a₁)
        | _, _ => PMF.pure []) := by
  intro test htest
  refine (hIND _ (isPPT_queryTestToAdvisedWordAdversary henc htest)).congr fun n => ?_
  simp only [Encryption.AdvisedAdversaryOf.withAdvice, Encryption.eval_gameOn,
    queryTestToAdvisedWordAdversary, privacyAdvice, undelimit_encProd_encBits,
    dropDelimited_encProd_encBits]
  cases h₀ : i₀ n <;> cases h₁ : i₁ n
  · simp [encSilentOption, pmf_norm]
  · simp [encSilentOption, pmf_norm]
  · simp [encSilentOption, pmf_norm]
  · rename_i a₀ a₁
    simp only [encSilentOption, Function.Embedding.coeFn_mk, Option.elim_some, List.headD_cons,
      List.tail_cons, undelimit_encProd_encBits, dropDelimited_encProd_encBits, hvalid,
      Encryption.ChoiceOut.msg₀_mk, Encryption.ChoiceOut.msg₁_mk, Encryption.ChoiceOut.state_mk,
      Bool.false_eq_true, ↓reduceIte, distinguishingGame_eq_bind, hquery, pkCiphertextQuery_eq,
      pmf_norm]

/-- `Encryption.NonuniformINDCPAOn` implies nonuniform family privacy: if `(keyGen, encryptWord)`
is nonuniformly `INDCPAOn valid`-secure and the family's server query at `i : ι n` is the
public-key ciphertext query on `encodeWord n (encIdx n i)`, for a polynomial-time encoder
`encodeWord` whose outputs on encoded indices satisfy `valid`, then the family is nonuniformly
private. -/
theorem nonuniformINDCPAOn_isNonuniformPrivate {P : SingleServerCPIRFamily ι β}
    {encIdx : ∀ n, ι n ↪ List Bool}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {encodeWord : ℕ → List Bool → List Bool}
    (hIND : Encryption.NonuniformINDCPAOn valid encBits keyGen encryptWord)
    (henc : ComputableInPolyTime (fun p : ℕ × List Bool => encodeWord p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hvalid : ∀ n pk (i₀ i₁ : ι n),
      valid n pk (encodeWord n (encIdx n i₀)) (encodeWord n (encIdx n i₁)) = true)
    (hquery : ∀ n i, ProbComp.eval (P.serverQuery n i) =
      ProbComp.eval (pkCiphertextQuery keyGen encryptWord n (encodeWord n (encIdx n i)))) :
    P.IsNonuniformPrivate encIdx := fun _ _ h₀ h₁ _ hadvice =>
  indistinguishableWithAdvice_of_indcpaOnWithAdvice henc hvalid hquery
    (hIND _ (polynomiallyBounded_privacyAdvice h₀ h₁ hadvice))

/-- `Encryption.NonuniformWordINDCPA` implies nonuniform family privacy: if `(keyGen, encryptWord)`
is nonuniformly `WordINDCPA`-secure and the family's server query at `i : ι n` is the public-key
ciphertext query on `encodeWord n (encIdx n i)`, for a polynomial-time encoder `encodeWord`
producing equal-length plaintexts on encoded indices, then the family is nonuniformly private. -/
theorem nonuniformWordINDCPA_isNonuniformPrivate {P : SingleServerCPIRFamily ι β}
    {encIdx : ∀ n, ι n ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {encodeWord : ℕ → List Bool → List Bool}
    (hIND : Encryption.NonuniformWordINDCPA keyGen encryptWord)
    (henc : ComputableInPolyTime (fun p : ℕ × List Bool => encodeWord p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hlen : ∀ n (i₀ i₁ : ι n), (encodeWord n (encIdx n i₀)).length =
      (encodeWord n (encIdx n i₁)).length)
    (hquery : ∀ n i, ProbComp.eval (P.serverQuery n i) =
      ProbComp.eval (pkCiphertextQuery keyGen encryptWord n (encodeWord n (encIdx n i)))) :
    P.IsNonuniformPrivate encIdx :=
  nonuniformINDCPAOn_isNonuniformPrivate hIND henc (fun n _ i₀ i₁ => by simp [hlen n i₀ i₁])
    hquery

/- A family whose server query is a constant-ciphertext public-key query meets every hypothesis
of `nonuniformWordINDCPA_isNonuniformPrivate`, so it is nonuniformly private. -/
private example (encIdx : ∀ n, Fin (n + 1) ↪ List Bool) :
    (⟨fun n _ => (fun q => ([], q)) <$>
        pkCiphertextQuery (fun _ => pure ([], [])) (fun _ _ _ => pure []) n [],
      fun _ _ _ => [], fun _ _ _ _ => false⟩ :
      SingleServerCPIRFamily (fun n => Fin (n + 1))).IsNonuniformPrivate encIdx :=
  nonuniformWordINDCPA_isNonuniformPrivate (keyGen := fun _ => pure ([], []))
    (encryptWord := fun _ _ _ => pure []) (encodeWord := fun _ _ => [])
    (fun _ _ _ _ => negligible_zero.congr fun n => by
      simp [Encryption.gameOn, Game.advantage])
    (by realize_ppt) (fun _ _ _ => rfl)
    (fun n i => by simp [serverQuery_eq, pkCiphertextQuery_eq, pmf_norm])

end SingleServerCPIRFamily

end Cslib.Crypto.Protocols.PIR.Computational
