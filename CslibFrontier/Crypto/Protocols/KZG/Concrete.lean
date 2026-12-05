/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KZG
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Closed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OutputPrefix
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.FieldTheory.Finite.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Concrete Security for KZG Polynomial Commitments

This module lifts the algebraic single-point extraction and multi-point equivocation theorems of
`CslibFrontier.Crypto.Protocols.KZG` ([KateZaveruchaGoldberg2010]) into concrete resource-indexed
`Cslib.Crypto.Game.SuccWithin` and uniform asymptotic `Cslib.Crypto.Game.Indistinguishable`
security guarantees over any `PairingGroupFamily` `P`:

1. **Concrete `t`-SDH (`d(n)`-SDH) and KZG evaluation-binding games and assumptions
   (`kzgSdhGame`, `kzgEvalBindingGame`, `PairingGroupFamily.TSDH`,
   `PairingGroupFamily.TSDHWithin`):** parameterized by arbitrary parameter-setup laws
   `setup : ℕ → PMF P.G₀.Desc` and degree schedules `d : ℕ → ℕ`, with word encodings
   `encKzgSrsInput`, `encKzgBindWord`, `encKzgSdhWord`, explicit SRS input-length bound
   `length_encKzgSrsInput_le`, and machine-budget predicates `KzgBindWithin` and `KzgSdhWithin`
   over `KzgBudget` (bounding halting steps `time`, work tapes `tapes`, and finite-control
   state cardinality `states` on the realizing `MultiTapePTM`, meaningful when `L n` covers
   `kzgSrsInputLengthBound`).
2. **Certified concrete & uniform-PPT evaluation-binding extraction
   (`kzgBindToSdhAdversary`, `isPPT_kzgBindToSdhAdversary`,
   `kzgEvalBinding_succWithin`, `kzgEvalBinding_indistinguishable_of_sdh`):** extracts
   `(z, kzgExtractTrapdoor y₁ π₁ y₂ π₂)` using `PrimeOrderGroupFamily.extractNat`, proving both
   uniform strict `IsPPT` preservation and explicit `(time, tapes, states)` budget transfer
   `kzgSdhBudget` with loss factor `1` under `t`-SDH (`[KateZaveruchaGoldberg2010]`, Theorem 1 /
   Evaluation Binding).
3. **Multi-point Schwartz–Zippel vanishing bounds (`kzgVerifyMulti_nodal_vanish_prob_le`,
   `kzgVerifyMulti_interpolate_collision_le`):** bounds the vanishing probability of
   `Lagrange.nodal S id` and interpolating discrepancies under uniform trapdoor `τ`.
4. **Non-vacuity refutations (`succProbability_kzgZeroTauAttacker_ge`,
   `not_kzgEvalBinding_const_group`, `not_tsdh_const_group`, `not_tsdhWithin_const_group`):**
   exhibits a constant-time attacker winning binding and `kzgSdhGame` with probability at least
   `1 / P.G₀.order desc`, refuting binding, `TSDH`, and `TSDHWithin` on fixed finite groups.

## Main definitions

* `Cslib.Crypto.Protocols.KZG.KzgSrsInput`, `Cslib.Crypto.Protocols.KZG.KzgBindOutput`,
  `Cslib.Crypto.Protocols.KZG.KzgSdhOutput`: typed SRS challenge and adversary output structures.
* `Cslib.Crypto.Protocols.KZG.kzgSdhGame`, `Cslib.Crypto.Protocols.KZG.kzgEvalBindingGame`:
  concrete degree-`d n` `t`-SDH and KZG single-point evaluation-binding security experiments.
* `Cslib.Crypto.PairingGroupFamily.TSDH`, `Cslib.Crypto.PairingGroupFamily.TSDHWithin`:
  asymptotic and concrete resource-bounded `t`-SDH (`d(n)`-SDH) hardness assumptions
  ([KateZaveruchaGoldberg2010]).
* `Cslib.Crypto.Protocols.KZG.KzgBudget`, `Cslib.Crypto.Protocols.KZG.KzgBindWithin`,
  `Cslib.Crypto.Protocols.KZG.KzgSdhWithin`: explicit finite-control `(time, tapes, states)`
  resource predicates over SRS words bounded in length by `L n`.
* `Cslib.Crypto.Protocols.KZG.kzgBindToSdhAdversary`,
  `Cslib.Crypto.Protocols.KZG.kzgSdhBudget`: concrete poly-time trapdoor extractor and
  `(time, tapes, states)` resource overhead map.

## Main results

* `Cslib.Crypto.Protocols.KZG.length_encKzgSrsInput_le`: SRS word-length bound covering
  `KzgSrsInput P d`.
* `Cslib.Crypto.Protocols.KZG.isPPT_kzgBindToSdhAdversary`: strict-PPT preservation for the
  KZG-to-SDH reduction.
* `Cslib.Crypto.Protocols.KZG.kzgEvalBinding_succWithin`: loss-`1` concrete `Game.SuccWithin`
  reduction from KZG single-point evaluation binding to concrete `PairingGroupFamily.TSDHWithin`.
* `Cslib.Crypto.Protocols.KZG.kzgEvalBinding_indistinguishable_of_sdh`: uniform strict-PPT
  asymptotic reduction from KZG evaluation binding to `PairingGroupFamily.TSDH`.
* `Cslib.Crypto.Protocols.KZG.kzgVerifyMulti_nodal_vanish_prob_le`: concrete `S.card / q` bound on
  random-trapdoor vanishing of `Lagrange.nodal S id`.
* `Cslib.Crypto.Protocols.KZG.not_kzgEvalBinding_const_group`,
  `Cslib.Crypto.Protocols.KZG.not_tsdh_const_group`,
  `Cslib.Crypto.Protocols.KZG.not_tsdhWithin_const_group`: concrete and asymptotic non-vacuity
  refutations on any fixed group parameter.
-/

public section

namespace Cslib.Crypto.Protocols.KZG

open Cslib.Crypto Cslib.Probability Polynomial
open Turing Turing.MultiTapeTM Turing.MultiTapePTM
open scoped NNReal ENNReal

section Encodings

/-- Unframed bit-string list representation of `KZGSRS P desc d`. -/
@[expose] def srsWordTriple (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ)
    (srs : KZGSRS P desc d) : List (List Bool) × List Bool × List (List Bool) :=
  (List.ofFn (fun i => P.G₀.encode desc (srs.g0Pow i)),
    P.G₁.encode desc srs.g1Tau,
    List.ofFn (fun i => P.G₁.encode desc (srs.g1Pow i)))

theorem srsWordTriple_injective (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ) :
    Function.Injective (srsWordTriple P desc d) := by
  intro s₁ s₂ h
  simp only [srsWordTriple, Prod.mk.injEq] at h
  rcases h with ⟨h0, htau, h1⟩
  have hg0 : s₁.g0Pow = s₂.g0Pow := funext fun i =>
    P.G₀.encode_injective desc (congrFun (List.ofFn_inj.mp h0) i)
  have hgt : s₁.g1Tau = s₂.g1Tau := P.G₁.encode_injective desc htau
  have hg1 : s₁.g1Pow = s₂.g1Pow := funext fun i =>
    P.G₁.encode_injective desc (congrFun (List.ofFn_inj.mp h1) i)
  cases s₁; cases s₂; subst hg0; subst hgt; subst hg1; rfl

/-- Bit-string encoding of `KZGSRS P desc d`. -/
@[expose] def encKzgSrs (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ) :
    KZGSRS P desc d ↪ List Bool where
  toFun srs := encProd (encList encBits) (encProd encBits (encList encBits))
    (srsWordTriple P desc d srs)
  inj' := (encProd (encList encBits) (encProd encBits (encList encBits))).injective.comp
    (srsWordTriple_injective P desc d)

/-- Input provided to a degree-`d n` KZG evaluation-binding or `t`-SDH adversary. -/
structure KzgSrsInput (P : PairingGroupFamily) (d : ℕ → ℕ) where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Pairing group parameters. -/
  groupParameters : P.G₀.Desc
  /-- Degree-`d secParam` SRS over `groupParameters`. -/
  srs : KZGSRS P groupParameters (d secParam)

/-- Bit-string encoding of `KzgSrsInput P d` (unary `secParam`, `groupParameters`, and `srs`). -/
enc_structure encKzgSrsInput (P : PairingGroupFamily) (d : ℕ → ℕ) : KzgSrsInput P d where
  secParam : encUnary,
  groupParameters : P.G₀.encDesc,
  srs : (encKzgSrs P groupParameters (d secParam)) using
    ((encKzgSrs P groupParameters (d secParam)).injective)

/-- Wire-format record for KZG evaluation-binding adversary outputs. -/
structure KzgBindWord where
  /-- Encoded commitment `comm`. -/
  comm : List Bool
  /-- Evaluation point representative `< q`. -/
  point : ℕ
  /-- First claimed evaluation representative `< q`. -/
  val₁ : ℕ
  /-- First opening proof word. -/
  proof₁ : List Bool
  /-- Second claimed evaluation representative `< q`. -/
  val₂ : ℕ
  /-- Second opening proof word. -/
  proof₂ : List Bool

/-- Bit-string encoding of `KzgBindWord`: encodes the commitment, evaluation point, claimed values,
and opening proofs. -/
enc_structure encKzgBindWord : KzgBindWord where
  comm : encBits,
  point : encNat,
  val₁ : encNat,
  proof₁ : encBits,
  val₂ : encNat,
  proof₂ : encBits

/-- Wire-format record for degree-`d n` `t`-SDH adversary outputs. -/
structure KzgSdhWord where
  /-- Point representative `z < q`. -/
  point : ℕ
  /-- Shifted inverse witness `(τ - z)⁻¹ • g₀` word. -/
  witness : List Bool

/-- Bit-string encoding of `KzgSdhWord`: encodes the shift scalar `point` and shifted inverse
`witness`. -/
enc_structure encKzgSdhWord : KzgSdhWord where
  point : encNat,
  witness : encBits

/-- Typed output of a KZG single-point evaluation-binding adversary over `desc`. -/
structure KzgBindOutput (P : PairingGroupFamily) (desc : P.G₀.Desc) where
  /-- Target commitment. -/
  comm : P.G₀.Carrier desc
  /-- Target evaluation point. -/
  point : ZMod (P.G₀.order desc)
  /-- First claimed value. -/
  val₁ : ZMod (P.G₀.order desc)
  /-- First proof. -/
  proof₁ : P.G₀.Carrier desc
  /-- Second claimed value. -/
  val₂ : ZMod (P.G₀.order desc)
  /-- Second proof. -/
  proof₂ : P.G₀.Carrier desc

/-- Typed output of a degree-`d n` `t`-SDH adversary over `desc`. -/
structure KzgSdhOutput (P : PairingGroupFamily) (desc : P.G₀.Desc) where
  /-- Shift scalar `z`. -/
  point : ZMod (P.G₀.order desc)
  /-- Witness element `(τ - z)⁻¹ • g₀`. -/
  witness : P.G₀.Carrier desc

/-- Word projection of `KzgBindOutput`. -/
@[expose] def toKzgBindWord {P : PairingGroupFamily} (desc : P.G₀.Desc)
    (b : KzgBindOutput P desc) : KzgBindWord where
  comm := P.G₀.encode desc b.comm
  point := b.point.val
  val₁ := b.val₁.val
  proof₁ := P.G₀.encode desc b.proof₁
  val₂ := b.val₂.val
  proof₂ := P.G₀.encode desc b.proof₂

/-- Word projection of `KzgSdhOutput`. -/
@[expose] def toKzgSdhWord {P : PairingGroupFamily} (desc : P.G₀.Desc)
    (s : KzgSdhOutput P desc) : KzgSdhWord where
  point := s.point.val
  witness := P.G₀.encode desc s.witness

/-- Encoding of `KzgBindOutput P desc` via `encKzgBindWord`. -/
@[expose] def encKzgBindOutput (P : PairingGroupFamily) (desc : P.G₀.Desc) :
    KzgBindOutput P desc ↪ List Bool where
  toFun b := encKzgBindWord (toKzgBindWord desc b)
  inj' a b h := by
    have hw := encKzgBindWord.injective h
    have hc : a.comm = b.comm := P.G₀.encode_injective desc (congrArg KzgBindWord.comm hw)
    have hp : a.point = b.point := ZMod.val_injective _ (congrArg KzgBindWord.point hw)
    have hv1 : a.val₁ = b.val₁ := ZMod.val_injective _ (congrArg KzgBindWord.val₁ hw)
    have hpr1 : a.proof₁ = b.proof₁ := P.G₀.encode_injective desc (congrArg KzgBindWord.proof₁ hw)
    have hv2 : a.val₂ = b.val₂ := ZMod.val_injective _ (congrArg KzgBindWord.val₂ hw)
    have hpr2 : a.proof₂ = b.proof₂ := P.G₀.encode_injective desc (congrArg KzgBindWord.proof₂ hw)
    cases a; cases b; subst hc; subst hp; subst hv1; subst hpr1; subst hv2; subst hpr2; rfl

/-- Encoding of `KzgSdhOutput P desc` via `encKzgSdhWord`. -/
@[expose] def encKzgSdhOutput (P : PairingGroupFamily) (desc : P.G₀.Desc) :
    KzgSdhOutput P desc ↪ List Bool where
  toFun s := encKzgSdhWord (toKzgSdhWord desc s)
  inj' a b h := by
    have hw := encKzgSdhWord.injective h
    have hp : a.point = b.point := ZMod.val_injective _ (congrArg KzgSdhWord.point hw)
    have hwi : a.witness = b.witness := P.G₀.encode_injective desc (congrArg KzgSdhWord.witness hw)
    cases a; cases b; subst hp; subst hwi; rfl

private theorem length_encList_bits_le (l : List (List Bool)) (B : ℕ)
    (hle : ∀ w ∈ l, w.length ≤ B) :
    (encList encBits l).length ≤ l.length * (2 * B + 1) := by
  have hsum : (l.map fun a => a.length).sum ≤ l.length * B := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hx := hle x (by simp)
      have hxs := ih fun w hw => hle w (by simp [hw])
      nlinarith
  rw [Cslib.Encoding.length_encList]
  simp only [encBits_apply]
  nlinarith

/-- Explicit encoded SRS input length bound from parameter, `G₀`, and `G₁` encoding caps. -/
@[expose] def kzgSrsInputLengthBound (d : ℕ → ℕ) (n Bdesc B0 B1 : ℕ) : ℕ :=
  2 * n + 1 + (2 * Bdesc + 1 +
    (2 * ((d n + 1) * (2 * B0 + 1)) + 1 + (2 * B1 + 1 + (d n + 1) * (2 * B1 + 1))))

private theorem length_encList_ofFn_le {α : Type} (encode : α → List Bool) {m B : ℕ}
    (f : Fin m → α) (hf : ∀ i, (encode (f i)).length ≤ B) :
    (encList encBits (List.ofFn fun i => encode (f i))).length ≤ m * (2 * B + 1) := by
  have hle := length_encList_bits_le (List.ofFn fun i => encode (f i)) B fun w hw => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact hf i
  simpa only [List.length_ofFn] using hle

/-- Every encoded `KzgSrsInput P d` word fits inside `kzgSrsInputLengthBound` whenever parameter and
group encodings fit inside `Bdesc`, `B0`, and `B1`. -/
theorem length_encKzgSrsInput_le (P : PairingGroupFamily) (d : ℕ → ℕ) (x : KzgSrsInput P d)
    {Bdesc B0 B1 : ℕ}
    (hdesc : (P.G₀.encDesc x.groupParameters).length ≤ Bdesc)
    (hg0 : ∀ i, (P.G₀.encode x.groupParameters (x.srs.g0Pow i)).length ≤ B0)
    (htau : (P.G₁.encode x.groupParameters x.srs.g1Tau).length ≤ B1)
    (hg1 : ∀ i, (P.G₁.encode x.groupParameters (x.srs.g1Pow i)).length ≤ B1) :
    (encKzgSrsInput P d x).length ≤ kzgSrsInputLengthBound d x.secParam Bdesc B0 B1 := by
  rw [encKzgSrsInput_apply]
  dsimp only [encKzgSrsInputFields, kzgSrsInputLengthBound]
  rw [Cslib.Encoding.length_encProd, Cslib.Encoding.length_encProd]
  simp only [encUnary_apply, List.length_replicate, encBits_apply, encKzgSrs,
    Function.Embedding.coeFn_mk, srsWordTriple]
  rw [Cslib.Encoding.length_encProd, Cslib.Encoding.length_encProd]
  simp only [encBits_apply]
  have hl0 := length_encList_ofFn_le (P.G₀.encode x.groupParameters) x.srs.g0Pow hg0
  have hl1 := length_encList_ofFn_le (P.G₁.encode x.groupParameters) x.srs.g1Pow hg1
  omega

end Encodings

section Games

/-- Type of single-point KZG evaluation-binding adversaries for degree schedule `d`. -/
abbrev KzgBindAdversary (P : PairingGroupFamily) (d : ℕ → ℕ) : Type :=
  ∀ (n : ℕ) (desc : P.G₀.Desc), KZGSRS P desc (d n) → ProbComp (KzgBindOutput P desc)

/-- Type of degree-`d n` `t`-SDH (`d(n)`-SDH) adversaries. -/
abbrev KzgSdhAdversary (P : PairingGroupFamily) (d : ℕ → ℕ) : Type :=
  ∀ (n : ℕ) (desc : P.G₀.Desc), KZGSRS P desc (d n) → ProbComp (KzgSdhOutput P desc)

/-- A KZG evaluation-binding adversary is strict PPT when one uniform machine maps `encKzgSrsInput`
to `encKzgBindOutput`. -/
@[expose] def KzgBindAdversary.IsPPT {P : PairingGroupFamily} {d : ℕ → ℕ}
    (adversary : KzgBindAdversary P d) : Prop :=
  IsPPTOn (encKzgSrsInput P d) encKzgBindWord fun x =>
    toKzgBindWord x.groupParameters <$> adversary x.secParam x.groupParameters x.srs

/-- A degree-`d n` `t`-SDH adversary is strict PPT when one uniform machine maps `encKzgSrsInput`
to `encKzgSdhWord`. -/
@[expose] def KzgSdhAdversary.IsPPT {P : PairingGroupFamily} {d : ℕ → ℕ}
    (adversary : KzgSdhAdversary P d) : Prop :=
  IsPPTOn (encKzgSrsInput P d) encKzgSdhWord fun x =>
    toKzgSdhWord x.groupParameters <$> adversary x.secParam x.groupParameters x.srs

/-- Concrete resource budget bounding halting steps `time`, work tapes `tapes`, and
finite-control state cardinality `states` on `KzgSrsInput P d` words of length at most `L n`. -/
structure KzgBudget where
  /-- Halting step budget on encoded inputs up to length `L n`. -/
  time : ℕ
  /-- Upper bound on the realizing `MultiTapePTM` work-tape count. -/
  tapes : ℕ
  /-- Upper bound on the realizing `MultiTapePTM` finite-control state cardinality. -/
  states : ℕ

/-- Resource realization predicate bounding halting steps, work tapes, and finite-control state
cardinality on encoded inputs of length at most `L n`. -/
@[expose] def realizesKzgBudget {α β : Type} (input : α ↪ List Bool) (output : β ↪ List Bool)
    (L : ℕ → ℕ) (secParam : α → ℕ) (n : ℕ) (budget : KzgBudget)
    (program : α → ProbComp β) : Prop :=
  ∃ (T : α → ℕ) (k : ℕ) (State : Type) (_ : Finite State)
    (machine : Turing.MultiTapePTM k Bool State),
    (∀ x, secParam x = n → (input x).length ≤ L n → T x ≤ budget.time) ∧
    k ≤ budget.tapes ∧ Nat.card State ≤ budget.states ∧
    ∀ x, (ProbComp.eval (program x)).map output =
      ProbComp.eval (machine.runClosed (T x) (input x)) ∧
      ∀ final ∈ (ProbComp.eval (machine.runConfigFrom (ProbComp.uniform Bool) Empty.elim
        (T x) (machine.initialConfig (input x)))).support,
        final.tapes.state = none

/-- Resource predicate charging halting steps, work tapes, and finite-control states on
`KzgSrsInput P d` up to SRS word length `L n` (`#11120`-sound; meaningful when `L n` covers
`kzgSrsInputLengthBound`). -/
@[expose] def KzgBindWithin (P : PairingGroupFamily) (d : ℕ → ℕ) (L : ℕ → ℕ)
    (n : ℕ) (budget : KzgBudget) (adversary : KzgBindAdversary P d) : Prop :=
  realizesKzgBudget (encKzgSrsInput P d) encKzgBindWord L KzgSrsInput.secParam n budget
    fun x => toKzgBindWord x.groupParameters <$> adversary x.secParam x.groupParameters x.srs

/-- Resource predicate charging halting steps, work tapes, and finite-control states for `t`-SDH
adversaries up to SRS word length `L n` (`#11120`-sound; meaningful when `L n` covers
`kzgSrsInputLengthBound`). -/
@[expose] def KzgSdhWithin (P : PairingGroupFamily) (d : ℕ → ℕ) (L : ℕ → ℕ)
    (n : ℕ) (budget : KzgBudget) (adversary : KzgSdhAdversary P d) : Prop :=
  realizesKzgBudget (encKzgSrsInput P d) encKzgSdhWord L KzgSrsInput.secParam n budget
    fun x => toKzgSdhWord x.groupParameters <$> adversary x.secParam x.groupParameters x.srs

/-- Winning predicate for the `t`-SDH shifted-inverse game against degree-`d` setup `srs`. -/
@[expose] def isSdhSolution (P : PairingGroupFamily) {desc : P.G₀.Desc} {d : ℕ}
    (srs : KZGSRS P desc d) (out : KzgSdhOutput P desc) : Bool :=
  decide (srs.g1Tau - out.point • P.G₁.generator desc ≠ 0 ∧
    P.pair desc out.witness (srs.g1Tau - out.point • P.G₁.generator desc) = P.GT.generator desc)

/-- Winning predicate for single-point KZG evaluation binding: two accepting openings of distinct
values `(val₁ ≠ val₂)` for the same `(comm, point)`. -/
@[expose] def isEvalEquivocation (P : PairingGroupFamily) {desc : P.G₀.Desc} {d : ℕ}
    (srs : KZGSRS P desc d) (b : KzgBindOutput P desc) : Bool :=
  decide (b.val₁ ≠ b.val₂) &&
    kzgVerifySingle srs b.comm b.point b.val₁ b.proof₁ &&
    kzgVerifySingle srs b.comm b.point b.val₂ b.proof₂

/-- The `t`-SDH (`d(n)`-SDH) security experiment ([KateZaveruchaGoldberg2010], Section 2.1,
Assumption 1) against degree-`d n` KZG setup SRS: the adversary receives the full degree-`d n`
SRS (`KZGSRS.setup P desc (d n) τ`) and wins when its `(point, witness)` output satisfies the
shifted-inverse pairing equation `e(witness, [τ]₁ - point • g₁) = g_T`. -/
@[expose] noncomputable def kzgSdhGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (d : ℕ → ℕ) (adversary : KzgSdhAdversary P d) (n : ℕ) : Game := do
  let desc ← setup n
  let τ ← PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  let srs := KZGSRS.setup P desc (d n) τ
  let out ← ProbComp.eval (adversary n desc srs)
  return isSdhSolution P srs out

/-- The concrete single-point KZG evaluation-binding experiment. -/
@[expose] noncomputable def kzgEvalBindingGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (d : ℕ → ℕ) (adversary : KzgBindAdversary P d) (n : ℕ) :
    Game := do
  let desc ← setup n
  let τ ← PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  let srs := KZGSRS.setup P desc (d n) τ
  let out ← ProbComp.eval (adversary n desc srs)
  return isEvalEquivocation P srs out

end Games

end Protocols.KZG

open scoped NNReal ENNReal

/-- Concrete `(KzgSdhWithin, εSdh)` `t`-SDH (`d(n)`-SDH) hardness assumption
([KateZaveruchaGoldberg2010], Assumption 1 / Section 2.1): every concrete adversary realizing
`Protocols.KZG.KzgSdhWithin P d L n r` succeeds in `Protocols.KZG.kzgSdhGame P setup d` with
probability at most `εSdh n r`.

Unlike the source's interactive PPT setup assumption, this concrete form allows an arbitrary
parameter-setup distribution `setup`, checks the pairing-based shifted-inverse condition
`e(witness, [τ]₁ - point • g₁) = g_T` (`[τ]₁ - point • g₁ ≠ 0`, i.e., negated challenge sign
`-point` relative to `(c, g₀^{1/(τ+c)})`), and charges steps only on SRS words of length at most
`L n` (by convention covering `kzgSrsInputLengthBound`). -/
@[expose] def PairingGroupFamily.TSDHWithin (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (d L : ℕ → ℕ)
    (εSdh : ℕ → Protocols.KZG.KzgBudget → ℝ≥0) : Prop :=
  Game.SuccWithin (Protocols.KZG.kzgSdhGame P setup d) (Protocols.KZG.KzgSdhWithin P d L) εSdh

/-- The `t`-SDH (`d(n)`-SDH) assumption ([KateZaveruchaGoldberg2010], Assumption 1 / Section 2.1)
for a pairing group family `P`, setup law `setup : ℕ → PMF P.G₀.Desc`, and degree schedule
`d : ℕ → ℕ`: every uniform strict-PPT adversary (`KzgSdhAdversary.IsPPT`) succeeds with
negligible probability in `Protocols.KZG.kzgSdhGame P setup d`.

As for `DiscreteLog` and `DecisionBDH`, `setup` is an arbitrary `ℕ → PMF P.G₀.Desc` rather than
an efficient KZG setup algorithm, and winning checks the pairing-based shifted-inverse relation
`e(witness, [τ]₁ - point • g₁) = g_T` (`-point` in place of `+c`) given the full degree-`d n`
SRS. -/
@[expose] def PairingGroupFamily.TSDH (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (d : ℕ → ℕ) : Prop :=
  Game.Indistinguishable (Protocols.KZG.kzgSdhGame P setup d) (fun _ _ => PMF.pure false)
    Protocols.KZG.KzgSdhAdversary.IsPPT

namespace Protocols.KZG

open Cslib.Crypto Cslib.Probability Polynomial
open Turing Turing.MultiTapeTM Turing.MultiTapePTM
open scoped NNReal ENNReal

section Reduction

/-- Typed `t`-SDH (`d(n)`-SDH) extraction transform on a single KZG equivocation candidate. -/
@[expose] def kzgExtractSdh {P : PairingGroupFamily} {desc : P.G₀.Desc}
    (b : KzgBindOutput P desc) : KzgSdhOutput P desc where
  point := b.point
  witness := if b.val₁ = b.val₂ then 0 else kzgExtractTrapdoor b.val₁ b.proof₁ b.val₂ b.proof₂

/-- Concrete KZG-to-SDH adversary reduction computing `kzgExtractSdh` from `A`'s output. -/
@[expose] def kzgBindToSdhAdversary {P : PairingGroupFamily} {d : ℕ → ℕ}
    (adversary : KzgBindAdversary P d) : KzgSdhAdversary P d :=
  fun n desc srs => kzgExtractSdh <$> adversary n desc srs

/-- Word-level `extractNat` and group-arithmetic implementation of `kzgExtractSdh`. -/
@[expose] def kzgExtractSdhWord (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (w : KzgBindWord) : KzgSdhWord where
  point := w.point
  witness :=
    if w.val₁ = w.val₂ then
      P.G₀.smul (desc, 0, P.G₀.encode desc (P.G₀.generator desc))
    else
      P.G₀.smul (desc,
        PrimeOrderGroupFamily.extractNat (P.G₀.order desc) w.val₂ 1 w.val₁ 0,
        P.G₀.add (desc, w.proof₁,
          P.G₀.smul (desc, P.G₀.order desc - 1, w.proof₂)))

private theorem encode_neg_smul_sub_one (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (g : P.G₀.Carrier desc) :
    ((P.G₀.order desc - 1 : ℕ) : ZMod (P.G₀.order desc)) • g = -g := by
  have hpos : 0 < P.G₀.order desc := (P.G₀.prime_order desc).pos
  have hcast : ((P.G₀.order desc - 1 : ℕ) : ZMod (P.G₀.order desc)) = -1 := by
    rw [Nat.cast_sub hpos, ZMod.natCast_self, zero_sub, Nat.cast_one]
  rw [hcast, neg_one_smul]

private theorem kzgExtractSdhWord_eq_toKzgSdhWord (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (b : KzgBindOutput P desc) :
    kzgExtractSdhWord P desc (toKzgBindWord desc b) = toKzgSdhWord desc (kzgExtractSdh b) := by
  have hv_iff : b.val₁.val = b.val₂.val ↔ b.val₁ = b.val₂ := (ZMod.val_injective _).eq_iff
  simp only [kzgExtractSdhWord, toKzgSdhWord, toKzgBindWord, kzgExtractSdh, hv_iff]
  by_cases heq : b.val₁ = b.val₂
  · simp only [heq, ↓reduceIte, P.G₀.smul_encode, Nat.cast_zero, zero_smul]
  · simp only [heq, ↓reduceIte, P.G₀.smul_encode, P.G₀.add_encode, encode_neg_smul_sub_one,
      ← sub_eq_add_neg, kzgExtractTrapdoor]
    have h1 : (1 : ZMod (P.G₀.order desc)).val = 1 := by
      have : Fact (1 < P.G₀.order desc) := ⟨(P.G₀.prime_order desc).one_lt⟩
      exact ZMod.val_one _
    have h0 : (0 : ZMod (P.G₀.order desc)).val = 0 := ZMod.val_zero
    have hinv : (PrimeOrderGroupFamily.extractNat (P.G₀.order desc) b.val₂.val 1 b.val₁.val 0 :
        ZMod (P.G₀.order desc)) = (b.val₂ - b.val₁)⁻¹ := by
      rw [← h1, ← h0, PrimeOrderGroupFamily.extractNat_zmod_val (Ne.symm heq)]
      ring
    rw [hinv]

@[fun_prop]
private theorem computableInPolyTime_kzgExtractSdhWord (P : PairingGroupFamily) (d : ℕ → ℕ) :
    ComputableInPolyTime (fun p : KzgSrsInput P d × KzgBindWord =>
        kzgExtractSdhWord P p.1.groupParameters p.2)
      (encProd (encKzgSrsInput P d) encKzgBindWord) encKzgSdhWord := by
  have hpt : ComputableInPolyTime (fun p : KzgSrsInput P d × KzgBindWord => p.2.point)
      (encProd (encKzgSrsInput P d) encKzgBindWord) encNat := by fun_prop
  have hw1 : ComputableInPolyTime (fun p : KzgSrsInput P d × KzgBindWord => p.2.val₁)
      (encProd (encKzgSrsInput P d) encKzgBindWord) encNat := by fun_prop
  have hw2 : ComputableInPolyTime (fun p : KzgSrsInput P d × KzgBindWord => p.2.val₂)
      (encProd (encKzgSrsInput P d) encKzgBindWord) encNat := by fun_prop
  have hc0 : ComputableInPolyTime (fun _ : KzgSrsInput P d × KzgBindWord => (0 : ℕ))
      (encProd (encKzgSrsInput P d) encKzgBindWord) encNat := ComputableInPolyTime.const 0
  have hc1 : ComputableInPolyTime (fun _ : KzgSrsInput P d × KzgBindWord => (1 : ℕ))
      (encProd (encKzgSrsInput P d) encKzgBindWord) encNat := ComputableInPolyTime.const 1
  have hord : ComputableInPolyTime (fun p : KzgSrsInput P d × KzgBindWord =>
      P.G₀.order p.1.groupParameters)
      (encProd (encKzgSrsInput P d) encKzgBindWord) encNat := by fun_prop
  have hord1 : ComputableInPolyTime (fun p : KzgSrsInput P d × KzgBindWord =>
      P.G₀.order p.1.groupParameters - 1)
      (encProd (encKzgSrsInput P d) encKzgBindWord) encNat :=
    ComputableInPolyTime.binary_sub' hord hc1
  have hzero : ComputableInPolyTime
      (fun p : KzgSrsInput P d × KzgBindWord =>
        P.G₀.smul (p.1.groupParameters, 0,
          P.G₀.encode p.1.groupParameters (P.G₀.generator p.1.groupParameters)))
      (encProd (encKzgSrsInput P d) encKzgBindWord) encBits := by polytime
  have hext : ComputableInPolyTime
      (fun p : KzgSrsInput P d × KzgBindWord =>
        P.G₀.smul (p.1.groupParameters,
          PrimeOrderGroupFamily.extractNat (P.G₀.order p.1.groupParameters)
            p.2.val₂ 1 p.2.val₁ 0,
          P.G₀.add (p.1.groupParameters, p.2.proof₁,
            P.G₀.smul (p.1.groupParameters, P.G₀.order p.1.groupParameters - 1, p.2.proof₂))))
      (encProd (encKzgSrsInput P d) encKzgBindWord) encBits := by polytime
  have hwit : ComputableInPolyTime
      (fun p : KzgSrsInput P d × KzgBindWord =>
        (kzgExtractSdhWord P p.1.groupParameters p.2).witness)
      (encProd (encKzgSrsInput P d) encKzgBindWord) encBits :=
    (ComputableInPolyTime.ite (ComputableInPolyTime.decide_eq' hw1 hw2) hzero hext).of_enc_eq
      fun p => by simp only [kzgExtractSdhWord, decide_eq_true_eq]
  exact encKzgSdhWord_mk_polyTime hpt hwit

/-- Strict-PPT preservation for `kzgBindToSdhAdversary`: mapping any uniform strict-PPT
KZG evaluation-binding adversary produces a uniform strict-PPT `t`-SDH adversary. -/
theorem isPPT_kzgBindToSdhAdversary {P : PairingGroupFamily} {d : ℕ → ℕ}
    {adversary : KzgBindAdversary P d} (hA : adversary.IsPPT) :
    (kzgBindToSdhAdversary adversary).IsPPT := by
  have hMap := hA.map_with (f := fun x w => kzgExtractSdhWord P x.groupParameters w)
    (computableInPolyTime_kzgExtractSdhWord P d)
  refine hMap.congr fun x => ?_
  simp only [kzgBindToSdhAdversary, ProbComp.eval_map, PMF.map_comp]
  congr 1; funext b
  exact kzgExtractSdhWord_eq_toKzgSdhWord P x.groupParameters b

private theorem runFrom_extendTapes_wordsCfg {kp ks : ℕ} {State : Type}
    (tm : MultiTapeTM kp Bool State) (e : Fin kp ↪ Fin ks) {input out : List Bool} {t : ℕ}
    (h : tm.runFrom (tm.initCfg input) t = wordsCfg input none (fun _ => []) out) :
    (tm.extendTapes e).runFrom ((tm.extendTapes e).initCfg input) t =
      wordsCfg input none (fun _ => []) out := by
  let p : tm.RunPath input := MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) t
  have hpHead : p.head = tm.initCfg input := rfl
  have hpLast : p.last = wordsCfg input none (fun _ => []) out :=
    (MultiTapeTM.runPath_last_eq_runFrom p).symm.trans h
  obtain ⟨q, hqHead, hqLast, hqLen, -⟩ := MultiTapeTM.exists_runPath_extendTapes e
    (p := p) hpHead [] (tapes := fun _ _ => none) (heads := fun _ => 0)
    (fun _ => rfl) (fun _ => rfl)
  have hqHead' : q.head = (tm.extendTapes e).initCfg input := hqHead
  have hqLast' : q.last = wordsCfg input none (fun _ => []) out := by
    rw [hqLast, hpLast, prependOutput_wordsCfg, List.nil_append]
    exact (MultiTapeTM.embed_eq_of_forall_embed e (wordsCfg input none (fun _ => []) out)
      (fun _ => by simp [wordsCfg]) (fun _ => rfl)).trans (by
        ext <;> simp [wordsCfg])
  have hpLen : p.length = t := rfl
  simpa only [hqHead', hqLen, hpLen] using
    (MultiTapeTM.runPath_last_eq_runFrom q).symm.trans hqLast'

private theorem realizes_pair_prefix {α β : Type}
    {input : α ↪ List Bool} {middle : β ↪ List Bool}
    {program : α → ProbComp β} {tpre tp : α → ℕ}
    {kp ks : ℕ} {StateP ControlS : Type} [Finite StateP] [Finite ControlS]
    (prepare : MultiTapeTM kp Bool StateP)
    (source : MultiTapePTM ks Bool ControlS)
    (hprepare : ∀ a, prepare.runFrom (prepare.initCfg (input a)) (tpre a) =
      wordsCfg (input a) none (fun _ => []) (delimit (input a)))
    (hsource : ∀ a, (ProbComp.eval (program a)).map middle =
      ProbComp.eval (source.runClosed (tp a) (input a)) ∧
      ∀ final ∈ (ProbComp.eval (source.runConfigFrom (ProbComp.uniform Bool) Empty.elim
        (tp a) (source.initialConfig (input a)))).support,
        final.tapes.state = none) :
    let prepare' := prepare.extendTapes (Fin.castLEEmb (le_max_left kp ks))
    let source' := MultiTapePTM.extendTapes source (Fin.castLEEmb (le_max_right kp ks))
    let m1 := (MultiTapePTM.ofDeterministic prepare').seq source'
    ∀ a, (ProbComp.eval ((fun b => (a, b)) <$> program a)).map (encProd input middle) =
      ProbComp.eval (m1.runClosed (tpre a + tp a) (input a)) ∧
      ∀ final ∈ (ProbComp.eval (m1.runConfigFrom (ProbComp.uniform Bool) Empty.elim
        (tpre a + tp a) (m1.initialConfig (input a)))).support,
        final.tapes.state = none := by
  intro prepare' source' m1 a
  let _ : Fintype (StateP ⊕ ControlS) := Fintype.ofFinite _
  have hprep_cfg : prepare'.runFrom (prepare'.initCfg (input a)) (tpre a) =
      wordsCfg (input a) none (fun _ => []) (delimit (input a)) :=
    runFrom_extendTapes_wordsCfg prepare (Fin.castLEEmb (le_max_left kp ks)) (hprepare a)
  have hsrc_halt : ∀ final ∈ (ProbComp.eval
      (source'.runClosedConfigFrom (tp a) (source'.initialConfig (input a)))).support,
      final.tapes.state = none := by
    intro final hfinal
    have hinit : source'.initialConfig (input a) =
        (source.initialConfig (input a)).embed (Fin.castLEEmb (le_max_right kp ks))
          (fun _ _ => none) (fun _ => 0) :=
      MultiTapeMachine.initialConfig_extendTapes source _ _
    rw [hinit, MultiTapePTM.runClosedConfigFrom, MultiTapePTM.runConfigFrom_embed,
      ProbComp.eval_map, PMF.mem_support_map_iff] at hfinal
    obtain ⟨orig, horig, rfl⟩ := hfinal
    exact (hsource a).2 orig horig
  refine ⟨?_, MultiTapePTM.seq_prependOutput_halted prepare' source' (input a)
    (delimit (input a)) (tpre a) (tp a) hprep_cfg hsrc_halt⟩
  rw [ProbComp.eval_map, PMF.map_comp,
    show (⇑(encProd input middle) ∘ fun b => (a, b)) =
      (fun w => delimit (input a) ++ w) ∘ middle by funext x; rfl,
    ← PMF.map_comp, (hsource a).1, ← MultiTapePTM.runClosed_extendTapes source
      (Fin.castLEEmb (le_max_right kp ks)),
    MultiTapePTM.eval_seq_prependOutput prepare' source' (input a)
      (delimit (input a)) (tpre a) (tp a) hprep_cfg hsrc_halt]

private theorem det_tm_realizes {α β : Type}
    {input : α ↪ List Bool} {output : β ↪ List Bool} {f : α → β} {tf sf : α → ℕ}
    {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (htm : ∀ a, tm.ComputesInTimeAndSpace (input a) (output (f a)) (tf a) (sf a)) (a : α) :
    (ProbComp.eval (pure (f a) : ProbComp β)).map output =
      ProbComp.eval ((MultiTapePTM.ofDeterministic tm).runClosed (tf a) (input a)) ∧
      ∀ final ∈ (ProbComp.eval ((MultiTapePTM.ofDeterministic tm).runClosedConfigFrom (tf a)
        ((MultiTapePTM.ofDeterministic tm).initialConfig (input a)))).support,
        final.tapes.state = none := by
  obtain ⟨⟨u, hu, hout⟩, htime, -⟩ := htm a
  have hhalt : (tm.runFrom (tm.initCfg (input a)) (tf a)).state = none :=
    runsInTime_iff_halted.mp htime
  have heq : tm.runFrom (tm.initCfg (input a)) u = tm.runFrom (tm.initCfg (input a)) (tf a) := by
    rcases le_total u (tf a) with hut | htu
    · exact (tm.runFrom_eq_of_halt _ hut hu).symm
    · exact tm.runFrom_eq_of_halt _ htu hhalt
  refine ⟨?_, ?_⟩
  · rw [ProbComp.eval_pure, PMF.pure_map, MultiTapePTM.eval_runClosed_ofDeterministic, ← heq, hout]
  · intro final hfinal
    rw [MultiTapePTM.eval_runClosedConfigFrom_ofDeterministic, PMF.mem_support_pure_iff] at hfinal
    exact hfinal ▸ hhalt

private theorem realizes_seq_det {α β γ : Type}
    {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {program : α → ProbComp β} {f : α × β → γ}
    {t1 t2' : α → ℕ} {tf sf : α × β → ℕ}
    {k1 ke : ℕ} {S1 Se : Type}
    (m1 : MultiTapePTM k1 Bool S1) (post : MultiTapeTM ke Bool Se)
    (hm1 : ∀ a, (ProbComp.eval ((fun b => (a, b)) <$> program a)).map (encProd input middle) =
      ProbComp.eval (m1.runClosed (t1 a) (input a)) ∧
      ∀ final ∈ (ProbComp.eval (m1.runConfigFrom (ProbComp.uniform Bool) Empty.elim
        (t1 a) (m1.initialConfig (input a)))).support,
        final.tapes.state = none)
    (hpost : ∀ p, post.ComputesInTimeAndSpace (encProd input middle p) (output (f p)) (tf p) (sf p))
    (htf : ∀ a b, b ∈ (ProbComp.eval (program a)).support → tf (a, b) ≤ t2' a) :
    let m2 := (MultiTapePTM.ofDeterministic post).comp m1 true
    ∀ a, (ProbComp.eval ((fun b => f (a, b)) <$> program a)).map output =
      ProbComp.eval (m2.runClosed (2 * t1 a + t2' a + 4) (input a)) ∧
      ∀ final ∈ (ProbComp.eval (m2.runConfigFrom (ProbComp.uniform Bool) Empty.elim
        (2 * t1 a + t2' a + 4) (m2.initialConfig (input a)))).support,
        final.tapes.state = none := by
  intro m2 a
  have hm1_halt := (hm1 a).2
  have hhalt2 : ∀ word ∈ (ProbComp.eval (m1.runClosed (t1 a) (input a))).support,
      ∀ final ∈ (ProbComp.eval ((MultiTapePTM.ofDeterministic post).runClosedConfigFrom (t2' a)
        ((MultiTapePTM.ofDeterministic post).initialConfig word))).support,
        final.tapes.state = none := by
    intro word hword final hfinal
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ((hm1 a).1 ▸ hword)
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hp
    obtain ⟨b, hb, rfl⟩ := hp
    rw [(MultiTapePTM.ofDeterministic post).eval_runClosedConfigFrom_eq_of_halted _
      (htf a b hb) (det_tm_realizes post hpost (a, b)).2] at hfinal
    exact (det_tm_realizes post hpost (a, b)).2 final hfinal
  have hstep : 2 * t1 a + t2' a + 4 = t1 a + (t1 a + 4 + t2' a) := by omega
  rw [hstep]
  refine ⟨?_, MultiTapePTM.comp_halted m1 (MultiTapePTM.ofDeterministic post) true
    (input a) (t1 a) (t2' a) hm1_halt hhalt2⟩
  rw [MultiTapePTM.eval_comp m1 (MultiTapePTM.ofDeterministic post) true
    (input a) (t1 a) (t2' a) hm1_halt hhalt2, Probability.PMF.monad_bind_eq_bind,
    ← (hm1 a).1, ProbComp.eval_map, PMF.map_comp, ProbComp.eval_map, PMF.map_comp, PMF.bind_map]
  change (ProbComp.eval (program a)).bind (fun b => PMF.pure (output (f (a, b)))) =
    (ProbComp.eval (program a)).bind (fun b =>
      ProbComp.eval ((MultiTapePTM.ofDeterministic post).runClosed (t2' a)
        (encProd input middle (a, b))))
  refine PMF.bind_congr_on_support _ _ _ fun b hb => ?_
  rw [(MultiTapePTM.ofDeterministic post).eval_runClosed_eq_of_halted
    (encProd input middle (a, b)) (htf a b hb) (det_tm_realizes post hpost (a, b)).2,
    ← (det_tm_realizes post hpost (a, b)).1, ProbComp.eval_pure, PMF.pure_map]

private theorem delimit_tm_runFrom {α : Type} {input : α ↪ List Bool}
    {c₁ d₁ kp : ℕ} {Sp : Type} (tmp : MultiTapeTM kp Bool Sp)
    (htmp : ∀ x : α, tmp.ComputesTidilyInTimeAndSpace (input x) (delimit (input x))
      (c₁ * ((input x).length + 1) ^ d₁) (c₁ * ((input x).length + 1) ^ d₁))
    (x : α) :
    tmp.runFrom (tmp.initCfg (input x)) (c₁ * ((input x).length + 1) ^ d₁) =
      wordsCfg (input x) none (fun _ => []) (delimit (input x)) := by
  obtain ⟨p, hhead, hlast, htime, -⟩ := computesTidily_iff.mp (htmp x)
  have hinit : wordsCfg (input x) (some tmp.q₀) (fun _ => []) [] = tmp.initCfg (input x) := by
    ext <;> simp [MultiTapeNTM.initCfg, wordsCfg]
  have hrun : tmp.runFrom (tmp.initCfg (input x)) p.time =
      wordsCfg (input x) none (fun _ => []) (delimit (input x)) := by
    have heq := MultiTapeTM.runPath_last_eq_runFrom p
    rw [hlast, hhead, hinit] at heq
    exact heq.symm
  have hhalt : (tmp.runFrom (tmp.initCfg (input x)) p.time).state = none := by
    rw [hrun]; rfl
  exact (MultiTapeTM.runFrom_eq_of_halt tmp _ htime hhalt).trans hrun

private theorem kzgBindToSdh_realizesBudget (P : PairingGroupFamily) (d : ℕ → ℕ)
    {c₁ d₁ c₂ d₂ kp ke : ℕ} {Sp Se : Type} [Finite Sp] [Finite Se]
    (tmp : MultiTapeTM kp Bool Sp) (tme : MultiTapeTM ke Bool Se)
    (htmp : ∀ x : KzgSrsInput P d, tmp.ComputesTidilyInTimeAndSpace (encKzgSrsInput P d x)
      (delimit (encKzgSrsInput P d x)) (c₁ * ((encKzgSrsInput P d x).length + 1) ^ d₁)
      (c₁ * ((encKzgSrsInput P d x).length + 1) ^ d₁))
    (htme : ∀ p : KzgSrsInput P d × KzgBindWord, tme.ComputesTidilyInTimeAndSpace
      (encProd (encKzgSrsInput P d) encKzgBindWord p)
      (encKzgSdhWord (kzgExtractSdhWord P p.1.groupParameters p.2))
      (c₂ * ((encProd (encKzgSrsInput P d) encKzgBindWord p).length + 1) ^ d₂)
      (c₂ * ((encProd (encKzgSrsInput P d) encKzgBindWord p).length + 1) ^ d₂))
    {L : ℕ → ℕ} {n : ℕ} {budget : KzgBudget} {adversary : KzgBindAdversary P d}
    (hA : KzgBindWithin P d L n budget adversary) :
    KzgSdhWithin P d L n
      { time := 2 * (c₁ * (L n + 1) ^ d₁ + budget.time) +
          c₂ * (c₁ * (L n + 1) ^ d₁ + budget.time + 1) ^ d₂ + 4
        tapes := budget.tapes + (ke + kp + 2)
        states := budget.states +
          (Nat.card Sp + Nat.card ((MarkWorkState ⊕ RewindWorkState) ⊕ Se)) }
      (kzgBindToSdhAdversary adversary) := by
  obtain ⟨T, ks, ControlS, hfinS, source, hTle, hks, hSt, hcomp⟩ := hA
  let tpre : KzgSrsInput P d → ℕ := fun x => c₁ * ((encKzgSrsInput P d x).length + 1) ^ d₁
  let tpost : KzgSrsInput P d → ℕ := fun x => c₂ * (tpre x + T x + 1) ^ d₂
  let K := max kp ks
  let prepare' := tmp.extendTapes (Fin.castLEEmb (le_max_left kp ks))
  let source' := MultiTapePTM.extendTapes source (Fin.castLEEmb (le_max_right kp ks))
  let m1 := (MultiTapePTM.ofDeterministic prepare').seq source'
  let m2 := (MultiTapePTM.ofDeterministic tme).comp m1 true
  have hm1 := realizes_pair_prefix tmp source (delimit_tm_runFrom tmp htmp) hcomp
  have hcomp1 : ComputesInTimeOn (encKzgSrsInput P d)
      (encProd (encKzgSrsInput P d) encKzgBindWord) (fun a => tpre a + T a)
      (fun a => (fun b => (a, b)) <$> toKzgBindWord a.groupParameters <$>
        adversary a.secParam a.groupParameters a.srs) :=
    ⟨K, Sp ⊕ ControlS, inferInstance, m1, fun a => by simpa only [Functor.map_map] using hm1 a⟩
  have htf : ∀ (x : KzgSrsInput P d) (w : KzgBindWord),
      w ∈ (ProbComp.eval (toKzgBindWord x.groupParameters <$>
        adversary x.secParam x.groupParameters x.srs)).support →
      c₂ * ((encProd (encKzgSrsInput P d) encKzgBindWord (x, w)).length + 1) ^ d₂ ≤ tpost x := by
    intro x w hw
    have hlen : (encProd (encKzgSrsInput P d) encKzgBindWord (x, w)).length ≤ tpre x + T x :=
      hcomp1.length_le x (by rw [ProbComp.eval_map, PMF.mem_support_map_iff]; exact ⟨w, hw, rfl⟩)
    exact Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (Nat.succ_le_succ hlen) d₂)
  have hm2 := realizes_seq_det m1 tme hm1 (fun p => (htme p).computesInTimeAndSpace) htf
  have hcongr (x : KzgSrsInput P d) :
      (ProbComp.eval (toKzgSdhWord x.groupParameters <$>
        kzgBindToSdhAdversary adversary x.secParam x.groupParameters x.srs)).map encKzgSdhWord =
        (ProbComp.eval ((fun b => kzgExtractSdhWord P x.groupParameters b) <$>
          (toKzgBindWord x.groupParameters <$>
            adversary x.secParam x.groupParameters x.srs))).map encKzgSdhWord := by
    simp only [kzgBindToSdhAdversary, ProbComp.eval_map, PMF.map_comp]
    congr 1; funext b
    exact congrArg encKzgSdhWord (kzgExtractSdhWord_eq_toKzgSdhWord P x.groupParameters b).symm
  refine ⟨fun x => 2 * (tpre x + T x) + tpost x + 4, ke + K + 2,
    (Sp ⊕ ControlS) ⊕ ((MarkWorkState ⊕ RewindWorkState) ⊕ Se), inferInstance, m2,
    fun x hx hlen => ?_, ?_, ?_, fun x => ⟨(hcongr x).trans (hm2 x).1, (hm2 x).2⟩⟩
  · have ht : T x ≤ budget.time := hTle x hx hlen
    have hl : tpre x ≤ c₁ * (L n + 1) ^ d₁ :=
      Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (Nat.succ_le_succ hlen) d₁)
    have hpow : tpost x ≤ c₂ * (c₁ * (L n + 1) ^ d₁ + budget.time + 1) ^ d₂ :=
      Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (by omega) d₂)
    dsimp only
    omega
  · have hK : K ≤ kp + budget.tapes :=
      Nat.max_le.mpr ⟨Nat.le_add_right kp _, hks.trans (Nat.le_add_left _ _)⟩
    dsimp only
    omega
  · rw [Nat.card_sum, Nat.card_sum]
    dsimp only
    omega

theorem exists_kzg_overhead_constants (P : PairingGroupFamily) (d : ℕ → ℕ) :
    ∃ c₁ d₁ c₂ d₂ tapePad statePad : ℕ,
      ∀ (L : ℕ → ℕ) (n : ℕ) (budget : KzgBudget) (adversary : KzgBindAdversary P d),
        KzgBindWithin P d L n budget adversary →
          KzgSdhWithin P d L n
            { time := 2 * (c₁ * (L n + 1) ^ d₁ + budget.time) +
                c₂ * (c₁ * (L n + 1) ^ d₁ + budget.time + 1) ^ d₂ + 4
              tapes := budget.tapes + tapePad
              states := budget.states + statePad }
            (kzgBindToSdhAdversary adversary) := by
  have hdel : ComputableInPolyTime (fun x : KzgSrsInput P d => delimit (encKzgSrsInput P d x))
      (encKzgSrsInput P d) encBits := by fun_prop
  obtain ⟨c₁, d₁, kp, Sp, hp, tmp, htmp⟩ := Internal.NormalForm.polyTime hdel
  obtain ⟨c₂, d₂, ke, Se, he, tme, htme⟩ :=
    Internal.NormalForm.polyTime (computableInPolyTime_kzgExtractSdhWord P d)
  let _ : Finite (MarkWorkState ⊕ RewindWorkState) := inferInstance
  exact ⟨c₁, d₁, c₂, d₂, ke + kp + 2,
    Nat.card Sp + Nat.card ((MarkWorkState ⊕ RewindWorkState) ⊕ Se),
    fun L n budget adversary hA => kzgBindToSdh_realizesBudget P d tmp tme htmp htme hA⟩

/-- Concrete `(time, tapes, states)` overhead budget for reducing `KzgBindAdversary P d` to
`KzgSdhAdversary P d` given SRS word-length bound `len` and target budget `budget`. -/
@[expose] noncomputable def kzgSdhBudget (P : PairingGroupFamily) (d : ℕ → ℕ)
    (len : ℕ) (budget : KzgBudget) : KzgBudget :=
  let c₁ := Classical.choose (exists_kzg_overhead_constants P d)
  let h₁ := Classical.choose_spec (exists_kzg_overhead_constants P d)
  let d₁ := Classical.choose h₁
  let h₂ := Classical.choose_spec h₁
  let c₂ := Classical.choose h₂
  let h₃ := Classical.choose_spec h₂
  let d₂ := Classical.choose h₃
  let h₄ := Classical.choose_spec h₃
  let tapePad := Classical.choose h₄
  let h₅ := Classical.choose_spec h₄
  let statePad := Classical.choose h₅
  { time := 2 * (c₁ * (len + 1) ^ d₁ + budget.time) +
      c₂ * (c₁ * (len + 1) ^ d₁ + budget.time + 1) ^ d₂ + 4
    tapes := budget.tapes + tapePad
    states := budget.states + statePad }

/-- Preserving `KzgBindWithin` through `kzgBindToSdhAdversary` at `kzgSdhBudget`. -/
theorem kzgSdhWithin_kzgBindToSdhAdversary {P : PairingGroupFamily} {d : ℕ → ℕ}
    {L : ℕ → ℕ} {n : ℕ} {budget : KzgBudget} {adversary : KzgBindAdversary P d}
    (hA : KzgBindWithin P d L n budget adversary) :
    KzgSdhWithin P d L n (kzgSdhBudget P d (L n) budget)
      (kzgBindToSdhAdversary adversary) := by
  unfold kzgSdhBudget
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (exists_kzg_overhead_constants P d)))))))
    L n budget adversary hA

/-- `(kzgSdhBudget P d (L n) (r n)).time` is polynomially bounded whenever `L` and `(r n).time`
are. -/
theorem polynomiallyBounded_kzgSdhBudget_time (P : PairingGroupFamily) (d : ℕ → ℕ)
    {L : ℕ → ℕ} {r : ℕ → KzgBudget}
    (hL : PolynomiallyBounded L) (ht : PolynomiallyBounded (fun n => (r n).time)) :
    PolynomiallyBounded (fun n => (kzgSdhBudget P d (L n) (r n)).time) := by
  unfold kzgSdhBudget
  set c₁ := Classical.choose (exists_kzg_overhead_constants P d)
  set d₁ := Classical.choose (Classical.choose_spec (exists_kzg_overhead_constants P d))
  set c₂ := Classical.choose (Classical.choose_spec
    (Classical.choose_spec (exists_kzg_overhead_constants P d)))
  set d₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_kzg_overhead_constants P d))))
  have hbase : PolynomiallyBounded (fun n => c₁ * (L n + 1) ^ d₁ + (r n).time) :=
    ((PolynomiallyBounded.const c₁).mul ((hL.add (.const 1)).pow d₁)).add ht
  exact (((PolynomiallyBounded.const 2).mul hbase).add
    ((PolynomiallyBounded.const c₂).mul ((hbase.add (.const 1)).pow d₂))).add (.const 4)

/-- Pointwise win-event dominance: every accepting KZG equivocation maps via `kzgExtractSdh` to
a valid `t`-SDH witness via `extractTrapdoor_of_equivocation`. -/
private theorem isSdhSolution_extract_of_equivocation {P : PairingGroupFamily}
    {desc : P.G₀.Desc} {d : ℕ} {τ : ZMod (P.G₀.order desc)} (b : KzgBindOutput P desc)
    (heq : isEvalEquivocation P (KZGSRS.setup P desc d τ) b = true) :
    isSdhSolution P (KZGSRS.setup P desc d τ) (kzgExtractSdh b) = true := by
  simp only [isEvalEquivocation, Bool.and_eq_true, decide_eq_true_eq] at heq
  rcases heq with ⟨⟨hne, hv₁⟩, hv₂⟩
  obtain ⟨hτ, _, hpair⟩ := extractTrapdoor_of_equivocation τ b.comm b.point b.val₁ b.proof₁
    b.val₂ b.proof₂ hne hv₁ hv₂
  have hnz : (KZGSRS.setup P desc d τ).g1Tau - b.point • P.G₁.generator desc ≠ 0 := by
    simp only [KZGSRS.setup, ← sub_smul]
    intro hz
    exact sub_ne_zero.mpr hτ (smul_left_injective (ZMod (P.G₀.order desc))
      (P.G₁.generator_ne_zero desc) (hz.trans (zero_smul _ _).symm))
  simp only [isSdhSolution, kzgExtractSdh, hne, ↓reduceIte, decide_eq_true_eq]
  exact ⟨hnz, hpair⟩

/-- Every single-point KZG evaluation-binding adversary is bounded in success probability by
`kzgBindToSdhAdversary adversary` in `kzgSdhGame`. -/
theorem succProbability_kzgEvalBindingGame_le (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (d : ℕ → ℕ) (adversary : KzgBindAdversary P d) (n : ℕ) :
    Game.succProbability (kzgEvalBindingGame P setup d adversary n) ≤
      Game.succProbability (kzgSdhGame P setup d (kzgBindToSdhAdversary adversary) n) := by
  refine NNReal.coe_le_coe.mp ?_
  rw [Game.coe_succProbability, Game.coe_succProbability]
  refine ENNReal.toReal_mono
    ((PMF.coe_le_one _ true).trans_lt ENNReal.one_lt_top |>.ne) ?_
  simp only [kzgEvalBindingGame, kzgSdhGame, kzgBindToSdhAdversary, Bind.bind, Pure.pure,
    PMF.bind_apply, PMF.pure_apply]
  gcongr with desc τ
  classical
  simp only [ProbComp.eval_map, PMF.map_apply]
  have h1 : (∑' b, (ProbComp.eval (adversary n desc (KZGSRS.setup P desc (d n) τ))) b *
      @ite ℝ≥0∞ (true = isEvalEquivocation P (KZGSRS.setup P desc (d n) τ) b)
        (Classical.propDecidable _) 1 0) ≤
      ∑' b, (ProbComp.eval (adversary n desc (KZGSRS.setup P desc (d n) τ))) b *
        if true = isSdhSolution P (KZGSRS.setup P desc (d n) τ) (kzgExtractSdh b)
          then 1 else 0 := by
    gcongr with b
    rcases hb : isEvalEquivocation P (KZGSRS.setup P desc (d n) τ) b with _ | _
    · simp
    · simp [isSdhSolution_extract_of_equivocation b hb]
  refine h1.trans_eq ?_
  calc (∑' b, (ProbComp.eval (adversary n desc (KZGSRS.setup P desc (d n) τ))) b *
        if true = isSdhSolution P (KZGSRS.setup P desc (d n) τ) (kzgExtractSdh b) then 1 else 0)
      = ∑' b, ∑' s, (if s = kzgExtractSdh b then
            (ProbComp.eval (adversary n desc (KZGSRS.setup P desc (d n) τ))) b else 0) *
          if true = isSdhSolution P (KZGSRS.setup P desc (d n) τ) s then 1 else 0 := by
        refine tsum_congr fun b => ?_
        simp only [tsum_ite_eq, ite_mul, zero_mul]
    _ = _ := by
        rw [tsum_comm]
        exact tsum_congr fun s => by
          rw [ENNReal.tsum_mul_right]
          congr 1
          by_cases hs : isSdhSolution P (KZGSRS.setup P desc (d n) τ) s = true <;> simp [hs]

/-- **Concrete KZG single-point evaluation-binding security (`Game.SuccWithin`,
`[KateZaveruchaGoldberg2010]` Theorem 1 / Evaluation Binding):** any concrete
`P.TSDHWithin setup d L εSdh` (`d(n)`-SDH) bound directly yields loss-`1` concrete binding
security at budget `kzgSdhBudget P d (L n) r` (meaningful when `L n` covers
`kzgSrsInputLengthBound`). -/
theorem kzgEvalBinding_succWithin (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (d L : ℕ → ℕ) {εSdh : ℕ → KzgBudget → ℝ≥0}
    (hSdh : P.TSDHWithin setup d L εSdh) :
    Game.SuccWithin (kzgEvalBindingGame P setup d) (KzgBindWithin P d L)
      (fun n r => εSdh n (kzgSdhBudget P d (L n) r)) := by
  intro n r adversary hA
  exact (succProbability_kzgEvalBindingGame_le P setup d adversary n).trans
    (hSdh n (kzgSdhBudget P d (L n) r) (kzgBindToSdhAdversary adversary)
      (kzgSdhWithin_kzgBindToSdhAdversary hA))

/-- **Uniform asymptotic KZG single-point evaluation binding (`[KateZaveruchaGoldberg2010]`
Theorem 1 / Evaluation Binding):** under `P.TSDH setup d` (`t`-SDH for degree schedule `d`), every
uniform strict-PPT KZG adversary succeeds with negligible probability in `kzgEvalBindingGame`. -/
theorem kzgEvalBinding_indistinguishable_of_sdh (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (d : ℕ → ℕ)
    (hSdh : P.TSDH setup d) :
    Game.Indistinguishable (kzgEvalBindingGame P setup d) (fun _ _ => PMF.pure false)
      KzgBindAdversary.IsPPT := by
  intro adversary hA
  exact negligible_of_le (hSdh (kzgBindToSdhAdversary adversary)
    (isPPT_kzgBindToSdhAdversary hA)) fun n => by
    simpa only [Game.advantage_pure_false] using
      succProbability_kzgEvalBindingGame_le P setup d adversary n

end Reduction

section MultiPointAndNonVacuity

private theorem succProbability_polyEvalZero_le {q : ℕ} [Fact q.Prime]
    (f : Polynomial (ZMod q)) (hf : f ≠ 0) :
    Game.succProbability (do
        let τ ← PMF.uniformOfFintype (ZMod q)
        return decide (f.eval τ = 0)) ≤
      (f.natDegree : ℝ≥0) / (q : ℝ≥0) := by
  rw [Game.succProbability]
  have hcard_eq : Fintype.card (ZMod q) = q := ZMod.card q
  have hsub : (Finset.univ.filter fun τ : ZMod q => f.eval τ = 0).card ≤ f.natDegree := by
    refine le_trans (Finset.card_le_card fun τ hτ => ?_)
      (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' f))
    rw [Finset.mem_filter] at hτ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot.def]
    exact hτ.2
  have hprob : ((do
      let τ ← PMF.uniformOfFintype (ZMod q)
      return decide (f.eval τ = 0)) : Game) true =
      ((Finset.univ.filter fun τ : ZMod q => f.eval τ = 0).card : ℝ≥0∞) / q := by
    simp only [Bind.bind, Pure.pure, PMF.bind_apply, PMF.uniformOfFintype_apply,
      PMF.pure_apply, hcard_eq, tsum_fintype]
    rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]
    congr 1
    simp only [Finset.sum_boole, eq_comm (a := true), decide_eq_true_eq]
  rw [hprob]
  have hle : ((Finset.univ.filter fun τ : ZMod q => f.eval τ = 0).card : ℝ≥0∞) / q ≤
      (f.natDegree : ℝ≥0∞) / q :=
    ENNReal.div_le_div_right (Nat.cast_le.mpr hsub) _
  refine le_trans (ENNReal.toNNReal_mono
    (ENNReal.div_lt_top (ENNReal.natCast_ne_top _)
      (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)).ne hle) ?_
  simp [ENNReal.toNNReal_div]

/-- Under uniform trapdoor `τ : ZMod (P.G₀.order desc)`, the vanishing polynomial
`Lagrange.nodal S id` evaluates to `0` at `τ` with probability at most `S.card / q`. -/
theorem kzgVerifyMulti_nodal_vanish_prob_le (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (S : Finset (ZMod (P.G₀.order desc))) :
    Game.succProbability (do
        let τ ← PMF.uniformOfFintype (ZMod (P.G₀.order desc))
        return decide ((_root_.Lagrange.nodal S id).eval τ = 0)) ≤
      (S.card : ℝ≥0) / (P.G₀.order desc : ℝ≥0) := by
  have hne : _root_.Lagrange.nodal S (id : ZMod (P.G₀.order desc) → _) ≠ 0 := by
    rw [_root_.Lagrange.nodal]
    exact Finset.prod_ne_zero_iff.mpr fun z _ => Polynomial.X_sub_C_ne_zero z
  simpa only [_root_.Lagrange.natDegree_nodal] using
    succProbability_polyEvalZero_le (_root_.Lagrange.nodal S id) hne

/-- Given two distinct claimed multi-point evaluation maps `y₁, y₂` on `S`, uniform `τ` makes their
Lagrange interpolants agree at `τ` with probability at most `(S.card - 1) / q`. -/
theorem kzgVerifyMulti_interpolate_collision_le (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (S : Finset (ZMod (P.G₀.order desc)))
    {y₁ y₂ : ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc)}
    (hne : ∃ z ∈ S, y₁ z ≠ y₂ z) :
    Game.succProbability (do
        let τ ← PMF.uniformOfFintype (ZMod (P.G₀.order desc))
        return decide ((_root_.Lagrange.interpolate S id y₂ -
          _root_.Lagrange.interpolate S id y₁).eval τ = 0)) ≤
      ((S.card - 1 : ℕ) : ℝ≥0) / (P.G₀.order desc : ℝ≥0) := by
  obtain ⟨z, hz, hdiff⟩ := hne
  let diff := _root_.Lagrange.interpolate S id y₂ - _root_.Lagrange.interpolate S id y₁
  have hne0 : diff ≠ 0 := by
    intro h0
    have hev := congrArg (fun p => p.eval z) h0
    have hinj : Set.InjOn id (S : Set (ZMod (P.G₀.order desc))) :=
      Function.injective_id.injOn
    simp only [diff, eval_sub, eval_zero] at hev
    have h1 := _root_.Lagrange.eval_interpolate_at_node y₁ hinj hz
    have h2 := _root_.Lagrange.eval_interpolate_at_node y₂ hinj hz
    simp only [id_eq] at h1 h2
    rw [h1, h2] at hev
    exact hdiff (sub_eq_zero.mp hev).symm
  have hdeg : diff.natDegree ≤ S.card - 1 := by
    have hinj : Set.InjOn id (S : Set (ZMod (P.G₀.order desc))) :=
      Function.injective_id.injOn
    have hlt : diff.degree < S.card := by
      have h1 := _root_.Lagrange.degree_interpolate_lt y₂ hinj
      have h2 := _root_.Lagrange.degree_interpolate_lt y₁ hinj
      exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt h1 h2)
    rw [Polynomial.degree_eq_natDegree hne0] at hlt
    exact Nat.le_sub_one_of_lt (WithBot.coe_lt_coe.mp hlt)
  exact (succProbability_polyEvalZero_le diff hne0).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hdeg) zero_le)

/-- Constant-output poly-time attacker breaking single-point KZG evaluation binding whenever
`τ = 0` (`comm = 0`, `z = 1`, `(0, 0)` and `(1, g₀)`). -/
@[expose] def kzgZeroTauAttacker (P : PairingGroupFamily) (d : ℕ → ℕ) : KzgBindAdversary P d :=
  fun _ desc _ => pure ⟨0, 1, 0, 0, 1, P.G₀.generator desc⟩

@[fun_prop]
private theorem computableInPolyTime_kzgZeroTauAttacker (P : PairingGroupFamily) (d : ℕ → ℕ) :
    ComputableInPolyTime
      (fun x : KzgSrsInput P d =>
        toKzgBindWord x.groupParameters ⟨0, 1, 0, 0, 1, P.G₀.generator x.groupParameters⟩)
      (encKzgSrsInput P d) encKzgBindWord := by
  have hd : ComputableInPolyTime (fun x : KzgSrsInput P d => x.groupParameters)
      (encKzgSrsInput P d) P.G₀.encDesc := by fun_prop
  have h0 : ComputableInPolyTime (fun x : KzgSrsInput P d => P.G₀.encode x.groupParameters 0)
      (encKzgSrsInput P d) encBits := by
    have hs : ComputableInPolyTime (fun x : KzgSrsInput P d =>
        P.G₀.smul (x.groupParameters, 0,
          P.G₀.encode x.groupParameters (P.G₀.generator x.groupParameters)))
        (encKzgSrsInput P d) encBits := by fun_prop
    exact hs.of_enc_eq fun x => by simp [P.G₀.smul_encode]
  have h1 : ComputableInPolyTime (fun x : KzgSrsInput P d =>
      (1 : ZMod (P.G₀.order x.groupParameters)).val)
      (encKzgSrsInput P d) encNat := by
    have hconst : ComputableInPolyTime (fun _ : KzgSrsInput P d => (1 : ℕ))
        (encKzgSrsInput P d) encNat := by fun_prop
    exact hconst.of_enc_eq fun x => by
      have : Fact (1 < P.G₀.order x.groupParameters) := ⟨(P.G₀.prime_order _).one_lt⟩
      simp [ZMod.val_one]
  have hgen : ComputableInPolyTime (fun x : KzgSrsInput P d =>
      P.G₀.encode x.groupParameters (P.G₀.generator x.groupParameters))
      (encKzgSrsInput P d) encBits := by fun_prop
  have hzero : ComputableInPolyTime (fun _ : KzgSrsInput P d => (0 : ℕ))
      (encKzgSrsInput P d) encNat := ComputableInPolyTime.const 0
  have hword : ComputableInPolyTime (fun x : KzgSrsInput P d =>
      toKzgBindWord x.groupParameters ⟨0, 1, 0, 0, 1, P.G₀.generator x.groupParameters⟩)
      (encKzgSrsInput P d) encKzgBindWord :=
    encKzgBindWord_mk_polyTime h0 h1 (hzero.of_enc_eq fun _ => by simp) h0 h1 hgen
  exact hword

/-- `kzgZeroTauAttacker` runs in uniform strict polynomial time. -/
theorem isPPT_kzgZeroTauAttacker (P : PairingGroupFamily) (d : ℕ → ℕ) :
    (kzgZeroTauAttacker P d).IsPPT := by
  obtain ⟨c, dexp, k, State, hfin, tm, htm⟩ :=
    Internal.NormalForm.polyTime (computableInPolyTime_kzgZeroTauAttacker P d)
  refine ComputableInTimeAndSpace.computesInTimeOn
    (⟨k, State, hfin, tm, fun x => (htm x).computesInTimeAndSpace⟩ :
      ComputableInTimeAndSpace _ (encKzgSrsInput P d) encKzgBindWord _ _)
    |>.isPPTOn (PolyBounded.of_forall_le c dexp fun _ => le_rfl) |>.congr fun x => by
      simp [kzgZeroTauAttacker]

/-- Concrete finite-control and halting-step witness for `kzgZeroTauAttacker P d` along any SRS
length schedule `L`. -/
theorem exists_kzgBudget_kzgZeroTauAttacker (P : PairingGroupFamily) (d : ℕ → ℕ) :
    ∃ c dexp tapes states : ℕ, ∀ L : ℕ → ℕ, ∀ n : ℕ,
      KzgBindWithin P d L n ⟨c * (L n + 1) ^ dexp, tapes, states⟩ (kzgZeroTauAttacker P d) := by
  obtain ⟨c, dexp, k, State, hfin, tm, htm⟩ :=
    Internal.NormalForm.polyTime (computableInPolyTime_kzgZeroTauAttacker P d)
  let _ : Finite State := hfin
  refine ⟨c, dexp, k, Nat.card State, fun L n => ?_⟩
  refine ⟨fun x => c * ((encKzgSrsInput P d x).length + 1) ^ dexp, k, State, hfin,
    MultiTapePTM.ofDeterministic tm, fun x _ hlen => ?_, le_rfl, le_rfl, fun x => ?_⟩
  · exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hlen) dexp)
  · have hdet := det_tm_realizes tm (fun a => (htm a).computesInTimeAndSpace) x
    rw [ProbComp.eval_pure, PMF.pure_map] at hdet
    refine ⟨?_, fun final hfinal => hdet.2 final hfinal⟩
    dsimp only [kzgZeroTauAttacker]
    rw [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, PMF.pure_map]
    exact hdet.1

private theorem isEvalEquivocation_zeroTau (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ) :
    isEvalEquivocation P (KZGSRS.setup P desc d 0)
      ⟨0, 1, 0, 0, 1, P.G₀.generator desc⟩ = true := by
  have : NeZero (P.G₀.order desc) := ⟨(P.G₀.prime_order desc).ne_zero⟩
  have : Nontrivial (ZMod (P.G₀.order desc)) :=
    ZMod.nontrivial_iff.mpr (P.G₀.prime_order desc).ne_one
  simp only [isEvalEquivocation, Bool.and_eq_true, decide_eq_true_eq, kzgVerifySingle_eq_true_iff,
    KZGSRS.setup, zero_smul, zero_sub, sub_zero, map_zero, LinearMap.zero_apply, one_smul,
    map_neg, LinearMap.neg_apply, neg_zero]
  exact ⟨⟨zero_ne_one, trivial⟩, trivial⟩

/-- **Non-vacuity concrete lower bound:** on any fixed group parameter `desc`, `kzgZeroTauAttacker`
wins `kzgEvalBindingGame` with probability at least `1 / P.G₀.order desc`. -/
theorem succProbability_kzgZeroTauAttacker_ge (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (d : ℕ → ℕ) (n : ℕ) :
    (1 : ℝ≥0) / (P.G₀.order desc : ℝ≥0) ≤
      Game.succProbability (kzgEvalBindingGame P (fun _ => PMF.pure desc) d
        (kzgZeroTauAttacker P d) n) := by
  have hge : ((P.G₀.order desc : ℝ≥0∞)⁻¹) ≤
      (kzgEvalBindingGame P (fun _ => PMF.pure desc) d (kzgZeroTauAttacker P d) n) true := by
    simp only [kzgEvalBindingGame, kzgZeroTauAttacker, Bind.bind, PMF.bind_apply]
    simp only [ProbComp.eval_pure]
    simp only [show (pure : Bool → PMF Bool) = PMF.pure from rfl, PMF.pure_apply,
      PMF.uniformOfFintype_apply, ZMod.card, ite_mul, one_mul, zero_mul, tsum_ite_eq]
    refine le_trans ?_ (le_tsum _ (0 : ZMod (P.G₀.order desc)))
    convert le_rfl
    simp only [isEvalEquivocation_zeroTau, ↓reduceIte, mul_one]
  rw [Game.succProbability, one_div]
  have hnn := ENNReal.toNNReal_mono (PMF.coe_le_one _ true |>.trans_lt ENNReal.one_lt_top |>.ne) hge
  simpa only [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] using hnn

/-- **Asymptotic non-vacuity refutation:** KZG evaluation binding fails for every fixed group
parameter `desc` (`¬ Game.Indistinguishable ...`). -/
theorem not_kzgEvalBinding_const_group (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ → ℕ) :
    ¬ Game.Indistinguishable (kzgEvalBindingGame P (fun _ => PMF.pure desc) d)
        (fun _ _ => PMF.pure false) KzgBindAdversary.IsPPT := by
  intro h
  have hneg := h (kzgZeroTauAttacker P d) (isPPT_kzgZeroTauAttacker P d)
  have hpos : (1 : ℝ≥0) / (P.G₀.order desc : ℝ≥0) ≠ 0 := by
    simp [(P.G₀.prime_order desc).ne_zero]
  exact not_negligible_const hpos (negligible_of_le hneg fun n => by
    simpa only [Game.advantage_pure_false] using
      succProbability_kzgZeroTauAttacker_ge P desc d n)

/-- **Non-vacuity refutation for `PairingGroupFamily.TSDH`:** `t`-SDH fails on every fixed
group parameter `desc` because `kzgBindToSdhAdversary (kzgZeroTauAttacker P d)` is strict PPT
and wins with probability at least `1 / P.G₀.order desc`. -/
theorem not_tsdh_const_group (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ → ℕ) :
    ¬ P.TSDH (fun _ => PMF.pure desc) d := by
  intro h
  have hneg := h (kzgBindToSdhAdversary (kzgZeroTauAttacker P d))
    (isPPT_kzgBindToSdhAdversary (isPPT_kzgZeroTauAttacker P d))
  have hpos : (1 : ℝ≥0) / (P.G₀.order desc : ℝ≥0) ≠ 0 := by
    simp [(P.G₀.prime_order desc).ne_zero]
  exact not_negligible_const hpos (negligible_of_le hneg fun n => by
    simpa only [Game.advantage_pure_false] using
      (succProbability_kzgZeroTauAttacker_ge P desc d n).trans
        (succProbability_kzgEvalBindingGame_le P (fun _ => PMF.pure desc) d
          (kzgZeroTauAttacker P d) n))

/-- **Concrete non-vacuity refutation for `PairingGroupFamily.TSDHWithin`:** no concrete
error bound strictly below `1 / P.G₀.order desc` at the zero-trapdoor budget can hold on fixed
`desc`. -/
theorem not_tsdhWithin_const_group (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (d L : ℕ → ℕ) (n : ℕ) (r : KzgBudget)
    (hbind : KzgBindWithin P d L n r (kzgZeroTauAttacker P d))
    {εSdh : ℕ → KzgBudget → ℝ≥0}
    (hlt : εSdh n (kzgSdhBudget P d (L n) r) < (1 : ℝ≥0) / (P.G₀.order desc : ℝ≥0)) :
    ¬ P.TSDHWithin (fun _ => PMF.pure desc) d L εSdh := by
  intro h
  have hle := h n (kzgSdhBudget P d (L n) r) (kzgBindToSdhAdversary (kzgZeroTauAttacker P d))
    (kzgSdhWithin_kzgBindToSdhAdversary hbind)
  have hge := (succProbability_kzgZeroTauAttacker_ge P desc d n).trans
    (succProbability_kzgEvalBindingGame_le P (fun _ => PMF.pure desc) d
      (kzgZeroTauAttacker P d) n)
  exact not_lt_of_ge (hge.trans hle) hlt

end MultiPointAndNonVacuity

end Cslib.Crypto.Protocols.KZG
