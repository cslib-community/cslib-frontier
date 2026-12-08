/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KZG
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete and Uniform Security for Single-Point KZG Commitments

This module lifts the algebraic single-point extraction theorem of
`CslibFrontier.Crypto.Protocols.KZG` (`extractTrapdoor_of_equivocation`) into pointwise,
conditional `Cslib.Crypto.Game.SuccWithin`, and uniform strict-PPT
`Cslib.Crypto.Game.Indistinguishable` reductions over any `PairingGroupFamily` `P`:

1. **Single-point asymmetric SRS & `t`-SDH game (`KzgSingleSrs`, `kzgSdhGame`,
   `kzgEvalBindingGame`, `PairingGroupFamily.AsymmetricTSDH`):** gives adversaries only the
   single-point KZG parameters `(g₀, τ • g₀, ..., τ ^ (d n) • g₀)` in `G₀` and `[τ]₁` in `G₁`
   (without bilateral higher `G₁` powers `g1Pow`), and formulates the novel asymmetric Type-III
   `t`-SDH assumption `PairingGroupFamily.AsymmetricTSDH` over arbitrary parameter-setup laws
   `setup : ℕ → PMF P.G₀.Desc`.
2. **Certified uniform-PPT reduction & conditional concrete step (`kzgBindToSdhAdversary`,
   `isPPT_kzgBindToSdhAdversary`, `succProbability_kzgEvalBindingGame_le`,
   `kzgEvalBinding_succWithin_of_reduction_le`,
   `kzgEvalBinding_indistinguishable_of_asymmetricTSDH`):**
   computes `kzgExtractTrapdoor` via `PrimeOrderGroupFamily.extractNat` and
   `PrimeOrderGroupFamily.wordSub`, proving uniform strict-PPT preservation, pointwise advantage
   dominance, a conditional Rule-2 `Game.SuccWithin` transfer step (`#4088`, `#5285`, `#5293`), and
   the uniform strict-PPT asymptotic step under `PairingGroupFamily.AsymmetricTSDH`.
3. **Non-vacuity refutations (`kzgZeroTauAttacker`, `succProbability_kzgZeroTauAttacker_ge`,
   `not_kzgEvalBinding_const_group`, `not_asymmetricTSDH_const_group`):** exhibits a strict-PPT
   attacker winning binding and `kzgSdhGame` with probability at least `1 / P.G₀.order desc` on any
   fixed group parameter `desc`.

## Main definitions

* `Cslib.Crypto.Protocols.KZG.KzgSingleSrs`, `Cslib.Crypto.Protocols.KZG.KzgSrsInput`,
  `Cslib.Crypto.Protocols.KZG.KzgBindOutput`, `Cslib.Crypto.Protocols.KZG.KzgSdhOutput`:
  single-point SRS challenge and adversary output records.
* `Cslib.Crypto.Protocols.KZG.kzgSdhGame`, `Cslib.Crypto.Protocols.KZG.kzgEvalBindingGame`:
  concrete degree-`d n` asymmetric `t`-SDH and KZG single-point evaluation-binding games.
* `Cslib.Crypto.PairingGroupFamily.AsymmetricTSDH`: asymmetric Type-III `t`-SDH (`d(n)`-SDH)
  hardness assumption, novel to this library.
* `Cslib.Crypto.Protocols.KZG.kzgBindToSdhAdversary`: trapdoor extractor reduction from KZG
  evaluation binding to `kzgSdhGame`.

## Main results

* `Cslib.Crypto.Protocols.KZG.isPPT_kzgBindToSdhAdversary`: uniform strict-PPT certificate for
  `kzgBindToSdhAdversary`.
* `Cslib.Crypto.Protocols.KZG.succProbability_kzgEvalBindingGame_le`: pointwise success-probability
  dominance against `kzgSdhGame`.
* `Cslib.Crypto.Protocols.KZG.kzgEvalBinding_indistinguishable_of_asymmetricTSDH`: uniform
  strict-PPT reduction step from KZG single-point evaluation binding to
  `PairingGroupFamily.AsymmetricTSDH`.
* `Cslib.Crypto.Protocols.KZG.not_kzgEvalBinding_const_group`,
  `Cslib.Crypto.Protocols.KZG.not_asymmetricTSDH_const_group`: non-vacuity refutations on any
  fixed group parameter.

## References

* [A. Kate, G. M. Zaverucha, I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications*][KateZaveruchaGoldberg2010] (single-group background for `AsymmetricTSDH`).
-/

public section

namespace Cslib.Crypto

namespace Protocols.KZG

open Cslib.Crypto Cslib.Probability Polynomial
open Turing Turing.MultiTapeTM
open scoped NNReal ENNReal

section Encodings

/-- Single-point KZG structured reference string over `P` at group parameters `desc` and degree
`d`, containing powers `[τ ^ i]₀` (`i ≤ d`) in `G₀` and only `[τ]₁` in `G₁` (omitting higher `G₁`
powers `g1Pow` used only by batched openings). -/
structure KzgSingleSrs (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ) where
  /-- Powers of `τ` in `G₀`: `(τ ^ i) • g₀` for `i ≤ d`. -/
  g0Pow : Fin (d + 1) → P.G₀.Carrier desc
  /-- Secret trapdoor point `[τ]₁` in `G₁`. -/
  g1Tau : P.G₁.Carrier desc

/-- Honest single-point KZG SRS generated from trapdoor `τ : ZMod (P.G₀.order desc)`. -/
@[expose] def KzgSingleSrs.setup (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ)
    (τ : ZMod (P.G₀.order desc)) : KzgSingleSrs P desc d where
  g0Pow i := (τ ^ i.val) • P.G₀.generator desc
  g1Tau := τ • P.G₁.generator desc

/-- Embed a single-point SRS into `KZGSRS` by zero-padding the unused `g1Pow` field. -/
@[expose] def KzgSingleSrs.toKZGSRS {P : PairingGroupFamily} {desc : P.G₀.Desc} {d : ℕ}
    (s : KzgSingleSrs P desc d) : KZGSRS P desc d where
  g0Pow := s.g0Pow
  g1Tau := s.g1Tau
  g1Pow _ := 0

/-- Single-point verification only reads `g0Pow` and `g1Tau`, so
`(KzgSingleSrs.setup ...).toKZGSRS` agrees identically with `KZGSRS.setup`. -/
theorem kzgVerifySingle_toKZGSRS_setup {P : PairingGroupFamily} {desc : P.G₀.Desc} {d : ℕ}
    (τ : ZMod (P.G₀.order desc)) (comm : P.G₀.Carrier desc) (z y : ZMod (P.G₀.order desc))
    (π : P.G₀.Carrier desc) :
    kzgVerifySingle (KzgSingleSrs.setup P desc d τ).toKZGSRS comm z y π =
      kzgVerifySingle (KZGSRS.setup P desc d τ) comm z y π := rfl

/-- Bit-string encoding of `KzgSingleSrs P desc d`: pairs the framed list of encoded `g0Pow`
elements with the encoded `g1Tau` element. -/
@[expose] def encKzgSingleSrs (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ) :
    KzgSingleSrs P desc d ↪ List Bool where
  toFun srs := encProd (encList encBits) encBits
    (List.ofFn (fun i => P.G₀.encode desc (srs.g0Pow i)), P.G₁.encode desc srs.g1Tau)
  inj' s₁ s₂ h := by
    have hp := (encProd (encList encBits) encBits).injective h
    simp only [Prod.mk.injEq] at hp
    have hg0 : s₁.g0Pow = s₂.g0Pow := funext fun i =>
      P.G₀.encode_injective desc (congrFun (List.ofFn_inj.mp hp.1) i)
    have hgt : s₁.g1Tau = s₂.g1Tau := P.G₁.encode_injective desc hp.2
    cases s₁; cases s₂; subst hg0; subst hgt; rfl

/-- Input provided to a degree-`d n` single-point KZG evaluation-binding or asymmetric `t`-SDH
adversary. -/
structure KzgSrsInput (P : PairingGroupFamily) (d : ℕ → ℕ) where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Pairing group parameters. -/
  groupParameters : P.G₀.Desc
  /-- Single-point degree-`d secParam` SRS over `groupParameters`. -/
  srs : KzgSingleSrs P groupParameters (d secParam)

/-- Bit-string encoding of `KzgSrsInput P d` (unary `secParam`, `groupParameters`, and `srs`). -/
enc_structure encKzgSrsInput (P : PairingGroupFamily) (d : ℕ → ℕ) : KzgSrsInput P d where
  secParam : encUnary,
  groupParameters : P.G₀.encDesc,
  srs : (encKzgSingleSrs P groupParameters (d secParam)) using
    ((encKzgSingleSrs P groupParameters (d secParam)).injective)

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

/-- Bit-string encoding of `KzgBindWord`: encodes commitment, evaluation point, claimed values, and
opening proofs. -/
enc_structure encKzgBindWord : KzgBindWord where
  comm : encBits,
  point : encNat,
  val₁ : encNat,
  proof₁ : encBits,
  val₂ : encNat,
  proof₂ : encBits

/-- Wire-format record for degree-`d n` asymmetric `t`-SDH adversary outputs. -/
structure KzgSdhWord where
  /-- Point representative `z < q`. -/
  point : ℕ
  /-- Shifted inverse witness `(τ - z)⁻¹ • g₀` word. -/
  witness : List Bool

/-- Bit-string encoding of `KzgSdhWord`: encodes shift scalar `point` and shifted inverse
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

/-- Typed output of a degree-`d n` asymmetric `t`-SDH adversary over `desc`. -/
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

end Encodings

section Games

/-- Type of single-point KZG evaluation-binding adversaries for degree schedule `d`. -/
abbrev KzgBindAdversary (P : PairingGroupFamily) (d : ℕ → ℕ) : Type :=
  ∀ (n : ℕ) (desc : P.G₀.Desc), KzgSingleSrs P desc (d n) → ProbComp (KzgBindOutput P desc)

/-- Type of degree-`d n` asymmetric `t`-SDH adversaries. -/
abbrev KzgSdhAdversary (P : PairingGroupFamily) (d : ℕ → ℕ) : Type :=
  ∀ (n : ℕ) (desc : P.G₀.Desc), KzgSingleSrs P desc (d n) → ProbComp (KzgSdhOutput P desc)

/-- A KZG evaluation-binding adversary is strict PPT when one uniform machine maps `encKzgSrsInput`
to `encKzgBindWord`. -/
@[expose] def KzgBindAdversary.IsPPT {P : PairingGroupFamily} {d : ℕ → ℕ}
    (adversary : KzgBindAdversary P d) : Prop :=
  IsPPTOn (encKzgSrsInput P d) encKzgBindWord fun x =>
    toKzgBindWord x.groupParameters <$> adversary x.secParam x.groupParameters x.srs

/-- An asymmetric `t`-SDH adversary is strict PPT when one uniform machine maps `encKzgSrsInput`
to `encKzgSdhWord`. -/
@[expose] def KzgSdhAdversary.IsPPT {P : PairingGroupFamily} {d : ℕ → ℕ}
    (adversary : KzgSdhAdversary P d) : Prop :=
  IsPPTOn (encKzgSrsInput P d) encKzgSdhWord fun x =>
    toKzgSdhWord x.groupParameters <$> adversary x.secParam x.groupParameters x.srs

/-- Winning predicate for the asymmetric `t`-SDH shifted-inverse game against `srs`. -/
@[expose] def isSdhSolution (P : PairingGroupFamily) {desc : P.G₀.Desc} {d : ℕ}
    (srs : KzgSingleSrs P desc d) (out : KzgSdhOutput P desc) : Bool :=
  decide (srs.g1Tau - out.point • P.G₁.generator desc ≠ 0 ∧
    P.pair desc out.witness (srs.g1Tau - out.point • P.G₁.generator desc) = P.GT.generator desc)

/-- Winning predicate for single-point KZG evaluation binding: two accepting openings of distinct
values `(val₁ ≠ val₂)` for the same `(comm, point)`. -/
@[expose] def isEvalEquivocation (P : PairingGroupFamily) {desc : P.G₀.Desc} {d : ℕ}
    (srs : KzgSingleSrs P desc d) (b : KzgBindOutput P desc) : Bool :=
  decide (b.val₁ ≠ b.val₂) &&
    kzgVerifySingle srs.toKZGSRS b.comm b.point b.val₁ b.proof₁ &&
    kzgVerifySingle srs.toKZGSRS b.comm b.point b.val₂ b.proof₂

/-- The single-point asymmetric `t`-SDH (`d(n)`-SDH) security experiment over `PairingGroupFamily`
`P`: the adversary receives `([τ ^ i]₀)_{i ≤ d n}` and `[τ]₁` (`KzgSingleSrs.setup`) and wins
when `(point, witness)` satisfies `[τ]₁ - point • g₁ ≠ 0` and
`e(witness, [τ]₁ - point • g₁) = g_T`. -/
@[expose] noncomputable def kzgSdhGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (d : ℕ → ℕ) (adversary : KzgSdhAdversary P d) (n : ℕ) : Game := do
  let desc ← setup n
  let τ ← PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  let srs := KzgSingleSrs.setup P desc (d n) τ
  let out ← ProbComp.eval (adversary n desc srs)
  return isSdhSolution P srs out

/-- The concrete single-point KZG evaluation-binding experiment. -/
@[expose] noncomputable def kzgEvalBindingGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (d : ℕ → ℕ) (adversary : KzgBindAdversary P d) (n : ℕ) :
    Game := do
  let desc ← setup n
  let τ ← PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  let srs := KzgSingleSrs.setup P desc (d n) τ
  let out ← ProbComp.eval (adversary n desc srs)
  return isEvalEquivocation P srs out

end Games

end Protocols.KZG

/-- The asymmetric Type-III `t`-SDH (`d(n)`-SDH) assumption for pairing group family `P`,
arbitrary setup law `setup : ℕ → PMF P.G₀.Desc`, and degree schedule `d : ℕ → ℕ`: every uniform
strict-PPT adversary (`KzgSdhAdversary.IsPPT`) given `(g₀, ..., τ ^ (d n) • g₀)` in `G₀` and
`[τ]₁` in `G₁` succeeds with negligible probability in `Protocols.KZG.kzgSdhGame P setup d`. This
formulation is novel to this library.

**Relation to standard assumptions & plausibility:** [KateZaveruchaGoldberg2010] states symmetric
`t`-SDH over a single source group with efficient setup, where an adversary outputs
`(c, g₀^{1/(τ+c)})`. When `G₀ = G₁` with efficient parameter generation, exposing `[τ]₁` coincides
with the symmetric tuple up to the negated challenge `-point` checked via
`e(witness, [τ]₁ - point • g₁) = g_T`. For asymmetric Type-III pairing families, exposing only
`[τ]₁` in `G₁` avoids bilateral higher `G₁` powers `g1Pow` while matching single-point KZG
setups and remaining plausible in the generic bilinear group model. -/
@[expose] def PairingGroupFamily.AsymmetricTSDH (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (d : ℕ → ℕ) : Prop :=
  Game.Indistinguishable (Protocols.KZG.kzgSdhGame P setup d) (fun _ _ => PMF.pure false)
    Protocols.KZG.KzgSdhAdversary.IsPPT

namespace Protocols.KZG

open Cslib.Crypto Cslib.Probability Polynomial
open Turing Turing.MultiTapeTM
open scoped NNReal ENNReal

section Reduction

/-- Typed `t`-SDH extraction transform on a single KZG equivocation candidate. -/
@[expose] def kzgExtractSdh {P : PairingGroupFamily} {desc : P.G₀.Desc}
    (b : KzgBindOutput P desc) : KzgSdhOutput P desc where
  point := b.point
  witness := if b.val₁ = b.val₂ then 0 else kzgExtractTrapdoor b.val₁ b.proof₁ b.val₂ b.proof₂

/-- Concrete KZG-to-SDH adversary reduction computing `kzgExtractSdh` from `A`'s output. -/
@[expose] def kzgBindToSdhAdversary {P : PairingGroupFamily} {d : ℕ → ℕ}
    (adversary : KzgBindAdversary P d) : KzgSdhAdversary P d :=
  fun n desc srs => kzgExtractSdh <$> adversary n desc srs

/-- Word-level `extractNat` and `PrimeOrderGroupFamily.wordSub` implementation of
`kzgExtractSdh`. -/
private def kzgExtractSdhWord (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (w : KzgBindWord) : KzgSdhWord where
  point := w.point
  witness :=
    if w.val₁ = w.val₂ then
      P.G₀.smul (desc, 0, P.G₀.encode desc (P.G₀.generator desc))
    else
      P.G₀.smul (desc,
        PrimeOrderGroupFamily.extractNat (P.G₀.order desc) w.val₂ 1 w.val₁ 0,
        P.G₀.wordSub desc w.proof₁ w.proof₂)

private theorem kzgExtractSdhWord_eq_toKzgSdhWord (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (b : KzgBindOutput P desc) :
    kzgExtractSdhWord P desc (toKzgBindWord desc b) = toKzgSdhWord desc (kzgExtractSdh b) := by
  have hv_iff : b.val₁.val = b.val₂.val ↔ b.val₁ = b.val₂ := (ZMod.val_injective _).eq_iff
  simp only [kzgExtractSdhWord, toKzgSdhWord, toKzgBindWord, kzgExtractSdh, hv_iff]
  by_cases heq : b.val₁ = b.val₂
  · simp only [heq, ↓reduceIte, P.G₀.smul_encode, Nat.cast_zero, zero_smul]
  · simp only [heq, ↓reduceIte, P.G₀.wordSub_encode, P.G₀.smul_encode, kzgExtractTrapdoor]
    have h1 : (1 : ZMod (P.G₀.order desc)).val = 1 := by
      have : Fact (1 < P.G₀.order desc) := ⟨(P.G₀.prime_order desc).one_lt⟩
      exact ZMod.val_one _
    have h0 : (0 : ZMod (P.G₀.order desc)).val = 0 := ZMod.val_zero
    have hinv : (PrimeOrderGroupFamily.extractNat (P.G₀.order desc) b.val₂.val 1 b.val₁.val 0 :
        ZMod (P.G₀.order desc)) = (b.val₂ - b.val₁)⁻¹ := by
      rw [← h1, ← h0, PrimeOrderGroupFamily.extractNat_zmod_val (Ne.symm heq)]
      ring
    rw [hinv]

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
          P.G₀.wordSub p.1.groupParameters p.2.proof₁ p.2.proof₂))
      (encProd (encKzgSrsInput P d) encKzgBindWord) encBits := by polytime
  have hwit : ComputableInPolyTime
      (fun p : KzgSrsInput P d × KzgBindWord =>
        (kzgExtractSdhWord P p.1.groupParameters p.2).witness)
      (encProd (encKzgSrsInput P d) encKzgBindWord) encBits :=
    (ComputableInPolyTime.ite (ComputableInPolyTime.decide_eq' hw1 hw2) hzero hext).of_enc_eq
      fun p => by simp only [kzgExtractSdhWord, decide_eq_true_eq]
  exact encKzgSdhWord_mk_polyTime hpt hwit

/-- Strict-PPT preservation for `kzgBindToSdhAdversary`: mapping any uniform strict-PPT
KZG evaluation-binding adversary produces a uniform strict-PPT asymmetric `t`-SDH adversary. -/
theorem isPPT_kzgBindToSdhAdversary {P : PairingGroupFamily} {d : ℕ → ℕ}
    {adversary : KzgBindAdversary P d} (hA : adversary.IsPPT) :
    (kzgBindToSdhAdversary adversary).IsPPT := by
  have hMap := hA.map_with (f := fun x w => kzgExtractSdhWord P x.groupParameters w)
    (computableInPolyTime_kzgExtractSdhWord P d)
  refine hMap.congr fun x => ?_
  simp only [kzgBindToSdhAdversary, ProbComp.eval_map, PMF.map_comp]
  congr 1; funext b
  exact kzgExtractSdhWord_eq_toKzgSdhWord P x.groupParameters b

private theorem isSdhSolution_extract_of_equivocation {P : PairingGroupFamily}
    {desc : P.G₀.Desc} {d : ℕ} {τ : ZMod (P.G₀.order desc)} (b : KzgBindOutput P desc)
    (heq : isEvalEquivocation P (KzgSingleSrs.setup P desc d τ) b = true) :
    isSdhSolution P (KzgSingleSrs.setup P desc d τ) (kzgExtractSdh b) = true := by
  simp only [isEvalEquivocation, Bool.and_eq_true, decide_eq_true_eq,
    kzgVerifySingle_toKZGSRS_setup] at heq
  rcases heq with ⟨⟨hne, hv₁⟩, hv₂⟩
  obtain ⟨hτ, _, hpair⟩ := extractTrapdoor_of_equivocation τ b.comm b.point b.val₁ b.proof₁
    b.val₂ b.proof₂ hne hv₁ hv₂
  have hnz : (KzgSingleSrs.setup P desc d τ).g1Tau - b.point • P.G₁.generator desc ≠ 0 := by
    simp only [KzgSingleSrs.setup, ← sub_smul]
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
  have h1 : (∑' b, (ProbComp.eval (adversary n desc (KzgSingleSrs.setup P desc (d n) τ))) b *
      @ite ℝ≥0∞ (true = isEvalEquivocation P (KzgSingleSrs.setup P desc (d n) τ) b)
        (Classical.propDecidable _) 1 0) ≤
      ∑' b, (ProbComp.eval (adversary n desc (KzgSingleSrs.setup P desc (d n) τ))) b *
        if true = isSdhSolution P (KzgSingleSrs.setup P desc (d n) τ) (kzgExtractSdh b)
          then 1 else 0 := by
    gcongr with b
    rcases hb : isEvalEquivocation P (KzgSingleSrs.setup P desc (d n) τ) b with _ | _
    · simp
    · simp [isSdhSolution_extract_of_equivocation b hb]
  refine h1.trans_eq ?_
  calc (∑' b, (ProbComp.eval (adversary n desc (KzgSingleSrs.setup P desc (d n) τ))) b *
        if true = isSdhSolution P (KzgSingleSrs.setup P desc (d n) τ) (kzgExtractSdh b)
          then 1 else 0)
      = ∑' b, ∑' s, (if s = kzgExtractSdh b then
            (ProbComp.eval (adversary n desc (KzgSingleSrs.setup P desc (d n) τ))) b else 0) *
          if true = isSdhSolution P (KzgSingleSrs.setup P desc (d n) τ) s then 1 else 0 := by
        refine tsum_congr fun b => ?_
        simp only [tsum_ite_eq, ite_mul, zero_mul]
    _ = _ := by
        rw [tsum_comm]
        exact tsum_congr fun s => by
          rw [ENNReal.tsum_mul_right]
          congr 1
          by_cases hs : isSdhSolution P (KzgSingleSrs.setup P desc (d n) τ) s = true <;> simp [hs]

/-- Conditional concrete step reducing single-point KZG evaluation binding under `WithinB` to
`kzgSdhGame` under caller-supplied `WithinS` and reduction preservation `hMap` (`#4088`, `#5285`,
`#5293`). This helper does not prove finite-control budget bounds for `kzgBindToSdhAdversary`. -/
theorem kzgEvalBinding_succWithin_of_reduction_le (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (d : ℕ → ℕ) {ResB ResS : Type*}
    (WithinB : ℕ → ResB → KzgBindAdversary P d → Prop)
    (WithinS : ℕ → ResS → KzgSdhAdversary P d → Prop)
    (lift : ℕ → ResB → ResS)
    (hMap : ∀ {n r A}, WithinB n r A → WithinS n (lift n r) (kzgBindToSdhAdversary A))
    {εSdh : ℕ → ResS → ℝ≥0}
    (hSdh : Game.SuccWithin (kzgSdhGame P setup d) WithinS εSdh) :
    Game.SuccWithin (kzgEvalBindingGame P setup d) WithinB (fun n r => εSdh n (lift n r)) :=
  fun n r adversary hA =>
    (succProbability_kzgEvalBindingGame_le P setup d adversary n).trans
      (hSdh n (lift n r) (kzgBindToSdhAdversary adversary) (hMap hA))

/-- Step reducing uniform strict-PPT KZG single-point evaluation binding to the novel asymmetric
Type-III assumption `PairingGroupFamily.AsymmetricTSDH`. -/
theorem kzgEvalBinding_indistinguishable_of_asymmetricTSDH (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (d : ℕ → ℕ)
    (hSdh : P.AsymmetricTSDH setup d) :
    Game.Indistinguishable (kzgEvalBindingGame P setup d) (fun _ _ => PMF.pure false)
      KzgBindAdversary.IsPPT := by
  intro adversary hA
  exact negligible_of_le (hSdh (kzgBindToSdhAdversary adversary)
    (isPPT_kzgBindToSdhAdversary hA)) fun n => by
    simpa only [Game.advantage_pure_false] using
      succProbability_kzgEvalBindingGame_le P setup d adversary n

end Reduction

section NonVacuity

/-- Constant-output poly-time attacker breaking single-point KZG evaluation binding whenever
`τ = 0` (`comm = 0`, `z = 1`, `(0, 0)` and `(1, g₀)`). -/
@[expose] def kzgZeroTauAttacker (P : PairingGroupFamily) (d : ℕ → ℕ) : KzgBindAdversary P d :=
  fun _ desc _ => pure ⟨0, 1, 0, 0, 1, P.G₀.generator desc⟩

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
        (encKzgSrsInput P d) encBits := by polytime
    exact hs.of_enc_eq fun x => by
      simp only [P.G₀.smul_encode, Nat.cast_zero, zero_smul]
  have h1 : ComputableInPolyTime (fun _ : KzgSrsInput P d => (1 : ℕ))
      (encKzgSrsInput P d) encNat := ComputableInPolyTime.const 1
  have hz : ComputableInPolyTime (fun _ : KzgSrsInput P d => (0 : ℕ))
      (encKzgSrsInput P d) encNat := ComputableInPolyTime.const 0
  have hp : ComputableInPolyTime
      (fun x : KzgSrsInput P d => P.G₀.encode x.groupParameters (P.G₀.generator x.groupParameters))
      (encKzgSrsInput P d) encBits := by fun_prop
  have h1val : ComputableInPolyTime
      (fun x : KzgSrsInput P d => (1 : ZMod (P.G₀.order x.groupParameters)).val)
      (encKzgSrsInput P d) encNat := by
    refine h1.of_enc_eq fun x => ?_
    have : Fact (1 < P.G₀.order x.groupParameters) := ⟨(P.G₀.prime_order _).one_lt⟩
    exact congrArg encNat (ZMod.val_one (P.G₀.order x.groupParameters))
  refine (encKzgBindWord_mk_polyTime h0 h1val hz h0 h1val hp).of_enc_eq fun x => ?_
  have : NeZero (P.G₀.order x.groupParameters) := ⟨(P.G₀.prime_order _).ne_zero⟩
  simp only [toKzgBindWord, ZMod.val_zero]

/-- `kzgZeroTauAttacker` runs in uniform strict polynomial time. -/
theorem isPPT_kzgZeroTauAttacker (P : PairingGroupFamily) (d : ℕ → ℕ) :
    (kzgZeroTauAttacker P d).IsPPT := by
  refine (computableInPolyTime_kzgZeroTauAttacker P d).isPPTOn.congr fun x => ?_
  dsimp only [kzgZeroTauAttacker]
  simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]

private theorem isEvalEquivocation_zeroTau (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ) :
    isEvalEquivocation P (KzgSingleSrs.setup P desc d 0)
      ⟨0, 1, 0, 0, 1, P.G₀.generator desc⟩ = true := by
  have : NeZero (P.G₀.order desc) := ⟨(P.G₀.prime_order desc).ne_zero⟩
  have : Nontrivial (ZMod (P.G₀.order desc)) :=
    ZMod.nontrivial_iff.mpr (P.G₀.prime_order desc).ne_one
  simp only [isEvalEquivocation, Bool.and_eq_true, decide_eq_true_eq,
    kzgVerifySingle_toKZGSRS_setup, kzgVerifySingle_eq_true_iff, KZGSRS.setup,
    zero_smul, zero_sub, sub_zero, map_zero, LinearMap.zero_apply, one_smul,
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
    simp only [kzgEvalBindingGame, kzgZeroTauAttacker, Bind.bind, PMF.bind_apply,
      ProbComp.eval_pure, show (pure : Bool → PMF Bool) = PMF.pure from rfl, PMF.pure_apply,
      PMF.uniformOfFintype_apply, ZMod.card, ite_mul, one_mul, zero_mul, tsum_ite_eq]
    refine le_trans ?_ (le_tsum _ (0 : ZMod (P.G₀.order desc)))
    convert le_rfl
    simp only [isEvalEquivocation_zeroTau, ↓reduceIte, mul_one]
  rw [Game.succProbability, one_div]
  have hnn := ENNReal.toNNReal_mono
    (PMF.coe_le_one _ true |>.trans_lt ENNReal.one_lt_top |>.ne) hge
  simpa only [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] using hnn

/-- **Asymptotic non-vacuity refutation:** KZG evaluation binding fails for every fixed group
parameter `desc`. -/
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

/-- **Non-vacuity refutation for `PairingGroupFamily.AsymmetricTSDH`:** asymmetric `t`-SDH fails
on every fixed group parameter `desc`. -/
theorem not_asymmetricTSDH_const_group (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ → ℕ) :
    ¬ P.AsymmetricTSDH (fun _ => PMF.pure desc) d := by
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

end NonVacuity

end Protocols.KZG

end Cslib.Crypto
