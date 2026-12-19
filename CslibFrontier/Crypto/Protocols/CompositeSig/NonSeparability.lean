/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.CompositeSig.Combiner
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Composite Signature Non-Separability (Anti-Stripping) and Missing-Prefix Counterexample

Formalizes the non-separability (anti-stripping) properties of LAMPS Composite ML-DSA
([RFC 10073](https://www.rfc-editor.org/rfc/rfc10073), Sections 2.2, 9.2.3, and 9.4) together with
a minimal defensive counterexample proving that omitting the RFC 10073 domain prefix completely
breaks non-separability even when both component schemes are secure:

* **Prefix-guarded anti-stripping (`WeakNonSeparableLeft`, `WeakNonSeparableRight`):** given
  adaptive access to the composite signing oracle under any tag `tag` prefixed by the 32-byte
  RFC 10073 domain prefix `"CompositeAlgorithmSignatures2025"` (`isCompositePrefixedBits tag =
  true`, in particular `domainTagBits alg ctx`), no oracle-PPT adversary can produce a valid
  standalone component signature on any non-composite-prefixed message
  (`weakNonSeparableLeft_of_eufCma`, `weakNonSeparableRight_of_eufCma`,
  `weakNonSeparableLeft_of_rfc10073`, `weakNonSeparableRight_of_rfc10073`). The reduction has tight
  loss factor `1` and requires only component `EUFCMA`.
* **Cross-algorithm / cross-context anti-stripping (`CrossAlgNonSeparableLeft`,
  `CrossAlgNonSeparableRight`):** given composite signing queries under `(alg₁, ctx₁)`, no
  oracle-PPT adversary can produce a valid component signature under a distinct
  `(alg₂, ctx₂) ≠ (alg₁, ctx₁)` (`crossAlgNonSeparableLeft_of_eufCma`,
  `crossAlgNonSeparableRight_of_eufCma`), via `domainTagBits_append_inj`.
* **Fresh-message component extraction (`FreshNonSeparableLeft`, `FreshNonSeparableRight`):**
  even on composite-framed messages `framedRep tag H hk mStar`, no oracle-PPT adversary can extract
  a valid component signature for a fresh `mStar ∉ queried` under component `EUFCMA` and
  `CollisionResistant H` (`freshNonSeparableLeft_of_eufCma_crhf`,
  `freshNonSeparableRight_of_eufCma_crhf`).
* **Defensive missing-domain-prefix stripping counterexample (`not_weakNonSeparableLeft_unprefixed`,
  `not_weakNonSeparableRight_unprefixed`):** when the composite domain prefix is omitted
  (`unprefixedCompositeScheme`), the 1-query oracle-PPT strippers `prefixOmissionLeftStripper` and
  `prefixOmissionRightStripper` extract valid standalone component signatures on unprefixed
  messages with exact probability `1`, regardless of whether `S₁` and `S₂` are `EUFCMA` or `SUFCMA`.

## Main definitions

* `Cslib.Crypto.CompositeSig.isCompositePrefixedBits`: bit-level check for the RFC 10073 32-byte
  ASCII prefix `"CompositeAlgorithmSignatures2025"`.
* `Cslib.Crypto.CompositeSig.stripLeftGame`, `stripRightGame`, `WeakNonSeparableLeft`,
  `WeakNonSeparableRight`: standalone anti-stripping games and security predicates.
* `Cslib.Crypto.CompositeSig.crossAlgStripLeftGame`, `crossAlgStripRightGame`,
  `CrossAlgNonSeparableLeft`, `CrossAlgNonSeparableRight`: cross-algorithm/cross-context
  anti-stripping games.
* `Cslib.Crypto.CompositeSig.freshStripLeftGame`, `freshStripRightGame`, `FreshNonSeparableLeft`,
  `FreshNonSeparableRight`: fresh-message component extraction games.
* `Cslib.Crypto.CompositeSig.unprefixedCompositeScheme`, `prefixOmissionLeftStripper`,
  `prefixOmissionRightStripper`: defensive missing-prefix model and 1-query strippers.

## Main results

* `Cslib.Crypto.CompositeSig.weakNonSeparableLeft_of_eufCma`,
  `Cslib.Crypto.CompositeSig.weakNonSeparableRight_of_eufCma`: anti-stripping from domain prefix
  and component `EUFCMA`.
* `Cslib.Crypto.CompositeSig.crossAlgNonSeparableLeft_of_eufCma`,
  `Cslib.Crypto.CompositeSig.crossAlgNonSeparableRight_of_eufCma`: cross-algorithm/cross-context
  non-separability from `domainTagBits_append_inj` and component `EUFCMA`.
* `Cslib.Crypto.CompositeSig.freshNonSeparableLeft_of_eufCma_crhf`,
  `Cslib.Crypto.CompositeSig.freshNonSeparableRight_of_eufCma_crhf`: fresh-message component
  unforgeability under component `EUFCMA` + `CollisionResistant H`.
* `Cslib.Crypto.CompositeSig.succProbability_stripLeftGame_unprefixed_eq_one`,
  `Cslib.Crypto.CompositeSig.not_weakNonSeparableLeft_unprefixed`,
  `Cslib.Crypto.CompositeSig.succProbability_stripRightGame_unprefixed_eq_one`,
  `Cslib.Crypto.CompositeSig.not_weakNonSeparableRight_unprefixed`: missing-domain-prefix
  stripping counterexamples.

## References

* M. Ounsworth, J. Gray, M. Pala, J. Klaußner, S. Fluhrer,
  *Composite Module-Lattice-Based Digital Signature Algorithm (ML-DSA) for Use in X.509 Public Key
  Infrastructure*, [RFC 10073](https://www.rfc-editor.org/rfc/rfc10073), November 2026,
  Sections 2.2, 9.2.3, and 9.4.
* N. Bindel, U. Herath, M. McKague, D. Stebila, *Transitioning to a Quantum-Resistant Public Key
  Infrastructure*, PQCrypto 2017 (non-separability definitions for hybrid signatures).
-/

@[expose] public section

namespace Cslib.Crypto.CompositeSig

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### RFC 10073 composite prefix predicate -/

/-- Check whether a bit string begins with the RFC 10073 32-byte ASCII domain prefix
`"CompositeAlgorithmSignatures2025"` encoded in big-endian bit order. -/
def isCompositePrefixedBits (msg : List Bool) : Bool :=
  (bytesToBitsBE compositePrefix).isPrefixOf msg

/-- Appending any suffix to a composite-prefixed bit string preserves `isCompositePrefixedBits`. -/
@[simp, scoped grind =] theorem isCompositePrefixedBits_append_of_eq_true {pre rest : List Bool}
    (h : isCompositePrefixedBits pre = true) :
    isCompositePrefixedBits (pre ++ rest) = true := by
  unfold isCompositePrefixedBits at h ⊢
  rw [List.isPrefixOf_iff_prefix] at h ⊢
  exact h.trans (List.prefix_append pre rest)

/-- Every RFC 10073 `domainTagBits alg ctx ++ rest` starts with the composite prefix. -/
@[scoped grind =] theorem isCompositePrefixedBits_domainTagBits_append
    (alg : Algorithm) (ctx : List Byte) (rest : List Bool) :
    isCompositePrefixedBits (domainTagBits alg ctx ++ rest) = true := by
  unfold isCompositePrefixedBits domainTagBits
  rw [List.isPrefixOf_iff_prefix]
  simp only [bytesToBitsBE_append, List.append_assoc]
  exact List.prefix_append _ _

/-- Every RFC 10073 `domainTagBits alg ctx` starts with the composite prefix. -/
@[simp, scoped grind =] theorem isCompositePrefixedBits_domainTagBits
    (alg : Algorithm) (ctx : List Byte) :
    isCompositePrefixedBits (domainTagBits alg ctx) = true := by
  simpa using isCompositePrefixedBits_domainTagBits_append alg ctx []

/-- The empty bit string is not composite-prefixed (because `compositePrefix` has 32 bytes). -/
@[simp, scoped grind =] theorem isCompositePrefixedBits_nil :
    isCompositePrefixedBits [] = false := by
  decide

/-! ### Non-separability games -/

section Games

variable (S₁ S₂ : WordSignatureScheme) (H : List Bool → List Bool → List Bool) (tag : List Bool)

/-- **Left-component standalone stripping game** (RFC 10073, Section 9.2.3): the adversary receives
the composite public key and adaptive composite signing oracle access, and wins by outputting a
non-composite-prefixed message `mStar` with a valid standalone `S₁` signature `σ₁`. -/
noncomputable def stripLeftGame
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) : ProbComp Bool := do
  let (pk, sk) ← (compositeScheme S₁ S₂ H tag hH).keyGen n
  let ((mStar, σ₁), _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      ((compositeScheme S₁ S₂ H tag hH).signingOracle sk))
    (adversary n pk)).run []
  let pkRec := compositePKDecoder.decode pk
  return !isCompositePrefixedBits mStar && S₁.verify pkRec.pqPK mStar σ₁

/-- **Right-component standalone stripping game** (RFC 10073, Section 9.2.3): symmetric to
`stripLeftGame` targeting standalone `S₂` verification. -/
noncomputable def stripRightGame
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) : ProbComp Bool := do
  let (pk, sk) ← (compositeScheme S₁ S₂ H tag hH).keyGen n
  let ((mStar, σ₂), _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      ((compositeScheme S₁ S₂ H tag hH).signingOracle sk))
    (adversary n pk)).run []
  let pkRec := compositePKDecoder.decode pk
  return !isCompositePrefixedBits mStar && S₂.verify pkRec.tradPK mStar σ₂

/-- Weak non-separability (anti-stripping) for the left (`S₁`) component against all uniform strict
oracle-PPT adversaries. -/
def WeakNonSeparableLeft
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (stripLeftGame S₁ S₂ H tag hH adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- Weak non-separability (anti-stripping) for the right (`S₂`) component against all uniform
strict oracle-PPT adversaries. -/
def WeakNonSeparableRight
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (stripRightGame S₁ S₂ H tag hH adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- **Cross-algorithm / cross-context left stripping game** (RFC 10073, Section 9.4): the signing
oracle signs under `(alg₁, ctx₁)`, and the adversary wins by outputting a digest `dStar` and
component signature `σ₁` valid for `S₁` under a target `(alg₂, ctx₂)`. -/
noncomputable def crossAlgStripLeftGame (alg₁ alg₂ : Algorithm) (ctx₁ ctx₂ : List Byte)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) : ProbComp Bool := do
  let (pk, sk) ← (compositeScheme S₁ S₂ H (domainTagBits alg₁ ctx₁) hH).keyGen n
  let ((dStar, σ₁), _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      ((compositeScheme S₁ S₂ H (domainTagBits alg₁ ctx₁) hH).signingOracle sk))
    (adversary n pk)).run []
  let pkRec := compositePKDecoder.decode pk
  return S₁.verify pkRec.pqPK (domainTagBits alg₂ ctx₂ ++ dStar) σ₁

/-- **Cross-algorithm / cross-context right stripping game** (RFC 10073, Section 9.4): symmetric
to `crossAlgStripLeftGame` for `S₂`. -/
noncomputable def crossAlgStripRightGame (alg₁ alg₂ : Algorithm) (ctx₁ ctx₂ : List Byte)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) : ProbComp Bool := do
  let (pk, sk) ← (compositeScheme S₁ S₂ H (domainTagBits alg₁ ctx₁) hH).keyGen n
  let ((dStar, σ₂), _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      ((compositeScheme S₁ S₂ H (domainTagBits alg₁ ctx₁) hH).signingOracle sk))
    (adversary n pk)).run []
  let pkRec := compositePKDecoder.decode pk
  return S₂.verify pkRec.tradPK (domainTagBits alg₂ ctx₂ ++ dStar) σ₂

/-- Cross-algorithm / cross-context non-separability for the left (`S₁`) component. -/
def CrossAlgNonSeparableLeft (alg₁ alg₂ : Algorithm) (ctx₁ ctx₂ : List Byte)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) : Prop :=
  Game.Indistinguishable
    (fun adversary n =>
      ProbComp.eval (crossAlgStripLeftGame S₁ S₂ H alg₁ alg₂ ctx₁ ctx₂ hH adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- Cross-algorithm / cross-context non-separability for the right (`S₂`) component. -/
def CrossAlgNonSeparableRight (alg₁ alg₂ : Algorithm) (ctx₁ ctx₂ : List Byte)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) : Prop :=
  Game.Indistinguishable
    (fun adversary n =>
      ProbComp.eval (crossAlgStripRightGame S₁ S₂ H alg₁ alg₂ ctx₁ ctx₂ hH adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- **Fresh-message left component extraction game:** given adaptive composite signing oracle
access, the adversary wins by outputting a fresh message `mStar ∉ queried` together with a valid
`S₁` signature on `framedRep tag H hk mStar` (without needing a valid `S₂` signature). -/
noncomputable def freshStripLeftGame
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) : ProbComp Bool := do
  let (pk, sk) ← (compositeScheme S₁ S₂ H tag hH).keyGen n
  let ((mStar, σ₁), queried) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      ((compositeScheme S₁ S₂ H tag hH).signingOracle sk))
    (adversary n pk)).run []
  let pkRec := compositePKDecoder.decode pk
  return !queried.contains mStar &&
    S₁.verify pkRec.pqPK (framedRep tag H pkRec.hashKey mStar) σ₁

/-- **Fresh-message right component extraction game:** symmetric to `freshStripLeftGame` for
`S₂`. -/
noncomputable def freshStripRightGame
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) : ProbComp Bool := do
  let (pk, sk) ← (compositeScheme S₁ S₂ H tag hH).keyGen n
  let ((mStar, σ₂), queried) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      ((compositeScheme S₁ S₂ H tag hH).signingOracle sk))
    (adversary n pk)).run []
  let pkRec := compositePKDecoder.decode pk
  return !queried.contains mStar &&
    S₂.verify pkRec.tradPK (framedRep tag H pkRec.hashKey mStar) σ₂

/-- Fresh-message component non-separability for `S₁`. -/
def FreshNonSeparableLeft
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (freshStripLeftGame S₁ S₂ H tag hH adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- Fresh-message component non-separability for `S₂`. -/
def FreshNonSeparableRight
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (freshStripRightGame S₁ S₂ H tag hH adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

end Games

/-! ### Explicit oracle-PPT reductions for non-separability -/

section Reductions

variable (S₁ S₂ : WordSignatureScheme) (H : List Bool → List Bool → List Bool) (tag : List Bool)

/-- **Left anti-stripping reduction to `S₁.EUFCMA`:** simulates `S₂` locally via
`runLeftSim` and forwards the stripper's raw `(mStar, σ₁)` output directly as an `S₁`
forgery. -/
noncomputable def stripToLeftForger (S₂ : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (tag : List Bool) (bound : ℕ → ℕ → ℕ)
    (adversary : Forger) : Forger :=
  fun n pk₁ => do
    let (pk₂, sk₂) ← ProbOracleComp.sample (S₂.keyGen n)
    let hk ← ProbOracleComp.sample (BitString.sampleList n)
    let (out, _) ←
      runLeftSim S₂ H tag sk₂ hk n bound (adversary n (encCompositePK ⟨pk₁, pk₂, hk⟩))
    return out

/-- **Right anti-stripping reduction to `S₂.EUFCMA`:** symmetric to `stripToLeftForger`. -/
noncomputable def stripToRightForger (S₁ : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (tag : List Bool) (bound : ℕ → ℕ → ℕ)
    (adversary : Forger) : Forger :=
  fun n pk₂ => do
    let (pk₁, sk₁) ← ProbOracleComp.sample (S₁.keyGen n)
    let hk ← ProbOracleComp.sample (BitString.sampleList n)
    let (out, _) ←
      runRightSim S₁ H tag sk₁ hk n bound (adversary n (encCompositePK ⟨pk₁, pk₂, hk⟩))
    return out

/-- **Cross-algorithm left anti-stripping reduction:** simulates `S₂` under `tag₁` and prepends
`tag₂` to the adversary's output digest `dStar`. -/
noncomputable def crossAlgStripToLeftForger (S₂ : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (tag₁ tag₂ : List Bool) (bound : ℕ → ℕ → ℕ)
    (adversary : Forger) : Forger :=
  fun n pk₁ => do
    let (dStar, σ₁) ← stripToLeftForger S₂ H tag₁ bound adversary n pk₁
    return (tag₂ ++ dStar, σ₁)

/-- **Cross-algorithm right anti-stripping reduction:** symmetric to `crossAlgStripToLeftForger`. -/
noncomputable def crossAlgStripToRightForger (S₁ : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (tag₁ tag₂ : List Bool) (bound : ℕ → ℕ → ℕ)
    (adversary : Forger) : Forger :=
  fun n pk₂ => do
    let (dStar, σ₂) ← stripToRightForger S₁ H tag₁ bound adversary n pk₂
    return (tag₂ ++ dStar, σ₂)

/-- **Fresh-message left extraction reduction:** simulates `S₂` locally and wraps the adversary's
output message `mStar` with `framedRep tag H hk`. -/
noncomputable def freshStripToLeftForger (S₂ : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (tag : List Bool) (bound : ℕ → ℕ → ℕ)
    (adversary : Forger) : Forger :=
  fun n pk₁ => do
    let (pk₂, sk₂) ← ProbOracleComp.sample (S₂.keyGen n)
    let hk ← ProbOracleComp.sample (BitString.sampleList n)
    let ((mStar, σ₁), _) ←
      runLeftSim S₂ H tag sk₂ hk n bound (adversary n (encCompositePK ⟨pk₁, pk₂, hk⟩))
    return (framedRep tag H hk mStar, σ₁)

/-- **Fresh-message right extraction reduction:** symmetric to `freshStripToLeftForger`. -/
noncomputable def freshStripToRightForger (S₁ : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (tag : List Bool) (bound : ℕ → ℕ → ℕ)
    (adversary : Forger) : Forger :=
  fun n pk₂ => do
    let (pk₁, sk₁) ← ProbOracleComp.sample (S₁.keyGen n)
    let hk ← ProbOracleComp.sample (BitString.sampleList n)
    let ((mStar, σ₂), _) ←
      runRightSim S₁ H tag sk₁ hk n bound (adversary n (encCompositePK ⟨pk₁, pk₂, hk⟩))
    return (framedRep tag H hk mStar, σ₂)

/-- `stripToLeftForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_stripToLeftForger
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encProd encBits encBits) (stripToLeftForger S₂ H tag bound adversary) := by
  have _ := S₂.keyGen_ppt
  have _ := isOraclePPTOn_runLeftSim S₂ H tag hH hbound hadversary
  realize_ppt [stripToLeftForger]

/-- `stripToRightForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_stripToRightForger
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encProd encBits encBits) (stripToRightForger S₁ H tag bound adversary) := by
  have _ := S₁.keyGen_ppt
  have _ := isOraclePPTOn_runRightSim S₁ H tag hH hbound hadversary
  realize_ppt [stripToRightForger]

/-- `crossAlgStripToLeftForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_crossAlgStripToLeftForger
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {tag₁ tag₂ : List Bool} {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encProd encBits encBits)
      (crossAlgStripToLeftForger S₂ H tag₁ tag₂ bound adversary) := by
  have _ := isOraclePPT_stripToLeftForger S₂ H tag₁ hH hbound hadversary
  realize_ppt [crossAlgStripToLeftForger]

/-- `crossAlgStripToRightForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_crossAlgStripToRightForger
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {tag₁ tag₂ : List Bool} {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encProd encBits encBits)
      (crossAlgStripToRightForger S₁ H tag₁ tag₂ bound adversary) := by
  have _ := isOraclePPT_stripToRightForger S₁ H tag₁ hH hbound hadversary
  realize_ppt [crossAlgStripToRightForger]

/-- `freshStripToLeftForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_freshStripToLeftForger
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encProd encBits encBits) (freshStripToLeftForger S₂ H tag bound adversary) := by
  have _ := S₂.keyGen_ppt
  have _ := isOraclePPTOn_runLeftSim S₂ H tag hH hbound hadversary
  realize_ppt [freshStripToLeftForger, framedRep]

/-- `freshStripToRightForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_freshStripToRightForger
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encProd encBits encBits) (freshStripToRightForger S₁ H tag bound adversary) := by
  have _ := S₁.keyGen_ppt
  have _ := isOraclePPTOn_runRightSim S₁ H tag hH hbound hadversary
  realize_ppt [freshStripToRightForger, framedRep]

/-! ### Positive non-separability bounds and asymptotic theorems -/

/-- **Concrete left anti-stripping reduction:** whenever `tag` carries the RFC 10073 composite
prefix, winning `stripLeftGame` is tightly bounded (loss `1`) by `stripToLeftForger` winning
`S₁.eufCmaGame`. -/
theorem succProbability_stripLeftGame_le
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (htag : isCompositePrefixedBits tag = true)
    {bound : ℕ → ℕ → ℕ} (adversary : Forger) (n : ℕ)
    (hbound : ∀ keys ∈ (ProbComp.eval (S₁.keyGen n)).support,
      ∀ msg sig, sig ∈ (ProbComp.eval (S₁.sign keys.2 msg)).support →
        sig.length ≤ bound n msg.length) :
    Game.succProbability (ProbComp.eval (stripLeftGame S₁ S₂ H tag hH adversary n)) ≤
      Game.succProbability (ProbComp.eval
        (S₁.eufCmaGame (stripToLeftForger S₂ H tag bound adversary) n)) := by
  have hgame : ProbComp.eval (stripLeftGame S₁ S₂ H tag hH adversary n) =
      (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
        (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
          (BitString.uniformList n).bind fun hk =>
            (ProbComp.eval ((OracleComp.interpret
              (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
                ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨k₁.2, k₂.2, hk⟩)))
              (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))).run [])).bind
                fun ⟨⟨mStar, σ₁⟩, _⟩ =>
                  PMF.pure (!isCompositePrefixedBits mStar && S₁.verify k₁.1 mStar σ₁) := by
    simp only [stripLeftGame, compositeScheme, compositeKeyGen, compositePKDecoder.decode_enc,
      BitString.eval_sampleList, pmf_norm]
  have hred : ProbComp.eval (S₁.eufCmaGame (stripToLeftForger S₂ H tag bound adversary) n) =
      (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
        (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
          (BitString.uniformList n).bind fun hk =>
            (ProbComp.eval ((OracleComp.interpret
              (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
                ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨k₁.2, k₂.2, hk⟩)))
              (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))).run [])).bind
                fun ⟨⟨mStar, σ₁⟩, queried⟩ =>
                  PMF.pure (!(queried.map (framedRep tag H hk)).contains mStar &&
                    S₁.verify k₁.1 mStar σ₁) := by
    simp only [WordSignatureScheme.eufCmaGame, stripToLeftForger, runLeftSim,
      ProbOracleComp.eval_run_interpret, OracleComp.interpret_bind, StateT.run_bind,
      ProbOracleComp.run_interpret_sample, OracleComp.interpret_pure, StateT.run_pure,
      BitString.eval_sampleList, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun k₁ hk₁ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun k₂ _ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun hk _ => ?_
    have hsim := eval_run_leftSigningHandler S₁ S₂ H tag hH (sk₂ := k₂.2) (hk := hk)
      (hbound k₁ hk₁) (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))
    rw [ProbOracleComp.runWith_eq_run_interpret, runLeftSim, ProbOracleComp.runState] at hsim
    rw [hsim, PMF.bind_map, ← ProbOracleComp.eval_run_interpret]
    rfl
  rw [hgame, hred]
  refine Game.succProbability_bind_mono_on_support _ fun k₁ _ =>
    Game.succProbability_bind_mono_on_support _ fun k₂ _ =>
      Game.succProbability_bind_mono_on_support _ fun hk _ =>
        Game.succProbability_bind_mono_on_support _ fun ⟨⟨mStar, σ₁⟩, queried⟩ _ => ?_
  dsimp only
  cases hpre : isCompositePrefixedBits mStar
  · have hnot : (queried.map (framedRep tag H hk)).contains mStar = false :=
      Bool.eq_false_iff.mpr fun hmem => by
        obtain ⟨m, _, heq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hmem)
        have htrue : isCompositePrefixedBits mStar = true := by
          rw [← heq, framedRep]
          exact isCompositePrefixedBits_append_of_eq_true htag
        exact Bool.false_ne_true (hpre.symm.trans htrue)
    rw [hnot]
  · simp [Game.succProbability]

/-- **Concrete right anti-stripping reduction:** symmetric to `succProbability_stripLeftGame_le`. -/
theorem succProbability_stripRightGame_le
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (htag : isCompositePrefixedBits tag = true)
    {bound : ℕ → ℕ → ℕ} (adversary : Forger) (n : ℕ)
    (hbound : ∀ keys ∈ (ProbComp.eval (S₂.keyGen n)).support,
      ∀ msg sig, sig ∈ (ProbComp.eval (S₂.sign keys.2 msg)).support →
        sig.length ≤ bound n msg.length) :
    Game.succProbability (ProbComp.eval (stripRightGame S₁ S₂ H tag hH adversary n)) ≤
      Game.succProbability (ProbComp.eval
        (S₂.eufCmaGame (stripToRightForger S₁ H tag bound adversary) n)) := by
  have hgame : ProbComp.eval (stripRightGame S₁ S₂ H tag hH adversary n) =
      (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
        (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
          (BitString.uniformList n).bind fun hk =>
            (ProbComp.eval ((OracleComp.interpret
              (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
                ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨k₁.2, k₂.2, hk⟩)))
              (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))).run [])).bind
                fun ⟨⟨mStar, σ₂⟩, _⟩ =>
                  PMF.pure (!isCompositePrefixedBits mStar && S₂.verify k₂.1 mStar σ₂) := by
    simp only [stripRightGame, compositeScheme, compositeKeyGen, compositePKDecoder.decode_enc,
      BitString.eval_sampleList, pmf_norm]
  have hred : ProbComp.eval (S₂.eufCmaGame (stripToRightForger S₁ H tag bound adversary) n) =
      (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
        (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
          (BitString.uniformList n).bind fun hk =>
            (ProbComp.eval ((OracleComp.interpret
              (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
                ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨k₁.2, k₂.2, hk⟩)))
              (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))).run [])).bind
                fun ⟨⟨mStar, σ₂⟩, queried⟩ =>
                  PMF.pure (!(queried.map (framedRep tag H hk)).contains mStar &&
                    S₂.verify k₂.1 mStar σ₂) := by
    simp only [WordSignatureScheme.eufCmaGame, stripToRightForger, runRightSim,
      ProbOracleComp.eval_run_interpret, OracleComp.interpret_bind, StateT.run_bind,
      ProbOracleComp.run_interpret_sample, OracleComp.interpret_pure, StateT.run_pure,
      BitString.eval_sampleList, pmf_norm]
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun k₁ _ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun k₂ hk₂ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun hk _ => ?_
    have hsim := eval_run_rightSigningHandler S₁ S₂ H tag hH (sk₁ := k₁.2) (hk := hk)
      (hbound k₂ hk₂) (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))
    rw [ProbOracleComp.runWith_eq_run_interpret, runRightSim, ProbOracleComp.runState] at hsim
    rw [hsim, PMF.bind_map, ← ProbOracleComp.eval_run_interpret]
    rfl
  rw [hgame, hred]
  refine Game.succProbability_bind_mono_on_support _ fun k₁ _ =>
    Game.succProbability_bind_mono_on_support _ fun k₂ _ =>
      Game.succProbability_bind_mono_on_support _ fun hk _ =>
        Game.succProbability_bind_mono_on_support _ fun ⟨⟨mStar, σ₂⟩, queried⟩ _ => ?_
  dsimp only
  cases hpre : isCompositePrefixedBits mStar
  · have hnot : (queried.map (framedRep tag H hk)).contains mStar = false :=
      Bool.eq_false_iff.mpr fun hmem => by
        obtain ⟨m, _, heq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hmem)
        have htrue : isCompositePrefixedBits mStar = true := by
          rw [← heq, framedRep]
          exact isCompositePrefixedBits_append_of_eq_true htag
        exact Bool.false_ne_true (hpre.symm.trans htrue)
    rw [hnot]
  · simp [Game.succProbability]

/-- **Weak non-separability for `S₁` (RFC 10073 §9.2.3):** prefixing the framed message with the
RFC 10073 domain prefix guarantees standalone anti-stripping whenever `S₁` is `EUFCMA`. -/
theorem weakNonSeparableLeft_of_eufCma
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (htag : isCompositePrefixedBits tag = true) (hS₁ : S₁.EUFCMA) :
    WeakNonSeparableLeft S₁ S₂ H tag hH := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S₁.toSignatureScheme.exists_sign_length_bound
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  have h₁ := hS₁.negligible (stripToLeftForger S₂ H tag bound adversary)
    (isOraclePPT_stripToLeftForger S₂ H tag hH hboundPoly hadversary)
  negligible using fun n =>
    succProbability_stripLeftGame_le S₁ S₂ H tag hH htag adversary n (hbound n)

/-- **Weak non-separability for `S₂` (RFC 10073 §9.2.3):** symmetric to
`weakNonSeparableLeft_of_eufCma`. -/
theorem weakNonSeparableRight_of_eufCma
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (htag : isCompositePrefixedBits tag = true) (hS₂ : S₂.EUFCMA) :
    WeakNonSeparableRight S₁ S₂ H tag hH := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S₂.toSignatureScheme.exists_sign_length_bound
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  have h₂ := hS₂.negligible (stripToRightForger S₁ H tag bound adversary)
    (isOraclePPT_stripToRightForger S₁ H tag hH hboundPoly hadversary)
  negligible using fun n =>
    succProbability_stripRightGame_le S₁ S₂ H tag hH htag adversary n (hbound n)

/-- Specialization of `weakNonSeparableLeft_of_eufCma` to any RFC 10073 algorithm and context. -/
theorem weakNonSeparableLeft_of_rfc10073 (alg : Algorithm) (ctx : List Byte)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hS₁ : S₁.EUFCMA) :
    WeakNonSeparableLeft S₁ S₂ H (domainTagBits alg ctx) hH :=
  weakNonSeparableLeft_of_eufCma S₁ S₂ H (domainTagBits alg ctx) hH
    (isCompositePrefixedBits_domainTagBits alg ctx) hS₁

/-- Specialization of `weakNonSeparableRight_of_eufCma` to any RFC 10073 algorithm and context. -/
theorem weakNonSeparableRight_of_rfc10073 (alg : Algorithm) (ctx : List Byte)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hS₂ : S₂.EUFCMA) :
    WeakNonSeparableRight S₁ S₂ H (domainTagBits alg ctx) hH :=
  weakNonSeparableRight_of_eufCma S₁ S₂ H (domainTagBits alg ctx) hH
    (isCompositePrefixedBits_domainTagBits alg ctx) hS₂

/-- **Cross-algorithm / cross-context left non-separability (RFC 10073 §9.4):** for any distinct
valid pairs `(alg₁, ctx₁) ≠ (alg₂, ctx₂)`, a signature oracle under `(alg₁, ctx₁)` cannot help
forge an `S₁` signature under `(alg₂, ctx₂)` whenever `S₁` is `EUFCMA`. -/
theorem crossAlgNonSeparableLeft_of_eufCma {alg₁ alg₂ : Algorithm} {ctx₁ ctx₂ : List Byte}
    (hc₁ : ctx₁.length ≤ 255) (hc₂ : ctx₂.length ≤ 255)
    (hne : (alg₁, ctx₁) ≠ (alg₂, ctx₂))
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hS₁ : S₁.EUFCMA) :
    CrossAlgNonSeparableLeft S₁ S₂ H alg₁ alg₂ ctx₁ ctx₂ hH := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S₁.toSignatureScheme.exists_sign_length_bound
  set tag₁ := domainTagBits alg₁ ctx₁
  set tag₂ := domainTagBits alg₂ ctx₂
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  have h₁ := hS₁.negligible (crossAlgStripToLeftForger S₂ H tag₁ tag₂ bound adversary)
    (isOraclePPT_crossAlgStripToLeftForger S₂ H hH hboundPoly hadversary)
  have hle (n : ℕ) :
      Game.succProbability (ProbComp.eval
          (crossAlgStripLeftGame S₁ S₂ H alg₁ alg₂ ctx₁ ctx₂ hH adversary n)) ≤
        Game.succProbability (ProbComp.eval
          (S₁.eufCmaGame (crossAlgStripToLeftForger S₂ H tag₁ tag₂ bound adversary) n)) := by
    have hgame : ProbComp.eval
          (crossAlgStripLeftGame S₁ S₂ H alg₁ alg₂ ctx₁ ctx₂ hH adversary n) =
        (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
          (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
            (BitString.uniformList n).bind fun hk =>
              (ProbComp.eval ((OracleComp.interpret
                (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
                  ((compositeScheme S₁ S₂ H tag₁ hH).signingOracle
                    (encCompositeSK ⟨k₁.2, k₂.2, hk⟩)))
                (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))).run [])).bind
                  fun ⟨⟨dStar, σ₁⟩, _⟩ =>
                    PMF.pure (S₁.verify k₁.1 (tag₂ ++ dStar) σ₁) := by
      simp only [crossAlgStripLeftGame, compositeScheme, compositeKeyGen,
        compositePKDecoder.decode_enc, BitString.eval_sampleList, pmf_norm, tag₁, tag₂]
    have hred : ProbComp.eval
          (S₁.eufCmaGame (crossAlgStripToLeftForger S₂ H tag₁ tag₂ bound adversary) n) =
        (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
          (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
            (BitString.uniformList n).bind fun hk =>
              (ProbComp.eval ((OracleComp.interpret
                (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
                  ((compositeScheme S₁ S₂ H tag₁ hH).signingOracle
                    (encCompositeSK ⟨k₁.2, k₂.2, hk⟩)))
                (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))).run [])).bind
                  fun ⟨⟨dStar, σ₁⟩, queried⟩ =>
                    PMF.pure (!(queried.map (framedRep tag₁ H hk)).contains (tag₂ ++ dStar) &&
                      S₁.verify k₁.1 (tag₂ ++ dStar) σ₁) := by
      simp only [WordSignatureScheme.eufCmaGame, crossAlgStripToLeftForger, stripToLeftForger,
        runLeftSim, ProbOracleComp.eval_run_interpret, OracleComp.interpret_bind, StateT.run_bind,
        ProbOracleComp.run_interpret_sample, OracleComp.interpret_pure, StateT.run_pure,
        BitString.eval_sampleList, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun k₁ hk₁ => ?_
      refine PMF.bind_congr_on_support _ _ _ fun k₂ _ => ?_
      refine PMF.bind_congr_on_support _ _ _ fun hk _ => ?_
      have hsim := eval_run_leftSigningHandler S₁ S₂ H tag₁ hH (sk₂ := k₂.2) (hk := hk)
        (hbound n k₁ hk₁) (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))
      rw [ProbOracleComp.runWith_eq_run_interpret, runLeftSim, ProbOracleComp.runState] at hsim
      rw [hsim, PMF.bind_map, ← ProbOracleComp.eval_run_interpret]
      rfl
    rw [hgame, hred]
    refine Game.succProbability_bind_mono_on_support _ fun k₁ _ =>
      Game.succProbability_bind_mono_on_support _ fun k₂ _ =>
        Game.succProbability_bind_mono_on_support _ fun hk _ =>
          Game.succProbability_bind_mono_on_support _ fun ⟨⟨dStar, σ₁⟩, queried⟩ _ => ?_
    have hnot : (queried.map (framedRep tag₁ H hk)).contains (tag₂ ++ dStar) = false :=
      Bool.eq_false_iff.mpr fun hmem => by
        obtain ⟨m, _, heq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hmem)
        obtain ⟨halg, hctx, _⟩ := domainTagBits_append_inj hc₁ hc₂ heq
        exact hne (Prod.ext halg hctx)
    simp only [hnot, Bool.not_false, Bool.true_and, le_rfl]
  negligible using hle

/-- **Cross-algorithm / cross-context right non-separability (RFC 10073 §9.4):** symmetric to
`crossAlgNonSeparableLeft_of_eufCma` for `S₂`. -/
theorem crossAlgNonSeparableRight_of_eufCma {alg₁ alg₂ : Algorithm} {ctx₁ ctx₂ : List Byte}
    (hc₁ : ctx₁.length ≤ 255) (hc₂ : ctx₂.length ≤ 255)
    (hne : (alg₁, ctx₁) ≠ (alg₂, ctx₂))
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hS₂ : S₂.EUFCMA) :
    CrossAlgNonSeparableRight S₁ S₂ H alg₁ alg₂ ctx₁ ctx₂ hH := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S₂.toSignatureScheme.exists_sign_length_bound
  set tag₁ := domainTagBits alg₁ ctx₁
  set tag₂ := domainTagBits alg₂ ctx₂
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  have h₂ := hS₂.negligible (crossAlgStripToRightForger S₁ H tag₁ tag₂ bound adversary)
    (isOraclePPT_crossAlgStripToRightForger S₁ H hH hboundPoly hadversary)
  have hle (n : ℕ) :
      Game.succProbability (ProbComp.eval
          (crossAlgStripRightGame S₁ S₂ H alg₁ alg₂ ctx₁ ctx₂ hH adversary n)) ≤
        Game.succProbability (ProbComp.eval
          (S₂.eufCmaGame (crossAlgStripToRightForger S₁ H tag₁ tag₂ bound adversary) n)) := by
    have hgame : ProbComp.eval
          (crossAlgStripRightGame S₁ S₂ H alg₁ alg₂ ctx₁ ctx₂ hH adversary n) =
        (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
          (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
            (BitString.uniformList n).bind fun hk =>
              (ProbComp.eval ((OracleComp.interpret
                (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
                  ((compositeScheme S₁ S₂ H tag₁ hH).signingOracle
                    (encCompositeSK ⟨k₁.2, k₂.2, hk⟩)))
                (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))).run [])).bind
                  fun ⟨⟨dStar, σ₂⟩, _⟩ =>
                    PMF.pure (S₂.verify k₂.1 (tag₂ ++ dStar) σ₂) := by
      simp only [crossAlgStripRightGame, compositeScheme, compositeKeyGen,
        compositePKDecoder.decode_enc, BitString.eval_sampleList, pmf_norm, tag₁, tag₂]
    have hred : ProbComp.eval
          (S₂.eufCmaGame (crossAlgStripToRightForger S₁ H tag₁ tag₂ bound adversary) n) =
        (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
          (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
            (BitString.uniformList n).bind fun hk =>
              (ProbComp.eval ((OracleComp.interpret
                (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
                  ((compositeScheme S₁ S₂ H tag₁ hH).signingOracle
                    (encCompositeSK ⟨k₁.2, k₂.2, hk⟩)))
                (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))).run [])).bind
                  fun ⟨⟨dStar, σ₂⟩, queried⟩ =>
                    PMF.pure (!(queried.map (framedRep tag₁ H hk)).contains (tag₂ ++ dStar) &&
                      S₂.verify k₂.1 (tag₂ ++ dStar) σ₂) := by
      simp only [WordSignatureScheme.eufCmaGame, crossAlgStripToRightForger, stripToRightForger,
        runRightSim, ProbOracleComp.eval_run_interpret, OracleComp.interpret_bind, StateT.run_bind,
        ProbOracleComp.run_interpret_sample, OracleComp.interpret_pure, StateT.run_pure,
        BitString.eval_sampleList, pmf_norm]
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun k₁ _ => ?_
      refine PMF.bind_congr_on_support _ _ _ fun k₂ hk₂ => ?_
      refine PMF.bind_congr_on_support _ _ _ fun hk _ => ?_
      have hsim := eval_run_rightSigningHandler S₁ S₂ H tag₁ hH (sk₁ := k₁.2) (hk := hk)
        (hbound n k₂ hk₂) (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))
      rw [ProbOracleComp.runWith_eq_run_interpret, runRightSim, ProbOracleComp.runState] at hsim
      rw [hsim, PMF.bind_map, ← ProbOracleComp.eval_run_interpret]
      rfl
    rw [hgame, hred]
    refine Game.succProbability_bind_mono_on_support _ fun k₁ _ =>
      Game.succProbability_bind_mono_on_support _ fun k₂ _ =>
        Game.succProbability_bind_mono_on_support _ fun hk _ =>
          Game.succProbability_bind_mono_on_support _ fun ⟨⟨dStar, σ₂⟩, queried⟩ _ => ?_
    have hnot : (queried.map (framedRep tag₁ H hk)).contains (tag₂ ++ dStar) = false :=
      Bool.eq_false_iff.mpr fun hmem => by
        obtain ⟨m, _, heq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hmem)
        obtain ⟨halg, hctx, _⟩ := domainTagBits_append_inj hc₁ hc₂ heq
        exact hne (Prod.ext halg hctx)
    simp only [hnot, Bool.not_false, Bool.true_and, le_rfl]
  negligible using hle

/-- Pointwise helper for fresh-message component extraction. -/
private theorem fresh_pointwise_le (ver : Bool) {n : ℕ} {hk mStar sig : List Bool}
    {queried : List (List Bool)} :
    Game.succProbability (PMF.pure (!queried.contains mStar && ver)) ≤
      Game.succProbability (PMF.pure
        (!(queried.map (framedRep tag H hk)).contains (framedRep tag H hk mStar) && ver)) +
      Game.succProbability (PMF.pure (isCollision H (fun _ _ => true) n hk
        (HashAndSign.collisionOf H hk ((mStar, sig), queried)).1
        (HashAndSign.collisionOf H hk ((mStar, sig), queried)).2)) := by
  cases hwin : (!queried.contains mStar && ver)
  · simp [Game.succProbability]
  · obtain ⟨hfresh, hver⟩ := Bool.and_eq_true_iff.mp hwin
    cases hfind : (queried.find? fun m => H hk m == H hk mStar).isSome
    · have hnot : (queried.map (framedRep tag H hk)).contains (framedRep tag H hk mStar) = false :=
        Bool.eq_false_iff.mpr fun hmem => by
          obtain ⟨m, hm, hcoll⟩ := List.mem_map.mp (List.contains_iff_mem.mp hmem)
          have hH : H hk m = H hk mStar := (framedRep_eq_iff tag H hk m mStar).mp hcoll
          exact Bool.false_ne_true
            (hfind.symm.trans (List.find?_isSome.mpr ⟨m, hm, beq_iff_eq.mpr hH⟩))
      simp only [hnot, hver, Bool.not_false, Bool.and_self]
      exact le_add_right le_rfl
    · rw [HashAndSign.isCollision_collisionOf_of_isSome H hfresh hfind]
      exact le_add_left le_rfl

/-- **Fresh-message left component extraction security:** under `S₁.EUFCMA` and
`CollisionResistant H`, no oracle-PPT adversary can extract a valid `S₁` signature on
`framedRep tag H hk mStar` for an unqueried `mStar`. -/
theorem freshNonSeparableLeft_of_eufCma_crhf
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hS₁ : S₁.EUFCMA) (hCR : CollisionResistant H) :
    FreshNonSeparableLeft S₁ S₂ H tag hH := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S₁.toSignatureScheme.exists_sign_length_bound
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  have h₁ := hS₁.negligible (freshStripToLeftForger S₂ H tag bound adversary)
    (isOraclePPT_freshStripToLeftForger S₂ H tag hH hboundPoly hadversary)
  have hcol := hCR.negligible (eufCollisionFinder S₁ S₂ H tag hH adversary)
    (isPPT_eufCollisionFinder S₁ S₂ H tag hH hadversary)
  have hle (n : ℕ) :
      Game.succProbability (ProbComp.eval (freshStripLeftGame S₁ S₂ H tag hH adversary n)) ≤
        Game.succProbability (ProbComp.eval
          (S₁.eufCmaGame (freshStripToLeftForger S₂ H tag bound adversary) n)) +
        Game.succProbability (ProbComp.eval
          (collisionGame H (fun _ _ => true)
            (eufCollisionFinder S₁ S₂ H tag hH adversary) n)) := by
    let runDist (k₁ k₂ : List Bool × List Bool) (hk : List Bool) :=
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
          ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨k₁.2, k₂.2, hk⟩)))
        (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))).run [])
    have hgame : ProbComp.eval (freshStripLeftGame S₁ S₂ H tag hH adversary n) =
        (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
          (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
            (BitString.uniformList n).bind fun hk =>
              (runDist k₁ k₂ hk).bind fun ⟨⟨mStar, σ₁⟩, queried⟩ =>
                PMF.pure (!queried.contains mStar &&
                  S₁.verify k₁.1 (framedRep tag H hk mStar) σ₁) := by
      simp only [freshStripLeftGame, compositeScheme, compositeKeyGen,
        compositePKDecoder.decode_enc, BitString.eval_sampleList, pmf_norm, runDist]
    have hred : ProbComp.eval
          (S₁.eufCmaGame (freshStripToLeftForger S₂ H tag bound adversary) n) =
        (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
          (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
            (BitString.uniformList n).bind fun hk =>
              (runDist k₁ k₂ hk).bind fun ⟨⟨mStar, σ₁⟩, queried⟩ =>
                PMF.pure (!(queried.map (framedRep tag H hk)).contains (framedRep tag H hk mStar) &&
                  S₁.verify k₁.1 (framedRep tag H hk mStar) σ₁) := by
      simp only [WordSignatureScheme.eufCmaGame, freshStripToLeftForger, runLeftSim,
        ProbOracleComp.eval_run_interpret, OracleComp.interpret_bind, StateT.run_bind,
        ProbOracleComp.run_interpret_sample, OracleComp.interpret_pure, StateT.run_pure,
        BitString.eval_sampleList, pmf_norm, runDist]
      refine PMF.bind_congr_on_support _ _ _ fun k₁ hk₁ => ?_
      refine PMF.bind_congr_on_support _ _ _ fun k₂ _ => ?_
      refine PMF.bind_congr_on_support _ _ _ fun hk _ => ?_
      have hsim := eval_run_leftSigningHandler S₁ S₂ H tag hH (sk₂ := k₂.2) (hk := hk)
        (hbound n k₁ hk₁) (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))
      rw [ProbOracleComp.runWith_eq_run_interpret, runLeftSim, ProbOracleComp.runState] at hsim
      rw [hsim, PMF.bind_map, ← ProbOracleComp.eval_run_interpret]
      rfl
    have hcolEq : ProbComp.eval (collisionGame H (fun _ _ => true)
          (eufCollisionFinder S₁ S₂ H tag hH adversary) n) =
        (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
          (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
            (BitString.uniformList n).bind fun hk =>
              (runDist k₁ k₂ hk).bind fun out =>
                PMF.pure (isCollision H (fun _ _ => true) n hk
                  (HashAndSign.collisionOf H hk out).1 (HashAndSign.collisionOf H hk out).2) := by
      simp only [collisionGame, eufCollisionFinder, BitString.eval_sampleList, pmf_norm, runDist]
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun k₁ _ => ?_
      rw [PMF.bind_comm]
    rw [hgame, hred, hcolEq]
    refine Game.succProbability_bind_le_add_on_support _ fun k₁ _ =>
      Game.succProbability_bind_le_add_on_support _ fun k₂ _ =>
        Game.succProbability_bind_le_add_on_support _ fun hk _ =>
          Game.succProbability_bind_le_add_on_support _ fun ⟨⟨mStar, σ₁⟩, queried⟩ _ =>
            fresh_pointwise_le H tag _
  negligible using hle

/-- **Fresh-message right component extraction security:** symmetric to
`freshNonSeparableLeft_of_eufCma_crhf` for `S₂`. -/
theorem freshNonSeparableRight_of_eufCma_crhf
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hS₂ : S₂.EUFCMA) (hCR : CollisionResistant H) :
    FreshNonSeparableRight S₁ S₂ H tag hH := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S₂.toSignatureScheme.exists_sign_length_bound
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  have h₂ := hS₂.negligible (freshStripToRightForger S₁ H tag bound adversary)
    (isOraclePPT_freshStripToRightForger S₁ H tag hH hboundPoly hadversary)
  have hcol := hCR.negligible (eufCollisionFinder S₁ S₂ H tag hH adversary)
    (isPPT_eufCollisionFinder S₁ S₂ H tag hH hadversary)
  have hle (n : ℕ) :
      Game.succProbability (ProbComp.eval (freshStripRightGame S₁ S₂ H tag hH adversary n)) ≤
        Game.succProbability (ProbComp.eval
          (S₂.eufCmaGame (freshStripToRightForger S₁ H tag bound adversary) n)) +
        Game.succProbability (ProbComp.eval
          (collisionGame H (fun _ _ => true)
            (eufCollisionFinder S₁ S₂ H tag hH adversary) n)) := by
    let runDist (k₁ k₂ : List Bool × List Bool) (hk : List Bool) :=
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
          ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨k₁.2, k₂.2, hk⟩)))
        (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))).run [])
    have hgame : ProbComp.eval (freshStripRightGame S₁ S₂ H tag hH adversary n) =
        (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
          (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
            (BitString.uniformList n).bind fun hk =>
              (runDist k₁ k₂ hk).bind fun ⟨⟨mStar, σ₂⟩, queried⟩ =>
                PMF.pure (!queried.contains mStar &&
                  S₂.verify k₂.1 (framedRep tag H hk mStar) σ₂) := by
      simp only [freshStripRightGame, compositeScheme, compositeKeyGen,
        compositePKDecoder.decode_enc, BitString.eval_sampleList, pmf_norm, runDist]
    have hred : ProbComp.eval
          (S₂.eufCmaGame (freshStripToRightForger S₁ H tag bound adversary) n) =
        (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
          (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
            (BitString.uniformList n).bind fun hk =>
              (runDist k₁ k₂ hk).bind fun ⟨⟨mStar, σ₂⟩, queried⟩ =>
                PMF.pure (!(queried.map (framedRep tag H hk)).contains (framedRep tag H hk mStar) &&
                  S₂.verify k₂.1 (framedRep tag H hk mStar) σ₂) := by
      simp only [WordSignatureScheme.eufCmaGame, freshStripToRightForger, runRightSim,
        ProbOracleComp.eval_run_interpret, OracleComp.interpret_bind, StateT.run_bind,
        ProbOracleComp.run_interpret_sample, OracleComp.interpret_pure, StateT.run_pure,
        BitString.eval_sampleList, pmf_norm, runDist]
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun k₁ _ => ?_
      refine PMF.bind_congr_on_support _ _ _ fun k₂ hk₂ => ?_
      refine PMF.bind_congr_on_support _ _ _ fun hk _ => ?_
      have hsim := eval_run_rightSigningHandler S₁ S₂ H tag hH (sk₁ := k₁.2) (hk := hk)
        (hbound n k₂ hk₂) (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))
      rw [ProbOracleComp.runWith_eq_run_interpret, runRightSim, ProbOracleComp.runState] at hsim
      rw [hsim, PMF.bind_map, ← ProbOracleComp.eval_run_interpret]
      rfl
    have hcolEq : ProbComp.eval (collisionGame H (fun _ _ => true)
          (eufCollisionFinder S₁ S₂ H tag hH adversary) n) =
        (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
          (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
            (BitString.uniformList n).bind fun hk =>
              (runDist k₁ k₂ hk).bind fun out =>
                PMF.pure (isCollision H (fun _ _ => true) n hk
                  (HashAndSign.collisionOf H hk out).1 (HashAndSign.collisionOf H hk out).2) := by
      simp only [collisionGame, eufCollisionFinder, BitString.eval_sampleList, pmf_norm, runDist]
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun k₁ _ => ?_
      rw [PMF.bind_comm]
    rw [hgame, hred, hcolEq]
    refine Game.succProbability_bind_le_add_on_support _ fun k₁ _ =>
      Game.succProbability_bind_le_add_on_support _ fun k₂ _ =>
        Game.succProbability_bind_le_add_on_support _ fun hk _ =>
          Game.succProbability_bind_le_add_on_support _ fun ⟨⟨mStar, σ₂⟩, queried⟩ _ =>
            fresh_pointwise_le H tag _
  negligible using hle

end Reductions

/-! ### Defensive Counterexample: Missing-Domain-Prefix Stripping Break (RFC 10073 §9.2.3) -/

section MissingPrefixCounterexample

/-- Identity "unframed" pre-hash passing raw messages directly to the component signers. -/
def rawMsgHash (_hk msg : List Bool) : List Bool := msg

/-- `rawMsgHash` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_rawMsgHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => rawMsgHash p.1 p.2)
      (encProd encBits encBits) encBits := by
  realize_ppt [rawMsgHash]

/-- **Unprefixed composite signature scheme (omitting the RFC 10073 domain prefix):** signs the
raw message `msg` directly under both `S₁` and `S₂` without `Prefix || Label || len(ctx) || ctx`. -/
noncomputable def unprefixedCompositeScheme (S₁ S₂ : WordSignatureScheme) : WordSignatureScheme :=
  compositeScheme S₁ S₂ rawMsgHash [] computableInPolyTime_rawMsgHash

/-- One-query stripping attacker targeting the left component when the composite domain prefix is
omitted: queries the composite signing oracle on `[]` (truncating the reply to `replyBound n`),
drops the right component signature, and outputs `([], σ₁)`. -/
def prefixOmissionLeftStripper (replyBound : ℕ → ℕ) : Forger := fun n _ => do
  let compSig ← List.take (replyBound n) <$> ProbOracleComp.query ((), ([] : List Bool))
  return ([], (compositeSigDecoder.decode compSig).pqSig)

/-- One-query stripping attacker targeting the right component when the composite domain prefix is
omitted: queries the composite signing oracle on `[]` (truncating the reply to `replyBound n`),
drops the left component signature, and outputs `([], σ₂)`. -/
def prefixOmissionRightStripper (replyBound : ℕ → ℕ) : Forger := fun n _ => do
  let compSig ← List.take (replyBound n) <$> ProbOracleComp.query ((), ([] : List Bool))
  return ([], (compositeSigDecoder.decode compSig).tradSig)

/-- `prefixOmissionLeftStripper` is uniformly strict oracle-PPT whenever `replyBound` is
polynomial-time computable. -/
theorem isOraclePPT_prefixOmissionLeftStripper {replyBound : ℕ → ℕ}
    (hreply : ComputableInPolyTime replyBound encUnary encUnary) :
    IsOraclePPT (encProd encBits encBits) (prefixOmissionLeftStripper replyBound) := by
  realize_ppt [prefixOmissionLeftStripper]

/-- `prefixOmissionRightStripper` is uniformly strict oracle-PPT whenever `replyBound` is
polynomial-time computable. -/
theorem isOraclePPT_prefixOmissionRightStripper {replyBound : ℕ → ℕ}
    (hreply : ComputableInPolyTime replyBound encUnary encUnary) :
    IsOraclePPT (encProd encBits encBits) (prefixOmissionRightStripper replyBound) := by
  realize_ppt [prefixOmissionRightStripper]

/-- **Defensive missing-domain-prefix counterexample (left component):** omitting the RFC 10073
composite prefix (`tag = []`, `H = rawMsgHash`) allows `prefixOmissionLeftStripper` to strip a
composite signature into a valid standalone `S₁` signature with exact probability `1`, for every
pair of component schemes `S₁` and `S₂`. -/
theorem succProbability_stripLeftGame_unprefixed_eq_one (S₁ S₂ : WordSignatureScheme)
    {replyBound : ℕ → ℕ} (n : ℕ)
    (hreply : ∀ keys ∈ (ProbComp.eval ((unprefixedCompositeScheme S₁ S₂).keyGen n)).support,
      ∀ sig, sig ∈ (ProbComp.eval ((unprefixedCompositeScheme S₁ S₂).sign keys.2 [])).support →
        sig.length ≤ replyBound n) :
    Game.succProbability (ProbComp.eval
      (stripLeftGame S₁ S₂ rawMsgHash [] computableInPolyTime_rawMsgHash
        (prefixOmissionLeftStripper replyBound) n)) = 1 := by
  have heval : ProbComp.eval
      (stripLeftGame S₁ S₂ rawMsgHash [] computableInPolyTime_rawMsgHash
        (prefixOmissionLeftStripper replyBound) n) = PMF.pure true := by
    simp only [stripLeftGame, prefixOmissionLeftStripper, compositeScheme, compositeKeyGen,
      OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
      OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure]
    simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
      SignatureScheme.signingOracleOn, compositeSign_enc, compositePKDecoder.decode_enc,
      framedRep, rawMsgHash, List.nil_append, isCompositePrefixedBits_nil, Bool.not_false,
      Bool.true_and, ↓reduceIte, BitString.eval_sampleList, pmf_norm]
    refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk₁, sk₁⟩ hk₁ => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk₂, sk₂⟩ hk₂ => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun hk hhk => ?_
    have hkeys : (encCompositePK ⟨pk₁, pk₂, hk⟩, encCompositeSK ⟨sk₁, sk₂, hk⟩) ∈
        (ProbComp.eval ((unprefixedCompositeScheme S₁ S₂).keyGen n)).support := by
      simp only [unprefixedCompositeScheme, compositeScheme, compositeKeyGen,
        BitString.eval_sampleList, pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      exact ⟨(pk₁, sk₁), hk₁, (pk₂, sk₂), hk₂, hk, hhk, rfl⟩
    refine PMF.bind_eq_pure_of_forall_mem_support fun σ₁ hσ₁ => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun σ₂ hσ₂ => ?_
    have hsig : encCompositeSig ⟨σ₁, σ₂⟩ ∈
        (ProbComp.eval ((unprefixedCompositeScheme S₁ S₂).sign
          (encCompositeSK ⟨sk₁, sk₂, hk⟩) [])).support := by
      simp only [unprefixedCompositeScheme, compositeScheme, compositeSign_enc, framedRep,
        rawMsgHash, List.nil_append, pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      exact ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩
    rw [List.take_of_length_le (hreply _ hkeys _ hsig), compositeSigDecoder.decode_enc]
    simp [S₁.verify_sign n pk₁ sk₁ hk₁ [] σ₁ hσ₁]
  rw [heval]
  simp [Game.succProbability]

/-- **Missing-domain-prefix breaks left non-separability unconditionally:** for *every* `S₁, S₂`
(even if both are `EUFCMA`/`SUFCMA`), omitting the composite domain prefix violates
`WeakNonSeparableLeft`. -/
theorem not_weakNonSeparableLeft_unprefixed (S₁ S₂ : WordSignatureScheme) :
    ¬ WeakNonSeparableLeft S₁ S₂ rawMsgHash [] computableInPolyTime_rawMsgHash := by
  intro hNS
  obtain ⟨bound, hboundPoly, hbound⟩ :=
    (unprefixedCompositeScheme S₁ S₂).toSignatureScheme.exists_sign_length_bound
  have hreplyPoly : ComputableInPolyTime (fun n => bound n 0) encUnary encUnary := by
    realize_ppt
  have hneg := hNS.negligible_succProbability (prefixOmissionLeftStripper (fun n => bound n 0))
    (isOraclePPT_prefixOmissionLeftStripper hreplyPoly)
  have hconst : Negligible (fun _ => (1 : ℝ≥0)) := by
    negligible using fun n =>
      (succProbability_stripLeftGame_unprefixed_eq_one S₁ S₂ (replyBound := fun n => bound n 0) n
        (fun keys hk sig hs => hbound n keys hk [] sig hs)).ge
  exact not_negligible_const one_ne_zero hconst

/-- **Defensive missing-domain-prefix counterexample (right component):** symmetric probability-1
stripping attack targeting `S₂`. -/
theorem succProbability_stripRightGame_unprefixed_eq_one (S₁ S₂ : WordSignatureScheme)
    {replyBound : ℕ → ℕ} (n : ℕ)
    (hreply : ∀ keys ∈ (ProbComp.eval ((unprefixedCompositeScheme S₁ S₂).keyGen n)).support,
      ∀ sig, sig ∈ (ProbComp.eval ((unprefixedCompositeScheme S₁ S₂).sign keys.2 [])).support →
        sig.length ≤ replyBound n) :
    Game.succProbability (ProbComp.eval
      (stripRightGame S₁ S₂ rawMsgHash [] computableInPolyTime_rawMsgHash
        (prefixOmissionRightStripper replyBound) n)) = 1 := by
  have heval : ProbComp.eval
      (stripRightGame S₁ S₂ rawMsgHash [] computableInPolyTime_rawMsgHash
        (prefixOmissionRightStripper replyBound) n) = PMF.pure true := by
    simp only [stripRightGame, prefixOmissionRightStripper, compositeScheme, compositeKeyGen,
      OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
      OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure]
    simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
      SignatureScheme.signingOracleOn, compositeSign_enc, compositePKDecoder.decode_enc,
      framedRep, rawMsgHash, List.nil_append, isCompositePrefixedBits_nil, Bool.not_false,
      Bool.true_and, ↓reduceIte, BitString.eval_sampleList, pmf_norm]
    refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk₁, sk₁⟩ hk₁ => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk₂, sk₂⟩ hk₂ => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun hk hhk => ?_
    have hkeys : (encCompositePK ⟨pk₁, pk₂, hk⟩, encCompositeSK ⟨sk₁, sk₂, hk⟩) ∈
        (ProbComp.eval ((unprefixedCompositeScheme S₁ S₂).keyGen n)).support := by
      simp only [unprefixedCompositeScheme, compositeScheme, compositeKeyGen,
        BitString.eval_sampleList, pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      exact ⟨(pk₁, sk₁), hk₁, (pk₂, sk₂), hk₂, hk, hhk, rfl⟩
    refine PMF.bind_eq_pure_of_forall_mem_support fun σ₁ hσ₁ => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun σ₂ hσ₂ => ?_
    have hsig : encCompositeSig ⟨σ₁, σ₂⟩ ∈
        (ProbComp.eval ((unprefixedCompositeScheme S₁ S₂).sign
          (encCompositeSK ⟨sk₁, sk₂, hk⟩) [])).support := by
      simp only [unprefixedCompositeScheme, compositeScheme, compositeSign_enc, framedRep,
        rawMsgHash, List.nil_append, pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      exact ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩
    rw [List.take_of_length_le (hreply _ hkeys _ hsig), compositeSigDecoder.decode_enc]
    simp [S₂.verify_sign n pk₂ sk₂ hk₂ [] σ₂ hσ₂]
  rw [heval]
  simp [Game.succProbability]

/-- **Missing-domain-prefix breaks right non-separability unconditionally.** -/
theorem not_weakNonSeparableRight_unprefixed (S₁ S₂ : WordSignatureScheme) :
    ¬ WeakNonSeparableRight S₁ S₂ rawMsgHash [] computableInPolyTime_rawMsgHash := by
  intro hNS
  obtain ⟨bound, hboundPoly, hbound⟩ :=
    (unprefixedCompositeScheme S₁ S₂).toSignatureScheme.exists_sign_length_bound
  have hreplyPoly : ComputableInPolyTime (fun n => bound n 0) encUnary encUnary := by
    realize_ppt
  have hneg := hNS.negligible_succProbability (prefixOmissionRightStripper (fun n => bound n 0))
    (isOraclePPT_prefixOmissionRightStripper hreplyPoly)
  have hconst : Negligible (fun _ => (1 : ℝ≥0)) := by
    negligible using fun n =>
      (succProbability_stripRightGame_unprefixed_eq_one S₁ S₂ (replyBound := fun n => bound n 0) n
        (fun keys hk sig hs => hbound n keys hk [] sig hs)).ge
  exact not_negligible_const one_ne_zero hconst

end MissingPrefixCounterexample

end Cslib.Crypto.CompositeSig
