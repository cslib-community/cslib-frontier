/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
public import CslibFrontier.Crypto.Computational.KZG.Scheme
public import CslibFrontier.Crypto.Protocols.Plookup.KZG
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.ModPoly
import CslibFrontier.Crypto.Computational.DiffieHellman.PowerTable
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Soundness of KZG-Compiled Plookup in the Algebraic-Prover Model

Formalizes word-level algebraic-prover soundness for the KZG-compiled Plookup protocol
(`CslibFrontier.Crypto.Protocols.Plookup.KZG`) via a strict PPT reduction to
`BonehBoyenSig.QSDHHard`.

In the algebraic-prover (AGM coefficient-representation) model, an interactive four-round
word-level prover outputs, alongside each commitment bit string, a candidate coefficient vector
over the KZG SRS power basis `[G₀, τ • G₀, …, τ ^ tSrs • G₀]`. The soundness game rejects any
representation whose coefficient vector exceeds length `tSrs + 1` or fails to match
`P.G₀.groupMsmWord desc coeffs powers`, requires valid KZG openings
(`IsValidEncodedPlookupOpenings`), and the Plookup subgroup identity check (`plookupCheckLHS`).
It rewards cheating when the committed witness polynomial `fPoly` evaluates outside the public
lookup table on the `d + 1` witness nodes.

## Main definitions

* `Cslib.Crypto.Protocols.Plookup.PlookupKZGPublicInput`,
  `Cslib.Crypto.Protocols.Plookup.PlookupAlgCommit₁`,
  `Cslib.Crypto.Protocols.Plookup.PlookupAlgCommit₂`,
  `Cslib.Crypto.Protocols.Plookup.PlookupAlgCommit₃`,
  `Cslib.Crypto.Protocols.Plookup.PlookupKZGAlgebraicProver`: public input, round outputs, and
  uniform strict-PPT multi-round algebraic prover interface.
* `Cslib.Crypto.Protocols.Plookup.PlookupKZGSpec`: protocol specification fixing SRS degree,
  setup distribution, table/witness size, root of unity, and lookup table.
* `Cslib.Crypto.Protocols.Plookup.IsValidKZGAlgebraicRep`,
  `Cslib.Crypto.Protocols.Plookup.IsPlookupAGMCheat`,
  `Cslib.Crypto.Protocols.Plookup.plookupKZGAGMSoundGame`,
  `Cslib.Crypto.Protocols.Plookup.PlookupKZGAGMSound`: algebraic-prover soundness game and
  asymptotic soundness predicate.
* `Cslib.Crypto.Protocols.Plookup.plookupAGMExtractQSDH`,
  `Cslib.Crypto.Protocols.Plookup.plookupAGMToQSDH`: word-level KZG slot-forgery QSDH extractor and
  strict-PPT reduction to `BonehBoyenSig.QSDHAdversary`.

## Main results

* `Cslib.Crypto.Protocols.Plookup.plookupKZGAGMSound_of_qsdhHard`: asymptotic AGM soundness of
  KZG-compiled Plookup under `BonehBoyenSig.QSDHHard` (the inverse-order escape term
  `(4 * d + 3 * tSrs + 8) / q` is negligible because `BonehBoyenSig.qsdhGuessGen` witnesses
  superpolynomial group order under `QSDHHard`).
* `Cslib.Crypto.Protocols.Plookup.succProbability_plookupKZGAGMSoundGame_le`: concrete soundness
  bound combining `plookupKZG_escape_prob_le`, the `4 / 2 ^ n` challenge-sampling hop via
  `sampleExp`, and the QSDH advantage of `plookupAGMToQSDH`.
* `Cslib.Crypto.Protocols.Plookup.isPPT_plookupAGMToQSDH`: strict-PPT witness for
  `plookupAGMToQSDH`.
-/

public section

namespace Cslib.Crypto.Protocols.Plookup

open Cslib.Crypto Cslib.Crypto.Protocols.KZG Cslib.Crypto.PairingGroupFamily
open Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.BonehBoyenSig Cslib.Probability
open Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

section Interface

/-- Public word-level input passed to an algebraic KZG-Plookup prover. -/
structure PlookupKZGPublicInput (P : PairingGroupFamily) where
  /-- Pairing group description. -/
  desc : P.G₀.Desc
  /-- Encoded `G₀` SRS powers `[G₀, τ • G₀, …, τ ^ tSrs • G₀]`. -/
  g0Powers : List (List Bool)
  /-- Encoded `G₁` generator `G₁`. -/
  g1Gen : List Bool
  /-- Encoded `G₁` trapdoor element `τ • G₁`. -/
  g1Tau : List Bool
  /-- Witness degree index (subgroup size `d + 2`). -/
  d : ℕ
  /-- Subgroup generator modulo `P.G₀.order desc`. -/
  ω : ℕ
  /-- Public lookup table values of length `d + 2`. -/
  table : List ℕ

/-- Bit-string encoding of `PlookupKZGPublicInput`. -/
enc_structure encPlookupKZGPublicInput (P : PairingGroupFamily) : PlookupKZGPublicInput P where
  desc : P.G₀.encDesc, g0Powers : (encList encBits), g1Gen : encBits, g1Tau : encBits,
  d : encNat, ω : encNat, table : (encList encNat)

/-- Round-1 output of an algebraic Plookup prover: commitments and SRS-basis coefficient vectors
for `(f, h₁, h₂)`, plus prover state carried to round 2. -/
structure PlookupAlgCommit₁ where
  /-- Commitment to witness polynomial `f`. -/
  commF : List Bool
  /-- Candidate SRS coefficients for `f`. -/
  coeffsF : List ℕ
  /-- Commitment to sorted half `h₁`. -/
  commH₁ : List Bool
  /-- Candidate SRS coefficients for `h₁`. -/
  coeffsH₁ : List ℕ
  /-- Commitment to sorted half `h₂`. -/
  commH₂ : List Bool
  /-- Candidate SRS coefficients for `h₂`. -/
  coeffsH₂ : List ℕ
  /-- Internal prover state passed to subsequent rounds. -/
  state : List Bool

/-- Bit-string encoding of `PlookupAlgCommit₁`. -/
enc_structure encPlookupAlgCommit₁ : PlookupAlgCommit₁ where
  commF : encBits, coeffsF : (encList encNat), commH₁ : encBits, coeffsH₁ : (encList encNat),
  commH₂ : encBits, coeffsH₂ : (encList encNat), state : encBits

/-- Round-2 output of an algebraic Plookup prover: commitment and SRS-basis coefficients for the
grand-product polynomial `Z`, plus state carried to round 3. -/
structure PlookupAlgCommit₂ where
  /-- Commitment to grand-product polynomial `Z`. -/
  commZ : List Bool
  /-- Candidate SRS coefficients for `Z`. -/
  coeffsZ : List ℕ
  /-- Internal prover state passed to subsequent rounds. -/
  state : List Bool

/-- Bit-string encoding of `PlookupAlgCommit₂`. -/
enc_structure encPlookupAlgCommit₂ : PlookupAlgCommit₂ where
  commZ : encBits, coeffsZ : (encList encNat), state : encBits

/-- Round-3 output of an algebraic Plookup prover: commitment and SRS-basis coefficients for the
quotient polynomial `Q`, plus state carried to round 4. -/
structure PlookupAlgCommit₃ where
  /-- Commitment to quotient polynomial `Q`. -/
  commQ : List Bool
  /-- Candidate SRS coefficients for `Q`. -/
  coeffsQ : List ℕ
  /-- Internal prover state passed to the opening round. -/
  state : List Bool

/-- Bit-string encoding of `PlookupAlgCommit₃`. -/
enc_structure encPlookupAlgCommit₃ : PlookupAlgCommit₃ where
  commQ : encBits, coeffsQ : (encList encNat), state : encBits

/-- Input encoding for round 1 of an algebraic Plookup prover. -/
abbrev encPlookupAGMIn₁ (P : PairingGroupFamily) :
    ℕ × PlookupKZGPublicInput P ↪ List Bool :=
  encProd encUnary (encPlookupKZGPublicInput P)

/-- Input encoding for round 2 of an algebraic Plookup prover. -/
abbrev encPlookupAGMIn₂ (P : PairingGroupFamily) :
    ℕ × PlookupKZGPublicInput P × List Bool × ℕ × ℕ ↪ List Bool :=
  encProd encUnary (encProd (encPlookupKZGPublicInput P) (encProd encBits (encProd encNat encNat)))

/-- Input encoding for round 3 of an algebraic Plookup prover. -/
abbrev encPlookupAGMIn₃ (P : PairingGroupFamily) :
    ℕ × PlookupKZGPublicInput P × List Bool × ℕ × ℕ × ℕ ↪ List Bool :=
  encProd encUnary
    (encProd (encPlookupKZGPublicInput P)
      (encProd encBits (encProd encNat (encProd encNat encNat))))

/-- Input encoding for round 4 (opening proofs) of an algebraic Plookup prover. -/
abbrev encPlookupAGMIn₄ (P : PairingGroupFamily) :
    ℕ × PlookupKZGPublicInput P × List Bool × ℕ × ℕ × ℕ × ℕ ↪ List Bool :=
  encProd encUnary
    (encProd (encPlookupKZGPublicInput P)
      (encProd encBits (encProd encNat (encProd encNat (encProd encNat encNat)))))

/-- Four-round word-level algebraic prover for KZG-compiled Plookup. -/
structure PlookupKZGAlgebraicProver (P : PairingGroupFamily) where
  /-- Round 1: commit to `(f, h₁, h₂)` along with SRS-basis coefficient vectors. -/
  commit₁ : ℕ → PlookupKZGPublicInput P → ProbComp PlookupAlgCommit₁
  /-- Round 2: given challenges `(β, γ)`, commit to `Z` along with SRS-basis coefficients. -/
  commit₂ : ℕ → PlookupKZGPublicInput P → List Bool → ℕ → ℕ → ProbComp PlookupAlgCommit₂
  /-- Round 3: given challenge `v`, commit to `Q` along with SRS-basis coefficients. -/
  commit₃ : ℕ → PlookupKZGPublicInput P → List Bool → ℕ → ℕ → ℕ → ProbComp PlookupAlgCommit₃
  /-- Round 4: given evaluation challenge `ζ`, produce all 10 KZG openings and evaluations. -/
  openProof :
    ℕ → PlookupKZGPublicInput P → List Bool → ℕ → ℕ → ℕ → ℕ → ProbComp PlookupOpenWords

/-- Uniform strict-PPT complexity predicate for all four rounds of `PlookupKZGAlgebraicProver`. -/
structure PlookupKZGAlgebraicProver.IsPPT {P : PairingGroupFamily}
    (prover : PlookupKZGAlgebraicProver P) : Prop where
  /-- Round 1 runs in uniform strict PPT. -/
  commit₁_ppt : IsPPTOn (encPlookupAGMIn₁ P) encPlookupAlgCommit₁
    (fun x => prover.commit₁ x.1 x.2)
  /-- Round 2 runs in uniform strict PPT. -/
  commit₂_ppt : IsPPTOn (encPlookupAGMIn₂ P) encPlookupAlgCommit₂
    (fun x => prover.commit₂ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
  /-- Round 3 runs in uniform strict PPT. -/
  commit₃_ppt : IsPPTOn (encPlookupAGMIn₃ P) encPlookupAlgCommit₃
    (fun x => prover.commit₃ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
  /-- Round 4 runs in uniform strict PPT. -/
  openProof_ppt : IsPPTOn (encPlookupAGMIn₄ P) encPlookupOpenWords
    (fun x => prover.openProof x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)

/-- Specification of a KZG-compiled Plookup instance family over pairing group family `P`. -/
structure PlookupKZGSpec (P : PairingGroupFamily) where
  /-- SRS degree bound at security parameter `n`. -/
  tSrs : ℕ → ℕ
  /-- Group-parameter generator at security parameter `n`. -/
  setup : ℕ → PMF P.G₀.Desc
  /-- Witness vector size index `d n` (subgroup size `d n + 2`). -/
  d : ℕ → ℕ
  /-- Primitive `(d n + 2)`-th root of unity modulo `P.G₀.order desc`. -/
  ω : ℕ → P.G₀.Desc → ℕ
  /-- Public lookup table list of length `d n + 2`. -/
  table : ℕ → P.G₀.Desc → List ℕ
  /-- Polynomial bound on the SRS degree `tSrs`. -/
  tSrs_poly : Cslib.PolynomiallyBounded tSrs
  /-- Witness degree index `d` is computable in unary polynomial time. -/
  d_ppt : ComputableInPolyTime d encUnary encUnary
  /-- Subgroup generator `ω` is computable in polynomial time. -/
  ω_ppt : ComputableInPolyTime (fun p : ℕ × P.G₀.Desc => ω p.1 p.2)
    (encProd encUnary P.G₀.encDesc) encNat
  /-- Public table `table` is computable in polynomial time. -/
  table_ppt : ComputableInPolyTime (fun p : ℕ × P.G₀.Desc => table p.1 p.2)
    (encProd encUnary P.G₀.encDesc) (encList encNat)
  /-- SRS accommodates degree `d + 1` interpolants (`d n + 1 ≤ tSrs n`). -/
  d_le_tSrs : ∀ n, d n + 1 ≤ tSrs n
  /-- On every supported group description, `(ω n desc : ZMod q)` is a primitive
  `(d n + 2)`-th root of unity. -/
  isPrimitiveRoot_ω : ∀ n desc, desc ∈ (setup n).support →
    IsPrimitiveRoot (ω n desc : ZMod (P.G₀.order desc)) (d n + 2)
  /-- On every supported group description, `table n desc` has length `d n + 2`. -/
  table_length : ∀ n desc, desc ∈ (setup n).support → (table n desc).length = d n + 2

end Interface

section GameAndVerifier

/-- Validity of a candidate SRS-basis representation `coeffs` for a commitment word `comm`:
rejects coefficient vectors exceeding length `tSrs + 1` as well as mismatches with the MSM over
`powers`. -/
@[expose] def IsValidKZGAlgebraicRep (P : PairingGroupFamily) (desc : P.G₀.Desc) (tSrs : ℕ)
    (powers : List (List Bool)) (comm : List Bool) (coeffs : List ℕ) : Prop :=
  coeffs.length ≤ tSrs + 1 ∧ comm = P.G₀.groupMsmWord desc coeffs powers

theorem isValidKZGAlgebraicRep_iff (P : PairingGroupFamily) (desc : P.G₀.Desc) (tSrs : ℕ)
    (powers : List (List Bool)) (comm : List Bool) (coeffs : List ℕ) :
    IsValidKZGAlgebraicRep P desc tSrs powers comm coeffs ↔
      coeffs.length ≤ tSrs + 1 ∧ comm = P.G₀.groupMsmWord desc coeffs powers :=
  Iff.rfl

/-- All five prover commitments carry valid degree-bounded SRS-basis representations. -/
@[expose] def IsValidPlookupAlgCommits (P : PairingGroupFamily) (desc : P.G₀.Desc) (tSrs : ℕ)
    (powers : List (List Bool)) (c₁ : PlookupAlgCommit₁) (c₂ : PlookupAlgCommit₂)
    (c₃ : PlookupAlgCommit₃) : Prop :=
  IsValidKZGAlgebraicRep P desc tSrs powers c₁.commF c₁.coeffsF ∧
    IsValidKZGAlgebraicRep P desc tSrs powers c₁.commH₁ c₁.coeffsH₁ ∧
    IsValidKZGAlgebraicRep P desc tSrs powers c₁.commH₂ c₁.coeffsH₂ ∧
    IsValidKZGAlgebraicRep P desc tSrs powers c₂.commZ c₂.coeffsZ ∧
    IsValidKZGAlgebraicRep P desc tSrs powers c₃.commQ c₃.coeffsQ

/-- Public lookup table vector `Fin (spec.d n + 2) → ZMod (P.G₀.order desc)`. -/
@[expose] def plookupTableVec {P : PairingGroupFamily} (spec : PlookupKZGSpec P) (n : ℕ)
    (desc : P.G₀.Desc) : Fin (spec.d n + 2) → ZMod (P.G₀.order desc) :=
  fun k => ((spec.table n desc).getD k.val 0 : ZMod (P.G₀.order desc))

/-- Extract the 10 field evaluations from word-level openings `PlookupOpenWords`. -/
@[expose] def plookupOpenWordsToEvals (q : ℕ) (op : PlookupOpenWords) :
    PlookupEvaluations (ZMod q) :=
  ⟨op.slotF.val, op.slotT.val, op.slotTShift.val, op.slotH₁.val, op.slotH₁Shift.val,
    op.slotH₂.val, op.slotH₂Shift.val, op.slotZ.val, op.slotZShift.val, op.slotQ.val⟩

/-- Word-level Lagrange interpolation coefficients (truncated to `d + 2` entries) for the public
lookup table over the `(d + 2)`-th roots of unity generated by `spec.ω n desc`. -/
def plookupTableInterpCoeffs (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (n : ℕ) (desc : P.G₀.Desc) : List ℕ :=
  let q := P.G₀.order desc
  let d := spec.d n
  let ω := spec.ω n desc
  let nodes := (List.range (d + 2)).map fun k => Turing.MultiTapeTM.powMod q ω k
  let ptsYs := nodes.zip (spec.table n desc)
  (PairingGroupFamily.interpPolyMod q ptsYs).take (d + 2)

/-- Soundness winning predicate for `plookupKZGAGMSoundGame`: all algebraic representations are
valid, all 10 KZG openings and the Plookup subgroup identity check verify, and the committed
witness polynomial `fPoly` evaluates outside the lookup table at some witness node. -/
@[expose] noncomputable def IsPlookupAGMCheat (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (n : ℕ) (desc : P.G₀.Desc) (τ : ZMod (P.G₀.order desc)) (c₁ : PlookupAlgCommit₁)
    (β γ : ZMod (P.G₀.order desc)) (c₂ : PlookupAlgCommit₂) (v : ZMod (P.G₀.order desc))
    (c₃ : PlookupAlgCommit₃) (ζ : ZMod (P.G₀.order desc)) (op : PlookupOpenWords) : Prop :=
  let q := P.G₀.order desc
  let tSrs := spec.tSrs n
  let d := spec.d n
  let ω : ZMod q := spec.ω n desc
  let srs := KZGSRS.setup P desc tSrs τ
  let tPoly := plookupInterp d ω (plookupTableVec spec n desc)
  let comms : PlookupCommitments (List Bool) :=
    ⟨c₁.commF, P.G₀.encode desc (kzgCommit srs tPoly), c₁.commH₁, c₁.commH₂, c₂.commZ, c₃.commQ⟩
  let evals := plookupOpenWordsToEvals q op
  let fPoly := Polynomial.ofNatCoeffList q c₁.coeffsF
  IsValidPlookupAlgCommits P desc tSrs (P.G₀.powerTable desc tSrs τ) c₁ c₂ c₃ ∧
    IsValidEncodedPlookupOpenings P desc tSrs τ comms (spec.ω n desc) ζ.val op ∧
    plookupCheckLHS d ω β γ v ζ evals = (op.slotQ.val : ZMod q) * (ζ ^ (d + 2) - 1) ∧
    ∃ i : Fin (d + 1), Polynomial.eval (ω ^ i.val) fPoly ∉ Set.range (plookupTableVec spec n desc)

theorem not_isPlookupAGMCheat_of_not_isValidKZGAlgebraicRep {P : PairingGroupFamily}
    {spec : PlookupKZGSpec P} {n : ℕ} {desc : P.G₀.Desc} {τ : ZMod (P.G₀.order desc)}
    {c₁ : PlookupAlgCommit₁} {β γ : ZMod (P.G₀.order desc)} {c₂ : PlookupAlgCommit₂}
    {v : ZMod (P.G₀.order desc)} {c₃ : PlookupAlgCommit₃} {ζ : ZMod (P.G₀.order desc)}
    {op : PlookupOpenWords}
    (hbad : ¬ (IsValidKZGAlgebraicRep P desc (spec.tSrs n)
        (P.G₀.powerTable desc (spec.tSrs n) τ) c₁.commF c₁.coeffsF ∧
      IsValidKZGAlgebraicRep P desc (spec.tSrs n)
        (P.G₀.powerTable desc (spec.tSrs n) τ) c₁.commH₁ c₁.coeffsH₁ ∧
      IsValidKZGAlgebraicRep P desc (spec.tSrs n)
        (P.G₀.powerTable desc (spec.tSrs n) τ) c₁.commH₂ c₁.coeffsH₂ ∧
      IsValidKZGAlgebraicRep P desc (spec.tSrs n)
        (P.G₀.powerTable desc (spec.tSrs n) τ) c₂.commZ c₂.coeffsZ ∧
      IsValidKZGAlgebraicRep P desc (spec.tSrs n)
        (P.G₀.powerTable desc (spec.tSrs n) τ) c₃.commQ c₃.coeffsQ)) :
    ¬ IsPlookupAGMCheat P spec n desc τ c₁ β γ c₂ v c₃ ζ op := by
  intro hcheat
  exact hbad hcheat.1

/-- Soundness game for KZG-compiled Plookup against a four-round algebraic prover. -/
noncomputable def plookupKZGAGMSoundGame (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupKZGAlgebraicProver P) (n : ℕ) : Game := do
  let desc ← spec.setup n
  let τ ← Cslib.Probability.PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  let pub : PlookupKZGPublicInput P :=
    ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (P.G₁.generator desc),
      P.G₁.encode desc (τ • P.G₁.generator desc), spec.d n, spec.ω n desc, spec.table n desc⟩
  let c₁ ← (prover.commit₁ n pub).eval
  let β ← Cslib.Probability.PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  let γ ← Cslib.Probability.PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  let c₂ ← (prover.commit₂ n pub c₁.state β.val γ.val).eval
  let v ← Cslib.Probability.PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  let c₃ ← (prover.commit₃ n pub c₂.state β.val γ.val v.val).eval
  let ζ ← Cslib.Probability.PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  let op ← (prover.openProof n pub c₃.state β.val γ.val v.val ζ.val).eval
  pure (@decide (IsPlookupAGMCheat P spec n desc τ c₁ β γ c₂ v c₃ ζ op) (Classical.propDecidable _))

/-- Asymptotic soundness of KZG-compiled Plookup in the algebraic-prover model: every strict-PPT
four-round algebraic prover has negligible cheating probability. -/
def PlookupKZGAGMSound (P : PairingGroupFamily) (spec : PlookupKZGSpec P) : Prop :=
  ∀ prover : PlookupKZGAlgebraicProver P, prover.IsPPT →
    Negligible fun n => (plookupKZGAGMSoundGame P spec prover n).succProbability

end GameAndVerifier

section Reduction

/-- Word-level QSDH trapdoor extractor from a single forged KZG opening slot whose algebraic
commitment coefficients are `coeffs`. Uses `P.G₀.evalPowers` so no well-formedness invariant on
`inp.powers` is required for `ComputableInPolyTime`. -/
noncomputable def plookupAGMExtractSlot (P : PairingGroupFamily)
    (inp : QSDHInput P) (coeffs : List ℕ) (z : ℕ) (slot : PlookupSlotWord) :
    Option (ℕ × List Bool) :=
  let q := P.G₀.order inp.desc
  let divRes := polyDivLinear q (PrimeOrderGroupFamily.negModNat q z) coeffs
  if slot.val % q == divRes.2 % q then
    none
  else
    let c := (q - z % q) % q
    let invDiff := PrimeOrderGroupFamily.extractNat q divRes.2 1 slot.val 0
    let honestProof := P.G₀.evalPowers (P.G₀.elemLenBound inp.desc) inp.desc divRes.1 inp.powers
    let negHonest := P.G₀.smul (inp.desc, q - 1, honestProof)
    let diffProof := P.G₀.add (inp.desc, slot.proof, negHonest)
    some (c, P.G₀.smul (inp.desc, invDiff, diffProof))

/-- Extract a QSDH solution from a cheating algebraic-prover transcript by scanning the 10
Plookup KZG opening slots in the exact order of `plookupKZGExtract`. -/
noncomputable def plookupAGMExtractQSDH (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (n : ℕ) (inp : QSDHInput P) (c₁ : PlookupAlgCommit₁)
    (c₂ : PlookupAlgCommit₂) (c₃ : PlookupAlgCommit₃) (ζ : ℕ) (op : PlookupOpenWords) :
    Option (ℕ × List Bool) :=
  let q := P.G₀.order inp.desc
  let coeffsT := plookupTableInterpCoeffs P spec n inp.desc
  let z := ζ % q
  let zs := (spec.ω n inp.desc * ζ) % q
  (plookupAGMExtractSlot P inp c₁.coeffsF z op.slotF).or
    ((plookupAGMExtractSlot P inp coeffsT z op.slotT).or
      ((plookupAGMExtractSlot P inp coeffsT zs op.slotTShift).or
        ((plookupAGMExtractSlot P inp c₁.coeffsH₁ z op.slotH₁).or
          ((plookupAGMExtractSlot P inp c₁.coeffsH₁ zs op.slotH₁Shift).or
            ((plookupAGMExtractSlot P inp c₁.coeffsH₂ z op.slotH₂).or
              ((plookupAGMExtractSlot P inp c₁.coeffsH₂ zs op.slotH₂Shift).or
                ((plookupAGMExtractSlot P inp c₂.coeffsZ z op.slotZ).or
                  ((plookupAGMExtractSlot P inp c₂.coeffsZ zs op.slotZShift).or
                    (plookupAGMExtractSlot P inp c₃.coeffsQ z op.slotQ)))))))))

/-- Strict-PPT reduction from an algebraic KZG-Plookup prover to `BonehBoyenSig.QSDHAdversary`,
sampling the four verifier challenges via `P.G₀.sampleExp` and running
`plookupAGMExtractQSDH`. -/
noncomputable def plookupAGMToQSDH (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupKZGAlgebraicProver P) : QSDHAdversary P :=
  fun n inp => do
    let q := P.G₀.order inp.desc
    let pub : PlookupKZGPublicInput P :=
      ⟨inp.desc, inp.powers, P.G₁.encode inp.desc (P.G₁.generator inp.desc), inp.uWord,
        spec.d n, spec.ω n inp.desc, spec.table n inp.desc⟩
    let c₁ ← prover.commit₁ n pub
    let β ← P.G₀.sampleExp n inp.desc
    let γ ← P.G₀.sampleExp n inp.desc
    let c₂ ← prover.commit₂ n pub c₁.state (β % q) (γ % q)
    let v ← P.G₀.sampleExp n inp.desc
    let c₃ ← prover.commit₃ n pub c₂.state (β % q) (γ % q) (v % q)
    let ζ ← P.G₀.sampleExp n inp.desc
    let op ← prover.openProof n pub c₃.state (β % q) (γ % q) (v % q) (ζ % q)
    pure ((plookupAGMExtractQSDH P spec n inp c₁ c₂ c₃ (ζ % q) op).getD (0, []))

@[local fun_prop]
private theorem computableInPolyTime_plookupTableInterpCoeffs (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) :
    ComputableInPolyTime (fun x : ℕ × QSDHInput P =>
        plookupTableInterpCoeffs P spec x.1 x.2.desc)
      (encProd encUnary (encQSDHInput P)) (encList encNat) := by
  let encIn := encProd encUnary (encQSDHInput P)
  have hn : ComputableInPolyTime (fun x : ℕ × QSDHInput P => x.1) encIn encUnary := by fun_prop
  have hdesc : ComputableInPolyTime (fun x : ℕ × QSDHInput P => x.2.desc)
      encIn P.G₀.encDesc := by realize_ppt
  have hd : ComputableInPolyTime (fun x : ℕ × QSDHInput P => spec.d x.1) encIn encUnary :=
    spec.d_ppt.comp hn
  have hlen : ComputableInPolyTime (fun x : ℕ × QSDHInput P => spec.d x.1 + 2) encIn encUnary :=
    hd.unary_add' (.const 2)
  have hrange : ComputableInPolyTime (fun x : ℕ × QSDHInput P => List.range (spec.d x.1 + 2))
      encIn (encList encUnary) := ComputableInPolyTime.range.comp hlen
  have hq : ComputableInPolyTime (fun x : ℕ × QSDHInput P => P.G₀.order x.2.desc)
      encIn encNat := P.G₀.computableInPolyTime_order.comp hdesc
  have hω : ComputableInPolyTime (fun x : ℕ × QSDHInput P => spec.ω x.1 x.2.desc)
      encIn encNat := spec.ω_ppt.comp (hn.prod hdesc)
  have htab : ComputableInPolyTime (fun x : ℕ × QSDHInput P => spec.table x.1 x.2.desc)
      encIn (encList encNat) := spec.table_ppt.comp (hn.prod hdesc)
  have hnodes : ComputableInPolyTime
      (fun x : ℕ × QSDHInput P =>
        (List.range (spec.d x.1 + 2)).map fun k => powMod (P.G₀.order x.2.desc)
          (spec.ω x.1 x.2.desc) k)
      encIn (encList encNat) := by
    refine ComputableInPolyTime.mapWith
      (encP := encProd encNat encNat) (encA := encUnary) (encB := encNat)
      (f := fun p : (ℕ × ℕ) × ℕ => powMod p.1.1 p.1.2 p.2) ?_ (hq.prod hω) hrange
    exact computableInPolyTime_powMod (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
  have hptsYs : ComputableInPolyTime
      (fun x : ℕ × QSDHInput P =>
        ((List.range (spec.d x.1 + 2)).map fun k =>
          powMod (P.G₀.order x.2.desc) (spec.ω x.1 x.2.desc) k).zip (spec.table x.1 x.2.desc))
      encIn encEvalPointList :=
    (ComputableInPolyTime.zip encNat encNat).comp (hnodes.prod htab)
  have hinterp := PairingGroupFamily.computableInPolyTime_interpPolyMod P hdesc hptsYs
  exact ComputableInPolyTime.listTakeWithInput hinterp hlen

@[local fun_prop]
private theorem computableInPolyTime_plookupAGMExtractSlot (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun x : QSDHInput P × List ℕ × ℕ × PlookupSlotWord =>
        plookupAGMExtractSlot P x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encProd (encQSDHInput P) (encProd (encList encNat) (encProd encNat encPlookupSlotWord)))
      (encOption (encProd encNat encBits)) := by
  let encIn :=
    encProd (encQSDHInput P) (encProd (encList encNat) (encProd encNat encPlookupSlotWord))
  have hdesc : ComputableInPolyTime
      (fun x : QSDHInput P × List ℕ × ℕ × PlookupSlotWord => x.1.desc) encIn P.G₀.encDesc := by
    realize_ppt
  have hq : ComputableInPolyTime
      (fun x : QSDHInput P × List ℕ × ℕ × PlookupSlotWord => P.G₀.order x.1.desc) encIn encNat :=
    P.G₀.computableInPolyTime_order.comp hdesc
  have hcoeffs : ComputableInPolyTime
      (fun x : QSDHInput P × List ℕ × ℕ × PlookupSlotWord => x.2.1)
      encIn (encList encNat) := by realize_ppt
  have hz : ComputableInPolyTime
      (fun x : QSDHInput P × List ℕ × ℕ × PlookupSlotWord => x.2.2.1) encIn encNat := by
    realize_ppt
  have hm : ComputableInPolyTime
      (fun x : QSDHInput P × List ℕ × ℕ × PlookupSlotWord =>
        PrimeOrderGroupFamily.negModNat (P.G₀.order x.1.desc) x.2.2.1)
      encIn encNat :=
    PrimeOrderGroupFamily.computableInPolyTime_negModNat hq hz
  have hdiv := computableInPolyTime_polyDivLinear hq hm hcoeffs
  have hdiv1 : ComputableInPolyTime
      (fun x : QSDHInput P × List ℕ × ℕ × PlookupSlotWord =>
        (polyDivLinear (P.G₀.order x.1.desc)
          (PrimeOrderGroupFamily.negModNat (P.G₀.order x.1.desc) x.2.2.1) x.2.1).1)
      encIn (encList encNat) :=
    hdiv.fst'
  have hdiv2 : ComputableInPolyTime
      (fun x : QSDHInput P × List ℕ × ℕ × PlookupSlotWord =>
        (polyDivLinear (P.G₀.order x.1.desc)
          (PrimeOrderGroupFamily.negModNat (P.G₀.order x.1.desc) x.2.2.1) x.2.1).2)
      encIn encNat :=
    hdiv.snd'
  have hcap := computableInPolyTime_elemLenBound P.G₀ hdesc
  have hslotProof : ComputableInPolyTime
      (fun x : QSDHInput P × List ℕ × ℕ × PlookupSlotWord => x.2.2.2.proof)
      encIn encBits := by realize_ppt
  have hpowers : ComputableInPolyTime
      (fun x : QSDHInput P × List ℕ × ℕ × PlookupSlotWord => x.1.powers)
      encIn (encList encBits) := by realize_ppt
  have hqSub : ComputableInPolyTime
      (fun x : QSDHInput P × List ℕ × ℕ × PlookupSlotWord => P.G₀.order x.1.desc - 1)
      encIn encNat := by realize_ppt
  have heval' : ComputableInPolyTime
      (fun x : QSDHInput P × List ℕ × ℕ × PlookupSlotWord =>
        P.G₀.evalPowers (P.G₀.elemLenBound x.1.desc) x.1.desc
          (polyDivLinear (P.G₀.order x.1.desc)
            (PrimeOrderGroupFamily.negModNat (P.G₀.order x.1.desc) x.2.2.1) x.2.1).1
          x.1.powers)
      encIn encBits :=
    P.G₀.computableInPolyTime_evalPowers hcap hdesc hdiv1 hpowers
  have hnegHonest := P.G₀.computableInPolyTime_smul.comp (hdesc.prod (hqSub.prod heval'))
  have hdiffProof := P.G₀.computableInPolyTime_add.comp (hdesc.prod (hslotProof.prod hnegHonest))
  have hslotVal : ComputableInPolyTime
      (fun x : QSDHInput P × List ℕ × ℕ × PlookupSlotWord => x.2.2.2.val) encIn encNat := by
    realize_ppt
  have hinv : ComputableInPolyTime
      (fun x : QSDHInput P × List ℕ × ℕ × PlookupSlotWord =>
        PrimeOrderGroupFamily.extractNat (P.G₀.order x.1.desc)
          (polyDivLinear (P.G₀.order x.1.desc)
            (PrimeOrderGroupFamily.negModNat (P.G₀.order x.1.desc) x.2.2.1) x.2.1).2
          1 x.2.2.2.val 0)
      encIn encNat :=
    P.G₀.computableInPolyTime_extractNat hdesc hdiv2 (.const 1) hslotVal (.const 0)
  have hresWord := P.G₀.computableInPolyTime_smul.comp (hdesc.prod (hinv.prod hdiffProof))
  have hc : ComputableInPolyTime
      (fun x : QSDHInput P × List ℕ × ℕ × PlookupSlotWord =>
        (P.G₀.order x.1.desc - x.2.2.1 % P.G₀.order x.1.desc) % P.G₀.order x.1.desc)
      encIn encNat := by realize_ppt
  have hsomeNatBits : ComputableInPolyTime (fun p : ℕ × List Bool => some p)
      (encProd encNat encBits) (encOption (encProd encNat encBits)) := by realize_ppt
  have hnone : ComputableInPolyTime
      (fun _ : QSDHInput P × List ℕ × ℕ × PlookupSlotWord => (none : Option (ℕ × List Bool)))
      encIn (encOption (encProd encNat encBits)) := by realize_ppt
  have hcond : ComputableInPolyTime
      (fun x : QSDHInput P × List ℕ × ℕ × PlookupSlotWord =>
        x.2.2.2.val % P.G₀.order x.1.desc ==
          (polyDivLinear (P.G₀.order x.1.desc)
            (PrimeOrderGroupFamily.negModNat (P.G₀.order x.1.desc) x.2.2.1) x.2.1).2 %
          P.G₀.order x.1.desc)
      encIn encBool := by realize_ppt
  unfold plookupAGMExtractSlot
  exact ComputableInPolyTime.ite hcond hnone (hsomeNatBits.comp (hc.prod hresWord))

@[local fun_prop]
private theorem computableInPolyTime_optionOr {α β : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {f g : α → Option β}
    (hf : ComputableInPolyTime f enc (encOption encB))
    (hg : ComputableInPolyTime g enc (encOption encB)) :
    ComputableInPolyTime (fun x => (f x).or (g x)) enc (encOption encB) := by
  realize_ppt [Option.or]

@[local fun_prop]
private theorem computableInPolyTime_plookupAGMExtractQSDH (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) :
    ComputableInPolyTime
      (fun x : ℕ × QSDHInput P × PlookupAlgCommit₁ × PlookupAlgCommit₂ ×
          PlookupAlgCommit₃ × ℕ × PlookupOpenWords =>
        plookupAGMExtractQSDH P spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
          x.2.2.2.2.2.1 x.2.2.2.2.2.2)
      (encProd encUnary
        (encProd (encQSDHInput P)
          (encProd encPlookupAlgCommit₁
            (encProd encPlookupAlgCommit₂
              (encProd encPlookupAlgCommit₃ (encProd encNat encPlookupOpenWords))))))
      (encOption (encProd encNat encBits)) := by
  let encIn := encProd encUnary
    (encProd (encQSDHInput P)
      (encProd encPlookupAlgCommit₁
        (encProd encPlookupAlgCommit₂
          (encProd encPlookupAlgCommit₃ (encProd encNat encPlookupOpenWords)))))
  have hn : ComputableInPolyTime
      (fun x : ℕ × QSDHInput P × PlookupAlgCommit₁ × PlookupAlgCommit₂ ×
          PlookupAlgCommit₃ × ℕ × PlookupOpenWords => x.1)
      encIn encUnary := by realize_ppt
  have hinp : ComputableInPolyTime
      (fun x : ℕ × QSDHInput P × PlookupAlgCommit₁ × PlookupAlgCommit₂ ×
          PlookupAlgCommit₃ × ℕ × PlookupOpenWords => x.2.1)
      encIn (encQSDHInput P) := by realize_ppt
  have hdesc : ComputableInPolyTime
      (fun x : ℕ × QSDHInput P × PlookupAlgCommit₁ × PlookupAlgCommit₂ ×
          PlookupAlgCommit₃ × ℕ × PlookupOpenWords => x.2.1.desc)
      encIn P.G₀.encDesc := by realize_ppt
  have hq : ComputableInPolyTime
      (fun x : ℕ × QSDHInput P × PlookupAlgCommit₁ × PlookupAlgCommit₂ ×
          PlookupAlgCommit₃ × ℕ × PlookupOpenWords => P.G₀.order x.2.1.desc)
      encIn encNat := P.G₀.computableInPolyTime_order.comp hdesc
  have hω : ComputableInPolyTime (fun x => spec.ω x.1 x.2.1.desc) encIn encNat :=
    spec.ω_ppt.comp (ComputableInPolyTime.prod hn hdesc)
  have hinterp : ComputableInPolyTime
      (fun x : ℕ × QSDHInput P × PlookupAlgCommit₁ × PlookupAlgCommit₂ ×
          PlookupAlgCommit₃ × ℕ × PlookupOpenWords =>
        plookupTableInterpCoeffs P spec x.1 x.2.1.desc)
      encIn (encList encNat) :=
    (computableInPolyTime_plookupTableInterpCoeffs P spec).comp (hn.prod hinp)
  have hz : ComputableInPolyTime
      (fun x : ℕ × QSDHInput P × PlookupAlgCommit₁ × PlookupAlgCommit₂ ×
          PlookupAlgCommit₃ × ℕ × PlookupOpenWords => x.2.2.2.2.2.1 % P.G₀.order x.2.1.desc)
      encIn encNat := by realize_ppt
  have hzs : ComputableInPolyTime
      (fun x : ℕ × QSDHInput P × PlookupAlgCommit₁ × PlookupAlgCommit₂ ×
          PlookupAlgCommit₃ × ℕ × PlookupOpenWords =>
        (spec.ω x.1 x.2.1.desc * x.2.2.2.2.2.1) % P.G₀.order x.2.1.desc)
      encIn encNat := by realize_ppt
  realize_ppt [plookupAGMExtractQSDH]

private noncomputable def plookupAGMStage2 (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupKZGAlgebraicProver P)
    (s : (ℕ × QSDHInput P) × PlookupKZGPublicInput P ×
      PlookupAlgCommit₁ × ℕ × ℕ × PlookupAlgCommit₂) : ProbComp (ℕ × List Bool) := do
  let q := P.G₀.order s.1.2.desc
  let v ← P.G₀.sampleExp s.1.1 s.1.2.desc
  let c₃ ← prover.commit₃ s.1.1 s.2.1 s.2.2.2.2.2.state
    (s.2.2.2.1 % q) (s.2.2.2.2.1 % q) (v % q)
  let ζ ← P.G₀.sampleExp s.1.1 s.1.2.desc
  let op ← prover.openProof s.1.1 s.2.1 c₃.state
    (s.2.2.2.1 % q) (s.2.2.2.2.1 % q) (v % q) (ζ % q)
  pure ((plookupAGMExtractQSDH P spec s.1.1 s.1.2 s.2.2.1 s.2.2.2.2.2 c₃ (ζ % q) op).getD (0, []))

private theorem isPPTOn_plookupAGM_stage2 (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupKZGAlgebraicProver P) (hprover : prover.IsPPT) :
    IsPPTOn
      (encProd (encProd encUnary (encQSDHInput P))
        (encProd (encPlookupKZGPublicInput P)
          (encProd encPlookupAlgCommit₁ (encProd encNat (encProd encNat encPlookupAlgCommit₂)))))
      (encProd encNat encBits)
      (plookupAGMStage2 P spec prover) := by
  unfold plookupAGMStage2
  let encS :=
    encProd (encProd encUnary (encQSDHInput P))
      (encProd (encPlookupKZGPublicInput P)
        (encProd encPlookupAlgCommit₁ (encProd encNat (encProd encNat encPlookupAlgCommit₂))))
  let encV := encProd encS encNat
  let encC₃ := encProd encV encPlookupAlgCommit₃
  let encζ := encProd encC₃ encNat
  let encOp := encProd encζ encPlookupOpenWords
  have hn_S : ComputableInPolyTime
      (fun s : (ℕ × QSDHInput P) × PlookupKZGPublicInput P ×
          PlookupAlgCommit₁ × ℕ × ℕ × PlookupAlgCommit₂ => s.1.1) encS encUnary := by realize_ppt
  have hinp_S : ComputableInPolyTime
      (fun s : (ℕ × QSDHInput P) × PlookupKZGPublicInput P ×
          PlookupAlgCommit₁ × ℕ × ℕ × PlookupAlgCommit₂ => s.1.2) encS (encQSDHInput P) := by
    realize_ppt
  have hpub_S : ComputableInPolyTime
      (fun s : (ℕ × QSDHInput P) × PlookupKZGPublicInput P ×
          PlookupAlgCommit₁ × ℕ × ℕ × PlookupAlgCommit₂ => s.2.1)
      encS (encPlookupKZGPublicInput P) := by realize_ppt
  have hc₁_S : ComputableInPolyTime
      (fun s : (ℕ × QSDHInput P) × PlookupKZGPublicInput P ×
          PlookupAlgCommit₁ × ℕ × ℕ × PlookupAlgCommit₂ => s.2.2.1)
      encS encPlookupAlgCommit₁ := by realize_ppt
  have hβ_S : ComputableInPolyTime
      (fun s : (ℕ × QSDHInput P) × PlookupKZGPublicInput P ×
          PlookupAlgCommit₁ × ℕ × ℕ × PlookupAlgCommit₂ => s.2.2.2.1) encS encNat := by
    realize_ppt
  have hγ_S : ComputableInPolyTime
      (fun s : (ℕ × QSDHInput P) × PlookupKZGPublicInput P ×
          PlookupAlgCommit₁ × ℕ × ℕ × PlookupAlgCommit₂ => s.2.2.2.2.1) encS encNat := by
    realize_ppt
  have hc₂_S : ComputableInPolyTime
      (fun s : (ℕ × QSDHInput P) × PlookupKZGPublicInput P ×
          PlookupAlgCommit₁ × ℕ × ℕ × PlookupAlgCommit₂ => s.2.2.2.2.2)
      encS encPlookupAlgCommit₂ := by realize_ppt
  have hdesc_S : ComputableInPolyTime
      (fun s : (ℕ × QSDHInput P) × PlookupKZGPublicInput P ×
          PlookupAlgCommit₁ × ℕ × ℕ × PlookupAlgCommit₂ => s.1.2.desc)
      encS P.G₀.encDesc := by realize_ppt
  have hq_S := P.G₀.computableInPolyTime_order.comp hdesc_S
  have hmodNat : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 % p.2)
      (encProd encNat encNat) encNat := by realize_ppt
  have hβmod_S := hmodNat.comp (hβ_S.prod hq_S)
  have hγmod_S := hmodNat.comp (hγ_S.prod hq_S)
  have hstate₂ : ComputableInPolyTime (fun c : PlookupAlgCommit₂ => c.state)
      encPlookupAlgCommit₂ encBits := by realize_ppt
  have hstate₃ : ComputableInPolyTime (fun c : PlookupAlgCommit₃ => c.state)
      encPlookupAlgCommit₃ encBits := by realize_ppt
  have hgetD : ComputableInPolyTime (fun o : Option (ℕ × List Bool) => o.getD (0, []))
      (encOption (encProd encNat encBits)) (encProd encNat encBits) := by realize_ppt
  have hpV := P.G₀.isPPTOn_sampleExp hn_S hdesc_S
  have fV := ComputableInPolyTime.fst encS encNat
  have hv_V := ComputableInPolyTime.snd encS encNat
  have hn_V := hn_S.comp fV
  have hinp_V := hinp_S.comp fV
  have hpub_V := hpub_S.comp fV
  have hc₁_V := hc₁_S.comp fV
  have hc₂_V := hc₂_S.comp fV
  have hβmod_V := hβmod_S.comp fV
  have hγmod_V := hγmod_S.comp fV
  have hq_V := hq_S.comp fV
  have hdesc_V := hdesc_S.comp fV
  have hvmod_V := hmodNat.comp (hv_V.prod hq_V)
  have hpC₃ := hprover.commit₃_ppt.preprocess
    (hn_V.prod (hpub_V.prod ((hstate₂.comp hc₂_V).prod
      (hβmod_V.prod (hγmod_V.prod hvmod_V)))))
  have fC₃ := ComputableInPolyTime.fst encV encPlookupAlgCommit₃
  have hc₃_C₃ := ComputableInPolyTime.snd encV encPlookupAlgCommit₃
  have hn_C₃ := hn_V.comp fC₃
  have hinp_C₃ := hinp_V.comp fC₃
  have hpub_C₃ := hpub_V.comp fC₃
  have hc₁_C₃ := hc₁_V.comp fC₃
  have hc₂_C₃ := hc₂_V.comp fC₃
  have hβmod_C₃ := hβmod_V.comp fC₃
  have hγmod_C₃ := hγmod_V.comp fC₃
  have hvmod_C₃ := hvmod_V.comp fC₃
  have hq_C₃ := hq_V.comp fC₃
  have hdesc_C₃ := hdesc_V.comp fC₃
  have hpζ := P.G₀.isPPTOn_sampleExp hn_C₃ hdesc_C₃
  have fζ := ComputableInPolyTime.fst encC₃ encNat
  have hζ_ζ := ComputableInPolyTime.snd encC₃ encNat
  have hn_ζ := hn_C₃.comp fζ
  have hinp_ζ := hinp_C₃.comp fζ
  have hpub_ζ := hpub_C₃.comp fζ
  have hc₁_ζ := hc₁_C₃.comp fζ
  have hc₂_ζ := hc₂_C₃.comp fζ
  have hc₃_ζ := hc₃_C₃.comp fζ
  have hβmod_ζ := hβmod_C₃.comp fζ
  have hγmod_ζ := hγmod_C₃.comp fζ
  have hvmod_ζ := hvmod_C₃.comp fζ
  have hq_ζ := hq_C₃.comp fζ
  have hζmod_ζ := hmodNat.comp (hζ_ζ.prod hq_ζ)
  have hpOp := hprover.openProof_ppt.preprocess
    (hn_ζ.prod (hpub_ζ.prod ((hstate₃.comp hc₃_ζ).prod
      (hβmod_ζ.prod (hγmod_ζ.prod (hvmod_ζ.prod hζmod_ζ))))))
  have fOp := ComputableInPolyTime.fst encζ encPlookupOpenWords
  have hop_Op := ComputableInPolyTime.snd encζ encPlookupOpenWords
  have hout : ComputableInPolyTime
      (fun pair =>
        (plookupAGMExtractQSDH P spec pair.1.1.1.1.1.1 pair.1.1.1.1.1.2
          pair.1.1.1.1.2.2.1 pair.1.1.1.1.2.2.2.2.2 pair.1.1.2
          (pair.1.2 % P.G₀.order pair.1.1.1.1.1.2.desc) pair.2).getD (0, []))
      (encProd (encProd encC₃ encNat) encPlookupOpenWords) (encProd encNat encBits) := by
    exact hgetD.comp
      ((computableInPolyTime_plookupAGMExtractQSDH P spec).comp
        ((hn_ζ.comp fOp).prod ((hinp_ζ.comp fOp).prod ((hc₁_ζ.comp fOp).prod
          ((hc₂_ζ.comp fOp).prod ((hc₃_ζ.comp fOp).prod
            ((hζmod_ζ.comp fOp).prod hop_Op)))))))
  refine hpV.bind_with ?_
  refine hpC₃.bind_with ?_
  refine hpζ.bind_with ?_
  refine hpOp.bind_with ?_
  exact hout.isPPTOn

/-- The reduction `plookupAGMToQSDH` runs in uniform strict PPT whenever the underlying algebraic
prover does. -/
theorem isPPT_plookupAGMToQSDH (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupKZGAlgebraicProver P) (hprover : prover.IsPPT) :
    (plookupAGMToQSDH P spec prover).IsPPT := by
  let encStep₀ := encProd encUnary (encQSDHInput P)
  let encPub := encProd encStep₀ (encPlookupKZGPublicInput P)
  let encC₁ := encProd encPub encPlookupAlgCommit₁
  let encβ := encProd encC₁ encNat
  let encγ := encProd encβ encNat
  let encC₂ := encProd encγ encPlookupAlgCommit₂
  have hpub : ComputableInPolyTime
      (fun x : ℕ × QSDHInput P =>
        (⟨x.2.desc, x.2.powers, P.G₁.encode x.2.desc (P.G₁.generator x.2.desc), x.2.uWord,
          spec.d x.1, spec.ω x.1 x.2.desc, spec.table x.1 x.2.desc⟩ : PlookupKZGPublicInput P))
      encStep₀ (encPlookupKZGPublicInput P) := by
    have hg₁Gen := P.G₁.computableInPolyTime_encode_generator (enc := encStep₀)
      (d := fun x : ℕ × QSDHInput P => x.2.desc) (by realize_ppt)
    have hd : ComputableInPolyTime (fun x : ℕ × QSDHInput P => spec.d x.1) encStep₀ encNat :=
      ComputableInPolyTime.unary_to_binary.comp (spec.d_ppt.comp (by fun_prop))
    have hω : ComputableInPolyTime (fun x : ℕ × QSDHInput P => spec.ω x.1 x.2.desc)
        encStep₀ encNat :=
      spec.ω_ppt.comp (ComputableInPolyTime.prod (by fun_prop) (by realize_ppt))
    have htab : ComputableInPolyTime
        (fun x : ℕ × QSDHInput P => spec.table x.1 x.2.desc) encStep₀ (encList encNat) :=
      spec.table_ppt.comp (ComputableInPolyTime.prod (by fun_prop) (by realize_ppt))
    realize_ppt
  have hstate₁ : ComputableInPolyTime (fun c : PlookupAlgCommit₁ => c.state)
      encPlookupAlgCommit₁ encBits := by realize_ppt
  have hmodNat : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 % p.2)
      (encProd encNat encNat) encNat := by realize_ppt
  have hn₀ : ComputableInPolyTime (fun x : ℕ × QSDHInput P => x.1) encStep₀ encUnary :=
    ComputableInPolyTime.fst encUnary (encQSDHInput P)
  have hinp₀ : ComputableInPolyTime (fun x : ℕ × QSDHInput P => x.2)
      encStep₀ (encQSDHInput P) :=
    ComputableInPolyTime.snd encUnary (encQSDHInput P)
  have hdesc₀ : ComputableInPolyTime (fun x : ℕ × QSDHInput P => x.2.desc)
      encStep₀ P.G₀.encDesc := by realize_ppt
  have hq₀ := P.G₀.computableInPolyTime_order.comp hdesc₀
  have hid₀ : ComputableInPolyTime (fun x : ℕ × QSDHInput P => x) encStep₀ encStep₀ := by
    realize_ppt
  have hpre0 : ComputableInPolyTime
      (fun x : ℕ × QSDHInput P =>
        (x, (⟨x.2.desc, x.2.powers, P.G₁.encode x.2.desc (P.G₁.generator x.2.desc), x.2.uWord,
          spec.d x.1, spec.ω x.1 x.2.desc, spec.table x.1 x.2.desc⟩ : PlookupKZGPublicInput P)))
      encStep₀ encPub :=
    hid₀.prod hpub
  have fPub₀ := ComputableInPolyTime.fst encStep₀ (encPlookupKZGPublicInput P)
  have hpub_Pub := ComputableInPolyTime.snd encStep₀ (encPlookupKZGPublicInput P)
  have hn_Pub := hn₀.comp fPub₀
  have hinp_Pub := hinp₀.comp fPub₀
  have hdesc_Pub := hdesc₀.comp fPub₀
  have hq_Pub := hq₀.comp fPub₀
  have hpC₁ := hprover.commit₁_ppt.preprocess (hn_Pub.prod hpub_Pub)
  have fC₁ := ComputableInPolyTime.fst encPub encPlookupAlgCommit₁
  have hc₁_C₁ := ComputableInPolyTime.snd encPub encPlookupAlgCommit₁
  have hn_C₁ := hn_Pub.comp fC₁
  have hinp_C₁ := hinp_Pub.comp fC₁
  have hpub_C₁ := hpub_Pub.comp fC₁
  have hdesc_C₁ := hdesc_Pub.comp fC₁
  have hq_C₁ := hq_Pub.comp fC₁
  have hpβ := P.G₀.isPPTOn_sampleExp hn_C₁ hdesc_C₁
  have fβ := ComputableInPolyTime.fst encC₁ encNat
  have hβ_β := ComputableInPolyTime.snd encC₁ encNat
  have hn_β := hn_C₁.comp fβ
  have hinp_β := hinp_C₁.comp fβ
  have hpub_β := hpub_C₁.comp fβ
  have hc₁_β := hc₁_C₁.comp fβ
  have hdesc_β := hdesc_C₁.comp fβ
  have hq_β := hq_C₁.comp fβ
  have hpγ := P.G₀.isPPTOn_sampleExp hn_β hdesc_β
  have fγ := ComputableInPolyTime.fst encβ encNat
  have hγ_γ := ComputableInPolyTime.snd encβ encNat
  have hn_γ := hn_β.comp fγ
  have hinp_γ := hinp_β.comp fγ
  have hpub_γ := hpub_β.comp fγ
  have hc₁_γ := hc₁_β.comp fγ
  have hβ_γ := hβ_β.comp fγ
  have hdesc_γ := hdesc_β.comp fγ
  have hq_γ := hq_β.comp fγ
  have hβmod_γ := hmodNat.comp (hβ_γ.prod hq_γ)
  have hγmod_γ := hmodNat.comp (hγ_γ.prod hq_γ)
  have hpC₂ := hprover.commit₂_ppt.preprocess
    (hn_γ.prod (hpub_γ.prod ((hstate₁.comp hc₁_γ).prod (hβmod_γ.prod hγmod_γ))))
  have fC₂ := ComputableInPolyTime.fst encγ encPlookupAlgCommit₂
  have hc₂_C₂ := ComputableInPolyTime.snd encγ encPlookupAlgCommit₂
  have hn_C₂ := hn_γ.comp fC₂
  have hinp_C₂ := hinp_γ.comp fC₂
  have hpub_C₂ := hpub_γ.comp fC₂
  have hc₁_C₂ := hc₁_γ.comp fC₂
  have hβ_C₂ := hβ_γ.comp fC₂
  have hγ_C₂ := hγ_γ.comp fC₂
  have hpack :=
    (hn_C₂.prod hinp_C₂).prod
      (hpub_C₂.prod (hc₁_C₂.prod (hβ_C₂.prod (hγ_C₂.prod hc₂_C₂))))
  let stage1 : (ℕ × QSDHInput P) × PlookupKZGPublicInput P → ProbComp (ℕ × List Bool) :=
    fun s => do
      let q := P.G₀.order s.1.2.desc
      let c₁ ← prover.commit₁ s.1.1 s.2
      let β ← P.G₀.sampleExp s.1.1 s.1.2.desc
      let γ ← P.G₀.sampleExp s.1.1 s.1.2.desc
      let c₂ ← prover.commit₂ s.1.1 s.2 c₁.state (β % q) (γ % q)
      plookupAGMStage2 P spec prover (s.1, s.2, c₁, β, γ, c₂)
  change IsPPTOn encStep₀ (encProd encNat encBits)
    (fun x : ℕ × QSDHInput P =>
      stage1 (x, (⟨x.2.desc, x.2.powers,
        P.G₁.encode x.2.desc (P.G₁.generator x.2.desc), x.2.uWord,
        spec.d x.1, spec.ω x.1 x.2.desc, spec.table x.1 x.2.desc⟩ : PlookupKZGPublicInput P)))
  refine IsPPTOn.preprocess ?_ hpre0
  refine hpC₁.bind_with ?_
  refine hpβ.bind_with ?_
  refine hpγ.bind_with ?_
  refine hpC₂.bind_with ?_
  exact (isPPTOn_plookupAGM_stage2 P spec prover hprover).preprocess hpack

end Reduction

section SoundnessProof

private theorem ofNatCoeffList_take_of_natDegree_lt {q : ℕ} (l : List ℕ) {m : ℕ}
    (hdeg : (Polynomial.ofNatCoeffList q l).natDegree < m) :
    Polynomial.ofNatCoeffList q (l.take m) = Polynomial.ofNatCoeffList q l := by
  ext i
  rw [Polynomial.ofNatCoeffList, Polynomial.ofNatCoeffList, List.map_take,
    Polynomial.coeff_ofCoeffList, Polynomial.coeff_ofCoeffList]
  by_cases hi : i < m
  · simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  · have hge : m ≤ i := Nat.le_of_not_lt hi
    have hlen : (List.map (Nat.cast : ℕ → ZMod q) (l.take m)).length ≤ i := by
      simp only [List.length_map, List.length_take]
      exact (Nat.min_le_left _ _).trans hge
    have hcoeff0 : (Polynomial.ofNatCoeffList q l).coeff i = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg hge)
    rw [← List.map_take, List.getD_eq_default _ _ hlen]
    simpa [Polynomial.ofNatCoeffList, Polynomial.coeff_ofCoeffList] using hcoeff0.symm

private theorem natDegree_ofNatCoeffList_le {q : ℕ} {l : List ℕ} {d : ℕ} (hlen : l.length ≤ d + 1) :
    (Polynomial.ofNatCoeffList q l).natDegree ≤ d := by
  refine (Polynomial.natDegree_ofCoeffList_le _).trans ?_
  simp only [List.length_map]
  omega

private theorem evalCoeffList_natCast_eq_sum {q : ℕ} (l : List ℕ) (x : ZMod q) :
    ∀ N, l.length ≤ N →
      Polynomial.evalCoeffList x (l.map Nat.cast) =
        ∑ i ∈ Finset.range N, (l.getD i 0 : ZMod q) * x ^ i := by
  induction l with
  | nil =>
    intro N _
    simp
  | cons a l ih =>
    intro N hN
    cases N with
    | zero => simp at hN
    | succ N =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hN
      rw [List.map_cons, Polynomial.evalCoeffList_cons, ih N hN, Finset.sum_range_succ']
      simp [Finset.mul_sum, mul_left_comm, pow_succ', add_comm]

private theorem powerTable_eq_ofFn (P : PairingGroupFamily) (desc : P.G₀.Desc) (tSrs : ℕ)
    (τ : ZMod (P.G₀.order desc)) :
    P.G₀.powerTable desc tSrs τ =
      List.ofFn fun i : Fin (tSrs + 1) => P.G₀.encode desc (τ ^ i.val • P.G₀.generator desc) := by
  refine List.ext_getElem ?_ ?_
  · simp [P.G₀.length_powerTable]
  · intro i hi1 _
    rw [P.G₀.getElem_powerTable desc tSrs τ (by simpa [P.G₀.length_powerTable] using hi1),
      List.getElem_ofFn]

private theorem groupMsmWord_powerTable_eq_kzgCommit (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (tSrs : ℕ) (τ : ZMod (P.G₀.order desc)) {coeffs : List ℕ} (hlen : coeffs.length ≤ tSrs + 1) :
    P.G₀.groupMsmWord desc coeffs (P.G₀.powerTable desc tSrs τ) =
      P.G₀.encode desc
        (kzgCommit (KZGSRS.setup P desc tSrs τ)
          (Polynomial.ofNatCoeffList (P.G₀.order desc) coeffs)) := by
  let q := P.G₀.order desc
  have hdeg : (Polynomial.ofNatCoeffList q coeffs).natDegree ≤ tSrs :=
    natDegree_ofNatCoeffList_le hlen
  rw [powerTable_eq_ofFn, P.G₀.groupMsmWord_ofFn_nat, kzgCommit_setup hdeg]
  congr 1
  simp_rw [smul_smul, ← Finset.sum_smul]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => (coeffs.getD i 0 : ZMod q) * τ ^ i),
    Polynomial.ofNatCoeffList, Polynomial.eval_ofCoeffList,
    evalCoeffList_natCast_eq_sum coeffs τ (tSrs + 1) hlen]

private theorem polyDivLinear_negModNat_spec (P : PairingGroupFamily) (desc : P.G₀.Desc) (z : ℕ)
    (coeffs : List ℕ) :
    let q := P.G₀.order desc
    let res := polyDivLinear q (PrimeOrderGroupFamily.negModNat q z) coeffs
    Polynomial.ofNatCoeffList q res.1 =
        kzgQuotient (Polynomial.ofNatCoeffList q coeffs) (z : ZMod q) ∧
      (res.2 : ZMod q) = (Polynomial.ofNatCoeffList q coeffs).eval (z : ZMod q) := by
  intro q res
  have hq : 0 < q := (P.G₀.prime_order desc).pos
  have hpoly := ofCoeffList_polyDivLinear (m := PrimeOrderGroupFamily.negModNat q z) hq coeffs
  rw [PrimeOrderGroupFamily.negModNat_natCast, map_neg, ← sub_eq_add_neg] at hpoly
  have heval : (res.2 : ZMod q) = (Polynomial.ofNatCoeffList q coeffs).eval (z : ZMod q) := by
    have h := congrArg (Polynomial.eval (z : ZMod q)) hpoly
    simpa [Polynomial.ofNatCoeffList] using h.symm
  refine ⟨mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero (z : ZMod q)) ?_, heval⟩
  rw [kzgQuotient_mul_X_sub_C, ← heval]
  simpa [Polynomial.ofNatCoeffList, mul_comm] using eq_sub_of_add_eq hpoly.symm

private theorem plookupTableInterpCoeffs_spec {P : PairingGroupFamily} {spec : PlookupKZGSpec P}
    {n : ℕ} {desc : P.G₀.Desc} (hdesc : desc ∈ (spec.setup n).support) :
    (plookupTableInterpCoeffs P spec n desc).length ≤ spec.tSrs n + 1 ∧
      Polynomial.ofNatCoeffList (P.G₀.order desc) (plookupTableInterpCoeffs P spec n desc) =
        plookupInterp (spec.d n) (spec.ω n desc : ZMod (P.G₀.order desc))
          (plookupTableVec spec n desc) := by
  let q := P.G₀.order desc
  let d := spec.d n
  let ω : ZMod q := spec.ω n desc
  have hω := spec.isPrimitiveRoot_ω n desc hdesc
  have htlen := spec.table_length n desc hdesc
  have hq0 : q ≠ 0 := (P.G₀.prime_order desc).ne_zero
  have hlenTake : (plookupTableInterpCoeffs P spec n desc).length ≤ spec.tSrs n + 1 := by
    unfold plookupTableInterpCoeffs
    exact (List.length_take_le _ _).trans (by have := spec.d_le_tSrs n; omega)
  refine ⟨hlenTake, ?_⟩
  let nodes := (List.range (d + 2)).map fun k => Turing.MultiTapeTM.powMod q (spec.ω n desc) k
  let ptsYs := nodes.zip (spec.table n desc)
  have hnodesLen : nodes.length = d + 2 := by simp [nodes]
  have hptsLen : ptsYs.length = d + 2 := by simp [ptsYs, nodes, htlen, d]
  have hfst : ptsYs.map Prod.fst = nodes := List.map_fst_zip (by rw [hnodesLen, htlen])
  have hnodup : (ptsYs.map fun p : ℕ × ℕ => (p.1 : ZMod q)).Nodup := by
    have hmap : ptsYs.map (fun p : ℕ × ℕ => (p.1 : ZMod q)) =
        (List.range (d + 2)).map fun k => ω ^ k := by
      rw [show (fun p : ℕ × ℕ => (p.1 : ZMod q)) = (Nat.cast : ℕ → ZMod q) ∘ Prod.fst from rfl,
        ← List.map_map, hfst, List.map_map]
      refine List.map_congr_left fun k _ => Turing.MultiTapeTM.natCast_powMod hq0 _ k
    rw [hmap, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    simp only [List.mem_range] at ha hb
    exact hω.pow_inj ha hb hab
  let tPoly := plookupInterp d ω (plookupTableVec spec n desc)
  let yFn : ZMod q → ZMod q := fun x =>
    ∑ k : Fin (d + 2), if x = ω ^ k.val then plookupTableVec spec n desc k else 0
  have hy : ∀ p ∈ ptsYs, yFn (p.1 : ZMod q) = (p.2 : ZMod q) := by
    intro p hp
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp
    rw [← hget]
    have hkl : k < d + 2 := by omega
    simp only [yFn, ptsYs, nodes, List.getElem_zip, List.getElem_map, List.getElem_range]
    rw [show ((Turing.MultiTapeTM.powMod q (spec.ω n desc) k : ℕ) : ZMod q) = ω ^ k from
      Turing.MultiTapeTM.natCast_powMod hq0 _ k, Finset.sum_eq_single ⟨k, hkl⟩]
    · simp [plookupTableVec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (htlen ▸ hkl)]
    · intro j _ hjk
      have hne : ω ^ k ≠ ω ^ j.val := fun h => hjk (Fin.ext (hω.pow_inj hkl j.isLt h).symm)
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have hinterp := PairingGroupFamily.ofNatCoeffList_interpPolyMod (q := q) hnodup yFn hy
  have hS : (ptsYs.map fun p : ℕ × ℕ => (p.1 : ZMod q)).toFinset =
      Finset.image (plookupNodes d ω) Finset.univ := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp
      have hkl : k < d + 2 := by omega
      refine ⟨⟨k, hkl⟩, ?_⟩
      rw [← hget]
      dsimp only [ptsYs, nodes]
      simp only [List.getElem_zip, List.getElem_map, List.getElem_range, plookupNodes_apply]
      exact (Turing.MultiTapeTM.natCast_powMod hq0 _ k).symm
    · rintro ⟨k, hk⟩
      refine ⟨(nodes[k.val]'(by rw [hnodesLen]; exact k.isLt),
          (spec.table n desc)[k.val]'(by rw [htlen]; exact k.isLt)), ?_, ?_⟩
      · exact List.mem_iff_getElem.mpr ⟨k.val, by omega, by simp [ptsYs]⟩
      · rw [← hk, plookupNodes_apply]
        dsimp only [nodes]
        rw [List.getElem_map, List.getElem_range]
        exact Turing.MultiTapeTM.natCast_powMod hq0 _ k.val
  have heqI : Polynomial.ofNatCoeffList q (interpPolyMod q ptsYs) = tPoly := by
    calc Polynomial.ofNatCoeffList q (interpPolyMod q ptsYs)
        = _root_.Lagrange.interpolate
            (ptsYs.map fun p : ℕ × ℕ => (p.1 : ZMod q)).toFinset id yFn := hinterp
      _ = _root_.Lagrange.interpolate
            (ptsYs.map fun p : ℕ × ℕ => (p.1 : ZMod q)).toFinset
            id (fun x => tPoly.eval (id x)) := by
          refine _root_.Lagrange.interpolate_eq_of_values_eq_on _ _ fun z hz => ?_
          rw [hS, Finset.mem_image] at hz
          obtain ⟨k, _, rfl⟩ := hz
          rw [id_eq]
          dsimp only [yFn, tPoly]
          rw [Finset.sum_eq_single k]
          · simp only [plookupNodes_apply, ↓reduceIte]
            exact (eval_plookupInterp hω _ k).symm
          · intro j _ hjk
            have hne : (ω ^ k.val : ZMod q) ≠ ω ^ j.val := fun h => hjk (by
              apply plookupNodes_injective hω
              simpa only [plookupNodes_apply] using h.symm)
            simp [hne]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ _))
      _ = tPoly := by
          refine (_root_.Lagrange.eq_interpolate (f := tPoly)
            Function.injective_id.injOn ?_).symm
          by_cases ht0 : tPoly = 0
          · simp [ht0]
          · rw [Polynomial.degree_eq_natDegree ht0, List.toFinset_card_of_nodup hnodup,
              List.length_map, hptsLen]
            exact_mod_cast lt_of_le_of_lt (natDegree_plookupInterp_le _) (by omega : d + 1 < d + 2)
  unfold plookupTableInterpCoeffs
  have hdegT : (Polynomial.ofNatCoeffList q (interpPolyMod q ptsYs)).natDegree < d + 2 := by
    rw [heqI]
    exact lt_of_le_of_lt (natDegree_plookupInterp_le _) (by omega)
  rw [ofNatCoeffList_take_of_natDegree_lt _ hdegT, heqI]

private theorem evalPowers_kzgOpenSingle_eq (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (tSrs : ℕ) (τ : ZMod (P.G₀.order desc)) {coeffs : List ℕ} (hlen : coeffs.length ≤ tSrs + 1)
    (z : ℕ) :
    let q := P.G₀.order desc
    let divRes := polyDivLinear q (PrimeOrderGroupFamily.negModNat q z) coeffs
    P.G₀.evalPowers (P.G₀.elemLenBound desc) desc divRes.1 (P.G₀.powerTable desc tSrs τ) =
      P.G₀.encode desc (kzgOpenSingle (KZGSRS.setup P desc tSrs τ)
        (Polynomial.ofNatCoeffList q coeffs) (z : ZMod q)).proof := by
  intro q divRes
  have hdivLen : divRes.1.length ≤ tSrs + 1 := (polyDivLinear_quot_length_le coeffs).trans hlen
  have hpowLen : divRes.1.length ≤ (P.G₀.powerTable desc tSrs τ).length := by
    simpa [P.G₀.length_powerTable] using hdivLen
  have heval := P.G₀.evalPowers_eq_encode (P.G₀.elemLenBound desc) desc
    (P.G₀.length_encode_le_elemLenBound desc) divRes.1 (P.G₀.powerTable desc tSrs τ)
    τ (P.G₀.generator desc) hpowLen fun i hi => by
      rw [P.G₀.getElem_powerTable desc tSrs τ (lt_of_lt_of_le hi hpowLen)]
  rw [heval]
  congr 1
  have hspec := (polyDivLinear_negModNat_spec P desc z coeffs).1
  have hquotDeg :
      (kzgQuotient (Polynomial.ofNatCoeffList q coeffs) (z : ZMod q)).natDegree ≤ tSrs := by
    rw [← hspec]
    exact natDegree_ofNatCoeffList_le hdivLen
  rw [kzgOpenSingle, kzgCommit_setup hquotDeg, ← hspec]
  simp only [Polynomial.ofNatCoeffList, Polynomial.eval_ofCoeffList]
  rfl

private theorem plookupAGMExtractSlot_eq_of_forged (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (tSrs : ℕ) (τ : ZMod (P.G₀.order desc)) {coeffs : List ℕ} (hlen : coeffs.length ≤ tSrs + 1)
    (zNat : ℕ) (slot : PlookupSlotWord) {π : P.G₀.Carrier desc}
    (hproof : slot.proof = P.G₀.encode desc π) :
    ((plookupAGMExtractSlot P
        ⟨desc, P.G₀.powerTable desc tSrs τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩
        coeffs zNat slot).isSome ↔
      (plookupForgedSlotExtract (KZGSRS.setup P desc tSrs τ)
        (Polynomial.ofNatCoeffList (P.G₀.order desc) coeffs) (zNat : ZMod (P.G₀.order desc))
        (slot.val : ZMod (P.G₀.order desc)) π).isSome) ∧
    ∀ z w, plookupForgedSlotExtract (KZGSRS.setup P desc tSrs τ)
        (Polynomial.ofNatCoeffList (P.G₀.order desc) coeffs) (zNat : ZMod (P.G₀.order desc))
        (slot.val : ZMod (P.G₀.order desc)) π = some (z, w) →
      ∃ c wWord, plookupAGMExtractSlot P
          ⟨desc, P.G₀.powerTable desc tSrs τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩
          coeffs zNat slot = some (c, wWord) ∧
        (c : ZMod (P.G₀.order desc)) = -z ∧ wWord = P.G₀.encode desc w := by
  let q := P.G₀.order desc
  let divRes := polyDivLinear q (PrimeOrderGroupFamily.negModNat q zNat) coeffs
  have hq : 0 < q := (P.G₀.prime_order desc).pos
  have hspec := polyDivLinear_negModNat_spec P desc zNat coeffs
  have hremEq : (slot.val % q == divRes.2 % q) = true ↔
      (slot.val : ZMod q) = (Polynomial.ofNatCoeffList q coeffs).eval (zNat : ZMod q) := by
    dsimp only [divRes]
    rw [beq_iff_eq, ← ZMod.natCast_eq_natCast_iff' slot.val _ q, hspec.2]
  constructor
  · unfold plookupAGMExtractSlot plookupForgedSlotExtract
    change (if (slot.val % q == divRes.2 % q) = true then none else _).isSome ↔
      (if (slot.val : ZMod q) = (Polynomial.ofNatCoeffList q coeffs).eval (zNat : ZMod q) then
        none else _).isSome
    by_cases he : (slot.val : ZMod q) = (Polynomial.ofNatCoeffList q coeffs).eval (zNat : ZMod q)
    · have hb : (slot.val % q == divRes.2 % q) = true := hremEq.mpr he
      simp [hb, he]
    · have hb : (slot.val % q == divRes.2 % q) = false :=
        Bool.eq_false_iff.mpr (mt hremEq.mp he)
      simp [hb, he]
  · intro z w hex
    unfold plookupForgedSlotExtract at hex
    by_cases he : (slot.val : ZMod q) = (Polynomial.ofNatCoeffList q coeffs).eval (zNat : ZMod q)
    · simp [q, he] at hex
    · simp only [q, he, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, rfl⟩
      have hb : (slot.val % q == divRes.2 % q) = false :=
        Bool.eq_false_iff.mpr (mt hremEq.mp he)
      unfold plookupAGMExtractSlot
      dsimp only [divRes, q] at hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      refine ⟨(q - zNat % q) % q, _, rfl, ?_, ?_⟩
      · have hle : zNat % q ≤ q := Nat.le_of_lt (Nat.mod_lt zNat hq)
        rw [ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_mod]
        simp
      · have hne : (divRes.2 : ZMod q) ≠ slot.val := fun h => he (hspec.2 ▸ h.symm)
        have hinv : (PrimeOrderGroupFamily.extractNat q divRes.2 1 slot.val 0 : ZMod q) =
            ((Polynomial.ofNatCoeffList q coeffs).eval (zNat : ZMod q) -
              (slot.val : ZMod q))⁻¹ := by
          rw [PrimeOrderGroupFamily.extractNat_cast hne, Nat.cast_one, Nat.cast_zero, sub_zero,
            mul_one, hspec.2]
        rw [evalPowers_kzgOpenSingle_eq P desc tSrs τ hlen zNat, hproof,
          P.G₀.smul_encode, P.G₀.add_encode, P.G₀.smul_encode]
        congr 1
        have hm1 : ((q - 1 : ℕ) : ZMod q) = -1 := by
          rw [Nat.cast_sub (Nat.succ_le_of_lt hq), ZMod.natCast_self, Nat.cast_one, zero_sub]
        rw [hm1, neg_one_smul, ← sub_eq_add_neg, hinv, kzgExtractTrapdoor]

private theorem plookupAGMExtractSlot_or_sound {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {tSrs : ℕ} {τ : ZMod (P.G₀.order desc)}
    {coeffs₁ : List ℕ} (hc₁ : coeffs₁.length ≤ tSrs + 1)
    {zNat₁ : ℕ} {pt₁ : ZMod (P.G₀.order desc)} (hpt₁ : (zNat₁ : ZMod (P.G₀.order desc)) = pt₁)
    {s₁ : PlookupSlotWord} {π₁ : P.G₀.Carrier desc} (hp₁ : s₁.proof = P.G₀.encode desc π₁)
    {restA : Option (ℕ × List Bool)}
    {restK : Option (ZMod (P.G₀.order desc) × P.G₀.Carrier desc)}
    (hrest : ∀ z w, restK = some (z, w) → ∃ c wWord, restA = some (c, wWord) ∧
      (c : ZMod (P.G₀.order desc)) = -z ∧ wWord = P.G₀.encode desc w)
    (z w : _)
    (h : ((plookupForgedSlotExtract (KZGSRS.setup P desc tSrs τ)
        (Polynomial.ofNatCoeffList (P.G₀.order desc) coeffs₁) pt₁
        (s₁.val : ZMod (P.G₀.order desc)) π₁).or restK) = some (z, w)) :
    ∃ c wWord, ((plookupAGMExtractSlot P
        ⟨desc, P.G₀.powerTable desc tSrs τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩
        coeffs₁ zNat₁ s₁).or restA) = some (c, wWord) ∧
      (c : ZMod (P.G₀.order desc)) = -z ∧ wWord = P.G₀.encode desc w := by
  have hslot := plookupAGMExtractSlot_eq_of_forged P desc tSrs τ hc₁ zNat₁ s₁ hp₁
  rw [hpt₁] at hslot
  cases hk : plookupForgedSlotExtract (KZGSRS.setup P desc tSrs τ)
      (Polynomial.ofNatCoeffList (P.G₀.order desc) coeffs₁) pt₁
      (s₁.val : ZMod (P.G₀.order desc)) π₁ with
  | some p =>
    obtain ⟨z', w'⟩ := p
    simp only [hk, Option.some_or, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨c, wWord, ha, hc, hw⟩ := hslot.2 z' w' hk
    exact ⟨c, wWord, by simp [ha], hc, hw⟩
  | none =>
    have ha : plookupAGMExtractSlot P
        ⟨desc, P.G₀.powerTable desc tSrs τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩
        coeffs₁ zNat₁ s₁ = none := by
      rw [← Option.not_isSome_iff_eq_none, hslot.1, hk]
      simp
    simp only [hk, Option.none_or] at h
    simpa [ha] using hrest z w h

/-- Pointwise QSDH extraction correctness: whenever `plookupKZGExtract` extracts a valid KZG
trapdoor `(z, w)` from decoded prover openings and valid-length algebraic representations,
`plookupAGMExtractQSDH` produces a valid QSDH solution `(c, wWord)`. -/
theorem plookupAGMExtractQSDH_sound (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    {n : ℕ} {desc : P.G₀.Desc} (hdesc : desc ∈ (spec.setup n).support)
    (τ : ZMod (P.G₀.order desc)) {c₁ : PlookupAlgCommit₁} {c₂ : PlookupAlgCommit₂}
    {c₃ : PlookupAlgCommit₃} {ζ : ZMod (P.G₀.order desc)} {op : PlookupOpenWords}
    {opens : PlookupOpenings (P.G₀.Carrier desc)}
    (hF : c₁.coeffsF.length ≤ spec.tSrs n + 1)
    (hH₁ : c₁.coeffsH₁.length ≤ spec.tSrs n + 1)
    (hH₂ : c₁.coeffsH₂.length ≤ spec.tSrs n + 1)
    (hZ : c₂.coeffsZ.length ≤ spec.tSrs n + 1)
    (hQ : c₃.coeffsQ.length ≤ spec.tSrs n + 1)
    (hpF : op.slotF.proof = P.G₀.encode desc opens.proofF)
    (hpT : op.slotT.proof = P.G₀.encode desc opens.proofT)
    (hpTS : op.slotTShift.proof = P.G₀.encode desc opens.proofTShift)
    (hpH₁ : op.slotH₁.proof = P.G₀.encode desc opens.proofH₁)
    (hpH₁S : op.slotH₁Shift.proof = P.G₀.encode desc opens.proofH₁Shift)
    (hpH₂ : op.slotH₂.proof = P.G₀.encode desc opens.proofH₂)
    (hpH₂S : op.slotH₂Shift.proof = P.G₀.encode desc opens.proofH₂Shift)
    (hpZ : op.slotZ.proof = P.G₀.encode desc opens.proofZ)
    (hpZS : op.slotZShift.proof = P.G₀.encode desc opens.proofZShift)
    (hpQ : op.slotQ.proof = P.G₀.encode desc opens.proofQ)
    {z : ZMod (P.G₀.order desc)} {w : P.G₀.Carrier desc}
    (hex : plookupKZGExtract (KZGSRS.setup P desc (spec.tSrs n) τ)
        (spec.ω n desc) ζ
        (Polynomial.ofNatCoeffList (P.G₀.order desc) c₁.coeffsF)
        (plookupInterp (spec.d n) (spec.ω n desc) (plookupTableVec spec n desc))
        (Polynomial.ofNatCoeffList (P.G₀.order desc) c₁.coeffsH₁)
        (Polynomial.ofNatCoeffList (P.G₀.order desc) c₁.coeffsH₂)
        (Polynomial.ofNatCoeffList (P.G₀.order desc) c₂.coeffsZ)
        (Polynomial.ofNatCoeffList (P.G₀.order desc) c₃.coeffsQ)
        (plookupOpenWordsToEvals (P.G₀.order desc) op) opens = some (z, w))
    (hτz : τ ≠ z) (hw : w = (τ - z)⁻¹ • P.G₀.generator desc) :
    let inp : QSDHInput P :=
      ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩
    ∃ c wWord, plookupAGMExtractQSDH P spec n inp c₁ c₂ c₃ ζ.val op = some (c, wWord) ∧
      τ + (c : ZMod (P.G₀.order desc)) ≠ 0 ∧
      wWord = P.G₀.encode desc ((τ + (c : ZMod (P.G₀.order desc)))⁻¹ • P.G₀.generator desc) := by
  let q := P.G₀.order desc
  let ω : ZMod q := spec.ω n desc
  have htSpec := plookupTableInterpCoeffs_spec hdesc (P := P) (spec := spec) (n := n)
  have hzCast : ((ζ.val % q : ℕ) : ZMod q) = ζ := by
    rw [ZMod.natCast_mod, ZMod.natCast_zmod_val]
  have hzsCast : (((spec.ω n desc * ζ.val) % q : ℕ) : ZMod q) = ω * ζ := by
    rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
  have stepQ : ∀ z' w',
      plookupForgedSlotExtract (KZGSRS.setup P desc (spec.tSrs n) τ)
        (Polynomial.ofNatCoeffList q c₃.coeffsQ) ζ (op.slotQ.val : ZMod q) opens.proofQ =
          some (z', w') →
      ∃ c wWord, plookupAGMExtractSlot P
          ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩
          c₃.coeffsQ (ζ.val % q) op.slotQ = some (c, wWord) ∧
        (c : ZMod q) = -z' ∧ wWord = P.G₀.encode desc w' := by
    have hslot := plookupAGMExtractSlot_eq_of_forged P desc (spec.tSrs n) τ hQ (ζ.val % q)
      op.slotQ hpQ
    rw [hzCast] at hslot
    exact hslot.2
  have stepZS := plookupAGMExtractSlot_or_sound (τ := τ) hZ hzsCast hpZS stepQ
  have stepZ := plookupAGMExtractSlot_or_sound (τ := τ) hZ hzCast hpZ stepZS
  have stepH₂S := plookupAGMExtractSlot_or_sound (τ := τ) hH₂ hzsCast hpH₂S stepZ
  have stepH₂ := plookupAGMExtractSlot_or_sound (τ := τ) hH₂ hzCast hpH₂ stepH₂S
  have stepH₁S := plookupAGMExtractSlot_or_sound (τ := τ) hH₁ hzsCast hpH₁S stepH₂
  have stepH₁ := plookupAGMExtractSlot_or_sound (τ := τ) hH₁ hzCast hpH₁ stepH₁S
  have stepTS := plookupAGMExtractSlot_or_sound (τ := τ) htSpec.1 hzsCast hpTS stepH₁
  have stepT := plookupAGMExtractSlot_or_sound (τ := τ) htSpec.1 hzCast hpT stepTS
  have stepF := plookupAGMExtractSlot_or_sound (τ := τ) hF hzCast hpF stepT
  rw [← htSpec.2] at hex
  obtain ⟨c, wWord, hexA, hc, hwWord⟩ := stepF z w hex
  refine ⟨c, wWord, hexA, ?_, ?_⟩
  · rw [hc, ← sub_eq_add_neg]
    exact sub_ne_zero.mpr hτz
  · rw [hwWord, hw, hc, ← sub_eq_add_neg]

private theorem finite_support_probComp {α : Type*} (p : ProbComp α) :
    (ProbComp.eval p).support.Finite := by
  rw [ProbComp.support_eval]
  induction p using OracleComp.induction with
  | pure a => simp [OracleComp.support]
  | query_bind q cont ih =>
    have heq : OracleComp.support (PFunctor.FreeM.bind (OracleComp.query q) cont) =
        ⋃ r, (cont r).support := by
      ext b
      change b ∈ OracleComp.supportWith (fun _ => Set.univ)
        (PFunctor.FreeM.bind (OracleComp.query q) cont) ↔ _
      simp [OracleComp.mem_supportWith_freeMBind_iff]
    rw [heq]
    exact Set.finite_iUnion ih

private theorem exists_mem_support_bind_apply_true_le {α : Type*} (p : ProbComp α)
    (k : α → PMF Bool) :
    ∃ a₀ ∈ (ProbComp.eval p).support, ((ProbComp.eval p).bind k) true ≤ (k a₀) true := by
  have hfin := finite_support_probComp p
  have hne : hfin.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := (ProbComp.eval p).support_nonempty
    exact ⟨a, hfin.mem_toFinset.mpr ha⟩
  obtain ⟨a₀, ha₀, hmax⟩ := hfin.toFinset.exists_max_image (fun a => (k a) true) hne
  refine ⟨a₀, hfin.mem_toFinset.mp ha₀, ?_⟩
  rw [PMF.bind_apply]
  calc ∑' a, (ProbComp.eval p) a * (k a) true
      ≤ ∑' a, (ProbComp.eval p) a * (k a₀) true :=
        Cslib.Probability.PMF.tsum_mul_mono_support (ProbComp.eval p) fun a ha =>
          hmax a (hfin.mem_toFinset.mpr ha)
    _ = (∑' a, (ProbComp.eval p) a) * (k a₀) true := ENNReal.tsum_mul_right
    _ = (k a₀) true := by rw [(ProbComp.eval p).tsum_coe, one_mul]

private noncomputable def pubOfSpec (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (n : ℕ) (desc : P.G₀.Desc) (τ : ZMod (P.G₀.order desc)) : PlookupKZGPublicInput P :=
  ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (P.G₁.generator desc),
    P.G₁.encode desc (τ • P.G₁.generator desc), spec.d n, spec.ω n desc, spec.table n desc⟩

private noncomputable def inpOfSpec (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (n : ℕ) (desc : P.G₀.Desc) (τ : ZMod (P.G₀.order desc)) : QSDHInput P :=
  ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩

private def IsQSDHWin (P : PairingGroupFamily) (desc : P.G₀.Desc) (τ : ZMod (P.G₀.order desc))
    (out : Option (ℕ × List Bool)) : Prop :=
  match out with
  | some (c, wWord) =>
    τ + (c : ZMod (P.G₀.order desc)) ≠ 0 ∧
      wWord = P.G₀.encode desc ((τ + (c : ZMod (P.G₀.order desc)))⁻¹ • P.G₀.generator desc)
  | none => False

private noncomputable def isCheatNotQSDH (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (n : ℕ) (desc : P.G₀.Desc) (τ : ZMod (P.G₀.order desc)) (c₁ : PlookupAlgCommit₁)
    (β γ : ZMod (P.G₀.order desc)) (c₂ : PlookupAlgCommit₂) (v : ZMod (P.G₀.order desc))
    (c₃ : PlookupAlgCommit₃) (ζ : ZMod (P.G₀.order desc)) (op : PlookupOpenWords) : Bool :=
  @decide (IsPlookupAGMCheat P spec n desc τ c₁ β γ c₂ v c₃ ζ op ∧
    ¬ IsQSDHWin P desc τ (plookupAGMExtractQSDH P spec n (inpOfSpec P spec n desc τ)
      c₁ c₂ c₃ ζ.val op)) (Classical.propDecidable _)

private noncomputable def decodedOpening {P : PairingGroupFamily} {desc : P.G₀.Desc} {tSrs : ℕ}
    {τ : ZMod (P.G₀.order desc)} {commWord : List Bool} {pt : ZMod (P.G₀.order desc)}
    {slot : PlookupSlotWord} (h : IsValidEncodedKZGSlot P desc tSrs τ commWord pt slot) :
    { π : P.G₀.Carrier desc // slot.proof = P.G₀.encode desc π ∧
      ∀ C, commWord = P.G₀.encode desc C →
        kzgVerifySingle (KZGSRS.setup P desc tSrs τ) C pt (slot.val : ZMod (P.G₀.order desc)) π =
          true } :=
  let C₀ := Classical.choose h
  let hrest := Classical.choose_spec h
  let π₀ := Classical.choose hrest
  let hspec := Classical.choose_spec hrest
  ⟨π₀, hspec.2.1, fun C hC => by
    have hCC₀ : C = C₀ := P.G₀.encode_injective desc (hC.symm.trans hspec.1)
    subst hCC₀
    exact hspec.2.2⟩

private noncomputable def decodedOpeningsOrZero {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {tSrs : ℕ} {τ : ZMod (P.G₀.order desc)} {comms : PlookupCommitments (List Bool)}
    {ω ζ : ℕ} {op : PlookupOpenWords}
    (h : IsValidEncodedPlookupOpenings P desc tSrs τ comms ω ζ op) :
    PlookupOpenings (P.G₀.Carrier desc) :=
  ⟨(decodedOpening h.1).val, (decodedOpening h.2.1).val, (decodedOpening h.2.2.1).val,
    (decodedOpening h.2.2.2.1).val, (decodedOpening h.2.2.2.2.1).val,
    (decodedOpening h.2.2.2.2.2.1).val, (decodedOpening h.2.2.2.2.2.2.1).val,
    (decodedOpening h.2.2.2.2.2.2.2.1).val, (decodedOpening h.2.2.2.2.2.2.2.2.1).val,
    (decodedOpening h.2.2.2.2.2.2.2.2.2).val⟩

private theorem plookupAGM_escape_stage_le (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupKZGAlgebraicProver P) {n : ℕ} {desc : P.G₀.Desc}
    (hdesc : desc ∈ (spec.setup n).support) (τ : ZMod (P.G₀.order desc)) :
    let q := P.G₀.order desc
    let tSrs := spec.tSrs n
    let pub := pubOfSpec P spec n desc τ
    ((prover.commit₁ n pub).eval.bind fun c₁ =>
      (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun β =>
      (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun γ =>
      (prover.commit₂ n pub c₁.state β.val γ.val).eval.bind fun c₂ =>
      (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun v =>
      (prover.commit₃ n pub c₂.state β.val γ.val v.val).eval.bind fun c₃ =>
      (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun ζ =>
      (prover.openProof n pub c₃.state β.val γ.val v.val ζ.val).eval.bind fun op =>
        PMF.pure (isCheatNotQSDH P spec n desc τ c₁ β γ c₂ v c₃ ζ op)) true ≤
      ↑(4 * spec.d n + 3 * tSrs + 8) / (q : ℝ≥0∞) := by
  classical
  intro q tSrs pub
  let d := spec.d n
  let ω : ZMod q := spec.ω n desc
  let srs := KZGSRS.setup P desc tSrs τ
  let tPoly := plookupInterp d ω (plookupTableVec spec n desc)
  obtain ⟨c₁, _, hc₁_le⟩ := exists_mem_support_bind_apply_true_le (prover.commit₁ n pub) _
  refine hc₁_le.trans ?_
  by_cases hvalid₁ :
      IsValidKZGAlgebraicRep P desc tSrs (P.G₀.powerTable desc tSrs τ) c₁.commF c₁.coeffsF ∧
      IsValidKZGAlgebraicRep P desc tSrs (P.G₀.powerTable desc tSrs τ) c₁.commH₁ c₁.coeffsH₁ ∧
      IsValidKZGAlgebraicRep P desc tSrs (P.G₀.powerTable desc tSrs τ) c₁.commH₂ c₁.coeffsH₂ ∧
      ∃ i : Fin (d + 1),
        Polynomial.eval (ω ^ i.val) (Polynomial.ofNatCoeffList q c₁.coeffsF) ∉
          Set.range (plookupTableVec spec n desc)
  · have hc₂ := fun β γ : ZMod q =>
      exists_mem_support_bind_apply_true_le (prover.commit₂ n pub c₁.state β.val γ.val)
        fun c₂ =>
          (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun v =>
          (prover.commit₃ n pub c₂.state β.val γ.val v.val).eval.bind fun c₃ =>
          (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun ζ =>
          (prover.openProof n pub c₃.state β.val γ.val v.val ζ.val).eval.bind fun op =>
            PMF.pure (isCheatNotQSDH P spec n desc τ c₁ β γ c₂ v c₃ ζ op)
    let c₂Star : ZMod q → ZMod q → PlookupAlgCommit₂ := fun β γ => (hc₂ β γ).choose
    have hc₃ := fun β γ v : ZMod q =>
      exists_mem_support_bind_apply_true_le
        (prover.commit₃ n pub (c₂Star β γ).state β.val γ.val v.val)
        fun c₃ =>
          (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun ζ =>
          (prover.openProof n pub c₃.state β.val γ.val v.val ζ.val).eval.bind fun op =>
            PMF.pure (isCheatNotQSDH P spec n desc τ c₁ β γ (c₂Star β γ) v c₃ ζ op)
    let c₃Star : ZMod q → ZMod q → ZMod q → PlookupAlgCommit₃ := fun β γ v => (hc₃ β γ v).choose
    have hop := fun β γ v ζ : ZMod q =>
      exists_mem_support_bind_apply_true_le
        (prover.openProof n pub (c₃Star β γ v).state β.val γ.val v.val ζ.val)
        fun op =>
          PMF.pure (isCheatNotQSDH P spec n desc τ c₁ β γ (c₂Star β γ) v (c₃Star β γ v) ζ op)
    let opStar : PolynomialIOP.GrandProdChallenges (ZMod q) → PlookupOpenWords :=
      fun ch => (hop ch.β ch.γ ch.α ch.ζ).choose
    have hstep2 :
        ((Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun β =>
          (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun γ =>
          (prover.commit₂ n pub c₁.state β.val γ.val).eval.bind fun c₂ =>
          (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun v =>
          (prover.commit₃ n pub c₂.state β.val γ.val v.val).eval.bind fun c₃ =>
          (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun ζ =>
          (prover.openProof n pub c₃.state β.val γ.val v.val ζ.val).eval.bind fun op =>
            PMF.pure (isCheatNotQSDH P spec n desc τ c₁ β γ c₂ v c₃ ζ op)) true ≤
        ((Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun β =>
          (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun γ =>
          (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun v =>
          (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun ζ =>
            PMF.pure (isCheatNotQSDH P spec n desc τ c₁ β γ (c₂Star β γ) v (c₃Star β γ v) ζ
              (opStar ⟨β, γ, v, ζ⟩))) true := by
      rw [PMF.bind_apply]
      refine Cslib.Probability.PMF.tsum_mul_mono_support _ fun β _ => ?_
      rw [PMF.bind_apply]
      refine Cslib.Probability.PMF.tsum_mul_mono_support _ fun γ _ => ?_
      refine (hc₂ β γ).choose_spec.2.trans ?_
      rw [PMF.bind_apply]
      refine Cslib.Probability.PMF.tsum_mul_mono_support _ fun v _ => ?_
      refine (hc₃ β γ v).choose_spec.2.trans ?_
      rw [PMF.bind_apply]
      refine Cslib.Probability.PMF.tsum_mul_mono_support _ fun ζ _ => ?_
      exact (hop β γ v ζ).choose_spec.2
    let equivCh : (ZMod q × ZMod q × ZMod q × ZMod q) ≃
        PolynomialIOP.GrandProdChallenges (ZMod q) :=
      { toFun := fun ⟨β, γ, v, ζ⟩ => ⟨β, γ, v, ζ⟩
        invFun := fun ch => (ch.β, ch.γ, ch.α, ch.ζ)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hchLaw :
        ((Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun β =>
          (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun γ =>
          (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun v =>
          (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun ζ =>
            PMF.pure (isCheatNotQSDH P spec n desc τ c₁ β γ (c₂Star β γ) v (c₃Star β γ v) ζ
              (opStar ⟨β, γ, v, ζ⟩))) =
        (Cslib.Probability.PMF.uniformOfFintype
            (PolynomialIOP.GrandProdChallenges (ZMod q))).bind fun ch =>
          PMF.pure (isCheatNotQSDH P spec n desc τ c₁ ch.β ch.γ (c₂Star ch.β ch.γ) ch.α
            (c₃Star ch.β ch.γ ch.α) ch.ζ (opStar ch)) := by
      calc _ = (Cslib.Probability.PMF.uniformOfFintype
              (ZMod q × ZMod q × ZMod q × ZMod q)).bind fun x =>
            PMF.pure (isCheatNotQSDH P spec n desc τ c₁ x.1 x.2.1 (c₂Star x.1 x.2.1) x.2.2.1
              (c₃Star x.1 x.2.1 x.2.2.1) x.2.2.2 (opStar (equivCh x))) := by
            simp only [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_bind,
              PMF.bind_map, Function.comp_def]
            rfl
        _ = _ := Cslib.Probability.PMF.uniformOfFintype_bind_bijective equivCh.bijective
            fun _ => rfl
    have hmeasure :
        ((Cslib.Probability.PMF.uniformOfFintype
            (PolynomialIOP.GrandProdChallenges (ZMod q))).bind fun ch =>
          PMF.pure (isCheatNotQSDH P spec n desc τ c₁ ch.β ch.γ (c₂Star ch.β ch.γ) ch.α
            (c₃Star ch.β ch.γ ch.α) ch.ζ (opStar ch))) true =
        (Cslib.Probability.PMF.uniformOfFintype
            (PolynomialIOP.GrandProdChallenges (ZMod q))).toOuterMeasure
          {ch | isCheatNotQSDH P spec n desc τ c₁ ch.β ch.γ (c₂Star ch.β ch.γ) ch.α
            (c₃Star ch.β ch.γ ch.α) ch.ζ (opStar ch) = true} := by
      rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun ch => ?_
      cases hc : isCheatNotQSDH P spec n desc τ c₁ ch.β ch.γ (c₂Star ch.β ch.γ) ch.α
          (c₃Star ch.β ch.γ ch.α) ch.ζ (opStar ch) <;> simp [hc]
    let fPoly := Polynomial.ofNatCoeffList q c₁.coeffsF
    let h₁Poly := Polynomial.ofNatCoeffList q c₁.coeffsH₁
    let h₂Poly := Polynomial.ofNatCoeffList q c₁.coeffsH₂
    let zStrat : ZMod q → ZMod q → Polynomial (ZMod q) := fun β γ =>
      if (c₂Star β γ).coeffsZ.length ≤ tSrs + 1 then
        Polynomial.ofNatCoeffList q (c₂Star β γ).coeffsZ
      else 0
    let qStrat : ZMod q → ZMod q → ZMod q → Polynomial (ZMod q) := fun β γ v =>
      if (c₃Star β γ v).coeffsQ.length ≤ tSrs + 1 then
        Polynomial.ofNatCoeffList q (c₃Star β γ v).coeffsQ
      else 0
    let evals : PolynomialIOP.GrandProdChallenges (ZMod q) → PlookupEvaluations (ZMod q) :=
      fun ch => plookupOpenWordsToEvals q (opStar ch)
    let opens : PolynomialIOP.GrandProdChallenges (ZMod q) → PlookupOpenings (P.G₀.Carrier desc) :=
      fun ch =>
        let comms : PlookupCommitments (List Bool) :=
          ⟨c₁.commF, P.G₀.encode desc (kzgCommit srs tPoly), c₁.commH₁, c₁.commH₂,
            (c₂Star ch.β ch.γ).commZ, (c₃Star ch.β ch.γ ch.α).commQ⟩
        if hopen : IsValidEncodedPlookupOpenings P desc tSrs τ comms (spec.ω n desc) ch.ζ.val
            (opStar ch) then
          decodedOpeningsOrZero hopen
        else
          ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    have hsub :
        {ch : PolynomialIOP.GrandProdChallenges (ZMod q) |
          isCheatNotQSDH P spec n desc τ c₁ ch.β ch.γ (c₂Star ch.β ch.γ) ch.α
            (c₃Star ch.β ch.γ ch.α) ch.ζ (opStar ch) = true} ⊆
        {ch | plookupKZGEscape tSrs τ d ω fPoly tPoly h₁Poly h₂Poly zStrat qStrat
          evals opens ch} := by
      intro ch hmem
      simp only [Set.mem_ofPred_eq, isCheatNotQSDH, decide_eq_true_eq] at hmem
      rcases hmem with ⟨hcheat, hnoQ⟩
      rcases hcheat with ⟨⟨hrepF, hrepH₁, hrepH₂, hrepZ, hrepQ⟩, hopen, hchk, _⟩
      have hzEq : zStrat ch.β ch.γ = Polynomial.ofNatCoeffList q (c₂Star ch.β ch.γ).coeffsZ := by
        dsimp only [zStrat]
        split_ifs with h
        · rfl
        · exact absurd hrepZ.1 h
      have hqEq : qStrat ch.β ch.γ ch.α =
          Polynomial.ofNatCoeffList q (c₃Star ch.β ch.γ ch.α).coeffsQ := by
        dsimp only [qStrat]
        split_ifs with h
        · rfl
        · exact absurd hrepQ.1 h
      have hopsEq : opens ch = decodedOpeningsOrZero hopen := by
        dsimp only [opens, q, tSrs, d, ω, srs, tPoly]
        split_ifs with h
        · rfl
        · exact absurd hopen h
      have hcF := hrepF.2.trans (groupMsmWord_powerTable_eq_kzgCommit P desc tSrs τ hrepF.1)
      have hcH₁ := hrepH₁.2.trans (groupMsmWord_powerTable_eq_kzgCommit P desc tSrs τ hrepH₁.1)
      have hcH₂ := hrepH₂.2.trans (groupMsmWord_powerTable_eq_kzgCommit P desc tSrs τ hrepH₂.1)
      have hcZ := hrepZ.2.trans (groupMsmWord_powerTable_eq_kzgCommit P desc tSrs τ hrepZ.1)
      have hcQ := hrepQ.2.trans (groupMsmWord_powerTable_eq_kzgCommit P desc tSrs τ hrepQ.1)
      have hzVal : (ch.ζ.val : ZMod (P.G₀.order desc)) = ch.ζ := ZMod.natCast_zmod_val ch.ζ
      have hωzVal : ((spec.ω n desc * ch.ζ.val : ℕ) : ZMod (P.G₀.order desc)) =
          (spec.ω n desc : ZMod (P.G₀.order desc)) * ch.ζ := by
        simp
      rcases hopen with ⟨hF, hT, hTS, hH₁, hH₁S, hH₂, hH₂S, hZ, hZS, hQ⟩
      have hverify : plookupKZGVerify srs d ω ch.β ch.γ ch.α ch.ζ
          (plookupKZGCommit srs fPoly tPoly h₁Poly h₂Poly (zStrat ch.β ch.γ)
            (qStrat ch.β ch.γ ch.α)) (evals ch) (opens ch) = true := by
        rw [hzEq, hqEq, hopsEq]
        unfold plookupKZGVerify plookupKZGCommit decodedOpeningsOrZero
        dsimp only [q, tSrs, d, ω, srs, fPoly, tPoly, h₁Poly, h₂Poly, evals,
          plookupOpenWordsToEvals]
        simp only [Bool.and_eq_true]
        refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, decide_eq_true hchk⟩
        · simpa only [hzVal] using (decodedOpening hF).property.2 _ hcF
        · simpa only [hzVal] using (decodedOpening hT).property.2 _ rfl
        · simpa only [hωzVal] using (decodedOpening hTS).property.2 _ rfl
        · simpa only [hzVal] using (decodedOpening hH₁).property.2 _ hcH₁
        · simpa only [hωzVal] using (decodedOpening hH₁S).property.2 _ hcH₁
        · simpa only [hzVal] using (decodedOpening hH₂).property.2 _ hcH₂
        · simpa only [hωzVal] using (decodedOpening hH₂S).property.2 _ hcH₂
        · simpa only [hzVal] using (decodedOpening hZ).property.2 _ hcZ
        · simpa only [hωzVal] using (decodedOpening hZS).property.2 _ hcZ
        · simpa only [hzVal] using (decodedOpening hQ).property.2 _ hcQ
      refine ⟨hverify, fun z w hex ⟨hτz, hw, _⟩ => ?_⟩
      rw [hzEq, hqEq, hopsEq] at hex
      obtain ⟨c, wWord, hexA, hc, hwWord⟩ :=
        plookupAGMExtractQSDH_sound P spec hdesc τ hrepF.1 hrepH₁.1 hrepH₂.1 hrepZ.1 hrepQ.1
          (decodedOpening hF).property.1 (decodedOpening hT).property.1
          (decodedOpening hTS).property.1 (decodedOpening hH₁).property.1
          (decodedOpening hH₁S).property.1 (decodedOpening hH₂).property.1
          (decodedOpening hH₂S).property.1 (decodedOpening hZ).property.1
          (decodedOpening hZS).property.1 (decodedOpening hQ).property.1
          hex hτz hw
      exact hnoQ (by
        dsimp only [IsQSDHWin, inpOfSpec]
        rw [hexA]
        exact ⟨hc, hwWord⟩)
    have hnotRange :
        ∃ i : Fin (d + 1),
          Polynomial.eval (ω ^ i.val) fPoly ∉
            Set.range fun k : Fin (d + 2) => Polynomial.eval (ω ^ k.val) tPoly := by
      obtain ⟨i, hi⟩ := hvalid₁.2.2.2
      refine ⟨i, fun hmem => hi ?_⟩
      rcases hmem with ⟨k, hk⟩
      dsimp only [tPoly] at hk
      rw [eval_plookupInterp (spec.isPrimitiveRoot_ω n desc hdesc)] at hk
      exact ⟨k, hk⟩
    have hescape := plookupKZG_escape_prob_le (P := P) (desc := desc) (tSrs := tSrs) τ
      (spec.isPrimitiveRoot_ω n desc hdesc) (spec.d_le_tSrs n)
      (fPoly := fPoly) (tPoly := tPoly) (h₁Poly := h₁Poly) (h₂Poly := h₂Poly)
      (natDegree_ofNatCoeffList_le hvalid₁.1.1)
      ((natDegree_plookupInterp_le (plookupTableVec spec n desc)).trans (spec.d_le_tSrs n))
      (natDegree_ofNatCoeffList_le hvalid₁.2.1.1)
      (natDegree_ofNatCoeffList_le hvalid₁.2.2.1.1)
      zStrat (fun β γ => by
        dsimp [zStrat]
        split_ifs with hlen
        · exact natDegree_ofNatCoeffList_le hlen
        · simp)
      qStrat (fun β γ v => by
        dsimp [qStrat]
        split_ifs with hlen
        · exact natDegree_ofNatCoeffList_le hlen
        · simp)
      evals opens hnotRange
    exact hstep2.trans ((congrArg (fun μ => μ true) hchLaw).le.trans
      ((hmeasure.le.trans (MeasureTheory.measure_mono hsub)).trans hescape))
  · have hfalse : ∀ β γ c₂ v c₃ ζ op,
        isCheatNotQSDH P spec n desc τ c₁ β γ c₂ v c₃ ζ op = false := by
      intro β γ c₂ v c₃ ζ op
      rw [isCheatNotQSDH, decide_eq_false_iff_not]
      intro ⟨⟨⟨hf, hh₁, hh₂, _, _⟩, _, _, hi⟩, _⟩
      exact hvalid₁ ⟨hf, hh₁, hh₂, hi⟩
    have hzero :
        ((Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun β =>
          (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun γ =>
          (prover.commit₂ n pub c₁.state β.val γ.val).eval.bind fun c₂ =>
          (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun v =>
          (prover.commit₃ n pub c₂.state β.val γ.val v.val).eval.bind fun c₃ =>
          (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun ζ =>
          (prover.openProof n pub c₃.state β.val γ.val v.val ζ.val).eval.bind fun op =>
            PMF.pure (isCheatNotQSDH P spec n desc τ c₁ β γ c₂ v c₃ ζ op)) true = 0 := by
      simp [hfalse]
    rw [hzero]
    exact bot_le

private theorem bind_apply_true_le_add {α : Type*} (p : PMF α) (f g h : α → PMF Bool)
    (hle : ∀ x, (f x) true ≤ (g x) true + (h x) true) :
    (p.bind f) true ≤ (p.bind g) true + (p.bind h) true := by
  rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  refine tsum_le_tsum fun x => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hle x) zero_le

private theorem bind_apply_true_le_const {α : Type*} (p : PMF α) (f : α → PMF Bool) {b : ℝ≥0∞}
    (hle : ∀ x ∈ p.support, (f x) true ≤ b) :
    (p.bind f) true ≤ b := by
  rw [PMF.bind_apply]
  calc ∑' x, p x * (f x) true
      ≤ ∑' x, p x * b := Cslib.Probability.PMF.tsum_mul_mono_support p hle
    _ = (∑' x, p x) * b := ENNReal.tsum_mul_right
    _ = b := by rw [p.tsum_coe, one_mul]

private noncomputable def tailZeta (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupKZGAlgebraicProver P) (n : ℕ) (desc : P.G₀.Desc)
    (τ : ZMod (P.G₀.order desc)) (c₁ : PlookupAlgCommit₁) (β γ : ZMod (P.G₀.order desc))
    (c₂ : PlookupAlgCommit₂) (v : ZMod (P.G₀.order desc)) (c₃ : PlookupAlgCommit₃)
    (ζ : ZMod (P.G₀.order desc)) : Game :=
  (prover.openProof n (pubOfSpec P spec n desc τ) c₃.state β.val γ.val v.val ζ.val).eval.bind
    fun op => PMF.pure (@decide (IsQSDHWin P desc τ
      (plookupAGMExtractQSDH P spec n (inpOfSpec P spec n desc τ) c₁ c₂ c₃ ζ.val op))
      (Classical.propDecidable _))

private noncomputable def tailV (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupKZGAlgebraicProver P) (n : ℕ) (desc : P.G₀.Desc)
    (τ : ZMod (P.G₀.order desc)) (c₁ : PlookupAlgCommit₁) (β γ : ZMod (P.G₀.order desc))
    (c₂ : PlookupAlgCommit₂) (sζ : PMF (ZMod (P.G₀.order desc)))
    (v : ZMod (P.G₀.order desc)) : Game :=
  (prover.commit₃ n (pubOfSpec P spec n desc τ) c₂.state β.val γ.val v.val).eval.bind fun c₃ =>
    sζ.bind (tailZeta P spec prover n desc τ c₁ β γ c₂ v c₃)

private noncomputable def tailGamma (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupKZGAlgebraicProver P) (n : ℕ) (desc : P.G₀.Desc)
    (τ : ZMod (P.G₀.order desc)) (c₁ : PlookupAlgCommit₁) (β : ZMod (P.G₀.order desc))
    (sv sζ : PMF (ZMod (P.G₀.order desc))) (γ : ZMod (P.G₀.order desc)) : Game :=
  (prover.commit₂ n (pubOfSpec P spec n desc τ) c₁.state β.val γ.val).eval.bind fun c₂ =>
    sv.bind (tailV P spec prover n desc τ c₁ β γ c₂ sζ)

private noncomputable def tailBeta (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupKZGAlgebraicProver P) (n : ℕ) (desc : P.G₀.Desc)
    (τ : ZMod (P.G₀.order desc)) (c₁ : PlookupAlgCommit₁)
    (sγ sv sζ : PMF (ZMod (P.G₀.order desc))) (β : ZMod (P.G₀.order desc)) : Game :=
  sγ.bind (tailGamma P spec prover n desc τ c₁ β sv sζ)

private noncomputable def qsdhWinGameWith (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupKZGAlgebraicProver P) (n : ℕ)
    (sβ sγ sv sζ : ∀ desc : P.G₀.Desc, PMF (ZMod (P.G₀.order desc))) : Game := do
  let desc ← spec.setup n
  let τ ← Cslib.Probability.PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  let c₁ ← (prover.commit₁ n (pubOfSpec P spec n desc τ)).eval
  (sβ desc).bind (tailBeta P spec prover n desc τ c₁ (sγ desc) (sv desc) (sζ desc))

private theorem qsdhWinGameWith_le_qsdhGame (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupKZGAlgebraicProver P) (n : ℕ) :
    let s : ∀ desc : P.G₀.Desc, PMF (ZMod (P.G₀.order desc)) := fun desc =>
      (ProbComp.eval (P.G₀.sampleExp n desc)).map Nat.cast
    (qsdhWinGameWith P spec prover n s s s s).succProbability ≤
      (qsdhGame P spec.tSrs spec.setup (plookupAGMToQSDH P spec prover) n).succProbability := by
  classical
  intro s
  refine Game.succProbability_mono ?_
  have hbind : ∀ {α β : Type} (p : PMF α) (f : α → PMF β), (p >>= f) = p.bind f :=
    fun _ _ => rfl
  have hpure : ∀ {α : Type} (a : α), (pure a : PMF α) = PMF.pure a := fun _ => rfl
  unfold qsdhWinGameWith qsdhGame plookupAGMToQSDH
  simp only [s, tailBeta, tailGamma, tailV, tailZeta, pubOfSpec, inpOfSpec,
    ProbComp.eval_bind, ProbComp.eval_pure, hbind, hpure, PMF.bind_map, PMF.bind_bind,
    PMF.pure_bind, Function.comp_def, ZMod.val_natCast]
  refine Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun desc _ =>
    Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun τ _ =>
    Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun c₁ _ =>
    Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun β _ =>
    Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun γ _ =>
    Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun c₂ _ =>
    Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun v _ =>
    Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun c₃ _ =>
    Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun ζ _ =>
    Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun op _ => ?_
  simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq]
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    cases hex : plookupAGMExtractQSDH P spec n
        ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩
        c₁ c₂ c₃ (ζ % P.G₀.order desc) op with
    | none => simp [IsQSDHWin, hex] at h1
    | some cw =>
      simp only [IsQSDHWin, hex] at h1
      simp only [hex, Option.getD_some] at h2
      exact h2 h1
  · simp
  · exact le_rfl

/-- Concrete algebraic-prover soundness bound for KZG-compiled Plookup: every four-round
algebraic prover's cheating probability is bounded by the Schwartz–Zippel escape loss
`(4 * d + 3 * tSrs + 8) / q`, plus `4 / 2 ^ n` from replacing exact uniform field challenges by
`P.G₀.sampleExp`, plus the QSDH success probability of `plookupAGMToQSDH`. -/
theorem succProbability_plookupKZGAGMSoundGame_le (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) (prover : PlookupKZGAlgebraicProver P) (n : ℕ) :
    (plookupKZGAGMSoundGame P spec prover n).succProbability ≤
      (4 * spec.d n + 3 * spec.tSrs n + 8 : ℝ≥0) *
        (∑' desc, spec.setup n desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal +
      4 / (2 : ℝ≥0) ^ n +
      (qsdhGame P spec.tSrs spec.setup (plookupAGMToQSDH P spec prover) n).succProbability := by
  classical
  let u : ∀ desc : P.G₀.Desc, PMF (ZMod (P.G₀.order desc)) := fun desc =>
    Cslib.Probability.PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  let s : ∀ desc : P.G₀.Desc, PMF (ZMod (P.G₀.order desc)) := fun desc =>
    (ProbComp.eval (P.G₀.sampleExp n desc)).map Nat.cast
  let gQSDHUnif := qsdhWinGameWith P spec prover n u u u u
  let gEsc : Game :=
    (spec.setup n).bind fun desc =>
    (u desc).bind fun τ =>
    ((prover.commit₁ n (pubOfSpec P spec n desc τ)).eval).bind fun c₁ =>
    (u desc).bind fun β =>
    (u desc).bind fun γ =>
    ((prover.commit₂ n (pubOfSpec P spec n desc τ) c₁.state β.val γ.val).eval).bind fun c₂ =>
    (u desc).bind fun v =>
    ((prover.commit₃ n (pubOfSpec P spec n desc τ) c₂.state β.val γ.val v.val).eval).bind fun c₃ =>
    (u desc).bind fun ζ =>
    ((prover.openProof n (pubOfSpec P spec n desc τ) c₃.state β.val γ.val v.val ζ.val).eval).bind
      fun op => PMF.pure (isCheatNotQSDH P spec n desc τ c₁ β γ c₂ v c₃ ζ op)
  have hsplit : (plookupKZGAGMSoundGame P spec prover n) true ≤ gEsc true + gQSDHUnif true := by
    unfold plookupKZGAGMSoundGame
    dsimp only [gEsc, gQSDHUnif, qsdhWinGameWith, tailBeta, tailGamma, tailV, tailZeta]
    refine bind_apply_true_le_add _ _ _ _ fun desc => ?_
    refine bind_apply_true_le_add _ _ _ _ fun τ => ?_
    refine bind_apply_true_le_add _ _ _ _ fun c₁ => ?_
    refine bind_apply_true_le_add _ _ _ _ fun β => ?_
    refine bind_apply_true_le_add _ _ _ _ fun γ => ?_
    refine bind_apply_true_le_add _ _ _ _ fun c₂ => ?_
    refine bind_apply_true_le_add _ _ _ _ fun v => ?_
    refine bind_apply_true_le_add _ _ _ _ fun c₃ => ?_
    refine bind_apply_true_le_add _ _ _ _ fun ζ => ?_
    refine bind_apply_true_le_add _ _ _ _ fun op => ?_
    dsimp only [isCheatNotQSDH]
    simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq]
    by_cases hA : IsPlookupAGMCheat P spec n desc τ c₁ β γ c₂ v c₃ ζ op <;>
      by_cases hB : IsQSDHWin P desc τ
        (plookupAGMExtractQSDH P spec n (inpOfSpec P spec n desc τ) c₁ c₂ c₃ ζ.val op) <;>
      simp [hA, hB]
  have hescLe : gEsc true ≤
      ↑(4 * spec.d n + 3 * spec.tSrs n + 8) *
        ∑' desc, spec.setup n desc * (P.G₀.order desc : ℝ≥0∞)⁻¹ := by
    dsimp only [gEsc]
    calc ((spec.setup n).bind _ ) true
        = ∑' desc, spec.setup n desc * ((u desc).bind fun τ =>
            ((prover.commit₁ n (pubOfSpec P spec n desc τ)).eval).bind fun c₁ =>
            (u desc).bind fun β => (u desc).bind fun γ =>
            ((prover.commit₂ n (pubOfSpec P spec n desc τ) c₁.state β.val γ.val).eval).bind
              fun c₂ =>
            (u desc).bind fun v =>
            ((prover.commit₃ n (pubOfSpec P spec n desc τ) c₂.state β.val γ.val v.val).eval).bind
              fun c₃ =>
            (u desc).bind fun ζ =>
            ((prover.openProof n (pubOfSpec P spec n desc τ)
              c₃.state β.val γ.val v.val ζ.val).eval).bind
              fun op => PMF.pure (isCheatNotQSDH P spec n desc τ c₁ β γ c₂ v c₃ ζ op)) true :=
          PMF.bind_apply _ _ true
      _ ≤ ∑' desc, spec.setup n desc *
            (↑(4 * spec.d n + 3 * spec.tSrs n + 8) / (P.G₀.order desc : ℝ≥0∞)) :=
          Cslib.Probability.PMF.tsum_mul_mono_support (spec.setup n) fun desc hdesc =>
            bind_apply_true_le_const _ _ fun τ _ =>
              plookupAGM_escape_stage_le P spec prover hdesc τ
      _ = ↑(4 * spec.d n + 3 * spec.tSrs n + 8) *
            ∑' desc, spec.setup n desc * (P.G₀.order desc : ℝ≥0∞)⁻¹ := by
          simp_rw [div_eq_mul_inv, mul_left_comm, ENNReal.tsum_mul_left]
  have hsumNeTop : (∑' desc, spec.setup n desc * (P.G₀.order desc : ℝ≥0∞)⁻¹) ≠ ⊤ := by
    have hle1 : ∑' desc, spec.setup n desc * (P.G₀.order desc : ℝ≥0∞)⁻¹ ≤ 1 := by
      calc ∑' desc, spec.setup n desc * (P.G₀.order desc : ℝ≥0∞)⁻¹
          ≤ ∑' desc, spec.setup n desc * 1 :=
            tsum_le_tsum fun desc => mul_le_mul_of_nonneg_left (by
              have hq1 : (1 : ℝ≥0∞) ≤ P.G₀.order desc := by
                exact_mod_cast (P.G₀.prime_order desc).one_lt.le
              simpa using ENNReal.inv_le_inv.mpr hq1) zero_le
        _ = 1 := by simp [(spec.setup n).tsum_coe]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
  have hterm1NN : gEsc.succProbability ≤
      (4 * spec.d n + 3 * spec.tSrs n + 8 : ℝ≥0) *
        (∑' desc, spec.setup n desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal := by
    have hm := ENNReal.toNNReal_mono
      (ENNReal.mul_ne_top (@ENNReal.natCast_ne_top (4 * spec.d n + 3 * spec.tSrs n + 8)) hsumNeTop)
      hescLe
    rw [ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast] at hm
    simpa [Nat.cast_add, Nat.cast_mul] using hm
  have hsplitNN : (plookupKZGAGMSoundGame P spec prover n).succProbability ≤
      gEsc.succProbability + gQSDHUnif.succProbability := by
    have hm := ENNReal.toNNReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hsplit
    simpa [Game.succProbability, ENNReal.toNNReal_add (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)] using hm
  let g₁ := qsdhWinGameWith P spec prover n s u u u
  let g₂ := qsdhWinGameWith P spec prover n s s u u
  let g₃ := qsdhWinGameWith P spec prover n s s s u
  let g₄ := qsdhWinGameWith P spec prover n s s s s
  have hadv1 : Game.advantage g₁ gQSDHUnif ≤ 1 / 2 ^ n := by
    refine Game.advantage_bind_le_nnreal _ _ _ fun desc =>
      Game.advantage_bind_le_nnreal _ _ _ fun τ =>
      Game.advantage_bind_le_nnreal _ _ _ fun c₁ => ?_
    simpa only [s, PMF.bind_map, Function.comp_def] using P.G₀.advantage_bind_sampleExp_le n desc _
  have hadv2 : Game.advantage g₂ g₁ ≤ 1 / 2 ^ n := by
    refine Game.advantage_bind_le_nnreal _ _ _ fun desc =>
      Game.advantage_bind_le_nnreal _ _ _ fun τ =>
      Game.advantage_bind_le_nnreal _ _ _ fun c₁ =>
      Game.advantage_bind_le_nnreal _ _ _ fun β => ?_
    simpa only [s, tailBeta, PMF.bind_map, Function.comp_def] using
      P.G₀.advantage_bind_sampleExp_le n desc _
  have hadv3 : Game.advantage g₃ g₂ ≤ 1 / 2 ^ n := by
    refine Game.advantage_bind_le_nnreal _ _ _ fun desc =>
      Game.advantage_bind_le_nnreal _ _ _ fun τ =>
      Game.advantage_bind_le_nnreal _ _ _ fun c₁ =>
      Game.advantage_bind_le_nnreal _ _ _ fun β =>
      Game.advantage_bind_le_nnreal _ _ _ fun γ =>
      Game.advantage_bind_le_nnreal _ _ _ fun c₂ => ?_
    simpa only [s, tailBeta, tailGamma, PMF.bind_map, Function.comp_def] using
      P.G₀.advantage_bind_sampleExp_le n desc _
  have hadv4 : Game.advantage g₄ g₃ ≤ 1 / 2 ^ n := by
    refine Game.advantage_bind_le_nnreal _ _ _ fun desc =>
      Game.advantage_bind_le_nnreal _ _ _ fun τ =>
      Game.advantage_bind_le_nnreal _ _ _ fun c₁ =>
      Game.advantage_bind_le_nnreal _ _ _ fun β =>
      Game.advantage_bind_le_nnreal _ _ _ fun γ =>
      Game.advantage_bind_le_nnreal _ _ _ fun c₂ =>
      Game.advantage_bind_le_nnreal _ _ _ fun v =>
      Game.advantage_bind_le_nnreal _ _ _ fun c₃ => ?_
    simpa only [s, tailBeta, tailGamma, tailV, PMF.bind_map, Function.comp_def] using
      P.G₀.advantage_bind_sampleExp_le n desc _
  have hadvTotal : Game.advantage gQSDHUnif g₄ ≤ 4 / (2 : ℝ≥0) ^ n := by
    rw [Game.advantage_comm]
    have htr := (Game.advantage_triangle g₄ g₃ gQSDHUnif).trans
      (add_le_add hadv4 ((Game.advantage_triangle g₃ g₂ gQSDHUnif).trans
        (add_le_add hadv3 ((Game.advantage_triangle g₂ g₁ gQSDHUnif).trans
          (add_le_add hadv2 hadv1)))))
    calc Game.advantage g₄ gQSDHUnif
        ≤ 1 / 2 ^ n + (1 / 2 ^ n + (1 / 2 ^ n + 1 / 2 ^ n)) := htr
      _ = 4 / (2 : ℝ≥0) ^ n := by
          simp only [← add_div]
          norm_num
  have hgUnifLe : gQSDHUnif.succProbability ≤ 4 / (2 : ℝ≥0) ^ n + g₄.succProbability := by
    rw [add_comm]
    exact Game.succProbability_le_add_of_advantage_le hadvTotal
  have hg4Le := qsdhWinGameWith_le_qsdhGame P spec prover n
  calc (plookupKZGAGMSoundGame P spec prover n).succProbability
      ≤ gEsc.succProbability + gQSDHUnif.succProbability := hsplitNN
    _ ≤ (4 * spec.d n + 3 * spec.tSrs n + 8 : ℝ≥0) *
          (∑' desc, spec.setup n desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal +
        (4 / (2 : ℝ≥0) ^ n + g₄.succProbability) := add_le_add hterm1NN hgUnifLe
    _ ≤ (4 * spec.d n + 3 * spec.tSrs n + 8 : ℝ≥0) *
          (∑' desc, spec.setup n desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal +
        4 / (2 : ℝ≥0) ^ n +
        (qsdhGame P spec.tSrs spec.setup (plookupAGMToQSDH P spec prover) n).succProbability := by
      have houter :
          (4 * spec.d n + 3 * spec.tSrs n + 8 : ℝ≥0) *
              (∑' desc, spec.setup n desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal +
            (4 / (2 : ℝ≥0) ^ n + g₄.succProbability) ≤
          (4 * spec.d n + 3 * spec.tSrs n + 8 : ℝ≥0) *
              (∑' desc, spec.setup n desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal +
            (4 / (2 : ℝ≥0) ^ n + (qsdhGame P spec.tSrs spec.setup
                (plookupAGMToQSDH P spec prover) n).succProbability) := by gcongr
      exact houter.trans_eq (add_assoc _ _ _).symm

/-- Asymptotic algebraic-prover soundness of KZG-compiled Plookup under `BonehBoyenSig.QSDHHard`.
Both the QSDH advantage of `plookupAGMToQSDH` and the `(4 * d + 3 * tSrs + 8) / q` escape loss
(bounded via `BonehBoyenSig.qsdhGuessGen` against `QSDHHard`) are negligible. -/
theorem plookupKZGAGMSound_of_qsdhHard (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (hQSDH : QSDHHard P spec.setup) :
    PlookupKZGAGMSound P spec := by
  intro prover hprover
  have hguess : Negligible fun n =>
      (qsdhGame P spec.tSrs spec.setup (qsdhGuessGen P) n).succProbability :=
    hQSDH spec.tSrs spec.tSrs_poly (qsdhGuessGen P) (isPPT_qsdhGuessGen P)
  have hinv : Negligible fun n =>
      (∑' desc, spec.setup n desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal := by
    refine hguess.congr fun n => ?_
    simp [Game.succProbability, qsdhGame_qsdhGuessGen_apply_true]
  have hdPoly : Cslib.PolynomiallyBounded spec.d :=
    spec.tSrs_poly.mono_of_le fun n => Nat.le_trans (Nat.le_succ _) (spec.d_le_tSrs n)
  have htPoly : Cslib.PolynomiallyBounded spec.tSrs := spec.tSrs_poly
  have hlossPoly : Cslib.PolynomiallyBounded (fun n => 4 * spec.d n + 3 * spec.tSrs n + 8) := by
    fun_prop
  have hterm1 : Negligible fun n =>
      (4 * spec.d n + 3 * spec.tSrs n + 8 : ℝ≥0) *
        (∑' desc, spec.setup n desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal := by
    have hm := hinv.polynomiallyBounded_mul hlossPoly
    exact hm.congr fun n => by simp [mul_comm]
  have hterm2 : Negligible fun n => (4 : ℝ≥0) / (2 : ℝ≥0) ^ n := by
    have hgeom : Negligible fun n => ((1 / 2 : ℝ≥0) ^ n) :=
      negligible_geometric (by norm_num)
    have hm := hgeom.polynomiallyBounded_mul (Cslib.PolynomiallyBounded.const 4)
    exact hm.congr fun n => by simp [div_eq_mul_inv]
  have hterm3 : Negligible fun n =>
      (qsdhGame P spec.tSrs spec.setup (plookupAGMToQSDH P spec prover) n).succProbability :=
    hQSDH spec.tSrs spec.tSrs_poly (plookupAGMToQSDH P spec prover)
      (isPPT_plookupAGMToQSDH P spec prover hprover)
  exact negligible_of_le ((hterm1.add hterm2).add hterm3)
    fun n => succProbability_plookupKZGAGMSoundGame_le P spec prover n

end SoundnessProof

end Cslib.Crypto.Protocols.Plookup
