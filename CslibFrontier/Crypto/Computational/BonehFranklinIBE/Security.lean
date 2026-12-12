/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehFranklinIBE.Scheme
public import CslibFrontier.Crypto.Computational.DiscreteLog.CanonicalMembership
public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.RandomOracle.AnswerList
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Selective-ID, target-group message ROM security of Boneh–Franklin `BasicIdent` from Decision BDH

This module proves an **original result** (`DecisionBDH.bfSelectiveROMSecure`): the selective-ID,
target-group message variant of word-level Boneh–Franklin `BasicIdent`
(`CslibFrontier/Crypto/Computational/BonehFranklinIBE/Scheme.lean`) over any `PairingGroupFamily`
`P`, any polynomial-time canonical target-group membership predicate `cm`
(`CanonicalElemMembership P.GT.toFamily`), and any group-parameter generator `setupGen` satisfying
the polynomial parameter-length bound `hdesc` is selectively semantically secure
(`BFSelectiveROMSecure`) in the random-oracle model for a single lazy identity oracle
`H₁ : ID → G₁`, directly under `Cslib.Crypto.PairingGroupFamily.DecisionBDH`.

The hypothesis `hdesc : ∃ cd kd, ∀ n, ∀ d ∈ (ProbComp.eval (setupGen n)).support,
(P.G₀.encDesc d).length ≤ cd * (n + 1) ^ kd` bounds the word length of `setupGen n` parameters and
thereby polynomially bounds encoded master public keys `(d, u₀)` and ciphertexts `(v₀, m + z)`,
controlling the query budgets `Q₁ n` and `Q₂ n` of both `adversary.choose` and `adversary.guess`
via `SelectiveIBEAdversaryOf.IsPPT.exists_poly_query_bounds`.

## Adversary model and game

An adversary `SelectiveIBEAdversaryOf (List Bool) Bool` commits to a target identity `id*` before
seeing the master public key (`Encryption.SelectiveIBEAdversaryOf`, matching the pre-setup target
commitment order of `[BonehShoup2023]` Attack Game 15.7), and then runs its `choose` and `guess`
stages with two word oracles (`Operation := Bool`): channel `false` evaluates the lazy random oracle
`H₁ : List Bool → P.G₁.Carrier d` via `Cslib.RandomOracle.answer` (drawing exact uniform elements
of `P.G₁.Carrier d` via `(PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₁.generator d)`),
and channel `true` extracts `s • H₁(id)` while logging whether `id*` was extracted. Unlike
`[BonehShoup2023]` Attack Game 15.7's equal-message-length condition, challenge admissibility checks
canonical target-group encoding membership `cm.isElem d m₀ && cm.isElem d m₁` without imposing an
equal-word-length constraint, whereas master key generation (`setup`) and encryption
(`encryptToPoint`) draw exponents from the dyadic sampler `P.G₀.sampleExp n d` (within `1 / 2 ^ n`
statistical distance of uniform over `ZMod (P.G₀.order d)`).

## Proof structure

Given a Decision BDH challenge `(n, d, u₀, u₁, v₀, w₁, z)` where `u₀ = α • g₀`, `u₁ = α • g₁`,
`v₀ = β • g₀`, `w₁ = γ • g₁`, and `z` is either `(α * β * γ) • gT` or independent `δ • gT`:

1. `bfDBDHDistinguisher` runs `adversary.target n` to obtain `id*`, sets `mpk := ⟨d, u₀⟩`,
   simulates `H₁(id*) := w₁`, lazily assigns fresh `t ← P.G₀.sampleExp n d` for `id ≠ id*` so that
   `H₁(id) = t • g₁` and `Extract(id) = t • u₁ = α • (t • g₁)`, embeds `(v₀, m_bit + z)` as the
   challenge ciphertext, and returns `guess && !extractedTarget`. Its uniform strict-PPT certificate
   `isPPT_bfDBDHDistinguisher` follows directly from `IsOraclePPTOn.isPPTOn_runState`.
2. **Hop 1 (approximate exponent sampling):** replacing the simulator's `P.G₀.sampleExp n d` calls
   with exact uniform `ZMod q` moves each stage by at most `Q / 2 ^ n` via
   `ProbOracleComp.closeTo_runWith_map_of_isQueryBounded` and `closeTo_uniform_sampleExp`.
3. **Hop 2 (real game = ideal DBDH real world):** replacing `setup` and `encryptToPoint` dyadic
   `P.G₀.sampleExp n d` draws by exact uniform `α, β : ZMod q` costs `2 / 2 ^ n`; pre-sampling the
   exact lazy `H₁(id*) = γ • g₁` commutes with `RandomOracle.answer` via `RandomOracle.answer_comm`,
   and identical-until-bad absorption on `extractedTarget` equates the real and simulated games.
4. **Hop 3 (DBDH random world independence):** for valid canonical `m₀, m₁ ∈ GT`, shifting the
   independent uniform target scalar `δ` via `PrimeOrderGroupFamily.uniform_smul_generator_add`
   hides `bit` completely, so the `false` and `true` random DBDH games are identical.

## Main definitions

* `Cslib.Crypto.BonehFranklinIBE.RealROMState`,
  `Cslib.Crypto.BonehFranklinIBE.realROMOracle`: lazy `H₁` (via `Cslib.RandomOracle.answer`) and
  key-extraction oracle state and transition law for the real selective-ID game.
* `Cslib.Crypto.BonehFranklinIBE.bfSelectiveROMGame`,
  `Cslib.Crypto.BonehFranklinIBE.BFSelectiveROMSecure`: selective-ID, target-group message ROM
  game and security notion for `BasicIdent`.
* `Cslib.Crypto.BonehFranklinIBE.bfDBDHDistinguisher`: uniform strict-PPT Decision BDH reduction.

## Main results

* `Cslib.Crypto.BonehFranklinIBE.isPPT_bfDBDHDistinguisher`: uniform strict-PPT certificate for
  `bfDBDHDistinguisher`.
* `Cslib.Crypto.BonehFranklinIBE.DecisionBDH.bfSelectiveROMSecure`: `PairingGroupFamily.DecisionBDH`
  implies `BFSelectiveROMSecure` for the selective-ID, target-group message variant of `BasicIdent`.

## Scope and deviations

* **Target-group message variant (vs. `[BonehShoup2023]` §15.6.3.1 `E_BF` and
  `[BonehFranklin2003]` §4.1):**
  messages live in the target group `P.GT` (filtered by `CanonicalElemMembership.isElem` without an
  equal-word-length constraint) and are blinded directly via `P.GT.add` using a single lazy
  identity oracle `H₁ : ID → G₁`, rather than using `[BonehShoup2023]` §15.6.3.1's KDF +
  symmetric-encryption construction (`E_BF`, proved under Decision BDH + KDF +
  symmetric-encryption security in §15.6.3.3 Theorem 15.6) or Boneh–Franklin's second random
  oracle `H₂ : GT → {0, 1}^n` (`[BonehFranklin2003]`, §4.1, Theorem 4.1, under Computational BDH).
  Accordingly, this original security reduction rests on `PairingGroupFamily.DecisionBDH`
  (`[BonehShoup2023]` §15.6.3.2, Attack Game 15.8 / Definition 15.12).
* **Pre-setup selective-ID target commitment (vs. adaptive IND-ID-CPA):**
  `SelectiveIBEAdversaryOf (List Bool) Bool` and `bfSelectiveROMGame` model the selective-ID ROM
  experiment (committing to `id*` before seeing `mpk` and before querying `H₁` or `Extract`,
  following `[BonehShoup2023]` Attack Game 15.7 / Definition 15.11, but testing canonical
  membership rather than equal word lengths) rather than full adaptive IND-ID-CPA (`Theorem 15.6`;
  tracked in `#5739`). There is no `register_result` claim for `[BonehShoup2023]` Theorem 15.6 or
  `[BonehFranklin2003]` Theorem 4.1 here.
* **Exact lazy `H₁` vs. dyadic `sampleExp` draws:** `RandomOracle.answer` samples `H₁(id)`
  exactly uniformly over all of `P.G₁.Carrier d` (via `PMF.uniformOfFintype (ZMod (P.G₀.order d))`,
  including `0 • g₁`), whereas honest master key generation (`setup`) and encryption
  (`encryptToPoint`) draw scalar exponents from the PPT dyadic sampler `P.G₀.sampleExp n d`
  (also including `0 mod q`, within `1 / 2 ^ n` statistical distance of uniform). These match the
  unconditional group and exponent sampling interfaces of `PairingGroupFamily`.

## References

* [D. Boneh, M. Franklin, *Identity-Based Encryption from the Weil Pairing*,
  SIAM J. Comput., 2003, 32(3), pp. 586–615][BonehFranklin2003], Section 4.1 (Theorem 4.1).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 15.6 (Attack Games 15.7–15.8, Definitions 15.11–15.12, Section 15.6.3, pp. 647–652).
-/

public section

namespace Cslib.Crypto.BonehFranklinIBE

open Probability OracleComp Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal PairingGroupFamily

/-! ### Real `BasicIdent` selective-ID ROM game -/

/-- State of the ideal lazy random oracle `H₁ : ID → G₁` together with a Boolean recording whether
the target identity `id*` was submitted to `Extract`. -/
abbrev RealROMState (P : PairingGroupFamily) (d : P.G₀.Desc) : Type :=
  RandomOracle.Cache (fun _ : List Bool => P.G₁.Carrier d) × Bool

/-- The real lazy `H₁` + `Extract` oracle for master secret `s : ZMod q` and target identity
`idStar`: channel `false` evaluates `H₁(id)` via `RandomOracle.answer`, channel `true` evaluates
`s • H₁(id)` and marks `extractedTarget = true` if `id = idStar`. -/
@[expose] noncomputable def realROMOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) (idStar : List Bool) (request : Bool × List Bool)
    (state : RealROMState P d) : PMF (List Bool × RealROMState P d) :=
  (RandomOracle.answer
    (fun _ : List Bool =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₁.generator d))
    request.2 state.1).map fun ⟨q, cache'⟩ =>
      if request.1 then
        (P.G₁.encode d (extractKey s q), (cache', state.2 || (request.2 == idStar)))
      else
        (P.G₁.encode d q, (cache', state.2))

/-- **Selective-ID, target-group message ROM game** (single lazy identity oracle `H₁`, `P.GT`
message masking, pre-setup target commitment) for word-level Boneh–Franklin `BasicIdent` over
`P`, canonical target-group membership predicate `cm`, and group parameter generator `setupGen`. -/
@[expose] noncomputable def bfSelectiveROMGame (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily)
    (setupGen : ℕ → ProbComp P.G₀.Desc) (adversary : SelectiveIBEAdversaryOf (List Bool) Bool)
    (bit : Bool) (n : ℕ) : Game :=
  (ProbComp.eval (adversary.target n)).bind fun ⟨idStar, st₀⟩ =>
    (ProbComp.eval (setupGen n)).bind fun d =>
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun s =>
        let pk := P.G₀.smul (d, s, P.G₀.encode d (P.G₀.generator d))
        let mpk := encProd P.G₀.encDesc encBits (d, pk)
        let oracle := realROMOracle P d (s : ZMod (P.G₀.order d)) idStar
        (ProbOracleComp.runWith oracle (adversary.choose n st₀ mpk) (fun _ => none, false)).bind
          fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, stROM₁⟩ =>
            if cm.isElem d m₀ && cm.isElem d m₁ then
              (RandomOracle.answer
                (fun _ : List Bool =>
                  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₁.generator d))
                idStar stROM₁.1).bind fun ⟨qStar, cache₁'⟩ =>
                (ProbComp.eval (encryptToPoint P n d pk (P.G₁.encode d qStar)
                  (if bit then m₁ else m₀))).bind fun ct =>
                  (ProbOracleComp.runWith oracle (adversary.guess n st₁ ct)
                    (cache₁', stROM₁.2)).map fun ⟨guess, stROM₂⟩ =>
                      guess && !stROM₂.2
            else
              PMF.pure false

/-- **Selective-ID, target-group message ROM security** for word-level Boneh–Franklin `BasicIdent`
against three-stage selective adversaries (`SelectiveIBEAdversaryOf (List Bool) Bool`). -/
@[expose] def BFSelectiveROMSecure (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily) (setupGen : ℕ → ProbComp P.G₀.Desc) : Prop :=
  Game.Indistinguishable
    (fun adversary n => bfSelectiveROMGame P cm setupGen adversary false n)
    (fun adversary n => bfSelectiveROMGame P cm setupGen adversary true n)
    (SelectiveIBEAdversaryOf.IsPPT encBits)

/-! ### Uniform strict-PPT Decision BDH distinguisher -/

/-- State threaded through the PPT DBDH simulator's oracle: an association list mapping non-target
identities to sampled natural exponents, plus a Boolean tracking whether `Extract(id*)` was called.
-/
private structure SimState where
  /-- Association list mapping queried non-target identities to sampled exponents. -/
  cache : List (List Bool × ℕ)
  /-- Whether `Extract(id*)` was queried on the target identity. -/
  extractedTarget : Bool

/-- Encoding of `SimState`. -/
private enc_structure encSimState : SimState where
  cache : (encMemoCache encBits encNat), extractedTarget : encBool

/-- PPT simulated `H₁` + `Extract` oracle for DBDH challenge `(u₁, w₁)` and target identity
`idStar`: answers `H₁(id*) = w₁`, lazily memoizes `t ← P.G₀.sampleExp n d` via `Cslib.memoize`
for `id ≠ id*` to answer `H₁(id) = t • g₁` and `Extract(id) = t • u₁`, and marks
`extractedTarget = true` on `Extract(id*)`. -/
private noncomputable def simROMOracle (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (u₁Word w₁Word idStar : List Bool) (request : Bool × List Bool) (state : SimState) :
    ProbComp (List Bool × SimState) :=
  if request.2 == idStar then
    if request.1 then
      pure ([], ⟨state.cache, true⟩)
    else
      pure (w₁Word, state)
  else do
    let (t, cache') ← memoize (fun _ : List Bool => P.G₀.sampleExp n d) request.2 state.cache
    let base := if request.1 then u₁Word else P.G₁.encode d (P.G₁.generator d)
    pure (P.G₁.smul (d, t, base), ⟨cache', state.extractedTarget⟩)

/-- **Decision BDH distinguisher** built from a selective-ID ROM adversary and a challenge bit:
embeds `(u₀, u₁, v₀, w₁, z)` into `mpk = ⟨d, u₀⟩`, `H₁(id*) = w₁`, `Extract(id) = t • u₁`, and
challenge ciphertext `⟨v₀, m_bit + z⟩`. -/
noncomputable def bfDBDHDistinguisher (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily)
    (adversary : SelectiveIBEAdversaryOf (List Bool) Bool) (bit : Bool) :
    P.DBDHDistinguisher :=
  fun n d u₀ u₁ v₀ w₁ z => do
    let ⟨idStar, st₀⟩ ← adversary.target n
    let mpk := encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀)
    let oracle := simROMOracle P n d (P.G₁.encode d u₁) (P.G₁.encode d w₁) idStar
    let ⟨⟨⟨m₀, m₁⟩, st₁⟩, sim₁⟩ ← (ProbOracleComp.runState (adversary.choose n st₀ mpk) oracle).run
      ⟨[], false⟩
    if cm.isElem d m₀ && cm.isElem d m₁ then
      let m := if bit then m₁ else m₀
      let ct := encProd encBits encBits (P.G₀.encode d v₀, P.GT.add (d, m, P.GT.encode d z))
      let ⟨guess, sim₂⟩ ←
        (ProbOracleComp.runState (adversary.guess n st₁ ct) oracle).run sim₁
      return guess && !sim₂.extractedTarget
    else
      return false

/-! ### Uniform strict-PPT certificate for `bfDBDHDistinguisher` -/

/-- Caller context for certifying `simROMOracle`. -/
private structure SimCaller (P : PairingGroupFamily) where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Public pairing group parameters `d`. -/
  groupParameters : P.G₀.Desc
  /-- Encoded `G₁` element `u₁ = α • g₁`. -/
  leftOneWord : List Bool
  /-- Encoded `G₁` element `w₁ = γ • g₁`. -/
  thirdOneWord : List Bool
  /-- Committed selective-ID target identity word `id*`. -/
  idStar : List Bool

private enc_structure encSimCaller (P : PairingGroupFamily) : SimCaller P where
  secParam : encUnary,
  groupParameters : P.G₀.encDesc,
  leftOneWord : encBits,
  thirdOneWord : encBits,
  idStar : encBits

/-- Polymorphic helper avoiding `encHandlerCall` unfolding inside `IsPPTOn.memoize`. -/
private theorem isPPTOn_memoSampleExp (P : PairingGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → P.G₀.Desc} {q : α → List Bool} {c : α → List (List Bool × ℕ)}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hq : ComputableInPolyTime q enc encBits)
    (hc : ComputableInPolyTime c enc (encMemoCache encBits encNat)) :
    IsPPTOn enc (encProd encNat (encMemoCache encBits encNat))
      (fun a => memoize (fun _ : List Bool => P.G₀.sampleExp (n a) (d a)) (q a) (c a)) :=
  IsPPTOn.memoize (compute := fun a _ => P.G₀.sampleExp (n a) (d a))
    (P.G₀.isPPTOn_sampleExp hn hd) hq hc

/-- Memoized miss branch of `simROMOracle` is uniform strict PPT via `IsPPTOn.memoize`. -/
private theorem isPPTOn_simMiss (P : PairingGroupFamily)
    (hcaller : ComputableInPolyTime (fun x : SimCaller P × (Bool × List Bool) × SimState => x.1)
      (encHandlerCall (encSimCaller P) encBool encSimState) (encSimCaller P))
    (hreq : ComputableInPolyTime (fun x : SimCaller P × (Bool × List Bool) × SimState => x.2.1)
      (encHandlerCall (encSimCaller P) encBool encSimState) (encProd encBool encBits))
    (hst : ComputableInPolyTime (fun x : SimCaller P × (Bool × List Bool) × SimState => x.2.2)
      (encHandlerCall (encSimCaller P) encBool encSimState) encSimState) :
    IsPPTOn (encHandlerCall (encSimCaller P) encBool encSimState)
      (encProd encBits encSimState)
      (fun x : SimCaller P × (Bool × List Bool) × SimState => do
        let p ← memoize (fun _ : List Bool => P.G₀.sampleExp x.1.secParam x.1.groupParameters)
          x.2.1.2 x.2.2.cache
        let base := if x.2.1.1 then x.1.leftOneWord else
          P.G₁.encode x.1.groupParameters (P.G₁.generator x.1.groupParameters)
        pure (P.G₁.smul (x.1.groupParameters, p.1, base), ⟨p.2, x.2.2.extractedTarget⟩)) := by
  have hmemo := isPPTOn_memoSampleExp P
    ((by fun_prop : ComputableInPolyTime SimCaller.secParam (encSimCaller P) encUnary).comp hcaller)
    ((by fun_prop : ComputableInPolyTime SimCaller.groupParameters (encSimCaller P)
      P.G₀.encDesc).comp hcaller)
    hreq.snd'
    ((by fun_prop : ComputableInPolyTime SimState.cache encSimState
      (encMemoCache encBits encNat)).comp hst)
  have h2 : ComputableInPolyTime
      (fun p : (SimCaller P × (Bool × List Bool) × SimState) × (ℕ × List (List Bool × ℕ)) => p)
      (encProd (encHandlerCall (encSimCaller P) encBool encSimState)
        (encProd encNat (encMemoCache encBits encNat)))
      (encProd (encHandlerCall (encSimCaller P) encBool encSimState)
        (encProd encNat (encMemoCache encBits encNat))) :=
    ComputableInPolyTime.id'
  have hp1 := h2.fst'
  have hp2 := h2.snd'
  have hd' : ComputableInPolyTime
      (fun p : (SimCaller P × (Bool × List Bool) × SimState) × (ℕ × List (List Bool × ℕ)) =>
        p.1.1.groupParameters)
      (encProd (encHandlerCall (encSimCaller P) encBool encSimState)
        (encProd encNat (encMemoCache encBits encNat))) P.G₀.encDesc :=
    (by fun_prop : ComputableInPolyTime SimCaller.groupParameters (encSimCaller P)
      P.G₀.encDesc).comp (hcaller.comp hp1)
  have hbase : ComputableInPolyTime
      (fun p : (SimCaller P × (Bool × List Bool) × SimState) × (ℕ × List (List Bool × ℕ)) =>
        if p.1.2.1.1 then p.1.1.leftOneWord else
          P.G₁.encode p.1.1.groupParameters (P.G₁.generator p.1.1.groupParameters))
      (encProd (encHandlerCall (encSimCaller P) encBool encSimState)
        (encProd encNat (encMemoCache encBits encNat))) encBits :=
    ComputableInPolyTime.ite' (hreq.fst'.comp hp1)
      ((by fun_prop : ComputableInPolyTime SimCaller.leftOneWord (encSimCaller P) encBits).comp
        (hcaller.comp hp1))
      (P.G₁.computableInPolyTime_encode_generator hd')
  have hsmul : ComputableInPolyTime
      (fun p : (SimCaller P × (Bool × List Bool) × SimState) × (ℕ × List (List Bool × ℕ)) =>
        P.G₁.smul (p.1.1.groupParameters, p.2.1,
          if p.1.2.1.1 then p.1.1.leftOneWord else
            P.G₁.encode p.1.1.groupParameters (P.G₁.generator p.1.1.groupParameters)))
      (encProd (encHandlerCall (encSimCaller P) encBool encSimState)
        (encProd encNat (encMemoCache encBits encNat))) encBits :=
    P.G₁.computableInPolyTime_smul.comp (hd'.prod (hp2.fst'.prod hbase))
  have hmkSt : ComputableInPolyTime
      (fun p : (SimCaller P × (Bool × List Bool) × SimState) × (ℕ × List (List Bool × ℕ)) =>
        ({ cache := p.2.2, extractedTarget := p.1.2.2.extractedTarget } : SimState))
      (encProd (encHandlerCall (encSimCaller P) encBool encSimState)
        (encProd encNat (encMemoCache encBits encNat))) encSimState :=
    (by fun_prop : ComputableInPolyTime
        (fun q : List (List Bool × ℕ) × Bool => (⟨q.1, q.2⟩ : SimState))
        (encProd (encMemoCache encBits encNat) encBool) encSimState).comp
      (hp2.snd'.prod ((by fun_prop : ComputableInPolyTime SimState.extractedTarget encSimState
        encBool).comp (hst.comp hp1)))
  exact hmemo.bind_with (hsmul.prod hmkSt).isPPTOn

/-- `simROMOracle` is uniform strict PPT on its handler call encoding via `IsPPTOn.memoize`. -/
private theorem isPPTOn_simROMOracle (P : PairingGroupFamily) :
    IsPPTOn (encHandlerCall (encSimCaller P) encBool encSimState)
      (encProd encBits encSimState)
      (fun x => simROMOracle P x.1.secParam x.1.groupParameters x.1.leftOneWord
        x.1.thirdOneWord x.1.idStar x.2.1 x.2.2) := by
  have h1 : ComputableInPolyTime (fun x : SimCaller P × (Bool × List Bool) × SimState => x)
      (encHandlerCall (encSimCaller P) encBool encSimState)
      (encHandlerCall (encSimCaller P) encBool encSimState) :=
    ComputableInPolyTime.id'
  have hcaller := h1.fst'
  have hreq := h1.snd'.fst'
  have hst := h1.snd'.snd'
  have hcache := (by fun_prop : ComputableInPolyTime SimState.cache encSimState
    (encMemoCache encBits encNat)).comp hst
  have hmkTrue := (by fun_prop : ComputableInPolyTime
    (fun c : List (List Bool × ℕ) => (⟨c, true⟩ : SimState))
    (encMemoCache encBits encNat) encSimState).comp hcache
  have hthird := (by fun_prop : ComputableInPolyTime SimCaller.thirdOneWord (encSimCaller P)
    encBits).comp hcaller
  have hid := (by fun_prop : ComputableInPolyTime SimCaller.idStar (encSimCaller P)
    encBits).comp hcaller
  have hhit : IsPPTOn (encHandlerCall (encSimCaller P) encBool encSimState)
      (encProd encBits encSimState)
      (fun x =>
        if x.2.1.1 then pure ([], ⟨x.2.2.cache, true⟩) else pure (x.1.thirdOneWord, x.2.2)) :=
    IsPPTOn.cond hreq.fst'
      (((ComputableInPolyTime.const ([] : List Bool)).prod hmkTrue).isPPTOn)
      ((hthird.prod hst).isPPTOn)
  exact IsPPTOn.cond (hreq.snd'.beq hid) hhit (isPPTOn_simMiss P hcaller hreq hst)

/-- Resource-allowance function for `simROMOracle`. -/
private def simResourceBound (P : PairingGroupFamily) (c₁ k₁ co ko : ℕ) (d : P.G₀.Desc)
    (r : List Bool) : ℕ :=
  8 * r.length + 2 * (c₁ * ((P.G₀.encDesc d).length + 1) ^ k₁) +
    4 * (co * ((P.G₀.encDesc d).length + 1) ^ ko) + 8

/-- Resource allowance bound for `simROMOracle` on valid group-element caller words, reusing
`memoize_cache_growth_le`. -/
private theorem simROMOracle_preserve (P : PairingGroupFamily)
    {c₁ k₁ co ko : ℕ}
    (hG₁ : ∀ (d : P.G₁.toFamily.Desc) (x : P.G₁.toFamily.Carrier d),
      (P.G₁.toFamily.encode d x).length ≤ c₁ * ((P.G₁.toFamily.encDesc d).length + 1) ^ k₁)
    (hord : ∀ d, (encNat (P.G₀.order d)).length ≤ co * ((P.G₀.encDesc d).length + 1) ^ ko)
    (n : ℕ) (d : P.G₀.Desc) (u₁ w₁ : P.G₁.Carrier d) (idStar : List Bool)
    (req : Bool × List Bool) (state : SimState) {res : List Bool × SimState}
    (hres : res ∈ (ProbComp.eval
      (simROMOracle P n d (P.G₁.encode d u₁) (P.G₁.encode d w₁) idStar req state)).support) :
    True ∧
    res.1.length ≤ simResourceBound P c₁ k₁ co ko d req.2 ∧
    (encSimState res.2).length ≤ (encSimState state).length +
      simResourceBound P c₁ k₁ co ko d req.2 := by
  have hG₁' : ∀ d (x : P.G₁.Carrier d),
      (P.G₁.encode d x).length ≤ c₁ * ((P.G₀.encDesc d).length + 1) ^ k₁ := hG₁
  unfold simResourceBound
  have hsmulLen : ∀ (t : ℕ) (b : Bool),
      (P.G₁.smul (d, t, if b then P.G₁.encode d u₁ else P.G₁.encode d (P.G₁.generator d))).length ≤
        c₁ * ((P.G₀.encDesc d).length + 1) ^ k₁ := fun t b => by
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, P.G₁.smul_encode] <;> exact hG₁' d _
  unfold simROMOracle at hres
  by_cases hEq : (req.2 == idStar) = true
  · simp only [hEq, ↓reduceIte] at hres
    rcases req with ⟨b, id⟩
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hres <;> rcases hres with rfl
    · have hw := hG₁' d w₁
      dsimp only
      exact ⟨trivial, by omega, by omega⟩
    · have hlenRes : (encSimState ⟨state.cache, true⟩).length =
          2 * (encMemoCache encBits encNat state.cache).length + 2 := by
        enc_len [encSimState_apply]
      have hlenSt : (encSimState state).length =
          2 * (encMemoCache encBits encNat state.cache).length + 1 +
            (encBool state.extractedTarget).length := by
        enc_len [encSimState_apply]
      refine ⟨trivial, by simp, ?_⟩
      dsimp only
      omega
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_memoize,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.support_pure,
      Set.mem_singleton_iff] at hres
    obtain ⟨⟨t, cache'⟩, hmem, rfl⟩ := hres
    have hgrowth := memoize_cache_growth_le encBits encNat
      (fun _ => ProbComp.eval (P.G₀.sampleExp n d)) req.2 state.cache
      (co * ((P.G₀.encDesc d).length + 1) ^ ko)
      (fun t' ht' => (length_encNat_mono (P.G₀.lt_order_of_mem_support_sampleExp ht').le).trans
        (hord d))
      (t, cache') hmem
    have hsm := hsmulLen t req.1
    have hlenRes : (encSimState ⟨cache', state.extractedTarget⟩).length =
        2 * (encMemoCache encBits encNat cache').length + 1 +
          (encBool state.extractedTarget).length := by
      enc_len [encSimState_apply]
    have hlenSt : (encSimState state).length =
        2 * (encMemoCache encBits encNat state.cache).length + 1 +
          (encBool state.extractedTarget).length := by
      enc_len [encSimState_apply]
    simp only [encBits_apply] at hgrowth
    dsimp only
    rw [hlenRes, hlenSt]
    exact ⟨trivial, by omega, by omega⟩

/-- Polynomial-time certificate for the `simROMOracle` resource-allowance function. -/
private theorem computableInPolyTime_simResources (P : PairingGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → P.G₀.Desc} (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (c₁ k₁ co ko : ℕ) :
    ComputableInPolyTime
      (fun pair : α × List Bool => simResourceBound P c₁ k₁ co ko (d pair.1) pair.2)
      (encProd enc encBits) encUnary := by
  unfold simResourceBound
  have hlenD : ComputableInPolyTime (fun p : α × List Bool => (P.G₀.encDesc (d p.1)).length + 1)
      (encProd enc encBits) encUnary := by
    fun_prop
  fun_prop

/-- Generic uniform strict-PPT certificate for running any oracle-PPT program against
`simROMOracle` parameterized by a DBDH input and target identity extracted in polynomial time. -/
private theorem isPPTOn_simOracleRun (P : PairingGroupFamily) {Caller α β : Type}
    {encC : Caller ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {prog : α → FunctionOracleComp Bool β} (hprog : IsOraclePPTOn encA encB prog)
    {toIn : Caller → P.DBDHInput} (htoIn : ComputableInPolyTime toIn encC P.encDBDHInput)
    {toId : Caller → List Bool} (htoId : ComputableInPolyTime toId encC encBits)
    {prep : Caller → α} (hprep : ComputableInPolyTime prep encC encA)
    {init : Caller → SimState} (hinit : ComputableInPolyTime init encC encSimState) :
    IsPPTOn encC (encProd encB encSimState)
      (fun c => (ProbOracleComp.runState (prog (prep c))
        (simROMOracle P (toIn c).secParam (toIn c).groupParameters
          (P.G₁.encode _ (toIn c).leftOne) (P.G₁.encode _ (toIn c).thirdOne) (toId c))).run
        (init c)) := by
  obtain ⟨c₁, k₁, hG₁⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨co, ko, hord⟩ := P.G₀.computableInPolyTime_order.polyBounded_length.exists_le
  have hpre : ComputableInPolyTime
      (fun p : Caller × (Bool × List Bool) × SimState =>
        (⟨(toIn p.1).secParam, (toIn p.1).groupParameters,
          P.G₁.encode _ (toIn p.1).leftOne, P.G₁.encode _ (toIn p.1).thirdOne,
          toId p.1⟩, p.2))
      (encHandlerCall encC encBool encSimState)
      (encHandlerCall (encSimCaller P) encBool encSimState) := by
    dsimp only [encHandlerCall]
    fun_prop
  have hd : ComputableInPolyTime (fun c => (toIn c).groupParameters) encC P.G₀.encDesc := by
    fun_prop
  have horacle : IsPPTOn (encHandlerCall encC encBool encSimState) (encProd encBits encSimState)
      (fun ⟨c, req, s⟩ =>
        simROMOracle P (toIn c).secParam (toIn c).groupParameters
          (P.G₁.encode _ (toIn c).leftOne) (P.G₁.encode _ (toIn c).thirdOne) (toId c) req s) :=
    (isPPTOn_simROMOracle P).preprocess hpre
  have hpres : ∀ (c : Caller) (req : Bool × List Bool) (s : SimState),
      True → ∀ res ∈ (ProbComp.eval (simROMOracle P (toIn c).secParam (toIn c).groupParameters
        (P.G₁.encode _ (toIn c).leftOne) (P.G₁.encode _ (toIn c).thirdOne) (toId c) req s)).support,
      True ∧ res.1.length ≤ simResourceBound P c₁ k₁ co ko (toIn c).groupParameters req.2 ∧
        (encSimState res.2).length ≤ (encSimState s).length +
          simResourceBound P c₁ k₁ co ko (toIn c).groupParameters req.2 :=
    fun c req s _ _ hres => simROMOracle_preserve P hG₁ hord (toIn c).secParam
      (toIn c).groupParameters (toIn c).leftOne (toIn c).thirdOne (toId c) req s hres
  exact hprog.isPPTOn_runState
    (oracle := fun c req s => simROMOracle P (toIn c).secParam (toIn c).groupParameters
      (P.G₁.encode _ (toIn c).leftOne) (P.G₁.encode _ (toIn c).thirdOne) (toId c) req s)
    (resources := fun c r => simResourceBound P c₁ k₁ co ko (toIn c).groupParameters r)
    hprep horacle hinit (fun _ _ => True) (fun _ => trivial)
    (computableInPolyTime_simResources P hd c₁ k₁ co ko) hpres

private theorem isPPTOn_bfChooseRun (P : PairingGroupFamily)
    {adversary : SelectiveIBEAdversaryOf (List Bool) Bool} (hA : adversary.IsPPT encBits) :
    IsPPTOn (encProd P.encDBDHInput (encProd encBits encBits))
      (encProd (encChoiceOut encBits) encSimState)
      (fun a => (ProbOracleComp.runState (adversary.choose a.1.secParam a.2.2
        (encProd P.G₀.encDesc encBits (a.1.groupParameters, P.G₀.encode _ a.1.leftZero)))
          (simROMOracle P a.1.secParam a.1.groupParameters (P.G₁.encode _ a.1.leftOne)
            (P.G₁.encode _ a.1.thirdOne) a.2.1)).run ⟨[], false⟩) := by
  refine isPPTOn_simOracleRun P hA.choose
    (toIn := fun a : P.DBDHInput × List Bool × List Bool => a.1)
    (toId := fun a : P.DBDHInput × List Bool × List Bool => a.2.1)
    (prep := fun a : P.DBDHInput × List Bool × List Bool => (a.1.secParam, a.2.2,
      encProd P.G₀.encDesc encBits (a.1.groupParameters, P.G₀.encode _ a.1.leftZero)))
    (init := fun _ : P.DBDHInput × List Bool × List Bool => ⟨[], false⟩)
    ?_ ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · realize_ppt
  · realize_ppt

private theorem isPPTOn_bfGuessRun (P : PairingGroupFamily)
    {adversary : SelectiveIBEAdversaryOf (List Bool) Bool} (hA : adversary.IsPPT encBits)
    (bit : Bool) :
    IsPPTOn (encProd (encProd P.encDBDHInput (encProd encBits encBits))
        (encProd (encChoiceOut encBits) encSimState))
      (encProd encBool encSimState)
      (fun p => (ProbOracleComp.runState (adversary.guess p.1.1.secParam p.2.1.2
        (encProd encBits encBits (P.G₀.encode _ p.1.1.rightZero,
          P.GT.add (p.1.1.groupParameters, if bit then p.2.1.1.2 else p.2.1.1.1,
            P.GT.encode _ p.1.1.candidateTarget))))
          (simROMOracle P p.1.1.secParam p.1.1.groupParameters (P.G₁.encode _ p.1.1.leftOne)
            (P.G₁.encode _ p.1.1.thirdOne) p.1.2.1)).run p.2.2) := by
  refine isPPTOn_simOracleRun P hA.guess
    (toIn := fun p : (P.DBDHInput × List Bool × List Bool) × ChoiceOut (List Bool) × SimState =>
      p.1.1)
    (toId := fun p : (P.DBDHInput × List Bool × List Bool) × ChoiceOut (List Bool) × SimState =>
      p.1.2.1)
    (prep := fun p : (P.DBDHInput × List Bool × List Bool) × ChoiceOut (List Bool) × SimState =>
      (p.1.1.secParam, p.2.1.2, encProd encBits encBits (P.G₀.encode _ p.1.1.rightZero,
        P.GT.add (p.1.1.groupParameters, if bit then p.2.1.1.2 else p.2.1.1.1,
          P.GT.encode _ p.1.1.candidateTarget))))
    (init := fun p : (P.DBDHInput × List Bool × List Bool) × ChoiceOut (List Bool) × SimState =>
      p.2.2)
    ?_ ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · dsimp only [encGuessInput, encChoiceOut]
    cases bit <;> realize_ppt
  · dsimp only [encChoiceOut]; fun_prop

private theorem isPPTOn_bfChallengeBranch (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily)
    {adversary : SelectiveIBEAdversaryOf (List Bool) Bool} (hA : adversary.IsPPT encBits)
    (bit : Bool) :
    IsPPTOn (encProd (encProd P.encDBDHInput (encProd encBits encBits))
        (encProd (encChoiceOut encBits) encSimState)) encBool (fun p =>
      if cm.isElem p.1.1.groupParameters p.2.1.1.1 && cm.isElem p.1.1.groupParameters p.2.1.1.2
      then do
        let out₂ ← (ProbOracleComp.runState (adversary.guess p.1.1.secParam p.2.1.2
          (encProd encBits encBits (P.G₀.encode _ p.1.1.rightZero,
            P.GT.add (p.1.1.groupParameters, if bit then p.2.1.1.2 else p.2.1.1.1,
              P.GT.encode _ p.1.1.candidateTarget))))
            (simROMOracle P p.1.1.secParam p.1.1.groupParameters (P.G₁.encode _ p.1.1.leftOne)
              (P.G₁.encode _ p.1.1.thirdOne) p.1.2.1)).run p.2.2
        return out₂.1 && !out₂.2.extractedTarget
      else return false) := by
  have hm := cm.computableInPolyTime_isElem
  have hguess := isPPTOn_bfGuessRun P hA bit
  dsimp only [encChoiceOut] at hguess ⊢
  realize_ppt

/-- **Uniform strict-PPT certificate** for `bfDBDHDistinguisher`. -/
theorem isPPT_bfDBDHDistinguisher (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily)
    {adversary : SelectiveIBEAdversaryOf (List Bool) Bool} (hA : adversary.IsPPT encBits)
    (bit : Bool) :
    (bfDBDHDistinguisher P cm adversary bit).IsPPT := by
  let stage1 (x : P.DBDHInput) (t : List Bool × List Bool) : ProbComp Bool := do
    let out₁ ← (ProbOracleComp.runState (adversary.choose x.secParam t.2
      (encProd P.G₀.encDesc encBits (x.groupParameters, P.G₀.encode _ x.leftZero)))
      (simROMOracle P x.secParam x.groupParameters (P.G₁.encode _ x.leftOne)
        (P.G₁.encode _ x.thirdOne) t.1)).run ⟨[], false⟩
    if cm.isElem x.groupParameters out₁.1.1.1 && cm.isElem x.groupParameters out₁.1.1.2
    then do
      let out₂ ← (ProbOracleComp.runState (adversary.guess x.secParam out₁.1.2
        (encProd encBits encBits (P.G₀.encode _ x.rightZero,
          P.GT.add (x.groupParameters, if bit then out₁.1.1.2 else out₁.1.1.1,
            P.GT.encode _ x.candidateTarget))))
        (simROMOracle P x.secParam x.groupParameters (P.G₁.encode _ x.leftOne)
          (P.G₁.encode _ x.thirdOne) t.1)).run out₁.2
      return out₂.1 && !out₂.2.extractedTarget
    else return false
  have hstage1 : IsPPTOn (encProd P.encDBDHInput (encProd encBits encBits)) encBool
      (fun a => stage1 a.1 a.2) :=
    (isPPTOn_bfChooseRun P hA).bind_with (isPPTOn_bfChallengeBranch P cm hA bit)
  have hn : ComputableInPolyTime (fun x : P.DBDHInput => x.secParam) P.encDBDHInput encUnary := by
    fun_prop
  have hall := (hA.target.preprocess hn).bind_with (second := stage1) hstage1
  unfold PairingGroupFamily.DBDHDistinguisher.IsPPT
  have hEq : (fun a : P.DBDHInput => do let b ← adversary.target a.secParam; stage1 a b) =
      fun x : P.DBDHInput => bfDBDHDistinguisher P cm adversary bit x.secParam x.groupParameters
        x.leftZero x.leftOne x.rightZero x.thirdOne x.candidateTarget := by
    funext x
    unfold bfDBDHDistinguisher
    rfl
  exact hEq ▸ hall

/-! ### Exact and approximate simulation hops -/

/-- Ideal (exact-uniform) twin of `SimState` storing `ZMod q` scalars. -/
private structure IdealSimState (P : PairingGroupFamily) (d : P.G₀.Desc) : Type where
  /-- Association list mapping queried non-target identities to sampled `ZMod q` scalars. -/
  cache : List (List Bool × ZMod (P.G₀.order d))
  /-- Whether `Extract(id*)` was queried on the target identity. -/
  extractedTarget : Bool

/-- Project natural exponents in `SimState` to `ZMod (P.G₀.order d)`. -/
private def castSimState (P : PairingGroupFamily) (d : P.G₀.Desc) (s : SimState) :
    IdealSimState P d :=
  ⟨s.cache.map fun e => (e.1, (e.2 : ZMod (P.G₀.order d))), s.extractedTarget⟩

/-- Exact-uniform twin of `simROMOracle`, memoizing `ZMod (P.G₀.order d)` via `Cslib.memoize`. -/
private noncomputable def idealSimOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u₁ w₁ : P.G₁.Carrier d) (idStar : List Bool) (request : Bool × List Bool)
    (state : IdealSimState P d) : PMF (List Bool × IdealSimState P d) :=
  if request.2 == idStar then
    if request.1 then
      PMF.pure ([], ⟨state.cache, true⟩)
    else
      PMF.pure (P.G₁.encode d w₁, state)
  else
    (memoize (fun _ : List Bool => PMF.uniformOfFintype (ZMod (P.G₀.order d))) request.2
      state.cache).map fun (t, cache') =>
      let base := if request.1 then u₁ else P.G₁.generator d
      (P.G₁.encode d (t • base), ⟨cache', state.extractedTarget⟩)

/-- `CloseTo` congruence through `Cslib.memoize` for pointwise-close sampler distributions. -/
private theorem closeTo_memoize {Key Value : Type} [BEq Key]
    (d₁ d₂ : Key → PMF Value) (k : Key) (cache : List (Key × Value)) {ε : ℝ≥0∞}
    (h : CloseTo (d₁ k) (d₂ k) ε) :
    CloseTo (memoize d₁ k cache) (memoize d₂ k cache) ε := by
  cases hlk : cache.lookup k with
  | some v =>
    rw [memoize_of_some _ _ _ _ hlk, memoize_of_some _ _ _ _ hlk]
    exact (CloseTo.refl _).mono zero_le
  | none =>
    rw [memoize_of_none _ _ _ hlk, memoize_of_none _ _ _ hlk]
    exact h.map fun v => (v, (k, v) :: cache)

/-- One call of `simROMOracle` commutes with `castSimState` to `idealSimOracle` within
`1 / 2 ^ n`, via `ProbComp.eval_memoize` and `Cslib.memoize_map`. -/
private theorem closeTo_simROMOracle_idealSimOracle (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (u₁ w₁ : P.G₁.Carrier d) (idStar : List Bool) (request : Bool × List Bool) (state : SimState) :
    CloseTo
      ((ProbComp.eval
          (simROMOracle P n d (P.G₁.encode d u₁) (P.G₁.encode d w₁) idStar request state)).map
        fun x => (x.1, castSimState P d x.2))
      (idealSimOracle P d u₁ w₁ idStar request (castSimState P d state))
      ((1 : ℝ≥0∞) / 2 ^ n) := by
  unfold simROMOracle idealSimOracle
  by_cases hEq : (request.2 == idStar) = true
  · simp only [hEq, ↓reduceIte]
    cases request.1 <;> simp only [↓reduceIte, Bool.false_eq_true, ProbComp.eval_pure, PMF.pure_map]
    · exact (CloseTo.refl _).mono zero_le
    · exact (CloseTo.refl _).mono zero_le
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_memoize,
      ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    let post : ZMod (P.G₀.order d) × List (List Bool × ZMod (P.G₀.order d)) →
        List Bool × IdealSimState P d :=
      fun p =>
        (P.G₁.encode d (p.1 • if request.1 then u₁ else P.G₁.generator d),
          ⟨p.2, state.extractedTarget⟩)
    have hmap :
        ((memoize (fun _ : List Bool => ProbComp.eval (P.G₀.sampleExp n d)) request.2
            state.cache).bind fun p => PMF.pure
              (P.G₁.smul (d, p.1, if request.1 then P.G₁.encode d u₁
                else P.G₁.encode d (P.G₁.generator d)),
                castSimState P d ⟨p.2, state.extractedTarget⟩)) =
          (memoize (fun _ : List Bool =>
              (ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d)))
            request.2 (castSimState P d state).cache).map post := by
      have hmem := memoize_map (m := PMF) (Function.Embedding.refl (List Bool))
        (Nat.cast : ℕ → ZMod (P.G₀.order d))
        (fun _ => ProbComp.eval (P.G₀.sampleExp n d))
        (fun _ => (ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d)))
        (fun _ => rfl) request.2 state.cache
      rw [PMF.map] at *
      have hlhs : ((memoize (fun _ : List Bool => ProbComp.eval (P.G₀.sampleExp n d))
            request.2 state.cache).bind fun p =>
          PMF.pure (P.G₁.smul (d, p.1, if request.1 then P.G₁.encode d u₁
            else P.G₁.encode d (P.G₁.generator d)),
            castSimState P d ⟨p.2, state.extractedTarget⟩)) =
          ((fun result => (Nat.cast result.1, result.2.map fun e =>
            ((Function.Embedding.refl (List Bool)) e.1, (e.2 : ZMod (P.G₀.order d))))) <$>
            memoize (fun _ : List Bool => ProbComp.eval (P.G₀.sampleExp n d))
              request.2 state.cache).map post := by
        change _ = (PMF.map _ _).map post
        rw [PMF.map_comp, PMF.map]
        congr 1 with ⟨t, cache'⟩ : 1
        cases hreq : request.1 <;>
          simp [post, castSimState, Function.comp_def, P.G₁.smul_encode, hreq]
      rw [hlhs, hmem]
      rfl
    have hcloseMemo := closeTo_memoize
      (fun _ : List Bool =>
        (ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d)))
      (fun _ : List Bool => PMF.uniformOfFintype (ZMod (P.G₀.order d)))
      request.2 (castSimState P d state).cache
      (by simpa only [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one,
          ENNReal.coe_pow, ENNReal.coe_ofNat] using (P.G₀.closeTo_uniform_sampleExp n d).symm)
    rw [hmap]
    exact hcloseMemo.map post

/-- Running a `Q`-query `FunctionOracleComp Bool` against `simROMOracle` commutes with
`castSimState` to `idealSimOracle` within `Q / 2 ^ n`. -/
private theorem closeTo_runState_sim_ideal (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (u₁ w₁ : P.G₁.Carrier d) (idStar : List Bool) {α : Type}
    (prog : FunctionOracleComp Bool α) {Q : ℕ} (hQ : prog.IsQueryBounded Q) (state : SimState) :
    CloseTo
      ((ProbComp.eval ((ProbOracleComp.runState prog
          (simROMOracle P n d (P.G₁.encode d u₁) (P.G₁.encode d w₁) idStar)).run state)).map
        fun x => (x.1, castSimState P d x.2))
      (ProbOracleComp.runWith (idealSimOracle P d u₁ w₁ idStar) prog (castSimState P d state))
      ((Q : ℝ≥0∞) * (1 / 2 ^ n)) := by
  rw [ProbOracleComp.eval_runState]
  exact ProbOracleComp.closeTo_runWith_map_of_isQueryBounded _ _ (castSimState P d) (1 / 2 ^ n)
    (closeTo_simROMOracle_idealSimOracle P n d u₁ w₁ idStar) hQ state

/-- Pre-sampling `H₁(idStar)` commutes with `realROMOracle`. -/
private noncomputable def preloadTarget (P : PairingGroupFamily) (d : P.G₀.Desc)
    (idStar : List Bool) (s : RealROMState P d) : PMF (RealROMState P d) :=
  (RandomOracle.answer
    (fun _ : List Bool =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₁.generator d))
    idStar s.1).map fun ⟨_, cache'⟩ => (cache', s.2)

private theorem preloadTarget_step (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) (idStar : List Bool) (req : Bool × List Bool)
    (st : RealROMState P d) :
    ((realROMOracle P d s idStar req st).bind fun x => (preloadTarget P d idStar x.2).map
        (x.1, ·)) =
      (preloadTarget P d idStar st).bind (realROMOracle P d s idStar req) := by
  let dist : List Bool → PMF (P.G₁.Carrier d) := fun _ =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₁.generator d)
  let outFun (q : P.G₁.Carrier d) : List Bool :=
    if req.1 then P.G₁.encode d (extractKey s q) else P.G₁.encode d q
  let b' : Bool := if req.1 then st.2 || (req.2 == idStar) else st.2
  have hcomm := congrArg
    (PMF.map fun p : (P.G₁.Carrier d × P.G₁.Carrier d) ×
        RandomOracle.Cache (fun _ : List Bool => P.G₁.Carrier d) =>
      (outFun p.1.1, (p.2, b')))
    (RandomOracle.answer_comm dist req.2 idStar st.1)
  cases hreq : req.1 <;>
    simpa only [realROMOracle, preloadTarget, outFun, b', hreq, ↓reduceIte, Bool.false_eq_true,
      PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def] using hcomm

/-- Running any `FunctionOracleComp` against `realROMOracle` commutes with `preloadTarget`. -/
private theorem runWith_preloadTarget (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) (idStar : List Bool) {α : Type}
    (prog : FunctionOracleComp Bool α) (st : RealROMState P d) :
    ((ProbOracleComp.runWith (realROMOracle P d s idStar) prog st).bind fun x =>
        (preloadTarget P d idStar x.2).map (x.1, ·)) =
      (preloadTarget P d idStar st).bind fun st' =>
        ProbOracleComp.runWith (realROMOracle P d s idStar) prog st' := by
  exact ProbOracleComp.runWith_simulation
    (realROMOracle P d s idStar) (realROMOracle P d s idStar)
    (preloadTarget P d idStar) (preloadTarget_step P d s idStar) prog st

/-- Embed `IdealSimState` into `RealROMState` via `RandomOracle.ofList` and `idStar ↦ some w₁`.
-/
private def embedSimState (P : PairingGroupFamily) (d : P.G₀.Desc) (idStar : List Bool)
    (w₁ : P.G₁.Carrier d) (s : IdealSimState P d) : RealROMState P d :=
  (Function.update
    (RandomOracle.ofList (s.cache.map fun e => (e.1, e.2 • P.G₁.generator d))) idStar (some w₁),
    s.extractedTarget)

/-- Updating an unrelated cache key commutes with `RandomOracle.answer`. -/
private theorem answer_update_of_ne {Query Value : Type} [DecidableEq Query]
    (dist : Query → PMF Value) {q idStar : Query} (hEq : q ≠ idStar) (w : Value)
    (cache : RandomOracle.Cache (fun _ : Query => Value)) :
    RandomOracle.answer dist q (Function.update cache idStar (some w)) =
      (RandomOracle.answer dist q cache).map fun (v, c') =>
        (v, Function.update c' idStar (some w)) := by
  cases hlk : cache q with
  | some v => simp [RandomOracle.answer, Function.update_of_ne hEq, hlk]
  | none =>
    simp only [RandomOracle.answer, Function.update_of_ne hEq, hlk, PMF.map_comp,
      Function.comp_def]
    congr 1 with v : 1
    rw [Function.update_comm hEq]

/-- One-step correspondence between `idealSimOracle` (on `α • g₁`, `w₁`) and `realROMOracle` (on
master secret `α`) under `embedSimState`, up to extraction of `idStar`. -/
private theorem idealSimOracle_step_embed (P : PairingGroupFamily) (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) (w₁ : P.G₁.Carrier d) (idStar : List Bool)
    (req : Bool × List Bool) (s : IdealSimState P d) :
    ((idealSimOracle P d (α • P.G₁.generator d) w₁ idStar req s).map fun x =>
        (x.1, embedSimState P d idStar w₁ x.2, x.2.extractedTarget)) =
      if req.1 && (req.2 == idStar) then
        PMF.pure ([], (embedSimState P d idStar w₁ ⟨s.cache, true⟩), true)
      else
        (realROMOracle P d α idStar req (embedSimState P d idStar w₁ s)).map fun y =>
          (y.1, y.2, y.2.2) := by
  unfold idealSimOracle realROMOracle
  dsimp only [embedSimState]
  by_cases hEq : req.2 = idStar
  · subst hEq
    cases req.1 <;> simp [RandomOracle.answer]
  · have hbeq : (req.2 == idStar) = false := beq_false_of_ne hEq
    simp only [hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    let dist : List Bool → PMF (P.G₁.Carrier d) := fun _ =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₁.generator d)
    let mapped := s.cache.map fun e => (e.1, e.2 • P.G₁.generator d)
    have hmem :
        ((memoize (fun _ : List Bool => PMF.uniformOfFintype (ZMod (P.G₀.order d))) req.2
            s.cache).map fun r =>
              (r.1 • P.G₁.generator d, r.2.map fun e => (e.1, e.2 • P.G₁.generator d))) =
          memoize dist req.2 mapped :=
      memoize_map (m := PMF) (Function.Embedding.refl (List Bool)) (· • P.G₁.generator d)
        (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))) dist (fun _ => rfl) req.2 s.cache
    have hofList := RandomOracle.memoize_map_ofList dist req.2 mapped
    have hansUpd := answer_update_of_ne dist hEq w₁ (RandomOracle.ofList mapped)
    let post : P.G₁.Carrier d × RandomOracle.Cache (fun _ : List Bool => P.G₁.Carrier d) →
        List Bool × RealROMState P d × Bool :=
      fun (q, c') =>
        (if req.1 then P.G₁.encode d (extractKey α q) else P.G₁.encode d q,
          (Function.update c' idStar (some w₁), s.extractedTarget), s.extractedTarget)
    have hlhs :
        (((memoize (fun _ : List Bool => PMF.uniformOfFintype (ZMod (P.G₀.order d))) req.2
            s.cache).map fun (t, cache') =>
              let base := if req.1 then α • P.G₁.generator d else P.G₁.generator d
              (P.G₁.encode d (t • base),
                ({ cache := cache', extractedTarget := s.extractedTarget } :
                  IdealSimState P d))).map fun x =>
              (x.1,
                (Function.update
                  (RandomOracle.ofList (x.2.cache.map fun e => (e.1, e.2 • P.G₁.generator d)))
                  idStar (some w₁), x.2.extractedTarget),
                x.2.extractedTarget)) =
          (((memoize (fun _ : List Bool => PMF.uniformOfFintype (ZMod (P.G₀.order d))) req.2
              s.cache).map fun r =>
                (r.1 • P.G₁.generator d, r.2.map fun e => (e.1, e.2 • P.G₁.generator d))).map
              fun (q, mc') => (q, RandomOracle.ofList mc')).map post := by
      simp only [PMF.map_comp, Function.comp_def, post]
      congr 1 with ⟨t, cache'⟩ : 1
      cases req.1 <;> simp [extractKey, smul_comm t α]
    have hrhs :
        ((RandomOracle.answer dist req.2
            (Function.update (RandomOracle.ofList mapped) idStar (some w₁))).map fun ⟨q, c'⟩ =>
              if req.1 then
                (P.G₁.encode d (extractKey α q), (c', s.extractedTarget || false))
              else
                (P.G₁.encode d q, (c', s.extractedTarget))).map (fun y => (y.1, y.2, y.2.2)) =
          (RandomOracle.answer dist req.2 (RandomOracle.ofList mapped)).map post := by
      rw [hansUpd]
      simp only [Bool.or_false, PMF.map_comp, Function.comp_def, post]
      congr 1 with ⟨q, c'⟩ : 1
      cases req.1 <;> rfl
    rw [hlhs, hmem, hofList, hrhs]

/-- Once a monotone `bad` flag is `true`, masking the output with `!bad` yields `PMF.pure false`.
-/
private theorem map_runWith_eq_pure_false_of_bad {σ Query : Type}
    (O : (q : Query) → StateT σ PMF (List Bool)) (b : σ → Bool)
    (habs : ∀ q st, b st = true → ∀ a s', (a, s') ∈ (O q st).support → b s' = true)
    (p : ProbOracleComp (fun _ : Query => List Bool) Bool) (st : σ) (hst : b st = true) :
    (ProbOracleComp.runWith O p st).map (fun x => x.1 && !b x.2) = PMF.pure false := by
  rw [Cslib.Probability.PMF.map_eq_pure_iff]
  intro ⟨res, st'⟩ hout
  have hst' := ProbOracleComp.runWith_invariant O (fun s => b s = true) habs p st hst res st' hout
  simp [hst']

/-- Both `idealSimOracle` and `realROMOracle` keep `extractedTarget = true` once set. -/
private theorem idealSimOracle_bad_absorb (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u₁ w₁ : P.G₁.Carrier d) (idStar : List Bool) (req : Bool × List Bool)
    (st : IdealSimState P d) (hst : st.extractedTarget = true) {a : List Bool}
    {st' : IdealSimState P d} (hx : (a, st') ∈ (idealSimOracle P d u₁ w₁ idStar req st).support) :
    st'.extractedTarget = true := by
  unfold idealSimOracle at hx
  by_cases h1 : (req.2 == idStar) = true
  · simp only [h1, ↓reduceIte] at hx
    rcases req with ⟨b, id⟩
    cases b <;>
      simp only [↓reduceIte, Bool.false_eq_true, PMF.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hx <;>
      obtain ⟨_, rfl⟩ := hx <;> first | rfl | exact hst
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff, Prod.mk.injEq] at hx
    obtain ⟨⟨_, _⟩, _, _, rfl⟩ := hx; exact hst

private theorem realROMOracle_bad_absorb (P : PairingGroupFamily) (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) (idStar : List Bool) (req : Bool × List Bool)
    (st : RealROMState P d) (hst : st.2 = true) {a : List Bool} {st' : RealROMState P d}
    (hy : (a, st') ∈ (realROMOracle P d α idStar req st).support) : st'.2 = true := by
  simp only [realROMOracle, PMF.mem_support_map_iff] at hy
  obtain ⟨⟨q0, ca'⟩, _, hres⟩ := hy
  rcases req with ⟨b, id⟩
  cases b <;>
    simp only [↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hres <;>
    obtain ⟨_, rfl⟩ := hres <;> simp [hst]

/-- Any `FunctionOracleComp Bool Bool` masked by `!extractedTarget` has identical distributions
under `idealSimOracle` and `realROMOracle` (via `embedSimState`). -/
private theorem idealSim_prog_eq_realROM_prog (P : PairingGroupFamily) (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) (w₁ : P.G₁.Carrier d) (idStar : List Bool)
    (prog : FunctionOracleComp Bool Bool) :
    ∀ s : IdealSimState P d,
      (ProbOracleComp.runWith (idealSimOracle P d (α • P.G₁.generator d) w₁ idStar) prog s).map
        (fun x => x.1 && !x.2.extractedTarget) =
      (ProbOracleComp.runWith (realROMOracle P d α idStar) prog
        (embedSimState P d idStar w₁ s)).map (fun y => y.1 && !y.2.2) := by
  let O₁ := idealSimOracle P d (α • P.G₁.generator d) w₁ idStar
  let O₂ := realROMOracle P d α idStar
  have habs₁ : ∀ q st, st.extractedTarget = true →
      ∀ a s', (a, s') ∈ (O₁ q st).support → s'.extractedTarget = true := fun q st hst _ _ hx =>
    idealSimOracle_bad_absorb P d (α • P.G₁.generator d) w₁ idStar q st hst hx
  have habs₂ : ∀ q st, st.2 = true → ∀ a s', (a, s') ∈ (O₂ q st).support → s'.2 = true :=
    fun q st hst _ _ hy => realROMOracle_bad_absorb P d α idStar q st hst hy
  induction prog using ProbOracleComp.induction with
  | pure a =>
    intro s
    simp [embedSimState]
  | sample_bind n cont ih =>
    intro s
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    congr 1 with i : 1
    exact ih i s
  | query_bind req cont ih =>
    intro s
    by_cases hs : s.extractedTarget = true
    · exact (map_runWith_eq_pure_false_of_bad O₁ IdealSimState.extractedTarget habs₁ _ s hs).trans
        (map_runWith_eq_pure_false_of_bad O₂ Prod.snd habs₂ _
          (embedSimState P d idStar w₁ s) hs).symm
    · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
      by_cases hkill : (req.1 && (req.2 == idStar)) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at hkill
        have h1 : ((O₁ req s).bind fun x =>
            (ProbOracleComp.runWith O₁ (cont x.1) x.2).map
              fun z => z.1 && !z.2.extractedTarget) = PMF.pure false := by
          simp only [O₁, idealSimOracle, hkill.1, hkill.2, beq_self_eq_true, ↓reduceIte,
            PMF.pure_bind]
          exact map_runWith_eq_pure_false_of_bad O₁ IdealSimState.extractedTarget habs₁
            (cont []) ⟨s.cache, true⟩ rfl
        have h2 : ((O₂ req (embedSimState P d idStar w₁ s)).bind fun y =>
            (ProbOracleComp.runWith O₂ (cont y.1) y.2).map fun z => z.1 && !z.2.2) =
            PMF.pure false := by
          simp only [O₂, realROMOracle, RandomOracle.answer, embedSimState, hkill.1, hkill.2,
            Function.update_self, beq_self_eq_true, Bool.or_true, ↓reduceIte, PMF.pure_map,
            PMF.pure_bind]
          exact map_runWith_eq_pure_false_of_bad O₂ Prod.snd habs₂ (cont _) _ rfl
        exact h1.trans h2.symm
      · have hst' := idealSimOracle_step_embed P d α w₁ idStar req s
        simp only [hkill, Bool.false_eq_true, ↓reduceIte] at hst'
        have hcongr := congrArg (fun μ => μ.bind fun t : List Bool × RealROMState P d × Bool =>
          (ProbOracleComp.runWith O₂ (cont t.1) t.2.1).map fun z => z.1 && !z.2.2) hst'
        simp only [PMF.bind_map, Function.comp_def] at hcongr
        trans ((O₁ req s).bind fun x =>
            (ProbOracleComp.runWith O₂ (cont x.1) (embedSimState P d idStar w₁ x.2)).map
              fun z => z.1 && !z.2.2)
        · congr 1 with x : 1
          exact ih x.1 x.2
        · exact hcongr

/-- Combined two-stage game equality between `idealSimOracle` (on DBDH real tuple) and
`realROMOracle` (with preloaded `H₁(id*) = γ • g₁`). -/
private theorem idealSim_eq_idealReal (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily) (d : P.G₀.Desc)
    (adversary : SelectiveIBEAdversaryOf (List Bool) Bool) (bit : Bool) (n : ℕ)
    (idStar st₀ : List Bool) (α β γ : ZMod (P.G₀.order d)) :
    let u₀ := α • P.G₀.generator d
    let u₁ := α • P.G₁.generator d
    let v₀ := β • P.G₀.generator d
    let w₁ := γ • P.G₁.generator d
    let z := (α * β * γ) • P.GT.generator d
    let mpk := encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀)
    ((ProbOracleComp.runWith (idealSimOracle P d u₁ w₁ idStar)
        (adversary.choose n st₀ mpk) ⟨[], false⟩).bind fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, sim₁⟩ =>
      if cm.isElem d m₀ && cm.isElem d m₁ then
        let ct := encProd encBits encBits
          (P.G₀.encode d v₀, P.GT.add (d, if bit then m₁ else m₀, P.GT.encode d z))
        (ProbOracleComp.runWith (idealSimOracle P d u₁ w₁ idStar)
          (adversary.guess n st₁ ct) sim₁).map fun ⟨guess, sim₂⟩ => guess && !sim₂.extractedTarget
      else PMF.pure false) =
    ((ProbOracleComp.runWith (realROMOracle P d α idStar)
        (adversary.choose n st₀ mpk) (Function.update (fun _ => none) idStar (some w₁), false)).bind
      fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, real₁⟩ =>
        if cm.isElem d m₀ && cm.isElem d m₁ then
          let ct := encProd encBits encBits
            (P.G₀.encode d v₀, P.GT.add (d, if bit then m₁ else m₀,
              P.GT.encode d (β • P.pair d u₀ w₁)))
          (ProbOracleComp.runWith (realROMOracle P d α idStar)
            (adversary.guess n st₁ ct) real₁).map fun ⟨guess, real₂⟩ => guess && !real₂.2
        else PMF.pure false) := by
  intro u₀ u₁ v₀ w₁ z mpk
  have hpair_eq : β • P.pair d u₀ w₁ = z := by
    simp only [u₀, w₁, z, P.pair_smul_generator_smul_generator, smul_smul]
    congr 1; ring
  rw [hpair_eq]
  let combined : FunctionOracleComp Bool Bool := do
    let out₁ ← adversary.choose n st₀ mpk
    if cm.isElem d out₁.1.1 && cm.isElem d out₁.1.2 then
      let ct := encProd encBits encBits
        (P.G₀.encode d v₀, P.GT.add (d, if bit then out₁.1.2 else out₁.1.1, P.GT.encode d z))
      adversary.guess n out₁.2 ct
    else
      return false
  have hinit : embedSimState P d idStar w₁ ⟨[], false⟩ =
      (Function.update (fun _ => none) idStar (some w₁), false) := by
    simp [embedSimState]
  have hfold : ∀ {σ : Type} (O : Bool × List Bool → StateT σ PMF (List Bool)) (bad : σ → Bool)
      (s₀ : σ),
      ((ProbOracleComp.runWith O (adversary.choose n st₀ mpk) s₀).bind fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, s₁⟩ =>
        if cm.isElem d m₀ && cm.isElem d m₁ then
          let ct := encProd encBits encBits
            (P.G₀.encode d v₀, P.GT.add (d, if bit then m₁ else m₀, P.GT.encode d z))
          (ProbOracleComp.runWith O (adversary.guess n st₁ ct) s₁).map fun ⟨g, s₂⟩ => g && !bad s₂
        else PMF.pure false) =
      (ProbOracleComp.runWith O combined s₀).map fun x => x.1 && !bad x.2 := fun O bad s₀ => by
    simp only [combined, ProbOracleComp.runWith_bind, PMF.map_bind]
    congr 1 with ⟨⟨⟨m₀, m₁⟩, st₁⟩, s₁⟩ : 1
    by_cases hv : (cm.isElem d m₀ && cm.isElem d m₁) = true
    · simp only [hv, ↓reduceIte]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      change PMF.pure false =
        (ProbOracleComp.runWith O (pure false) s₁).map fun x => x.1 && !bad x.2
      rw [ProbOracleComp.runWith_pure, PMF.pure_map]
      simp
  rw [hfold _ IdealSimState.extractedTarget ⟨[], false⟩, ← hinit,
    hfold _ Prod.snd (embedSimState P d idStar w₁ ⟨[], false⟩)]
  exact idealSim_prog_eq_realROM_prog P d α w₁ idStar combined ⟨[], false⟩

/-! ### DBDH random-world bit independence -/

/-- In the random Decision BDH game (`z = δ • gT` for independent uniform `δ`), the challenge
ciphertext masks `m_bit` with an independent uniform element of `GT`, so the `false` and `true`
experiments are identical. -/
private theorem dbdhRandomGame_false_eq_true (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily) (setup : ℕ → PMF P.G₀.Desc)
    (adversary : SelectiveIBEAdversaryOf (List Bool) Bool) (n : ℕ) :
    P.dbdhRandomGame setup (bfDBDHDistinguisher P cm adversary false) n =
      P.dbdhRandomGame setup (bfDBDHDistinguisher P cm adversary true) n := by
  unfold PairingGroupFamily.dbdhRandomGame Game.withSetup dbdhRandomExperiment
    bfDBDHDistinguisher
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
  congr 1 with d : 1
  congr 1 with α : 1
  congr 1 with β : 1
  congr 1 with γ : 1
  simp_rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d)))
    (ProbComp.eval (adversary.target n))]
  congr 1 with ⟨idStar, st₀⟩ : 1
  simp_rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d)))
    (ProbComp.eval ((ProbOracleComp.runState (adversary.choose n st₀
      (encProd P.G₀.encDesc encBits (d, P.G₀.encode d (α • P.G₀.generator d))))
      (simROMOracle P n d (P.G₁.encode d (α • P.G₁.generator d))
        (P.G₁.encode d (γ • P.G₁.generator d)) idStar)).run ⟨[], false⟩))]
  congr 1 with ⟨⟨⟨m₀, m₁⟩, st₁⟩, sim₁⟩ : 1
  by_cases hv : (cm.isElem d m₀ && cm.isElem d m₁) = true
  · simp only [hv, ↓reduceIte, Bool.false_eq_true]
    simp only [Bool.and_eq_true] at hv
    obtain ⟨M₀, hm₀⟩ := (cm.isElem_iff d m₀).mp hv.1
    obtain ⟨M₁, hm₁⟩ := (cm.isElem_iff d m₁).mp hv.2
    have hshift : ∀ (M : P.GT.Carrier d),
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
          (ProbComp.eval ((ProbOracleComp.runState (adversary.guess n st₁
            (encProd encBits encBits (P.G₀.encode d (β • P.G₀.generator d),
              P.GT.add (d, P.GT.encode d M, P.GT.encode d (δ • P.GT.generator d)))))
            (simROMOracle P n d (P.G₁.encode d (α • P.G₁.generator d))
              (P.G₁.encode d (γ • P.G₁.generator d)) idStar)).run sim₁)).map
            fun out₂ => out₂.1 && !out₂.2.extractedTarget) =
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
          (ProbComp.eval ((ProbOracleComp.runState (adversary.guess n st₁
            (encProd encBits encBits (P.G₀.encode d (β • P.G₀.generator d),
              P.GT.encode d (δ • P.GT.generator d))))
            (simROMOracle P n d (P.G₁.encode d (α • P.G₁.generator d))
              (P.G₁.encode d (γ • P.G₁.generator d)) idStar)).run sim₁)).map
            fun out₂ => out₂.1 && !out₂.2.extractedTarget := fun M => by
      simp only [P.GT.add_encode, add_comm M]
      exact P.GT.toFamily.uniform_smul_generator_add d M fun x =>
        (ProbComp.eval ((ProbOracleComp.runState (adversary.guess n st₁
          (encProd encBits encBits (P.G₀.encode d (β • P.G₀.generator d), P.GT.encode d x)))
          (simROMOracle P n d (P.G₁.encode d (α • P.G₁.generator d))
            (P.G₁.encode d (γ • P.G₁.generator d)) idStar)).run sim₁)).map
          fun out₂ => out₂.1 && !out₂.2.extractedTarget
    simp only [hm₀, hm₁, ProbComp.eval_bind, ProbComp.eval_pure]
    exact (hshift M₀).trans (hshift M₁).symm
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const]

/-! ### Polynomial query budget extraction and game-hop chain -/

/-- Uniform polynomial query-count bounds on `choose` and `guess` across all supported executions.
-/
private theorem exists_poly_query_bounds (P : PairingGroupFamily)
    (setupGen : ℕ → ProbComp P.G₀.Desc)
    (hdesc : ∃ cd kd, ∀ n, ∀ d ∈ (ProbComp.eval (setupGen n)).support,
      (P.G₀.encDesc d).length ≤ cd * (n + 1) ^ kd)
    {adversary : SelectiveIBEAdversaryOf (List Bool) Bool} (hA : adversary.IsPPT encBits) :
    ∃ Q₁ Q₂ : ℕ → ℕ, PolynomiallyBounded Q₁ ∧ PolynomiallyBounded Q₂ ∧
      ∀ n, ∀ d ∈ (ProbComp.eval (setupGen n)).support,
        ∀ t ∈ (ProbComp.eval (adversary.target n)).support,
          ∀ u₀ v₀ : P.G₀.Carrier d,
            (adversary.choose n t.2
              (encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀))).IsQueryBounded (Q₁ n) ∧
            ∀ {σ : Type} (s₀ : σ) (oracle : Bool × List Bool → StateT σ PMF (List Bool))
              (out₁ : ChoiceOut (List Bool)) (st₁ : σ),
              (out₁, st₁) ∈ (ProbOracleComp.runWith oracle
                (adversary.choose n t.2
                  (encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀))) s₀).support →
              ∀ m z : P.GT.Carrier d,
                (adversary.guess n out₁.2
                  (encProd encBits encBits
                    (P.G₀.encode d v₀, P.GT.encode d (m + z)))).IsQueryBounded (Q₂ n) := by
  obtain ⟨cd, kd, hcd⟩ := hdesc
  obtain ⟨c0, k0, hG0⟩ := P.G₀.exists_length_encode_le
  obtain ⟨cT, kT, hGT⟩ := P.GT.toFamily.exists_length_encode_le
  let Bdesc : ℕ → ℕ := fun n => cd * (n + 1) ^ kd
  let BG0 : ℕ → ℕ := fun n => c0 * (Bdesc n + 1) ^ k0
  let BGT : ℕ → ℕ := fun n => cT * (Bdesc n + 1) ^ kT
  let pkLen : ℕ → ℕ := fun n => 2 * Bdesc n + 1 + BG0 n
  let ctLen : ℕ → ℕ := fun n => 2 * BG0 n + 1 + BGT n
  have hpk : PolynomiallyBounded pkLen := by dsimp only [pkLen, BG0, Bdesc]; fun_prop
  have hct : PolynomiallyBounded ctLen := by dsimp only [ctLen, BG0, BGT, Bdesc]; fun_prop
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hQ⟩ := hA.exists_poly_query_bounds hpk hct
  refine ⟨Q₁, Q₂, hQ₁, hQ₂, fun n d hd t ht u₀ v₀ => ?_⟩
  have hdLen : (P.G₀.encDesc d).length ≤ Bdesc n := hcd n d hd
  have hu0Len : (P.G₀.encode d u₀).length ≤ BG0 n :=
    (hG0 d u₀).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hdLen 1) _))
  have hv0Len : (P.G₀.encode d v₀).length ≤ BG0 n :=
    (hG0 d v₀).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hdLen 1) _))
  have hmpkLen : (encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀)).length ≤ pkLen n := by
    have : (encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀)).length =
        2 * (P.G₀.encDesc d).length + 1 + (P.G₀.encode d u₀).length := by enc_len
    dsimp only [pkLen]
    omega
  obtain ⟨hC, hG⟩ := hQ n t ht _ hmpkLen
  refine ⟨hC, fun {σ} s₀ oracle out₁ st₁ hout₁ m z => hG s₀ oracle out₁ st₁ hout₁ _ ?_⟩
  have hmzLen : (P.GT.encode d (m + z)).length ≤ BGT n :=
    (hGT d (m + z)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hdLen 1) _))
  have : (encProd encBits encBits (P.G₀.encode d v₀, P.GT.encode d (m + z))).length =
      2 * (P.G₀.encode d v₀).length + 1 + (P.GT.encode d (m + z)).length := by enc_len
  dsimp only [ctLen]
  omega

/-- Intermediate hybrid game: exact uniform `(α, β, γ)` with `idealSimOracle`. -/
private noncomputable def idealDBDHGame (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily)
    (setupGen : ℕ → ProbComp P.G₀.Desc) (adversary : SelectiveIBEAdversaryOf (List Bool) Bool)
    (bit : Bool) (n : ℕ) : Game :=
  (ProbComp.eval (setupGen n)).bind fun d =>
    (ProbComp.eval (adversary.target n)).bind fun ⟨idStar, st₀⟩ =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun γ =>
            let u₀ := α • P.G₀.generator d
            let u₁ := α • P.G₁.generator d
            let v₀ := β • P.G₀.generator d
            let w₁ := γ • P.G₁.generator d
            let z := (α * β * γ) • P.GT.generator d
            let mpk := encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀)
            (ProbOracleComp.runWith (idealSimOracle P d u₁ w₁ idStar)
              (adversary.choose n st₀ mpk) ⟨[], false⟩).bind fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, sim₁⟩ =>
              if cm.isElem d m₀ && cm.isElem d m₁ then
                let ct := encProd encBits encBits
                  (P.G₀.encode d v₀, P.GT.add (d, if bit then m₁ else m₀, P.GT.encode d z))
                (ProbOracleComp.runWith (idealSimOracle P d u₁ w₁ idStar)
                  (adversary.guess n st₁ ct) sim₁).map fun ⟨guess, sim₂⟩ =>
                    guess && !sim₂.extractedTarget
              else PMF.pure false

/-- `realROMOracle` never overwrites an existing entry in the `H₁` cache. -/
private theorem realROMOracle_preserves_entry (P : PairingGroupFamily) (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) (idStar : List Bool) (qStar : P.G₁.Carrier d)
    {β' : Type} (prog : FunctionOracleComp Bool β') :
    ∀ (st : RealROMState P d), st.1 idStar = some qStar →
      ∀ out ∈ (ProbOracleComp.runWith (realROMOracle P d α idStar) prog st).support,
        out.2.1 idStar = some qStar := by
  intro st hst ⟨res, st'⟩ hout
  refine ProbOracleComp.runWith_invariant (realROMOracle P d α idStar)
    (fun s => s.1 idStar = some qStar) ?_ prog st hst res st' hout
  intro req s hs a s' hsupp
  let dist : List Bool → PMF (P.G₁.Carrier d) := fun _ =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₁.generator d)
  simp only [realROMOracle, PMF.mem_support_map_iff] at hsupp
  obtain ⟨⟨q0, ca'⟩, hca, hres⟩ := hsupp
  have hca' : s'.1 = ca' := by
    cases hreq : req.1 <;>
      simp only [hreq, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hres <;>
      rw [← hres.2]
  have hdist : ∀ (q' : List Bool) (v' : P.G₁.Carrier d), v' ∈ (dist q').support := fun _ v' => by
    obtain ⟨t, rfl⟩ := P.G₁.toFamily.smul_generator_surjective d v'
    rw [PMF.mem_support_map_iff]
    refine ⟨t, ?_, rfl⟩
    rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
    simp
  rw [hca']
  rw [← ProbOracleComp.runWith_query (RandomOracle.answer dist) req.2 s.1] at hca
  exact (OracleComp.mem_support_runWith_answer_invariant dist (OracleComp.query req.2)
    (fun q' v' _ => hdist q' v') hca).1 idStar qStar hs

/-- For fixed `(d, idStar, st₀, α)`, replacing lazy `H₁(idStar)` by preloaded uniform `γ • g₁`
and switching to `idealSimOracle` is exact. -/
private theorem idealReal_eq_idealDBDH_fixed (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily) (d : P.G₀.Desc)
    (adversary : SelectiveIBEAdversaryOf (List Bool) Bool) (bit : Bool) (n : ℕ)
    (idStar st₀ : List Bool) (α : ZMod (P.G₀.order d)) :
    ((ProbOracleComp.runWith (realROMOracle P d α idStar)
        (adversary.choose n st₀ (encProd P.G₀.encDesc encBits (d,
          P.G₀.encode d (α • P.G₀.generator d)))) (fun _ => none, false)).bind
      fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, stROM₁⟩ =>
        if cm.isElem d m₀ && cm.isElem d m₁ then
          (RandomOracle.answer
            (fun _ : List Bool =>
              (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₁.generator d))
            idStar stROM₁.1).bind fun ⟨qStar, cache₁'⟩ =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
              let ct := encProd encBits encBits
                (P.G₀.encode d (β • P.G₀.generator d),
                  P.GT.add (d, if bit then m₁ else m₀,
                    P.GT.encode d (β • P.pair d (α • P.G₀.generator d) qStar)))
              (ProbOracleComp.runWith (realROMOracle P d α idStar)
                (adversary.guess n st₁ ct) (cache₁', stROM₁.2)).map fun ⟨g, s₂⟩ => g && !s₂.2
        else PMF.pure false) =
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun γ =>
        let u₀ := α • P.G₀.generator d
        let u₁ := α • P.G₁.generator d
        let v₀ := β • P.G₀.generator d
        let w₁ := γ • P.G₁.generator d
        let z := (α * β * γ) • P.GT.generator d
        let mpk := encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀)
        (ProbOracleComp.runWith (idealSimOracle P d u₁ w₁ idStar)
          (adversary.choose n st₀ mpk) ⟨[], false⟩).bind fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, sim₁⟩ =>
          if cm.isElem d m₀ && cm.isElem d m₁ then
            let ct := encProd encBits encBits
              (P.G₀.encode d v₀, P.GT.add (d, if bit then m₁ else m₀, P.GT.encode d z))
            (ProbOracleComp.runWith (idealSimOracle P d u₁ w₁ idStar)
              (adversary.guess n st₁ ct) sim₁).map fun ⟨guess, sim₂⟩ =>
                guess && !sim₂.extractedTarget
          else PMF.pure false := by
  simp_rw [idealSim_eq_idealReal P cm d adversary bit n idStar st₀ α]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d)))]
  have hgamma : ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun γ =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
        (ProbOracleComp.runWith (realROMOracle P d α idStar)
          (adversary.choose n st₀ (encProd P.G₀.encDesc encBits (d,
            P.G₀.encode d (α • P.G₀.generator d))))
          (Function.update (fun _ => none) idStar (some (γ • P.G₁.generator d)), false)).bind
          fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, real₁⟩ =>
            if cm.isElem d m₀ && cm.isElem d m₁ then
              let ct := encProd encBits encBits
                (P.G₀.encode d (β • P.G₀.generator d),
                  P.GT.add (d, if bit then m₁ else m₀,
                    P.GT.encode d (β • P.pair d (α • P.G₀.generator d) (γ • P.G₁.generator d))))
              (ProbOracleComp.runWith (realROMOracle P d α idStar)
                (adversary.guess n st₁ ct) real₁).map fun ⟨guess, real₂⟩ => guess && !real₂.2
            else PMF.pure false) =
      (preloadTarget P d idStar (fun _ => none, false)).bind fun st' =>
        (ProbOracleComp.runWith (realROMOracle P d α idStar)
          (adversary.choose n st₀ (encProd P.G₀.encDesc encBits (d,
            P.G₀.encode d (α • P.G₀.generator d)))) st').bind fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, real₁⟩ =>
          if cm.isElem d m₀ && cm.isElem d m₁ then
            (RandomOracle.answer
              (fun _ : List Bool =>
                (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₁.generator d))
              idStar real₁.1).bind fun ⟨qStar, cache₁'⟩ =>
              (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
                let ct := encProd encBits encBits
                  (P.G₀.encode d (β • P.G₀.generator d),
                    P.GT.add (d, if bit then m₁ else m₀,
                      P.GT.encode d (β • P.pair d (α • P.G₀.generator d) qStar)))
                (ProbOracleComp.runWith (realROMOracle P d α idStar)
                  (adversary.guess n st₁ ct) (cache₁', real₁.2)).map fun ⟨g, s₂⟩ => g && !s₂.2
          else PMF.pure false := by
    simp only [preloadTarget, RandomOracle.answer, PMF.map_comp, PMF.bind_map, Function.comp_def]
    congr 1 with γ : 1
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d)))]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, real₁⟩ hreal₁ => ?_
    have hstar := realROMOracle_preserves_entry P d α idStar (γ • P.G₁.generator d) _ _ (by simp)
      _ hreal₁
    by_cases hv : (cm.isElem d m₀ && cm.isElem d m₁) = true
    · simp only [hv, ↓reduceIte]
      rw [hstar]
      simp only [PMF.pure_bind]
    · simp [hv, PMF.bind_const]
  rw [hgamma, ← PMF.bind_bind, ← runWith_preloadTarget]
  simp only [pmf_norm]
  congr 1 with ⟨⟨⟨m₀, m₁⟩, st₁⟩, stROM₁⟩ : 1
  by_cases hv : (cm.isElem d m₀ && cm.isElem d m₁) = true
  · simp only [hv, ↓reduceIte, preloadTarget, PMF.bind_map, Function.comp_def]
    cases hlk : stROM₁.1 idStar with
    | some qStar => simp [RandomOracle.answer, hlk]
    | none =>
      simp only [RandomOracle.answer, hlk, PMF.map_comp, PMF.bind_map, Function.comp_def,
        Function.update_self, PMF.pure_bind]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]

/-- Fixed-parameter real game body using `encryptToPoint` (approximate encryption exponent). -/
private noncomputable def realStageGame (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily)
    (adversary : SelectiveIBEAdversaryOf (List Bool) Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (α : ZMod (P.G₀.order d)) : Game :=
  (ProbOracleComp.runWith (realROMOracle P d α idStar)
    (adversary.choose n st₀ (encProd P.G₀.encDesc encBits (d,
      P.G₀.encode d (α • P.G₀.generator d)))) (fun _ => none, false)).bind
    fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, stROM₁⟩ =>
      if cm.isElem d m₀ && cm.isElem d m₁ then
        (RandomOracle.answer
          (fun _ : List Bool =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₁.generator d))
          idStar stROM₁.1).bind fun ⟨qStar, cache₁'⟩ =>
          (ProbComp.eval (encryptToPoint P n d (P.G₀.encode d (α • P.G₀.generator d))
            (P.G₁.encode d qStar) (if bit then m₁ else m₀))).bind fun ct =>
            (ProbOracleComp.runWith (realROMOracle P d α idStar)
              (adversary.guess n st₁ ct) (cache₁', stROM₁.2)).map fun ⟨g, s₂⟩ => g && !s₂.2
      else PMF.pure false

/-- Fixed-parameter real game body with exact uniform encryption exponent `β : ZMod q`. -/
private noncomputable def idealEncryptStageGame (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily)
    (adversary : SelectiveIBEAdversaryOf (List Bool) Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (α : ZMod (P.G₀.order d)) : Game :=
  (ProbOracleComp.runWith (realROMOracle P d α idStar)
    (adversary.choose n st₀ (encProd P.G₀.encDesc encBits (d,
      P.G₀.encode d (α • P.G₀.generator d)))) (fun _ => none, false)).bind
    fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, stROM₁⟩ =>
      if cm.isElem d m₀ && cm.isElem d m₁ then
        (RandomOracle.answer
          (fun _ : List Bool =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₁.generator d))
          idStar stROM₁.1).bind fun ⟨qStar, cache₁'⟩ =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
            let ct := encProd encBits encBits
              (P.G₀.encode d (β • P.G₀.generator d),
                P.GT.add (d, if bit then m₁ else m₀,
                  P.GT.encode d (β • P.pair d (α • P.G₀.generator d) qStar)))
            (ProbOracleComp.runWith (realROMOracle P d α idStar)
              (adversary.guess n st₁ ct) (cache₁', stROM₁.2)).map fun ⟨g, s₂⟩ => g && !s₂.2
      else PMF.pure false

/-- Replacing the encryption randomness draw `sampleExp` inside `encryptToPoint` by exact uniform
`β : ZMod q` costs at most `1 / 2 ^ n` for any fixed `(d, idStar, st₀, α)`. -/
private theorem advantage_encrypt_sampleExp_le (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily)
    (adversary : SelectiveIBEAdversaryOf (List Bool) Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (α : ZMod (P.G₀.order d)) :
    Game.advantage (realStageGame P cm adversary bit n d idStar st₀ α)
      (idealEncryptStageGame P cm adversary bit n d idStar st₀ α) ≤ (1 : ℝ≥0) / 2 ^ n := by
  unfold realStageGame idealEncryptStageGame
  refine Game.advantage_bind_le_of_support _ _ _ fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, stROM₁⟩ _ => ?_
  by_cases hv : (cm.isElem d m₀ && cm.isElem d m₁) = true
  · simp only [hv, ↓reduceIte]
    refine Game.advantage_bind_le_of_support _ _ _ fun ⟨qStar, cache₁'⟩ _ => ?_
    let k (β : ZMod (P.G₀.order d)) : Game :=
      (ProbOracleComp.runWith (realROMOracle P d α idStar)
        (adversary.guess n st₁ (encProd encBits encBits
          (P.G₀.encode d (β • P.G₀.generator d),
            P.GT.add (d, if bit then m₁ else m₀,
              P.GT.encode d (β • P.pair d (α • P.G₀.generator d) qStar)))))
        (cache₁', stROM₁.2)).map fun ⟨g, s₂⟩ => g && !s₂.2
    have heq : ((ProbComp.eval (encryptToPoint P n d (P.G₀.encode d (α • P.G₀.generator d))
        (P.G₁.encode d qStar) (if bit then m₁ else m₀))).bind fun ct =>
        (ProbOracleComp.runWith (realROMOracle P d α idStar) (adversary.guess n st₁ ct)
          (cache₁', stROM₁.2)).map fun ⟨g, s₂⟩ => g && !s₂.2) =
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun r => k (r : ZMod (P.G₀.order d)) := by
      simp only [encryptToPoint, k, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind, P.G₀.smul_encode, P.pairEncoded_encode, P.GT.smul_encode]
    rw [heq]
    exact P.G₀.advantage_bind_sampleExp_le n d k
  · simp [hv]

/-- Hop A: replacing `setup` and `encryptToPoint` exponent draws by exact uniform `α, β` and
switching to `idealDBDHGame` costs at most `2 / 2 ^ n`. -/
private theorem advantage_real_idealDBDH_le (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily)
    (setupGen : ℕ → ProbComp P.G₀.Desc) (adversary : SelectiveIBEAdversaryOf (List Bool) Bool)
    (bit : Bool) (n : ℕ) :
    Game.advantage (bfSelectiveROMGame P cm setupGen adversary bit n)
      (idealDBDHGame P cm setupGen adversary bit n) ≤ (2 : ℝ≥0) / 2 ^ n := by
  unfold bfSelectiveROMGame idealDBDHGame
  rw [PMF.bind_comm (ProbComp.eval (adversary.target n))]
  peel_binds d t
  rcases t with ⟨idStar, st₀⟩
  have h1 := P.G₀.advantage_bind_sampleExp_le n d
    (realStageGame P cm adversary bit n d idStar st₀)
  have h2 := Game.advantage_bind_le_of_support (PMF.uniformOfFintype (ZMod (P.G₀.order d)))
    (realStageGame P cm adversary bit n d idStar st₀)
    (idealEncryptStageGame P cm adversary bit n d idStar st₀) fun α _ =>
      advantage_encrypt_sampleExp_le P cm adversary bit n d idStar st₀ α
  have hL_eq : ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun s =>
      let pk := P.G₀.smul (d, s, P.G₀.encode d (P.G₀.generator d))
      let mpk := encProd P.G₀.encDesc encBits (d, pk)
      let oracle := realROMOracle P d (s : ZMod (P.G₀.order d)) idStar
      (ProbOracleComp.runWith oracle (adversary.choose n st₀ mpk) (fun _ => none, false)).bind
        fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, stROM₁⟩ =>
          if cm.isElem d m₀ && cm.isElem d m₁ then
            (RandomOracle.answer
              (fun _ : List Bool =>
                (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₁.generator d))
              idStar stROM₁.1).bind fun ⟨qStar, cache₁'⟩ =>
              (ProbComp.eval (encryptToPoint P n d pk (P.G₁.encode d qStar)
                (if bit then m₁ else m₀))).bind fun ct =>
                (ProbOracleComp.runWith oracle (adversary.guess n st₁ ct)
                  (cache₁', stROM₁.2)).map fun ⟨guess, stROM₂⟩ => guess && !stROM₂.2
          else PMF.pure false) =
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun s =>
        realStageGame P cm adversary bit n d idStar st₀ s := by
    congr 1 with s : 1
    simp only [realStageGame, P.G₀.smul_encode]
  have hR_eq : (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind
      (idealEncryptStageGame P cm adversary bit n d idStar st₀) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun γ =>
            let u₀ := α • P.G₀.generator d
            let u₁ := α • P.G₁.generator d
            let v₀ := β • P.G₀.generator d
            let w₁ := γ • P.G₁.generator d
            let z := (α * β * γ) • P.GT.generator d
            let mpk := encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀)
            (ProbOracleComp.runWith (idealSimOracle P d u₁ w₁ idStar)
              (adversary.choose n st₀ mpk) ⟨[], false⟩).bind fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, sim₁⟩ =>
              if cm.isElem d m₀ && cm.isElem d m₁ then
                let ct := encProd encBits encBits
                  (P.G₀.encode d v₀, P.GT.add (d, if bit then m₁ else m₀, P.GT.encode d z))
                (ProbOracleComp.runWith (idealSimOracle P d u₁ w₁ idStar)
                  (adversary.guess n st₁ ct) sim₁).map fun ⟨guess, sim₂⟩ =>
                    guess && !sim₂.extractedTarget
              else PMF.pure false := by
    congr 1 with α : 1
    exact idealReal_eq_idealDBDH_fixed P cm d adversary bit n idStar st₀ α
  dsimp only
  rw [hL_eq, ← hR_eq]
  calc _ ≤ (1 : ℝ≥0) / 2 ^ n + 1 / 2 ^ n :=
        (Game.advantage_triangle _ _ _).trans (add_le_add h1 h2)
    _ = (2 : ℝ≥0) / 2 ^ n := by rw [← add_div]; norm_num

/-- Two-stage statistical distance between `simROMOracle` and `idealSimOracle` for fixed DBDH
challenge `(d, α, β, γ)` and target `(idStar, st₀)`. -/
private theorem closeTo_sim_ideal_twoStage (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily)
    (adversary : SelectiveIBEAdversaryOf (List Bool) Bool) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (α β γ : ZMod (P.G₀.order d)) (idStar st₀ : List Bool) {Q₁ Q₂ : ℕ}
    (hQ₁ : (adversary.choose n st₀ (encProd P.G₀.encDesc encBits (d,
      P.G₀.encode d (α • P.G₀.generator d)))).IsQueryBounded Q₁)
    (hQ₂ : ∀ {σ : Type} (s₀ : σ) (oracle : Bool × List Bool → StateT σ PMF (List Bool))
      (out₁ : ChoiceOut (List Bool)) (st₁ : σ),
      (out₁, st₁) ∈ (ProbOracleComp.runWith oracle
        (adversary.choose n st₀ (encProd P.G₀.encDesc encBits (d,
          P.G₀.encode d (α • P.G₀.generator d)))) s₀).support →
      ∀ m z : P.GT.Carrier d,
        (adversary.guess n out₁.2
          (encProd encBits encBits
            (P.G₀.encode d (β • P.G₀.generator d), P.GT.encode d (m + z)))).IsQueryBounded Q₂) :
    CloseTo
      ((ProbComp.eval ((ProbOracleComp.runState (adversary.choose n st₀ (encProd P.G₀.encDesc
          encBits (d, P.G₀.encode d (α • P.G₀.generator d))))
          (simROMOracle P n d (P.G₁.encode d (α • P.G₁.generator d))
            (P.G₁.encode d (γ • P.G₁.generator d)) idStar)).run ⟨[], false⟩)).bind
        fun out₁ =>
          if cm.isElem d out₁.1.1.1 && cm.isElem d out₁.1.1.2 then
            let ct := encProd encBits encBits
              (P.G₀.encode d (β • P.G₀.generator d),
                P.GT.add (d, if bit then out₁.1.1.2 else out₁.1.1.1,
                  P.GT.encode d ((α * β * γ) • P.GT.generator d)))
            (ProbComp.eval ((ProbOracleComp.runState (adversary.guess n out₁.1.2 ct)
              (simROMOracle P n d (P.G₁.encode d (α • P.G₁.generator d))
                (P.G₁.encode d (γ • P.G₁.generator d)) idStar)).run out₁.2)).map
              fun out₂ => out₂.1 && !out₂.2.extractedTarget
          else PMF.pure false)
      ((ProbOracleComp.runWith (idealSimOracle P d (α • P.G₁.generator d)
          (γ • P.G₁.generator d) idStar)
          (adversary.choose n st₀ (encProd P.G₀.encDesc encBits (d,
            P.G₀.encode d (α • P.G₀.generator d)))) ⟨[], false⟩).bind
        fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, sim₁⟩ =>
          if cm.isElem d m₀ && cm.isElem d m₁ then
            let ct := encProd encBits encBits
              (P.G₀.encode d (β • P.G₀.generator d),
                P.GT.add (d, if bit then m₁ else m₀,
                  P.GT.encode d ((α * β * γ) • P.GT.generator d)))
            (ProbOracleComp.runWith (idealSimOracle P d (α • P.G₁.generator d)
              (γ • P.G₁.generator d) idStar) (adversary.guess n st₁ ct) sim₁).map
              fun ⟨guess, sim₂⟩ => guess && !sim₂.extractedTarget
          else PMF.pure false)
      (((Q₁ + Q₂ : ℕ) : ℝ≥0∞) * (1 / 2 ^ n)) := by
  let mpk := encProd P.G₀.encDesc encBits (d, P.G₀.encode d (α • P.G₀.generator d))
  let simO := simROMOracle P n d (P.G₁.encode d (α • P.G₁.generator d))
    (P.G₁.encode d (γ • P.G₁.generator d)) idStar
  let idO := idealSimOracle P d (α • P.G₁.generator d) (γ • P.G₁.generator d) idStar
  have hcl₁ := closeTo_runState_sim_ideal P n d (α • P.G₁.generator d) (γ • P.G₁.generator d)
    idStar (adversary.choose n st₀ mpk) hQ₁ ⟨[], false⟩
  let stage1Sim := ProbComp.eval ((ProbOracleComp.runState (adversary.choose n st₀ mpk) simO).run
    ⟨[], false⟩)
  let contSim (out₁ : ChoiceOut (List Bool) × SimState) : PMF Bool :=
    if cm.isElem d out₁.1.1.1 && cm.isElem d out₁.1.1.2 then
      let ct := encProd encBits encBits
        (P.G₀.encode d (β • P.G₀.generator d),
          P.GT.add (d, if bit then out₁.1.1.2 else out₁.1.1.1,
            P.GT.encode d ((α * β * γ) • P.GT.generator d)))
      (ProbComp.eval ((ProbOracleComp.runState (adversary.guess n out₁.1.2 ct) simO).run
        out₁.2)).map fun out₂ => out₂.1 && !out₂.2.extractedTarget
    else PMF.pure false
  let contId (out₁ : ChoiceOut (List Bool) × IdealSimState P d) : PMF Bool :=
    if cm.isElem d out₁.1.1.1 && cm.isElem d out₁.1.1.2 then
      let ct := encProd encBits encBits
        (P.G₀.encode d (β • P.G₀.generator d),
          P.GT.add (d, if bit then out₁.1.1.2 else out₁.1.1.1,
            P.GT.encode d ((α * β * γ) • P.GT.generator d)))
      (ProbOracleComp.runWith idO (adversary.guess n out₁.1.2 ct) out₁.2).map
        fun out₂ => out₂.1 && !out₂.2.extractedTarget
    else PMF.pure false
  have hmid : CloseTo (stage1Sim.bind contSim)
      (stage1Sim.bind fun out₁ => contId (out₁.1, castSimState P d out₁.2))
      ((Q₂ : ℝ≥0∞) * (1 / 2 ^ n)) := by
    refine CloseTo.bind_right stage1Sim fun out₁ hout₁ => ?_
    dsimp only [contSim, contId]
    by_cases hv : (cm.isElem d out₁.1.1.1 && cm.isElem d out₁.1.1.2) = true
    · simp only [hv, ↓reduceIte]
      simp only [Bool.and_eq_true] at hv
      obtain ⟨M₀, hm₀⟩ := (cm.isElem_iff d out₁.1.1.1).mp hv.1
      obtain ⟨M₁, hm₁⟩ := (cm.isElem_iff d out₁.1.1.2).mp hv.2
      have hmb : (if bit then out₁.1.1.2 else out₁.1.1.1) =
          P.GT.encode d (if bit then M₁ else M₀) := by cases bit <;> simp [hm₀, hm₁]
      rw [hmb, P.GT.add_encode]
      have hQ₂' := hQ₂ ⟨[], false⟩ (fun req s => ProbComp.eval (simO req s)) out₁.1 out₁.2
        (by rwa [← ProbOracleComp.eval_runState]) (if bit then M₁ else M₀)
        ((α * β * γ) • P.GT.generator d)
      have hcl₂ := (closeTo_runState_sim_ideal P n d (α • P.G₁.generator d)
        (γ • P.G₁.generator d) idStar _ hQ₂' out₁.2).map fun x => x.1 && !x.2.extractedTarget
      simpa only [PMF.map_comp, Function.comp_def, castSimState] using hcl₂
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact (CloseTo.refl _).mono zero_le
  have hfst := hcl₁.bind_left contId
  simp only [PMF.bind_map, Function.comp_def] at hfst
  refine (hmid.trans hfst).mono (le_of_eq ?_)
  rw [Nat.cast_add, add_mul, add_comm]

/-- Hop B: replacing `simROMOracle` with `idealSimOracle` across all `Q₁ + Q₂` oracle queries
moves the game by at most `(Q₁ + Q₂) / 2 ^ n`. -/
private theorem advantage_idealDBDH_dbdhReal_le (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily)
    (setupGen : ℕ → ProbComp P.G₀.Desc) (adversary : SelectiveIBEAdversaryOf (List Bool) Bool)
    (bit : Bool) (n : ℕ) (Q₁ Q₂ : ℕ)
    (hQ : ∀ d ∈ (ProbComp.eval (setupGen n)).support,
      ∀ t ∈ (ProbComp.eval (adversary.target n)).support,
        ∀ u₀ v₀ : P.G₀.Carrier d,
          (adversary.choose n t.2
            (encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀))).IsQueryBounded Q₁ ∧
          ∀ {σ : Type} (s₀ : σ) (oracle : Bool × List Bool → StateT σ PMF (List Bool))
            (out₁ : ChoiceOut (List Bool)) (st₁ : σ),
            (out₁, st₁) ∈ (ProbOracleComp.runWith oracle
              (adversary.choose n t.2
                (encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀))) s₀).support →
            ∀ m z : P.GT.Carrier d,
              (adversary.guess n out₁.2
                (encProd encBits encBits
                  (P.G₀.encode d v₀, P.GT.encode d (m + z)))).IsQueryBounded Q₂) :
    Game.advantage (idealDBDHGame P cm setupGen adversary bit n)
      (P.dbdhRealGame (fun m => ProbComp.eval (setupGen m))
        (bfDBDHDistinguisher P cm adversary bit) n) ≤ ((Q₁ + Q₂ : ℕ) : ℝ≥0) / 2 ^ n := by
  rw [Game.advantage_comm]
  unfold idealDBDHGame PairingGroupFamily.dbdhRealGame Game.withSetup dbdhRealExperiment
    bfDBDHDistinguisher
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
  peel_binds d α β γ t
  rcases t with ⟨idStar, st₀⟩
  obtain ⟨hQ₁, hQ₂⟩ := hQ d d_mem (idStar, st₀) t_mem (α • P.G₀.generator d) (β • P.G₀.generator d)
  have hcl := closeTo_sim_ideal_twoStage P cm adversary bit n d α β γ idStar st₀ hQ₁ hQ₂
  have hadv := Game.closeTo_iff_coe_advantage_le.mp hcl
  have hcoe : (((Q₁ + Q₂ : ℕ) : ℝ≥0∞) * (1 / 2 ^ n)) =
      ((((Q₁ + Q₂ : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (pow_ne_zero n two_ne_zero), mul_one_div]
    simp
  rw [hcoe] at hadv
  have hnorm : ((ProbComp.eval ((ProbOracleComp.runState (adversary.choose n st₀
      (encProd P.G₀.encDesc encBits (d, P.G₀.encode d (α • P.G₀.generator d))))
      (simROMOracle P n d (P.G₁.encode d (α • P.G₁.generator d))
        (P.G₁.encode d (γ • P.G₁.generator d)) idStar)).run ⟨[], false⟩)).bind fun x =>
      ProbComp.eval (match x with
      | (((m₀, m₁), st₁), sim₁) =>
        if cm.isElem d m₀ && cm.isElem d m₁ then do
          let ⟨guess, sim₂⟩ ← (ProbOracleComp.runState (adversary.guess n st₁
            (encProd encBits encBits (P.G₀.encode d (β • P.G₀.generator d),
              P.GT.add (d, if bit then m₁ else m₀,
                P.GT.encode d ((α * β * γ) • P.GT.generator d)))))
            (simROMOracle P n d (P.G₁.encode d (α • P.G₁.generator d))
              (P.G₁.encode d (γ • P.G₁.generator d)) idStar)).run sim₁
          return guess && !sim₂.extractedTarget
        else return false)) =
      (ProbComp.eval ((ProbOracleComp.runState (adversary.choose n st₀
        (encProd P.G₀.encDesc encBits (d, P.G₀.encode d (α • P.G₀.generator d))))
        (simROMOracle P n d (P.G₁.encode d (α • P.G₁.generator d))
          (P.G₁.encode d (γ • P.G₁.generator d)) idStar)).run ⟨[], false⟩)).bind fun out₁ =>
      if cm.isElem d out₁.1.1.1 && cm.isElem d out₁.1.1.2 then
        let ct := encProd encBits encBits
          (P.G₀.encode d (β • P.G₀.generator d),
            P.GT.add (d, if bit then out₁.1.1.2 else out₁.1.1.1,
              P.GT.encode d ((α * β * γ) • P.GT.generator d)))
        (ProbComp.eval ((ProbOracleComp.runState (adversary.guess n out₁.1.2 ct)
          (simROMOracle P n d (P.G₁.encode d (α • P.G₁.generator d))
            (P.G₁.encode d (γ • P.G₁.generator d)) idStar)).run out₁.2)).map
          fun out₂ => out₂.1 && !out₂.2.extractedTarget
      else PMF.pure false := by
    congr 1 with ⟨⟨⟨m₀, m₁⟩, st₁⟩, sim₁⟩ : 1
    by_cases hv : (cm.isElem d m₀ && cm.isElem d m₁) = true
    · simp only [hv, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
  rw [hnorm]
  exact_mod_cast hadv

/-- Advantage between the real `bfSelectiveROMGame` and the real DBDH game of `bfDBDHDistinguisher`
is at most `(Q₁ + Q₂ + 2) / 2 ^ n`. -/
private theorem advantage_bfSelectiveROMGame_dbdhReal_le (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily) (setupGen : ℕ → ProbComp P.G₀.Desc)
    (adversary : SelectiveIBEAdversaryOf (List Bool) Bool) (bit : Bool) (n : ℕ) (Q₁ Q₂ : ℕ)
    (hQ : ∀ d ∈ (ProbComp.eval (setupGen n)).support,
      ∀ t ∈ (ProbComp.eval (adversary.target n)).support,
        ∀ u₀ v₀ : P.G₀.Carrier d,
          (adversary.choose n t.2
            (encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀))).IsQueryBounded Q₁ ∧
          ∀ {σ : Type} (s₀ : σ) (oracle : Bool × List Bool → StateT σ PMF (List Bool))
            (out₁ : ChoiceOut (List Bool)) (st₁ : σ),
            (out₁, st₁) ∈ (ProbOracleComp.runWith oracle
              (adversary.choose n t.2
                (encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀))) s₀).support →
            ∀ m z : P.GT.Carrier d,
              (adversary.guess n out₁.2
                (encProd encBits encBits
                  (P.G₀.encode d v₀, P.GT.encode d (m + z)))).IsQueryBounded Q₂) :
    Game.advantage (bfSelectiveROMGame P cm setupGen adversary bit n)
      (P.dbdhRealGame (fun m => ProbComp.eval (setupGen m))
        (bfDBDHDistinguisher P cm adversary bit) n) ≤
      ((Q₁ + Q₂ + 2 : ℕ) : ℝ≥0) / 2 ^ n := by
  calc Game.advantage (bfSelectiveROMGame P cm setupGen adversary bit n)
        (P.dbdhRealGame (fun m => ProbComp.eval (setupGen m))
          (bfDBDHDistinguisher P cm adversary bit) n)
      ≤ Game.advantage (bfSelectiveROMGame P cm setupGen adversary bit n)
          (idealDBDHGame P cm setupGen adversary bit n) +
        Game.advantage (idealDBDHGame P cm setupGen adversary bit n)
          (P.dbdhRealGame (fun m => ProbComp.eval (setupGen m))
            (bfDBDHDistinguisher P cm adversary bit) n) := Game.advantage_triangle _ _ _
    _ ≤ (2 : ℝ≥0) / 2 ^ n + ((Q₁ + Q₂ : ℕ) : ℝ≥0) / 2 ^ n :=
        add_le_add (advantage_real_idealDBDH_le P cm setupGen adversary bit n)
          (advantage_idealDBDH_dbdhReal_le P cm setupGen adversary bit n Q₁ Q₂ hQ)
    _ = ((Q₁ + Q₂ + 2 : ℕ) : ℝ≥0) / 2 ^ n := by
        push_cast; rw [← add_div, add_comm]

/-- **Original result: selective-ID, target-group message ROM security of Boneh–Franklin
`BasicIdent` under `DecisionBDH`**: for any `PairingGroupFamily` `P`, polynomial-time canonical
target-group membership predicate `cm : CanonicalElemMembership P.GT.toFamily`, and polynomially
length-bounded group-parameter generator `setupGen` (witnessed by `hdesc`), `P.DecisionBDH` implies
`BFSelectiveROMSecure P cm setupGen` (pre-setup target commitment matching `[BonehShoup2023]` Game
15.7, single exact lazy oracle `H₁ : ID → G₁`, and canonical target-group message admissibility
without an equal-word-length restriction; distinct from `[BonehShoup2023]` `E_BF` Theorem 15.6 and
`[BonehFranklin2003]` §4.1 Theorem 4.1). -/
theorem DecisionBDH.bfSelectiveROMSecure (P : PairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily) {setupGen : ℕ → ProbComp P.G₀.Desc}
    (hdesc : ∃ cd kd, ∀ n, ∀ d ∈ (ProbComp.eval (setupGen n)).support,
      (P.G₀.encDesc d).length ≤ cd * (n + 1) ^ kd)
    (hDBDH : P.DecisionBDH fun n => ProbComp.eval (setupGen n)) :
    BFSelectiveROMSecure P cm setupGen := by
  intro adversary hA
  dsimp only
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hQ⟩ := exists_poly_query_bounds P setupGen hdesc hA
  have hdbdhF := hDBDH _ (isPPT_bfDBDHDistinguisher P cm hA false)
  have hdbdhT := hDBDH _ (isPPT_bfDBDHDistinguisher P cm hA true)
  let rf n := P.dbdhRealGame (fun m => ProbComp.eval (setupGen m))
    (bfDBDHDistinguisher P cm adversary false) n
  let rt n := P.dbdhRealGame (fun m => ProbComp.eval (setupGen m))
    (bfDBDHDistinguisher P cm adversary true) n
  let df n := P.dbdhRandomGame (fun m => ProbComp.eval (setupGen m))
    (bfDBDHDistinguisher P cm adversary false) n
  let dt n := P.dbdhRandomGame (fun m => ProbComp.eval (setupGen m))
    (bfDBDHDistinguisher P cm adversary true) n
  have hle : ∀ n, Game.advantage (bfSelectiveROMGame P cm setupGen adversary false n)
      (bfSelectiveROMGame P cm setupGen adversary true n) ≤
      (((Q₁ n + Q₂ n + 2 : ℕ) : ℝ≥0) / 2 ^ n) + Game.advantage (rf n) (df n) +
        Game.advantage (rt n) (dt n) + (((Q₁ n + Q₂ n + 2 : ℕ) : ℝ≥0) / 2 ^ n) := fun n => by
    have h1 := advantage_bfSelectiveROMGame_dbdhReal_le P cm setupGen adversary false n
      (Q₁ n) (Q₂ n) (hQ n)
    have h2 := advantage_bfSelectiveROMGame_dbdhReal_le P cm setupGen adversary true n
      (Q₁ n) (Q₂ n) (hQ n)
    have hmid : df n = dt n := dbdhRandomGame_false_eq_true P cm _ adversary n
    game_trans [rf n, df n, rt n] using [h1, le_rfl, (by rw [hmid, Game.advantage_comm]), h2]
  negligible [rf, rt, df, dt] using hle

end Cslib.Crypto.BonehFranklinIBE
