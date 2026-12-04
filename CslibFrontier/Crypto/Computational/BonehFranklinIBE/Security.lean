/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehFranklinIBE.Scheme
public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.Uniform.ZModSMul
import CslibFrontier.Tactic.EncLen

/-!
# Selective-ID ROM IND-sID-CPA security of Boneh–Franklin `BasicIdent` from Decision BDH

This module proves that the word-level Boneh–Franklin `BasicIdent` scheme
(`CslibFrontier/Crypto/Computational/BonehFranklinIBE/Scheme.lean`) over any `PairingGroupFamily`
`P` with a polynomial-time target-group membership predicate `TargetMembership P` is selectively
semantically secure (`BFSelectiveROMSecure`) in the random-oracle model for `H₁ : ID → G₁`,
directly under the existing standard `Cslib.Crypto.PairingGroupFamily.DecisionBDH` assumption.

## Adversary model and game

A `SelectiveROMIBEAdversary` commits to a target identity `id*` before seeing the master public key
(matching `Encryption.SelectiveIBEAdversaryOf`), and then runs its `choose` and `guess` stages with
two word oracles (`Operation := Bool`): channel `false` evaluates the lazy random oracle
`H₁ : List Bool → P.G₁.Carrier d` (returning canonical encodings in `G₁`), and channel `true`
extracts `s • H₁(id)` while logging whether `id*` was extracted. The challenge is admissible when
both messages are canonical target-group encodings (`tm.isElemT d m₀ && tm.isElemT d m₁`).

## Proof structure

Given a Decision BDH challenge `(n, d, u₀, u₁, v₀, w₁, z)` where `u₀ = α • g₀`, `u₁ = α • g₁`,
`v₀ = β • g₀`, `w₁ = γ • g₁`, and `z` is either `(α * β * γ) • gT` or independent `δ • gT`:

1. `bfDBDHDistinguisher` runs `adversary.target n` to obtain `id*`, sets `mpk := ⟨d, u₀⟩`,
   simulates `H₁(id*) := w₁`, lazily assigns fresh `t ← P.G₀.sampleExp n d` for `id ≠ id*` so that
   `H₁(id) = t • g₁` and `Extract(id) = t • u₁ = α • (t • g₁)`, embeds `(v₀, m_bit + z)` as the
   challenge ciphertext, and returns `guess && !extractedTarget`. Its uniform strict-PPT certificate
   `isPPT_bfDBDHDistinguisher` follows directly from `IsOraclePPTOn.isPPTOn_runState`.
2. **Hop 1 (approximate exponent sampling):** replacing `P.G₀.sampleExp n d` inside `simROMOracle`
   with exact uniform `ZMod q` moves each stage by at most `Q / 2 ^ n` via
   `OracleComp.closeTo_run_interpret_simulation` and `closeTo_uniform_sampleExp`.
3. **Hop 2 (real game = ideal DBDH real world):** replacing `setup` and `encryptToPoint` exponent
   draws by exact uniform `α, β` costs `2 / 2 ^ n`; pre-sampling `H₁(id*) = γ • g₁` commutes
   exactly with the lazy random oracle `H₁`, and identical-until-bad absorption on
   `extractedTarget` equates the real and simulated games exactly.
4. **Hop 3 (DBDH random world independence):** for valid canonical `m₀, m₁ ∈ GT`, shifting the
   independent uniform target scalar `δ` hides `bit` completely, so the `false` and `true` random
   DBDH games are identical.

## Main definitions

* `Cslib.Crypto.BonehFranklinIBE.SelectiveROMIBEAdversary`,
  `Cslib.Crypto.BonehFranklinIBE.SelectiveROMIBEAdversary.IsPPT`: selective-ID ROM adversary and
  uniform strict oracle-PPT admissibility.
* `Cslib.Crypto.BonehFranklinIBE.bfSelectiveROMGame`,
  `Cslib.Crypto.BonehFranklinIBE.BFSelectiveROMSecure`: selective-ID IND-sID-CPA ROM game and
  security notion for `BasicIdent`.
* `Cslib.Crypto.BonehFranklinIBE.bfDBDHDistinguisher`: uniform strict-PPT Decision BDH reduction.

## Main results

* `Cslib.Crypto.BonehFranklinIBE.isPPT_bfDBDHDistinguisher`: uniform strict-PPT certificate for
  `bfDBDHDistinguisher`.
* `Cslib.Crypto.BonehFranklinIBE.DecisionBDH.bfSelectiveROMSecure`: `PairingGroupFamily.DecisionBDH`
  implies `BFSelectiveROMSecure`.

## References

* Dan Boneh and Matthew Franklin, *Identity-Based Encryption from the Weil Pairing*, CRYPTO 2001 /
  SIAM J. Comput., 2003.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 15.6 (Attack Games 15.7–15.8, Definitions 15.11–15.12, pp. 647–650).
-/

public section

namespace Cslib.Crypto.BonehFranklinIBE

open Probability OracleComp Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal

/-! ### Selective-ID ROM adversary and real `BasicIdent` game -/

/-- A selective-ID adversary in the random-oracle model for `BasicIdent`: `target` commits to a
target identity and saved state from `n` alone, while `choose` and `guess` query two word oracles
on `Operation := Bool` (`false` = random oracle `H₁`, `true` = key extraction `Extract`). -/
structure SelectiveROMIBEAdversary where
  /-- Choose target identity `id*` and saved state from `n` alone. -/
  target : ℕ → ProbComp (List Bool × List Bool)
  /-- Given `(n, state, mpk)`, query `H₁`/`Extract` and output `((m₀, m₁), state')`. -/
  choose : ℕ → List Bool → List Bool →
    WordOracleComp Bool ((List Bool × List Bool) × List Bool)
  /-- Given `(n, state', ct)`, query `H₁`/`Extract` and output a distinguishing bit. -/
  guess : ℕ → List Bool → List Bool → WordOracleComp Bool Bool

/-- Uniform strict (oracle) PPT admissibility for all three stages of a
`SelectiveROMIBEAdversary`. -/
structure SelectiveROMIBEAdversary.IsPPT (adversary : SelectiveROMIBEAdversary) : Prop where
  /-- Target selection is uniform strict PPT in `n`. -/
  target : IsPPTOn encUnary (encProd encBits encBits) adversary.target
  /-- Message selection is uniform strict oracle PPT in `(n, state, mpk)`. -/
  choose : IsOraclePPTOn (Operation := Bool) (encProd encUnary (encProd encBits encBits))
    (encChoiceOut encBits) (fun ⟨n, state, mpk⟩ => adversary.choose n state mpk)
  /-- Guessing is uniform strict oracle PPT in `(n, state', ct)`. -/
  guess : IsOraclePPTOn (Operation := Bool) encGuessInput encBool
    (fun ⟨n, state, ct⟩ => adversary.guess n state ct)

/-- State of the ideal lazy random oracle `H₁ : ID → G₁` together with a Boolean recording whether
the target identity `id*` was submitted to `Extract`. -/
abbrev RealROMState (P : PairingGroupFamily) (d : P.G₀.Desc) : Type :=
  (List Bool → Option (P.G₁.Carrier d)) × Bool

/-- Look up `id` in the lazy `H₁` cache, sampling a fresh uniform `G₁` element `γ • g₁` (bijective
with uniform `G₁` by `smul_generator_bijective`) if absent. -/
@[expose] noncomputable def lookupOrSampleG₁ (P : PairingGroupFamily) (d : P.G₀.Desc)
    (id : List Bool) (cache : List Bool → Option (P.G₁.Carrier d)) :
    PMF (P.G₁.Carrier d × (List Bool → Option (P.G₁.Carrier d))) :=
  match cache id with
  | some q => PMF.pure (q, cache)
  | none =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun γ =>
      let q := γ • P.G₁.generator d
      (q, Function.update cache id (some q))

/-- The real lazy `H₁` + `Extract` oracle for master secret `s : ZMod q` and target identity
`idStar`: channel `false` evaluates `H₁(id)`, channel `true` evaluates `s • H₁(id)` and marks
`extractedTarget = true` if `id = idStar`. -/
@[expose] noncomputable def realROMOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) (idStar : List Bool) (request : Bool × List Bool)
    (state : RealROMState P d) : PMF (List Bool × RealROMState P d) :=
  (lookupOrSampleG₁ P d request.2 state.1).map fun ⟨q, cache'⟩ =>
    if request.1 then
      (P.G₁.encode d (extractKey s q), (cache', state.2 || (request.2 == idStar)))
    else
      (P.G₁.encode d q, (cache', state.2))

/-- **Selective-ID IND-sID-CPA game in the random-oracle model** for word-level Boneh–Franklin
`BasicIdent` over `P`, target-group membership predicate `tm`, and group parameter generator
`setupGen`. -/
@[expose] noncomputable def bfSelectiveROMGame (P : PairingGroupFamily) (tm : TargetMembership P)
    (setupGen : ℕ → ProbComp P.G₀.Desc) (adversary : SelectiveROMIBEAdversary) (bit : Bool)
    (n : ℕ) : Game :=
  (ProbComp.eval (adversary.target n)).bind fun ⟨idStar, st₀⟩ =>
    (ProbComp.eval (setupGen n)).bind fun d =>
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun s =>
        let pk := P.G₀.smul (d, s, P.G₀.encode d (P.G₀.generator d))
        let mpk := encProd P.G₀.encDesc encBits (d, pk)
        let oracle := realROMOracle P d (s : ZMod (P.G₀.order d)) idStar
        (ProbOracleComp.runWith oracle (adversary.choose n st₀ mpk) (fun _ => none, false)).bind
          fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, stROM₁⟩ =>
            if tm.isElemT d m₀ && tm.isElemT d m₁ then
              (lookupOrSampleG₁ P d idStar stROM₁.1).bind fun ⟨qStar, cache₁'⟩ =>
                (ProbComp.eval (encryptToPoint P n d pk (P.G₁.encode d qStar)
                  (if bit then m₁ else m₀))).bind fun ct =>
                  (ProbOracleComp.runWith oracle (adversary.guess n st₁ ct)
                    (cache₁', stROM₁.2)).map fun ⟨guess, stROM₂⟩ =>
                      guess && !stROM₂.2
            else
              PMF.pure false

/-- **Selective-ID IND-sID-CPA security in the random-oracle model** for word-level Boneh–Franklin
`BasicIdent`. -/
@[expose] def BFSelectiveROMSecure (P : PairingGroupFamily) (tm : TargetMembership P)
    (setupGen : ℕ → ProbComp P.G₀.Desc) : Prop :=
  Game.Indistinguishable
    (fun adversary n => bfSelectiveROMGame P tm setupGen adversary false n)
    (fun adversary n => bfSelectiveROMGame P tm setupGen adversary true n)
    SelectiveROMIBEAdversary.IsPPT

/-! ### Uniform strict-PPT Decision BDH distinguisher -/

/-- State threaded through the PPT DBDH simulator's oracle: an association list mapping non-target
identities to sampled natural exponents, plus a Boolean tracking whether `Extract(id*)` was called.
-/
abbrev SimState : Type := List (List Bool × ℕ) × Bool

/-- Encoding of `SimState`. -/
abbrev encSimState : SimState ↪ List Bool :=
  encProd (encList (encProd encBits encNat)) encBool

/-- PPT simulated `H₁` + `Extract` oracle for DBDH challenge `(u₁, w₁)` and target identity
`idStar`: answers `H₁(id*) = w₁`, lazily samples `t ← P.G₀.sampleExp n d` for `id ≠ id*` to answer
`H₁(id) = t • g₁` and `Extract(id) = t • u₁`, and marks `bad = true` on `Extract(id*)`. -/
@[expose] noncomputable def simROMOracle (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (u₁Word w₁Word idStar : List Bool) (request : Bool × List Bool) (state : SimState) :
    ProbComp (List Bool × SimState) :=
  if request.2 == idStar then
    if request.1 then
      pure ([], (state.1, true))
    else
      pure (w₁Word, state)
  else
    let base := if request.1 then u₁Word else P.G₁.encode d (P.G₁.generator d)
    if (state.1.lookup request.2).isSome then
      let t := (state.1.lookup request.2).getD 0
      pure (P.G₁.smul (d, t, base), state)
    else do
      let t ← P.G₀.sampleExp n d
      pure (P.G₁.smul (d, t, base), ((request.2, t) :: state.1, state.2))

/-- **Decision BDH distinguisher** built from a selective-ID ROM adversary and a challenge bit:
embeds `(u₀, u₁, v₀, w₁, z)` into `mpk = ⟨d, u₀⟩`, `H₁(id*) = w₁`, `Extract(id) = t • u₁`, and
challenge ciphertext `⟨v₀, m_bit + z⟩`. -/
@[expose] noncomputable def bfDBDHDistinguisher (P : PairingGroupFamily) (tm : TargetMembership P)
    (adversary : SelectiveROMIBEAdversary) (bit : Bool) : P.DBDHDistinguisher :=
  fun n d u₀ u₁ v₀ w₁ z => do
    let ⟨idStar, st₀⟩ ← adversary.target n
    let mpk := encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀)
    let oracle := simROMOracle P n d (P.G₁.encode d u₁) (P.G₁.encode d w₁) idStar
    let ⟨⟨⟨m₀, m₁⟩, st₁⟩, sim₁⟩ ← (ProbOracleComp.runState (adversary.choose n st₀ mpk) oracle).run
      ([], false)
    if tm.isElemT d m₀ && tm.isElemT d m₁ then
      let m := if bit then m₁ else m₀
      let ct := encProd encBits encBits (P.G₀.encode d v₀, P.GT.add (d, m, P.GT.encode d z))
      let ⟨guess, ⟨_, extractedTarget⟩⟩ ←
        (ProbOracleComp.runState (adversary.guess n st₁ ct) oracle).run sim₁
      return guess && !extractedTarget
    else
      return false

/-! ### Uniform strict-PPT certificate for `bfDBDHDistinguisher` -/

/-- Caller context for certifying `simROMOracle`: `(n, d, u₁Word, w₁Word, idStar)`. -/
private abbrev SimCaller (P : PairingGroupFamily) : Type :=
  ℕ × P.G₀.Desc × List Bool × List Bool × List Bool

private abbrev encSimCaller (P : PairingGroupFamily) : SimCaller P ↪ List Bool :=
  encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits)))

/-- Project `P.DBDHInput` to its flat word layout `P.encWordDBDHInput` in polynomial time. -/
private theorem computableInPolyTime_dbdhToWords (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun x : P.DBDHInput =>
        (x.secParam, x.groupParameters, P.G₀.encode _ x.leftZero, P.G₁.encode _ x.leftOne,
          P.G₀.encode _ x.rightZero, P.G₁.encode _ x.thirdOne, P.GT.encode _ x.candidateTarget))
      P.encDBDHInput P.encWordDBDHInput :=
  (ComputableInPolyTime.id' (encIn := P.encDBDHInput)).of_enc_eq fun x =>
    (P.encDBDHInput_apply x).symm

private theorem computableInPolyTime_dbdh_n (P : PairingGroupFamily) :
    ComputableInPolyTime (fun x : P.DBDHInput => x.secParam) P.encDBDHInput encUnary :=
  (computableInPolyTime_dbdhToWords P).fst'

private theorem computableInPolyTime_dbdh_d (P : PairingGroupFamily) :
    ComputableInPolyTime (fun x : P.DBDHInput => x.groupParameters) P.encDBDHInput P.G₀.encDesc :=
  (computableInPolyTime_dbdhToWords P).snd'.fst'

private theorem computableInPolyTime_dbdh_u0 (P : PairingGroupFamily) :
    ComputableInPolyTime (fun x : P.DBDHInput => P.G₀.encode _ x.leftZero)
      P.encDBDHInput encBits :=
  (computableInPolyTime_dbdhToWords P).snd'.snd'.fst'

private theorem computableInPolyTime_dbdh_u1 (P : PairingGroupFamily) :
    ComputableInPolyTime (fun x : P.DBDHInput => P.G₁.encode _ x.leftOne)
      P.encDBDHInput encBits :=
  (computableInPolyTime_dbdhToWords P).snd'.snd'.snd'.fst'

private theorem computableInPolyTime_dbdh_v0 (P : PairingGroupFamily) :
    ComputableInPolyTime (fun x : P.DBDHInput => P.G₀.encode _ x.rightZero)
      P.encDBDHInput encBits :=
  (computableInPolyTime_dbdhToWords P).snd'.snd'.snd'.snd'.fst'

private theorem computableInPolyTime_dbdh_w1 (P : PairingGroupFamily) :
    ComputableInPolyTime (fun x : P.DBDHInput => P.G₁.encode _ x.thirdOne)
      P.encDBDHInput encBits :=
  (computableInPolyTime_dbdhToWords P).snd'.snd'.snd'.snd'.snd'.fst'

private theorem computableInPolyTime_dbdh_z (P : PairingGroupFamily) :
    ComputableInPolyTime (fun x : P.DBDHInput => P.GT.encode _ x.candidateTarget)
      P.encDBDHInput encBits :=
  (computableInPolyTime_dbdhToWords P).snd'.snd'.snd'.snd'.snd'.snd'

/-- `simROMOracle` is uniform strict PPT on its handler call encoding. -/
private theorem isPPTOn_simROMOracle (P : PairingGroupFamily) :
    IsPPTOn (encHandlerCall (encSimCaller P) encBool encSimState)
      (encProd encBits encSimState)
      (fun x =>
        simROMOracle P x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2) := by
  let EC := encSimCaller P
  let E := encHandlerCall EC encBool encSimState
  have hc := ComputableInPolyTime.fst EC (encProd (encProd encBool encBits) encSimState)
  have hrs := ComputableInPolyTime.snd EC (encProd (encProd encBool encBits) encSimState)
  have hreq := (ComputableInPolyTime.fst (encProd encBool encBits) encSimState).comp hrs
  have hst := (ComputableInPolyTime.snd (encProd encBool encBits) encSimState).comp hrs
  have hop := (ComputableInPolyTime.fst encBool encBits).comp hreq
  have hid := (ComputableInPolyTime.snd encBool encBits).comp hreq
  have htbl := (ComputableInPolyTime.fst (encList (encProd encBits encNat)) encBool).comp hst
  have hn := (ComputableInPolyTime.fst encUnary
    (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits)))).comp hc
  have hcr := (ComputableInPolyTime.snd encUnary
    (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits)))).comp hc
  have hd := (ComputableInPolyTime.fst P.G₀.encDesc
    (encProd encBits (encProd encBits encBits))).comp hcr
  have hcw := (ComputableInPolyTime.snd P.G₀.encDesc
    (encProd encBits (encProd encBits encBits))).comp hcr
  have hu1 := (ComputableInPolyTime.fst encBits (encProd encBits encBits)).comp hcw
  have hwi := (ComputableInPolyTime.snd encBits (encProd encBits encBits)).comp hcw
  have hw1 := (ComputableInPolyTime.fst encBits encBits).comp hwi
  have hidS := (ComputableInPolyTime.snd encBits encBits).comp hwi
  have hEqStar : ComputableInPolyTime (fun x : SimCaller P × (Bool × List Bool) × SimState =>
      x.2.1.2 == x.1.2.2.2.2) E encBool := by
    simpa only [Function.comp_def, ← beq_eq_decide] using
      ComputableInPolyTime.decide_eq' hid hidS
  have hbase : ComputableInPolyTime (fun x : SimCaller P × (Bool × List Bool) × SimState =>
      if x.2.1.1 then x.1.2.2.1 else P.G₁.encode x.1.2.1 (P.G₁.generator x.1.2.1)) E encBits :=
    ComputableInPolyTime.ite hop hu1 (P.G₁.computableInPolyTime_generator.comp hd)
  have hlook := ComputableInPolyTime.listLookup_with htbl hid
  have hisSome := hlook.optionIsSome
  have htHit := hlook.optionGetDWithInput (ComputableInPolyTime.const 0)
  have hhit : IsPPTOn E (encProd encBits encSimState)
      (fun x => pure (P.G₁.smul (x.1.2.1, (x.2.2.1.lookup x.2.1.2).getD 0,
        if x.2.1.1 then x.1.2.2.1 else P.G₁.encode x.1.2.1 (P.G₁.generator x.1.2.1)), x.2.2)) :=
    ((P.G₁.computableInPolyTime_smul.comp (hd.prod (htHit.prod hbase))).prod hst).isPPTOn
  have hmiss : IsPPTOn E (encProd encBits encSimState)
      (fun x => do
        let t ← P.G₀.sampleExp x.1.1 x.1.2.1
        pure (P.G₁.smul (x.1.2.1, t,
          if x.2.1.1 then x.1.2.2.1 else P.G₁.encode x.1.2.1 (P.G₁.generator x.1.2.1)),
          ((x.2.1.2, t) :: x.2.2.1, x.2.2.2))) := by
    have hE1 := ComputableInPolyTime.fst E encNat
    have ht := ComputableInPolyTime.snd E encNat
    have hsm := P.G₁.computableInPolyTime_smul.comp
      ((hd.comp hE1).prod (ht.prod (hbase.comp hE1)))
    have htbl' := ComputableInPolyTime.cons' ((hid.comp hE1).prod ht) (htbl.comp hE1)
    have hbad' := ((ComputableInPolyTime.snd (encList (encProd encBits encNat)) encBool).comp
      hst).comp hE1
    exact (P.G₀.isPPTOn_sampleExp hn hd).bind_with (hsm.prod (htbl'.prod hbad')).isPPTOn
  have htargetBranch : IsPPTOn E (encProd encBits encSimState)
      (fun x => if x.2.1.1 then pure ([], (x.2.2.1, true)) else pure (x.1.2.2.2.1, x.2.2)) :=
    IsPPTOn.cond hop ((ComputableInPolyTime.const []).prod (htbl.prod (.const true))).isPPTOn
      (hw1.prod hst).isPPTOn
  unfold simROMOracle
  exact IsPPTOn.cond hEqStar htargetBranch (IsPPTOn.cond hisSome hhit hmiss)

/-- Every supported output of `P.G₀.sampleExp n d` is strictly below `P.G₀.order d`. -/
private theorem lt_order_of_mem_support_sampleExp (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {t : ℕ} (ht : t ∈ (ProbComp.eval (P.G₀.sampleExp n d)).support) : t < P.G₀.order d := by
  simp only [PrimeOrderGroupFamily.sampleExp, ProbComp.eval_sampleModNat, PMF.mem_support_map_iff]
    at ht
  obtain ⟨r, _, rfl⟩ := ht
  exact Nat.mod_lt _ (P.G₀.prime_order d).pos

/-- Resource-allowance function for `simROMOracle`. -/
private def simResourceBound (P : PairingGroupFamily) (c₁ k₁ co ko : ℕ) (d : P.G₀.Desc)
    (r : List Bool) : ℕ :=
  8 * r.length + 2 * (c₁ * ((P.G₀.encDesc d).length + 1) ^ k₁) +
    4 * (co * ((P.G₀.encDesc d).length + 1) ^ ko) + 8

/-- Resource allowance bound for `simROMOracle` on valid group-element caller words. -/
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
    · refine ⟨trivial, by simp, ?_⟩
      simp only [encSimState, length_encProd, encBool_apply, List.length_singleton]
      omega
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hres
    cases hlk : state.1.lookup req.2 with
    | some t =>
      simp only [hlk, Option.isSome_some, Option.getD_some, ↓reduceIte, ProbComp.eval_pure,
        PMF.support_pure, Set.mem_singleton_iff] at hres
      rcases hres with rfl
      have hsm := hsmulLen t req.1
      dsimp only
      exact ⟨trivial, by omega, by omega⟩
    | none =>
      simp only [hlk, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.support_pure,
        Set.mem_singleton_iff] at hres
      obtain ⟨t, ht, rfl⟩ := hres
      have htLen := (length_encNat_mono (lt_order_of_mem_support_sampleExp P n d ht).le).trans
        (hord d)
      have hsm := hsmulLen t req.1
      dsimp only
      simp only [encSimState, length_encProd, encList_cons, List.length_append]
      have hdel : (delimit (encProd encBits encNat (req.2, t))).length =
          2 * (2 * req.2.length + 1 + (encNat t).length) + 1 := by enc_len
      exact ⟨trivial, by omega, by omega⟩

/-- Polynomial-time certificate for the `simROMOracle` resource-allowance function. -/
private theorem computableInPolyTime_simResources (P : PairingGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → P.G₀.Desc} (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (c₁ k₁ co ko : ℕ) :
    ComputableInPolyTime
      (fun pair : α × List Bool => simResourceBound P c₁ k₁ co ko (d pair.1) pair.2)
      (encProd enc encBits) encUnary := by
  unfold simResourceBound
  have hp1 := ComputableInPolyTime.fst enc encBits
  have hp2 := ComputableInPolyTime.snd enc encBits
  have hlenR := ComputableInPolyTime.length_bits.comp hp2
  have hlenD : ComputableInPolyTime (fun p : α × List Bool => (P.G₀.encDesc (d p.1)).length + 1)
      (encProd enc encBits) encUnary :=
    ((ComputableInPolyTime.encoding_length P.G₀.encDesc).comp (hd.comp hp1)).unary_add' (.const 1)
  have ht1 := ComputableInPolyTime.unary_mul' (.const 8) hlenR
  have ht2 := ComputableInPolyTime.unary_mul' (.const 2)
    (ComputableInPolyTime.unary_mul' (.const c₁)
      ((ComputableInPolyTime.unary_pow k₁).comp hlenD))
  have ht3 := ComputableInPolyTime.unary_mul' (.const 4)
    (ComputableInPolyTime.unary_mul' (.const co)
      ((ComputableInPolyTime.unary_pow ko).comp hlenD))
  exact ((ht1.unary_add' ht2).unary_add' ht3).unary_add' (.const 8)

/-- Generic uniform strict-PPT certificate for running any oracle-PPT program against
`simROMOracle` parameterized by a DBDH input and target identity extracted in polynomial time. -/
private theorem isPPTOn_simOracleRun (P : PairingGroupFamily) {Caller α β : Type}
    {encC : Caller ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {prog : α → WordOracleComp Bool β} (hprog : IsOraclePPTOn encA encB prog)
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
  have hn := (computableInPolyTime_dbdh_n P).comp htoIn
  have hd : ComputableInPolyTime (fun c => (toIn c).groupParameters) encC P.G₀.encDesc :=
    (computableInPolyTime_dbdh_d P).comp htoIn
  have hu1 := (computableInPolyTime_dbdh_u1 P).comp htoIn
  have hw1 := (computableInPolyTime_dbdh_w1 P).comp htoIn
  have hcaller : ComputableInPolyTime
      (fun c => ((toIn c).secParam, (toIn c).groupParameters, P.G₁.encode _ (toIn c).leftOne,
        P.G₁.encode _ (toIn c).thirdOne, toId c)) encC (encSimCaller P) :=
    hn.prod (hd.prod (hu1.prod (hw1.prod htoId)))
  have horacle : IsPPTOn (encHandlerCall encC encBool encSimState) (encProd encBits encSimState)
      (fun ⟨c, req, s⟩ =>
        simROMOracle P (toIn c).secParam (toIn c).groupParameters
          (P.G₁.encode _ (toIn c).leftOne) (P.G₁.encode _ (toIn c).thirdOne) (toId c) req s) := by
    have h0 := (isPPTOn_simROMOracle P).preprocess
      ((hcaller.comp (ComputableInPolyTime.fst encC _)).prod (ComputableInPolyTime.snd encC _))
    exact (show (fun x : Caller × (Bool × List Bool) × SimState =>
        simROMOracle P (toIn x.1).secParam (toIn x.1).groupParameters
          (P.G₁.encode _ (toIn x.1).leftOne) (P.G₁.encode _ (toIn x.1).thirdOne)
          (toId x.1) x.2.1 x.2.2) =
        (fun ⟨c, req, s⟩ =>
          simROMOracle P (toIn c).secParam (toIn c).groupParameters
            (P.G₁.encode _ (toIn c).leftOne) (P.G₁.encode _ (toIn c).thirdOne)
            (toId c) req s) by funext ⟨c, req, s⟩; rfl) ▸ h0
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
    {adversary : SelectiveROMIBEAdversary} (hA : adversary.IsPPT) :
    IsPPTOn (encProd P.encDBDHInput (encProd encBits encBits))
      (encProd (encChoiceOut encBits) encSimState)
      (fun a => (ProbOracleComp.runState (adversary.choose a.1.secParam a.2.2
        (encProd P.G₀.encDesc encBits (a.1.groupParameters, P.G₀.encode _ a.1.leftZero)))
          (simROMOracle P a.1.secParam a.1.groupParameters (P.G₁.encode _ a.1.leftOne)
            (P.G₁.encode _ a.1.thirdOne) a.2.1)).run ([], false)) := by
  let E0 := encProd P.encDBDHInput (encProd encBits encBits)
  have h0_in := ComputableInPolyTime.fst P.encDBDHInput (encProd encBits encBits)
  have h0_tgt := ComputableInPolyTime.snd P.encDBDHInput (encProd encBits encBits)
  have hn := (computableInPolyTime_dbdh_n P).comp h0_in
  have hd := (computableInPolyTime_dbdh_d P).comp h0_in
  have hu0 := (computableInPolyTime_dbdh_u0 P).comp h0_in
  have hprep : ComputableInPolyTime
      (fun a : P.DBDHInput × List Bool × List Bool =>
        (a.1.secParam, a.2.2,
          encProd P.G₀.encDesc encBits (a.1.groupParameters, P.G₀.encode _ a.1.leftZero)))
      E0 (encProd encUnary (encProd encBits encBits)) :=
    hn.prod (h0_tgt.snd'.prod (hd.prod hu0).encoding_comp)
  exact isPPTOn_simOracleRun P hA.choose h0_in h0_tgt.fst' hprep (.const ([], false))

private theorem isPPTOn_bfGuessRun (P : PairingGroupFamily)
    {adversary : SelectiveROMIBEAdversary} (hA : adversary.IsPPT) (bit : Bool) :
    IsPPTOn (encProd (encProd P.encDBDHInput (encProd encBits encBits))
        (encProd (encChoiceOut encBits) encSimState))
      (encProd encBool encSimState)
      (fun p => (ProbOracleComp.runState (adversary.guess p.1.1.secParam p.2.1.2
        (encProd encBits encBits (P.G₀.encode _ p.1.1.rightZero,
          P.GT.add (p.1.1.groupParameters, if bit then p.2.1.1.2 else p.2.1.1.1,
            P.GT.encode _ p.1.1.candidateTarget))))
          (simROMOracle P p.1.1.secParam p.1.1.groupParameters (P.G₁.encode _ p.1.1.leftOne)
            (P.G₁.encode _ p.1.1.thirdOne) p.1.2.1)).run p.2.2) := by
  let E0 := encProd P.encDBDHInput (encProd encBits encBits)
  let E1 := encProd E0 (encProd (encChoiceOut encBits) encSimState)
  have h1_0 := ComputableInPolyTime.fst E0 (encProd (encChoiceOut encBits) encSimState)
  have h1_out := ComputableInPolyTime.snd E0 (encProd (encChoiceOut encBits) encSimState)
  have h1_ch := h1_out.fst'
  have h1_m0 := h1_ch.fst'.fst'
  have h1_m1 := h1_ch.fst'.snd'
  have h1_in := h1_0.fst'
  have hn := (computableInPolyTime_dbdh_n P).comp h1_in
  have hd := (computableInPolyTime_dbdh_d P).comp h1_in
  have hv0 := (computableInPolyTime_dbdh_v0 P).comp h1_in
  have hz := (computableInPolyTime_dbdh_z P).comp h1_in
  have h1_m : ComputableInPolyTime
      (fun p : (P.DBDHInput × List Bool × List Bool) × ChoiceOut (List Bool) × SimState =>
        if bit then p.2.1.1.2 else p.2.1.1.1) E1 encBits := by cases bit <;> assumption
  have h1_v := P.GT.computableInPolyTime_add.comp (hd.prod (h1_m.prod hz))
  have h1_ct := (hv0.prod h1_v).encoding_comp
  have hprep : ComputableInPolyTime
      (fun p : (P.DBDHInput × List Bool × List Bool) × ChoiceOut (List Bool) × SimState =>
        (p.1.1.secParam, p.2.1.2, encProd encBits encBits (P.G₀.encode _ p.1.1.rightZero,
          P.GT.add (p.1.1.groupParameters, if bit then p.2.1.1.2 else p.2.1.1.1,
            P.GT.encode _ p.1.1.candidateTarget)))) E1 encGuessInput :=
    hn.prod (h1_ch.snd'.prod h1_ct)
  exact isPPTOn_simOracleRun P hA.guess h1_in h1_0.snd'.fst' hprep h1_out.snd'

private theorem isPPTOn_bfChallengeBranch (P : PairingGroupFamily) (tm : TargetMembership P)
    {adversary : SelectiveROMIBEAdversary} (hA : adversary.IsPPT) (bit : Bool) :
    IsPPTOn (encProd (encProd P.encDBDHInput (encProd encBits encBits))
        (encProd (encChoiceOut encBits) encSimState)) encBool (fun p =>
      if tm.isElemT p.1.1.groupParameters p.2.1.1.1 && tm.isElemT p.1.1.groupParameters p.2.1.1.2
      then do
        let out₂ ← (ProbOracleComp.runState (adversary.guess p.1.1.secParam p.2.1.2
          (encProd encBits encBits (P.G₀.encode _ p.1.1.rightZero,
            P.GT.add (p.1.1.groupParameters, if bit then p.2.1.1.2 else p.2.1.1.1,
              P.GT.encode _ p.1.1.candidateTarget))))
            (simROMOracle P p.1.1.secParam p.1.1.groupParameters (P.G₁.encode _ p.1.1.leftOne)
              (P.G₁.encode _ p.1.1.thirdOne) p.1.2.1)).run p.2.2
        return out₂.1 && !out₂.2.2
      else return false) := by
  let E0 := encProd P.encDBDHInput (encProd encBits encBits)
  let E1 := encProd E0 (encProd (encChoiceOut encBits) encSimState)
  have h1_0 := ComputableInPolyTime.fst E0 (encProd (encChoiceOut encBits) encSimState)
  have h1_out := ComputableInPolyTime.snd E0 (encProd (encChoiceOut encBits) encSimState)
  have h1_m0 := h1_out.fst'.fst'.fst'
  have h1_m1 := h1_out.fst'.fst'.snd'
  have h1_d := (computableInPolyTime_dbdh_d P).comp h1_0.fst'
  have hvalid : ComputableInPolyTime
      (fun p : (P.DBDHInput × List Bool × List Bool) × ChoiceOut (List Bool) × SimState =>
        tm.isElemT p.1.1.groupParameters p.2.1.1.1 &&
          tm.isElemT p.1.1.groupParameters p.2.1.1.2) E1 encBool :=
    ComputableInPolyTime.bool_and.comp
      ((tm.computableInPolyTime_isElemT.comp (h1_d.prod h1_m0)).prod
        (tm.computableInPolyTime_isElemT.comp (h1_d.prod h1_m1)))
  have hpost : ComputableInPolyTime
      (fun out : Bool × SimState => out.1 && !out.2.2) (encProd encBool encSimState) encBool :=
    ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.fst encBool encSimState).prod
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.snd encBool encSimState).snd'))
  have hfalse : IsPPTOn E1 encBool (fun _ => pure false) :=
    (ComputableInPolyTime.const (encIn := E1) (encOut := encBool) false).isPPTOn
  exact IsPPTOn.cond hvalid
    ((isPPTOn_bfGuessRun P hA bit).bind_with
      (hpost.comp (ComputableInPolyTime.snd E1 _)).isPPTOn) hfalse

/-- **Uniform strict-PPT certificate** for `bfDBDHDistinguisher`. -/
theorem isPPT_bfDBDHDistinguisher (P : PairingGroupFamily) (tm : TargetMembership P)
    {adversary : SelectiveROMIBEAdversary} (hA : adversary.IsPPT) (bit : Bool) :
    (bfDBDHDistinguisher P tm adversary bit).IsPPT := by
  let stage1 (x : P.DBDHInput) (t : List Bool × List Bool) : ProbComp Bool := do
    let out₁ ← (ProbOracleComp.runState (adversary.choose x.secParam t.2
      (encProd P.G₀.encDesc encBits (x.groupParameters, P.G₀.encode _ x.leftZero)))
      (simROMOracle P x.secParam x.groupParameters (P.G₁.encode _ x.leftOne)
        (P.G₁.encode _ x.thirdOne) t.1)).run ([], false)
    if tm.isElemT x.groupParameters out₁.1.1.1 && tm.isElemT x.groupParameters out₁.1.1.2
    then do
      let out₂ ← (ProbOracleComp.runState (adversary.guess x.secParam out₁.1.2
        (encProd encBits encBits (P.G₀.encode _ x.rightZero,
          P.GT.add (x.groupParameters, if bit then out₁.1.1.2 else out₁.1.1.1,
            P.GT.encode _ x.candidateTarget))))
        (simROMOracle P x.secParam x.groupParameters (P.G₁.encode _ x.leftOne)
          (P.G₁.encode _ x.thirdOne) t.1)).run out₁.2
      return out₂.1 && !out₂.2.2
    else return false
  have hstage1 : IsPPTOn (encProd P.encDBDHInput (encProd encBits encBits)) encBool
      (fun a => stage1 a.1 a.2) :=
    (isPPTOn_bfChooseRun P hA).bind_with (isPPTOn_bfChallengeBranch P tm hA bit)
  have hall := (hA.target.preprocess (computableInPolyTime_dbdh_n P)).bind_with
    (second := stage1) hstage1
  unfold PairingGroupFamily.DBDHDistinguisher.IsPPT
  have hEq : (fun a : P.DBDHInput => do let b ← adversary.target a.secParam; stage1 a b) =
      fun x : P.DBDHInput => bfDBDHDistinguisher P tm adversary bit x.secParam x.groupParameters
        x.leftZero x.leftOne x.rightZero x.thirdOne x.candidateTarget := by
    funext x
    unfold bfDBDHDistinguisher
    rfl
  exact hEq ▸ hall

/-! ### Exact and approximate simulation hops -/

/-- Ideal (exact-uniform) twin of `SimState` storing `ZMod q` scalars. -/
private abbrev IdealSimState (P : PairingGroupFamily) (d : P.G₀.Desc) : Type :=
  List (List Bool × ZMod (P.G₀.order d)) × Bool

/-- Project natural exponents in `SimState` to `ZMod (P.G₀.order d)`. -/
private def castSimState (P : PairingGroupFamily) (d : P.G₀.Desc) (s : SimState) :
    IdealSimState P d :=
  (s.1.map fun e => (e.1, (e.2 : ZMod (P.G₀.order d))), s.2)

private theorem lookup_map_castSimState (P : PairingGroupFamily) (d : P.G₀.Desc)
    (table : List (List Bool × ℕ)) (id : List Bool) :
    (table.map fun e => (e.1, (e.2 : ZMod (P.G₀.order d)))).lookup id =
      (table.lookup id).map (Nat.cast : ℕ → ZMod (P.G₀.order d)) := by
  induction table with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.lookup_cons]
    cases h : (id == hd.1) <;> simp [List.lookup, h, ih]

/-- Exact-uniform twin of `simROMOracle`. -/
private noncomputable def idealSimOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u₁ w₁ : P.G₁.Carrier d) (idStar : List Bool) (request : Bool × List Bool)
    (state : IdealSimState P d) : PMF (List Bool × IdealSimState P d) :=
  if request.2 == idStar then
    if request.1 then
      PMF.pure ([], (state.1, true))
    else
      PMF.pure (P.G₁.encode d w₁, state)
  else
    let base := if request.1 then u₁ else P.G₁.generator d
    match state.1.lookup request.2 with
    | some t => PMF.pure (P.G₁.encode d (t • base), state)
    | none =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun t =>
        (P.G₁.encode d (t • base), ((request.2, t) :: state.1, state.2))

/-- One call of `simROMOracle` commutes with `castSimState` to `idealSimOracle` within
`1 / 2 ^ n`. -/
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
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte, castSimState, lookup_map_castSimState]
    cases hlook : state.1.lookup request.2 with
    | some t =>
      simp only [Option.isSome_some, Option.getD_some, Option.map_some, ↓reduceIte,
        ProbComp.eval_pure, PMF.pure_map]
      cases request.1 <;> simp only [↓reduceIte, Bool.false_eq_true, P.G₁.smul_encode]
      · exact (CloseTo.refl _).mono zero_le
      · exact (CloseTo.refl _).mono zero_le
    | none =>
      simp only [Option.isSome_none, Option.map_none, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      have hmap : ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun t =>
            PMF.pure (P.G₁.smul (d, t, if request.1 then P.G₁.encode d u₁
              else P.G₁.encode d (P.G₁.generator d)),
              ((request.2, t) :: state.1).map fun e => (e.1, (e.2 : ZMod (P.G₀.order d))),
              state.2)) =
          ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d))).map
            fun t => (P.G₁.encode d (t • if request.1 then u₁ else P.G₁.generator d),
              ((request.2, t) :: state.1.map fun e => (e.1, (e.2 : ZMod (P.G₀.order d))),
                state.2)) := by
        rw [PMF.map_comp, PMF.map]
        congr 1 with t : 1
        cases request.1 <;> simp [Function.comp_def, P.G₁.smul_encode]
      rw [hmap]
      have hcl := (P.G₀.closeTo_uniform_sampleExp n d).symm.map (fun t : ZMod (P.G₀.order d) =>
        (P.G₁.encode d (t • if request.1 then u₁ else P.G₁.generator d),
          ((request.2, t) :: state.1.map fun e => (e.1, (e.2 : ZMod (P.G₀.order d))), state.2)))
      simpa only [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
        ENNReal.coe_ofNat] using hcl

/-- Running a `Q`-query `WordOracleComp Bool` against `simROMOracle` commutes with `castSimState`
to `idealSimOracle` within `Q / 2 ^ n`. -/
private theorem closeTo_runState_sim_ideal (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (u₁ w₁ : P.G₁.Carrier d) (idStar : List Bool) {α : Type}
    (prog : WordOracleComp Bool α) {Q : ℕ} (hQ : prog.IsQueryBounded Q) (state : SimState) :
    CloseTo
      ((ProbComp.eval ((ProbOracleComp.runState prog
          (simROMOracle P n d (P.G₁.encode d u₁) (P.G₁.encode d w₁) idStar)).run state)).map
        fun x => (x.1, castSimState P d x.2))
      (ProbOracleComp.runWith (idealSimOracle P d u₁ w₁ idStar) prog (castSimState P d state))
      ((Q : ℝ≥0∞) * (1 / 2 ^ n)) := by
  have hsim := OracleComp.closeTo_run_interpret_simulation
    (cost := Sum.elim (fun _ => 0) (fun _ => 1))
    (oracle := OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
      (fun req s => ProbComp.eval
        (simROMOracle P n d (P.G₁.encode d u₁) (P.G₁.encode d w₁) idStar req s)))
    (oracle' := OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
      (idealSimOracle P d u₁ w₁ idStar))
    (relate := fun s => PMF.pure (castSimState P d s)) (ε := 1 / 2 ^ n)
    (step := fun q s => by
      cases q with
      | inl m =>
        simp only [OracleComp.sumHandler, StateT.lift, PMF.monad_bind_eq_bind,
          PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.pure_map, Sum.elim_inl,
          Nat.cast_zero, zero_mul]
        exact (CloseTo.refl _).mono le_rfl
      | inr req =>
        simp only [OracleComp.sumHandler, PMF.pure_bind, Sum.elim_inr, Nat.cast_one, one_mul,
          PMF.map]
        exact closeTo_simROMOracle_idealSimOracle P n d u₁ w₁ idStar req s)
    prog hQ state
  rw [ProbOracleComp.eval_runState, ProbOracleComp.runWith_eq_run_interpret,
    ProbOracleComp.runWith_eq_run_interpret]
  simpa only [PMF.pure_bind, PMF.map, PMF.bind_bind, Function.comp_def] using hsim

/-- Every supported output of `simROMOracle` projects via `castSimState` into the support of
`idealSimOracle`. -/
private theorem mem_support_idealSimOracle_of_sim (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (u₁ w₁ : P.G₁.Carrier d) (idStar : List Bool) (req : Bool × List Bool) (s : SimState)
    {res : List Bool × SimState}
    (hres : res ∈ (ProbComp.eval
      (simROMOracle P n d (P.G₁.encode d u₁) (P.G₁.encode d w₁) idStar req s)).support) :
    (res.1, castSimState P d res.2) ∈
      (idealSimOracle P d u₁ w₁ idStar req (castSimState P d s)).support := by
  unfold simROMOracle at hres
  unfold idealSimOracle
  by_cases hEq : (req.2 == idStar) = true
  · simp only [hEq, ↓reduceIte] at hres ⊢
    rcases req with ⟨b, id⟩
    cases b <;>
      simp only [↓reduceIte, Bool.false_eq_true, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hres ⊢ <;>
      (rcases hres with rfl; rfl)
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hres ⊢
    simp only [castSimState, lookup_map_castSimState]
    cases hlk : s.1.lookup req.2 with
    | some t =>
      simp only [hlk, Option.isSome_some, Option.getD_some, ↓reduceIte, ProbComp.eval_pure,
        PMF.support_pure, Set.mem_singleton_iff] at hres
      rcases hres with rfl
      cases req.1 <;> simp [P.G₁.smul_encode]
    | none =>
      simp only [hlk, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.support_pure,
        Set.mem_singleton_iff] at hres
      obtain ⟨t, _, rfl⟩ := hres
      simp only [Option.map_none, PMF.mem_support_map_iff, PMF.mem_support_uniformOfFintype,
        true_and]
      refine ⟨(t : ZMod (P.G₀.order d)), ?_⟩
      cases req.1 <;> simp [P.G₁.smul_encode]

/-- Support preservation along `castSimState` from `simROMOracle` to `idealSimOracle`. -/
private theorem mem_support_runWith_castSimState (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (u₁ w₁ : P.G₁.Carrier d) (idStar : List Bool) {α : Type} (prog : WordOracleComp Bool α) :
    ∀ (s : SimState) {out : α × SimState},
      out ∈ (ProbComp.eval ((ProbOracleComp.runState prog
        (simROMOracle P n d (P.G₁.encode d u₁) (P.G₁.encode d w₁) idStar)).run s)).support →
      (out.1, castSimState P d out.2) ∈
        (ProbOracleComp.runWith (idealSimOracle P d u₁ w₁ idStar) prog
          (castSimState P d s)).support := by
  induction prog with
  | pure a =>
    intro s out hout
    rw [ProbOracleComp.eval_runState, ProbOracleComp.runWith_eq_run_interpret] at hout
    rw [ProbOracleComp.runWith_eq_run_interpret]
    change out ∈ (PMF.pure (a, s)).support at hout
    change (out.1, castSimState P d out.2) ∈ (PMF.pure (a, castSimState P d s)).support
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hout ⊢
    rcases hout with rfl
    rfl
  | liftBind q cont ih =>
    intro s out hout
    rw [ProbOracleComp.eval_runState, ProbOracleComp.runWith_eq_run_interpret] at hout
    rw [ProbOracleComp.runWith_eq_run_interpret]
    let H₁ := OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
      (fun req st => ProbComp.eval (simROMOracle P n d (P.G₁.encode d u₁) (P.G₁.encode d w₁)
        idStar req st))
    let H₂ := OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
      (idealSimOracle P d u₁ w₁ idStar)
    change out ∈ ((H₁ q s).bind fun x => (OracleComp.interpret H₁ (cont x.1)).run x.2).support
      at hout
    change (out.1, castSimState P d out.2) ∈
      ((H₂ q (castSimState P d s)).bind fun x =>
        (OracleComp.interpret H₂ (cont x.1)).run x.2).support
    simp only [PMF.mem_support_bind_iff] at hout ⊢
    obtain ⟨mid, hmid, hout⟩ := hout
    cases q with
    | inl m =>
      simp only [H₁, H₂, StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hmid ⊢
      obtain ⟨r, hr, rfl⟩ := hmid
      refine ⟨(r, castSimState P d s), ⟨r, hr, rfl⟩, ?_⟩
      have h := ih r s (by
        rwa [ProbOracleComp.eval_runState, ProbOracleComp.runWith_eq_run_interpret])
      rwa [ProbOracleComp.runWith_eq_run_interpret] at h
    | inr req =>
      simp only [H₁, H₂, OracleComp.sumHandler] at hmid ⊢
      refine ⟨(mid.1, castSimState P d mid.2),
        mem_support_idealSimOracle_of_sim P n d u₁ w₁ idStar req s hmid, ?_⟩
      have h := ih mid.1 mid.2 (by
        rwa [ProbOracleComp.eval_runState, ProbOracleComp.runWith_eq_run_interpret])
      rwa [ProbOracleComp.runWith_eq_run_interpret] at h

/-- Pre-sampling `H₁(idStar)` commutes with `realROMOracle`. -/
private noncomputable def preloadTarget (P : PairingGroupFamily) (d : P.G₀.Desc)
    (idStar : List Bool) (s : RealROMState P d) : PMF (RealROMState P d) :=
  (lookupOrSampleG₁ P d idStar s.1).map fun ⟨_, cache'⟩ => (cache', s.2)

private theorem preloadTarget_step (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) (idStar : List Bool) (req : Bool × List Bool)
    (st : RealROMState P d) :
    ((realROMOracle P d s idStar req st).bind fun x => (preloadTarget P d idStar x.2).map
        (x.1, ·)) =
      (preloadTarget P d idStar st).bind (realROMOracle P d s idStar req) := by
  unfold realROMOracle preloadTarget lookupOrSampleG₁
  by_cases hEq : req.2 = idStar
  · subst hEq
    cases h : st.1 req.2 with
    | some q => cases req.1 <;> simp [h]
    | none =>
      cases req.1 <;>
        simp [PMF.bind_map, PMF.map_comp, Function.comp_def, Function.update_self]
  · cases h1 : st.1 req.2 with
    | some q1 =>
      cases h2 : st.1 idStar with
      | some q2 => cases req.1 <;> simp [h1, h2]
      | none =>
        cases req.1 <;>
          simp [h1, h2, Function.update_of_ne hEq, PMF.map]
    | none =>
      cases h2 : st.1 idStar with
      | some q2 =>
        cases req.1 <;>
          simp [h1, h2, Function.update_of_ne (Ne.symm hEq), PMF.map]
      | none =>
        cases req.1 <;>
          simp only [↓reduceIte, Bool.false_eq_true, h1, h2, PMF.map, Function.comp_def,
            PMF.bind_bind, PMF.pure_bind, Function.update_of_ne hEq,
            Function.update_of_ne (Ne.symm hEq)] <;>
          · rw [PMF.bind_comm]
            congr 1 with γ₁ : 1
            congr 1 with γ₂ : 1
            rw [Function.update_comm hEq]

/-- Running any `WordOracleComp` against `realROMOracle` commutes with `preloadTarget`. -/
private theorem runWith_preloadTarget (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) (idStar : List Bool) {α : Type}
    (prog : WordOracleComp Bool α) (st : RealROMState P d) :
    ((ProbOracleComp.runWith (realROMOracle P d s idStar) prog st).bind fun x =>
        (preloadTarget P d idStar x.2).map (x.1, ·)) =
      (preloadTarget P d idStar st).bind fun st' =>
        ProbOracleComp.runWith (realROMOracle P d s idStar) prog st' := by
  rw [ProbOracleComp.runWith_eq_run_interpret]
  simp_rw [ProbOracleComp.runWith_eq_run_interpret]
  exact OracleComp.run_interpret_simulation
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
      (realROMOracle P d s idStar))
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
      (realROMOracle P d s idStar))
    (preloadTarget P d idStar)
    (fun q st => by
      cases q with
      | inl m =>
        simp only [OracleComp.sumHandler, StateT.lift, PMF.monad_bind_eq_bind,
          PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.map]
        rw [PMF.bind_comm]
        rfl
      | inr req => exact preloadTarget_step P d s idStar req st)
    prog st

/-- Embed `IdealSimState` into `RealROMState` by mapping `idStar ↦ some w₁` and `(id, t) ↦ t • g₁`.
-/
private def embedSimState (P : PairingGroupFamily) (d : P.G₀.Desc) (idStar : List Bool)
    (w₁ : P.G₁.Carrier d) (s : IdealSimState P d) : RealROMState P d :=
  (fun id => if id = idStar then some w₁ else (s.1.lookup id).map (· • P.G₁.generator d), s.2)

/-- One-step correspondence between `idealSimOracle` (on `α • g₁`, `w₁`) and `realROMOracle` (on
master secret `α`) under `embedSimState`, up to extraction of `idStar`. -/
private theorem idealSimOracle_step_embed (P : PairingGroupFamily) (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) (w₁ : P.G₁.Carrier d) (idStar : List Bool)
    (req : Bool × List Bool) (s : IdealSimState P d) :
    ((idealSimOracle P d (α • P.G₁.generator d) w₁ idStar req s).map fun x =>
        (x.1, embedSimState P d idStar w₁ x.2, x.2.2)) =
      if req.1 && (req.2 == idStar) then
        PMF.pure ([], (embedSimState P d idStar w₁ (s.1, true)), true)
      else
        (realROMOracle P d α idStar req (embedSimState P d idStar w₁ s)).map fun y =>
          (y.1, y.2, y.2.2) := by
  unfold idealSimOracle realROMOracle lookupOrSampleG₁ embedSimState
  by_cases hEq : req.2 = idStar
  · subst hEq
    cases req.1 <;> simp
  · have hbeq : (req.2 == idStar) = false := beq_false_of_ne hEq
    simp only [hEq, hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
    cases hlook : s.1.lookup req.2 with
    | some t =>
      simp only [Option.map_some, PMF.pure_map]
      cases req.1
      · simp
      · simp only [↓reduceIte, extractKey, smul_comm t α]
    | none =>
      simp only [Option.map_none, PMF.map_comp, Function.comp_def]
      congr 1 with t : 1
      have hupd : (fun id => if id = idStar then some w₁ else
          (((req.2, t) :: s.1).lookup id).map (· • P.G₁.generator d)) =
          Function.update (fun id => if id = idStar then some w₁ else
            (s.1.lookup id).map (· • P.G₁.generator d)) req.2 (some (t • P.G₁.generator d)) := by
        funext id
        by_cases hid : id = req.2
        · subst hid; simp [hEq]
        · have hb : (id == req.2) = false := beq_false_of_ne hid
          simp [Function.update_of_ne hid, List.lookup_cons, hb]
      cases req.1
      · simp [hupd]
      · simp only [↓reduceIte, extractKey, smul_comm t α, hupd]

/-- Once a monotone `bad` flag is `true`, masking the output with `!bad` yields `PMF.pure false`.
-/
private theorem map_run_eq_pure_false_of_bad {σ : Type}
    (O : (q : _) → StateT σ PMF _) (b : σ → Bool)
    (habs : ∀ q st, b st = true → ∀ x ∈ (O q st).support, b x.2 = true)
    (p : WordOracleComp Bool Bool) :
    ∀ (st : σ), b st = true →
      ((OracleComp.interpret O p).run st).map (fun x => x.1 && !b x.2) = PMF.pure false := by
  induction p with
  | pure a => intro st hst; simp [hst]
  | liftBind q' c' ih' =>
    intro st hst
    change (((O q' st).bind fun x => (OracleComp.interpret O (c' x.1)).run x.2).map
      fun x => x.1 && !b x.2) = PMF.pure false
    rw [PMF.map_bind]
    trans ((O q' st).bind fun _ => PMF.pure false)
    · exact PMF.bind_congr_on_support _ _ _ fun x hx => ih' x.1 x.2 (habs q' st hst x hx)
    · simp [PMF.bind_const]

/-- Step form of `map_run_eq_pure_false_of_bad` for one query followed by a continuation. -/
private theorem map_run_bind_eq_pure_false_of_bad {σ : Type}
    (O : (q : _) → StateT σ PMF _) (b : σ → Bool)
    (habs : ∀ q st, b st = true → ∀ x ∈ (O q st).support, b x.2 = true)
    (q : _) (cont : _ → WordOracleComp Bool Bool) (st : σ) (hst : b st = true) :
    ((O q st).bind fun x =>
      ((OracleComp.interpret O (cont x.1)).run x.2).map fun z => z.1 && !b z.2) =
      PMF.pure false := by
  trans ((O q st).bind fun _ => PMF.pure false)
  · exact PMF.bind_congr_on_support _ _ _ fun x hx =>
      map_run_eq_pure_false_of_bad O b habs (cont x.1) x.2 (habs q st hst x hx)
  · simp [PMF.bind_const]

/-- Both `idealSimOracle` and `realROMOracle` keep `extractedTarget = true` once set. -/
private theorem idealSimOracle_bad_absorb (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u₁ w₁ : P.G₁.Carrier d) (idStar : List Bool) (q : _) (st : IdealSimState P d)
    (hst : st.2 = true) {x : _}
    (hx : x ∈ (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
      (idealSimOracle P d u₁ w₁ idStar) q st).support) : x.2.2 = true := by
  cases q with
  | inl m =>
    simp only [OracleComp.sumHandler, StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨_, _, rfl⟩ := hx; exact hst
  | inr req =>
    simp only [OracleComp.sumHandler, idealSimOracle] at hx
    by_cases h1 : (req.2 == idStar) = true
    · simp only [h1, ↓reduceIte] at hx
      rcases req with ⟨b, id⟩
      cases b <;>
        simp only [↓reduceIte, Bool.false_eq_true, PMF.support_pure,
          Set.mem_singleton_iff] at hx <;>
        (rcases hx with rfl; first | rfl | exact hst)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
      cases hlk : st.1.lookup req.2 with
      | some t =>
        simp only [hlk, PMF.support_pure, Set.mem_singleton_iff] at hx
        rcases hx with rfl; exact hst
      | none =>
        simp only [hlk, PMF.mem_support_map_iff] at hx
        obtain ⟨_, _, rfl⟩ := hx; exact hst

private theorem realROMOracle_bad_absorb (P : PairingGroupFamily) (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) (idStar : List Bool) (q : _) (st : RealROMState P d)
    (hst : st.2 = true) {y : _}
    (hy : y ∈ (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
      (realROMOracle P d α idStar) q st).support) : y.2.2 = true := by
  cases q with
  | inl m =>
    simp only [OracleComp.sumHandler, StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨_, _, rfl⟩ := hy; exact hst
  | inr req =>
    simp only [OracleComp.sumHandler, realROMOracle, PMF.mem_support_map_iff] at hy
    obtain ⟨⟨_, _⟩, _, rfl⟩ := hy
    cases req.1 <;> simp [hst]

/-- Any `WordOracleComp Bool Bool` masked by `!extractedTarget` has identical distributions under
`idealSimOracle` and `realROMOracle` (via `embedSimState`). -/
private theorem idealSim_prog_eq_realROM_prog (P : PairingGroupFamily) (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) (w₁ : P.G₁.Carrier d) (idStar : List Bool)
    (prog : WordOracleComp Bool Bool) :
    ∀ s : IdealSimState P d,
      (ProbOracleComp.runWith (idealSimOracle P d (α • P.G₁.generator d) w₁ idStar) prog s).map
        (fun x => x.1 && !x.2.2) =
      (ProbOracleComp.runWith (realROMOracle P d α idStar) prog
        (embedSimState P d idStar w₁ s)).map (fun y => y.1 && !y.2.2) := by
  let O₁ := OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
    (idealSimOracle P d (α • P.G₁.generator d) w₁ idStar)
  let O₂ := OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
    (realROMOracle P d α idStar)
  have habs₁ : ∀ q st, st.2 = true → ∀ x ∈ (O₁ q st).support, x.2.2 = true :=
    fun q st hst _ hx => idealSimOracle_bad_absorb P d (α • P.G₁.generator d) w₁ idStar q st hst hx
  have habs₂ : ∀ q st, st.2 = true → ∀ y ∈ (O₂ q st).support, y.2.2 = true :=
    fun q st hst _ hy => realROMOracle_bad_absorb P d α idStar q st hst hy
  induction prog with
  | pure a =>
    intro s
    rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
    change (PMF.pure (a, s)).map (fun x => x.1 && !x.2.2) =
      (PMF.pure (a, embedSimState P d idStar w₁ s)).map (fun y => y.1 && !y.2.2)
    simp [embedSimState]
  | liftBind q cont ih =>
    intro s
    rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
    change (((O₁ q s).bind fun x => (OracleComp.interpret O₁ (cont x.1)).run x.2).map
        fun x => x.1 && !x.2.2) =
      (((O₂ q (embedSimState P d idStar w₁ s)).bind fun y =>
        (OracleComp.interpret O₂ (cont y.1)).run y.2).map fun y => y.1 && !y.2.2)
    simp only [PMF.map_bind]
    by_cases hs : s.2 = true
    · exact (map_run_bind_eq_pure_false_of_bad O₁ Prod.snd habs₁ q cont s hs).trans
        (map_run_bind_eq_pure_false_of_bad O₂ Prod.snd habs₂ q cont
          (embedSimState P d idStar w₁ s) hs).symm
    · cases q with
      | inl m =>
        simp only [O₁, O₂, StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.bind_bind, PMF.pure_bind]
        congr 1 with x : 1
        simpa only [ProbOracleComp.runWith_eq_run_interpret] using ih x s
      | inr req =>
        by_cases hkill : (req.1 && (req.2 == idStar)) = true
        · simp only [Bool.and_eq_true, beq_iff_eq] at hkill
          have h1 : ((O₁ (.inr req) s).bind fun x =>
              ((OracleComp.interpret O₁ (cont x.1)).run x.2).map fun z => z.1 && !z.2.2) =
              PMF.pure false := by
            simp only [O₁, idealSimOracle, hkill.1, hkill.2, beq_self_eq_true, ↓reduceIte,
              PMF.pure_bind]
            exact map_run_eq_pure_false_of_bad O₁ Prod.snd habs₁ (cont []) (s.1, true) rfl
          have h2 : ((O₂ (.inr req) (embedSimState P d idStar w₁ s)).bind fun y =>
              ((OracleComp.interpret O₂ (cont y.1)).run y.2).map fun z => z.1 && !z.2.2) =
              PMF.pure false := by
            simp only [O₂, realROMOracle, lookupOrSampleG₁, embedSimState, hkill.1, hkill.2,
              ↓reduceIte, beq_self_eq_true, Bool.or_true, PMF.pure_map, PMF.pure_bind]
            exact map_run_eq_pure_false_of_bad O₂ Prod.snd habs₂ (cont _) _ rfl
          exact h1.trans h2.symm
        · have hst' := idealSimOracle_step_embed P d α w₁ idStar req s
          simp only [hkill, Bool.false_eq_true, ↓reduceIte] at hst'
          have hcongr := congrArg (fun μ => μ.bind fun t : List Bool × RealROMState P d × Bool =>
            ((OracleComp.interpret O₂ (cont t.1)).run t.2.1).map fun z => z.1 && !z.2.2) hst'
          simp only [PMF.bind_map, Function.comp_def] at hcongr
          trans ((O₁ (.inr req) s).bind fun x =>
              ((OracleComp.interpret O₂ (cont x.1)).run (embedSimState P d idStar w₁ x.2)).map
                fun z => z.1 && !z.2.2)
          · congr 1 with x : 1
            simpa only [ProbOracleComp.runWith_eq_run_interpret] using ih x.1 x.2
          · exact hcongr

/-- Combined two-stage game equality between `idealSimOracle` (on DBDH real tuple) and
`realROMOracle` (with preloaded `H₁(id*) = γ • g₁`). -/
private theorem idealSim_eq_idealReal (P : PairingGroupFamily) (tm : TargetMembership P)
    (d : P.G₀.Desc) (adversary : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ)
    (idStar st₀ : List Bool) (α β γ : ZMod (P.G₀.order d)) :
    let u₀ := α • P.G₀.generator d
    let u₁ := α • P.G₁.generator d
    let v₀ := β • P.G₀.generator d
    let w₁ := γ • P.G₁.generator d
    let z := (α * β * γ) • P.GT.generator d
    let mpk := encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀)
    ((ProbOracleComp.runWith (idealSimOracle P d u₁ w₁ idStar)
        (adversary.choose n st₀ mpk) ([], false)).bind fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, sim₁⟩ =>
      if tm.isElemT d m₀ && tm.isElemT d m₁ then
        let ct := encProd encBits encBits
          (P.G₀.encode d v₀, P.GT.add (d, if bit then m₁ else m₀, P.GT.encode d z))
        (ProbOracleComp.runWith (idealSimOracle P d u₁ w₁ idStar)
          (adversary.guess n st₁ ct) sim₁).map fun ⟨guess, sim₂⟩ => guess && !sim₂.2
      else PMF.pure false) =
    ((ProbOracleComp.runWith (realROMOracle P d α idStar)
        (adversary.choose n st₀ mpk) (Function.update (fun _ => none) idStar (some w₁), false)).bind
      fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, real₁⟩ =>
        if tm.isElemT d m₀ && tm.isElemT d m₁ then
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
  let combined : WordOracleComp Bool Bool := do
    let out₁ ← adversary.choose n st₀ mpk
    if tm.isElemT d out₁.1.1 && tm.isElemT d out₁.1.2 then
      let ct := encProd encBits encBits
        (P.G₀.encode d v₀, P.GT.add (d, if bit then out₁.1.2 else out₁.1.1, P.GT.encode d z))
      adversary.guess n out₁.2 ct
    else
      return false
  have hinit : embedSimState P d idStar w₁ ([], false) =
      (Function.update (fun _ => none) idStar (some w₁), false) := by
    ext id : 2
    · by_cases hid : id = idStar
      · subst hid; simp [embedSimState]
      · simp [embedSimState, List.lookup, hid]
    · rfl
  have hfold : ∀ {σ : Type} (O : Bool × List Bool → StateT σ PMF (List Bool)) (bad : σ → Bool)
      (s₀ : σ),
      ((ProbOracleComp.runWith O (adversary.choose n st₀ mpk) s₀).bind fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, s₁⟩ =>
        if tm.isElemT d m₀ && tm.isElemT d m₁ then
          let ct := encProd encBits encBits
            (P.G₀.encode d v₀, P.GT.add (d, if bit then m₁ else m₀, P.GT.encode d z))
          (ProbOracleComp.runWith O (adversary.guess n st₁ ct) s₁).map fun ⟨g, s₂⟩ => g && !bad s₂
        else PMF.pure false) =
      (ProbOracleComp.runWith O combined s₀).map fun x => x.1 && !bad x.2 := fun O bad s₀ => by
    simp only [combined, ProbOracleComp.runWith_bind, PMF.map_bind]
    congr 1 with ⟨⟨⟨m₀, m₁⟩, st₁⟩, s₁⟩ : 1
    by_cases hv : (tm.isElemT d m₀ && tm.isElemT d m₁) = true
    · simp only [hv, ↓reduceIte]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      change PMF.pure false =
        (ProbOracleComp.runWith O (pure false) s₁).map fun x => x.1 && !bad x.2
      rw [ProbOracleComp.runWith_pure, PMF.pure_map]
      simp
  rw [hfold _ Prod.snd ([], false), ← hinit,
    hfold _ Prod.snd (embedSimState P d idStar w₁ ([], false))]
  exact idealSim_prog_eq_realROM_prog P d α w₁ idStar combined ([], false)

/-! ### DBDH random-world bit independence -/

/-- In the random Decision BDH game (`z = δ • gT` for independent uniform `δ`), the challenge
ciphertext masks `m_bit` with an independent uniform element of `GT`, so the `false` and `true`
experiments are identical. -/
private theorem dbdhRandomGame_false_eq_true (P : PairingGroupFamily) (tm : TargetMembership P)
    (setup : ℕ → PMF P.G₀.Desc) (adversary : SelectiveROMIBEAdversary) (n : ℕ) :
    P.dbdhRandomGame setup (bfDBDHDistinguisher P tm adversary false) n =
      P.dbdhRandomGame setup (bfDBDHDistinguisher P tm adversary true) n := by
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
        (P.G₁.encode d (γ • P.G₁.generator d)) idStar)).run ([], false)))]
  congr 1 with ⟨⟨⟨m₀, m₁⟩, st₁⟩, sim₁⟩ : 1
  by_cases hv : (tm.isElemT d m₀ && tm.isElemT d m₁) = true
  · simp only [hv, ↓reduceIte, Bool.false_eq_true]
    simp only [Bool.and_eq_true] at hv
    obtain ⟨M₀, hm₀⟩ := (tm.isElemT_iff d m₀).mp hv.1
    obtain ⟨M₁, hm₁⟩ := (tm.isElemT_iff d m₁).mp hv.2
    obtain ⟨μ₀, rfl⟩ := P.GT.toFamily.smul_generator_surjective d M₀
    obtain ⟨μ₁, rfl⟩ := P.GT.toFamily.smul_generator_surjective d M₁
    have hshift : ∀ (μ : ZMod (P.G₀.order d)),
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
          (ProbComp.eval ((ProbOracleComp.runState (adversary.guess n st₁
            (encProd encBits encBits (P.G₀.encode d (β • P.G₀.generator d),
              P.GT.add (d, P.GT.encode d (μ • P.GT.generator d),
                P.GT.encode d (δ • P.GT.generator d)))))
            (simROMOracle P n d (P.G₁.encode d (α • P.G₁.generator d))
              (P.G₁.encode d (γ • P.G₁.generator d)) idStar)).run sim₁)).map
            fun out₂ => out₂.1 && !out₂.2.2) =
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
          (ProbComp.eval ((ProbOracleComp.runState (adversary.guess n st₁
            (encProd encBits encBits (P.G₀.encode d (β • P.G₀.generator d),
              P.GT.encode d (δ • P.GT.generator d))))
            (simROMOracle P n d (P.G₁.encode d (α • P.G₁.generator d))
              (P.G₁.encode d (γ • P.G₁.generator d)) idStar)).run sim₁)).map
            fun out₂ => out₂.1 && !out₂.2.2 := fun μ => by
      conv_lhs => rw [← Probability.PMF.uniformOfFintype_map_equiv (Equiv.addLeft (-μ)),
        PMF.bind_map]
      congr 1 with δ : 1
      simp only [Function.comp_def, Equiv.coe_addLeft, P.GT.add_encode, ← add_smul,
        add_neg_cancel_left]
    simp only [hm₀, hm₁, ProbComp.eval_bind, ProbComp.eval_pure]
    exact (hshift μ₀).trans (hshift μ₁).symm
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const]

/-! ### Polynomial query budget extraction and game-hop chain -/

/-- Uniform polynomial query-count bounds on `choose` and `guess` across all supported executions.
-/
private theorem exists_poly_query_bounds (P : PairingGroupFamily)
    (setupGen : ℕ → ProbComp P.G₀.Desc)
    (hdesc : ∃ cd kd, ∀ n, ∀ d ∈ (ProbComp.eval (setupGen n)).support,
      (P.G₀.encDesc d).length ≤ cd * (n + 1) ^ kd)
    {adversary : SelectiveROMIBEAdversary} (hA : adversary.IsPPT) :
    ∃ Q₁ Q₂ : ℕ → ℕ, PolynomiallyBounded Q₁ ∧ PolynomiallyBounded Q₂ ∧
      ∀ n, ∀ d ∈ (ProbComp.eval (setupGen n)).support,
        ∀ t ∈ (ProbComp.eval (adversary.target n)).support,
          ∀ u₀ v₀ : P.G₀.Carrier d,
            (adversary.choose n t.2
              (encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀))).IsQueryBounded (Q₁ n) ∧
            ∀ (oracle : Bool × List Bool → StateT (IdealSimState P d) PMF (List Bool))
              (out₁ : ChoiceOut (List Bool)) (st₁ : IdealSimState P d),
              (out₁, st₁) ∈ (ProbOracleComp.runWith oracle
                (adversary.choose n t.2
                  (encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀))) ([], false)).support →
              ∀ m z : P.GT.Carrier d,
                (adversary.guess n out₁.2
                  (encProd encBits encBits
                    (P.G₀.encode d v₀, P.GT.encode d (m + z)))).IsQueryBounded (Q₂ n) := by
  obtain ⟨cd, kd, hcd⟩ := hdesc
  obtain ⟨c0, k0, hG0⟩ := P.G₀.exists_length_encode_le
  obtain ⟨cT, kT, hGT⟩ := P.GT.toFamily.exists_length_encode_le
  obtain ⟨tT, hPolyT, hCompT⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.target
  obtain ⟨cTgt, kTgt, htT⟩ := hPolyT.exists_le
  obtain ⟨tC, hPolyC, hCompC⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hA.choose
  obtain ⟨cCh, kCh, htC⟩ := hPolyC.exists_le
  obtain ⟨tG, hPolyG, hCompG⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hA.guess
  obtain ⟨cGu, kGu, htG⟩ := hPolyG.exists_le
  let Bdesc : ℕ → ℕ := fun n => cd * (n + 1) ^ kd
  let BG0 : ℕ → ℕ := fun n => c0 * (Bdesc n + 1) ^ k0
  let BGT : ℕ → ℕ := fun n => cT * (Bdesc n + 1) ^ kT
  let Btgt : ℕ → ℕ := fun n => cTgt * (n + 1) ^ kTgt
  let Q₁ : ℕ → ℕ := fun n => cCh * (2 * n + 2 * Btgt n + 2 * Bdesc n + BG0 n + 7) ^ kCh
  let Q₂ : ℕ → ℕ := fun n => cGu * (2 * n + 2 * Q₁ n + 2 * BG0 n + BGT n + 7) ^ kGu
  refine ⟨Q₁, Q₂, by dsimp only [Q₁, Btgt, BG0, Bdesc]; fun_prop,
    by dsimp only [Q₂, Q₁, Btgt, BG0, BGT, Bdesc]; fun_prop, fun n d hd t ht u₀ v₀ => ?_⟩
  have hdLen : (P.G₀.encDesc d).length ≤ Bdesc n := hcd n d hd
  have hu0Len : (P.G₀.encode d u₀).length ≤ BG0 n :=
    (hG0 d u₀).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hdLen 1) _))
  have hv0Len : (P.G₀.encode d v₀).length ≤ BG0 n :=
    (hG0 d v₀).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hdLen 1) _))
  have hst0Len : t.2.length ≤ Btgt n := by
    have h1 := (hCompT.length_le n ht).trans (htT n)
    have h2 : (encUnary n).length = n := by simp [encUnary_apply]
    rw [h2] at h1
    have h3 : t.2.length ≤ (encProd encBits encBits t).length := by enc_len
    exact h3.trans h1
  have hchInLen : (encProd encUnary (encProd encBits encBits)
      (n, t.2, encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀))).length + 1 ≤
      2 * n + 2 * Btgt n + 2 * Bdesc n + BG0 n + 7 := by
    have : (encProd encUnary (encProd encBits encBits)
        (n, t.2, encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀))).length =
        2 * n + 1 + (2 * t.2.length + 1 + (2 * (P.G₀.encDesc d).length + 1 +
          (P.G₀.encode d u₀).length)) := by enc_len
    omega
  have htC_le : tC (n, t.2, encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀)) ≤ Q₁ n :=
    (htC _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hchInLen _))
  refine ⟨(hCompC.isQueryBounded _).mono htC_le, fun oracle out₁ st₁ hout₁ m z => ?_⟩
  have hst1Len : out₁.2.length ≤ Q₁ n := by
    have h1 := (hCompC.length_le _ oracle _ _ hout₁).trans htC_le
    have h2 : out₁.2.length ≤ (encChoiceOut encBits out₁).length := by enc_len
    exact h2.trans h1
  have hmzLen : (P.GT.encode d (m + z)).length ≤ BGT n :=
    (hGT d (m + z)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hdLen 1) _))
  have hguInLen : (encGuessInput (n, out₁.2,
      encProd encBits encBits (P.G₀.encode d v₀, P.GT.encode d (m + z)))).length + 1 ≤
      2 * n + 2 * Q₁ n + 2 * BG0 n + BGT n + 7 := by
    have : (encGuessInput (n, out₁.2,
        encProd encBits encBits (P.G₀.encode d v₀, P.GT.encode d (m + z)))).length =
        2 * n + 1 + (2 * out₁.2.length + 1 + (2 * (P.G₀.encode d v₀).length + 1 +
          (P.GT.encode d (m + z)).length)) := by enc_len
    omega
  exact (hCompG.isQueryBounded _).mono
    ((htG _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hguInLen _)))

/-- Intermediate hybrid game: exact uniform `(α, β, γ)` with `idealSimOracle`. -/
private noncomputable def idealDBDHGame (P : PairingGroupFamily) (tm : TargetMembership P)
    (setupGen : ℕ → ProbComp P.G₀.Desc) (adversary : SelectiveROMIBEAdversary) (bit : Bool)
    (n : ℕ) : Game :=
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
              (adversary.choose n st₀ mpk) ([], false)).bind fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, sim₁⟩ =>
              if tm.isElemT d m₀ && tm.isElemT d m₁ then
                let ct := encProd encBits encBits
                  (P.G₀.encode d v₀, P.GT.add (d, if bit then m₁ else m₀, P.GT.encode d z))
                (ProbOracleComp.runWith (idealSimOracle P d u₁ w₁ idStar)
                  (adversary.guess n st₁ ct) sim₁).map fun ⟨guess, sim₂⟩ => guess && !sim₂.2
              else PMF.pure false

/-- `realROMOracle` never overwrites an existing entry in the `H₁` cache. -/
private theorem realROMOracle_preserves_entry (P : PairingGroupFamily) (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) (idStar : List Bool) (qStar : P.G₁.Carrier d)
    {β' : Type} (prog : WordOracleComp Bool β') :
    ∀ (st : RealROMState P d), st.1 idStar = some qStar →
      ∀ out ∈ (ProbOracleComp.runWith (realROMOracle P d α idStar) prog st).support,
        out.2.1 idStar = some qStar := by
  induction prog with
  | pure a =>
    intro st hst out hout
    rw [ProbOracleComp.runWith_eq_run_interpret] at hout
    change out ∈ (PMF.pure (a, st)).support at hout
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hout
    rcases hout with rfl
    exact hst
  | liftBind q cont ih =>
    intro st hst out hout
    rw [ProbOracleComp.runWith_eq_run_interpret] at hout
    let H := OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
      (realROMOracle P d α idStar)
    change out ∈ ((H q st).bind fun x => (OracleComp.interpret H (cont x.1)).run x.2).support
      at hout
    simp only [PMF.mem_support_bind_iff] at hout
    obtain ⟨mid, hmid, hout⟩ := hout
    cases q with
    | inl m =>
      simp only [H, StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hmid
      obtain ⟨r, _, rfl⟩ := hmid
      exact ih r _ hst _ (by rwa [ProbOracleComp.runWith_eq_run_interpret])
    | inr req =>
      simp only [H, realROMOracle, lookupOrSampleG₁, PMF.mem_support_map_iff] at hmid
      obtain ⟨⟨q0, ca'⟩, hca, rfl⟩ := hmid
      have hcaStar : ca' idStar = some qStar := by
        cases hlk : st.1 req.2 with
        | some q1 =>
          simp only [hlk, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hca
          rcases hca with ⟨_, rfl⟩; exact hst
        | none =>
          have hne : req.2 ≠ idStar := fun he => by subst he; simp [hst] at hlk
          simp only [hlk, PMF.mem_support_map_iff, Prod.mk.injEq] at hca
          obtain ⟨_, _, _, rfl⟩ := hca
          simp [Function.update_of_ne (Ne.symm hne), hst]
      rcases req with ⟨b, id⟩
      cases b <;> exact ih _ _ hcaStar _ (by rwa [ProbOracleComp.runWith_eq_run_interpret])

/-- For fixed `(d, idStar, st₀, α)`, replacing lazy `H₁(idStar)` by preloaded uniform `γ • g₁`
and switching to `idealSimOracle` is exact. -/
private theorem idealReal_eq_idealDBDH_fixed (P : PairingGroupFamily) (tm : TargetMembership P)
    (d : P.G₀.Desc) (adversary : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ)
    (idStar st₀ : List Bool) (α : ZMod (P.G₀.order d)) :
    ((ProbOracleComp.runWith (realROMOracle P d α idStar)
        (adversary.choose n st₀ (encProd P.G₀.encDesc encBits (d,
          P.G₀.encode d (α • P.G₀.generator d)))) (fun _ => none, false)).bind
      fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, stROM₁⟩ =>
        if tm.isElemT d m₀ && tm.isElemT d m₁ then
          (lookupOrSampleG₁ P d idStar stROM₁.1).bind fun ⟨qStar, cache₁'⟩ =>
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
          (adversary.choose n st₀ mpk) ([], false)).bind fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, sim₁⟩ =>
          if tm.isElemT d m₀ && tm.isElemT d m₁ then
            let ct := encProd encBits encBits
              (P.G₀.encode d v₀, P.GT.add (d, if bit then m₁ else m₀, P.GT.encode d z))
            (ProbOracleComp.runWith (idealSimOracle P d u₁ w₁ idStar)
              (adversary.guess n st₁ ct) sim₁).map fun ⟨guess, sim₂⟩ => guess && !sim₂.2
          else PMF.pure false := by
  simp_rw [idealSim_eq_idealReal P tm d adversary bit n idStar st₀ α]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d)))]
  have hgamma : ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun γ =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
        (ProbOracleComp.runWith (realROMOracle P d α idStar)
          (adversary.choose n st₀ (encProd P.G₀.encDesc encBits (d,
            P.G₀.encode d (α • P.G₀.generator d))))
          (Function.update (fun _ => none) idStar (some (γ • P.G₁.generator d)), false)).bind
          fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, real₁⟩ =>
            if tm.isElemT d m₀ && tm.isElemT d m₁ then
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
          if tm.isElemT d m₀ && tm.isElemT d m₁ then
            (lookupOrSampleG₁ P d idStar real₁.1).bind fun ⟨qStar, cache₁'⟩ =>
              (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
                let ct := encProd encBits encBits
                  (P.G₀.encode d (β • P.G₀.generator d),
                    P.GT.add (d, if bit then m₁ else m₀,
                      P.GT.encode d (β • P.pair d (α • P.G₀.generator d) qStar)))
                (ProbOracleComp.runWith (realROMOracle P d α idStar)
                  (adversary.guess n st₁ ct) (cache₁', real₁.2)).map fun ⟨g, s₂⟩ => g && !s₂.2
          else PMF.pure false := by
    simp only [preloadTarget, lookupOrSampleG₁, PMF.map_comp, PMF.bind_map, Function.comp_def]
    congr 1 with γ : 1
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d)))]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, real₁⟩ hreal₁ => ?_
    have hstar := realROMOracle_preserves_entry P d α idStar (γ • P.G₁.generator d) _ _ (by simp)
      _ hreal₁
    by_cases hv : (tm.isElemT d m₀ && tm.isElemT d m₁) = true
    · simp only [hv, ↓reduceIte]
      rw [hstar]
      simp only [PMF.pure_bind]
    · simp [hv, PMF.bind_const]
  rw [hgamma, ← PMF.bind_bind, ← runWith_preloadTarget]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  congr 1 with ⟨⟨⟨m₀, m₁⟩, st₁⟩, stROM₁⟩ : 1
  by_cases hv : (tm.isElemT d m₀ && tm.isElemT d m₁) = true
  · simp only [hv, ↓reduceIte, preloadTarget, PMF.bind_map, Function.comp_def]
    cases hlk : stROM₁.1 idStar with
    | some qStar => simp [lookupOrSampleG₁, hlk]
    | none =>
      simp only [lookupOrSampleG₁, hlk, PMF.bind_map, Function.comp_def, Function.update_self,
        PMF.pure_bind]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]

/-- Fixed-parameter real game body using `encryptToPoint` (approximate encryption exponent). -/
private noncomputable def realStageGame (P : PairingGroupFamily) (tm : TargetMembership P)
    (adversary : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (α : ZMod (P.G₀.order d)) : Game :=
  (ProbOracleComp.runWith (realROMOracle P d α idStar)
    (adversary.choose n st₀ (encProd P.G₀.encDesc encBits (d,
      P.G₀.encode d (α • P.G₀.generator d)))) (fun _ => none, false)).bind
    fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, stROM₁⟩ =>
      if tm.isElemT d m₀ && tm.isElemT d m₁ then
        (lookupOrSampleG₁ P d idStar stROM₁.1).bind fun ⟨qStar, cache₁'⟩ =>
          (ProbComp.eval (encryptToPoint P n d (P.G₀.encode d (α • P.G₀.generator d))
            (P.G₁.encode d qStar) (if bit then m₁ else m₀))).bind fun ct =>
            (ProbOracleComp.runWith (realROMOracle P d α idStar)
              (adversary.guess n st₁ ct) (cache₁', stROM₁.2)).map fun ⟨g, s₂⟩ => g && !s₂.2
      else PMF.pure false

/-- Fixed-parameter real game body with exact uniform encryption exponent `β : ZMod q`. -/
private noncomputable def idealEncryptStageGame (P : PairingGroupFamily) (tm : TargetMembership P)
    (adversary : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (α : ZMod (P.G₀.order d)) : Game :=
  (ProbOracleComp.runWith (realROMOracle P d α idStar)
    (adversary.choose n st₀ (encProd P.G₀.encDesc encBits (d,
      P.G₀.encode d (α • P.G₀.generator d)))) (fun _ => none, false)).bind
    fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, stROM₁⟩ =>
      if tm.isElemT d m₀ && tm.isElemT d m₁ then
        (lookupOrSampleG₁ P d idStar stROM₁.1).bind fun ⟨qStar, cache₁'⟩ =>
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
private theorem advantage_encrypt_sampleExp_le (P : PairingGroupFamily) (tm : TargetMembership P)
    (adversary : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) (α : ZMod (P.G₀.order d)) :
    Game.advantage (realStageGame P tm adversary bit n d idStar st₀ α)
      (idealEncryptStageGame P tm adversary bit n d idStar st₀ α) ≤ (1 : ℝ≥0) / 2 ^ n := by
  unfold realStageGame idealEncryptStageGame
  refine Game.advantage_bind_le_of_support _ _ _ fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, stROM₁⟩ _ => ?_
  by_cases hv : (tm.isElemT d m₀ && tm.isElemT d m₁) = true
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
private theorem advantage_real_idealDBDH_le (P : PairingGroupFamily) (tm : TargetMembership P)
    (setupGen : ℕ → ProbComp P.G₀.Desc) (adversary : SelectiveROMIBEAdversary) (bit : Bool)
    (n : ℕ) :
    Game.advantage (bfSelectiveROMGame P tm setupGen adversary bit n)
      (idealDBDHGame P tm setupGen adversary bit n) ≤ (2 : ℝ≥0) / 2 ^ n := by
  unfold bfSelectiveROMGame idealDBDHGame
  rw [PMF.bind_comm (ProbComp.eval (adversary.target n))]
  refine Game.advantage_bind_le_of_support _ _ _ fun d _ => ?_
  refine Game.advantage_bind_le_of_support _ _ _ fun ⟨idStar, st₀⟩ _ => ?_
  have h1 := P.G₀.advantage_bind_sampleExp_le n d
    (realStageGame P tm adversary bit n d idStar st₀)
  have h2 := Game.advantage_bind_le_of_support (PMF.uniformOfFintype (ZMod (P.G₀.order d)))
    (realStageGame P tm adversary bit n d idStar st₀)
    (idealEncryptStageGame P tm adversary bit n d idStar st₀) fun α _ =>
      advantage_encrypt_sampleExp_le P tm adversary bit n d idStar st₀ α
  have hL_eq : ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun s =>
      let pk := P.G₀.smul (d, s, P.G₀.encode d (P.G₀.generator d))
      let mpk := encProd P.G₀.encDesc encBits (d, pk)
      let oracle := realROMOracle P d (s : ZMod (P.G₀.order d)) idStar
      (ProbOracleComp.runWith oracle (adversary.choose n st₀ mpk) (fun _ => none, false)).bind
        fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, stROM₁⟩ =>
          if tm.isElemT d m₀ && tm.isElemT d m₁ then
            (lookupOrSampleG₁ P d idStar stROM₁.1).bind fun ⟨qStar, cache₁'⟩ =>
              (ProbComp.eval (encryptToPoint P n d pk (P.G₁.encode d qStar)
                (if bit then m₁ else m₀))).bind fun ct =>
                (ProbOracleComp.runWith oracle (adversary.guess n st₁ ct)
                  (cache₁', stROM₁.2)).map fun ⟨guess, stROM₂⟩ => guess && !stROM₂.2
          else PMF.pure false) =
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun s =>
        realStageGame P tm adversary bit n d idStar st₀ s := by
    congr 1 with s : 1
    simp only [realStageGame, P.G₀.smul_encode]
  have hR_eq : (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind
      (idealEncryptStageGame P tm adversary bit n d idStar st₀) =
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
              (adversary.choose n st₀ mpk) ([], false)).bind fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, sim₁⟩ =>
              if tm.isElemT d m₀ && tm.isElemT d m₁ then
                let ct := encProd encBits encBits
                  (P.G₀.encode d v₀, P.GT.add (d, if bit then m₁ else m₀, P.GT.encode d z))
                (ProbOracleComp.runWith (idealSimOracle P d u₁ w₁ idStar)
                  (adversary.guess n st₁ ct) sim₁).map fun ⟨guess, sim₂⟩ => guess && !sim₂.2
              else PMF.pure false := by
    congr 1 with α : 1
    exact idealReal_eq_idealDBDH_fixed P tm d adversary bit n idStar st₀ α
  dsimp only
  rw [hL_eq, ← hR_eq]
  calc _ ≤ (1 : ℝ≥0) / 2 ^ n + 1 / 2 ^ n :=
        (Game.advantage_triangle _ _ _).trans (add_le_add h1 h2)
    _ = (2 : ℝ≥0) / 2 ^ n := by rw [← add_div]; norm_num

/-- Two-stage statistical distance between `simROMOracle` and `idealSimOracle` for fixed DBDH
challenge `(d, α, β, γ)` and target `(idStar, st₀)`. -/
private theorem closeTo_sim_ideal_twoStage (P : PairingGroupFamily) (tm : TargetMembership P)
    (adversary : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (α β γ : ZMod (P.G₀.order d)) (idStar st₀ : List Bool) {Q₁ Q₂ : ℕ}
    (hQ₁ : (adversary.choose n st₀ (encProd P.G₀.encDesc encBits (d,
      P.G₀.encode d (α • P.G₀.generator d)))).IsQueryBounded Q₁)
    (hQ₂ : ∀ (oracle : Bool × List Bool → StateT (IdealSimState P d) PMF (List Bool))
      (out₁ : ChoiceOut (List Bool)) (st₁ : IdealSimState P d),
      (out₁, st₁) ∈ (ProbOracleComp.runWith oracle
        (adversary.choose n st₀ (encProd P.G₀.encDesc encBits (d,
          P.G₀.encode d (α • P.G₀.generator d)))) ([], false)).support →
      ∀ m z : P.GT.Carrier d,
        (adversary.guess n out₁.2
          (encProd encBits encBits
            (P.G₀.encode d (β • P.G₀.generator d), P.GT.encode d (m + z)))).IsQueryBounded Q₂) :
    CloseTo
      ((ProbComp.eval ((ProbOracleComp.runState (adversary.choose n st₀ (encProd P.G₀.encDesc
          encBits (d, P.G₀.encode d (α • P.G₀.generator d))))
          (simROMOracle P n d (P.G₁.encode d (α • P.G₁.generator d))
            (P.G₁.encode d (γ • P.G₁.generator d)) idStar)).run ([], false))).bind
        fun out₁ =>
          if tm.isElemT d out₁.1.1.1 && tm.isElemT d out₁.1.1.2 then
            let ct := encProd encBits encBits
              (P.G₀.encode d (β • P.G₀.generator d),
                P.GT.add (d, if bit then out₁.1.1.2 else out₁.1.1.1,
                  P.GT.encode d ((α * β * γ) • P.GT.generator d)))
            (ProbComp.eval ((ProbOracleComp.runState (adversary.guess n out₁.1.2 ct)
              (simROMOracle P n d (P.G₁.encode d (α • P.G₁.generator d))
                (P.G₁.encode d (γ • P.G₁.generator d)) idStar)).run out₁.2)).map
              fun out₂ => out₂.1 && !out₂.2.2
          else PMF.pure false)
      ((ProbOracleComp.runWith (idealSimOracle P d (α • P.G₁.generator d)
          (γ • P.G₁.generator d) idStar)
          (adversary.choose n st₀ (encProd P.G₀.encDesc encBits (d,
            P.G₀.encode d (α • P.G₀.generator d)))) ([], false)).bind
        fun ⟨⟨⟨m₀, m₁⟩, st₁⟩, sim₁⟩ =>
          if tm.isElemT d m₀ && tm.isElemT d m₁ then
            let ct := encProd encBits encBits
              (P.G₀.encode d (β • P.G₀.generator d),
                P.GT.add (d, if bit then m₁ else m₀,
                  P.GT.encode d ((α * β * γ) • P.GT.generator d)))
            (ProbOracleComp.runWith (idealSimOracle P d (α • P.G₁.generator d)
              (γ • P.G₁.generator d) idStar) (adversary.guess n st₁ ct) sim₁).map
              fun ⟨guess, sim₂⟩ => guess && !sim₂.2
          else PMF.pure false)
      (((Q₁ + Q₂ : ℕ) : ℝ≥0∞) * (1 / 2 ^ n)) := by
  let mpk := encProd P.G₀.encDesc encBits (d, P.G₀.encode d (α • P.G₀.generator d))
  let simO := simROMOracle P n d (P.G₁.encode d (α • P.G₁.generator d))
    (P.G₁.encode d (γ • P.G₁.generator d)) idStar
  let idO := idealSimOracle P d (α • P.G₁.generator d) (γ • P.G₁.generator d) idStar
  have hcl₁ := closeTo_runState_sim_ideal P n d (α • P.G₁.generator d) (γ • P.G₁.generator d)
    idStar (adversary.choose n st₀ mpk) hQ₁ ([], false)
  let stage1Sim := ProbComp.eval ((ProbOracleComp.runState (adversary.choose n st₀ mpk) simO).run
    ([], false))
  let contSim (out₁ : ChoiceOut (List Bool) × SimState) : PMF Bool :=
    if tm.isElemT d out₁.1.1.1 && tm.isElemT d out₁.1.1.2 then
      let ct := encProd encBits encBits
        (P.G₀.encode d (β • P.G₀.generator d),
          P.GT.add (d, if bit then out₁.1.1.2 else out₁.1.1.1,
            P.GT.encode d ((α * β * γ) • P.GT.generator d)))
      (ProbComp.eval ((ProbOracleComp.runState (adversary.guess n out₁.1.2 ct) simO).run
        out₁.2)).map fun out₂ => out₂.1 && !out₂.2.2
    else PMF.pure false
  let contId (out₁ : ChoiceOut (List Bool) × IdealSimState P d) : PMF Bool :=
    if tm.isElemT d out₁.1.1.1 && tm.isElemT d out₁.1.1.2 then
      let ct := encProd encBits encBits
        (P.G₀.encode d (β • P.G₀.generator d),
          P.GT.add (d, if bit then out₁.1.1.2 else out₁.1.1.1,
            P.GT.encode d ((α * β * γ) • P.GT.generator d)))
      (ProbOracleComp.runWith idO (adversary.guess n out₁.1.2 ct) out₁.2).map
        fun out₂ => out₂.1 && !out₂.2.2
    else PMF.pure false
  have hmid : CloseTo (stage1Sim.bind contSim)
      (stage1Sim.bind fun out₁ => contId (out₁.1, castSimState P d out₁.2))
      ((Q₂ : ℝ≥0∞) * (1 / 2 ^ n)) := by
    refine CloseTo.bind_right stage1Sim fun out₁ hout₁ => ?_
    dsimp only [contSim, contId]
    by_cases hv : (tm.isElemT d out₁.1.1.1 && tm.isElemT d out₁.1.1.2) = true
    · simp only [hv, ↓reduceIte]
      simp only [Bool.and_eq_true] at hv
      obtain ⟨M₀, hm₀⟩ := (tm.isElemT_iff d out₁.1.1.1).mp hv.1
      obtain ⟨M₁, hm₁⟩ := (tm.isElemT_iff d out₁.1.1.2).mp hv.2
      have hout₁_ideal := mem_support_runWith_castSimState P n d (α • P.G₁.generator d)
        (γ • P.G₁.generator d) idStar _ ([], false) hout₁
      have hmb : (if bit then out₁.1.1.2 else out₁.1.1.1) =
          P.GT.encode d (if bit then M₁ else M₀) := by cases bit <;> simp [hm₀, hm₁]
      rw [hmb, P.GT.add_encode]
      have hQ₂' := hQ₂ _ out₁.1 (castSimState P d out₁.2) hout₁_ideal
        (if bit then M₁ else M₀) ((α * β * γ) • P.GT.generator d)
      have hcl₂ := (closeTo_runState_sim_ideal P n d (α • P.G₁.generator d)
        (γ • P.G₁.generator d) idStar _ hQ₂' out₁.2).map fun x => x.1 && !x.2.2
      simpa only [PMF.map_comp, Function.comp_def, castSimState] using hcl₂
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact (CloseTo.refl _).mono zero_le
  have hfst := hcl₁.bind_left contId
  simp only [PMF.bind_map, Function.comp_def] at hfst
  refine (hmid.trans hfst).mono (le_of_eq ?_)
  rw [Nat.cast_add, add_mul, add_comm]

/-- Hop B: replacing `simROMOracle` with `idealSimOracle` across all `Q₁ + Q₂` oracle queries
moves the game by at most `(Q₁ + Q₂) / 2 ^ n`. -/
private theorem advantage_idealDBDH_dbdhReal_le (P : PairingGroupFamily) (tm : TargetMembership P)
    (setupGen : ℕ → ProbComp P.G₀.Desc) (adversary : SelectiveROMIBEAdversary) (bit : Bool)
    (n : ℕ) (Q₁ Q₂ : ℕ)
    (hQ : ∀ d ∈ (ProbComp.eval (setupGen n)).support,
      ∀ t ∈ (ProbComp.eval (adversary.target n)).support,
        ∀ u₀ v₀ : P.G₀.Carrier d,
          (adversary.choose n t.2
            (encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀))).IsQueryBounded Q₁ ∧
          ∀ (oracle : Bool × List Bool → StateT (IdealSimState P d) PMF (List Bool))
            (out₁ : ChoiceOut (List Bool)) (st₁ : IdealSimState P d),
            (out₁, st₁) ∈ (ProbOracleComp.runWith oracle
              (adversary.choose n t.2
                (encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀))) ([], false)).support →
            ∀ m z : P.GT.Carrier d,
              (adversary.guess n out₁.2
                (encProd encBits encBits
                  (P.G₀.encode d v₀, P.GT.encode d (m + z)))).IsQueryBounded Q₂) :
    Game.advantage (idealDBDHGame P tm setupGen adversary bit n)
      (P.dbdhRealGame (fun m => ProbComp.eval (setupGen m))
        (bfDBDHDistinguisher P tm adversary bit) n) ≤ ((Q₁ + Q₂ : ℕ) : ℝ≥0) / 2 ^ n := by
  rw [Game.advantage_comm]
  unfold idealDBDHGame PairingGroupFamily.dbdhRealGame Game.withSetup dbdhRealExperiment
    bfDBDHDistinguisher
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
  refine Game.advantage_bind_le_of_support _ _ _ fun d hd => ?_
  rw [PMF.bind_comm (ProbComp.eval (adversary.target n))]
  refine Game.advantage_bind_le_of_support _ _ _ fun α _ => ?_
  rw [PMF.bind_comm (ProbComp.eval (adversary.target n))]
  refine Game.advantage_bind_le_of_support _ _ _ fun β _ => ?_
  rw [PMF.bind_comm (ProbComp.eval (adversary.target n))]
  refine Game.advantage_bind_le_of_support _ _ _ fun γ _ => ?_
  refine Game.advantage_bind_le_of_support _ _ _ fun ⟨idStar, st₀⟩ ht => ?_
  obtain ⟨hQ₁, hQ₂⟩ := hQ d hd (idStar, st₀) ht (α • P.G₀.generator d) (β • P.G₀.generator d)
  have hcl := closeTo_sim_ideal_twoStage P tm adversary bit n d α β γ idStar st₀ hQ₁ hQ₂
  have hadv := Game.closeTo_iff_coe_advantage_le.mp hcl
  have hcoe : (((Q₁ + Q₂ : ℕ) : ℝ≥0∞) * (1 / 2 ^ n)) =
      ((((Q₁ + Q₂ : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (pow_ne_zero n two_ne_zero), mul_one_div]
    simp
  rw [hcoe] at hadv
  have hnorm : ((ProbComp.eval ((ProbOracleComp.runState (adversary.choose n st₀
      (encProd P.G₀.encDesc encBits (d, P.G₀.encode d (α • P.G₀.generator d))))
      (simROMOracle P n d (P.G₁.encode d (α • P.G₁.generator d))
        (P.G₁.encode d (γ • P.G₁.generator d)) idStar)).run ([], false))).bind fun x =>
      ProbComp.eval (match x with
      | (((m₀, m₁), st₁), sim₁) =>
        if tm.isElemT d m₀ && tm.isElemT d m₁ then do
          let ⟨guess, ⟨_, extractedTarget⟩⟩ ← (ProbOracleComp.runState (adversary.guess n st₁
            (encProd encBits encBits (P.G₀.encode d (β • P.G₀.generator d),
              P.GT.add (d, if bit then m₁ else m₀,
                P.GT.encode d ((α * β * γ) • P.GT.generator d)))))
            (simROMOracle P n d (P.G₁.encode d (α • P.G₁.generator d))
              (P.G₁.encode d (γ • P.G₁.generator d)) idStar)).run sim₁
          return guess && !extractedTarget
        else return false)) =
      (ProbComp.eval ((ProbOracleComp.runState (adversary.choose n st₀
        (encProd P.G₀.encDesc encBits (d, P.G₀.encode d (α • P.G₀.generator d))))
        (simROMOracle P n d (P.G₁.encode d (α • P.G₁.generator d))
          (P.G₁.encode d (γ • P.G₁.generator d)) idStar)).run ([], false))).bind fun out₁ =>
      if tm.isElemT d out₁.1.1.1 && tm.isElemT d out₁.1.1.2 then
        let ct := encProd encBits encBits
          (P.G₀.encode d (β • P.G₀.generator d),
            P.GT.add (d, if bit then out₁.1.1.2 else out₁.1.1.1,
              P.GT.encode d ((α * β * γ) • P.GT.generator d)))
        (ProbComp.eval ((ProbOracleComp.runState (adversary.guess n out₁.1.2 ct)
          (simROMOracle P n d (P.G₁.encode d (α • P.G₁.generator d))
            (P.G₁.encode d (γ • P.G₁.generator d)) idStar)).run out₁.2)).map
          fun out₂ => out₂.1 && !out₂.2.2
      else PMF.pure false := by
    congr 1 with ⟨⟨⟨m₀, m₁⟩, st₁⟩, sim₁⟩ : 1
    by_cases hv : (tm.isElemT d m₀ && tm.isElemT d m₁) = true
    · simp only [hv, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
  rw [hnorm]
  exact_mod_cast hadv

/-- Advantage between the real `bfSelectiveROMGame` and the real DBDH game of `bfDBDHDistinguisher`
is at most `(Q₁ + Q₂ + 2) / 2 ^ n`. -/
private theorem advantage_bfSelectiveROMGame_dbdhReal_le (P : PairingGroupFamily)
    (tm : TargetMembership P) (setupGen : ℕ → ProbComp P.G₀.Desc)
    (adversary : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ) (Q₁ Q₂ : ℕ)
    (hQ : ∀ d ∈ (ProbComp.eval (setupGen n)).support,
      ∀ t ∈ (ProbComp.eval (adversary.target n)).support,
        ∀ u₀ v₀ : P.G₀.Carrier d,
          (adversary.choose n t.2
            (encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀))).IsQueryBounded Q₁ ∧
          ∀ (oracle : Bool × List Bool → StateT (IdealSimState P d) PMF (List Bool))
            (out₁ : ChoiceOut (List Bool)) (st₁ : IdealSimState P d),
            (out₁, st₁) ∈ (ProbOracleComp.runWith oracle
              (adversary.choose n t.2
                (encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀))) ([], false)).support →
            ∀ m z : P.GT.Carrier d,
              (adversary.guess n out₁.2
                (encProd encBits encBits
                  (P.G₀.encode d v₀, P.GT.encode d (m + z)))).IsQueryBounded Q₂) :
    Game.advantage (bfSelectiveROMGame P tm setupGen adversary bit n)
      (P.dbdhRealGame (fun m => ProbComp.eval (setupGen m))
        (bfDBDHDistinguisher P tm adversary bit) n) ≤
      ((Q₁ + Q₂ + 2 : ℕ) : ℝ≥0) / 2 ^ n := by
  calc Game.advantage (bfSelectiveROMGame P tm setupGen adversary bit n)
        (P.dbdhRealGame (fun m => ProbComp.eval (setupGen m))
          (bfDBDHDistinguisher P tm adversary bit) n)
      ≤ Game.advantage (bfSelectiveROMGame P tm setupGen adversary bit n)
          (idealDBDHGame P tm setupGen adversary bit n) +
        Game.advantage (idealDBDHGame P tm setupGen adversary bit n)
          (P.dbdhRealGame (fun m => ProbComp.eval (setupGen m))
            (bfDBDHDistinguisher P tm adversary bit) n) := Game.advantage_triangle _ _ _
    _ ≤ (2 : ℝ≥0) / 2 ^ n + ((Q₁ + Q₂ : ℕ) : ℝ≥0) / 2 ^ n :=
        add_le_add (advantage_real_idealDBDH_le P tm setupGen adversary bit n)
          (advantage_idealDBDH_dbdhReal_le P tm setupGen adversary bit n Q₁ Q₂ hQ)
    _ = ((Q₁ + Q₂ + 2 : ℕ) : ℝ≥0) / 2 ^ n := by
        push_cast; rw [← add_div, add_comm]

/-- **Selective-ID IND-sID-CPA security of Boneh–Franklin `BasicIdent` under `DecisionBDH`**:
for any `PairingGroupFamily` `P`, polynomial-time target-group membership predicate `tm`, and
polynomially length-bounded group-parameter generator `setupGen`, `P.DecisionBDH` implies
`BFSelectiveROMSecure P tm setupGen`. -/
theorem DecisionBDH.bfSelectiveROMSecure (P : PairingGroupFamily) (tm : TargetMembership P)
    {setupGen : ℕ → ProbComp P.G₀.Desc}
    (hdesc : ∃ cd kd, ∀ n, ∀ d ∈ (ProbComp.eval (setupGen n)).support,
      (P.G₀.encDesc d).length ≤ cd * (n + 1) ^ kd)
    (hDBDH : P.DecisionBDH fun n => ProbComp.eval (setupGen n)) :
    BFSelectiveROMSecure P tm setupGen := by
  intro adversary hA
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hQ⟩ := exists_poly_query_bounds P setupGen hdesc hA
  have hstat : Negligible fun n => (((Q₁ n + Q₂ n + 2 : ℕ) : ℝ≥0) / 2 ^ n) :=
    (by fun_prop : PolynomiallyBounded fun n => Q₁ n + Q₂ n + 2).negligible_div_two_pow
  have hdbdhF := hDBDH _ (isPPT_bfDBDHDistinguisher P tm hA false)
  have hdbdhT := hDBDH _ (isPPT_bfDBDHDistinguisher P tm hA true)
  refine negligible_of_le (((hstat.add hdbdhF).add hdbdhT).add hstat) fun n => ?_
  have h1 := advantage_bfSelectiveROMGame_dbdhReal_le P tm setupGen adversary false n
    (Q₁ n) (Q₂ n) (hQ n)
  have h2 := advantage_bfSelectiveROMGame_dbdhReal_le P tm setupGen adversary true n
    (Q₁ n) (Q₂ n) (hQ n)
  let rf := P.dbdhRealGame (fun m => ProbComp.eval (setupGen m))
    (bfDBDHDistinguisher P tm adversary false) n
  let rt := P.dbdhRealGame (fun m => ProbComp.eval (setupGen m))
    (bfDBDHDistinguisher P tm adversary true) n
  let df := P.dbdhRandomGame (fun m => ProbComp.eval (setupGen m))
    (bfDBDHDistinguisher P tm adversary false) n
  let dt := P.dbdhRandomGame (fun m => ProbComp.eval (setupGen m))
    (bfDBDHDistinguisher P tm adversary true) n
  have hmid : df = dt := dbdhRandomGame_false_eq_true P tm _ adversary n
  have hstep1 : Game.advantage (bfSelectiveROMGame P tm setupGen adversary false n) df ≤
      Game.advantage (bfSelectiveROMGame P tm setupGen adversary false n) rf +
        Game.advantage rf df := Game.advantage_triangle _ _ _
  have hstep2 : Game.advantage dt (bfSelectiveROMGame P tm setupGen adversary true n) ≤
      Game.advantage rt dt +
        Game.advantage (bfSelectiveROMGame P tm setupGen adversary true n) rt := by
    rw [Game.advantage_comm rt dt,
      Game.advantage_comm (bfSelectiveROMGame P tm setupGen adversary true n) rt]
    exact Game.advantage_triangle _ _ _
  calc Game.advantage (bfSelectiveROMGame P tm setupGen adversary false n)
        (bfSelectiveROMGame P tm setupGen adversary true n)
      ≤ Game.advantage (bfSelectiveROMGame P tm setupGen adversary false n) df +
        Game.advantage dt (bfSelectiveROMGame P tm setupGen adversary true n) := by
          rw [← hmid]; exact Game.advantage_triangle _ _ _
    _ ≤ (Game.advantage (bfSelectiveROMGame P tm setupGen adversary false n) rf +
          Game.advantage rf df) +
        (Game.advantage rt dt +
          Game.advantage (bfSelectiveROMGame P tm setupGen adversary true n) rt) :=
        add_le_add hstep1 hstep2
    _ ≤ ((((Q₁ n + Q₂ n + 2 : ℕ) : ℝ≥0) / 2 ^ n) + Game.advantage rf df) +
        (Game.advantage rt dt + (((Q₁ n + Q₂ n + 2 : ℕ) : ℝ≥0) / 2 ^ n)) :=
        add_le_add (add_le_add h1 le_rfl) (add_le_add le_rfl h2)
    _ = ((((Q₁ n + Q₂ n + 2 : ℕ) : ℝ≥0) / 2 ^ n) + Game.advantage rf df +
          Game.advantage rt dt) + (((Q₁ n + Q₂ n + 2 : ℕ) : ℝ≥0) / 2 ^ n) := by
        simp only [add_assoc]

end Cslib.Crypto.BonehFranklinIBE
