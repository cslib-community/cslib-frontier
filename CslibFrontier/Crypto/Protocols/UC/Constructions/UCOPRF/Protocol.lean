/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Protocols.OPRF.DiffieHellman
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Functionality.OPRF
public import CslibFrontier.Crypto.Protocols.UC.Functionality.RandomOracle
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Hashed-DH (`2HashDH`) UC OPRF: Protocol, Random Oracle, and Candidate Simulator

This module defines the two-party Hashed-DH (`2HashDH` / `OPRF1`) oblivious pseudorandom function
protocol `oprfReal` over a `DecodablePrimeOrderGroupFamily` `F` in the local
$\mathcal{F}_{\mathrm{ro}}$-hybrid model (`Cslib.Crypto.Protocols.UC.fro`), together with a
candidate unified dummy-adversary simulator `oprfSim` covering all four static corruption sets
`C : Finset (Fin 2)`, honest-run correctness of `oprfHybridHandle` under `C = ∅`, word-level
algebraic and blinding laws, and constant-polynomial call-budget certificates.

The protocol evaluates $F'_k(x) = H_2(x, H_1(d, x)^k)$ (additively `H₂(x, k • H₁(d, x))`, following
the `2HashDH` construction of [JareckiKiayiasKrawczyk2014], locator not verified, and
[BonehShoup2023], Section 11.6.3, equation (11.21) and Protocol `OPRF1`, pp. 454–455) over sampled
group parameters `d ← gen κ`.

```text
┌────────────────────────────────────────────────────────────────────────────┐
│  Protocol oprfReal = oprfHybrid^oprfRO  (Server P₀, Client P₁; group F)    │
├────────────────────────────────────────────────────────────────────────────┤
│  Init(κ, C):   d ← gen κ; k ← ZMod (F.order d)                             │
│  RO oprfRO:    H₁(d', x) ← (ZMod (F.order d'))ˣ • g_{d'}  (always ≠ 0)     │
│                H₂(x, u)  ← {0, ..., 2^(outBits κ) - 1}                     │
│                                                                            │
│  Client P₁ (eval x)           Network (OPRFNetQ)         Server P₀ (allow) │
│    h ← H₁(d, x)                                            allowed += 1    │
│    r ← (ZMod q)ˣ                                                           │
│    a := r • h   ──readBlinded──▶  a  ──deliverToServer──▶  if used<allowed │
│                                                             ∧ authOk       │
│                                                             ∧ isElem(d,a): │
│                                                            b := k • a      │
│    if authOk    ◀──deliverToClient── b ◀──readResponse───  used += 1       │
│     ∧ isElem(d,b):                                                         │
│      u := r⁻¹ • b             (C = ∅: authOk enforces recorded wire msgs)  │
│      ready := H₂(x, u)        Server direct (serverEval x):                │
│    (poll ──▶ ready)             H₂(x, k • H₁(d, x))                        │
└────────────────────────────────────────────────────────────────────────────┘
```

## Model-specific mechanics (pull vs. textbook push)

* **Pull-only wire buffers and ticket timing:** Because
  `CslibFrontier/Crypto/Protocols/UC/Execution.lean` is pull-driven, the honest client's blinded
  message waits in `clientPending` until read by `readBlinded` and delivered by `deliverToServer`,
  and the honest server's response waits in `serverResp` until read by `readResponse` and delivered
  by `deliverToClient`. Server `0` pre-authorizes evaluations via `allow`; `oprfHybrid` consumes a
  ticket (`used := used + 1`) at `deliverToServer`, whereas `foprf` consumes a ticket at `deliver`
  (or corrupted-client `eval`).
* **Authenticated single-slot wire delivery and group validation:** Under `C = ∅`,
  `deliverToServer` accepts only the honest client's recorded `blindedMsg` (while
  `serverResp.isNone`), and `deliverToClient` accepts only the honest server's recorded
  `serverResp`, modeling an authenticated point-to-point channel. When a peer is corrupted
  (`1 ∈ C` or `0 ∈ C`), the adversary may deliver arbitrary valid group words
  (`F.isElem (d, ·) = true`); both `deliverToServer` and `deliverToClient` check `F.isElem (d, ·)`
  before applying `evalKeyWord` or `unblindWord`.
* **Identity element and zero key:** `F.isElem` accepts the identity element `F.encode d 0` on both
  wires (harmless under `foprf`: `k • 0 = 0` leaks nothing on the server side and `H₂(x, 0)`
  matches tag `0` on the client side; unlike deployed OPRF profiles that reject the identity), and
  the server key `k` is drawn uniformly from all of `ZMod (F.order d)` (including `0`, matching
  `PrimeOrderGroupFamily` / `GapCDH`). By contrast, `oprfROSample` draws `H₁(d, x)` from
  `(ZMod (F.order d))ˣ • g`, so `H₁` never outputs `0` (`unit_smul_generator_ne_zero`).
* **Blinding distribution:** For uniform `r : (ZMod (F.order d))ˣ`, `r • H₁(d, x)` has the same
  distribution as `r • g`, independent of the `H₁` scalar (`bind_uniform_blindWord_unit_smul`).

## Scope

This module defines `oprfRO`, `oprfHybrid`, `oprfReal`, and the candidate unified dummy-adversary
simulator `oprfSim`, proves honest-run correctness of `oprfHybridHandle` under `C = ∅`
(`oprfHonestRun_eval`, `oprfHonestRun_eq_serverEval`), and certifies constant-polynomial call
budgets (`oprfRO_polyBounded`, `oprfHybrid_polyBounded`, `oprfReal_polyBounded`,
`oprfSim_polyBounded`).

**UC emulation of `foprf` by `(oprfReal, oprfSim)` is not proved here for any corruption set.**
Follow-up realization proofs are tracked in #8377: exact simulation for corrupted-server cases
(`0 ∈ C`, `{0, 1}`) consumes the call budgets here in `UC.EmulatesDummyWithin`, while honest-server
cases (`C = ∅`, `{1}`) require computational reductions (Gap-CDH / one-more Diffie–Hellman) and
polynomial-time execution certificates tracked in #8377, #5293, and #6043. Handler and simulator
sub-programs (`callRO`, `extractGroupElem`, `extractDigest`, and `simQueryStatus`..`simWithCore`)
are marked `@[expose]` so those follow-up state-coupling and reduction proofs can unfold them.

## Main definitions

* `Cslib.Crypto.Protocols.UC.OPRF.UnitScalar`, `Cslib.Crypto.Protocols.UC.OPRF.blindWord`,
  `Cslib.Crypto.Protocols.UC.OPRF.unblindWord`, `Cslib.Crypto.Protocols.UC.OPRF.evalKeyWord`:
  word-level blinding, unblinding, and server exponentiation operations used by `oprfHybridHandle`
  and `oprfSim`.
* `Cslib.Crypto.Protocols.UC.OPRF.OPRFROQuery`, `Cslib.Crypto.Protocols.UC.OPRF.OPRFROValue`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfROSample`, `Cslib.Crypto.Protocols.UC.OPRF.oprfRO`: local
  random oracle for `H₁` and `H₂`.
* `Cslib.Crypto.Protocols.UC.OPRF.ClientSession`, `Cslib.Crypto.Protocols.UC.OPRF.OPRFNetQ`,
  `Cslib.Crypto.Protocols.UC.OPRF.OPRFNetR`, `Cslib.Crypto.Protocols.UC.OPRF.OPRFProtoState`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfHybridHandle`, `Cslib.Crypto.Protocols.UC.OPRF.oprfHybrid`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfReal`: `fro`-hybrid and composed real protocols (with exposed
  handler helpers `callRO`, `extractGroupElem`, `extractDigest`).
* `Cslib.Crypto.Protocols.UC.OPRF.fixedOPRFRO`, `Cslib.Crypto.Protocols.UC.OPRF.oprfHonestRun`:
  deterministic-oracle answerer and full honest-run sequence of `oprfHybridHandle`.
* `Cslib.Crypto.Protocols.UC.OPRF.OPRFSimCore`, `Cslib.Crypto.Protocols.UC.OPRF.OPRFSimState`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfSimHandle`, `Cslib.Crypto.Protocols.UC.OPRF.oprfSim`:
  candidate unified dummy-adversary simulator for all `C : Finset (Fin 2)` (with exposed step
  helpers `simQueryStatus`, `simInitCore`, `simSyncBlinded`, `simEnsureH1`, `simSampleH2`,
  `simHandleRO`, `simHandleNet`, `simWithCore`).

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.oprfHonestRun_eval`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfHonestRun_eq_serverEval`: honest-run correctness of
  `oprfHybridHandle` under `C = ∅` and exact agreement with `serverEval`.
* `Cslib.Crypto.Protocols.UC.OPRF.oprfRO_polyBounded`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfReal_polyBounded`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfSim_polyBounded`: constant-polynomial call budgets.

Supporting algebraic and blinding lemmas (`unblindWord_evalKeyWord_blindWord`,
`bind_uniform_blindWord`, `bind_uniform_blindWord_unit_smul`) express word-level cancellation and
the `r • g` blinding distribution law used in `oprfHonestRun_eval` and follow-up proofs (#8377).

## References

* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014] (locator not verified): `2HashDH`
  OPRF protocol.
* [S. Jarecki, A. Kiayias, H. Krawczyk, J. Xu, *Highly-Efficient and Composable Password-Protected
  Secret Sharing (Or: How to Protect Your Bitcoin Wallet Online)*][JareckiKiayiasKrawczykXu2016]
  (locator not verified): ticketed UC OPRF framework.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.6.3, equation (11.21) and Protocol `OPRF1`, pp. 454–455.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC hybrid protocols and simulators.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Polynomial Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-! ### Group-word helpers and exact blinding laws -/

/-- Non-dependent pair storing a unit scalar `r : (ZMod q)ˣ` and its inverse `r⁻¹` in `ℕ`. -/
structure UnitScalar : Type where
  /-- Canonical representative of `r`. -/
  fwd : ℕ
  /-- Canonical representative of `r⁻¹`. -/
  inv : ℕ
  deriving DecidableEq, Repr

/-- Convert `r : (ZMod q)ˣ` into its `UnitScalar` pair. -/
@[expose] def UnitScalar.ofUnit {q : ℕ} (r : (ZMod q)ˣ) : UnitScalar :=
  { fwd := r.val.val, inv := (r⁻¹ : (ZMod q)ˣ).val.val }

/-- Blind an encoded group element `h` by `sc : UnitScalar` (`F.smul (d, sc.fwd, h)`). -/
@[expose] def blindWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sc : UnitScalar) (h : List Bool) : List Bool :=
  F.smul (d, sc.fwd, h)

/-- Unblind an encoded group element `b` by `sc : UnitScalar` (`F.smul (d, sc.inv, b)`). -/
@[expose] def unblindWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sc : UnitScalar) (b : List Bool) : List Bool :=
  F.smul (d, sc.inv, b)

/-- Server exponentiation of an encoded group element `a` by scalar `k : ℕ`. -/
@[expose] def evalKeyWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (k : ℕ) (a : List Bool) : List Bool :=
  F.smul (d, k, a)

/-- `blindWord` with `UnitScalar.ofUnit r` multiplies an encoded group element by `r`. -/
@[simp] theorem blindWord_ofUnit_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (r : (ZMod (F.order d))ˣ) (h : F.Carrier d) :
    blindWord F d (UnitScalar.ofUnit r) (F.encode d h) = F.encode d (r • h) := by
  dsimp only [blindWord, UnitScalar.ofUnit]
  rw [F.smul_encode, ZMod.natCast_zmod_val, Units.smul_def]

/-- `unblindWord` with `UnitScalar.ofUnit r` multiplies an encoded group element by `r⁻¹`. -/
@[simp] theorem unblindWord_ofUnit_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (r : (ZMod (F.order d))ˣ) (b : F.Carrier d) :
    unblindWord F d (UnitScalar.ofUnit r) (F.encode d b) = F.encode d (r⁻¹ • b) := by
  dsimp only [unblindWord, UnitScalar.ofUnit]
  rw [F.smul_encode, ZMod.natCast_zmod_val, Units.smul_def]

/-- `evalKeyWord` multiplies an encoded group element by `(k : ZMod (F.order d))`. -/
@[simp] theorem evalKeyWord_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (k : ℕ) (a : F.Carrier d) :
    evalKeyWord F d k (F.encode d a) = F.encode d ((k : ZMod (F.order d)) • a) :=
  F.smul_encode d k a

/-- Word-level cancellation of `OPRF1`: unblinding `k • (r • h)` recovers `k • h`. -/
theorem unblindWord_evalKeyWord_blindWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (k : ℕ) (r : (ZMod (F.order d))ˣ) (h : F.Carrier d) :
    unblindWord F d (UnitScalar.ofUnit r)
        (evalKeyWord F d k (blindWord F d (UnitScalar.ofUnit r) (F.encode d h))) =
      evalKeyWord F d k (F.encode d h) := by
  rw [blindWord_ofUnit_encode, evalKeyWord_encode, unblindWord_ofUnit_encode, evalKeyWord_encode,
    Units.smul_def r h, smul_comm (k : ZMod (F.order d)) (r : ZMod (F.order d)) h,
    ← Units.smul_def r ((k : ZMod (F.order d)) • h), inv_smul_smul]

/-- Multiplying the generator of a prime-order group by any unit yields a nonzero element. -/
theorem unit_smul_generator_ne_zero (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (u : (ZMod (F.order d))ˣ) : u • F.generator d ≠ 0 := by
  intro h0
  have h1 : F.generator d = 0 := by
    calc F.generator d = u⁻¹ • (u • F.generator d) := (inv_smul_smul u _).symm
      _ = 0 := by rw [h0, smul_zero]
  exact F.generator_ne_zero d h1

/-- Exact `OPRF1` blinding law on encoded group elements, reusing
`Cslib.Crypto.Protocols.OPRF.uniformOfFintype_bind_units_smul_of_ne_zero`. -/
theorem bind_uniform_blindWord {α : Type*} (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {h : F.Carrier d} (hh : h ≠ 0) (f : List Bool → PMF α) :
    ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun r =>
        f (blindWord F d (UnitScalar.ofUnit r) (F.encode d h))) =
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun r =>
        f (F.encode d (r • F.generator d)) := by
  simpa only [blindWord_ofUnit_encode] using
    Cslib.Crypto.Protocols.OPRF.uniformOfFintype_bind_units_smul_of_ne_zero
      (F.smul_generator_surjective d) hh (fun x => f (F.encode d x))

/-- Blinding any `oprfRO` `H₁` output `u • g` has the same distribution as `r • g` for uniform
`r : (ZMod (F.order d))ˣ`, independent of `u`. -/
theorem bind_uniform_blindWord_unit_smul {α : Type*} (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (u : (ZMod (F.order d))ˣ) (f : List Bool → PMF α) :
    ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun r =>
        f (blindWord F d (UnitScalar.ofUnit r) (F.encode d (u • F.generator d)))) =
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun r =>
        f (F.encode d (r • F.generator d)) :=
  bind_uniform_blindWord F d (unit_smul_generator_ne_zero F d u) f

/-! ### Local random oracle `oprfRO` -/

/-- Domain-separated queries to `oprfRO`: `H₁` (`hashGroup`) and `H₂` (`hashOut`). -/
inductive OPRFROQuery (F : DecodablePrimeOrderGroupFamily) : Type
  /-- Hash `input` to `u • g` for uniform `u : (ZMod (F.order desc))ˣ` (always nonzero). -/
  | hashGroup (desc : F.Desc) (input : List Bool)
  /-- Hash `(input, elem)` to a uniform `outBits κ`-bit digest. -/
  | hashOut (input : List Bool) (elem : List Bool)

/-- Replies of `oprfRO`. -/
inductive OPRFROValue : Type
  /-- Encoded nonzero element of `F.Carrier d` returned by `H₁`. -/
  | groupElem (word : List Bool)
  /-- `outBits κ`-bit digest returned by `H₂`. -/
  | digest (val : ℕ)
  deriving DecidableEq, Repr

instance (F : DecodablePrimeOrderGroupFamily) : BEq (OPRFROQuery F) where
  beq
    | .hashGroup d₁ x₁, .hashGroup d₂ x₂ => F.encDesc d₁ == F.encDesc d₂ && x₁ == x₂
    | .hashOut x₁ w₁, .hashOut x₂ w₂ => x₁ == x₂ && w₁ == w₂
    | _, _ => false

instance (F : DecodablePrimeOrderGroupFamily) : LawfulBEq (OPRFROQuery F) where
  eq_of_beq {a b} h := by
    cases a <;> cases b
    · change (F.encDesc _ == F.encDesc _ && _ == _) = true at h
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
      rw [F.encDesc.injective h.1, h.2]
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
    · change (_ == _ && _ == _) = true at h
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
      rw [h.1, h.2]
  rfl {a} := by
    cases a
    · change (F.encDesc _ == F.encDesc _ && _ == _) = true; simp
    · change (_ == _ && _ == _) = true; simp

/-- Fresh-answer sampler for `oprfRO`. -/
@[expose] noncomputable def oprfROSample (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) : OPRFROQuery F → ProbComp OPRFROValue
  | .hashGroup d _ => do
    let u ← ProbComp.uniform (ZMod (F.order d))ˣ
    return .groupElem (F.encode d (u • F.generator d))
  | .hashOut _ _ => do
    let y ← dyadicSample outBits κ
    return .digest y

/-- Local random oracle $\mathcal{F}_{\mathrm{ro}}$ instantiating `UC.fro 2`. -/
noncomputable abbrev oprfRO (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) :
    IdealFunctionality 2 (OPRFROQuery F) OPRFROValue (OPRFROQuery F) OPRFROValue :=
  fro 2 (oprfROSample F outBits)

/-- `oprfRO F outBits` has polynomial call budget `1`. -/
theorem oprfRO_polyBounded (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) :
    (oprfRO F outBits).toProtocol.PolyBounded 1 := by
  have hb : ∀ κ q, (oprfROSample F outBits κ q).IsQueryBounded 1 := by
    intro κ q; cases q with
    | hashGroup d _ =>
      exact ((ProbComp.isQueryBounded_uniform (ZMod (F.order d))ˣ).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    | hashOut _ _ =>
      exact ((dyadicSample_isQueryBounded outBits κ).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  simpa only [Polynomial.C_1] using fro_polyBounded 2 hb

/-- Extract the encoded group word from an `oprfRO` reply to `hashGroup`. -/
@[expose] def extractGroupElem : Option OPRFROValue → List Bool
  | some (.groupElem w) => w
  | _ => []

/-- Extract the digest from an `oprfRO` reply to `hashOut`. -/
@[expose] def extractDigest : Option OPRFROValue → ℕ
  | some (.digest y) => y
  | _ => 0

/-! ### Hashed-DH OPRF hybrid and composed real protocols -/

/-- Active honest-client session stored in `OPRFProtoState`. -/
structure ClientSession : Type where
  /-- Client input `x`. -/
  input : List Bool
  /-- Blinding unit and its inverse. -/
  blind : UnitScalar
  /-- Blinding message `a = r • H₁(d, x)` exposed on the network. -/
  blindedMsg : List Bool
  deriving DecidableEq, Repr

/-- Own network queries of `oprfHybrid`. -/
inductive OPRFNetQ : Type
  /-- Read the sampled group description `d`. -/
  | readParams
  /-- Read the honest client's pending blinded element `a`. -/
  | readBlinded
  /-- Deliver a blinded element `a` to honest server `0`. -/
  | deliverToServer (a : List Bool)
  /-- Read the honest server's outgoing response `b`. -/
  | readResponse
  /-- Deliver a server response `b` to honest client `1`. -/
  | deliverToClient (b : List Bool)
  deriving DecidableEq, Repr

/-- Own network replies of `oprfHybrid`. -/
inductive OPRFNetR (Desc : Type) : Type
  /-- Public group description `d`. -/
  | params (d : Desc)
  /-- Optional wire message. -/
  | msg (w : Option (List Bool))
  /-- Delivery acknowledgment. -/
  | ack
  deriving DecidableEq, Repr

/-- Full network queries of `oprfReal`. -/
abbrev OPRFRealNetQ (F : DecodablePrimeOrderGroupFamily) : Type :=
  OPRFNetQ ⊕ RoutedNetQ 2 (OPRFROQuery F) (OPRFROQuery F)

/-- Full network replies of `oprfReal`. -/
abbrev OPRFRealNetR (F : DecodablePrimeOrderGroupFamily) : Type :=
  OPRFNetR F.Desc ⊕ RoutedNetR OPRFROValue OPRFROValue

/-- Local state of `oprfHybrid F gen`. -/
structure OPRFProtoState (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- Public group description sampled at initialization. -/
  desc : F.Desc
  /-- Server `0`'s secret key exponent in `{0, …, F.order desc - 1}` (including `0`). -/
  key : ℕ
  /-- Number of evaluations authorized by server `0`. -/
  allowed : ℕ := 0
  /-- Number of blinded requests answered by server `0`. -/
  used : ℕ := 0
  /-- Outgoing server response `b = k • a`, if present. -/
  serverResp : Option (List Bool) := none
  /-- Active honest-client session awaiting response delivery. -/
  clientPending : Option ClientSession := none
  /-- Most recent honest-client digest ready for `poll`. -/
  clientReady : Option ℕ := none

/-- Query `oprfRO` as party `i` inside `oprfHybrid`. -/
@[expose] def callRO {F : DecodablePrimeOrderGroupFamily} (i : Fin 2) (q : OPRFROQuery F) :
    ProbOracleComp (partySpec 2 (OPRFROQuery F) OPRFROValue) (Option OPRFROValue) :=
  ProbOracleComp.query (spec := partySpec 2 (OPRFROQuery F) OPRFROValue) (i, q)

/-- Explicit transition handler of `oprfHybrid F gen` on `OPRFProtoState F`. -/
@[expose] noncomputable def oprfHybridHandle (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (q : (Fin 2 × OPRFInput) ⊕ OPRFNetQ) (s : OPRFProtoState F) :
    ProbOracleComp (partySpec 2 (OPRFROQuery F) OPRFROValue)
      (protocolSpec 2 OPRFInput (OPRFOutput F.Desc) OPRFNetQ (OPRFNetR F.Desc) q ×
        OPRFProtoState F) :=
  match q with
  | .inl (i, x) =>
    if i = 0 then
      if (0 : Fin 2) ∈ C then pure (none, s)
      else match x with
        | .params => pure (some (.params s.desc), s)
        | .allow => pure (none, { s with allowed := s.allowed + 1 })
        | .serverEval inp => do
          let hOpt ← callRO 0 (.hashGroup s.desc inp)
          let u := evalKeyWord F s.desc s.key (extractGroupElem hOpt)
          let yOpt ← callRO 0 (.hashOut inp u)
          return (some (.value (extractDigest yOpt)), s)
        | .eval _ | .poll => pure (none, s)
    else
      if (1 : Fin 2) ∈ C then pure (none, s)
      else match x with
        | .params => pure (some (.params s.desc), s)
        | .eval inp => match s.clientPending with
          | none => do
            let hOpt ← callRO 1 (.hashGroup s.desc inp)
            let r ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order s.desc))ˣ)
            let sc := UnitScalar.ofUnit r
            let a := blindWord F s.desc sc (extractGroupElem hOpt)
            return (none, { s with
              clientPending := some { input := inp, blind := sc, blindedMsg := a }
              clientReady := none })
          | some _ => pure (none, s)
        | .poll => pure (s.clientReady.map .value, s)
        | .serverEval _ | .allow => pure (none, s)
  | .inr netQ => match netQ with
    | .readParams => pure (.params s.desc, s)
    | .readBlinded => pure (.msg (s.clientPending.map (·.blindedMsg)), s)
    | .readResponse => pure (.msg s.serverResp, s)
    | .deliverToServer a =>
      let authOk : Bool :=
        if (1 : Fin 2) ∈ C then true
        else s.serverResp.isNone && (s.clientPending.map (·.blindedMsg) == some a)
      if (0 : Fin 2) ∉ C ∧ s.used < s.allowed ∧ authOk = true ∧ F.isElem (s.desc, a) = true then
        pure (.ack, { s with
          serverResp := some (evalKeyWord F s.desc s.key a), used := s.used + 1 })
      else pure (.ack, s)
    | .deliverToClient b => match s.clientPending with
      | some sess =>
        let authOk : Bool := if (0 : Fin 2) ∈ C then true else s.serverResp == some b
        if (1 : Fin 2) ∉ C ∧ authOk = true ∧ F.isElem (s.desc, b) = true then do
          let yOpt ← callRO 1 (.hashOut sess.input (unblindWord F s.desc sess.blind b))
          let resp' := if (0 : Fin 2) ∈ C then s.serverResp else none
          return (.ack, { s with
            serverResp := resp', clientPending := none, clientReady := some (extractDigest yOpt) })
        else pure (.ack, s)
      | none => pure (.ack, s)

/-- Two-party Hashed-DH (`2HashDH`) OPRF hybrid protocol in the `fro`-hybrid model. -/
@[expose] noncomputable def oprfHybrid (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) :
    HybridProtocol 2 OPRFInput (OPRFOutput F.Desc) OPRFNetQ (OPRFNetR F.Desc)
      (OPRFROQuery F) OPRFROValue := fun κ C => {
  State := OPRFProtoState F
  init := do
    let d ← gen κ
    let k ← ProbComp.uniform (ZMod (F.order d))
    return { desc := d, key := k.val }
  handle q s := oprfHybridHandle F C q s }

/-- Composed real-world Hashed-DH OPRF protocol `oprfHybrid^oprfRO`. -/
@[expose] noncomputable def oprfReal (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) :
    Protocol 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) :=
  compose (oprfHybrid F gen) (oprfRO F outBits).toProtocol

/-! ### Honest-run correctness of `oprfHybridHandle` -/

/-- Stateless random-oracle answerer for `oprfHybridHandle` induced by functions `H₁` and `H₂`. -/
@[expose] noncomputable def fixedOPRFRO (F : DecodablePrimeOrderGroupFamily)
    (H₁ : (d : F.Desc) → List Bool → F.Carrier d) (H₂ : List Bool → List Bool → ℕ) :
    (q : Fin 2 × OPRFROQuery F) → Unit → PMF (Option OPRFROValue × Unit) :=
  fun (_, q) _ =>
    PMF.pure (some (match q with
      | .hashGroup d x => .groupElem (F.encode d (H₁ d x))
      | .hashOut x w => .digest (H₂ x w)), ())

/-- Honest-run sequence of `oprfHybridHandle` under `C = ∅`: server `allow`, client `eval x`,
`readBlinded`, `deliverToServer`, `readResponse`, `deliverToClient`, and client `poll`. -/
@[expose] noncomputable def oprfHonestRun (F : DecodablePrimeOrderGroupFamily)
    (x : List Bool) (s : OPRFProtoState F) :
    ProbOracleComp (partySpec 2 (OPRFROQuery F) OPRFROValue)
      (Option (OPRFOutput F.Desc) × OPRFProtoState F) := do
  let (_, s₁) ← oprfHybridHandle F ∅ (.inl (0, .allow)) s
  let (_, s₂) ← oprfHybridHandle F ∅ (.inl (1, .eval x)) s₁
  let (rB, s₃) ← oprfHybridHandle F ∅ (.inr .readBlinded) s₂
  match (rB : OPRFNetR F.Desc) with
  | OPRFNetR.msg (some a) =>
    let (_, s₄) ← oprfHybridHandle F ∅ (.inr (.deliverToServer a)) s₃
    let (rR, s₅) ← oprfHybridHandle F ∅ (.inr .readResponse) s₄
    match (rR : OPRFNetR F.Desc) with
    | OPRFNetR.msg (some b) =>
      let (_, s₆) ← oprfHybridHandle F ∅ (.inr (.deliverToClient b)) s₅
      oprfHybridHandle F ∅ (.inl (1, .poll)) s₆
    | _ => pure (none, s₅)
  | _ => pure (none, s₃)

/-- Honest-run correctness of `oprfHybridHandle` under `C = ∅`: against any deterministic oracle
`(H₁, H₂)`, running `allow`, `eval x`, `readBlinded`, `deliverToServer`, `readResponse`,
`deliverToClient`, and `poll` from an idle honest state with `s.used ≤ s.allowed` returns
`some (.value (H₂ x (evalKeyWord F s.desc s.key (F.encode s.desc (H₁ s.desc x)))))` with
probability `1`, regardless of the client's blinding scalar. -/
theorem oprfHonestRun_eval (F : DecodablePrimeOrderGroupFamily)
    (H₁ : (d : F.Desc) → List Bool → F.Carrier d) (H₂ : List Bool → List Bool → ℕ)
    (x : List Bool) (s : OPRFProtoState F)
    (hp : s.clientPending = none) (hr : s.serverResp = none) (hu : s.used ≤ s.allowed) :
    (ProbOracleComp.runWith (fixedOPRFRO F H₁ H₂) (oprfHonestRun F x s) ()).map
        (fun ((out, _), _) => out) =
      PMF.pure (some (.value
        (H₂ x (evalKeyWord F s.desc s.key (F.encode s.desc (H₁ s.desc x)))))) := by
  let s₁ : OPRFProtoState F := { s with allowed := s.allowed + 1 }
  have hallow : oprfHybridHandle F ∅ (.inl (0, .allow)) s = pure (none, s₁) := by
    simp [oprfHybridHandle, s₁]
  have heval : ProbOracleComp.runWith (fixedOPRFRO F H₁ H₂)
      (oprfHybridHandle F ∅ (.inl (1, .eval x)) s₁) () =
      (ProbComp.eval (ProbComp.uniform (ZMod (F.order s.desc))ˣ)).bind fun r =>
        PMF.pure ((none, { s₁ with
          clientPending := some {
            input := x
            blind := UnitScalar.ofUnit r
            blindedMsg :=
              blindWord F s.desc (UnitScalar.ofUnit r) (F.encode s.desc (H₁ s.desc x))
          }
          clientReady := none }), ()) := by
    simp only [oprfHybridHandle, s₁, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
      Finset.notMem_empty, hp, callRO, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, fixedOPRFRO, PMF.pure_bind, extractGroupElem,
      ProbOracleComp.runWith_sample, PMF.bind_map, ProbOracleComp.runWith_pure]
    rfl
  unfold oprfHonestRun
  rw [hallow]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind, heval,
    PMF.bind_bind, PMF.map_bind]
  refine (congrArg (PMF.bind _) (funext fun r => ?_)).trans (PMF.bind_const _ _)
  have ha : F.isElem (s.desc,
      blindWord F s.desc (UnitScalar.ofUnit r) (F.encode s.desc (H₁ s.desc x))) = true := by
    rw [blindWord_ofUnit_encode, F.isElem_encode]
  have hb : F.isElem (s.desc,
      evalKeyWord F s.desc s.key
        (blindWord F s.desc (UnitScalar.ofUnit r) (F.encode s.desc (H₁ s.desc x)))) = true := by
    rw [blindWord_ofUnit_encode, evalKeyWord_encode, F.isElem_encode]
  have hunb : unblindWord F s.desc (UnitScalar.ofUnit r)
      (evalKeyWord F s.desc s.key
        (blindWord F s.desc (UnitScalar.ofUnit r) (F.encode s.desc (H₁ s.desc x)))) =
      evalKeyWord F s.desc s.key (F.encode s.desc (H₁ s.desc x)) :=
    unblindWord_evalKeyWord_blindWord F s.desc s.key r (H₁ s.desc x)
  have hlt : s.used < s.allowed + 1 := Nat.lt_succ_of_le hu
  simp [oprfHybridHandle, s₁, hr, hlt, ha, hb, callRO, fixedOPRFRO, hunb, extractDigest,
    -blindWord_ofUnit_encode, -evalKeyWord_encode, -unblindWord_ofUnit_encode]

/-- Honest-run agreement with `serverEval`: under `C = ∅`, an honest oblivious evaluation of `x`
returns the exact same output distribution as direct server evaluation `serverEval x`. -/
theorem oprfHonestRun_eq_serverEval (F : DecodablePrimeOrderGroupFamily)
    (H₁ : (d : F.Desc) → List Bool → F.Carrier d) (H₂ : List Bool → List Bool → ℕ)
    (x : List Bool) (s : OPRFProtoState F)
    (hp : s.clientPending = none) (hr : s.serverResp = none) (hu : s.used ≤ s.allowed) :
    (ProbOracleComp.runWith (fixedOPRFRO F H₁ H₂) (oprfHonestRun F x s) ()).map
        (fun ((out, _), _) => out) =
      (ProbOracleComp.runWith (fixedOPRFRO F H₁ H₂)
        (oprfHybridHandle F ∅ (.inl (0, .serverEval x)) s) ()).map
        (fun ((out, _), _) => out) := by
  rw [oprfHonestRun_eval F H₁ H₂ x s hp hr hu]
  simp [oprfHybridHandle, callRO, fixedOPRFRO, extractGroupElem, extractDigest]

/-! ### Protocol call budgets -/

/-- `oprfHybrid F gen` has polynomial call budget `pGen + 2` when `gen` has budget `pGen`. -/
theorem oprfHybrid_polyBounded (F : DecodablePrimeOrderGroupFamily)
    {gen : ℕ → ProbComp F.Desc} {pGen : Polynomial ℕ}
    (hgen : ∀ κ, (gen κ).IsQueryBounded (pGen.eval κ)) :
    (oprfHybrid F gen).PolyBounded (pGen + Polynomial.C 2) := fun κ C => by
  rw [Polynomial.eval_add, Polynomial.eval_C]
  refine ⟨((hgen κ).bind fun d => (ProbComp.isQueryBounded_uniform (ZMod (F.order d))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega), fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | netQ
  · by_cases hi : i = 0
    · by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [oprfHybrid, StateT.run, oprfHybridHandle, hi, h0, ↓reduceIte]
        exact OracleComp.IsCostBounded.pure _ _
      · cases x with
        | serverEval inp =>
          simp only [oprfHybrid, StateT.run, oprfHybridHandle, hi, h0, ↓reduceIte, callRO]
          exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
            (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by omega)
        | params | allow | eval _ | poll =>
          simp only [oprfHybrid, StateT.run, oprfHybridHandle, hi, h0, ↓reduceIte]
          exact OracleComp.IsCostBounded.pure _ _
    · by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [oprfHybrid, StateT.run, oprfHybridHandle, hi, h1, ↓reduceIte]
        exact OracleComp.IsCostBounded.pure _ _
      · cases x with
        | eval inp =>
          simp only [oprfHybrid, StateT.run, oprfHybridHandle, hi, h1, ↓reduceIte, callRO]
          cases s.clientPending with
          | none =>
            exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
              (Machine.isQueryBounded_sample
                (ProbComp.isQueryBounded_uniform (ZMod (F.order s.desc))ˣ)).bind fun _ =>
                OracleComp.IsCostBounded.pure _ 0).mono (by omega)
          | some _ => exact OracleComp.IsCostBounded.pure _ _
        | params | poll | serverEval _ | allow =>
          simp only [oprfHybrid, StateT.run, oprfHybridHandle, hi, h1, ↓reduceIte]
          exact OracleComp.IsCostBounded.pure _ _
  · cases netQ with
    | readParams | readBlinded | readResponse => exact OracleComp.IsCostBounded.pure _ _
    | deliverToServer a =>
      dsimp only [oprfHybrid, StateT.run, oprfHybridHandle]
      split_ifs <;> exact OracleComp.IsCostBounded.pure _ _
    | deliverToClient b =>
      dsimp only [oprfHybrid, StateT.run, oprfHybridHandle]
      cases s.clientPending with
      | none => exact OracleComp.IsCostBounded.pure _ _
      | some sess =>
        dsimp only [callRO]; split_ifs
        all_goals first
          | exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by omega)
          | exact OracleComp.IsCostBounded.pure _ _

/-- `oprfReal F gen outBits` has polynomial call budget whenever `gen` does. -/
theorem oprfReal_polyBounded (F : DecodablePrimeOrderGroupFamily)
    {gen : ℕ → ProbComp F.Desc} {pGen : Polynomial ℕ} (outBits : ℕ → ℕ)
    (hgen : ∀ κ, (gen κ).IsQueryBounded (pGen.eval κ)) :
    (oprfReal F gen outBits).PolyBounded ((pGen + Polynomial.C 2 + 1) * (1 + 1) + 1) :=
  compose_polyBounded (oprfHybrid_polyBounded F hgen) (oprfRO_polyBounded F outBits)

/-! ### Candidate unified dummy-adversary simulator `oprfSim` -/

/-- State of `oprfSim` after learning `desc` from `foprf`. -/
structure OPRFSimCore (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- Public group description learned from `foprf.status`. -/
  desc : F.Desc
  /-- Simulated server key exponent (used when `0 ∉ C`). -/
  key : ℕ
  /-- Trapdoor cache for `H₁(desc, x)`. -/
  h1Trapdoor : List (List Bool × UnitScalar) := []
  /-- Lazy cache for `H₁(d', x)` on group descriptions `d' ≠ desc`. -/
  h1Other : List (OPRFROQuery F × List Bool) := []
  /-- Local cache for `H₂(x, u)`. -/
  h2Cache : List ((List Bool × List Bool) × ℕ) := []
  /-- Simulated blinding scalar and message `(r_sim, r_sim • g)` for a pending honest client. -/
  simBlinded : Option (UnitScalar × List Bool) := none
  /-- Simulated honest server outgoing response `b_sim`. -/
  simResp : Option (List Bool) := none
  /-- Number of blinded requests answered by the simulated honest server. -/
  serverUsed : ℕ := 0

/-- Full state of `oprfSim`. -/
structure OPRFSimState (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Initialized simulator core once `foprf.status` has been queried. -/
  core : Option (OPRFSimCore F) := none

/-- Routed network query type of `foprf` seen by `oprfSim`. -/
abbrev OPRFIdealNetQ : Type := RoutedNetQ 2 OPRFInput OPRFBackQ

/-- Routed network reply type of `foprf` seen by `oprfSim`. -/
abbrev OPRFIdealNetR (F : DecodablePrimeOrderGroupFamily) : Type :=
  RoutedNetR (OPRFOutput F.Desc) (OPRFBackR F.Desc)

/-- Programs inside `oprfSim` querying `foprf`'s routed network port. -/
abbrev SimProg (F : DecodablePrimeOrderGroupFamily) (α : Type) : Type :=
  ProbOracleComp (netSpec OPRFIdealNetQ (OPRFIdealNetR F)) α

/-- Query `foprf.status`. -/
@[expose] def simQueryStatus (F : DecodablePrimeOrderGroupFamily) :
    SimProg F (Option (OPRFStatus F.Desc)) := do
  match ← queryNet (NetQ := OPRFIdealNetQ) (NetR := OPRFIdealNetR F) (.inr .status) with
  | .inr (.status st) => return some st
  | _ => return none

/-- Ensure `OPRFSimCore` is initialized from `st.param`. -/
@[expose] noncomputable def simInitCore (F : DecodablePrimeOrderGroupFamily)
    (st : OPRFStatus F.Desc) (s : OPRFSimState F) : SimProg F (OPRFSimCore F) :=
  match s.core with
  | some c => pure c
  | none => do
    let k ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order st.param)))
    return { desc := st.param, key := k.val }

/-- Synchronize `simBlinded` with `st.pending` for an honest client (`1 ∉ C`). -/
@[expose] noncomputable def simSyncBlinded (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (st : OPRFStatus F.Desc) (c : OPRFSimCore F) :
    SimProg F (OPRFSimCore F) :=
  if (1 : Fin 2) ∈ C then pure c
  else if st.pending then
    match c.simBlinded with
    | some _ => pure c
    | none => do
      let r ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order c.desc))ˣ)
      return { c with
        simBlinded := some (UnitScalar.ofUnit r, F.encode c.desc (r • F.generator c.desc)) }
  else pure { c with simBlinded := none }

/-- Look up or lazily sample the trapdoor `UnitScalar` for `H₁(c.desc, x)`. -/
@[expose] noncomputable def simEnsureH1 (F : DecodablePrimeOrderGroupFamily)
    (x : List Bool) (c : OPRFSimCore F) : SimProg F (UnitScalar × OPRFSimCore F) :=
  match c.h1Trapdoor.lookup x with
  | some sc => pure (sc, c)
  | none => do
    let t ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order c.desc))ˣ)
    let sc := UnitScalar.ofUnit t
    return (sc, { c with h1Trapdoor := (x, sc) :: c.h1Trapdoor })

/-- Sample a fresh `outBits κ`-bit digest and cache it under `(x, u)`. -/
@[expose] noncomputable def simSampleH2 (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (x u : List Bool) (c : OPRFSimCore F) :
    SimProg F (OPRFROValue × OPRFSimCore F) := do
  let y ← ProbOracleComp.sample (dyadicSample outBits κ)
  return (.digest y, { c with h2Cache := ((x, u), y) :: c.h2Cache })

/-- Simulate one `oprfRO` query inside `oprfSim`. In the `0 ∈ C ∧ 1 ∉ C` branch, the fallback
`simSampleH2` after `offlineEval` is unreachable against `foprf` (which always returns
`.evalResult (some y)` when `0 ∈ C`). In the `0 ∉ C ∧ 1 ∈ C` branch, the fallback `simSampleH2`
when `.inl (1, .eval x)` returns `none` is reachable on ticket exhaustion and marks the one-more
Diffie–Hellman bad event. -/
@[expose] noncomputable def simHandleRO (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (q : OPRFROQuery F) (c : OPRFSimCore F) :
    SimProg F (OPRFROValue × OPRFSimCore F) :=
  match q with
  | .hashGroup d x =>
    if F.encDesc d == F.encDesc c.desc then do
      let (sc, c₁) ← simEnsureH1 F x c
      return (.groupElem (blindWord F c.desc sc (F.encode c.desc (F.generator c.desc))), c₁)
    else
      let key := OPRFROQuery.hashGroup d x
      match c.h1Other.lookup key with
      | some w => pure (.groupElem w, c)
      | none => do
        let u ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order d))ˣ)
        let w := F.encode d (u • F.generator d)
        return (.groupElem w, { c with h1Other := (key, w) :: c.h1Other })
  | .hashOut x u =>
    match c.h2Cache.lookup (x, u) with
    | some y => pure (.digest y, c)
    | none =>
      if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        if F.isElem (c.desc, u) then do
          let (sc, c₁) ← simEnsureH1 F x c
          match ← queryNet (NetQ := OPRFIdealNetQ) (NetR := OPRFIdealNetR F)
              (.inr (.offlineEval (unblindWord F c.desc sc u) x)) with
          | .inr (.evalResult (some y)) =>
            return (.digest y, { c₁ with h2Cache := ((x, u), y) :: c₁.h2Cache })
          | _ => simSampleH2 F outBits κ x u c₁
        else simSampleH2 F outBits κ x u c
      else if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C then do
        let (sc, c₁) ← simEnsureH1 F x c
        let h := blindWord F c.desc sc (F.encode c.desc (F.generator c.desc))
        if u == evalKeyWord F c.desc c.key h then
          match ← queryNet (NetQ := OPRFIdealNetQ) (NetR := OPRFIdealNetR F)
              (.inl (1, .eval x)) with
          | .inl (some (.value y)) =>
            return (.digest y, { c₁ with h2Cache := ((x, u), y) :: c₁.h2Cache })
          | _ => simSampleH2 F outBits κ x u c₁
        else simSampleH2 F outBits κ x u c₁
      else simSampleH2 F outBits κ x u c

/-- Simulate one `oprfHybrid` network query against `foprf`. -/
@[expose] noncomputable def simHandleNet (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (st : OPRFStatus F.Desc) (netQ : OPRFNetQ) (c : OPRFSimCore F) :
    SimProg F (OPRFNetR F.Desc × OPRFSimCore F) :=
  match netQ with
  | .readParams => pure (.params c.desc, c)
  | .readBlinded => pure (.msg (c.simBlinded.map Prod.snd), c)
  | .readResponse => pure (.msg c.simResp, c)
  | .deliverToServer a =>
    let authOk : Bool :=
      if (1 : Fin 2) ∈ C then true
      else c.simResp.isNone && (c.simBlinded.map Prod.snd == some a)
    if (0 : Fin 2) ∉ C ∧ c.serverUsed < st.allowed ∧ authOk = true ∧
        F.isElem (c.desc, a) = true then
      pure (.ack, { c with
        simResp := some (evalKeyWord F c.desc c.key a), serverUsed := c.serverUsed + 1 })
    else pure (.ack, c)
  | .deliverToClient b => match c.simBlinded with
    | some (sc, _) =>
      let authOk : Bool := if (0 : Fin 2) ∈ C then true else c.simResp == some b
      if (1 : Fin 2) ∉ C ∧ authOk = true ∧ F.isElem (c.desc, b) = true then do
        let tag : Option (List Bool) :=
          if (0 : Fin 2) ∈ C then some (unblindWord F c.desc sc b) else none
        let _ ← queryNet (NetQ := OPRFIdealNetQ) (NetR := OPRFIdealNetR F) (.inr (.deliver tag))
        return (.ack, { c with
          simResp := if (0 : Fin 2) ∈ C then c.simResp else none, simBlinded := none })
      else pure (.ack, c)
    | none => pure (.ack, c)

/-- Query `foprf.status`, initialize/synchronize `OPRFSimCore`, and execute `k st c₁`. -/
@[expose] noncomputable def simWithCore {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (fallback : α)
    (k : OPRFStatus F.Desc → OPRFSimCore F → SimProg F (α × OPRFSimCore F))
    (s : OPRFSimState F) : SimProg F (α × OPRFSimState F) := do
  let some st ← simQueryStatus F | return (fallback, s)
  let c₀ ← simInitCore F st s
  let c₁ ← simSyncBlinded F C st c₀
  let (r, c₂) ← k st c₁
  return (r, { s with core := some c₂ })

/-- Explicit transition handler of `oprfSim` on `OPRFSimState F`. -/
@[expose] noncomputable def oprfSimHandle (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (C : Finset (Fin 2)) (q : RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) (s : OPRFSimState F) :
    SimProg F (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F) × OPRFSimState F) :=
  match q with
  | .inl _ => pure (.inl none, s)
  | .inr (.inl netQ) =>
    simWithCore F C (.inr (.inl .ack)) (fun st c => do
      let (r, c') ← simHandleNet F C st netQ c; return (.inr (.inl r), c')) s
  | .inr (.inr (.inl (i, roQ))) =>
    if i ∈ C then
      simWithCore F C (.inr (.inr (.inl none))) (fun _ c => do
        let (v, c') ← simHandleRO F outBits s.secParam C roQ c
        return (.inr (.inr (.inl (some v))), c')) s
    else pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr roQ)) =>
    simWithCore F C (.inr (.inr (.inr (.digest 0)))) (fun _ c => do
      let (v, c') ← simHandleRO F outBits s.secParam C roQ c
      return (.inr (.inr (.inr v)), c')) s

/-- Candidate unified dummy-adversary simulator `oprfSim F outBits` for all `C : Finset (Fin 2)`
(emulation of `foprf` by `(oprfReal, oprfSim)` is not proved in this module and is tracked in
#8377). -/
@[expose] noncomputable def oprfSim (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) :
    ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) OPRFBackQ (OPRFBackR F.Desc)
      (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
      (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)) := fun κ C => {
  State := OPRFSimState F
  init := pure { secParam := κ }
  handle q s := oprfSimHandle F outBits C q s }

/-! ### Simulator call budget -/

private theorem simEnsureH1_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (x : List Bool) (c : OPRFSimCore F) : (simEnsureH1 F x c).IsQueryBounded 1 := by
  unfold simEnsureH1; cases c.h1Trapdoor.lookup x with
  | some _ => exact OracleComp.IsCostBounded.pure _ 1
  | none =>
    exact ((Machine.isQueryBounded_sample
      (ProbComp.isQueryBounded_uniform (ZMod (F.order c.desc))ˣ)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private theorem simSampleH2_isQueryBounded (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (x u : List Bool) (c : OPRFSimCore F) :
    (simSampleH2 F outBits κ x u c).IsQueryBounded 1 :=
  ((Machine.isQueryBounded_sample (dyadicSample_isQueryBounded outBits κ)).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private theorem simHandleRO_isQueryBounded (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (q : OPRFROQuery F) (c : OPRFSimCore F) :
    (simHandleRO F outBits κ C q c).IsQueryBounded 3 := by
  cases q with
  | hashGroup d x =>
    dsimp only [simHandleRO]; split_ifs
    · exact ((simEnsureH1_isQueryBounded F x c).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · cases c.h1Other.lookup (.hashGroup d x) with
      | some _ => exact OracleComp.IsCostBounded.pure _ 3
      | none =>
        exact ((Machine.isQueryBounded_sample
          (ProbComp.isQueryBounded_uniform (ZMod (F.order d))ˣ)).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  | hashOut x u =>
    dsimp only [simHandleRO]
    cases c.h2Cache.lookup (x, u) with
    | some _ => exact OracleComp.IsCostBounded.pure _ 3
    | none =>
      dsimp only; split_ifs
      · exact ((simEnsureH1_isQueryBounded F x c).bind fun (_, c₁) =>
          (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun r => by
            rcases r with _ | (_ | (_ | y))
            all_goals try exact simSampleH2_isQueryBounded F outBits κ x u c₁
            exact OracleComp.IsCostBounded.pure _ 1).mono (by omega)
      · exact (simSampleH2_isQueryBounded F outBits κ x u c).mono (by omega)
      · refine ((simEnsureH1_isQueryBounded F x c).bind (m := 2) fun (_, c₁) => ?_).mono (by omega)
        dsimp only; split_ifs
        · exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun r => by
            rcases r with (_ | (_ | y)) | _
            all_goals try exact simSampleH2_isQueryBounded F outBits κ x u c₁
            exact OracleComp.IsCostBounded.pure _ 1).mono (by omega)
        · exact (simSampleH2_isQueryBounded F outBits κ x u c₁).mono (by omega)
      · exact (simSampleH2_isQueryBounded F outBits κ x u c).mono (by omega)

private theorem simWithCore_isQueryBounded {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (fallback : α) {B : ℕ}
    {k : OPRFStatus F.Desc → OPRFSimCore F → SimProg F (α × OPRFSimCore F)}
    (hk : ∀ st c, (k st c).IsQueryBounded B) (s : OPRFSimState F) :
    (simWithCore F C fallback k s).IsQueryBounded (B + 3) := by
  have hst : (simQueryStatus F).IsQueryBounded 1 := by
    unfold simQueryStatus
    exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun r => by
      cases r with
      | inl _ => exact OracleComp.IsCostBounded.pure _ 0
      | inr r => cases r <;> exact OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  have hinit : ∀ st, (simInitCore F st s).IsQueryBounded 1 := fun st => by
    unfold simInitCore; cases s.core with
    | some _ => exact OracleComp.IsCostBounded.pure _ 1
    | none =>
      exact ((Machine.isQueryBounded_sample
        (ProbComp.isQueryBounded_uniform (ZMod (F.order st.param)))).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  have hsync : ∀ st c, (simSyncBlinded F C st c).IsQueryBounded 1 := fun st c => by
    unfold simSyncBlinded; split_ifs
    · exact OracleComp.IsCostBounded.pure _ 1
    · cases c.simBlinded with
      | some _ => exact OracleComp.IsCostBounded.pure _ 1
      | none =>
        exact ((Machine.isQueryBounded_sample
          (ProbComp.isQueryBounded_uniform (ZMod (F.order c.desc))ˣ)).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · exact OracleComp.IsCostBounded.pure _ 1
  unfold simWithCore
  refine (hst.bind (m := B + 2) fun opt => ?_).mono (by omega)
  cases opt with
  | none => exact OracleComp.IsCostBounded.pure _ (B + 2)
  | some st =>
    exact ((hinit st).bind fun c₀ => (hsync st c₀).bind fun c₁ =>
      (hk st c₁).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- `oprfSim F outBits` has constant polynomial call budget `Polynomial.C 6`. -/
theorem oprfSim_polyBounded (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) :
    (oprfSim F outBits).PolyBounded (Polynomial.C 6) := fun κ C => by
  rw [Polynomial.eval_C]
  refine ⟨OracleComp.IsCostBounded.pure _ 6, fun q s => ?_⟩
  rcases q with _ | (netQ | (⟨i, roQ⟩ | roQ))
  · exact OracleComp.IsCostBounded.pure _ 6
  · refine (simWithCore_isQueryBounded F C _ (B := 1) (fun st c => ?_) s).mono (by omega)
    have hnet : (simHandleNet F C st netQ c).IsQueryBounded 1 := by
      cases netQ with
      | readParams | readBlinded | readResponse => exact OracleComp.IsCostBounded.pure _ 1
      | deliverToServer a =>
        dsimp only [simHandleNet]; split_ifs <;> exact OracleComp.IsCostBounded.pure _ 1
      | deliverToClient b =>
        dsimp only [simHandleNet]; cases c.simBlinded with
        | none => exact OracleComp.IsCostBounded.pure _ 1
        | some _ =>
          dsimp only; split_ifs
          all_goals first
            | exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
                OracleComp.IsCostBounded.pure _ 0).mono (by omega)
            | exact OracleComp.IsCostBounded.pure _ 1
    exact (hnet.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  · by_cases hi : i ∈ C
    · simp only [oprfSim, StateT.run, oprfSimHandle, hi, ↓reduceIte]
      exact simWithCore_isQueryBounded F C _ (B := 3) (fun _ c =>
        ((simHandleRO_isQueryBounded F outBits s.secParam C roQ c).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)) s
    · simp only [oprfSim, StateT.run, oprfSimHandle, hi, ↓reduceIte]
      exact OracleComp.IsCostBounded.pure _ 6
  · exact simWithCore_isQueryBounded F C _ (B := 3) (fun _ c =>
      ((simHandleRO_isQueryBounded F outBits s.secParam C roQ c).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)) s

end Cslib.Crypto.Protocols.UC.OPRF
