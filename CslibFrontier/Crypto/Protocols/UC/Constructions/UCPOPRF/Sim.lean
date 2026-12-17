/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.IdealModel
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPOPRF.Protocol
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Unified Dummy-Adversary Simulator for `3HashTDH` UC POPRF

This module defines the unified dummy-adversary simulator `poprfSim` for `poprfReal`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCPOPRF/Protocol.lean`) against `fpoprf`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/POPRF.lean`) across all four static corruption
sets `C : Finset (Fin 2)` and certifies its constant-polynomial call budget `Polynomial.C 6`
(`poprfSim_polyBounded`).

## Security layer and simulator scope

`poprfSim` operates in `cslib-frontier`'s **call-bounded, pull-based, static-corruption,
programmable-RO UC layer** (`Cslib.Crypto.Protocols.UC.Execution`), where oracle/coin query counts
are bounded (`Adversary.PolyBounded`) while local simulator computation is unbounded:

* When the server is honest (`0 ∉ C`), `fpoprf` samples `committedKey = some (sk • g)` during
  `init`; `poprfSim` recovers the trapdoor exponent `sk` from `st.committedKey` noncomputably via
  `decodeDLogWord` to answer `deliverToServer` and detect matching `H₂` queries under `C = {1}`,
  while simulating Chaum–Pedersen DLEQ proofs in zero knowledge by sampling `(c, s)` uniformly and
  programming `H_chal` when `(t₁, t₂)` is fresh (flagging a DLEQ ZK collision otherwise).
* When the server is corrupted (`0 ∈ C`), `poprfSim` forwards `registerPK pk` to
  `fpoprf.registerKey pk` (write-once), faithfully synchronizes the public metadata `info` from
  `fpoprf.status.pendingInfo` while hiding the client's private input `x`, verifies incoming DLEQ
  proofs via `H₃` and `H_chal`, and routes `H₂(x, info, u)` queries for valid nonzero `u` to
  `fpoprf.offlineEvalForKey (impliedPKTag ...) info x`.

Converting this call-bounded simulator into a uniform strict-PPT simulator would additionally
require either simulator-supplied honest public keys or a PPT one-more / `3HashTDH` reduction and
is outside the scope of this module.

## Main definitions

* `Cslib.Crypto.Protocols.UC.POPRF.decodeDLog`,
  `Cslib.Crypto.Protocols.UC.POPRF.decodeDLogWord`,
  `Cslib.Crypto.Protocols.UC.POPRF.impliedPKTag`: discrete-logarithm and implied-public-key
  helpers.
* `Cslib.Crypto.Protocols.UC.POPRF.H2Key`, `Cslib.Crypto.Protocols.UC.POPRF.HChalKey`,
  `Cslib.Crypto.Protocols.UC.POPRF.SimBlindedReq`,
  `Cslib.Crypto.Protocols.UC.POPRF.POPRFSimCore`,
  `Cslib.Crypto.Protocols.UC.POPRF.POPRFSimState`,
  `Cslib.Crypto.Protocols.UC.POPRF.POPRFIdealNetQ`,
  `Cslib.Crypto.Protocols.UC.POPRF.POPRFIdealNetR`,
  `Cslib.Crypto.Protocols.UC.POPRF.POPRFSimProg`.
* `Cslib.Crypto.Protocols.UC.POPRF.simQueryStatus`,
  `Cslib.Crypto.Protocols.UC.POPRF.simInitCore`,
  `Cslib.Crypto.Protocols.UC.POPRF.simSyncBlinded`,
  `Cslib.Crypto.Protocols.UC.POPRF.simEnsureH1`,
  `Cslib.Crypto.Protocols.UC.POPRF.simEnsureH3`,
  `Cslib.Crypto.Protocols.UC.POPRF.simQueryHChal`,
  `Cslib.Crypto.Protocols.UC.POPRF.simHandleRO`,
  `Cslib.Crypto.Protocols.UC.POPRF.simHandleNet`,
  `Cslib.Crypto.Protocols.UC.POPRF.simWithCore`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfSimHandle`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfSim`: unified dummy-adversary simulator `poprfSim`.

## Main results

* `Cslib.Crypto.Protocols.UC.POPRF.decodeDLog_spec`,
  `Cslib.Crypto.Protocols.UC.POPRF.decodeDLog_smul_generator`,
  `Cslib.Crypto.Protocols.UC.POPRF.decodeDLogWord_encode`,
  `Cslib.Crypto.Protocols.UC.POPRF.impliedPKTag_eval`,
  `Cslib.Crypto.Protocols.UC.POPRF.impliedPKTag_injective`: algebraic helper lemmas.
* `Cslib.Crypto.Protocols.UC.POPRF.runWith_simQueryStatus_fpoprf`: closed evaluation of
  `simQueryStatus` against `fpoprf`.
* `Cslib.Crypto.Protocols.UC.POPRF.poprfSim_polyBounded`: constant-polynomial call budget
  `Polynomial.C 6` for `poprfSim`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC simulators and dummy adversary.
* [D. Chaum, T. P. Pedersen, *Wallet Databases with Observers*][ChaumPedersen1992]
  (locator not verified): HVZK simulation for Chaum–Pedersen DLEQ proofs.
* [A. Fiat, A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and
  Signature Problems*][FiatShamir1986] (locator not verified): programmable-RO simulation.
* Mathematical background context (locator not verified): N. Tyagi, S. Celi, T. Ristenpart,
  N. Sullivan, S. Tessaro, and C. A. Wood, EUROCRYPT 2022 (`3HashTDH`), and RFC 9497 mode `0x02`
  (`POPRF`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.POPRF

open Polynomial Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF

/-! ### Discrete-logarithm and implied public-key tag helpers -/

/-- Noncomputably extract the unique discrete logarithm `α : ZMod (F.order d)` such that
`α • F.generator d = x`. -/
@[expose] noncomputable def decodeDLog (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (x : F.Carrier d) : ZMod (F.order d) :=
  open Classical in
  Classical.choose (F.smul_generator_surjective d x)

/-- Specification of `decodeDLog`: `(decodeDLog F d x) • g = x`. -/
theorem decodeDLog_spec (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (x : F.Carrier d) :
    decodeDLog F d x • F.generator d = x := by
  classical exact Classical.choose_spec (F.smul_generator_surjective d x)

/-- `decodeDLog` is a left inverse to `α ↦ α • F.generator d`. -/
@[simp] theorem decodeDLog_smul_generator (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (α : ZMod (F.order d)) :
    decodeDLog F d (α • F.generator d) = α :=
  F.smul_generator_injective d (decodeDLog_spec F d (α • F.generator d))

/-- Decode an encoded group-element word `w` to its discrete logarithm modulo `F.order d`,
returning `none` when `F.decode d w = none`. -/
@[expose] noncomputable def decodeDLogWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (w : List Bool) : Option (ZMod (F.order d)) :=
  (F.decode d w).map (decodeDLog F d)

/-- `decodeDLogWord` recovers `α` from `F.encode d (α • F.generator d)`. -/
@[simp] theorem decodeDLogWord_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (α : ZMod (F.order d)) :
    decodeDLogWord F d (F.encode d (α • F.generator d)) = some α := by
  simp [decodeDLogWord, F.decode_encode]

/-- Re-encoding `decodeDLogWord` recovers `w` whenever `decodeDLogWord F d w = some α`. -/
theorem encode_of_decodeDLogWord_eq_some {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {w : List Bool} {α : ZMod (F.order d)} (h : decodeDLogWord F d w = some α) :
    w = F.encode d (α • F.generator d) := by
  simp only [decodeDLogWord, Option.map_eq_some_iff] at h
  obtain ⟨x, hdec, rfl⟩ := h
  rw [decodeDLog_spec]
  exact F.encode_eq_of_decode_eq_some hdec

/-- Unique implied server public key `pkTag = (h₁ * u₀⁻¹ - m) • g` corresponding to
`H₁(d, x) = h₁ • g`, `H₃(d, info) = m`, and nonzero unblinded element `u = u₀ • g`. -/
@[expose] noncomputable def impliedPKTag (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (h1 : (ZMod (F.order d))ˣ) (m u0 : ZMod (F.order d)) : List Bool :=
  F.encode d (((h1 : ZMod (F.order d)) * u0⁻¹ - m) • F.generator d)

/-- On an evaluated unblinded element `u₀ = (sk + m)⁻¹ * h₁`, `impliedPKTag` recovers
`F.encode d (sk • F.generator d)`. -/
theorem impliedPKTag_eval (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk m : ZMod (F.order d)) (h1 : (ZMod (F.order d))ˣ) :
    impliedPKTag F d h1 m ((sk + m)⁻¹ * (h1 : ZMod (F.order d))) =
      F.encode d (sk • F.generator d) := by
  dsimp only [impliedPKTag]
  congr 2
  have hh1 : (h1 : ZMod (F.order d)) ≠ 0 := h1.ne_zero
  calc
    (h1 : ZMod (F.order d)) * ((sk + m)⁻¹ * (h1 : ZMod (F.order d)))⁻¹ - m =
      ((h1 : ZMod (F.order d)) * (h1 : ZMod (F.order d))⁻¹) * (sk + m) - m := by
        rw [mul_inv, inv_inv]; ring
    _ = sk := by rw [mul_inv_cancel₀ hh1, one_mul, add_sub_cancel_right]

/-- For fixed `h₁` and `m`, `impliedPKTag` is injective in `u₀`. -/
theorem impliedPKTag_injective (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (h1 : (ZMod (F.order d))ˣ) (m : ZMod (F.order d)) {u1 u2 : ZMod (F.order d)}
    (heq : impliedPKTag F d h1 m u1 = impliedPKTag F d h1 m u2) : u1 = u2 := by
  have hsc : (h1 : ZMod (F.order d)) * u1⁻¹ - m = (h1 : ZMod (F.order d)) * u2⁻¹ - m :=
    F.smul_generator_injective d (F.encode_injective d heq)
  have hmul : (h1 : ZMod (F.order d)) * u1⁻¹ = (h1 : ZMod (F.order d)) * u2⁻¹ :=
    sub_left_inj.mp hsc
  have hinv : u1⁻¹ = u2⁻¹ := mul_left_cancel₀ h1.ne_zero hmul
  have := congrArg Inv.inv hinv
  simpa only [inv_inv] using this

/-! ### Unified dummy-adversary simulator `poprfSim` -/

/-- Cache key `(input, info, elem)` for simulated `H₂` queries. -/
structure H2Key : Type where
  /-- Input `x`. -/
  input : List Bool
  /-- Public metadata `info`. -/
  info : List Bool
  /-- Group-element word `u`. -/
  elem : List Bool
  deriving DecidableEq, Repr

/-- Cache key `(tweakedPK, evalElem, blindedElem, t₁, t₂)` for simulated `H_chal` queries on
the session group `desc`. -/
structure HChalKey : Type where
  /-- Tweaked public key `Y`. -/
  tweakedPK : List Bool
  /-- Evaluated element `B`. -/
  evalElem : List Bool
  /-- Blinded element `A`. -/
  blindedElem : List Bool
  /-- First Chaum–Pedersen commitment `T₁`. -/
  t1 : List Bool
  /-- Second Chaum–Pedersen commitment `T₂`. -/
  t2 : List Bool
  deriving DecidableEq, Repr

/-- Simulated pending honest-client request `(info, r_sim, r_sim • g)`. -/
structure SimBlindedReq : Type where
  /-- Public metadata `info` faithfully copied from `fpoprf.status.pendingInfo`. -/
  info : List Bool
  /-- Simulated blinding unit `r_sim`. -/
  blind : UnitScalar
  /-- Simulated blinded group element `r_sim • g` (independent of private input `x`). -/
  blindedMsg : List Bool
  deriving DecidableEq, Repr

/-- State of `poprfSim` after learning `desc` (and honest `committedKey` when `0 ∉ C`) from
`fpoprf`. -/
structure POPRFSimCore (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- Public group description learned from `fpoprf.status`. -/
  desc : F.Desc
  /-- Simulated honest server secret key exponent (decoded from `committedKey` when `0 ∉ C`). -/
  key : ℕ
  /-- Trapdoor cache for `H₁(desc, x)`. -/
  h1Trapdoor : List (List Bool × UnitScalar) := []
  /-- Lazy cache for `H₁(d', x)` on group descriptions `d' ≠ desc`. -/
  h1Other : List (POPRFROQuery F × List Bool) := []
  /-- Lazy cache for `H₃(desc, info)`. -/
  h3Cache : List (List Bool × ℕ) := []
  /-- Lazy cache for `H₃(d', info)` on `d' ≠ desc`. -/
  h3Other : List (POPRFROQuery F × ℕ) := []
  /-- Local cache for `H₂(x, info, u)`. -/
  h2Cache : List (H2Key × ℕ) := []
  /-- Programmable cache for `H_chal(desc, Y, B, A, T₁, T₂)`. -/
  hChalCache : List (HChalKey × ℕ) := []
  /-- Lazy cache for `H_chal(d', ...)` on `d' ≠ desc`. -/
  hChalOther : List (POPRFROQuery F × ℕ) := []
  /-- Simulated pending honest-client request `(info, r_sim, r_sim • g)`. -/
  simBlinded : Option SimBlindedReq := none
  /-- Simulated honest-server outgoing response `(info, b, π)`. -/
  simResp : Option POPRFServerResp := none
  /-- Log of blinded requests answered by the simulated honest server. -/
  serverUsedLog : List (List Bool) := []

/-- Full state of `poprfSim`. -/
structure POPRFSimState (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Initialized simulator core once `fpoprf.status` has been queried. -/
  core : Option (POPRFSimCore F) := none

/-- Routed network query type of `fpoprf` seen by `poprfSim`. -/
abbrev POPRFIdealNetQ : Type := RoutedNetQ 2 POPRFInput POPRFBackQ

/-- Routed network reply type of `fpoprf` seen by `poprfSim`. -/
abbrev POPRFIdealNetR (F : DecodablePrimeOrderGroupFamily) : Type :=
  RoutedNetR (POPRFOutput F.Desc) (POPRFBackR F.Desc)

/-- Programs inside `poprfSim` querying `fpoprf`'s routed network port. -/
abbrev POPRFSimProg (F : DecodablePrimeOrderGroupFamily) (α : Type) : Type :=
  ProbOracleComp (netSpec POPRFIdealNetQ (POPRFIdealNetR F)) α

/-- Query `fpoprf.status`. -/
@[expose] def simQueryStatus (F : DecodablePrimeOrderGroupFamily) :
    POPRFSimProg F (Option (POPRFStatus F.Desc)) := do
  match ← queryNet (NetQ := POPRFIdealNetQ) (NetR := POPRFIdealNetR F) (.inr .status) with
  | .inr (.status st) => return some st
  | _ => return none

/-- Ensure `POPRFSimCore` is initialized from `st.param` and (when `0 ∉ C`) `st.committedKey`. -/
@[expose] noncomputable def simInitCore (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (st : POPRFStatus F.Desc) (s : POPRFSimState F) : POPRFSimCore F :=
  match s.core with
  | some c => c
  | none =>
    let kVal : ℕ :=
      if (0 : Fin 2) ∈ C then 0
      else match st.committedKey with
        | some pk => ((decodeDLogWord F st.param pk).getD 0).val
        | none => 0
    { desc := st.param, key := kVal }

/-- Synchronize `simBlinded` with `st.pendingInfo` for an honest client (`1 ∉ C`), preserving
public metadata `info` while sampling a fresh input-independent `r_sim • g`. -/
@[expose] noncomputable def simSyncBlinded (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (st : POPRFStatus F.Desc) (c : POPRFSimCore F) :
    POPRFSimProg F (POPRFSimCore F) :=
  if (1 : Fin 2) ∈ C then pure c
  else match st.pendingInfo with
    | some info =>
      match c.simBlinded with
      | some _ => pure c
      | none => do
        let (r, w) ← ProbOracleComp.sample (sampleUnitElem F c.desc)
        return { c with
          simBlinded := some { info := info, blind := UnitScalar.ofUnit r, blindedMsg := w } }
    | none => pure { c with simBlinded := none }

/-- Look up or lazily sample the trapdoor `UnitScalar` for `H₁(c.desc, x)`. -/
@[expose] noncomputable def simEnsureH1 (F : DecodablePrimeOrderGroupFamily)
    (x : List Bool) (c : POPRFSimCore F) : POPRFSimProg F (UnitScalar × POPRFSimCore F) :=
  match c.h1Trapdoor.lookup x with
  | some sc => pure (sc, c)
  | none => do
    let (t, _) ← ProbOracleComp.sample (sampleUnitElem F c.desc)
    let sc := UnitScalar.ofUnit t
    return (sc, { c with h1Trapdoor := (x, sc) :: c.h1Trapdoor })

/-- Look up or lazily sample the scalar `m ∈ {0, ..., q - 1}` for `H₃(c.desc, info)`. -/
@[expose] noncomputable def simEnsureH3 (F : DecodablePrimeOrderGroupFamily)
    (info : List Bool) (c : POPRFSimCore F) : POPRFSimProg F (ℕ × POPRFSimCore F) :=
  match c.h3Cache.lookup info with
  | some m => pure (m, c)
  | none => do
    let m ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order c.desc)))
    return (m.val, { c with h3Cache := (info, m.val) :: c.h3Cache })

/-- Look up or lazily sample the Fiat–Shamir challenge scalar `c ∈ {0, ..., q - 1}` for
`H_chal(c.desc, key)`. -/
@[expose] noncomputable def simQueryHChal (F : DecodablePrimeOrderGroupFamily)
    (key : HChalKey) (c : POPRFSimCore F) : POPRFSimProg F (ℕ × POPRFSimCore F) :=
  match c.hChalCache.lookup key with
  | some ch => pure (ch, c)
  | none => do
    let ch ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order c.desc)))
    return (ch.val, { c with hChalCache := (key, ch.val) :: c.hChalCache })

/-- Sample a fresh `outBits κ`-bit `H₂` digest and prepend it to `c.h2Cache`. -/
@[expose] noncomputable def simSampleH2 (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (key : H2Key) (c : POPRFSimCore F) :
    POPRFSimProg F (POPRFROValue × POPRFSimCore F) := do
  let y ← ProbOracleComp.sample (dyadicSample outBits κ)
  return (.digest y, { c with h2Cache := (key, y) :: c.h2Cache })

/-- Simulate one `poprfRO` query inside `poprfSim`. -/
@[expose] noncomputable def simHandleRO (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (q : POPRFROQuery F) (c : POPRFSimCore F) :
    POPRFSimProg F (POPRFROValue × POPRFSimCore F) :=
  match q with
  | .hashGroup d x =>
    if F.encDesc d == F.encDesc c.desc then do
      let (sc, c₁) ← simEnsureH1 F x c
      return (.groupElem (blindWord F c.desc sc (F.encode c.desc (F.generator c.desc))), c₁)
    else
      let key := POPRFROQuery.hashGroup d x
      match c.h1Other.lookup key with
      | some w => pure (.groupElem w, c)
      | none => do
        let (_, w) ← ProbOracleComp.sample (sampleUnitElem F d)
        return (.groupElem w, { c with h1Other := (key, w) :: c.h1Other })
  | .hashInfo d info =>
    if F.encDesc d == F.encDesc c.desc then do
      let (m, c₁) ← simEnsureH3 F info c
      return (.scalar m, c₁)
    else
      let key := POPRFROQuery.hashInfo d info
      match c.h3Other.lookup key with
      | some m => pure (.scalar m, c)
      | none => do
        let m ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order d)))
        return (.scalar m.val, { c with h3Other := (key, m.val) :: c.h3Other })
  | .hashChal d y b a t1 t2 =>
    if F.encDesc d == F.encDesc c.desc then do
      let ck : HChalKey :=
        { tweakedPK := y, evalElem := b, blindedElem := a, t1 := t1, t2 := t2 }
      let (ch, c₁) ← simQueryHChal F ck c
      return (.scalar ch, c₁)
    else
      let key := POPRFROQuery.hashChal d y b a t1 t2
      match c.hChalOther.lookup key with
      | some ch => pure (.scalar ch, c)
      | none => do
        let ch ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order d)))
        return (.scalar ch.val, { c with hChalOther := (key, ch.val) :: c.hChalOther })
  | .hashOut x info u =>
    let hk : H2Key := { input := x, info := info, elem := u }
    match c.h2Cache.lookup hk with
    | some y => pure (.digest y, c)
    | none =>
      if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        match decodeDLogWord F c.desc u with
        | some u0 =>
          if u0 == 0 then simSampleH2 F outBits κ hk c
          else do
            let (sc, c₁) ← simEnsureH1 F x c
            let (m, c₂) ← simEnsureH3 F info c₁
            let pkTag :=
              impliedPKTag F c.desc (decodeUnit F c.desc sc) (m : ZMod (F.order c.desc)) u0
            match ← queryNet (NetQ := POPRFIdealNetQ) (NetR := POPRFIdealNetR F)
                (.inr (.offlineEvalForKey pkTag info x)) with
            | .inr (.evalResult (some y)) =>
              return (.digest y, { c₂ with h2Cache := (hk, y) :: c₂.h2Cache })
            | _ => simSampleH2 F outBits κ hk c₂
        | none => simSampleH2 F outBits κ hk c
      else if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C then do
        let (sc, c₁) ← simEnsureH1 F x c
        let (m, c₂) ← simEnsureH3 F info c₁
        let t : ZMod (F.order c.desc) :=
          (c.key : ZMod (F.order c.desc)) + (m : ZMod (F.order c.desc))
        if t == 0 then simSampleH2 F outBits κ hk c₂
        else
          let h := blindWord F c.desc sc (F.encode c.desc (F.generator c.desc))
          if u == F.smul (c.desc, (t⁻¹ : ZMod (F.order c.desc)).val, h) then
            match ← queryNet (NetQ := POPRFIdealNetQ) (NetR := POPRFIdealNetR F)
                (.inl (1, .eval info x)) with
            | .inl (some (.value y)) =>
              return (.digest y, { c₂ with h2Cache := (hk, y) :: c₂.h2Cache })
            | _ => simSampleH2 F outBits κ hk c₂
          else simSampleH2 F outBits κ hk c₂
      else simSampleH2 F outBits κ hk c

/-- Simulate one `poprfHybrid` network query against `fpoprf`. On `deliverToServer` (`0 ∉ C`),
`poprfSim` produces zero-knowledge simulated Chaum–Pedersen DLEQ proofs by sampling `(c, s)`
uniformly and programming `hChalCache` when `(t₁, t₂)` is fresh. -/
@[expose] noncomputable def simHandleNet (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (st : POPRFStatus F.Desc) (netQ : POPRFNetQ) (c : POPRFSimCore F) :
    POPRFSimProg F (POPRFNetR F.Desc × POPRFSimCore F) :=
  match netQ with
  | .readParams => pure (.params c.desc, c)
  | .readPK => pure (.pubKey st.committedKey, c)
  | .registerPK pk =>
    if decide ((0 : Fin 2) ∈ C) && st.committedKey.isNone && F.isElem (c.desc, pk) then do
      let _ ← queryNet (NetQ := POPRFIdealNetQ) (NetR := POPRFIdealNetR F)
        (.inr (.registerKey pk))
      return (.ack, c)
    else pure (.ack, c)
  | .readBlinded =>
    pure (.blinded (c.simBlinded.map fun sb =>
      { info := sb.info, blindedMsg := sb.blindedMsg }), c)
  | .readResponse => pure (.resp c.simResp, c)
  | .deliverToServer info a =>
    if allowDeliverToServer F C c.desc c.serverUsedLog st.allowedLog c.simResp
        (c.simBlinded.map fun sb => { info := sb.info, blindedMsg := sb.blindedMsg })
        info a then do
      let (m, c₁) ← simEnsureH3 F info c
      let t : ZMod (F.order c.desc) :=
        (c.key : ZMod (F.order c.desc)) + (m : ZMod (F.order c.desc))
      if t == 0 then pure (.ack, c₁)
      else
        let b := F.smul (c.desc, (t⁻¹ : ZMod (F.order c.desc)).val, a)
        let tweakedPK := F.encode c.desc (t • F.generator c.desc)
        let ch ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order c.desc)))
        let sResp ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order c.desc)))
        let π : DLEQProof := { challenge := ch.val, response := sResp.val }
        let t1 := dleqRecomputeT1 F c.desc tweakedPK π
        let t2 := dleqRecomputeT2 F c.desc b a π
        let ck : HChalKey :=
          { tweakedPK := tweakedPK, evalElem := b, blindedElem := a, t1 := t1, t2 := t2 }
        let hChal' := match c₁.hChalCache.lookup ck with
          | some _ => c₁.hChalCache
          | none => (ck, ch.val) :: c₁.hChalCache
        return (.ack, { c₁ with
          hChalCache := hChal'
          simResp := some { info := info, evalElem := b, proof := π }
          serverUsedLog := info :: c₁.serverUsedLog })
    else pure (.ack, c)
  | .deliverToClient b π => match c.simBlinded with
    | none => pure (.ack, c)
    | some sb =>
      if allowDeliverToClient F C c.desc st.committedKey c.simResp sb.info b π then
        match st.committedKey with
        | none => pure (.ack, c)
        | some pk => do
          let (m, c₁) ← simEnsureH3 F sb.info c
          let tweakedPK := tweakPKWord F c.desc pk m
          if tweakedPK == F.encode c.desc 0 then pure (.ack, c₁)
          else
            let t1 := dleqRecomputeT1 F c.desc tweakedPK π
            let t2 := dleqRecomputeT2 F c.desc b sb.blindedMsg π
            let ck : HChalKey :=
              { tweakedPK := tweakedPK, evalElem := b, blindedElem := sb.blindedMsg,
                t1 := t1, t2 := t2 }
            let (cVal, c₂) ← simQueryHChal F ck c₁
            if cVal == π.challenge then do
              let _ ← queryNet (NetQ := POPRFIdealNetQ) (NetR := POPRFIdealNetR F) (.inr .deliver)
              let resp' := if (0 : Fin 2) ∈ C then c₂.simResp else none
              return (.ack, { c₂ with simResp := resp', simBlinded := none })
            else pure (.ack, c₂)
      else pure (.ack, c)

/-- Query `fpoprf.status`, initialize/synchronize `POPRFSimCore`, and execute `k st c₁`. -/
@[expose] noncomputable def simWithCore {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (fallback : α)
    (k : POPRFStatus F.Desc → POPRFSimCore F → POPRFSimProg F (α × POPRFSimCore F))
    (s : POPRFSimState F) : POPRFSimProg F (α × POPRFSimState F) := do
  let some st ← simQueryStatus F | return (fallback, s)
  let c₀ := simInitCore F C st s
  let c₁ ← simSyncBlinded F C st c₀
  let (r, c₂) ← k st c₁
  return (r, { s with core := some c₂ })

/-- Explicit transition handler of `poprfSim` on `POPRFSimState F`. -/
@[expose] noncomputable def poprfSimHandle (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (C : Finset (Fin 2)) (q : RoutedNetQ 2 POPRFInput (POPRFRealNetQ F)) (s : POPRFSimState F) :
    POPRFSimProg F (RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F) × POPRFSimState F) :=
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

/-- Unified dummy-adversary simulator `poprfSim F outBits` for `poprfReal` against `fpoprf`
across all four static corruption sets `C : Finset (Fin 2)`. -/
@[expose] noncomputable def poprfSim (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) :
    ExecAdversary 2 POPRFInput (POPRFOutput F.Desc) POPRFBackQ (POPRFBackR F.Desc)
      (RoutedNetQ 2 POPRFInput (POPRFRealNetQ F))
      (RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)) := fun κ C => {
  State := POPRFSimState F
  init := pure { secParam := κ }
  handle q s := poprfSimHandle F outBits C q s }

/-! ### Status query evaluation and simulator call budget -/

/-- Closed evaluation of `simQueryStatus F` against a corruption-routed `fpoprf` ideal
functionality returns `some f.toStatus` without changing state `f`. -/
theorem runWith_simQueryStatus_fpoprf (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (pkGen : F.Desc → ProbComp (List Bool)) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (f : POPRFState F.Desc) :
    ProbOracleComp.runWith
        (fun (q : POPRFIdealNetQ) (s : POPRFState F.Desc) =>
          Machine.closeEval
            (((corruptRouter C ((fpoprf gen pkGen outBits).toProtocol κ C)).handle (.inr q)).run s))
        (simQueryStatus F) f = PMF.pure (some f.toStatus, f) := by
  unfold simQueryStatus
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  have hstat :
      Machine.closeEval (((corruptRouter C ((fpoprf gen pkGen outBits).toProtocol κ C)).handle
        (.inr (.inr .status))).run f) = PMF.pure (.inr (.status f.toStatus), f) := by
    erw [← Machine.runFrom_query, closeEval_ideal_queryNet_inr]
    simp only [fpoprf, fpoprfOnBackdoor, StateT.run, ProbComp.eval_pure, PMF.pure_map]; rfl
  erw [hstat]
  rw [PMF.pure_bind, ProbOracleComp.runWith_pure]

private theorem simEnsureH1_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (x : List Bool) (c : POPRFSimCore F) : OracleComp.IsQueryBounded (simEnsureH1 F x c) 1 := by
  unfold simEnsureH1; cases c.h1Trapdoor.lookup x with
  | some _ => exact .pure _ 1
  | none => exact (Machine.isQueryBounded_sample (sampleUnitElem_isQueryBounded F c.desc)).bind_pure

private theorem simEnsureH3_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (info : List Bool) (c : POPRFSimCore F) :
    OracleComp.IsQueryBounded (simEnsureH3 F info c) 1 := by
  unfold simEnsureH3; cases c.h3Cache.lookup info with
  | some _ => exact .pure _ 1
  | none =>
    exact (Machine.isQueryBounded_sample
      (ProbComp.isQueryBounded_uniform (ZMod (F.order c.desc)))).bind_pure

private theorem simQueryHChal_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (key : HChalKey) (c : POPRFSimCore F) :
    OracleComp.IsQueryBounded (simQueryHChal F key c) 1 := by
  unfold simQueryHChal; cases c.hChalCache.lookup key with
  | some _ => exact .pure _ 1
  | none =>
    exact (Machine.isQueryBounded_sample
      (ProbComp.isQueryBounded_uniform (ZMod (F.order c.desc)))).bind_pure

private theorem simSampleH2_isQueryBounded (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (key : H2Key) (c : POPRFSimCore F) :
    OracleComp.IsQueryBounded (simSampleH2 F outBits κ key c) 1 :=
  (Machine.isQueryBounded_sample (dyadicSample_isQueryBounded outBits κ)).bind_pure

private theorem simHandleRO_isQueryBounded (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (q : POPRFROQuery F) (c : POPRFSimCore F) :
    OracleComp.IsQueryBounded (simHandleRO F outBits κ C q c) 4 := by
  cases q with
  | hashGroup d x =>
    dsimp only [simHandleRO]; split_ifs
    · exact (simEnsureH1_isQueryBounded F x c).bind_pure.mono (by omega)
    · cases c.h1Other.lookup (.hashGroup d x) with
      | some _ => exact .pure _ 4
      | none =>
        exact (Machine.isQueryBounded_sample (sampleUnitElem_isQueryBounded F d)).bind_pure.mono
          (by omega)
  | hashInfo d info =>
    dsimp only [simHandleRO]; split_ifs
    · exact (simEnsureH3_isQueryBounded F info c).bind_pure.mono (by omega)
    · cases c.h3Other.lookup (.hashInfo d info) with
      | some _ => exact .pure _ 4
      | none =>
        exact (Machine.isQueryBounded_sample
          (ProbComp.isQueryBounded_uniform (ZMod (F.order d)))).bind_pure.mono (by omega)
  | hashChal d y b a t1 t2 =>
    dsimp only [simHandleRO]; split_ifs
    · exact (simQueryHChal_isQueryBounded F _ c).bind_pure.mono (by omega)
    · cases c.hChalOther.lookup (.hashChal d y b a t1 t2) with
      | some _ => exact .pure _ 4
      | none =>
        exact (Machine.isQueryBounded_sample
          (ProbComp.isQueryBounded_uniform (ZMod (F.order d)))).bind_pure.mono (by omega)
  | hashOut x info u =>
    dsimp only [simHandleRO]
    cases c.h2Cache.lookup { input := x, info := info, elem := u } with
    | some _ => exact .pure _ 4
    | none =>
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · simp only [h01]
        cases decodeDLogWord F c.desc u with
        | none => exact (simSampleH2_isQueryBounded F outBits κ _ c).mono (by omega)
        | some u0 =>
          by_cases hu0 : (u0 == 0) = true
          · simp only [hu0, ↓reduceIte]
            exact (simSampleH2_isQueryBounded F outBits κ _ c).mono (by omega)
          · simp only [hu0, Bool.false_eq_true, ↓reduceIte]
            exact ((simEnsureH1_isQueryBounded F x c).bind (m := 3) fun (_, c₁) =>
              (simEnsureH3_isQueryBounded F info c₁).bind (m := 2) fun (_, c₂) =>
                (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun r => by
                  rcases r with _ | back
                  · exact simSampleH2_isQueryBounded F outBits κ _ c₂
                  · cases back with
                    | status _ => exact simSampleH2_isQueryBounded F outBits κ _ c₂
                    | evalResult val => cases val with
                      | none => exact simSampleH2_isQueryBounded F outBits κ _ c₂
                      | some _ => exact .pure _ 1).mono (by omega)
      · by_cases h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
        · simp only [h10]
          refine ((simEnsureH1_isQueryBounded F x c).bind (m := 3) fun (_, c₁) =>
            (simEnsureH3_isQueryBounded F info c₁).bind (m := 2) fun (m, c₂) => ?_).mono (by omega)
          by_cases ht0 : (((c.key : ZMod (F.order c.desc)) + (m : ZMod (F.order c.desc))) == 0) =
              true
          · simp only [ht0, ↓reduceIte]
            exact (simSampleH2_isQueryBounded F outBits κ _ c₂).mono (by omega)
          · simp only [ht0, Bool.false_eq_true, ↓reduceIte]
            split_ifs
            · exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun r =>
                by
                  rcases r with opt | _
                  · cases opt with
                    | none => exact simSampleH2_isQueryBounded F outBits κ _ c₂
                    | some v => cases v with
                      | params _ | publicKey _ => exact simSampleH2_isQueryBounded F outBits κ _ c₂
                      | value _ => exact .pure _ 1
                  · exact simSampleH2_isQueryBounded F outBits κ _ c₂
            · exact (simSampleH2_isQueryBounded F outBits κ _ c₂).mono (by omega)
        · simp only [h01, h10]
          exact (simSampleH2_isQueryBounded F outBits κ _ c).mono (by omega)

private theorem simHandleNet_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (st : POPRFStatus F.Desc) (netQ : POPRFNetQ) (c : POPRFSimCore F) :
    OracleComp.IsQueryBounded (simHandleNet F C st netQ c) 3 := by
  cases netQ with
  | readParams | readPK | readBlinded | readResponse => exact .pure _ 3
  | registerPK pk =>
    dsimp only [simHandleNet]; split_ifs
    · exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind_pure.mono (by omega)
    · exact .pure _ 3
  | deliverToServer info a =>
    dsimp only [simHandleNet]
    by_cases hallow :
        allowDeliverToServer F C c.desc c.serverUsedLog st.allowedLog c.simResp
          (c.simBlinded.map fun sb => { info := sb.info, blindedMsg := sb.blindedMsg })
          info a = true
    · simp only [hallow, ↓reduceIte]
      refine ((simEnsureH3_isQueryBounded F info c).bind (m := 2) fun (m, c₁) => ?_).mono
        (by omega)
      by_cases ht0 :
          (((c.key : ZMod (F.order c.desc)) + (m : ZMod (F.order c.desc))) == 0) = true
      · simp only [ht0, ↓reduceIte]; exact .pure _ 2
      · simp only [ht0, Bool.false_eq_true, ↓reduceIte]
        exact (Machine.isQueryBounded_sample
          (ProbComp.isQueryBounded_uniform (ZMod (F.order c.desc)))).bind fun _ =>
          (Machine.isQueryBounded_sample
            (ProbComp.isQueryBounded_uniform (ZMod (F.order c.desc)))).bind_pure
    · simp only [hallow, Bool.false_eq_true, ↓reduceIte]; exact .pure _ 3
  | deliverToClient b π =>
    dsimp only [simHandleNet]
    cases c.simBlinded with
    | none => exact .pure _ 3
    | some sb =>
      by_cases hallow :
          allowDeliverToClient F C c.desc st.committedKey c.simResp sb.info b π = true
      · simp only [hallow, ↓reduceIte]
        cases st.committedKey with
        | none => exact .pure _ 3
        | some pk =>
          refine ((simEnsureH3_isQueryBounded F sb.info c).bind (m := 2) fun (m, c₁) => ?_).mono
            (by omega)
          by_cases htw : (tweakPKWord F c.desc pk m == F.encode c.desc 0) = true
          · simp only [htw, ↓reduceIte]; exact .pure _ 2
          · simp only [htw, Bool.false_eq_true, ↓reduceIte]
            refine (simQueryHChal_isQueryBounded F _ c₁).bind (m := 1) fun (cVal, c₂) => ?_
            by_cases hchk : (cVal == π.challenge) = true
            · simp only [hchk, ↓reduceIte]
              exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind_pure
            · simp only [hchk, Bool.false_eq_true, ↓reduceIte]; exact .pure _ 1
      · simp only [hallow, Bool.false_eq_true, ↓reduceIte]; exact .pure _ 3

private theorem simWithCore_isQueryBounded {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (fallback : α) {B : ℕ}
    {k : POPRFStatus F.Desc → POPRFSimCore F → POPRFSimProg F (α × POPRFSimCore F)}
    (hk : ∀ st c, OracleComp.IsQueryBounded (k st c) B) (s : POPRFSimState F) :
    OracleComp.IsQueryBounded (simWithCore F C fallback k s) (B + 2) := by
  have hst : OracleComp.IsQueryBounded (simQueryStatus F) 1 := by
    unfold simQueryStatus
    exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind_zero_right fun r => by
      cases r with
      | inl _ => exact .pure _ 0
      | inr r => cases r <;> exact .pure _ 0
  have hsync : ∀ st c, OracleComp.IsQueryBounded (simSyncBlinded F C st c) 1 := fun st c => by
    unfold simSyncBlinded; split_ifs
    · exact .pure _ 1
    · cases st.pendingInfo with
      | none => exact .pure _ 1
      | some _ =>
        cases c.simBlinded with
        | some _ => exact .pure _ 1
        | none =>
          exact (Machine.isQueryBounded_sample (sampleUnitElem_isQueryBounded F c.desc)).bind_pure
  unfold simWithCore
  refine (hst.bind (m := B + 1) fun opt => ?_).mono (by omega)
  cases opt with
  | none => exact .pure _ (B + 1)
  | some st =>
    exact ((hsync st (simInitCore F C st s)).bind fun c₁ => (hk st c₁).bind_pure).mono (by omega)

/-- `poprfSim F outBits` has constant polynomial call budget `Polynomial.C 6`. -/
theorem poprfSim_polyBounded (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) :
    (poprfSim F outBits).PolyBounded (Polynomial.C 6) := fun κ C => by
  rw [Polynomial.eval_C]
  refine ⟨OracleComp.IsCostBounded.pure _ 6, fun q s => ?_⟩
  rcases q with _ | (netQ | (⟨i, roQ⟩ | roQ))
  · exact OracleComp.IsCostBounded.pure _ 6
  · refine (simWithCore_isQueryBounded F C _ (B := 3)
      (fun st c => (simHandleNet_isQueryBounded F C st netQ c).bind_pure) s).mono (by omega)
  · by_cases hi : i ∈ C
    · simp only [poprfSim, StateT.run, poprfSimHandle, hi, ↓reduceIte]
      exact simWithCore_isQueryBounded F C _ (B := 4)
        (fun _ c => (simHandleRO_isQueryBounded F outBits s.secParam C roQ c).bind_pure) s
    · simp only [poprfSim, StateT.run, poprfSimHandle, hi, ↓reduceIte]
      exact .pure _ 6
  · exact simWithCore_isQueryBounded F C _ (B := 4)
      (fun _ c => (simHandleRO_isQueryBounded F outBits s.secParam C roQ c).bind_pure) s

end Cslib.Crypto.Protocols.UC.POPRF
