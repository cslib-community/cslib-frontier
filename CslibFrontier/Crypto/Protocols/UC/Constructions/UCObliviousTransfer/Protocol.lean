/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.DualMode
public import CslibFrontier.Crypto.Protocols.UC.Functionality.CRS
import CslibFrontier.Probability.PMF.Bind

/-!
# Shifted-Key Dual-Mode DDH 1-out-of-2 OT Protocol, Simulator, and Call Budgets

Defines the network and state types, the local $\mathcal{F}_{\mathrm{crs}}$-hybrid protocol
`pvwOTHybrid` / `pvwOTProtocol`, the unified straight-line dummy-adversary simulator `pvwOTSim`,
the fixed-CRS closed execution machine `pvwFixedCRSMachine`, and constant polynomial call-budget
proofs (`5`, `20`, `8`) for a shifted-key variant of the dual-mode DDH cryptosystem of
[PeikertVaikuntanathanWaters2008] (Sections 3–5) in the single-session local
$\mathcal{F}_{\mathrm{crs}}$-hybrid UC port model (#8377 / #5293).

## Modelling notes

* **Exact uniform exponents**: Setup, parties, and simulator draw exponents via `pvwUnifExp`
  (`Fin.val <$> ProbComp.unifFin (q - 1)`, cost `1` per draw). Replacing `pvwUnifExp` with
  `PrimeOrderGroupFamily.sampleExp` for strict-PPT `UC.Computational.EmulatesOn` certificates is
  deferred to follow-up work tracked in #8377 / #5293; that change modifies `pvwOTProtocol` and
  turns the exact `0` corrupted-sender simulation error into a statistical term.
* **Authenticated channels and validation**: Honest `1 → 0` (`deliverPK`) and `0 → 1` (`deliverCT`)
  messages are authenticated. Only a corrupted receiver's public key (`1 ∈ C`) is validated via
  `DecodablePrimeOrderGroupFamily.isElem`; an honest receiver applies total word decryption
  (`pvwDecrypt`) to any delivered ciphertext word pair without validating membership and never
  aborts on malformed ciphertexts.
* **Explicit abort**: `PVWNetQ.abort` mirrors `fot`'s explicit `OTBackdoor.abort` / `.aborted`.
* **Unified static simulator**: `pvwOTSim` receives `C` at init: decryption mode with dual trapdoor
  `(w, w - y)` when `0 ∈ C`, messy mode with trapdoor `α` when `C = {1}`, and decryption mode with
  random key `(w₁ • g, w₂ • g)` (both branches messy when `w₂ ≠ α * w₁`) when `C = ∅`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PVWNetQ`, `Cslib.Crypto.Protocols.UC.PVWNetR`,
  `Cslib.Crypto.Protocols.UC.PVWFullNetQ`, `Cslib.Crypto.Protocols.UC.PVWFullNetR`,
  `Cslib.Crypto.Protocols.UC.PVWExecSpec`, `Cslib.Crypto.Protocols.UC.PVWEnvironment`,
  `Cslib.Crypto.Protocols.UC.PVWAdversary`, `Cslib.Crypto.Protocols.UC.PVWRecvChoice`,
  `Cslib.Crypto.Protocols.UC.PVWState`, `Cslib.Crypto.Protocols.UC.PVWSimPK`,
  `Cslib.Crypto.Protocols.UC.PVWSimState`.
* `Cslib.Crypto.Protocols.UC.pvwOTHybridAt`, `Cslib.Crypto.Protocols.UC.pvwOTHybrid`,
  `Cslib.Crypto.Protocols.UC.pvwOTProtocol`, `Cslib.Crypto.Protocols.UC.pvwOTSimAt`,
  `Cslib.Crypto.Protocols.UC.pvwOTSim`, `Cslib.Crypto.Protocols.UC.pvwFixedCRSMachine`.

## Main results

* `Cslib.Crypto.Protocols.UC.pvwOTSimAt_init_crs_corruptReceiver_eval`: links the simulator's
  initial messy-mode CRS draw (`C = {1}`) to `pvwMessyCRS`.
* `Cslib.Crypto.Protocols.UC.pvwOTHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.pvwOTProtocol_polyBounded`,
  `Cslib.Crypto.Protocols.UC.pvwOTSim_polyBounded`: constant polynomial call budgets.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (dual-mode cryptosystems, generic UC
  OT protocol, and DDH instantiation).
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: local CRS
  functionality $\mathcal{F}_{\mathrm{crs}}$.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 23.5.7 ($\mathcal{F}_{\mathrm{ot}}$).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability

/-! ### Network, environment, and machine state types -/

/-- Direct network queries for the `fcrs`-hybrid PVW08 OT protocol. -/
inductive PVWNetQ : Type
  | readPK
  | deliverPK (pk : PVWRecvMsg)
  | readCT
  | deliverCT (ct : PVWSendMsg)
  | abort
  deriving DecidableEq, Repr

/-- Direct network replies for the `fcrs`-hybrid PVW08 OT protocol. -/
inductive PVWNetR : Type
  | pk (msg : Option PVWRecvMsg)
  | ct (msg : Option PVWSendMsg)
  | ack
  deriving DecidableEq, Repr

/-- Full network query type of `pvwOTProtocol` (OT channel plus routed `fcrs` port). -/
abbrev PVWFullNetQ : Type := PVWNetQ ⊕ RoutedNetQ 2 Unit Unit

/-- Full network reply type of `pvwOTProtocol` (OT channel plus routed `fcrs` port). -/
abbrev PVWFullNetR : Type := PVWNetR ⊕ RoutedNetR PVWCRS PVWCRS

/-- Environment oracle specification for dummy-adversary `pvwOTProtocol` executions. -/
abbrev PVWExecSpec :=
  execSpec 2 (OTInput Bool) (OTOutput Bool)
    (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (RoutedNetR (OTOutput Bool) PVWFullNetR)

/-- Environment type for dummy-adversary `pvwOTProtocol` executions. -/
abbrev PVWEnvironment : Type :=
  Environment 2 (OTInput Bool) (OTOutput Bool)
    (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (RoutedNetR (OTOutput Bool) PVWFullNetR)

/-- Ideal-world adversary type against `fot Bool` exposing the dummy-adversary PVW08 interface. -/
abbrev PVWAdversary : Type 1 :=
  ExecAdversary 2 (OTInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply
    (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (RoutedNetR (OTOutput Bool) PVWFullNetR)

/-- Recorded choice, randomness exponent, and posted key of honest receiver `1`. -/
structure PVWRecvChoice : Type where
  /-- Receiver's choice bit `b`. -/
  bit : Bool
  /-- Receiver's discrete-log randomness `r < q`. -/
  rand : ℕ
  /-- Receiver's posted message `(A, B)`. -/
  pk : PVWRecvMsg
  deriving DecidableEq, Repr

/-- Joint party state of `pvwOTHybridAt` and `pvwFixedCRSMachine`. -/
structure PVWState : Type where
  /-- Honest sender `0`'s message pair, write-once. -/
  senderMsgs : Option (OTMessages Bool) := none
  /-- Honest sender `0`'s generated ciphertext pair, write-once. -/
  senderCT : Option PVWSendMsg := none
  /-- Honest receiver `1`'s choice, randomness, and posted key, write-once. -/
  recvChoice : Option PVWRecvChoice := none
  /-- Honest receiver `1`'s delivered or aborted output, write-once. -/
  recvOut : Option (OTOutput Bool) := none
  deriving DecidableEq, Repr

/-- Lazily sampled simulated receiver key stored by `pvwOTSim`. -/
structure PVWSimPK : Type where
  /-- Simulated key `(A, B)`. -/
  pk : PVWRecvMsg
  /-- Trapdoor exponent `w` when `C = {0}` (`0` when `C = ∅`). -/
  trap : ℕ
  deriving DecidableEq, Repr

/-- Internal state of the unified straight-line simulator `pvwOTSim`. -/
structure PVWSimState : Type where
  /-- Simulated CRS triple `(h, u, v)`. -/
  crs : PVWCRS
  /-- First CRS exponent `α` (`h = α • g`). -/
  alpha : ℕ := 0
  /-- Second CRS exponent `y` (`u = y • g`). -/
  y : ℕ := 0
  /-- Lazily sampled simulated receiver key (`1 ∉ C`). -/
  simPK : Option PVWSimPK := none
  /-- Simulated sender ciphertext pair (`0 ∉ C`). -/
  simCT : Option PVWSendMsg := none
  /-- Whether honest receiver `1` has delivered or aborted (`1 ∉ C`). -/
  recDone : Bool := false
  deriving DecidableEq, Repr

/-! ### `F_crs`-hybrid protocol, unified simulator, and fixed-CRS machine -/

/-- Dual-mode DDH 1-out-of-2 OT hybrid protocol at a fixed group description `desc`. -/
@[expose] def pvwOTHybridAt (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) :
    Machine (partySpec 2 Unit PVWCRS)
      (protocolSpec 2 (OTInput Bool) (OTOutput Bool) PVWNetQ PVWNetR) where
  State := PVWState
  init := pure {}
  handle
    | .inl (i, x), st =>
      if i ∈ C then pure (none, st)
      else if i = 0 then
        match x, st.senderMsgs with
        | .send msgs, none => pure (none, { st with senderMsgs := some msgs })
        | _, _ => pure (none, st)
      else match x with
        | .choose b => match st.recvChoice with
          | none => do
            match ← ProbOracleComp.query (spec := partySpec 2 Unit PVWCRS) (1, ()) with
            | some crs =>
              let r ← ProbOracleComp.sample (pvwUnifExp (F.order desc))
              let pk := pvwChoosePK F.toPrimeOrderGroupFamily desc crs b r
              pure (none, { st with recvChoice := some ⟨b, r, pk⟩ })
            | none => pure (none, st)
          | some _ => pure (none, st)
        | .query => pure (st.recvOut, st)
        | .send _ => pure (none, st)
    | .inr .readPK, st =>
      pure (.pk (if (1 : Fin 2) ∈ C then none else st.recvChoice.map (·.pk)), st)
    | .inr (.deliverPK pk), st =>
      if (0 : Fin 2) ∈ C then pure (.ack, st)
      else match st.senderMsgs, st.senderCT with
      | some msgs, none =>
        let ok : Bool := if (1 : Fin 2) ∈ C then F.isElem (desc, pk.a) && F.isElem (desc, pk.b)
          else st.recvChoice.map (·.pk) == some pk
        if ok then do
          match ← ProbOracleComp.query (spec := partySpec 2 Unit PVWCRS) (0, ()) with
          | some crs =>
            let ct ← ProbOracleComp.sample
              (pvwSampleEncPair F.toPrimeOrderGroupFamily desc crs pk msgs)
            pure (.ack, { st with senderCT := some ct })
          | none => pure (.ack, st)
        else pure (.ack, st)
      | _, _ => pure (.ack, st)
    | .inr .readCT, st => pure (.ct (if (0 : Fin 2) ∈ C then none else st.senderCT), st)
    | .inr (.deliverCT ct), st =>
      if (1 : Fin 2) ∈ C then pure (.ack, st)
      else match st.recvOut, st.recvChoice with
      | none, some rc =>
        if decide ((0 : Fin 2) ∈ C) || (st.senderCT == some ct) then
          let m := pvwDecrypt F.toPrimeOrderGroupFamily desc rc.bit rc.rand ct
          pure (.ack, { st with recvOut := some (.delivered m) })
        else pure (.ack, st)
      | _, _ => pure (.ack, st)
    | .inr .abort, st =>
      if (1 : Fin 2) ∈ C then pure (.ack, st)
      else match st.recvOut with
      | none => pure (.ack, { st with recvOut := some .aborted })
      | some _ => pure (.ack, st)

/-- The `fcrs`-hybrid PVW08 OT protocol over parameter family `d : ℕ → F.Desc`. -/
@[expose] def pvwOTHybrid (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    HybridProtocol 2 (OTInput Bool) (OTOutput Bool) PVWNetQ PVWNetR Unit PVWCRS :=
  fun κ C => pvwOTHybridAt F (d κ) C

/-- Full composed `fcrs`-hybrid PVW08 1-out-of-2 OT protocol. -/
@[expose] def pvwOTProtocol (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    Protocol 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR :=
  compose (pvwOTHybrid F d) (fcrs 2 (pvwRealCRS F.toPrimeOrderGroupFamily d)).toProtocol

/-- Unified straight-line dummy-adversary simulator at fixed group description `desc`. -/
@[expose] def pvwOTSimAt (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) :
    Machine
      (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
        (RoutedNetR (OTOutput Bool) OTBackdoorReply))
      (netSpec (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
        (RoutedNetR (OTOutput Bool) PVWFullNetR)) where
  State := PVWSimState
  init :=
    let wg := F.encode desc (F.generator desc)
    if (0 : Fin 2) ∉ C && (1 : Fin 2) ∈ C then do
      let α ← pvwUnifExp (F.order desc); let y ← pvwUnifExp (F.order desc)
      let z ← pvwUnifExp (F.order desc)
      return { crs := { h := F.smul (desc, α, wg), u := F.smul (desc, y, wg),
                        v := F.smul (desc, z, wg) }, alpha := α, y := y }
    else do
      let α ← pvwUnifExp (F.order desc); let y ← pvwUnifExp (F.order desc)
      let wh := F.smul (desc, α, wg)
      return { crs := { h := wh, u := F.smul (desc, y, wg), v := F.smul (desc, y, wh) },
               alpha := α, y := y }
  handle qIn st :=
    let q := F.order desc; let wg := F.encode desc (F.generator desc)
    match qIn with
    | .inl _ => pure (.inl none, st)
    | .inr (.inr (.inl (i, ()))) =>
      pure (.inr (.inr (.inl (if i ∈ C then some st.crs else none))), st)
    | .inr (.inr (.inr ())) => pure (.inr (.inr (.inr st.crs)), st)
    | .inr (.inl .readPK) =>
      if (1 : Fin 2) ∈ C then pure (.inr (.inl (.pk none)), st)
      else match st.simPK with
      | some sp => pure (.inr (.inl (.pk (some sp.pk))), st)
      | none => do
        match ← queryNet (.inr .query) with
        | .inr (.status s) =>
          if s.receiverReady then
            if (0 : Fin 2) ∈ C then do
              let w ← ProbOracleComp.sample (pvwUnifExp q)
              let pk : PVWRecvMsg := { a := F.smul (desc, w, wg), b := F.smul (desc, w, st.crs.h) }
              pure (.inr (.inl (.pk (some pk))), { st with simPK := some ⟨pk, w⟩ })
            else do
              let w₁ ← ProbOracleComp.sample (pvwUnifExp q)
              let w₂ ← ProbOracleComp.sample (pvwUnifExp q)
              let pk : PVWRecvMsg := { a := F.smul (desc, w₁, wg), b := F.smul (desc, w₂, wg) }
              pure (.inr (.inl (.pk (some pk))), { st with simPK := some ⟨pk, 0⟩ })
          else pure (.inr (.inl (.pk none)), st)
        | _ => pure (.inr (.inl (.pk none)), st)
    | .inr (.inl (.deliverPK pk)) =>
      if (0 : Fin 2) ∈ C then pure (.inr (.inl .ack), st)
      else match st.simCT with
      | some _ => pure (.inr (.inl .ack), st)
      | none =>
        if (1 : Fin 2) ∈ C then
          if F.isElem (desc, pk.a) && F.isElem (desc, pk.b) then do
            match ← queryNet (.inr .query) with
            | .inr (.status s) =>
              if s.senderReady then do
                let b := pvwExtractChoice F.toPrimeOrderGroupFamily desc st.alpha pk
                let _ ← queryNet (.inl (1, .choose b)); let _ ← queryNet (.inr .deliver)
                let m := match ← queryNet (.inl (1, .query)) with
                  | .inl (some (.delivered bit)) => bit | _ => false
                let msgs : OTMessages Bool := if b then ⟨false, m⟩ else ⟨m, false⟩
                let ct ← ProbOracleComp.sample
                  (pvwSampleEncPair F.toPrimeOrderGroupFamily desc st.crs pk msgs)
                pure (.inr (.inl .ack), { st with simCT := some ct })
              else pure (.inr (.inl .ack), st)
            | _ => pure (.inr (.inl .ack), st)
          else pure (.inr (.inl .ack), st)
        else do
          match ← queryNet (.inr .query) with
          | .inr (.status s) =>
            if s.senderReady && s.receiverReady then do
              let (pk₀, st1) ← match st.simPK with
                | some sp => pure (sp.pk, st)
                | none => do
                  let w₁ ← ProbOracleComp.sample (pvwUnifExp q)
                  let w₂ ← ProbOracleComp.sample (pvwUnifExp q)
                  let p : PVWRecvMsg := { a := F.smul (desc, w₁, wg), b := F.smul (desc, w₂, wg) }
                  pure (p, { st with simPK := some ⟨p, 0⟩ })
              if pk = pk₀ then do
                let ct ← ProbOracleComp.sample
                  (pvwSampleEncPair F.toPrimeOrderGroupFamily desc st.crs pk₀ ⟨false, false⟩)
                pure (.inr (.inl .ack), { st1 with simCT := some ct })
              else pure (.inr (.inl .ack), st1)
            else pure (.inr (.inl .ack), st)
          | _ => pure (.inr (.inl .ack), st)
    | .inr (.inl .readCT) =>
      pure (.inr (.inl (.ct (if (0 : Fin 2) ∈ C then none else st.simCT))), st)
    | .inr (.inl (.deliverCT ct)) =>
      if (1 : Fin 2) ∈ C || st.recDone then pure (.inr (.inl .ack), st)
      else if (0 : Fin 2) ∈ C then do
        match ← queryNet (.inr .query) with
        | .inr (.status s) =>
          if s.receiverReady then do
            let (w, st1) ← match st.simPK with
              | some sp => pure (sp.trap, st)
              | none => do
                let w ← ProbOracleComp.sample (pvwUnifExp q)
                let p : PVWRecvMsg := { a := F.smul (desc, w, wg), b := F.smul (desc, w, st.crs.h) }
                pure (w, { st with simPK := some ⟨p, w⟩ })
            let m₀ := pvwDecrypt F.toPrimeOrderGroupFamily desc false w ct
            let m₁ := pvwDecrypt F.toPrimeOrderGroupFamily desc true ((w + q - st.y) % q) ct
            let _ ← queryNet (.inl (0, .send ⟨m₀, m₁⟩)); let _ ← queryNet (.inr .deliver)
            pure (.inr (.inl .ack), { st1 with recDone := true })
          else pure (.inr (.inl .ack), st)
        | _ => pure (.inr (.inl .ack), st)
      else if st.simCT == some ct then do
        let _ ← queryNet (.inr .deliver)
        pure (.inr (.inl .ack), { st with recDone := true })
      else pure (.inr (.inl .ack), st)
    | .inr (.inl .abort) =>
      if (1 : Fin 2) ∈ C || st.recDone then pure (.inr (.inl .ack), st)
      else do let _ ← queryNet (.inr .abort); pure (.inr (.inl .ack), { st with recDone := true })

/-- Unified straight-line dummy-adversary simulator for `pvwOTProtocol` against `fot Bool`. -/
@[expose] def pvwOTSim (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) : PVWAdversary :=
  fun κ C => pvwOTSimAt F (d κ) C

/-- For `C = {1}`, the CRS component of `pvwOTSimAt`'s initial state has the same distribution as
the reference messy-mode CRS sampler `pvwMessyCRS`. -/
theorem pvwOTSimAt_init_crs_corruptReceiver_eval (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) :
    ((pvwOTSimAt F (d κ) {1}).init.eval).map PVWSimState.crs =
      (pvwMessyCRS F.toPrimeOrderGroupFamily d κ).eval := by
  have hcond : (decide ((0 : Fin 2) ∉ ({1} : Finset (Fin 2))) &&
      decide ((1 : Fin 2) ∈ ({1} : Finset (Fin 2)))) = true := by decide
  simp only [pvwOTSimAt, pvwMessyCRS, hcond, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map]

/-- Closed execution machine for `pvwOTProtocol` with a fixed `crs : PVWCRS`. -/
@[expose] def pvwFixedCRSMachine (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (C : Finset (Fin 2)) : Machine OracleSpec.empty PVWExecSpec where
  State := PVWState
  init := pure {}
  handle
    | .inl (i, x), st =>
      if i ∈ C then pure (none, st)
      else if i = 0 then
        match x, st.senderMsgs with
        | .send msgs, none => pure (none, { st with senderMsgs := some msgs })
        | _, _ => pure (none, st)
      else match x with
        | .choose b => match st.recvChoice with
          | none => do
            let r ← ProbOracleComp.sample (pvwUnifExp (F.order desc))
            let pk := pvwChoosePK F.toPrimeOrderGroupFamily desc crs b r
            pure (none, { st with recvChoice := some ⟨b, r, pk⟩ })
          | some _ => pure (none, st)
        | .query => pure (st.recvOut, st)
        | .send _ => pure (none, st)
    | .inr (.inl _), st => pure (.inl none, st)
    | .inr (.inr (.inl .readPK)), st =>
      pure (.inr (.inl (.pk (if (1 : Fin 2) ∈ C then none else st.recvChoice.map (·.pk)))), st)
    | .inr (.inr (.inl (.deliverPK pk))), st =>
      if (0 : Fin 2) ∈ C then pure (.inr (.inl .ack), st)
      else match st.senderMsgs, st.senderCT with
      | some msgs, none =>
        let ok : Bool := if (1 : Fin 2) ∈ C then F.isElem (desc, pk.a) && F.isElem (desc, pk.b)
          else st.recvChoice.map (·.pk) == some pk
        if ok then do
          let ct ← ProbOracleComp.sample
            (pvwSampleEncPair F.toPrimeOrderGroupFamily desc crs pk msgs)
          pure (.inr (.inl .ack), { st with senderCT := some ct })
        else pure (.inr (.inl .ack), st)
      | _, _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inl .readCT)), st =>
      pure (.inr (.inl (.ct (if (0 : Fin 2) ∈ C then none else st.senderCT))), st)
    | .inr (.inr (.inl (.deliverCT ct))), st =>
      if (1 : Fin 2) ∈ C then pure (.inr (.inl .ack), st)
      else match st.recvOut, st.recvChoice with
      | none, some rc =>
        if decide ((0 : Fin 2) ∈ C) || (st.senderCT == some ct) then
          let m := pvwDecrypt F.toPrimeOrderGroupFamily desc rc.bit rc.rand ct
          pure (.inr (.inl .ack), { st with recvOut := some (.delivered m) })
        else pure (.inr (.inl .ack), st)
      | _, _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inl .abort)), st =>
      if (1 : Fin 2) ∈ C then pure (.inr (.inl .ack), st)
      else match st.recvOut with
      | none => pure (.inr (.inl .ack), { st with recvOut := some .aborted })
      | some _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inr (.inl (i, ())))), st =>
      pure (.inr (.inr (.inl (if i ∈ C then some crs else none))), st)
    | .inr (.inr (.inr (.inr ()))), st => pure (.inr (.inr (.inr crs)), st)

/-! ### Polynomial call-budget bounds -/

/-- `pvwUnifExp q` makes at most `1` coin call. -/
private theorem isQueryBounded_pvwUnifExp (q : ℕ) : (pvwUnifExp q).IsQueryBounded 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query (q - 1))

private theorem isQueryBounded_pvwSampleEncPair (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (pk : PVWRecvMsg) (msgs : OTMessages Bool) :
    (pvwSampleEncPair F desc crs pk msgs).IsQueryBounded 4 :=
  ((isQueryBounded_pvwUnifExp _).bind fun _ =>
    (isQueryBounded_pvwUnifExp _).bind fun _ =>
      (isQueryBounded_pvwUnifExp _).bind fun _ =>
        (isQueryBounded_pvwUnifExp _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private theorem qb_sample {ι : Type} {I : ι → Type} {α β : Type} {sp : ProbComp α} {a b : ℕ}
    (hsp : OracleComp.IsQueryBounded sp a) {k : α → ProbOracleComp I β}
    (hk : ∀ x, OracleComp.IsQueryBounded (k x) b) :
    OracleComp.IsQueryBounded (ProbOracleComp.sample sp >>= k) (a + b) :=
  (Machine.isQueryBounded_sample (I := I) hsp).bind hk

private theorem qb_query {ι : Type} {I : ι → Type} {α : Type} (q : ι) {b : ℕ}
    {k : I q → ProbOracleComp I α} (hk : ∀ r, OracleComp.IsQueryBounded (k r) b) :
    OracleComp.IsQueryBounded (ProbOracleComp.query (spec := I) q >>= k) (b + 1) :=
  (((OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)).bind hk).mono
    (by omega)

private theorem isQueryBounded_pvwRealCRS (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) :
    (pvwRealCRS F d κ).IsQueryBounded 2 :=
  ((isQueryBounded_pvwUnifExp _).bind fun _ =>
    (isQueryBounded_pvwUnifExp _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- `pvwOTHybrid` has constant per-activation call budget `5`. -/
theorem pvwOTHybrid_polyBounded (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    (pvwOTHybrid F d).PolyBounded 5 := fun κ C => by
  simp only [Polynomial.eval_ofNat]
  refine ⟨OracleComp.IsCostBounded.pure _ 5, fun q st => ?_⟩
  rcases q with ⟨i, x⟩ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) <;>
    dsimp only [pvwOTHybrid, pvwOTHybridAt, StateT.run]
  · split_ifs
    · exact OracleComp.IsCostBounded.pure _ 5
    · cases x <;> cases st.senderMsgs <;> exact OracleComp.IsCostBounded.pure _ 5
    · cases x with
      | choose b =>
        cases st.recvChoice with
        | none =>
          apply qb_query; intro r
          cases r with
          | none => exact OracleComp.IsCostBounded.pure _ 4
          | some _ => exact (qb_sample (isQueryBounded_pvwUnifExp _)
              fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
        | some _ => exact OracleComp.IsCostBounded.pure _ 5
      | query | send _ => exact OracleComp.IsCostBounded.pure _ 5
  · exact OracleComp.IsCostBounded.pure _ 5
  · by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ 5
    · simp only [h0, ↓reduceIte]
      cases st.senderMsgs <;> cases st.senderCT <;>
        try exact OracleComp.IsCostBounded.pure _ 5
      dsimp only
      split_ifs <;> try exact OracleComp.IsCostBounded.pure _ 5
      · apply qb_query; intro r
        cases r with
        | none => exact OracleComp.IsCostBounded.pure _ 4
        | some _ =>
          exact qb_sample (isQueryBounded_pvwSampleEncPair ..)
            (fun _ => OracleComp.IsCostBounded.pure _ 0)
      · apply qb_query; intro r
        cases r with
        | none => exact OracleComp.IsCostBounded.pure _ 4
        | some _ =>
          exact qb_sample (isQueryBounded_pvwSampleEncPair ..)
            (fun _ => OracleComp.IsCostBounded.pure _ 0)
  · exact OracleComp.IsCostBounded.pure _ 5
  · split_ifs <;> cases st.recvOut <;> cases st.recvChoice <;>
      exact OracleComp.IsCostBounded.pure _ 5
  · split_ifs; · exact OracleComp.IsCostBounded.pure _ 5
    cases st.recvOut <;> exact OracleComp.IsCostBounded.pure _ 5

/-- `pvwOTProtocol` has constant per-activation call budget `20`. -/
theorem pvwOTProtocol_polyBounded (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    (pvwOTProtocol F d).PolyBounded 20 := by
  have hfcrs : (fcrs 2 (pvwRealCRS F.toPrimeOrderGroupFamily d)).toProtocol.PolyBounded 2 :=
    fcrs_polyBounded fun κ => by
      simp only [Polynomial.eval_ofNat]; exact isQueryBounded_pvwRealCRS ..
  intro κ C; exact (compose_polyBounded (pvwOTHybrid_polyBounded F d) hfcrs κ C).mono (by simp)

private theorem pvwOTSimAt_deliverPK_qb (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) (pk : PVWRecvMsg) (st : PVWSimState) :
    OracleComp.IsQueryBounded
      (((pvwOTSimAt F desc C).handle (.inr (.inl (.deliverPK pk)))).run st) 8 := by
  dsimp only [pvwOTSimAt, StateT.run, queryNet]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ 8
  · simp only [h0, ↓reduceIte]
    cases st.simCT with
    | some _ => exact OracleComp.IsCostBounded.pure _ 8
    | none =>
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]
        by_cases hv : (F.isElem (desc, pk.a) && F.isElem (desc, pk.b)) = true
        · simp only [hv, ↓reduceIte]
          apply qb_query; intro r
          rcases r with _ | (s | ⟨⟩) <;> try exact OracleComp.IsCostBounded.pure _ 7
          dsimp only; by_cases hs : s.senderReady = true
          · simp only [hs, ↓reduceIte]
            apply qb_query; intro _; apply qb_query; intro _; apply qb_query; intro _
            exact qb_sample (isQueryBounded_pvwSampleEncPair ..)
              fun _ => OracleComp.IsCostBounded.pure _ 0
          · simp only [hs]; exact OracleComp.IsCostBounded.pure _ 7
        · simp only [hv]; exact OracleComp.IsCostBounded.pure _ 8
      · simp only [h1, ↓reduceIte]
        apply qb_query; intro r
        rcases r with _ | (s | ⟨⟩) <;> try exact OracleComp.IsCostBounded.pure _ 7
        dsimp only; split_ifs
        · cases st.simPK with
          | some _ =>
            dsimp only; simp only [pure_bind]; split_ifs
            · exact (qb_sample (isQueryBounded_pvwSampleEncPair ..)
                fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
            · exact OracleComp.IsCostBounded.pure _ 7
          | none =>
            dsimp only
            refine (qb_sample (isQueryBounded_pvwUnifExp _) fun _ =>
              qb_sample (isQueryBounded_pvwUnifExp _) fun _ => by
                simp only [pure_bind]; split_ifs
                · exact qb_sample (isQueryBounded_pvwSampleEncPair ..)
                    fun _ => OracleComp.IsCostBounded.pure _ 0
                · exact OracleComp.IsCostBounded.pure _ 4).mono (by omega)
        · exact OracleComp.IsCostBounded.pure _ 7

/-- `pvwOTSim` has constant per-activation call budget `8`. -/
theorem pvwOTSim_polyBounded (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    (pvwOTSim F d).PolyBounded 8 := fun κ C => by
  simp only [Polynomial.eval_ofNat]
  refine ⟨?_, fun q st => ?_⟩
  · dsimp only [pvwOTSim, pvwOTSimAt]; split_ifs
    · exact ((isQueryBounded_pvwUnifExp _).bind fun _ => (isQueryBounded_pvwUnifExp _).bind fun _ =>
        (isQueryBounded_pvwUnifExp _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · exact ((isQueryBounded_pvwUnifExp _).bind fun _ => (isQueryBounded_pvwUnifExp _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  · rcases q with _ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨_, ⟨⟩⟩ | ⟨⟩ <;>
      try exact OracleComp.IsCostBounded.pure _ 8
    · dsimp only [pvwOTSim, pvwOTSimAt, StateT.run, queryNet]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ 8
      · simp only [h1, ↓reduceIte]; cases st.simPK with
        | some _ => exact OracleComp.IsCostBounded.pure _ 8
        | none =>
          apply qb_query; intro r
          rcases r with _ | (s | ⟨⟩) <;> try exact OracleComp.IsCostBounded.pure _ 7
          dsimp only; split_ifs
          · exact (qb_sample (isQueryBounded_pvwUnifExp _) fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by omega)
          · exact (qb_sample (isQueryBounded_pvwUnifExp _) fun _ =>
              qb_sample (isQueryBounded_pvwUnifExp _) fun _ =>
                OracleComp.IsCostBounded.pure _ 0).mono (by omega)
          · exact OracleComp.IsCostBounded.pure _ 7
    · exact pvwOTSimAt_deliverPK_qb F (d κ) C pk st
    · dsimp only [pvwOTSim, pvwOTSimAt, StateT.run, queryNet]
      split_ifs
      · exact OracleComp.IsCostBounded.pure _ 8
      · apply qb_query; intro r
        rcases r with _ | (s | ⟨⟩) <;> try exact OracleComp.IsCostBounded.pure _ 7
        dsimp only; split_ifs
        · cases st.simPK with
          | some _ =>
            dsimp only; simp only [pure_bind]
            apply qb_query; intro _; apply qb_query; intro _
            exact OracleComp.IsCostBounded.pure _ 5
          | none =>
            dsimp only
            refine (qb_sample (isQueryBounded_pvwUnifExp _) fun _ => by
              simp only [pure_bind]
              apply qb_query; intro _; apply qb_query; intro _
              exact OracleComp.IsCostBounded.pure _ 0).mono (by omega)
        · exact OracleComp.IsCostBounded.pure _ 7
      · apply qb_query; intro _; exact OracleComp.IsCostBounded.pure _ 7
      · exact OracleComp.IsCostBounded.pure _ 8
    · dsimp only [pvwOTSim, pvwOTSimAt, StateT.run, queryNet]; split_ifs
      · exact OracleComp.IsCostBounded.pure _ 8
      · apply qb_query; intro _; exact OracleComp.IsCostBounded.pure _ 7

end Cslib.Crypto.Protocols.UC
