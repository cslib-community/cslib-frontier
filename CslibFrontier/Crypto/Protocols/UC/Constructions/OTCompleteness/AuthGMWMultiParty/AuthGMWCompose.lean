/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
-- upstream: candidate
module

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.MultiSession
public import CslibFrontier.Crypto.Protocols.UC.HetMultiSession
public import CslibFrontier.Crypto.Protocols.UC.PairEmbed
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW
public import CslibFrontier.Crypto.Protocols.UC.SFE
public import CslibFrontier.Crypto.Protocols.MPC.CircuitEval
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.Compose
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulRealize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHCom
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWProtocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Layout
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSecurity
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulation

/-!
# Intermediate Synchronous-Barrier Bit-OT UC Composition Steps for Multi-Party Malicious GMW

This module records intermediate call-bounded statistical synchronous-barrier UC composition steps
for `n`-party `fMultiHCom`, `fAuthGMW`, and Boolean-circuit `MaliciousGMW` over pairwise bit OT
(`fot`). These composed realizations inherit `authGMWHybrid`'s and `multiHComHybrid`'s embedded
coordinator-backed synchronous-barrier / broadcast / `C`-branching stand-ins and call-bounded
hybrid parameters (`cap`), so they fall short of a distributed, party-local, circuit-independent
strict-PPT UC realization; GitHub issues `#1212` and `#5285` remain open.

Specifically, we compose:
1. `multiHComHybrid n cap` with pairwise `hCom2ProtocolOfFot (multiHComPairCap n cap)` via
   `realizes_multiHCom_of_hCom2` and `realizes_hCom2_of_fot`, yielding `multiHComProtocolOfFot`
   realizing `fMultiHCom n cap`.
2. `authGMWHybrid n cap` with `multiHComProtocolOfFot n (authGMWMultiCap n cap)` and pairwise
   `hComMulProtocolOfFot (authGMWPairCap cap)` via `Realizes.composeHetFamily_trans`, yielding
   `authGMWProtocolOfFot` realizing `fAuthGMW n cap` (`realizes_authGMW_of_fot_syncBarrier`).
3. `maliciousGMWAuthHybrid n wIn wOut C` with `authGMWProtocol` and with `authGMWProtocolOfFot`
   via `Realizes.compose_trans`, yielding `maliciousGMWProtocolOfHComMul` and
   `maliciousGMWProtocolOfFot` realizing `fsfe (MPC.circuitFunctionality n wIn wOut C)`
   (`realizes_maliciousGMW_of_hComMul_syncBarrier`, `realizes_maliciousGMW_of_fot_syncBarrier`).

## Main definitions

- `HCom2FotNQ`, `HCom2FotNR`, `MultiHComFotNQ`, `MultiHComFotNR`: network query/reply types of
  `hCom2ProtocolOfFot` and `multiHComProtocolOfFot`.
- `multiHComFotPoly`: explicit polynomial call-bound combinator for `multiHComProtocolOfFot`.
- `multiHComProtocolOfFot`: composed `fMultiHCom` protocol over pairwise bit OT (`fot`).
- `AuthGMWFotNQ`, `AuthGMWFotNR`, `authGMWFotSubs`: heterogeneous sub-protocol family for
  composing `authGMWHybrid` down to pairwise bit OT (`fot`).
- `hComMulFotPoly`, `authGMWMultiCapPoly`, `authGMWPairCapPoly`, `authGMWFotPoly`: explicit
  polynomial call-bound combinators for `hComMulProtocolOfFot` and `authGMWProtocolOfFot`.
- `authGMWProtocolOfFot`: composed `fAuthGMW` protocol over pairwise bit OT (`fot`).
- `maliciousGMWProtocolOfHComMul`: composed `MaliciousGMW` protocol over `authGMWProtocol`.
- `maliciousGMWProtocolOfFot`: composed `MaliciousGMW` protocol over pairwise bit OT (`fot`).

## Main statements

- `multiHComProtocolOfFot_polyBounded`: explicit polynomial bound for `multiHComProtocolOfFot`.
- `realizes_multiHCom_of_fot`: `multiHComProtocolOfFot n cap` UC-realizes `fMultiHCom n cap`.
- `authGMWProtocolOfFot_polyBounded`: explicit polynomial bound for `authGMWProtocolOfFot`.
- `realizes_authGMW_of_fot_syncBarrier`: `authGMWProtocolOfFot n cap` UC-realizes `fAuthGMW n cap`
  within the synchronous-barrier `authGMWHybrid` model.
- `maliciousGMWProtocolOfHComMul_polyBounded`: explicit polynomial bound for
  `maliciousGMWProtocolOfHComMul`.
- `realizes_maliciousGMW_of_hComMul_syncBarrier`: `maliciousGMWProtocolOfHComMul` UC-realizes
  `fsfe (MPC.circuitFunctionality n wIn wOut C)` in the `authGMWHybrid` model.
- `maliciousGMWProtocolOfFot_polyBounded`: explicit polynomial bound for
  `maliciousGMWProtocolOfFot`.
- `realizes_maliciousGMW_of_fot_syncBarrier`: `maliciousGMWProtocolOfFot` UC-realizes
  `fsfe (MPC.circuitFunctionality n wIn wOut C)` within the `authGMWHybrid` model.
-/

namespace Cslib.Crypto.Protocols.UC

section AuthGMWCompose

private theorem exists_poly_of_polynomiallyBounded {f : ℕ → ℕ}
    (hf : Cslib.PolynomiallyBounded f) : ∃ p : Polynomial ℕ, ∀ κ, f κ ≤ p.eval κ := by
  rcases hf with ⟨d, hd⟩
  change ∀ᶠ κ in Filter.atTop, f κ ≤ κ ^ d at hd
  rw [Filter.eventually_atTop] at hd
  rcases hd with ⟨K, hK⟩
  let M := (Finset.range K).sup f
  refine ⟨Polynomial.X ^ d + Polynomial.C M, fun κ => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  by_cases hκ : K ≤ κ
  · exact (hK κ hκ).trans (Nat.le_add_right _ _)
  · have hlt : κ ∈ Finset.range K := Finset.mem_range.2 (Nat.lt_of_not_ge hκ)
    exact (Finset.le_sup (f := f) hlt).trans (Nat.le_add_left _ _)

/-! ### Composed `fMultiHCom` over pairwise bit OT (`fot`) -/

/-- Network query type of `hCom2ProtocolOfFot`. -/
public abbrev HCom2FotNQ :=
  MultiNetQ 2 Empty
    (RoutedNetQ 2 HComInput
      (DynNetQ ℕ HCom.HComNetQ
        (RoutedNetQ 2 (OTInput (List Bool))
          (DynNetQ ℕ StringOTNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor)))))

/-- Network reply type of `hCom2ProtocolOfFot`. -/
public abbrev HCom2FotNR :=
  Empty ⊕
    RoutedNetR HComOutput
      (HCom.HComNetR ⊕
        RoutedNetR (OTOutput (List Bool))
          (StringOTNetR ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply))

/-- Network query type of `multiHComProtocolOfFot n`. -/
public abbrev MultiHComFotNQ (n : ℕ) :=
  MultiNetQ (pairCount n) (MultiHComNetQ n) (RoutedNetQ n HComInput HCom2FotNQ)

/-- Network reply type of `multiHComProtocolOfFot`. -/
public abbrev MultiHComFotNR :=
  MultiHComNetR ⊕ RoutedNetR HComOutput HCom2FotNR

/-- Polynomial call-bound combinator for `multiHComProtocolOfFot n cap` given a bound `pCap` on
`cap`. -/
@[expose] public noncomputable def multiHComFotPoly (n : ℕ) (pCap : Polynomial ℕ) : Polynomial ℕ :=
  let pPair := (Polynomial.C n * (Polynomial.X + 1) + 1) * pCap
  let pHCom2 := 6 * ((8 * Polynomial.X + 3) * (16 * pPair + 22 * Polynomial.X + 13)) + 2
  (Polynomial.C (n + 2) + 1) * (Polynomial.C (pairCount n) * pHCom2 + 1) +
    Polynomial.C (pairCount n) * pHCom2

/-- Composed `n`-party `fMultiHCom` protocol realized over pairwise bit OT (`fot`), instantiating
`multiHComHybrid` with `hCom2ProtocolOfFot`. -/
@[expose] public def multiHComProtocolOfFot (n : ℕ) (cap : ℕ → ℕ) :
    Protocol n (MultiHComInput n) (MultiHComOutput n) (MultiHComFotNQ n) MultiHComFotNR :=
  composeFamily (multiHComHybrid n cap) fun e =>
    (hCom2ProtocolOfFot (multiHComPairCap n cap)).embedPair
      (pair0 e) (pair1 e) (pair0_ne_pair1 e)

private theorem multiHComPairCap_polyLe (n : ℕ) {cap : ℕ → ℕ} {pCap : Polynomial ℕ}
    (hcap : ∀ κ, cap κ ≤ pCap.eval κ) :
    ∀ κ, multiHComPairCap n cap κ ≤
      ((Polynomial.C n * (Polynomial.X + 1) + 1) * pCap).eval κ := by
  intro κ
  simp only [multiHComPairCap, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X]
  exact Nat.mul_le_mul (Nat.le_refl _) (hcap κ)

/-- Explicit polynomial bound on `multiHComProtocolOfFot n cap` whenever `cap` is bounded by
`pCap`. -/
public theorem multiHComProtocolOfFot_polyBounded {cap : ℕ → ℕ} {pCap : Polynomial ℕ}
    (hcap : ∀ κ, cap κ ≤ pCap.eval κ) (n : ℕ) :
    (multiHComProtocolOfFot n cap).PolyBounded (multiHComFotPoly n pCap) := by
  have hpPair := multiHComPairCap_polyLe n hcap
  have hSub : ∀ e : Fin (pairCount n),
      ((hCom2ProtocolOfFot (multiHComPairCap n cap)).embedPair
        (pair0 e) (pair1 e) (pair0_ne_pair1 e)).PolyBounded
        (6 * ((8 * Polynomial.X + 3) *
          (16 * ((Polynomial.C n * (Polynomial.X + 1) + 1) * pCap) +
            22 * Polynomial.X + 13)) + 2) :=
    fun e => (hCom2ProtocolOfFot_polyBounded hpPair).embedPair
      (pair0 e) (pair1 e) (pair0_ne_pair1 e)
  exact composeFamily_polyBounded (multiHComHybrid_polyBounded n cap) hSub

/-- `multiHComProtocolOfFot n cap` UC-realizes `fMultiHCom n cap` in the pairwise bit-OT
(`fot`) hybrid model, inheriting `multiHComHybrid`'s broadcast channel and synchronous
global abort semantics. -/
public theorem realizes_multiHCom_of_fot {n : ℕ} {cap : ℕ → ℕ}
    (hcap : Cslib.PolynomiallyBounded cap) :
    Realizes (multiHComProtocolOfFot n cap) (fMultiHCom n cap) := by
  have hPairCap : Cslib.PolynomiallyBounded (multiHComPairCap n cap) :=
    multiHComPairCap_polynomiallyBounded n hcap
  obtain ⟨pCap, hpCap⟩ := exists_poly_of_polynomiallyBounded hcap
  exact realizes_multiHCom_of_hCom2 hcap
    (hCom2ProtocolOfFot (multiHComPairCap n cap))
    (hCom2ProtocolOfFot_polyBounded (multiHComPairCap_polyLe n hpCap))
    (realizes_hCom2_of_fot hPairCap)

/-! ### Composed `fAuthGMW` over pairwise bit OT (`fot`) -/

/-- Sub-protocol network query types for composing `authGMWHybrid n` down to pairwise bit OT
(`fot`). -/
@[expose] public def AuthGMWFotNQ (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (MultiHComFotNQ n)
    fun _ => HetMultiNetQ 2 MulNetQ fun j => RoutedNetQ 2 (HComMulSubIn j) (HComMulFotNQ j)

/-- Sub-protocol network reply types for composing `authGMWHybrid n` down to pairwise bit OT
(`fot`). -/
@[expose] public def AuthGMWFotNR (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases MultiHComFotNR
    fun _ => MulNetR ⊕ (j : Fin 2) × RoutedNetR (HComMulSubOut j) (HComMulFotNR j)

/-- Heterogeneous sub-protocol family instantiating `authGMWHybrid n cap`'s `fMultiHCom` and
pairwise `fHComMul` sessions with their bit-OT (`fot`) realizations. -/
@[expose] public def authGMWFotSubs (n : ℕ) (cap : ℕ → ℕ) :
    (j : Fin (pairCount n + 1)) →
      Protocol n (AuthGMWSubIn n j) (AuthGMWSubOut n j) (AuthGMWFotNQ n j) (AuthGMWFotNR n j) :=
  Fin.cases
    (multiHComProtocolOfFot n (authGMWMultiCap n cap))
    fun e =>
      (hComMulProtocolOfFot (authGMWPairCap cap)).embedPair
        (pair0 e) (pair1 e) (pair0_ne_pair1 e)

/-- Polynomial call-bound combinator for `hComMulProtocolOfFot` given a bound `pCap` on its
capacity parameter. -/
@[expose] public noncomputable def hComMulFotPoly (pCap : Polynomial ℕ) : Polynomial ℕ :=
  let pExt := pCap * (4 * Polynomial.X ^ 2 + 10 * Polynomial.X + 8)
  let pHCom2 := 6 * ((8 * Polynomial.X + 3) *
    (16 * ((2 * Polynomial.X + 1) * pExt) + 22 * Polynomial.X + 13)) + 2
  let pSub := (3 * Polynomial.X + 5) * (pHCom2 + 1) + pHCom2
  ((4 * Polynomial.X + 8) + 1) * (Polynomial.C 2 * pSub + 1) + Polynomial.C 2 * pSub

/-- Polynomial bound combinator for `authGMWMultiCap n cap` given a bound `pCap` on `cap`. -/
@[expose] public noncomputable def authGMWMultiCapPoly (n : ℕ) (pCap : Polynomial ℕ) :
    Polynomial ℕ :=
  ((Polynomial.C n + 2) + 3 * (Polynomial.X + 1) +
    Polynomial.C n * (Polynomial.X + 4) * (Polynomial.X + 1)) * pCap

/-- Polynomial bound combinator for `authGMWPairCap cap` given a bound `pCap` on `cap`. -/
@[expose] public noncomputable def authGMWPairCapPoly (pCap : Polynomial ℕ) : Polynomial ℕ :=
  1 + (8 + 3 * (Polynomial.X + 1) + (Polynomial.X + 4) * (Polynomial.X + 1)) * pCap

/-- Polynomial call-bound combinator for `authGMWProtocolOfFot n cap` given a bound `pCap` on
`cap`. -/
@[expose] public noncomputable def authGMWFotPoly (n : ℕ) (pCap : Polynomial ℕ) : Polynomial ℕ :=
  let pAll := multiHComFotPoly n (authGMWMultiCapPoly n pCap) +
    hComMulFotPoly (authGMWPairCapPoly pCap)
  (Polynomial.C (authGMWHybridBudget n) + 1) * (Polynomial.C (pairCount n + 1) * pAll + 1) +
    Polynomial.C (pairCount n + 1) * pAll

/-- Intermediate synchronous-barrier `n`-party `fAuthGMW` protocol over pairwise bit OT (`fot`),
instantiating `authGMWHybrid` with `multiHComProtocolOfFot` and `hComMulProtocolOfFot`. -/
@[expose] public def authGMWProtocolOfFot (n : ℕ) (cap : ℕ → ℕ) :
    Protocol n (AuthGMWInput n) AuthGMWOutput
      (HetMultiNetQ (pairCount n + 1) (AuthGMWNetQ n)
        fun j => RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWFotNQ n j))
      (AuthGMWNetR ⊕ (j : Fin (pairCount n + 1)) ×
        RoutedNetR (AuthGMWSubOut n j) (AuthGMWFotNR n j)) :=
  composeHetFamily (authGMWHybrid n cap) (authGMWFotSubs n cap)

private theorem authGMWMultiCap_polyLe (n : ℕ) {cap : ℕ → ℕ} {pCap : Polynomial ℕ}
    (hcap : ∀ κ, cap κ ≤ pCap.eval κ) :
    ∀ κ, authGMWMultiCap n cap κ ≤ (authGMWMultiCapPoly n pCap).eval κ := by
  intro κ
  simp only [authGMWMultiCap, authGMWMultiCapPoly, mpGMWMultiStride, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  exact Nat.mul_le_mul (Nat.le_refl _) (hcap κ)

private theorem authGMWPairCap_polyLe {cap : ℕ → ℕ} {pCap : Polynomial ℕ}
    (hcap : ∀ κ, cap κ ≤ pCap.eval κ) :
    ∀ κ, authGMWPairCap cap κ ≤ (authGMWPairCapPoly pCap).eval κ := by
  intro κ
  simp only [authGMWPairCap, authGMWPairCapPoly, mpGMWPairStride, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_ofNat]
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_refl _) (hcap κ)) 1

private theorem authGMWFotSubs_polyBounded {cap : ℕ → ℕ} {pCap : Polynomial ℕ}
    (hcap : ∀ κ, cap κ ≤ pCap.eval κ) (n : ℕ) :
    ∀ j : Fin (pairCount n + 1),
      (authGMWFotSubs n cap j).PolyBounded
        (multiHComFotPoly n (authGMWMultiCapPoly n pCap) +
          hComMulFotPoly (authGMWPairCapPoly pCap)) := by
  intro j
  refine Fin.cases ?_ ?_ j
  · exact (multiHComProtocolOfFot_polyBounded (authGMWMultiCap_polyLe n hcap) n).mono fun κ => by
      conv_rhs => rw [Polynomial.eval_add]
      exact Nat.le_add_right _ _
  · intro e
    exact ((hComMulProtocolOfFot_polyBounded (authGMWPairCap_polyLe hcap)).embedPair
      (pair0 e) (pair1 e) (pair0_ne_pair1 e)).mono fun κ => by
        conv_rhs => rw [Polynomial.eval_add]
        exact Nat.le_add_left _ _

/-- Explicit polynomial bound on `authGMWProtocolOfFot n cap` whenever `cap` is bounded by
`pCap`. -/
public theorem authGMWProtocolOfFot_polyBounded {cap : ℕ → ℕ} {pCap : Polynomial ℕ}
    (hcap : ∀ κ, cap κ ≤ pCap.eval κ) (n : ℕ) :
    (authGMWProtocolOfFot n cap).PolyBounded (authGMWFotPoly n pCap) :=
  composeHetFamily_polyBounded (authGMWHybrid_polyBounded n cap)
    (authGMWFotSubs_polyBounded hcap n)

private def authGMWIdealFamily (n : ℕ) (cap : ℕ → ℕ) :
    (j : Fin (pairCount n + 1)) →
      IdealFunctionality n (AuthGMWSubIn n j) (AuthGMWSubOut n j)
        (AuthGMWSubBackQ n j) (AuthGMWSubBackR n j) :=
  Fin.cases
    (fMultiHCom n (authGMWMultiCap n cap))
    fun e =>
      (fHComMul (authGMWPairCap cap)).embedPair
        (pair0 e) (pair1 e) (pair0_ne_pair1 e)

private theorem authGMWIdealFamily_toProtocol (n : ℕ) (cap : ℕ → ℕ) :
    (fun j => (authGMWIdealFamily n cap j).toProtocol) = authGMWSubFamily n cap := by
  funext j
  refine Fin.cases rfl (fun e => ?_) j
  exact IdealFunctionality.toProtocol_embedPair
    (pair0 e) (pair1 e) (pair0_ne_pair1 e) (fHComMul (authGMWPairCap cap))

private theorem authGMWIdealFamily_polyBounded (n : ℕ) (cap : ℕ → ℕ) :
    ∀ j : Fin (pairCount n + 1), (authGMWIdealFamily n cap j).toProtocol.PolyBounded 1 := by
  intro j
  refine Fin.cases ?_ ?_ j
  · exact (fMultiHCom_polyBounded n (authGMWMultiCap n cap)).mono fun κ => by simp
  · intro e
    change ((fHComMul (authGMWPairCap cap)).embedPair
      (pair0 e) (pair1 e) (pair0_ne_pair1 e)).toProtocol.PolyBounded 1
    rw [IdealFunctionality.toProtocol_embedPair]
    exact (fHComMul_polyBounded (authGMWPairCap cap)).embedPair
      (pair0 e) (pair1 e) (pair0_ne_pair1 e)

private theorem authGMWFotSubs_realizes_ideal {n : ℕ} {cap : ℕ → ℕ}
    (hcap : Cslib.PolynomiallyBounded cap) :
    ∀ j : Fin (pairCount n + 1),
      Realizes (authGMWFotSubs n cap j) (authGMWIdealFamily n cap j) := by
  intro j
  refine Fin.cases ?_ ?_ j
  · exact realizes_multiHCom_of_fot (authGMWMultiCap_polynomiallyBounded n hcap)
  · intro e
    exact Realizes.embedPair (pair0_ne_pair1 e)
      (realizes_hComMul_of_fot (authGMWPairCap_polynomiallyBounded hcap))

/-- Intermediate synchronous-barrier `n`-party UC realization of `fAuthGMW n cap` from
pairwise bit OT (`fot`), composing `realizes_authGMW_of_syncBarrier` with
`realizes_multiHCom_of_fot` and `realizes_hComMul_of_fot`. -/
public theorem realizes_authGMW_of_fot_syncBarrier {n : ℕ} {cap : ℕ → ℕ}
    (hcap : Cslib.PolynomiallyBounded cap) :
    Realizes (authGMWProtocolOfFot n cap) (fAuthGMW n cap) := by
  obtain ⟨pCap, hpCap⟩ := exists_poly_of_polynomiallyBounded hcap
  have hρG :
      Realizes (composeHetFamily (authGMWHybrid n cap)
          fun j => (authGMWIdealFamily n cap j).toProtocol)
        (fAuthGMW n cap) := by
    rw [authGMWIdealFamily_toProtocol]
    exact realizes_authGMW_of_syncBarrier n hcap
  exact Realizes.composeHetFamily_trans
    (authGMWHybrid_polyBounded n cap)
    (authGMWFotSubs_polyBounded hpCap n)
    (authGMWIdealFamily_polyBounded n cap)
    (authGMWFotSubs_realizes_ideal hcap)
    hρG

/-! ### Composed `MaliciousGMW` over `fMultiHCom` + `fHComMul` and over pairwise bit OT -/

private theorem gmwCap_polynomiallyBounded (n wIn wOut : ℕ)
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (n * wIn) (n * wOut)) :
    Cslib.PolynomiallyBounded (gmwCap n wIn wOut C) :=
  ⟨1, Filter.eventually_atTop.2 ⟨gmwCapVal n wIn wOut C, fun κ hκ => by simpa [gmwCap] using hκ⟩⟩

/-- Intermediate synchronous-barrier `n`-party `MaliciousGMW` protocol over `fMultiHCom` and
pairwise `fHComMul`, instantiating `maliciousGMWAuthHybrid` with `authGMWProtocol`. -/
public abbrev maliciousGMWProtocolOfHComMul (n wIn wOut : ℕ)
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (n * wIn) (n * wOut)) :=
  compose (maliciousGMWAuthHybrid n wIn wOut C)
    (authGMWProtocol n (gmwCap n wIn wOut C))

/-- Explicit polynomial bound on `maliciousGMWProtocolOfHComMul n wIn wOut C`. -/
public theorem maliciousGMWProtocolOfHComMul_polyBounded (n wIn wOut : ℕ)
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWProtocolOfHComMul n wIn wOut C).PolyBounded
      ((Polynomial.C (gmwHybridBudget n wIn wOut C) + 1) *
          (Polynomial.C (authGMWProtocolBudget n) + 1) +
        Polynomial.C (authGMWProtocolBudget n)) :=
  compose_polyBounded
    (maliciousGMWAuthHybrid_polyBounded n wIn wOut C)
    (authGMWProtocol_polyBounded n (gmwCap n wIn wOut C))

/-- Intermediate synchronous-barrier `n`-party UC realization of Boolean-circuit `fsfe` from
`fMultiHCom` and pairwise `fHComMul`, composing `realizes_maliciousGMW_in_authGMW` with
`realizes_authGMW_of_syncBarrier`. -/
public theorem realizes_maliciousGMW_of_hComMul_syncBarrier (n wIn wOut : ℕ)
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (n * wIn) (n * wOut)) :
    Realizes (maliciousGMWProtocolOfHComMul n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)) :=
  Realizes.compose_trans
    (maliciousGMWAuthHybrid_polyBounded n wIn wOut C)
    (realizes_authGMW_of_syncBarrier n (gmwCap_polynomiallyBounded n wIn wOut C))
    (realizes_maliciousGMW_in_authGMW n wIn wOut C)

/-- Intermediate synchronous-barrier `n`-party `MaliciousGMW` protocol over pairwise bit OT
(`fot`), instantiating `maliciousGMWAuthHybrid` with `authGMWProtocolOfFot`. -/
public abbrev maliciousGMWProtocolOfFot (n wIn wOut : ℕ)
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (n * wIn) (n * wOut)) :=
  compose (maliciousGMWAuthHybrid n wIn wOut C)
    (authGMWProtocolOfFot n (gmwCap n wIn wOut C))

/-- Explicit polynomial bound on `maliciousGMWProtocolOfFot n wIn wOut C`. -/
public theorem maliciousGMWProtocolOfFot_polyBounded (n wIn wOut : ℕ)
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (n * wIn) (n * wOut)) :
    let pAuth := authGMWFotPoly n (Polynomial.C (gmwCapVal n wIn wOut C))
    (maliciousGMWProtocolOfFot n wIn wOut C).PolyBounded
      ((Polynomial.C (gmwHybridBudget n wIn wOut C) + 1) * (pAuth + 1) + pAuth) :=
  compose_polyBounded
    (maliciousGMWAuthHybrid_polyBounded n wIn wOut C)
    (authGMWProtocolOfFot_polyBounded
      (fun κ => by simp only [gmwCap, Polynomial.eval_C, le_refl]) n)

/-- Intermediate synchronous-barrier `n`-party UC realization of Boolean-circuit `fsfe` from
pairwise bit OT (`fot`), composing `realizes_maliciousGMW_in_authGMW` with
`realizes_authGMW_of_fot_syncBarrier`. -/
public theorem realizes_maliciousGMW_of_fot_syncBarrier (n wIn wOut : ℕ)
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (n * wIn) (n * wOut)) :
    Realizes (maliciousGMWProtocolOfFot n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)) :=
  Realizes.compose_trans
    (maliciousGMWAuthHybrid_polyBounded n wIn wOut C)
    (realizes_authGMW_of_fot_syncBarrier (gmwCap_polynomiallyBounded n wIn wOut C))
    (realizes_maliciousGMW_in_authGMW n wIn wOut C)

end AuthGMWCompose

end Cslib.Crypto.Protocols.UC
