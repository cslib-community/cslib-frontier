/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Primitives.Curves.Ristretto255
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.GapCDHPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.HonestServerReduction
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyAdversary
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Standard-GapCDH Execution-Capped Pull and TypedPush Realizations for Fair-Coin UC OPRF

Completes the standard-assumption `Profile.execCut` realizations in both the pull model and the
`UC.TypedPush` pull-to-push bridge for the fair-coin dyadic `2HashDH` UC OPRF protocol
`oprfRealSampled` and its certified strict-PPT simulator `oprfSimSampled` (already certified by
`isPPT_oprfSimSampled` in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCOPRF/ExecCut/Simulator.lean`), addressing the
standard-assumption sampled-world `Profile.execCut` and registry follow-through of `#24600`.

## Model boundary and scope

* **Assumptions across static corruption sets:** corrupted server (`0 in C`, i.e., `C = {0}` and
  `C = {0, 1}`) is unconditional (statistical dyadic-sampling loss `(5 * q + 1) / 2 ^ k`); the
  both-honest case `C = empty` uses only standard `DecodablePrimeOrderGroupFamily.GapCDH`
  ([KatzLindell2020], Section 12.4.4, p. 434). The corrupted-client honest-server case `C = {1}`
  depends on novel `OneMoreGapDH` and remains open for Part 1 of `#24600`; no theorem here assumes
  `OneMoreGapDH`.
* **Pull-to-push boundary:** embedded pull components only (`ucTypedPushSystem`, not native push
  machines, ITM UC [Canetti2020], or adaptive corruptions), preserving fixed two-party (`Fin 2`),
  single-session, static corruption `C`, local programmable random oracle `fro`, and implicit
  trusted setup `gen`.
* **Fuel and sampling boundaries:** general `Profile.execCut` push lifts keep query/fuel
  hypotheses (`bZ`, `tA`, `ucPullBridgeFuel`) strictly inside `Computational.Close` (never on
  `tgt.Eligible` or `tgt.Tests`); the dummy-adversary lift derives a polynomial-time query bound
  `B` directly from `HasPolyRequestCost`. State-uniform `Machine.IsBounded` fails for
  `oprfRealSampled` (`not_isBounded_oprfRealSampled`) because `oprfROSampled` stores `secParam` in
  `RandomOracleState`, while the ideal `2`-query fuel threshold `ucPullBridgeFuel 1 2 = 7` is
  exact even in the unconditional `C = {0}` regime (`oprfSampled_typedPush_ideal_fuel_sharpness`,
  `not_oprfSampled_typedPush_indistinguishableWithin_lowFuel`).
* **Endpoints:** `Protocol.IsPPT` for `oprfRealSampled` / `foprf` and
  `Computational.BoundedEmulation` are not proved here. All declarations are original library
  formalizations.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.close_oprfSampled_of_gapCDH_of_cost`: pull-model sampled
  closeness without steadiness for `C != {1}` under standard `GapCDH` (unconditional when
  `0 in C`).
* `Cslib.Crypto.Protocols.UC.OPRF.oprfSampled_execCut_witness_of_gapCDH`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfSampled_emulatesOn_execCut_of_gapCDH`: pull-model
  `Computational.Witness` and `Computational.EmulatesOn` into `Computational.Profile.execCut`
  using certified `isPPT_oprfSimSampled` for every policy excluding `{1}` under standard `GapCDH`.
* `Cslib.Crypto.Protocols.UC.OPRF.close_oprfSampled_typedPush_of_gapCDH_of_cost`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfSampled_typedPush_execCut_of_gapCDH`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfSampled_typedPush_dummy_execCut_of_gapCDH`: `UC.TypedPush`
  standard-`GapCDH` sampled realizations (steadiness-free, steady `Profile.execCut` with
  `tgt.Eligible` and `tgt.Tests` independent of fuel, and dummy `Profile.execCut` against bare
  `oprfSimSampled` deriving polynomial-time fuel bound `B` from `HasPolyRequestCost`).
* `Cslib.Crypto.Protocols.UC.OPRF.not_isBounded_oprfRealSampled`: impossibility of state-uniform
  `Machine.IsBounded` for fair-coin `oprfRealSampled`.
* `Cslib.Crypto.Protocols.UC.OPRF.oprfSampled_typedPush_ideal_fuel_sharpness`,
  `Cslib.Crypto.Protocols.UC.OPRF.not_oprfSampled_typedPush_indistinguishableWithin_lowFuel`:
  exact ideal-side `2`-query fuel threshold (`6` vs `7 = ucPullBridgeFuel 1 2`) at `C = {0}` and
  two-sided low-fuel refutation of every one-call `Game.IndistinguishableWithin` bound `< 1`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 12.4.4, p. 434 (`GapCDH`).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.6.3, pp. 454-456 (`2HashDH` / `OPRF1`).
* [S. Jarecki, A. Kiayias, H. Krawczyk][JareckiKiayiasKrawczyk2014] (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.TypedPush (ucTypedPushSystem ucPullBridgeFuel)
open scoped ENNReal NNReal

/-! ### Pull-model standard-GapCDH execution-capped realization -/

section PullGapCDH

variable (F : DecodablePrimeOrderGroupFamily) (dd : Decoder F.encDesc)
  {gen : ℕ → ProbComp F.Desc} {out : ℕ → ℕ}
  {Q R : Type} {control : WordPort Q R}
  {A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) Q R}
  {Z : Environment 2 OPRFInput (OPRFOutput F.Desc) Q R}

private theorem oprfSampled_elemCap_of_cost {draw : Computational.Sampler}
    (hdraw : IsPPTOn encUnary encBits draw)
    {Y : Environment 2 OPRFInput (OPRFOutput F.Desc) (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
      (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))}
    (hy : HasPolyRequestCost (oprfPartyPort F dd) (oprfRealNetPort F dd) Y) :
    ∃ L : ℕ → ℕ, ComputableInPolyTime L encUnary encUnary ∧
      ∀ κ, ∀ z ∈ (draw κ).eval.support, ∀ d m, OPRFElemBoundedAt F d (L κ) m (Y κ z) := by
  obtain ⟨B, hB, hb⟩ := hy
  obtain ⟨cB, dB, hBc⟩ := hB.polyBounded.exists_le
  obtain ⟨cZ, dZ, hZc⟩ := hdraw.length_le
  obtain ⟨cP, dP, hPc⟩ := (polyBounded_oprfReqPayloadLen F dd).exists_le
  let cap (κ : ℕ) : ℕ := cP * (cB * (2 * κ + cZ * (κ + 1) ^ dZ + 3) ^ dB + 1) ^ dP
  refine ⟨cap, by realize_ppt [cap], fun κ z hz d m => ?_⟩
  refine OPRFElemBoundedAt.of_queriesSatisfy
    (ProbOracleComp.QueriesSatisfy.mono (queriesSatisfy_of_cost _ (hb κ z)) fun q hq => ?_)
  let I := oprfExecWire F dd
  have hz' := hZc κ z hz
  have hreq : (I.request q).length ≤ cB * (2 * κ + cZ * (κ + 1) ^ dZ + 3) ^ dB := by
    have h1 := hBc (κ, z)
    have h2 : (encProd encUnary encBits (κ, z)).length + 1 ≤
        2 * κ + cZ * (κ + 1) ^ dZ + 3 := by
      enc_len at hz' ⊢
    exact hq.trans (h1.trans (Nat.mul_le_mul_left cB (Nat.pow_le_pow_left h2 dB)))
  have hlen : oprfExecPayloadLen F q ≤ cap κ := by
    have hdec := oprfExecPayloadLen_decodeQuery_le F dd (I.channel q) (I.request q)
    rw [I.decodeQuery_request] at hdec
    exact hdec.trans ((hPc (I.request q)).trans (Nat.mul_le_mul_left cP
      (Nat.pow_le_pow_left (Nat.add_le_add_right hreq 1) dP)))
  rcases q with _ | (_ | (_ | (⟨_, rq⟩ | rq)))
  · trivial
  · trivial
  · trivial
  · cases rq with
    | hashGroup _ _ =>
      simp only [OPRFQueryElemBound, oprfExecPayloadLen] at hlen ⊢
      omega
    | hashOut _ _ => trivial
  · cases rq with
    | hashGroup _ _ =>
      simp only [OPRFQueryElemBound, oprfExecPayloadLen] at hlen ⊢
      omega
    | hashOut _ _ => trivial

/-- Pull-model sampled distinguishing closeness under request-cost bounds (without steadiness) for
every static corruption set `C != {1}`. Corrupted-server sets (`0 in C`) need no hardness
assumption; `C = empty` uses only standard `DecodablePrimeOrderGroupFamily.GapCDH`
([KatzLindell2020], Section 12.4.4, p. 434). -/
theorem close_oprfSampled_of_gapCDH_of_cost (hgen : IsPPTOn encUnary F.encDesc gen)
    (hout : ComputableInPolyTime out encUnary encUnary)
    (hA : A.IsPPT (oprfRealNetPort F dd) control)
    (ha : AdversaryRequestCostBounded (oprfRealNetPort F dd) control A)
    (C : Finset (Fin 2)) (hC : C ≠ {1})
    (hGap : C = ∅ → F.GapCDH (fun κ => (gen κ).eval))
    (hZ : Z.IsPPT (oprfPartyPort F dd) control)
    (hz : HasPolyRequestCost (oprfPartyPort F dd) control Z) :
    Computational.Close (exec (oprfRealSampled F gen out) A C Z)
      (exec (foprf gen out).toProtocol (compSim (oprfSimSampled F out) A) C Z) := by
  rcases fin2_corruption_cases C with rfl | rfl | h0
  · intro draw hdraw
    have hy := hasPolyRequestCost_absorbAdversary _ _ _ ha ∅ Z hz
    obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost hy hdraw
    obtain ⟨L, hL, hle⟩ := oprfSampled_elemCap_of_cost F dd hdraw hy
    have hcap := (hA.liftAdversary (party := oprfPartyPort F dd)).replyCapOn_of_cost ∅ Z hz
    let rS := Computational.sampled (exec (oprfRealSampled F gen out) A ∅ Z) draw
    let rE := Computational.sampled (exec (oprfReal F gen out) A ∅ Z) draw
    let iE := Computational.sampled
      (exec (foprf gen out).toProtocol (compSim (oprfSim F out) A) ∅ Z) draw
    let iS := Computational.sampled
      (exec (foprf gen out).toProtocol (compSim (oprfSimSampled F out) A) ∅ Z) draw
    have hmid : Negligible fun κ => Game.advantage (rE κ) (iE κ) :=
      negligible_sampled_advantage_oprf_empty_of_gapCDH F dd gen out (fun κ _ => L κ) A Z draw
        (hGap rfl) hgen hdraw hout (hL.comp (.fst _ _))
        (hZ.absorbAdversary_of_reachable hA ∅ hcap) (fun κ d _ z hm => hle κ z hm d _)
    have hneg : Negligible fun κ => (5 * q κ + 1 : ℝ≥0) / 2 ^ κ := by
      have hp : PolynomiallyBounded (fun κ => 5 * q κ + 1) := by fun_prop
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
        hp.negligible_div_two_pow
    have hbound : ∀ κ, Game.advantage (rS κ) (iS κ) ≤
        Game.advantage (rE κ) (iE κ) + (5 * q κ + 1 : ℝ≥0) / 2 ^ κ := fun κ => by
      have hL' : Game.advantage (rS κ) (rE κ) ≤ (2 * q κ + 1 : ℝ≥0) / 2 ^ κ :=
        Game.closeTo_iff_advantage_le.mp <| CloseTo.bind_right (draw κ).eval fun z hm =>
          closeTo_eval_exec_oprfRealSampled F gen out A ∅ Z κ z (hcalls κ z hm)
      have hR' : Game.advantage (iE κ) (iS κ) ≤ (3 * q κ : ℝ≥0) / 2 ^ κ :=
        Game.closeTo_iff_advantage_le.mp <| CloseTo.bind_right (draw κ).eval fun z hm =>
          (closeTo_eval_exec_oprfSimSampled F gen out A ∅ Z κ z (hcalls κ z hm)).symm
      have htri : Game.advantage (rS κ) (iS κ) ≤
          (2 * q κ + 1 : ℝ≥0) / 2 ^ κ + Game.advantage (rE κ) (iE κ) + (3 * q κ : ℝ≥0) / 2 ^ κ := by
        game_trans [rE κ, iE κ] using [hL', le_rfl, hR']
      exact htri.trans_eq (by ring)
    negligible using hbound
  · exact absurd rfl hC
  · exact close_oprfSampled_of_oneMoreGapDH_of_cost F dd hgen hout hA ha C
      (fun hn => (hn h0).elim) hZ hz

/-- Pull-model `Computational.Witness` into `Computational.Profile.execCut` using the certified
strict-PPT fair-coin simulator `oprfSimSampled` (`isPPT_oprfSimSampled`) for every static
corruption policy `scope` excluding `{1}` (`empty`, `{0}`, `{0, 1}`). Requires standard
`DecodablePrimeOrderGroupFamily.GapCDH` only when `scope empty` holds. -/
theorem oprfSampled_execCut_witness_of_gapCDH (hgen : IsPPTOn encUnary F.encDesc gen)
    (hout : ComputableInPolyTime out encUnary encUnary) (control : WordPort Q R)
    (scope : Finset (Fin 2) → Prop) (hscope : ¬ scope {1})
    (hGap : scope ∅ → F.GapCDH (fun κ => (gen κ).eval))
    (ha : SteadyAdversaryAdmissible (oprfRealNetPort F dd) control A) :
    Computational.Witness (oprfPartyPort F dd) control (oprfExecCutSource F dd control scope)
      (Computational.Profile.execCut (oprfPartyPort F dd) (oprfBackPort F dd) control
        (foprf gen out).toProtocol)
      (oprfRealSampled F gen out) (foprf gen out).toProtocol A
      (compSim (oprfSimSampled F out) A) :=
  let ⟨cert, _⟩ := ha.steady
  ⟨⟨ha.isPPT_compSim (isPPT_oprfSimSampled F dd hout), trivial⟩,
    fun C _ ⟨hZ, _, hz⟩ =>
      ⟨hZ, execCap_oprfSimSampled F dd hgen hout ⟨cert⟩ ha.requestCostBounded C hz⟩,
    fun C _ ⟨hZ, hc, hz⟩ => close_oprfSampled_of_gapCDH_of_cost F dd hgen hout ⟨cert⟩
      ha.requestCostBounded C (fun h => hscope (h ▸ hc)) (fun h => hGap (h ▸ hc)) hZ hz⟩

/-- Pull-model `Computational.EmulatesOn` into `Computational.Profile.execCut` for fair-coin
`oprfRealSampled` realizing `foprf` with the certified strict-PPT simulator `oprfSimSampled`
against steady adversaries and request-cost-bounded testers under any static corruption policy
excluding `{1}` (`empty`, `{0}`, `{0, 1}`). Uses standard `GapCDH` only when `scope empty`. -/
theorem oprfSampled_emulatesOn_execCut_of_gapCDH (hgen : IsPPTOn encUnary F.encDesc gen)
    (hout : ComputableInPolyTime out encUnary encUnary) (control : WordPort Q R)
    (scope : Finset (Fin 2) → Prop) (hscope : ¬ scope {1})
    (hGap : scope ∅ → F.GapCDH (fun κ => (gen κ).eval)) :
    Computational.EmulatesOn (oprfPartyPort F dd) control (oprfExecCutSource F dd control scope)
      (Computational.Profile.execCut (oprfPartyPort F dd) (oprfBackPort F dd) control
        (foprf gen out).toProtocol)
      (oprfRealSampled F gen out) (foprf gen out).toProtocol :=
  fun A ha => ⟨compSim (oprfSimSampled F out) A,
    oprfSampled_execCut_witness_of_gapCDH F dd hgen hout control scope hscope hGap ha.2⟩

end PullGapCDH

private theorem oprfSimSampled_extQB (F : DecodablePrimeOrderGroupFamily) (out : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (oprfSimSampled F out κ C).IsExtQueryBounded 2 :=
  oprfSimSampledHandle_isQueryBounded F out κ C

/-! ### `UC.TypedPush` standard-GapCDH execution-capped realizations -/

section TypedPushGapCDH

variable (F : DecodablePrimeOrderGroupFamily) (dd : Decoder F.encDesc)
  {gen : ℕ → ProbComp F.Desc} {out : ℕ → ℕ}
  (hgen : IsPPTOn encUnary F.encDesc gen) (hout : ComputableInPolyTime out encUnary encUnary)
  {Q R : Type} (control : WordPort Q R)
  {A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) Q R}
include hgen hout

/-- Steadiness-free `UC.TypedPush` sampled closeness lift under standard `GapCDH` for `C != {1}`
(unconditional when `0 in C`), lifting `close_oprfSampled_of_gapCDH_of_cost` at fuel
`ucPullBridgeFuel (bZ k z) (2 * tA k)`. -/
theorem close_oprfSampled_typedPush_of_gapCDH_of_cost
    {Z : Environment 2 OPRFInput (OPRFOutput F.Desc) Q R}
    (hA : A.IsPPT (oprfRealNetPort F dd) control)
    (ha : AdversaryRequestCostBounded (oprfRealNetPort F dd) control A)
    (C : Finset (Fin 2)) (hC : C ≠ {1})
    (hGap : C = ∅ → F.GapCDH (fun κ => (gen κ).eval))
    (hZ : Z.IsPPT (oprfPartyPort F dd) control)
    (hz : HasPolyRequestCost (oprfPartyPort F dd) control Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hqZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hqA : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (2 * tA κ) ≤ fuel κ z) :
    Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem (oprfRealSampled F gen out) A C Z κ) z
        (fuel κ z))
      (fun κ z => TypedPush.exec (ucTypedPushSystem (foprf gen out).toProtocol
        (compSim (oprfSimSampled F out) A) C Z κ) z (fuel κ z)) :=
  TypedPush.typedPush_of_close
    (close_oprfSampled_of_gapCDH_of_cost F dd hgen hout hA ha C hC hGap hZ hz) hqZ hqA
    (fun κ => by
      have h := (hqA κ).comp (oprfSimSampled_extQB F out κ C)
      rw [Nat.mul_comm] at h
      exact h)
    (fun κ z => (TypedPush.ucPullBridgeFuel_mono le_rfl (by omega)).trans (hfuel κ z)) hfuel

/-- `UC.TypedPush` `Profile.execCut` realization for fair-coin `oprfRealSampled` and certified
strict-PPT `compSim (oprfSimSampled F out) A` under any static corruption policy excluding `{1}`
(`empty`, `{0}`, `{0, 1}`). Uses standard `GapCDH` only when `scope empty`, exposing
`tgt.Eligible` and `tgt.Tests` with query and fuel hypotheses strictly inside
`Computational.Close`. -/
theorem oprfSampled_typedPush_execCut_of_gapCDH (scope : Finset (Fin 2) → Prop)
    (hscope : ¬ scope {1}) (hGap : scope ∅ → F.GapCDH (fun κ => (gen κ).eval))
    (ha : SteadyAdversaryAdmissible (oprfRealNetPort F dd) control A) :
    let tgt := Computational.Profile.execCut (oprfPartyPort F dd) (oprfBackPort F dd) control
      (foprf gen out).toProtocol
    let S := compSim (oprfSimSampled F out) A
    tgt.Eligible control S ∧ ∀ C Z,
      (oprfExecCutSource F dd control scope).Tests (oprfPartyPort F dd) control A C Z →
      tgt.Tests (oprfPartyPort F dd) control S C Z ∧ ∀ {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
      (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
      (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
      (∀ κ z, ucPullBridgeFuel (bZ κ z) (2 * tA κ) ≤ fuel κ z) →
      Computational.Close
        (fun κ z => TypedPush.exec (ucTypedPushSystem (oprfRealSampled F gen out) A C Z κ) z
          (fuel κ z))
        (fun κ z => TypedPush.exec (ucTypedPushSystem (foprf gen out).toProtocol S C Z κ) z
          (fuel κ z)) := by
  have hw := oprfSampled_execCut_witness_of_gapCDH F dd hgen hout control scope hscope hGap ha
  exact ⟨hw.eligible, fun C Z hT => ⟨hw.carry C Z hT, fun hqZ hqA hfuel =>
    TypedPush.typedPush_of_close (hw.close C Z hT) hqZ hqA
      (fun κ => by
        have h := (hqA κ).comp (oprfSimSampled_extQB F out κ C)
        rw [Nat.mul_comm] at h
        exact h)
      (fun κ z => (TypedPush.ucPullBridgeFuel_mono le_rfl (by omega)).trans (hfuel κ z)) hfuel⟩⟩

/-- Dummy-adversary `UC.TypedPush` `Profile.execCut` realization directly against bare certified
strict-PPT `oprfSimSampled` for `C != {1}` (standard `GapCDH` only at `C = empty`; unconditional
when `0 in C`). Exposes `tgt.Eligible` and `tgt.Tests` outside any fuel premise and derives a
polynomial-time query bound `B` directly from `HasPolyRequestCost`. -/
theorem oprfSampled_typedPush_dummy_execCut_of_gapCDH (C : Finset (Fin 2)) (hC : C ≠ {1})
    (hGap : C = ∅ → F.GapCDH (fun κ => (gen κ).eval))
    {Z : Environment 2 OPRFInput (OPRFOutput F.Desc)
      (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
      (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))}
    (hZ : Z.IsPPT (oprfPartyPort F dd) (oprfRealNetPort F dd))
    (hz : HasPolyRequestCost (oprfPartyPort F dd) (oprfRealNetPort F dd) Z) :
    let tgt := Computational.Profile.execCut (oprfPartyPort F dd) (oprfBackPort F dd)
      (oprfRealNetPort F dd) (foprf gen out).toProtocol
    tgt.Eligible (oprfRealNetPort F dd) (oprfSimSampled F out) ∧
      tgt.Tests (oprfPartyPort F dd) (oprfRealNetPort F dd) (oprfSimSampled F out) C Z ∧
      ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ {fuel : ℕ → List Bool → ℕ}, (∀ κ z, ucPullBridgeFuel (B (κ, z)) 2 ≤ fuel κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec (ucTypedPushSystem (oprfRealSampled F gen out)
              (dummyAdversary 2 _ _) C Z κ) z (fuel κ z))
            (fun κ z => TypedPush.exec (ucTypedPushSystem (foprf gen out).toProtocol
              (oprfSimSampled F out) C Z κ) z (fuel κ z)) := by
  have hS := isPPT_oprfSimSampled F dd hout
  obtain ⟨B, hB, hb⟩ := hz
  have hqZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (B (κ, z)) := fun κ z =>
    (hb κ z).of_le fun q => by
      cases q with
      | inl _ => exact le_rfl
      | inr _ => exact Nat.le_add_left 1 _
  have hcl := (close_oprfSampled_of_gapCDH_of_cost F dd hgen hout
    (Adversary.isPPT_dummyAdversary 2 (oprfRealNetPort F dd))
    (steadyAdversaryAdmissible_dummy 2 (oprfRealNetPort F dd)).requestCostBounded
    C hC hGap hZ ⟨B, hB, hb⟩).trans (Computational.Close.of_eval_eq fun κ z => by
      rw [exec_compSim, absorbAdversary_dummy])
  have hpcap : Computational.ProtocolCap (oprfPartyPort F dd) (oprfBackPort F dd)
      (foprf gen out).toProtocol (oprfSimSampled F out) C Z :=
    protocolCap_foprf F dd hgen hout C (B := fun p => 2 * B p) (by fun_prop) fun κ z =>
      Machine.isExtQueryBounded_link
        (Machine.isExtQueryBounded_liftRight (partySpec 2 OPRFInput (OPRFOutput F.Desc))
          (show (oprfSimSampled F out κ C).IsExtQueryBounded 2 from
            oprfSimSampledHandle_isQueryBounded F out κ C)) (hqZ κ z)
  exact ⟨⟨hS, trivial⟩,
    ⟨hZ, (hS.liftAdversary (party := oprfPartyPort F dd)).replyCapOn_of_cost C Z ⟨B, hB, hb⟩,
      hpcap⟩,
    B, hB, fun hfuel => TypedPush.typedPush_of_close hcl hqZ
      (fun _ => Machine.isExtQueryBounded_id _)
      (fun κ => oprfSimSampledHandle_isQueryBounded F out κ C)
      (fun κ z => (TypedPush.ucPullBridgeFuel_mono le_rfl (by omega)).trans (hfuel κ z)) hfuel⟩

end TypedPushGapCDH

/-! ### Sampling-budget impossibility and ideal-side fuel sharpness -/

section Boundaries

/-- Fair-coin `oprfRealSampled` is never state-uniformly `Machine.IsBounded B`: an unreachable
`RandomOracleState` with `secParam = B + 1` makes a fresh `hashGroup` backdoor query draw
`B + 1 + (encNat (F.order d)).length > B` fair bits. -/
theorem not_isBounded_oprfRealSampled (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (B : ℕ) :
    ¬ (oprfRealSampled F gen outBits κ C).IsBounded B := by
  intro hb
  obtain ⟨d, _⟩ := (gen κ).eval.support_nonempty
  have hbits : ∀ n m, (BitString.sampleList n).IsQueryBounded m → n ≤ m := by
    intro n
    induction n with
    | zero => exact fun _ _ => Nat.zero_le _
    | succ n ih =>
      intro m hm
      simp only [BitString.sampleList, ProbComp.uniform, ProbComp.unifFin,
        PFunctor.FreeM.map_eq_map, bind_map_left, OracleComp.query] at hm
      obtain ⟨hpos, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hm
      have hrec := hcont 0
      simp only [PFunctor.FreeM.pure_bind, bind_pure_comp, OracleComp.isCostBounded_map_iff] at hrec
      have hle := ih (m - 1) hrec
      omega
  let M₁ := hybridWrap (NQ := RoutedNetQ 2 (OPRFROQuery F) (OPRFROQuery F))
    (NR := RoutedNetR OPRFROValue OPRFROValue) (oprfHybridSampled F gen κ C)
  let P := (oprfROSampled F outBits).toProtocol κ C
  let M₂ := corruptRouter C P
  let sH : M₁.State := ({ desc := d, key := 0 } : OPRFProtoState F)
  let sP : P.State :=
    ({ secParam := B + 1, cache := [] } : RandomOracleState (OPRFROQuery F) OPRFROValue)
  have h1 : (Machine.closeProgram
      (Equiv.prodAssoc _ _ _ <$>
        M₂.runFrom ((M₁.handle (.inr (.inr (.inr (.hashGroup d []))))).run sH) sP)).IsQueryBounded
      B :=
    Machine.isQueryBounded_closeProgram (hb.2 (.inr (.inr (.inr (.hashGroup d [])))) (sH, sP))
  simp only [Machine.closeProgram_map, OracleComp.isCostBounded_map_iff] at h1
  have h2 := (congrArg (fun p => (Machine.closeProgram (M₂.runFrom p sP)).IsQueryBounded B)
    (hybridWrap_handle_inr_inr (NQ := RoutedNetQ 2 (OPRFROQuery F) (OPRFROQuery F))
      (NR := RoutedNetR OPRFROValue OPRFROValue)
      (oprfHybridSampled F gen κ C) (.inr (.hashGroup d [])) sH)).mp h1
  have h3 := (congrArg (fun p => (Machine.closeProgram p).IsQueryBounded B)
    (Machine.runFrom_map M₂ _ _ sP)).mp h2
  simp only [Machine.closeProgram_map, OracleComp.isCostBounded_map_iff] at h3
  have h4 := (congrArg (fun p => (Machine.closeProgram p).IsQueryBounded B)
    (Machine.runFrom_query M₂ (.inr (.inr (.hashGroup d []))) sP)).mp h3
  change (Machine.closeProgram
    (((Sum.inr : OPRFROValue → RoutedNetR OPRFROValue OPRFROValue) <$>
      (P.handle (.inr (.hashGroup d [])))).run sP)).IsQueryBounded B at h4
  rw [StateT.run_map] at h4
  simp only [Machine.closeProgram_map, OracleComp.isCostBounded_map_iff] at h4
  have h5 : (Machine.closeProgram (ProbOracleComp.sample
      (evalRandomOracle (oprfROSampleDyadic F outBits) (.hashGroup d [])
        { secParam := B + 1, cache := [] }))).IsQueryBounded B := h4
  rw [Machine.closeProgram_sample] at h5
  simp only [evalRandomOracle, StateT.run, Cslib.memoize_nil, oprfROSampleDyadic,
    sampleUnitElemSampled, bind_pure_comp, PrimeOrderGroupFamily.sampleNonzeroExp,
    ProbComp.sampleModNat, ProbComp.sampleBinaryNat, OracleComp.isCostBounded_map_iff] at h5
  exact absurd (hbits _ B h5) (by omega)

private theorem eval_runFrom_two_of_proto_query {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ)
    (ts : TypedPush.SchedulerState (TypedPush.ucEnvSig n In Out AdvQ AdvR)
      (TypedPush.ucNodeSig n In Out NetQ NetR AdvQ AdvR))
    (st : TypedPush.SystemState (ucTypedPushSystem π A C Z κ)) (rq : RoutedNetQ n In NetQ)
    (ho : ts.output = none) (ht : ts.token = .node .proto ⟨.netQuery, rq⟩) (hh : ts.halted = ∅) :
    (TypedPush.runFrom (ucTypedPushSystem π A C Z κ) 2 ts st).eval.map (fun x => x.1.output) =
      PMF.pure none := by
  rcases (⟨_, rfl⟩ : ∃ p : ProbComp (RoutedNetR Out NetR ×
      ((ucTypedPushSystem π A C Z κ).comp .proto).State),
    ((ucTypedPushSystem π A C Z κ).comp .proto).handle ⟨.netQuery, rq⟩ (st.node .proto) =
      p >>= fun y => pure (.emit .netReply y.1, y.2)) with ⟨p, hp⟩
  rw [TypedPush.runFrom_succ_node _ 1 ho ht (by simp [hh]), hp, bind_assoc, ProbComp.eval_bind,
    PMF.map_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure none) fun y _ => ?_).trans
    (PMF.bind_const _ _)
  rw [pure_bind, TypedPush.runFrom_succ_node (ucTypedPushSystem π A C Z κ) 0
      (ts := TypedPush.SchedulerState.stepNode _ .proto ts (.emit .netReply y.1))
      (i := .adv) (input := ⟨.netReply, y.1⟩) ho rfl
      (by simp [TypedPush.SchedulerState.stepNode, hh]),
    ProbComp.eval_bind, PMF.map_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure none) fun ⟨outA, _⟩ _ => ?_).trans
    (PMF.bind_const _ _)
  cases outA with
  | halt => simp [TypedPush.runFrom_zero, TypedPush.SchedulerState.stepNode, ho]
  | yield => simp [TypedPush.runFrom_zero, TypedPush.SchedulerState.stepNode, ho]
  | emit _ _ => simp [TypedPush.runFrom_zero, TypedPush.SchedulerState.stepNode, ho]

private theorem eval_run_oprfSimSampled_hashOut_six (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (κ : ℕ) (w z : List Bool)
    (hw : ∀ d ∈ (gen κ).eval.support, F.isElem (d, w) = true) :
    (TypedPush.run (ucTypedPushSystem (foprf gen outBits).toProtocol (oprfSimSampled F outBits) C
      (TypedPush.pushProbeEnv (n := 2) (In := OPRFInput) (Out := OPRFOutput F.Desc)
        (AdvR := RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))
        (.inr (.inr (.inr (.hashOut [] w))))) κ) z 6).eval = PMF.pure none := by
  let q : RoutedNetQ 2 OPRFInput (OPRFRealNetQ F) := .inr (.inr (.inr (.hashOut [] w)))
  let Z := TypedPush.pushProbeEnv (n := 2) (In := OPRFInput) (Out := OPRFOutput F.Desc)
    (AdvR := RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)) q
  let S := ucTypedPushSystem (foprf gen outBits).toProtocol (oprfSimSampled F outBits) C Z κ
  refine TypedPush.eval_run_ucTypedPushSystem_eq_pure_of_init fun sA hsA sP hsP => ?_
  have hsA' : sA = ({ secParam := κ } : OPRFSimState F) :=
    (PMF.mem_support_pure_iff (α := OPRFSimState F) _ _).mp hsA
  subst hsA'
  supp_cases hsP [IdealFunctionality.toProtocol, foprf] with ⟨d, hd, rfl⟩
  let s₀ : OPRFState F.Desc :=
    { secParam := κ, param := d,
      serverCorrupt := decide ((0 : Fin 2) ∈ C), clientCorrupt := decide ((1 : Fin 2) ∈ C) }
  rw [ProbComp.eval_map,
    TypedPush.runFrom_succ_env_of_pure S 5 (d := .start z) (out := .emit .advQuery q) rfl rfl rfl,
    TypedPush.runFrom_succ_node_of_pure S 4 (i := .adv) (input := ⟨.advQuery, q⟩)
      (out := .emit .netQuery (.inr .status)) rfl rfl (Finset.notMem_empty _) rfl,
    TypedPush.runFrom_succ_node_of_pure S 3 (i := .proto) (input := ⟨.netQuery, .inr .status⟩)
      (out := .emit .netReply (.inr (.status s₀.toStatus))) (s' := s₀) rfl rfl
      (Finset.notMem_empty _) rfl,
    TypedPush.runFrom_succ_node S 2 (i := .adv) (input := ⟨.netReply, .inr (.status s₀.toStatus)⟩)
      rfl rfl (Finset.notMem_empty _), ProbComp.eval_bind, PMF.map_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure none) fun o ho => ?_).trans
    (PMF.bind_const _ _)
  have ho' : o ∈ (TypedPush.ucAdvAction <$> UC.advance (do
      let c₀ ← simInitCoreSampled F κ s₀.toStatus { secParam := κ }
      if F.encDesc c₀.desc == F.encDesc s₀.toStatus.param then
        let c₁ ← simSyncBlindedSampled F κ C s₀.toStatus c₀
        let (r, c₂) ← (do
          let (v, c') ← simHandleROSampled F outBits κ C (.hashOut [] w) c₁
          pure ((.inr (.inr (.inr v)) :
            RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)), c'))
        pure (r, ({ secParam := κ, core := some c₂ } : OPRFSimState F))
      else pure ((.inr (.inr (.inr (.digest 0))) :
        RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)), { secParam := κ }))).eval.support := ho
  simp only [simInitCoreSampled, bind_assoc, pure_bind, UC.advance_sample_bind, map_bind,
    ProbComp.eval_bind] at ho'
  obtain ⟨k, _, ho₁⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho'
  simp only [s₀, OPRFState.toStatus, Option.isSome_none, beq_self_eq_true, ↓reduceIte,
    simSyncBlindedSampled, h0, h1, not_false_eq_true, and_self, Bool.false_eq_true,
    simHandleROSampled, List.lookup, eq_true (hw d hd), simEnsureH1Sampled, bind_assoc, pure_bind,
    UC.advance_sample_bind, map_bind, ProbComp.eval_bind] at ho₁
  obtain ⟨sw, _, ho₂⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho₁
  dsimp only [queryNet, ProbOracleComp.query] at ho₂
  rw [← PFunctor.FreeM.bind_eq_bind, UC.advance_query] at ho₂
  simp only [map_pure, TypedPush.ucAdvAction, ProbComp.eval_pure] at ho₂
  have ho_eq := (PMF.mem_support_pure_iff _ _).mp ho₂
  subst ho_eq
  exact eval_runFrom_two_of_proto_query _ _ C _ κ _ _ _ rfl rfl rfl

/-- **Exact ideal-side (and equal-fuel) sharpness (`6` vs `7 = ucPullBridgeFuel 1 2`):** at
`C = {0}` (the unconditional corrupted-server regime), `oprfSimSampled` issues `status` and
`offlineEval` on `hashOut [] w` whenever `w` is a valid group element on every supported
descriptor, timing out with probability `1` at fuel `6` and `0` at fuel `7` (giving advantage `1`
for every `fuel1 >= 5`, including equal fuel `6`). -/
theorem oprfSampled_typedPush_ideal_fuel_sharpness (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (w z : List Bool)
    (hw : ∀ d ∈ (gen κ).eval.support, F.isElem (d, w) = true)
    {fuel₁ : ℕ} (hfuel₁ : ucPullBridgeFuel 1 1 ≤ fuel₁) :
    let Z := TypedPush.pushProbeEnv (n := 2) (In := OPRFInput) (Out := OPRFOutput F.Desc)
      (AdvR := RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))
      (.inr (.inr (.inr (.hashOut [] w))))
    let R := ucTypedPushSystem (oprfRealSampled F gen outBits) (dummyAdversary 2 _ _) {0} Z κ
    let I := ucTypedPushSystem (foprf gen outBits).toProtocol (oprfSimSampled F outBits) {0} Z κ
    (TypedPush.run I z 6).eval none = 1 ∧ (TypedPush.run I z 7).eval none = 0 ∧
      Game.advantage (TypedPush.exec R z fuel₁).eval (TypedPush.exec I z 6).eval = 1 := by
  intro Z R I
  have hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  have h6 := eval_run_oprfSimSampled_hashOut_six F gen outBits
    (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)))
    (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))) κ w z hw
  refine ⟨by simp [I, Z, h6], TypedPush.eval_run_ucTypedPushSystem_none_eq_zero _
    (oprfSimSampled F outBits) {0} Z κ z hZ
    (oprfSimSampledHandle_isQueryBounded F outBits κ {0}) (by decide), ?_⟩
  rw [TypedPush.eval_exec_ucTypedPushSystem _ (dummyAdversary 2 _ _) {0} Z κ z hZ
      (Machine.isExtQueryBounded_id _) hfuel₁,
    TypedPush.eval_exec I z 6, h6, PMF.pure_map, Option.getD_none,
    TypedPush.eval_exec_pushProbeEnv]
  simp [Game.advantage, Game.succProbability]

/-- Two-sided low-fuel refutation: under-fueling either side below its `bZ = 1` threshold while
the other meets its own (including equal fuel `5` or `6` when `hw` supplies a supported group
element word) refutes every one-call `Game.IndistinguishableWithin` bound `eps k 1 < 1`. -/
theorem not_oprfSampled_typedPush_indistinguishableWithin_lowFuel
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    {fuel₁ fuel₂ κ : ℕ}
    (hw : ucPullBridgeFuel 1 1 ≤ fuel₁ ∧ fuel₂ ≤ 6 →
      ∃ w, ∀ d ∈ (gen κ).eval.support, F.isElem (d, w) = true)
    (hfuel : (fuel₁ ≤ 4 ∧ ucPullBridgeFuel 1 2 ≤ fuel₂) ∨
      (ucPullBridgeFuel 1 1 ≤ fuel₁ ∧ fuel₂ ≤ 6))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ε κ 1 < 1) :
    ¬ Game.IndistinguishableWithin
      (TypedPush.ucTypedPushGame (oprfRealSampled F gen outBits) (dummyAdversary 2 _ _)
        fun _ _ => fuel₁)
      (TypedPush.ucTypedPushGame (foprf gen outBits).toProtocol (oprfSimSampled F outBits)
        fun _ _ => fuel₂)
      ucWithinCalls ε := by
  intro h
  have hadv : Game.advantage (PMF.pure false) (PMF.pure true) = 1 := by
    simp [Game.advantage, Game.succProbability]
  have hprobe (q : RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) :
      let Z := TypedPush.pushProbeEnv (n := 2) (In := OPRFInput) (Out := OPRFOutput F.Desc)
        (AdvR := RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)) q
      ProbOracleComp.IsQueryBounded (Z κ []) 1 ∧
        Game.advantage
          (TypedPush.exec (ucTypedPushSystem (oprfRealSampled F gen outBits)
            (dummyAdversary 2 _ _) {0} Z κ) [] fuel₁).eval
          (TypedPush.exec (ucTypedPushSystem (foprf gen outBits).toProtocol
            (oprfSimSampled F outBits) {0} Z κ) [] fuel₂).eval ≤ ε κ 1 := by
    intro Z
    refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _), ?_⟩
    simpa only [TypedPush.ucTypedPushGame, TypedPush.typedPushGame] using
      h κ 1 ⟨{0}, Z, []⟩ ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _))
  rcases hfuel with ⟨hf₁, hf₂⟩ | ⟨hf₁, hf₂⟩
  · obtain ⟨hqExt, hle⟩ := hprobe (.inr (.inl .readParams))
    have h4 := TypedPush.eval_run_typedPush_pushProbeEnv_four (oprfRealSampled F gen outBits)
      {0} (.inr (.inl .readParams)) κ []
    rw [TypedPush.eval_exec, TypedPush.eval_run_eq_pure_none_of_le _ [] hf₁ h4, PMF.pure_map,
      Option.getD_none, TypedPush.eval_exec_ucTypedPushSystem _ (oprfSimSampled F outBits) {0} _
        κ [] hqExt (oprfSimSampledHandle_isQueryBounded F outBits κ {0}) hf₂,
      TypedPush.eval_exec_pushProbeEnv, hadv] at hle
    exact hε.not_ge hle
  · obtain ⟨w, hwf⟩ := hw ⟨hf₁, hf₂⟩
    obtain ⟨hqExt, hle⟩ := hprobe (.inr (.inr (.inr (.hashOut [] w))))
    have h6 := eval_run_oprfSimSampled_hashOut_six F gen outBits
      (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)))
      (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))) κ w [] hwf
    rw [TypedPush.eval_exec_ucTypedPushSystem _ (dummyAdversary 2 _ _) {0} _ κ [] hqExt
        (Machine.isExtQueryBounded_id _) hf₁,
      TypedPush.eval_exec, TypedPush.eval_run_eq_pure_none_of_le _ [] hf₂ h6, PMF.pure_map,
      Option.getD_none, TypedPush.eval_exec_pushProbeEnv, Game.advantage_comm, hadv] at hle
    exact hε.not_ge hle

end Boundaries

/-! ### Closed inline non-vacuity and boundary witnesses on `ristretto255` -/

section Witnesses

private abbrev rF := ristretto255DecodableGroupFamily
private noncomputable abbrev rParty := oprfPartyPort rF Decoder.unit
private noncomputable abbrev rReal := oprfRealNetPort rF Decoder.unit
private noncomputable abbrev rBack := oprfBackPort rF Decoder.unit
private noncomputable abbrev rGen : ℕ → ProbComp rF.Desc := fun _ => pure ()
private abbrev rOut : ℕ → ℕ := fun κ => κ + 2
private abbrev rQ0 : RoutedNetQ 2 OPRFInput (OPRFRealNetQ rF) := .inr (.inl .readParams)
private noncomputable abbrev rProbe :
    Environment 2 OPRFInput (OPRFOutput rF.Desc)
      (RoutedNetQ 2 OPRFInput (OPRFRealNetQ rF))
      (RoutedNetR (OPRFOutput rF.Desc) (OPRFRealNetR rF)) :=
  TypedPush.pushProbeEnv rQ0

private theorem rGen_ppt : IsPPTOn encUnary rF.encDesc rGen :=
  (ComputableInPolyTime.const ()).isPPTOn

private theorem rOut_pt : ComputableInPolyTime rOut encUnary encUnary := by
  realize_ppt [rOut]

private theorem rProbe_ppt : rProbe.IsPPT rParty rReal :=
  (((WordInterface.exec rParty rReal).isOraclePPTOn_lowerWith_query (input := encEnvParam)
    (query := fun _ => .inr rQ0) (limit := EnvParam.replyBound) (.const (Sum.inr ()))
    (.const ((WordInterface.exec rParty rReal).request (.inr rQ0))) (by fun_prop)).map
    (f := fun _ => true) (.const true)).of_eq fun _ => by
      simp only [rProbe, TypedPush.pushProbeEnv, queryAdv, ProbOracleComp.lowerWith_map,
        Functor.map_map]

private theorem rProbe_cost : HasPolyRequestCost rParty rReal rProbe :=
  ⟨fun _ => (rReal.query rQ0).length + 1, .const _, fun _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)⟩

private theorem rProbe_ext (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (rProbe κ z) 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)

-- Closed witness on `ristretto255` (`C = {0}`, zero hardness assumptions) directly invoking
-- `close_oprfSampled_of_gapCDH_of_cost`, `oprfSampled_execCut_witness_of_gapCDH`,
-- `oprfSampled_emulatesOn_execCut_of_gapCDH`, `close_oprfSampled_typedPush_of_gapCDH_of_cost`,
-- `oprfSampled_typedPush_execCut_of_gapCDH`, and `oprfSampled_typedPush_dummy_execCut_of_gapCDH`.
private example :
    let A := dummyAdversary 2 (RoutedNetQ 2 OPRFInput (OPRFRealNetQ rF))
      (RoutedNetR (OPRFOutput rF.Desc) (OPRFRealNetR rF))
    let src := oprfExecCutSource rF Decoder.unit rReal (fun C => (0 : Fin 2) ∈ C)
    let tgt := Computational.Profile.execCut rParty rBack rReal (foprf rGen rOut).toProtocol
    let S := compSim (oprfSimSampled rF rOut) A
    Computational.Close (exec (oprfRealSampled rF rGen rOut) A {0} rProbe)
        (exec (foprf rGen rOut).toProtocol S {0} rProbe) ∧
      Computational.Witness rParty rReal src tgt (oprfRealSampled rF rGen rOut)
        (foprf rGen rOut).toProtocol A S ∧
      Computational.EmulatesOn rParty rReal src tgt (oprfRealSampled rF rGen rOut)
        (foprf rGen rOut).toProtocol ∧
      Computational.Close
        (fun κ z => TypedPush.exec (ucTypedPushSystem (oprfRealSampled rF rGen rOut) A {0} rProbe κ)
          z 7)
        (fun κ z => TypedPush.exec (ucTypedPushSystem (foprf rGen rOut).toProtocol S {0} rProbe κ)
          z 7) ∧
      (tgt.Eligible rReal S ∧ tgt.Tests rParty rReal S {0} rProbe ∧
        Computational.Close
          (fun κ z => TypedPush.exec
            (ucTypedPushSystem (oprfRealSampled rF rGen rOut) A {0} rProbe κ) z 7)
          (fun κ z => TypedPush.exec
            (ucTypedPushSystem (foprf rGen rOut).toProtocol S {0} rProbe κ) z 7)) ∧
      (tgt.Eligible rReal (oprfSimSampled rF rOut) ∧
        tgt.Tests rParty rReal (oprfSimSampled rF rOut) {0} rProbe ∧
        ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
          ∀ {fuel : ℕ → List Bool → ℕ}, (∀ κ z, ucPullBridgeFuel (B (κ, z)) 2 ≤ fuel κ z) →
            Computational.Close
              (fun κ z => TypedPush.exec
                (ucTypedPushSystem (oprfRealSampled rF rGen rOut) A {0} rProbe κ) z (fuel κ z))
              (fun κ z => TypedPush.exec
                (ucTypedPushSystem (foprf rGen rOut).toProtocol
                  (oprfSimSampled rF rOut) {0} rProbe κ) z (fuel κ z))) := by
  have hA := Adversary.isPPT_dummyAdversary 2 rReal
  have ha := steadyAdversaryAdmissible_dummy 2 rReal
  have hT : (oprfExecCutSource rF Decoder.unit rReal (fun C => (0 : Fin 2) ∈ C)).Tests
      rParty rReal (dummyAdversary 2 _ _) {0} rProbe := ⟨rProbe_ppt, by decide, rProbe_cost⟩
  have htp := oprfSampled_typedPush_execCut_of_gapCDH rF Decoder.unit rGen_ppt rOut_pt rReal
    (fun C => (0 : Fin 2) ∈ C) (by decide) (fun h => absurd h (by decide)) ha
  have htpT := htp.2 {0} rProbe hT
  refine ⟨close_oprfSampled_of_gapCDH_of_cost rF Decoder.unit rGen_ppt rOut_pt hA
      ha.requestCostBounded {0} (by decide) (fun h => absurd h (by decide)) rProbe_ppt rProbe_cost,
    oprfSampled_execCut_witness_of_gapCDH rF Decoder.unit rGen_ppt rOut_pt rReal
      (fun C => (0 : Fin 2) ∈ C) (by decide) (fun h => absurd h (by decide)) ha,
    oprfSampled_emulatesOn_execCut_of_gapCDH rF Decoder.unit rGen_ppt rOut_pt rReal
      (fun C => (0 : Fin 2) ∈ C) (by decide) (fun h => absurd h (by decide)),
    close_oprfSampled_typedPush_of_gapCDH_of_cost rF Decoder.unit rGen_ppt rOut_pt rReal hA
      ha.requestCostBounded {0} (by decide) (fun h => absurd h (by decide)) rProbe_ppt rProbe_cost
      rProbe_ext (fun _ => Machine.isExtQueryBounded_id _) (fun _ _ => by decide),
    ⟨htp.1, htpT.1, htpT.2 rProbe_ext (fun _ => Machine.isExtQueryBounded_id _)
      (fun _ _ => by decide)⟩,
    oprfSampled_typedPush_dummy_execCut_of_gapCDH rF Decoder.unit rGen_ppt rOut_pt {0} (by decide)
      (fun h => absurd h (by decide)) rProbe_ppt rProbe_cost⟩

-- Concrete `ristretto255` witness for `scope := fun C => C != {1}` (`empty`, `{0}`, `{0, 1}`)
-- under only the standard cryptographic assumption `rF.GapCDH` (zero `OneMoreGapDH`).
private example (hGap : rF.GapCDH (fun κ => (rGen κ).eval)) :
    Computational.EmulatesOn rParty rReal (oprfExecCutSource rF Decoder.unit rReal (· ≠ {1}))
      (Computational.Profile.execCut rParty rBack rReal (foprf rGen rOut).toProtocol)
      (oprfRealSampled rF rGen rOut) (foprf rGen rOut).toProtocol :=
  oprfSampled_emulatesOn_execCut_of_gapCDH rF Decoder.unit rGen_ppt rOut_pt rReal (· ≠ {1})
    (fun h => h rfl) (fun _ => hGap)

-- Closed boundary witness on `ristretto255`: `oprfRealSampled` fails state-uniform `IsBounded 100`,
-- ideal `oprfSimSampled` times out at fuel `6` and completes at `7` with equal-fuel `(6, 6)`
-- advantage `1` at `C = {0}`, and both low-fuel branches refute `1 / 2` one-call security.
private example :
    let w := rF.encode () (rF.generator ())
    let Z := TypedPush.pushProbeEnv (n := 2) (In := OPRFInput) (Out := OPRFOutput rF.Desc)
      (AdvR := RoutedNetR (OPRFOutput rF.Desc) (OPRFRealNetR rF))
      (.inr (.inr (.inr (.hashOut [] w))))
    let R := ucTypedPushSystem (oprfRealSampled rF rGen rOut) (dummyAdversary 2 _ _) {0} Z 8
    let I := ucTypedPushSystem (foprf rGen rOut).toProtocol (oprfSimSampled rF rOut) {0} Z 8
    ¬ (oprfRealSampled rF rGen rOut 8 {0}).IsBounded 100 ∧
      ((TypedPush.run I [] 6).eval none = 1 ∧ (TypedPush.run I [] 7).eval none = 0 ∧
        Game.advantage (TypedPush.exec R [] 6).eval (TypedPush.exec I [] 6).eval = 1) ∧
      ¬ Game.IndistinguishableWithin
        (TypedPush.ucTypedPushGame (oprfRealSampled rF rGen rOut) (dummyAdversary 2 _ _)
          fun _ _ => 4)
        (TypedPush.ucTypedPushGame (foprf rGen rOut).toProtocol (oprfSimSampled rF rOut)
          fun _ _ => 7)
        ucWithinCalls (fun _ _ => 1 / 2) ∧
      ¬ Game.IndistinguishableWithin
        (TypedPush.ucTypedPushGame (oprfRealSampled rF rGen rOut) (dummyAdversary 2 _ _)
          fun _ _ => 6)
        (TypedPush.ucTypedPushGame (foprf rGen rOut).toProtocol (oprfSimSampled rF rOut)
          fun _ _ => 6)
        ucWithinCalls (fun _ _ => 1 / 2) := by
  have hw : ∀ d ∈ (rGen 8).eval.support, rF.isElem (d, rF.encode () (rF.generator ())) = true := by
    intro d hd
    have hunit : d = () := rfl
    subst hunit
    exact rF.isElem_encode () (rF.generator ())
  exact ⟨not_isBounded_oprfRealSampled rF rGen rOut 8 {0} 100,
    oprfSampled_typedPush_ideal_fuel_sharpness rF rGen rOut 8 (rF.encode () (rF.generator ())) []
      hw (fuel₁ := 6) (by decide),
    not_oprfSampled_typedPush_indistinguishableWithin_lowFuel rF rGen rOut (κ := 8)
      (fun h => absurd h.1 (by decide)) (Or.inl ⟨le_rfl, by decide⟩) (by norm_num),
    not_oprfSampled_typedPush_indistinguishableWithin_lowFuel rF rGen rOut (κ := 8)
      (fun _ => ⟨_, hw⟩) (Or.inr ⟨by decide, le_rfl⟩) (by norm_num)⟩

end Witnesses

end Cslib.Crypto.Protocols.UC.OPRF

end
