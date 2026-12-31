/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Budgets
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Shared `UC.TypedPush` Budget and Sharpness Helpers for `RandSFE`

Original library infrastructure (no cited external theorem) factoring the `randSFEHonestSim`
external-query bound, `HonestRun` peeling helpers (`runFrom_honest_query_bind`,
`peel_honest_query`, `peel_gmw_poll`, `peel_deliverOpen_witness`), and the shared two-party
coin-flip witness circuit `coinCircuit2` across downstream `RandSFE` `UC.TypedPush` modules
(`RandSFE.TypedPushOfBitOT`, `RandSFE.TypedPushOfBCBitOT`, `RandSFE.TypedPushOfDolevStrong`,
`RandSFE.TypedPushOfEUFCMA`, `RandSFE.TypedPushOfMultiParty`).

## Model and scope

Every statement holds for all `n : ℕ` (including `n = 0`), arbitrary width schedules `wIn`,
`wRand`, `wOut`, arbitrary circuit families `C`, every `κ`, and arbitrary `DenseAuthState n`
pre-states in this library's static-corruption, pull-based UC model (not ITM UC [Canetti2020]).

## Main definitions

* `Cslib.Crypto.Protocols.UC.HonestRun`: external-query bound predicate for a
  `GMWCircuitFamilyIdealQ` program run through `randSFEHonestSim`.
* `Cslib.Crypto.Protocols.UC.coinCircuit2`: two-party shared-coin circuit `(x₀, x₁, r) ↦ (r, r)`
  for closed non-vacuity and boundary witnesses.

## Main results

* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFEHonestSim`: every activation of
  `randSFEHonestSim` issues at most `1` external query.
* `Cslib.Crypto.Protocols.UC.runFrom_honest_query_bind`,
  `Cslib.Crypto.Protocols.UC.peel_honest_query`,
  `Cslib.Crypto.Protocols.UC.peel_gmw_poll`,
  `Cslib.Crypto.Protocols.UC.peel_deliverOpen_witness`: peeling helpers for `HonestRun` pre-state
  sharpness proofs.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC simulation
  and hybrid composition, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability
open AuthGMWSim (IdealNetSpec)

/-- Every activation of `randSFEHonestSim n wIn wRand κ Cset` issues at most `1` external query. -/
theorem isExtQueryBounded_randSFEHonestSim (n : ℕ) (wIn wRand : ℕ → ℕ)
    (κ : ℕ) (Cset : Finset (Fin n)) :
    (randSFEHonestSim n wIn wRand κ Cset).IsExtQueryBounded 1 := fun q s =>
  (OracleComp.isCostBounded_run_lift_map s).mpr
    (ProbOracleComp.isCostBounded_query (fun _ => 1) (randSFESimQuery (wIn κ) (wRand κ) q))

/-- Peel one `liftSubNet`-embedded `queryNet` call through `randSFEHonestSim`. -/
theorem runFrom_honest_query_bind {n : ℕ} {α : Type} (wIn wRand : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (q : GMWCircuitFamilyIdealQ n)
    (k : GMWCircuitFamilyIdealR n →
      ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n)) α) :
    (randSFEHonestSim n wIn wRand κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) (queryNet q >>= k)) PUnit.unit =
      queryNet (randSFESimQuery (wIn κ) (wRand κ) (.inr (.inr q))) >>= fun r =>
        (randSFEHonestSim n wIn wRand κ Cset).runFrom
          (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit)
            (k (subReply (randSFESimReply (.inr (.inr q)) r)))) PUnit.unit := by
  simp only [liftSubNet, queryNet, ProbOracleComp.query, OracleComp.interpret_bind,
    OracleComp.interpret_query, bind_map_left]
  rfl

/-- External-query budget predicate for a `GMWCircuitFamilyIdealQ n` program executed through
`randSFEHonestSim n wIn wRand κ Cset`. -/
abbrev HonestRun {n : ℕ} {α : Type} (wIn wRand : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n))
    (p : ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n)) α)
    (b : ℕ) : Prop :=
  ProbOracleComp.IsQueryBounded
    ((randSFEHonestSim n wIn wRand κ Cset).runFrom
      (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
        (NetQ := Unit) (NetR := Unit) p) PUnit.unit) b

/-- Peeling one `queryNet` call out of `HonestRun` consumes `1` external query. -/
theorem peel_honest_query {n : ℕ} {α : Type} {wIn wRand : ℕ → ℕ} {κ b : ℕ}
    {Cset : Finset (Fin n)} {q : GMWCircuitFamilyIdealQ n}
    {k : GMWCircuitFamilyIdealR n →
      ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n)) α}
    (h : HonestRun wIn wRand κ Cset (queryNet q >>= k) b) :
    1 ≤ b ∧ ∀ r, HonestRun wIn wRand κ Cset
      (k (subReply (randSFESimReply (.inr (.inr q)) r))) (b - 1) := by
  rw [HonestRun, runFrom_honest_query_bind] at h
  exact OracleComp.IsCostBounded.liftBind_iff.mp h

/-- Peeling one `gmwFamilyPollSubmitted` query through `maliciousGMWCircuitFamilySim` inside
`HonestRun` on a valid `DenseAuthState` consumes `1` external query and preserves the state when no
party has submitted. -/
theorem peel_gmw_poll {n : ℕ} {α : Type} {wIn wRand wOut : ℕ → ℕ}
    {D : (κ : ℕ) → Circuit Boolean.signature (n * (wIn κ + wRand κ)) (n * wOut κ)}
    {κ b : ℕ} {Cset : Finset (Fin n)} {q : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n)}
    {sD : DenseAuthState n} (hsD : sD.Valid (gmwCodeCap n (wIn κ + wRand κ) (D κ).code))
    (body : DenseAuthState n →
      ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n))
        (GMWCircuitFamilyRealR n × DenseAuthState n))
    (hhd : ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).handle
        (.inr (.inr q))).run sD =
      gmwFamilyPollSubmitted n >>= fun sub =>
        body ((sD.normalizeCap (gmwCodeCap n (wIn κ + wRand κ) (D κ).code)).syncHonest
          (gmwCodeCap n (wIn κ + wRand κ) (D κ).code) (wIn κ + wRand κ)
          (gmwCodeWireSpec n (wIn κ + wRand κ) (D κ).code)
          (gmwCodePartyOpenWires n (wIn κ + wRand κ) (D κ).code) Cset sub))
    (k : RoutedNetR AuthGMWOutput (AuthGMWBackR n) → ProbOracleComp (IdealNetSpec n) α)
    (h : HonestRun wIn wRand κ Cset
      ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) (queryNet q >>= k)) sD) b) :
    HonestRun wIn wRand κ Cset
      (body sD >>= fun p =>
        (maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
          (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit) (k (subReply p.1))) p.2) (b - 1) := by
  let M := gmwCodeCap n (wIn κ + wRand κ) (D κ).code
  have hsD' : sD.Valid M := hsD
  let cont : GMWCircuitFamilyRealR n × DenseAuthState n → _ := fun p =>
    (maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
      (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
        (NetQ := Unit) (NetR := Unit) (k (subReply p.1))) p.2
  have h0 : HonestRun wIn wRand κ Cset
      ((gmwFamilyPollSubmitted n >>= fun sub => body ((sD.normalizeCap M).syncHonest M
        (wIn κ + wRand κ) (gmwCodeWireSpec n (wIn κ + wRand κ) (D κ).code)
        (gmwCodePartyOpenWires n (wIn κ + wRand κ) (D κ).code) Cset sub)) >>= cont) b := by
    rw [runFrom_gmw_query_bind] at h
    exact (congrArg (fun m => HonestRun wIn wRand κ Cset (m >>= cont) b) hhd).mp h
  dsimp only [gmwFamilyPollSubmitted] at h0
  rw [bind_assoc, bind_assoc] at h0
  have h1 := (peel_honest_query h0).2 (.inr .ack)
  dsimp only [randSFESimReply, subReply] at h1
  rwa [pure_bind, DenseAuthState.normalizeCap_eq_self_of_valid hsD',
    DenseAuthState.syncHonest_false_eq M _ _ _ Cset hsD'] at h1

/-- Peeling `qIdealBack (.deliverOpen w r)` from a `witnessDense` pre-state inside `HonestRun`
consumes `1 + Cset.card + 1` external queries and updates row `w` at party `r` to `true`. -/
theorem peel_deliverOpen_witness {n : ℕ} {α : Type} {wIn wRand wOut : ℕ → ℕ}
    {D : (κ : ℕ) → Circuit Boolean.signature (n * (wIn κ + wRand κ)) (n * wOut κ)}
    {κ b w : ℕ} {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ)
    {opd : List (Fin n → Bool)} {ca : Bool} {r : Fin n}
    (hopd : opd.length = gmwCodeCap n (wIn κ + wRand κ) (D κ).code)
    (hw : w < gmwCodeCap n (wIn κ + wRand κ) (D κ).code)
    (hfalse : opd.getD w (fun _ => false) r = false)
    (hdel : (decide (r ∈ Cset) ||
      (gmwCodePartyOpenWires n (wIn κ + wRand κ) (D κ).code r).all fun u =>
        (DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) r
          true)).toArray.getD u (fun _ => false) r) = true)
    (k : AuthGMWBackR n → ProbOracleComp (IdealNetSpec n) α)
    (h : HonestRun wIn wRand κ Cset
      ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) (AuthGMWSim.qIdealBack (.deliverOpen w r) >>= k))
        (witnessDense (gmwCodeCap n (wIn κ + wRand κ) (D κ).code) opd ca)) b) :
    1 ≤ b - 1 - Cset.card ∧ HonestRun wIn wRand κ Cset
      ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) (k .ack))
        (witnessDense (gmwCodeCap n (wIn κ + wRand κ) (D κ).code)
          (DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) r true))
          ca)) (b - 1 - Cset.card - 1) := by
  let M := gmwCodeCap n (wIn κ + wRand κ) (D κ).code
  let sD := witnessDense M opd ca
  have hsb : (sD.stepBackdoor M (.deliverOpen w r)).2 =
      witnessDense M (DenseAuthState.setRow opd w
        (Function.update (opd.getD w (fun _ => false)) r true)) ca := by
    simp [sD, M, witnessDense, DenseAuthState.stepBackdoor, hw, hfalse, List.getD_eq_getElem?_getD]
  have htrue := setRow_update_getD_self (hopd.symm ▸ hw) r
  simp only [AuthGMWSim.qIdealBack, bind_assoc] at h
  have h1 := peel_gmw_poll (witnessDense_valid M hopd ca) (fun s₁ =>
      let s₂ := (s₁.stepBackdoor M (.deliverOpen w r)).2
      gmwFamilyDeliverOpenSync (wIn κ + wRand κ) (D κ).code Cset s₁ s₂ w r >>= fun _ =>
        pure (.inr (.inr (.inr .ack)), s₂))
    (by
      dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run]
      rw [ite_eq_right hneU]) _ h
  dsimp only at h1
  rw [hsb] at h1
  dsimp only [gmwFamilyDeliverOpenSync, sD, witnessDense] at h1
  rw [htrue, hfalse] at h1
  simp only [Bool.not_false, Bool.and_self, ↓reduceIte, gmwFamilyFlushCorrupt, bind_assoc] at h1
  have h2 := (peel_foldlM_corrupt (k := 1) Cset (HonestRun wIn wRand κ Cset) _
    (fun _ _ {_} _ hm => by
      simp only [bind_assoc, pure_bind] at hm
      exact (peel_honest_query hm).imp_right (· (.inl none))) _ h1).2
  rw [Nat.one_mul, hdel, ite_eq_left rfl] at h2
  simp only [bind_assoc, pure_bind] at h2
  obtain ⟨hle, h3⟩ := peel_honest_query h2
  exact ⟨hle, h3 (.inr .ack)⟩

/-- Two-party shared-coin circuit `(x₀, x₁, r) ↦ (r, r)` for closed `RandSFE` non-vacuity
witnesses. -/
abbrev coinCircuit2 : Circuit Boolean.signature (2 * 1 + 1) (2 * 1) :=
  Circuit.wiring Boolean.signature fun _ => ⟨2, by decide⟩

end Cslib.Crypto.Protocols.UC

end
