/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Budgets
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.OfBitOT
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.TypedPushBudgets.OfBitOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushCommon
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# External-Query Budgets and Sharpness for `randSFESimOfBitOT`

Proves the exact worst-case per-activation external-query budget of `randSFESimOfBitOT` (and of the
intermediate hybrid simulator for `randSFEProtocolOfBitOT` over `randSFEProtocol`), together with
the outer-query reduction used by `RandSFE.TypedPushOfBitOT` to establish `UC.TypedPush` fuel
thresholds and single-party honest completion.

## Model and scope

Every result is original library infrastructure supporting `#1212` and `#5285` for the fixed-`n`,
single-session, static-corruption, pull-based simulator `randSFESimOfBitOT` (all `n : ℕ`, including
`0`, arbitrary widths and circuit families, no hardness assumptions).

* **Subroutine-query collapse:** `authGMWSimWord` answers every `.sub j sq` query using only
  private coins and local shadow state, and every lower simulator layer (`hetMultiHybridSim` and
  `singleSlotSim`) keeps `.sub` traffic inside `.sub`. Thus `randSFESimOfBitOT` emits `0` external
  queries on every nested commitment, multiplication, or bit-OT subroutine activation, without
  unfolding `multiHComSimWord` or any lower subroutine simulator.
* **Exact external-query budget:** `randSFESimOfBitOTExtBound Cset` equals `0` when
  `Cset = Finset.univ` (including `n = 0`), `2` when `Cset = ∅` and `n ≥ 1`, and
  `2 * Cset.card + 4` for every nonempty proper `Cset`, independent of `κ`, `wIn`, `wRand`, `wOut`,
  and `C`.
* **Pre-state sharpness:** the budget cannot be lowered over arbitrary simulator pre-states (as
  quantified by `Machine.IsExtQueryBounded`) at `n = 1, Cset = ∅` (refuting `1` via `finalizeOpen`)
  or at any nonempty proper `Cset` whenever `0 < wOut κ` (refuting `2 * Cset.card + 3` via
  `sendOpen` on the first masked output wire; when `wOut κ = 0`, no masked output wire exists, so
  the final `queryOpen` poll is absent). These refutations construct explicit pre-states and do not
  claim reachability from `init`.
* **Total sampling-call bounds omitted:** `Machine.IsBounded` for `randSFESimOfBitOT` is not proved
  here because `multiHComSimWord` is not `@[expose]` and exports no public `IsBounded` lemma.

## Main definitions

* `Cslib.Crypto.Protocols.UC.randSFESimOfBitOTExtBound`: worst-case per-activation external-query
  budget of `randSFESimOfBitOT`.
* `Cslib.Crypto.Protocols.UC.randSFEOfBitOTOuterQ`: embedding of an outer `AuthGMWNetQ n` query into
  the routed real-network port of `randSFEProtocolOfBitOT`.

## Main results

* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFEOfBitOT_midSim`: external-query budget of the
  intermediate `hybridSim (maliciousGMWCircuitFamilySimOfBitOT …)` simulator when
  `Cset ≠ Finset.univ`.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_randSFESimOfBitOT_sub_zero`: zero external queries on
  every nested subroutine activation of `randSFESimOfBitOT`.
* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFESimOfBitOT`: per-activation external-query
  budget `randSFESimOfBitOTExtBound Cset`.
* `Cslib.Crypto.Protocols.UC.randSFEOfBitOT_honest_handle_outer`,
  `Cslib.Crypto.Protocols.UC.randSFEOfBitOT_honest_handle_back`: forwarding and one-backdoor-query
  reductions of the honest-branch simulator on `randSFEOfBitOTOuterQ nq`.
* `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFESimOfBitOT_empty_one`,
  `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFESimOfBitOT_pred`: pre-state sharpness of
  `randSFESimOfBitOTExtBound`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC composition
  and simulation, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability AuthGMWSimWordState
open AuthGMWSim (IdealNetSpec pivot? isPivot forCorrupt)

/-! ### External-query budget and subroutine-query collapse -/

/-- Worst-case per-activation external-query budget of `randSFESimOfBitOT` for static corruption set
`Cset`: `0` under full corruption (including `n = 0`), `2` when `Cset = ∅` and `n ≥ 1`, and
`2 * Cset.card + 4` under partial corruption. Independent of `κ`, widths, and the circuit. -/
@[expose] def randSFESimOfBitOTExtBound {n : ℕ} (Cset : Finset (Fin n)) : ℕ :=
  maliciousGMWCircuitFamilySimExtBound Cset

/-- Embed an outer `AuthGMWNetQ n` scheduling query into the routed real-network port of
`randSFEProtocolOfBitOT`. -/
@[expose] def randSFEOfBitOTOuterQ {n : ℕ} (nq : AuthGMWNetQ n) :
    RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfBitOTNetQ n) :=
  .inr (.inr (.inr (.inr (.inr (.outer nq)))))

private theorem isCostBounded_authGMWWordSimOfBitOT_gmw {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (q : AuthGMWOfBitOTRealQ n)
    (s : (authGMWWordSimOfBitOT n cap κ Cset).State) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (gmwWeights 0 Cset).ideal)
      (((authGMWWordSimOfBitOT n cap κ Cset).handle q).run s)
      (hetOuterCost (if Cset = ∅ then 2 else 2 * Cset.card + 4) q) := by
  let B := if Cset = ∅ then 2 else 2 * Cset.card + 4
  refine isCostBounded_authGMWWordSimOfBitOT cap κ Cset (fun q' s' => ?_) q s
  refine ((gmwWeights 0 Cset).isCostBounded_authGMWSimWord cap κ Cset q' s').mono ?_
  rcases q' with _ | nq | ⟨j, _⟩
  · exact le_rfl
  · cases nq <;> dsimp only [QueryWeights.real, gmwWeights, hetOuterCost, B] <;>
      split_ifs <;> try omega
    all_goals simp_all
  · dsimp only [QueryWeights.real, gmwWeights, hetOuterCost]
    exact Fin.cases le_rfl (fun _ => le_rfl) j

/-- When some party is honest (`Cset ≠ Finset.univ`), the intermediate simulator
`hybridSim (maliciousGMWCircuitFamilySimOfBitOT …)` mapping `randSFEProtocolOfBitOT` to the
coin-sharing hybrid `randSFEProtocol` makes at most `randSFESimOfBitOTExtBound Cset` external
queries per activation. -/
theorem isExtQueryBounded_randSFEOfBitOT_midSim {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) {Cset : Finset (Fin n)} (hC : Cset ≠ Finset.univ) :
    (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (NetQ := Unit) (NetR := Unit)
      (maliciousGMWCircuitFamilySimOfBitOT n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)) κ Cset).IsExtQueryBounded
      (randSFESimOfBitOTExtBound Cset) := by
  have h1 : 1 ≤ randSFESimOfBitOTExtBound Cset := by
    simp only [randSFESimOfBitOTExtBound, maliciousGMWCircuitFamilySimExtBound, hC, ↓reduceIte]
    split_ifs <;> omega
  refine (hybridSim_isExtQueryBounded (tS := randSFESimOfBitOTExtBound Cset) fun q s => ?_).mono
    (max_le le_rfl h1)
  refine isCostBounded_comp_run (M := maliciousGMWCircuitFamilySim n _ wOut _ κ Cset)
    (isCostBounded_gmwFamilySim _ wOut _ κ Cset) ?_ s.2
  rcases q with p' | ⟨⟩ | aq
  · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
      (ProbOracleComp.isCostBounded_query (gmwFamilyRealCost Cset) (Sum.inl p'))).mono
      (Nat.zero_le _)
  · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
      (ProbOracleComp.isCostBounded_query (gmwFamilyRealCost Cset) (Sum.inr (Sum.inl ())))).mono
      (Nat.zero_le _)
  · refine isCostBounded_liftSubNet_of_cost (gmwFamilyRealCost_le_gmwWeights 0 Cset)
      ((isCostBounded_authGMWWordSimOfBitOT_gmw _ κ Cset aq s.1).bind_pure.mono ?_)
    rcases aq with _ | _ | _ <;>
      simp [hetOuterCost, randSFESimOfBitOTExtBound, maliciousGMWCircuitFamilySimExtBound, hC]

/-- **Subroutine-query collapse:** every nested commitment, multiplication, or bit-OT subroutine
activation of `randSFESimOfBitOT` emits `0` external queries to `fsfeRandCircuitFamily`, for every
`n`, circuit family, `κ`, corruption set, and simulator state. -/
theorem isQueryBounded_randSFESimOfBitOT_sub_zero (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (j : Fin (pairCount n + 1))
    (sq : RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWOfBitOTNQ n j))
    (s : (randSFESimOfBitOT n wIn wRand wOut C κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((randSFESimOfBitOT n wIn wRand wOut C κ Cset).handle
        (.inr (.inr (.inr (.inr (.inr (.sub j sq))))))).run s) 0 := by
  revert s
  by_cases hC : Cset = Finset.univ
  · have hS : randSFESimOfBitOT n wIn wRand wOut C κ Cset =
        localSim (randSFEProtocolOfBitOT n wIn wRand wOut C) κ Cset := ite_eq_left hC
    rw [hS]
    exact fun _ => ProbOracleComp.IsQueryBounded.sample _
  · have hS : randSFESimOfBitOT n wIn wRand wOut C κ Cset =
        compSim (randSFEHonestSim n wIn wRand)
          (hybridSim (maliciousGMWCircuitFamilySimOfBitOT n (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit n wIn wRand wOut C))) κ Cset := ite_eq_right hC
    rw [hS]
    rintro ⟨⟨sA, sD⟩, sH⟩
    have ha := isCostBounded_authGMWWordSimOfBitOT_gmw
      (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C))
      κ Cset (.inr (.sub j sq)) sA
    have hg : ProbOracleComp.IsQueryBounded
        (((maliciousGMWCircuitFamilySimOfBitOT n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C) κ Cset).handle
          (.inr (.inr (.inr (.sub j sq))))).run (sA, sD)) 0 :=
      isCostBounded_comp_run (M := maliciousGMWCircuitFamilySim n _ wOut _ κ Cset)
        (isCostBounded_gmwFamilySim _ wOut _ κ Cset)
        (isCostBounded_liftSubNet_of_cost (gmwFamilyRealCost_le_gmwWeights 0 Cset)
          ha.bind_pure) sD
    exact isCostBounded_comp_run (M := randSFEHonestSim n wIn wRand κ Cset)
      (isExtQueryBounded_randSFEHonestSim n wIn wRand κ Cset)
      (isExtQueryBounded_liftSubNet hg.bind_pure) sH

/-- Each activation of `randSFESimOfBitOT` makes at most `randSFESimOfBitOTExtBound Cset` external
queries, for every `n` (including `0`), circuit family, `κ`, and static corruption set `Cset`. -/
theorem isExtQueryBounded_randSFESimOfBitOT (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) :
    (randSFESimOfBitOT n wIn wRand wOut C κ Cset).IsExtQueryBounded
      (randSFESimOfBitOTExtBound Cset) := by
  dsimp only [randSFESimOfBitOT, fullCorruptionSim]
  by_cases hC : Cset = Finset.univ
  · simp only [hC, ↓reduceIte, randSFESimOfBitOTExtBound, maliciousGMWCircuitFamilySimExtBound]
    exact fun _ _ => ProbOracleComp.IsQueryBounded.sample _
  · simp only [hC, ↓reduceIte]
    exact ((isExtQueryBounded_randSFEOfBitOT_midSim wIn wRand wOut C κ hC).comp
      (isExtQueryBounded_randSFEHonestSim n wIn wRand κ Cset)).mono (Nat.mul_one _).le

/-! ### Outer-query reduction -/

/-- On an outer scheduling query `randSFEOfBitOTOuterQ nq`, the honest-branch simulator of
`randSFESimOfBitOT` leaves all three nested subroutine-simulator states unchanged and runs
`simNetWord` directly through `maliciousGMWCircuitFamilySim` and `randSFEHonestSim`. -/
theorem randSFEOfBitOT_honest_handle_outer {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (nq : AuthGMWNetQ n)
    (sSlot : (authGMWWordSlotSimOfBitOT n
      (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C))
      κ Cset).State)
    (sTail : (authGMWWordTailSimOfHCom2OT n
      (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C))
      κ Cset).State)
    (sMH : (authGMWWordSimOfHCom2 n
      (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C))
      κ Cset).State)
    (sAG : AuthGMWSimWordState n) (sD : DenseAuthState n) :
    ((compSim (randSFEHonestSim n wIn wRand)
        (hybridSim (maliciousGMWCircuitFamilySimOfBitOT n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C))) κ Cset).handle
        (randSFEOfBitOTOuterQ nq)).run (((sSlot, (sTail, sMH), sAG), sD), PUnit.unit) =
      (fun (((r, sAG'), sD'), sH') =>
        ((Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))) :
            RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBitOTNetR n)),
          (((sSlot, (sTail, sMH), sAG'), sD'), sH'))) <$>
        (randSFEHonestSim n wIn wRand κ Cset).runFrom
          (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit)
            ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut
              (xorRandCircuit n wIn wRand wOut C) κ Cset).runFrom
              (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
                (NetQ := Unit) (NetR := Unit)
                (simNetWord κ (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
                  (xorRandCircuit n wIn wRand wOut C) κ) Cset nq sAG)) sD)) PUnit.unit := by
  let D := xorRandCircuit n wIn wRand wOut C
  let cap := gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut D
  let G := maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset
  let M := maliciousGMWCircuitFamilySimOfBitOT n (fun κ => wIn κ + wRand κ) wOut D κ Cset
  let mkA (x : AuthGMWSimWordState n) : (authGMWWordSimOfBitOT n cap κ Cset).State :=
    (sSlot, (sTail, sMH), x)
  let sD₀ : G.State := sD
  let sM : M.State := (mkA sAG, sD₀)
  let sH₀ : (randSFEHonestSim n wIn wRand κ Cset).State := PUnit.unit
  have hA : ((authGMWWordSimOfBitOT n cap κ Cset).handle (.inr (.outer nq))).run (mkA sAG) =
      (fun res => (Sum.inr (Sum.inl res.1), mkA res.2)) <$> simNetWord κ (cap κ) Cset nq sAG :=
    authGMWWordSimOfBitOT_handle_outer cap κ Cset nq sSlot sTail sMH sAG
  have hM : (M.handle (.inr (.inr (.inr (.outer nq))))).run sM =
      (fun ((r, sAG'), sD') => (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))), (mkA sAG', sD'))) <$>
        G.runFrom (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) (simNetWord κ (cap κ) Cset nq sAG)) sD₀ := by
    change Equiv.prodAssoc _ _ _ <$> G.runFrom (liftSubNet (((fun r => Sum.inr (Sum.inr r)) <$>
      (authGMWWordSimOfBitOT n cap κ Cset).handle (.inr (.outer nq))).run (mkA sAG))) sD₀ = _
    rw [StateT.run_map, hA]
    simp only [liftSubNet, Functor.map_map, OracleComp.interpret_map, Machine.runFrom_map]
    rfl
  change Equiv.prodAssoc _ _ _ <$> (randSFEHonestSim n wIn wRand κ Cset).runFrom
    (liftSubNet (((fun r => Sum.inr (Sum.inr r)) <$>
      M.handle (.inr (.inr (.inr (.outer nq))))).run sM)) sH₀ = _
  rw [StateT.run_map, hM]
  simp only [liftSubNet, Functor.map_map, OracleComp.interpret_map, Machine.runFrom_map]
  rfl

/-- One-backdoor-query reduction for the honest-branch simulator of `randSFESimOfBitOT`: when
`Cset ≠ Finset.univ`, `simNetWord` opens with `queryNet (.inr bq) >>= k`, and any `.deliverOpen`
occurs at `Cset = ∅` (so no corrupted-input flush is emitted), the activation polls `.inr .query`,
issues at most one follow-up `SFEBackdoor` query (`.abort` when `bq = .abort` and `Cset.Nonempty`,
or `.deliver r` when `.deliverOpen w r` finishes opening `r`'s wires), and resumes `k (.inr br)`. -/
theorem randSFEOfBitOT_honest_handle_back {n : ℕ} {wIn wRand wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)}
    {κ : ℕ} {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ)
    {nq : AuthGMWNetQ n} {bq : AuthGMWBackQ n}
    (hnoFlush : ∀ w r, bq = .deliverOpen w r → Cset = ∅)
    {k : RoutedNetR AuthGMWOutput (AuthGMWBackR n) →
      ProbOracleComp (IdealNetSpec n) (AuthGMWNetR × AuthGMWSimWordState n)}
    (sSlot : (authGMWWordSlotSimOfBitOT n
      (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C))
      κ Cset).State)
    (sTail : (authGMWWordTailSimOfHCom2OT n
      (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C))
      κ Cset).State)
    (sMH : (authGMWWordSimOfHCom2 n
      (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C))
      κ Cset).State)
    (sAG : AuthGMWSimWordState n) (sD : DenseAuthState n)
    (hsim : simNetWord κ (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C) κ) Cset nq sAG = queryNet (.inr bq) >>= k) :
    let D := xorRandCircuit n wIn wRand wOut C
    let wI := wIn κ + wRand κ
    let M := gmwCodeCap n wI (D κ).code
    let step (s₁ : DenseAuthState n) :
        Option (SFEBackdoor n) × AuthGMWBackR n × DenseAuthState n :=
      match bq with
      | .abort =>
        if Cset.Nonempty then (some .abort, .ack, { s₁ with aborted := true }) else (none, .ack, s₁)
      | .deliverOpen w r =>
        let s₂ := (s₁.stepBackdoor M (.deliverOpen w r)).2
        let go := (s₂.opened.getD w (fun _ => false) r && !s₁.opened.getD w (fun _ => false) r) &&
          (gmwCodePartyOpenWires n wI (D κ).code r).all
            (fun u => s₂.opened.toArray.getD u (fun _ => false) r)
        (if go then some (.deliver r) else none, .ack, s₂)
      | _ => (none, s₁.stepBackdoor M bq)
    let resume (br : AuthGMWBackR n) (s₂ : DenseAuthState n) :=
      (fun (((r, sAG'), sD'), sH') =>
        ((Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))) :
            RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBitOTNetR n)),
          (((sSlot, (sTail, sMH), sAG'), sD'), sH'))) <$>
        (randSFEHonestSim n wIn wRand κ Cset).runFrom
          (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit)
            ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
              (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
                (NetQ := Unit) (NetR := Unit) (k (.inr br))) s₂)) PUnit.unit
    ((compSim (randSFEHonestSim n wIn wRand)
        (hybridSim (maliciousGMWCircuitFamilySimOfBitOT n (fun κ => wIn κ + wRand κ) wOut D))
        κ Cset).handle (randSFEOfBitOTOuterQ nq)).run
        (((sSlot, (sTail, sMH), sAG), sD), PUnit.unit) =
      queryNet (.inr .query) >>= fun r₁ =>
        let sub := match r₁ with | .inr (.status st) => st.submitted | _ => fun _ => false
        let s₁ := (sD.normalizeCap M).syncHonest M wI (gmwCodeWireSpec n wI (D κ).code)
          (gmwCodePartyOpenWires n wI (D κ).code) Cset sub
        match step s₁ with
        | (none, br, s₂) => resume br s₂
        | (some bd, br, s₂) => queryNet (.inr bd) >>= fun _ => resume br s₂ := by
  intro D wI M step resume
  have hG := gmw_runFrom_back (fun κ => wIn κ + wRand κ) wOut D κ hneU hnoFlush k sD
  refine (randSFEOfBitOT_honest_handle_outer wIn wRand wOut C κ Cset nq sSlot sTail sMH sAG
    sD).trans ?_
  rw [hsim]
  refine (congrArg (fun p => _ <$> (randSFEHonestSim n wIn wRand κ Cset).runFrom
    (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (NetQ := Unit) (NetR := Unit) p) PUnit.unit) hG).trans ?_
  rw [runFrom_honest_query_bind, map_bind]
  refine congrArg _ (funext fun r₁ => ?_)
  rcases r₁ with _ | (_ | _) <;>
    · dsimp only [randSFESimReply, subReply, step, M, wI]
      cases bq with
      | abort | deliverOpen _ _ =>
        dsimp only
        split_ifs
        · rw [runFrom_honest_query_bind, map_bind]
          rfl
        · rfl
      | _ => rfl

/-! ### Pre-state sharpness of `randSFESimOfBitOTExtBound` -/

private theorem honest_outer_of_isExtQueryBounded {n : ℕ} {wIn wRand wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)}
    {κ b : ℕ} {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ)
    (h : (randSFESimOfBitOT n wIn wRand wOut C κ Cset).IsExtQueryBounded b)
    (nq : AuthGMWNetQ n) (sAG : AuthGMWSimWordState n) (sD : DenseAuthState n) :
    HonestRun wIn wRand κ Cset
      ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C) κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit)
          (simNetWord κ (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit n wIn wRand wOut C) κ) Cset nq sAG)) sD) b := by
  let cap := gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
    (xorRandCircuit n wIn wRand wOut C)
  obtain ⟨⟨sSlot, sTail, sMH⟩⟩ := exists_authGMWWordSimOfBitOT_sub_states cap κ Cset
  have hS : randSFESimOfBitOT n wIn wRand wOut C κ Cset =
      compSim (randSFEHonestSim n wIn wRand)
        (hybridSim (maliciousGMWCircuitFamilySimOfBitOT n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C))) κ Cset := ite_eq_right hneU
  rw [hS] at h
  have h0 := h (randSFEOfBitOTOuterQ nq) (((sSlot, (sTail, sMH), sAG), sD), PUnit.unit)
  rw [randSFEOfBitOT_honest_handle_outer] at h0
  exact (OracleComp.isCostBounded_map_iff _ _ _).mp h0

/-- The budget `randSFESimOfBitOTExtBound ∅ = 2` is sharp at `n = 1` over arbitrary simulator
pre-states: `finalizeOpen` on the zero-barrier wire polls `fsfeRandCircuitFamily` and delivers
party `0`'s output, making `2` external queries. -/
theorem not_isExtQueryBounded_randSFESimOfBitOT_empty_one (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (1 * wIn κ + wRand κ) (1 * wOut κ)) (κ : ℕ) :
    ¬ (randSFESimOfBitOT 1 wIn wRand wOut C κ ∅).IsExtQueryBounded 1 := fun h => by
  let D := xorRandCircuit 1 wIn wRand wOut C
  let wI := wIn κ + wRand κ
  let M := gmwCodeCap 1 wI (D κ).code
  let w := gmwZeroBarrier 1 wI
  have hw : w < M := by
    simp only [w, M, gmwCodeCap, gmwCodeOutBase, gmwGateBase, gmwZeroBarrier]
    omega
  have hne : (∅ : Finset (Fin 1)) ≠ Finset.univ := by decide
  let sAG : AuthGMWSimWordState 1 := { AuthGMWSimWordState.init 1 κ M ∅ with
    st := { party := fun _ => { openSt := { openStarted := [(w, 0)] } } } }
  let opd : List (Fin 1 → Bool) := (List.replicate M (fun _ => true)).set w (fun _ => false)
  have h1 := honest_outer_of_isExtQueryBounded hne h (.finalizeOpen w 0) sAG
    (witnessDense M opd false)
  have hsim : simNetWord κ (gmwCircuitFamilyCap 1 (fun κ => wIn κ + wRand κ) wOut D κ) ∅
      (.finalizeOpen w 0) sAG = AuthGMWSim.qIdealBack (.deliverOpen w 0) >>= fun _ =>
        pure (.ack, { sAG with
          st := sAG.st.updOpen 0 ({ openStarted := [(w, 0)], opened := [(w, false)] }) }) := by
    rw [gmwCircuitFamilyCap_eq_code]
    dsimp only [simNetWord, simFinalizeOpenWord]
    simp only [sAG, show decide (w < gmwCodeCap 1 (wIn κ + wRand κ) (D κ).code) = true from
      decide_eq_true hw, Bool.not_false, List.contains_cons, beq_self_eq_true, Bool.true_or,
      List.lookup_nil, Option.isNone_none, Bool.and_self, ↓reduceIte, collectPeerOpenWord,
      foldOptXorPeersWord, List.finRange_succ, List.finRange_zero, List.map_nil, List.foldl_cons,
      List.foldl_nil, ne_eq, not_true_eq_false, Finset.notMem_empty, forCorrupt, List.foldlM_cons,
      List.foldlM_nil, pure_bind, map_eq_pure_bind, bind_assoc]
  rw [hsim] at h1
  have hdel : (decide ((0 : Fin 1) ∈ (∅ : Finset (Fin 1))) ||
      (gmwCodePartyOpenWires 1 wI (D κ).code 0).all fun u =>
        (DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) 0
          true)).toArray.getD u (fun _ => false) 0) = true := by
    simp only [Finset.notMem_empty, decide_false, Bool.false_or, List.all_eq_true]
    intro u hu
    have huM : u < M := by
      simp only [gmwCodePartyOpenWires, gmwOpenWires, List.mem_cons, List.mem_map,
        List.mem_range] at hu
      rcases hu with rfl | ⟨j, hj, rfl⟩
      · exact hw
      · simp only [M, gmwCodeCap, Nat.div_one] at hj ⊢
        omega
    by_cases huw : u = w
    · subst huw
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD]
      exact setRow_update_getD_self (by simp [opd, huM]) 0
    · simp [DenseAuthState.setRow, opd, Array.getD_eq_getD_getElem?, huM, Ne.symm huw]
  have hle := (peel_deliverOpen_witness hne (by simp [opd, M, wI]) hw
    (by simp [opd, List.getD_eq_getElem?_getD, hw]) hdel _ h1).1
  simp at hle

/-- The partial-corruption budget `randSFESimOfBitOTExtBound Cset = 2 * Cset.card + 4` is sharp over
arbitrary simulator pre-states for every `n`, every nonempty proper `Cset`, and every `κ` with
`0 < wOut κ`: `sendOpen` from the honest pivot to a corrupted party `r ∈ Cset` on the first masked
output wire issues `Cset.card` `openTo` polls, `1 + Cset.card + 1` queries in `deliverOpen`, and
`2` queries in `queryOpen`. -/
theorem not_isExtQueryBounded_randSFESimOfBitOT_pred {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {κ : ℕ} (hwOut : 0 < wOut κ) {Cset : Finset (Fin n)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) :
    ¬ (randSFESimOfBitOT n wIn wRand wOut C κ Cset).IsExtQueryBounded (2 * Cset.card + 3) := by
  intro h
  obtain ⟨r, hr⟩ := hne0
  let D := xorRandCircuit n wIn wRand wOut C
  let wI := wIn κ + wRand κ
  let M := gmwCodeCap n wI (D κ).code
  let w := gmwCodeOutBase n wI (D κ).code
  have hw : w < M := by
    have hpos : 0 < n * wOut κ := Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt) hwOut
    simp only [M, w, gmwCodeCap, Circuit.code, List.length_ofFn]
    omega
  have hwz : w ≠ gmwZeroBarrier n wI := by
    simp only [w, gmwCodeOutBase, gmwGateBase, gmwZeroBarrier]
    omega
  obtain ⟨h₀, sAG, f, hf⟩ := exists_sendOpen_witness_sim κ M w hw hr hneU
  let opd : List (Fin n → Bool) := List.replicate M (fun _ => false)
  have h1 := honest_outer_of_isExtQueryBounded hneU h (.sendOpen h₀ w r) sAG
    (witnessDense M opd true)
  rw [gmwCircuitFamilyCap_eq_code, hf] at h1
  have hsD := witnessDense_valid M (opd := opd) (by simp [opd]) true
  have h2 := (peel_foldlM_corrupt (k := 1) Cset (fun p b => HonestRun wIn wRand κ Cset
      ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) p) (witnessDense M opd true)) b) _
    (fun j hj {b'} _ hm => by
      simp only [AuthGMWSim.qIdealParty, bind_assoc, pure_bind] at hm
      have h1' : 1 ≤ b' := by
        rw [runFrom_gmw_query_bind] at hm
        dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run,
          gmwFamilyPollSubmitted] at hm
        rw [ite_eq_right hneU, ite_eq_left hj, bind_assoc, bind_assoc] at hm
        exact (peel_honest_query hm).1
      have hm' := peel_gmw_poll hsD (fun s₁ =>
          let (rep, s₂) := s₁.stepInput M j (.openTo w r)
          pure (.inr (.inr (.inl rep)), s₂))
        (by
          dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run]
          rw [ite_eq_right hneU, ite_eq_left hj]) _ hm
      have hsi : (witnessDense M opd true).stepInput M j (.openTo w r) =
          (none, witnessDense M opd true) := by
        simp [DenseAuthState.stepInput, witnessDense, hw, List.getD_eq_getElem?_getD]
      exact ⟨h1', by simpa only [hsi, pure_bind, subReply] using hm'⟩) _ h1).2
  rw [Nat.one_mul] at h2
  have h3 := (peel_deliverOpen_witness hneU (by simp [opd, M, wI]) hw
    (by simp [opd, List.getD_eq_getElem?_getD, hw]) (by simp [hr]) _ h2).2
  set opd' := DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) r true)
  simp only [AuthGMWSim.qIdealParty, bind_assoc] at h3
  have h4 := peel_gmw_poll
    (witnessDense_valid M (opd := opd') (by simp [opd', DenseAuthState.setRow, opd]) true)
    (fun s₁ => gmwFamilyCorruptOpenReply wI (D κ).code s₁ r w >>=
      fun rep => pure (.inr (.inr (.inl rep)), s₁))
    (by
      dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run]
      rw [ite_eq_right hneU, ite_eq_left hr]) _ h3
  have hop' : opd'.getD w (fun _ => false) r = true := setRow_update_getD_self (by simp [opd, hw]) r
  dsimp only [gmwFamilyCorruptOpenReply, witnessDense] at h4
  rw [show decide (w < gmwCodeCap n wI (D κ).code) = true from decide_eq_true hw,
    hop', Bool.and_self, ite_eq_left rfl, ite_eq_right hwz, ite_eq_left (le_refl w)] at h4
  simp only [bind_assoc] at h4
  have hle := (peel_honest_query h4).1
  omega

end Cslib.Crypto.Protocols.UC
