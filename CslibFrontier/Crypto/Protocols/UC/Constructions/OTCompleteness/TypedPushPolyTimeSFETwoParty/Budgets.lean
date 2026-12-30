/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.PolyTimeSFETwoParty
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# External-Query Budgets and Fuel Thresholds for Two-Party Malicious GMW Simulators

Original library infrastructure for `TypedPushPolyTimeSFETwoParty`: the exact per-activation
external-query budget shared by the straight-line simulators of the three two-party malicious GMW
circuit-family protocols (over `(fHCom2Word, fMulOTWord)`, over `(fHComAndWord, fMulOTWord)`, and
over `fot Bool`), and exact two-sided scheduler-fuel thresholds of their real and ideal
`ucTypedPushSystem` runs on the shared probe environments of `UC.TypedPush.Concrete`.

## Model and scope

Every statement supports `#1212` and `#5285`, uses no hardness assumption, and concerns the
two-party, single-session, static-corruption, pull-based simulators embedded through `ucAdvComp`
(not native `PushComponent` adversaries and not ITM UC [Canetti2020]).

* **Subroutine-query collapse.** `authGMW2SimWord` answers every `fHComMul` subroutine query from
  its own shadow state, so commitment, multiplication, and (bit- or string-) OT traffic never
  reaches `fsfePolyTime`. Only the outer `AGMWNetQ` scheduling commands do, which is why the three
  protocols share one budget, independent of `κ`, the widths, the circuit family, and the capacity.
* **Budget.** `maliciousGMW2SimExtBound Cset` is `0` when both parties are corrupted, `2` when both
  are honest, and `6` when exactly one is corrupted. `Machine.IsExtQueryBounded` quantifies over all
  simulator states, and at width one (identity circuit, every `κ`) the budget is exact in that
  sense: the matching lower bounds use explicit simulator states and do not claim that these states
  are reachable from `init`. Private coin draws are not counted, and no total sampling-call bound
  (`Machine.IsBounded`) is stated.
* **Fuel thresholds.** All timeout gaps are scheduler timeouts, not protocol attacks. On the outer
  `Unit` channel the ideal run needs fewer steps than the real one at every corruption set (for at
  least one query), and on `AGMWNetQ.abort` under partial corruption it needs more. Each theorem
  gives the advantage at every pair of fuels, for every `F`, since the probes never read an output.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMW2SimExtBound`: per-activation external-query budget.

## Main results

* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHCom2`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHComAnd`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfBitOT`: the
  budget holds for every width schedule, circuit family, `κ`, and corruption set.
* `UC.isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHCom2_iff_of_width_one`,
  `UC.isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHComAnd_iff_of_width_one`,
  `UC.isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfBitOT_iff_of_width_one`: exactness at
  width one.
* `Cslib.Crypto.Protocols.UC.advantage_typedPushGame_maliciousGMW2OfHCom2_fsfePolyTime_probe`,
  `Cslib.Crypto.Protocols.UC.advantage_typedPushGame_maliciousGMW2OfHComAnd_fsfePolyTime_probe`,
  `Cslib.Crypto.Protocols.UC.advantage_typedPushGame_maliciousGMW2OfBitOT_fsfePolyTime_probe`: exact
  real and ideal fuel thresholds.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC simulation
  and hybrid composition, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability
open scoped NNReal

/-! ### Per-activation external-query budgets -/

/-- Per-activation external-query budget of the three two-party malicious GMW simulators at static
corruption set `Cset`: `0` when both parties are corrupted, `2` when both are honest, and `6` when
exactly one is corrupted. -/
@[expose] def maliciousGMW2SimExtBound (Cset : Finset (Fin 2)) : ℕ :=
  if Cset = Finset.univ then 0 else if Cset = ∅ then 2 else 6

private abbrev AuthQ (NQ : Type) := RoutedNetQ 2 (AuthGMWInput 2) (AGMWNetQ ⊕ NQ)
private abbrev AuthR (NR : Type) := RoutedNetR AuthGMWOutput (AGMWNetR ⊕ NR)

private abbrev AuthSim (NQ NR : Type) :=
  Adversary 2 (AuthQ NQ) (AuthR NR) (RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
    (RoutedNetR AuthGMWOutput (AuthGMWBackR 2))

-- Ideal `fsfePolyTime` queries that `maliciousGMWCircuitFamilySim` spends on one `fAuthGMW` query.
private def authCost (Cset : Finset (Fin 2)) :
    RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2) → ℕ := fun q =>
  if Cset = Finset.univ then 0 else
    match q with
    | .inl (_, .queryOpen _) => 2
    | .inr .abort => 2
    | .inr (.deliverOpen _ _) => Cset.card + 2
    | _ => 1

-- Only outer scheduling commands are charged: subroutine queries cost nothing.
private def outerCost {NQ : Type} (Cset : Finset (Fin 2)) : AuthQ NQ → ℕ
  | .inr (.inl _) => maliciousGMW2SimExtBound Cset
  | _ => 0

private abbrev CostLe {Q : Type} {R α : Type} (cost : Q → ℕ) (p : ProbOracleComp (netSpec Q R) α)
    (b : ℕ) : Prop :=
  OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) p b

-- Weighted per-activation budget of an authenticated-GMW simulator, stable under `hybridSim`.
private def AuthBounded {NQ NR : Type} (S : AuthSim NQ NR) (κ : ℕ) (Cset : Finset (Fin 2)) : Prop :=
  ∀ q s, CostLe (authCost Cset) (((S κ Cset).handle q).run s) (outerCost Cset q)

private theorem two_add_four_mul_card_le :
    ∀ {Cset : Finset (Fin 2)}, Cset ≠ Finset.univ →
      2 + 4 * Cset.card ≤ maliciousGMW2SimExtBound Cset := by
  decide

private theorem costLe_comp {Q₁ R₁ Q₂ R₂ Q₃ R₃ : Type} {c₂ : Q₂ → ℕ} {c₃ : Q₃ → ℕ} {b : ℕ}
    {A : Machine (netSpec Q₂ R₂) (netSpec Q₁ R₁)} {M : Machine (netSpec Q₃ R₃) (netSpec Q₂ R₂)}
    (hM : ∀ q s, CostLe c₃ ((M.handle q).run s) (c₂ q)) {q : Q₁} {s : (A.comp M).State}
    (hA : CostLe c₂ ((A.handle q).run s.1) b) :
    CostLe c₃ (((A.comp M).handle q).run s) b :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsCostBounded.run_interpret hM hA s.2)

private theorem costLe_liftSubNet {In Out NetQ NetR SubIn SubOut NQ NR α : Type}
    {c₁ : RoutedNetQ 2 SubIn NQ → ℕ} {c₂ : RoutedNetQ 2 In (NetQ ⊕ RoutedNetQ 2 SubIn NQ) → ℕ}
    (hc : ∀ q, c₂ (.inr (.inr q)) = c₁ q)
    {p : ProbOracleComp (netSpec (RoutedNetQ 2 SubIn NQ) (RoutedNetR SubOut NR)) α} {b : ℕ}
    (hp : CostLe c₁ p b) :
    CostLe c₂ (liftSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) p) b :=
  hp.interpret fun
    | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
    | .inr q => (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((ProbOracleComp.isCostBounded_query c₂ (Sum.inr (Sum.inr q))).mono (hc q).le)

private theorem AuthBounded.comp {SIn SOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {T : AuthSim (RoutedNetQ 2 SIn NQ₂) (RoutedNetR SOut NR₂)} {κ : ℕ} {Cset : Finset (Fin 2)}
    (hT : AuthBounded T κ Cset)
    (M : Adversary 2 (RoutedNetQ 2 SIn NQ₁) (RoutedNetR SOut NR₁) (RoutedNetQ 2 SIn NQ₂)
      (RoutedNetR SOut NR₂)) :
    AuthBounded (compSim T (hybridSim M)) κ Cset := by
  refine fun q s => costLe_comp hT ?_
  rcases q with p | nq | sq
  · exact (OracleComp.isCostBounded_run_lift_map s.1).mpr
      (ProbOracleComp.isCostBounded_query (outerCost Cset) (Sum.inl p))
  · exact (OracleComp.isCostBounded_run_lift_map s.1).mpr
      (ProbOracleComp.isCostBounded_query (outerCost Cset) (Sum.inr (.inl nq)))
  · exact costLe_liftSubNet (c₁ := fun _ => 0) (fun _ => rfl)
      (OracleComp.IsCostBounded.of_forall_cost_eq_zero (by rintro (_ | _) <;> rfl) _)

private theorem costLe_qParty (Cset : Finset (Fin 2)) (i : Fin 2) (x : AuthGMWInput 2) :
    CostLe (authCost Cset) (qAGMWIdealParty i x) (authCost Cset (.inl (i, x))) :=
  (ProbOracleComp.isCostBounded_query (spec := AGMWIdealNetSpec) _ (.inl (i, x))).bind_zero_right
    fun r => by cases r <;> exact .pure _ 0

private theorem costLe_qBack (Cset : Finset (Fin 2)) (bq : AuthGMWBackQ 2) :
    CostLe (authCost Cset) (qAGMWIdealBack bq) (authCost Cset (.inr bq)) :=
  (ProbOracleComp.isCostBounded_query (spec := AGMWIdealNetSpec) _ (.inr bq)).bind_zero_right
    fun r => by cases r <;> exact .pure _ 0

private theorem authBounded_simWord (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin 2)) :
    AuthBounded (authGMW2SimWord cap) κ Cset := by
  rintro (_ | nq | sq) s
  · exact .pure _ 0
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    change CostLe _ (agmwSimNetWord (cap κ) Cset nq s) (maliciousGMW2SimExtBound Cset)
    by_cases hU : Cset = Finset.univ
    · exact (OracleComp.IsCostBounded.of_forall_cost_eq_zero (by
        rintro (_ | _) <;> simp [authCost, hU]) _).mono (Nat.zero_le _)
    have hb := two_add_four_mul_card_le hU
    have hcost (q) : authCost Cset q = match q with
        | .inl (_, .queryOpen _) => 2 | .inr .abort => 2
        | .inr (.deliverOpen _ _) => Cset.card + 2 | _ => 1 := ite_eq_right hU
    have hB_le (bq) : authCost Cset (.inr bq) ≤ maliciousGMW2SimExtBound Cset :=
      (hcost _).le.trans (by cases bq <;> dsimp only <;> omega)
    have hD_le (w op) : 1 + authCost Cset (.inr (.deliverWire w op)) ≤
        maliciousGMW2SimExtBound Cset := by
      rw [hcost]
      dsimp only
      omega
    have hP := costLe_qParty Cset
    have hB := costLe_qBack Cset
    cases nq
    all_goals dsimp only [agmwSimNetWord, agmwSimStartWireWord, agmwSimFinalizeWireWord,
      agmwSimStartOpenWord, agmwSimSendOpenWord, agmwSimFinalizeOpenWord, agmwSimAbortWord]
    all_goals repeat' first
      | exact .pure _ _
      | with_reducible refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
      | split
    · exact (hB _).bind_pure.mono (hB_le _)
    · refine (OracleComp.IsCostBounded.bind (n := 1) ?_ fun _ => (hB _).bind_pure).mono
        (hD_le _ _)
      dsimp only [agmwSubmitCorruptVoteWord]
      have hV (i : Fin 2) (hm) (w : ℕ) (op) :
          authCost Cset (.inl (i, agmwCorruptVoteWord hm i w op)) ≤ 1 := by
        cases op <;> simp [hcost, agmwCorruptVoteWord]
      split_ifs
      · exact (hP _ _).bind_pure.mono (hV _ _ _ _)
      · exact (hP _ _).bind_pure.mono (hV _ _ _ _)
      · exact .pure _ _
    · exact (hB _).bind_pure.mono (hB_le _)
    · have hpos := Finset.card_pos.mpr ⟨_, ‹_ ∈ Cset›⟩
      refine ((hP _ _).bind fun _ => (hB _).bind fun _ => (hP _ _).bind_pure).mono ?_
      simp only [hcost]
      omega
    · have hpos := Finset.card_pos.mpr ⟨_, ‹_ ∈ Cset›⟩
      refine ((hP _ _).bind_pure.bind fun _ => (hB _).bind_pure).mono ?_
      simp only [hcost]
      omega
    · exact (hB _).bind_pure.mono (hB_le _)
    · exact (hB _).bind_pure.mono (hB_le _)
  · exact .pure _ 0

private def familyCost (Cset : Finset (Fin 2)) : GMWCircuitFamilyRealQ 2 → ℕ
  | .inr (.inr q) => authCost Cset q
  | _ => 0

private theorem costLe_flush (Cset : Finset (Fin 2)) (wIn : ℕ)
    (s : DenseAuthState 2) :
    CostLe (fun _ => 1) (gmwFamilyFlushCorrupt wIn Cset s) Cset.card := by
  have hq (q) := ProbOracleComp.IsQueryBounded.query
    (spec := netSpec (GMWCircuitFamilyIdealQ 2) (GMWCircuitFamilyIdealR 2)) q
  have hstep (c : Fin 2) (x) : CostLe (fun _ => 1) (if c ∈ Cset then do
      let _ ← queryNet (NetQ := GMWCircuitFamilyIdealQ 2) (NetR := GMWCircuitFamilyIdealR 2)
        (.inl (c, x))
      pure ()
    else pure ()) (if c ∈ Cset then 1 else 0) := by
    split_ifs
    · exact (hq _).bind_pure
    · exact .pure _ 0
  have hcard : ∀ S : Finset (Fin 2),
      (if (0 : Fin 2) ∈ S then 1 else 0) + (if (1 : Fin 2) ∈ S then 1 else 0) = S.card := by
    decide
  rw [← hcard]
  exact (hstep 0 _).bind fun _ => ((hstep 1 _).bind_pure (f := id))

private theorem familyBounded (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) (κ : ℕ)
    (Cset : Finset (Fin 2)) (q : GMWCircuitFamilyRealQ 2) (s : DenseAuthState 2) :
    CostLe (fun _ => 1) (((maliciousGMWCircuitFamilySim 2 wIn wOut C κ Cset).handle q).run s)
      (familyCost Cset q) := by
  have hq (q) := ProbOracleComp.IsQueryBounded.query
    (spec := netSpec (GMWCircuitFamilyIdealQ 2) (GMWCircuitFamilyIdealR 2)) q
  have hpoll : CostLe (fun _ => 1) (gmwFamilyPollSubmitted 2) 1 :=
    (hq _).bind_zero_right fun r => by rcases r with _ | (_ | _) <;> exact .pure _ 0
  rcases q with _ | ⟨⟩ | aq
  · exact .pure _ 0
  · exact .pure _ 0
  by_cases hU : Cset = Finset.univ
  · rcases aq with ⟨i, x⟩ | bq <;>
      simp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run, hU,
        ↓reduceIte] <;> exact .pure _ _
  rcases aq with ⟨i, x⟩ | bq <;>
    simp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run, hU,
      ↓reduceIte, familyCost, authCost]
  · split_ifs
    · cases x with
      | queryOpen _ =>
        refine hpoll.bind (m := 1) fun _ => OracleComp.IsCostBounded.bind_pure ?_
        dsimp only [gmwFamilyCorruptOpenReply]
        split_ifs
        · exact .pure _ 1
        · exact (hq _).bind_zero_right fun r => by
            rcases r with (_ | (_ | _)) | _ <;> exact .pure _ 0
        all_goals exact .pure _ 1
      | _ => exact hpoll.bind_zero_right fun _ => .pure _ 0
    · exact .pure _ _
  · cases bq with
    | abort =>
      refine hpoll.bind (m := 1) fun _ => ?_
      dsimp only
      split_ifs
      · exact (hq _).bind_pure
      · exact .pure _ 1
    | deliverOpen w r =>
      refine (hpoll.bind (m := Cset.card + 1) fun _ => OracleComp.IsCostBounded.bind_pure ?_).mono
        (show 1 + (Cset.card + 1) ≤ Cset.card + 2 by omega)
      dsimp only [gmwFamilyDeliverOpenSync]
      split_ifs
      · exact (costLe_flush Cset _ _).bind fun _ => (hq _).bind_pure
      · exact (costLe_flush Cset _ _).bind fun _ => .pure _ 1
      · exact .pure _ _
    | _ => exact hpoll.bind_zero_right fun _ => .pure _ 0

private theorem isExtQueryBounded_of_authBounded {NQ NR : Type} {S : AuthSim NQ NR} {κ : ℕ}
    {Cset : Finset (Fin 2)} (hS : AuthBounded S κ Cset) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) :
    (compSim (maliciousGMWCircuitFamilySim 2 wIn wOut C) (hybridSim (NetQ := Unit) (NetR := Unit)
      (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) S) κ Cset).IsExtQueryBounded
        (maliciousGMW2SimExtBound Cset) := by
  refine fun q s => costLe_comp (familyBounded wIn wOut C κ Cset) ?_
  rcases q with p | ⟨⟩ | aq
  · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
      (ProbOracleComp.isCostBounded_query (familyCost Cset) (Sum.inl p))).mono (Nat.zero_le _)
  · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
      (ProbOracleComp.isCostBounded_query (familyCost Cset) (Sum.inr (.inl ())))).mono
        (Nat.zero_le _)
  · refine costLe_liftSubNet (c₁ := authCost Cset) (fun _ => rfl) ?_
    refine ((hS aq s.1).bind_pure).mono ?_
    rcases aq with _ | _ | _ <;> simp [outerCost]

/-- Each activation of the simulator over `(fHComAndWord, fMulOTWord)` makes at most
`maliciousGMW2SimExtBound Cset` queries to its ideal functionality, in every state. -/
theorem isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHComAnd (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) (κ : ℕ)
    (Cset : Finset (Fin 2)) :
    (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C κ Cset).IsExtQueryBounded
      (maliciousGMW2SimExtBound Cset) :=
  isExtQueryBounded_of_authBounded ((authBounded_simWord _ κ Cset).comp _) wIn wOut C

/-- Each activation of the simulator over `(fHCom2Word, fMulOTWord)` makes at most
`maliciousGMW2SimExtBound Cset` queries to its ideal functionality, in every state. -/
theorem isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHCom2 (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) (κ : ℕ)
    (Cset : Finset (Fin 2)) :
    (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C κ Cset).IsExtQueryBounded
      (maliciousGMW2SimExtBound Cset) :=
  isExtQueryBounded_of_authBounded (((authBounded_simWord _ κ Cset).comp _).comp _) wIn wOut C

/-- Each activation of the simulator over `fot Bool` makes at most `maliciousGMW2SimExtBound Cset`
queries to its ideal functionality, in every state. -/
theorem isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfBitOT (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) (κ : ℕ)
    (Cset : Finset (Fin 2)) :
    (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C κ Cset).IsExtQueryBounded
      (maliciousGMW2SimExtBound Cset) :=
  isExtQueryBounded_of_authBounded ((authBounded_simWord _ κ Cset).comp _) wIn wOut C

/-! ### Outer-query forwarding -/

-- Every state of `S` embeds an `AGMWSimWordState` on which outer commands run `agmwSimNetWord`.
private def OuterForwards {NQ NR : Type} (S : AuthSim NQ NR) (κ c : ℕ) (Cset : Finset (Fin 2)) :
    Prop :=
  ∀ s : (S κ Cset).State, ∃ (mk : AGMWSimWordState → (S κ Cset).State) (sW : AGMWSimWordState),
    mk sW = s ∧ ∀ nq sW', ((S κ Cset).handle (.inr (.inl nq))).run (mk sW') =
      (fun sW'' => (.inr (.inl .ack), mk sW'')) <$> agmwSimNetWord c Cset nq sW'

private theorem outerForwards_simWord (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin 2)) :
    OuterForwards (authGMW2SimWord cap) κ (cap κ) Cset :=
  fun s => ⟨id, s, rfl, fun _ _ => rfl⟩

private theorem OuterForwards.comp {SIn SOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {T : AuthSim (RoutedNetQ 2 SIn NQ₂) (RoutedNetR SOut NR₂)} {κ c : ℕ} {Cset : Finset (Fin 2)}
    (hT : OuterForwards T κ c Cset)
    (M : Adversary 2 (RoutedNetQ 2 SIn NQ₁) (RoutedNetR SOut NR₁) (RoutedNetQ 2 SIn NQ₂)
      (RoutedNetR SOut NR₂)) :
    OuterForwards (compSim T (hybridSim M)) κ c Cset := fun s => by
  obtain ⟨mk, sW, hs, hT⟩ := hT s.2
  refine ⟨fun x => (s.1, mk x), sW, Prod.ext rfl hs, fun nq sW' => ?_⟩
  have hM : ((hybridSim (In := AuthGMWInput 2) (Out := AuthGMWOutput) (NetQ := AGMWNetQ)
      (NetR := AGMWNetR) M κ Cset).handle (.inr (.inl nq))).run s.1 =
        (fun r => (outerReply r, s.1)) <$> ProbOracleComp.query (.inr (.inl nq)) := rfl
  change Equiv.prodAssoc _ _ _ <$> (T κ Cset).runFrom (((hybridSim M κ Cset).handle
    (.inr (.inl nq))).run s.1) (mk sW') = _
  rw [hM]
  simp only [Machine.runFrom_map, Machine.runFrom_query, hT, Functor.map_map]
  rfl

private abbrev familySim (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) {NQ NR : Type}
    (S : AuthSim NQ NR) :=
  compSim (maliciousGMWCircuitFamilySim 2 wIn wOut C) (hybridSim (NetQ := Unit) (NetR := Unit)
      (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) S)

private abbrev liftAuth {α : Type} (p : ProbOracleComp AGMWIdealNetSpec α) :=
  liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (NetQ := Unit)
    (NetR := Unit) p

private theorem familySim_outer {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)} {NQ NR : Type}
    {S : AuthSim NQ NR} {κ c : ℕ} {Cset : Finset (Fin 2)}
    {mk : AGMWSimWordState → (S κ Cset).State} (nq : AGMWNetQ) (sW : AGMWSimWordState)
    (hS : ((S κ Cset).handle (.inr (.inl nq))).run (mk sW) =
      (fun sW'' => (.inr (.inl .ack), mk sW'')) <$> agmwSimNetWord c Cset nq sW)
    (sD : DenseAuthState 2) :
    ((familySim wIn wOut C S κ Cset).handle (.inr (.inr (.inr (.inl nq))))).run (mk sW, sD) =
      (fun y => (.inr (.inr (.inr (.inl .ack))), (mk y.1, y.2))) <$>
        (maliciousGMWCircuitFamilySim 2 wIn wOut C κ Cset).runFrom
          (liftAuth (agmwSimNetWord c Cset nq sW)) sD := by
  change Equiv.prodAssoc _ _ _ <$> (maliciousGMWCircuitFamilySim 2 wIn wOut C κ Cset).runFrom
    (liftAuth (((fun r => Sum.inr (Sum.inr r)) <$>
      (S κ Cset).handle (.inr (.inl nq))).run (mk sW))) sD = _
  rw [StateT.run_map, hS]
  simp only [liftAuth, liftSubNet, Functor.map_map, OracleComp.interpret_map]
  exact (congrArg _ (Machine.runFrom_map _ _ _ _)).trans (Functor.map_map _ _ _)

private theorem family_query {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)} {κ : ℕ}
    {Cset : Finset (Fin 2)} {α : Type} (q : RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
    (k : RoutedNetR AuthGMWOutput (AuthGMWBackR 2) → ProbOracleComp AGMWIdealNetSpec α)
    (s : DenseAuthState 2) :
    let G := maliciousGMWCircuitFamilySim 2 wIn wOut C κ Cset
    G.runFrom (liftAuth (queryNet q >>= k)) s =
      (G.handle (.inr (.inr q))).run s >>= fun p =>
        G.runFrom (liftAuth (k (subReply p.1))) p.2 := rfl

/-! ### Exactness at width one -/

-- External calls on the path where every reply is `r` and every private coin is `0`.
private def extCalls {Q R α : Type} (r : R) : ProbOracleComp (netSpec Q R) α → ℕ
  | .pure _ => 0
  | .liftBind (.inl _) k => extCalls r (k 0)
  | .liftBind (.inr _) k => extCalls r (k r) + 1

private abbrev idCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) :=
  Circuit.wiring Boolean.signature id

private abbrev idSim :=
  maliciousGMWCircuitFamilySim 2 (fun _ => 1) (fun _ => 1) (fun _ => idCircuit)

-- A state in which the opening of wire `w` to party `r` is started and its pad is delivered.
private def sharpWord (w : ℕ) (r : Fin 2) : AGMWSimWordState :=
  let b : HComWordState := { cap := 100, opened := [(agmwLinOpen w r, false)]
                             openDelivered := [agmwLinOpen w r] }
  { parties := { party0 := { openStarted := [(w, r)] }, party1 := { openStarted := [(w, r)] } }
    hm := { flags := { shares := [(agmwMulPad w r, (false, false))], deliv0 := [agmwMulPad w r]
                       deliv1 := [agmwMulPad w r] }
            hcomAnd := { hcom := { bank0 := b, bank1 := b } } } }

-- A state in which every wire except `w` has been opened to both parties.
private def sharpDense (w : ℕ) : DenseAuthState 2 :=
  { wires := List.replicate 8 (some false), inputVal := List.replicate 8 (fun _ => none)
    wireCmd := List.replicate 8 (fun _ => none), openVote := List.replicate 8 (fun _ _ => true)
    opened := (List.replicate 8 (fun _ => true)).set w (fun _ => false)
    aborted := false, canAbort := true }

section
open HComMulWordState HCom2WordState HComOutput HComAndOutput

private theorem extractMulShare_sharpWord (i : Fin 2) (w : ℕ) (r : Fin 2)
    (h : agmwMulPad w r < 100) : (agmwExtractMulShare ((sharpWord w r).hm.stepInput i
      (.queryMul (agmwMulPad w r))).1).isSome = true := by
  rw [congrArg Prod.fst (stepInput_toHComMulState _ _ _)]
  simp only [HComMulState.stepInput, toHComMulState_cap]
  fin_cases i <;> simp [toHComMulState, mulSlot, cap, mkBool2, sharpWord, agmwExtractMulShare, h]

-- One authenticated-GMW query costs one status poll plus the calls of its handler `body`.
private theorem calls_step {α κ Cset q} {s : DenseAuthState 2} {k : _ → ProbOracleComp _ α}
    (body : DenseAuthState 2 → ProbOracleComp _ (GMWCircuitFamilyRealR 2 × DenseAuthState 2))
    (hs : s.Valid 8) (hq : ((idSim κ Cset).handle (.inr (.inr q))).run s =
      gmwFamilyPollSubmitted 2 >>= fun b => body ((s.normalizeCap 8).syncHonest 8 1
        (gmwCodeWireSpec 2 1 idCircuit.code) (gmwCodePartyOpenWires 2 1 idCircuit.code) Cset b)) :
    extCalls (.inr .ack) ((idSim κ Cset).runFrom (liftAuth (queryNet q >>= k)) s) =
      extCalls (.inr .ack) (body s >>= fun p =>
        (idSim κ Cset).runFrom (liftAuth (k (subReply p.1))) p.2) + 1 := by
  rw [family_query, hq]
  refine congrArg (extCalls (.inr .ack) · + 1) (congrArg (· >>= _) (congrArg body ?_))
  rw [DenseAuthState.normalizeCap_eq_self_of_valid hs, DenseAuthState.syncHonest_eq]
  cases s
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, DenseAuthState.mk.injEq,
    true_and, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> exact List.ext_getElem (by simp [hs.inputVal_length,
    hs.wireCmd_length, hs.openVote_length]) fun i _ hi => by simp [List.getD_eq_getElem?_getD, hi]

private theorem simExtBound_le_of_forwards {NQ NR : Type} {S : AuthSim NQ NR} {κ t : ℕ}
    {Cset : Finset (Fin 2)} (hS : OuterForwards S κ 8 Cset)
    (h : (familySim (fun _ => 1) (fun _ => 1) (fun _ => idCircuit) S κ Cset).IsExtQueryBounded t) :
    maliciousGMW2SimExtBound Cset ≤ t := by
  obtain ⟨s, -⟩ := (S κ Cset).init.eval.support_nonempty
  obtain ⟨mk, -, -, hS⟩ := hS s
  have hv (w) : (sharpDense w).Valid 8 := ⟨rfl, rfl, rfl, rfl, by simp [sharpDense],
    fun _ hr _ _ h => by cases (List.eq_of_mem_replicate hr) ▸ h⟩
  have hle (nq sW sD) : extCalls (.inr .ack)
      ((idSim κ Cset).runFrom (liftAuth (agmwSimNetWord 8 Cset nq sW)) sD) ≤ t :=
    ((OracleComp.isCostBounded_map_iff _ _ _).mp
      (familySim_outer nq sW (hS nq sW) sD ▸ h (.inr (.inr (.inr (.inl nq)))) (mk sW, sD))).rec
      (motive := fun p b _ => extCalls (.inr .ack) p ≤ b) (fun _ _ => Nat.zero_le _)
      fun q _ _ _ ih => by
        cases q with | inl => exact ih 0 | inr => exact Nat.succ_le_succ (ih (.inr .ack))
  have hsend (r : Fin 2) : extCalls (.inr .ack) ((idSim κ {r}).runFrom
      (liftAuth (agmwSimNetWord 8 {r} (.sendOpen 6 r) (sharpWord 6 r))) (sharpDense 6)) = 6 := by
    simp only [agmwSimNetWord, agmwSimSendOpenWord,
      extractMulShare_sharpWord _ 6 r ((by decide : ∀ r, agmwMulPad 6 r < 100) r)]
    fin_cases r
    all_goals
      rw [ite_eq_left (by decide), ite_eq_left (by decide)]
      simp only [qAGMWIdealParty, qAGMWIdealBack, bind_assoc]
      rw [calls_step (fun s => pure (.inr (.inr (.inl (s.stepInput 8 _ (.openTo 6 _)).1)),
          (s.stepInput 8 _ (.openTo 6 _)).2)) (hv 6) rfl]
      simp only [show (sharpDense 6).stepInput 8 _ (.openTo 6 _) = (none, sharpDense 6) by
        simp [DenseAuthState.stepInput, sharpDense], pure_bind, subReply]
      rw [calls_step (fun s₁ => let s₂ := (s₁.stepBackdoor 8 (.deliverOpen 6 _)).2
          gmwFamilyDeliverOpenSync 1 idCircuit.code _ s₁ s₂ 6 _ >>= fun _ =>
            pure (.inr (.inr (.inr .ack)), s₂)) (hv 6) rfl]
      change extCalls (.inr .ack) ((idSim κ _).runFrom (liftAuth (queryNet (.inl (_, .queryOpen 6))
        >>= _)) ((sharpDense 6).stepBackdoor 8 (.deliverOpen 6 _)).2) + 2 + 1 + 1 = 6
      rw [calls_step (fun s => gmwFamilyCorruptOpenReply 1 idCircuit.code s _ 6 >>= fun rep =>
        pure (.inr (.inr (.inl rep)), s)) ((hv 6).stepBackdoor _) rfl]
      rfl
  rcases (by decide : ∀ T : Finset (Fin 2), T = Finset.univ ∨ T = ∅ ∨ T = {0} ∨ T = {1})
    Cset with rfl | rfl | rfl | rfl
  · exact Nat.zero_le _
  · refine (hle (.finalizeOpen 5 0) (sharpWord 5 0) (sharpDense 5)).trans' ?_
    have hex : (agmwExtractOpened ((sharpWord 5 0).hm.stepInput 0
        (.queryOpen (agmwLinOpen 5 0))).1).isSome = true := by
      rw [congrArg Prod.fst (stepInput_toHComMulState _ _ _)]
      simp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
        HCom2State.stepInput, HComState.stepReceiver, toHComMulState_cap]
      simp [toHComMulState, toHCom2State, bank, HComWordState.toHComState, cap, sharpWord,
        agmwExtractOpened, agmwLinOpen, agmwSlotShare, agmwSlotPad, toAnd, toMul]
    simp only [agmwSimNetWord, agmwSimFinalizeOpenWord, extractMulShare_sharpWord 0 5 0 (by decide),
      hex, Finset.notMem_empty, ↓reduceIte, qAGMWIdealBack, pure_bind, bind_assoc]
    rw [ite_eq_left (by decide), calls_step (fun s₁ =>
      let s₂ := (s₁.stepBackdoor 8 (.deliverOpen 5 0)).2
      gmwFamilyDeliverOpenSync 1 idCircuit.code ∅ s₁ s₂ 5 0 >>= fun _ =>
        pure (.inr (.inr (.inr .ack)), s₂)) (hv 5) rfl]
    exact le_rfl
  · exact (hsend 0).ge.trans (hle _ _ _)
  · exact (hsend 1).ge.trans (hle _ _ _)

end

private theorem outerForwards_idCircuit (κ : ℕ) (Cset : Finset (Fin 2)) :
    OuterForwards (authGMW2SimWord (gmwCircuitFamilyCap 2 (fun _ => 1) (fun _ => 1)
      fun _ => idCircuit)) κ 8 Cset :=
  (show gmwCircuitFamilyCap 2 (fun _ => 1) (fun _ => 1) (fun _ => idCircuit) κ = 8 from
    (gmwCircuitFamilyCap_eq_code 2 _ _ _ κ).trans rfl) ▸ outerForwards_simWord _ κ Cset

/-- At width one with the identity circuit, `maliciousGMW2SimExtBound Cset` is the least
per-activation external-query budget of `maliciousGMW2CircuitFamilyDummySimOfHCom2`, for every `κ`
and `Cset`. -/
theorem isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHCom2_iff_of_width_one (κ : ℕ)
    (Cset : Finset (Fin 2)) (t : ℕ) :
    (maliciousGMW2CircuitFamilyDummySimOfHCom2 (fun _ => 1) (fun _ => 1)
      (fun _ => Circuit.wiring Boolean.signature id) κ Cset).IsExtQueryBounded t ↔
        maliciousGMW2SimExtBound Cset ≤ t :=
  ⟨simExtBound_le_of_forwards (((outerForwards_idCircuit κ Cset).comp _).comp _),
    (isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHCom2 _ _ _ κ Cset).mono⟩

/-- At width one with the identity circuit, `maliciousGMW2SimExtBound Cset` is the least
per-activation external-query budget of `maliciousGMW2CircuitFamilyDummySimOfHComAnd`, for every `κ`
and `Cset`. -/
theorem isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHComAnd_iff_of_width_one (κ : ℕ)
    (Cset : Finset (Fin 2)) (t : ℕ) :
    (maliciousGMW2CircuitFamilyDummySimOfHComAnd (fun _ => 1) (fun _ => 1)
      (fun _ => Circuit.wiring Boolean.signature id) κ Cset).IsExtQueryBounded t ↔
        maliciousGMW2SimExtBound Cset ≤ t :=
  ⟨simExtBound_le_of_forwards ((outerForwards_idCircuit κ Cset).comp _),
    (isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHComAnd _ _ _ κ Cset).mono⟩

/-- At width one with the identity circuit, `maliciousGMW2SimExtBound Cset` is the least
per-activation external-query budget of `maliciousGMW2CircuitFamilyDummySimOfBitOT`, for every `κ`
and `Cset`. -/
theorem isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfBitOT_iff_of_width_one (κ : ℕ)
    (Cset : Finset (Fin 2)) (t : ℕ) :
    (maliciousGMW2CircuitFamilyDummySimOfBitOT (fun _ => 1) (fun _ => 1)
      (fun _ => Circuit.wiring Boolean.signature id) κ Cset).IsExtQueryBounded t ↔
        maliciousGMW2SimExtBound Cset ≤ t :=
  ⟨simExtBound_le_of_forwards ((outerForwards_idCircuit κ Cset).comp _),
    (isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfBitOT _ _ _ κ Cset).mono⟩

/-! ### Exact fuel thresholds on probe environments -/

private abbrev abortQ {NQ : Type} : RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ AuthQ NQ) :=
  .inr (.inr (.inr (.inl .abort)))

private theorem familySim_abort (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) {NQ NR : Type}
    {S : AuthSim NQ NR} {κ c : ℕ} {Cset : Finset (Fin 2)} (hS : OuterForwards S κ c Cset)
    (h0 : Cset ≠ ∅) (hU : Cset ≠ Finset.univ) (s) :
    ∃ f : GMWCircuitFamilyIdealR 2 → _, ((familySim wIn wOut C S κ Cset).handle abortQ).run s =
      queryNet (.inr .query) >>= fun r₁ => queryNet (.inr .abort) >>= fun _ => pure (f r₁) := by
  obtain ⟨sS, sD⟩ := s
  obtain ⟨mk, sW, rfl, h⟩ := hS sS
  have hmem : ∀ T : Finset (Fin 2), T ≠ ∅ → T ≠ Finset.univ →
      ((0 : Fin 2) ∈ T ∨ (1 : Fin 2) ∈ T) ∧ ¬ ((0 : Fin 2) ∈ T ∧ (1 : Fin 2) ∈ T) := by decide
  have hN : agmwSimNetWord c Cset .abort sW = qAGMWIdealBack .abort >>= fun _ =>
      pure { sW with parties := agmwSetAbortWord Cset sW.parties } := by
    obtain ⟨h₁, h₂⟩ := hmem Cset h0 hU
    exact (ite_eq_left h₁).trans (ite_eq_right h₂)
  have hrun := familySim_outer (wIn := wIn) (wOut := wOut) (C := C) .abort sW (h _ _) sD
  rw [hN, qAGMWIdealBack, bind_assoc] at hrun
  refine Exists.imp (fun _ => (hrun.trans (congrArg _ (family_query _ _ sD))).trans) ?_
  dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run,
    gmwFamilyPollSubmitted]
  rw [ite_eq_right hU]
  simp only [Finset.ne_empty_iff_nonempty.mp h0, ↓reduceIte, map_bind, bind_assoc]
  have key {β : Type} (K : GMWCircuitFamilyIdealR 2 → ProbOracleComp
      (netSpec (GMWCircuitFamilyIdealQ 2) (GMWCircuitFamilyIdealR 2)) β)
      (hK : ∀ r₁, ∃ y, K r₁ = queryNet (.inr .abort) >>= fun _ => pure y) :
      ∃ f : GMWCircuitFamilyIdealR 2 → β, queryNet (.inr .query) >>= K =
        queryNet (.inr .query) >>= fun r₁ => queryNet (.inr .abort) >>= fun _ => pure (f r₁) := by
    choose f hf using hK
    exact ⟨f, congrArg _ (funext hf)⟩
  refine key _ fun r₁ => ?_
  rcases r₁ with _ | (_ | _) <;> exact ⟨_, rfl⟩

section Probes

variable {wIn wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool} {N M : Type}
  {D : Adversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) N) (RoutedNetR (SFEOutput (List Bool)) M)
    (GMWCircuitFamilyIdealQ 2) (GMWCircuitFamilyIdealR 2)}
  {κ : ℕ} {Cset : Finset (Fin 2)} {q : RoutedNetQ 2 (SFEInput (List Bool)) N}

private theorem ideal_two_query_threshold
    (hD : ∀ s, ∃ f : GMWCircuitFamilyIdealR 2 → _, ((D κ Cset).handle q).run s =
      queryNet (.inr .query) >>= fun r₁ => queryNet (.inr .abort) >>= fun _ => pure (f r₁))
    (z : List Bool) (fuel : ℕ) :
    (TypedPush.run (ucTypedPushSystem (fsfePolyTime 2 wIn wOut F).toProtocol D Cset
      (pushProbeEnv q) κ) z fuel).eval = PMF.pure (if 7 ≤ fuel then some true else none) := by
  let Sys := ucTypedPushSystem (fsfePolyTime 2 wIn wOut F).toProtocol D Cset
    (pushProbeEnv q) κ
  have hi (done : Bool) : (TypedPush.run Sys z (done.toNat + 6)).eval =
      PMF.pure (if done then some true else none) := by
    rw [eval_run, eval_init_ucTypedPushSystem]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun st hst => ?_
    supp_cases hst with ⟨sA, -, sP, -, rfl⟩
    obtain ⟨f, hf⟩ := hD sA
    have hadv : (Sys.comp .adv).handle ⟨.advQuery, q⟩ (UCAdvState.idle sA) =
        pure (.emit .netQuery (.inr .query), .waiting _) :=
      (congrArg (fun p => ucAdvAction <$> UC.advance p) hf).trans rfl
    have hne := Finset.notMem_empty (α := PushRole)
    rw [runFrom_succ_env_of_pure Sys (done.toNat + 5) rfl rfl rfl,
      runFrom_succ_node_of_pure Sys (done.toNat + 4) (i := .adv) rfl rfl (hne _) hadv,
      runFrom_succ_node_of_pure Sys (done.toNat + 3) (i := .proto) rfl rfl (hne _) rfl,
      runFrom_succ_node_of_pure Sys (done.toNat + 2) (i := .adv) rfl rfl (hne _) rfl,
      runFrom_succ_node_of_pure Sys (done.toNat + 1) (i := .proto) rfl rfl (hne _) rfl,
      runFrom_succ_node_of_pure Sys done.toNat (i := .adv) rfl rfl (hne _) rfl]
    cases done with
    | false =>
      rw [Bool.toNat_false, runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
      rfl
    | true =>
      rw [Bool.toNat_true, runFrom_succ_env_of_pure Sys 0 rfl rfl rfl, runFrom_zero,
        ProbComp.eval_pure, PMF.pure_map]
      rfl
  have h₇ : (TypedPush.run Sys z 7).eval = PMF.pure (some true) := hi true
  split_ifs with hf
  · exact (eval_run_eq_of_none_eq_zero Sys z (by simp [h₇]) hf).trans h₇
  · exact eval_run_eq_pure_none_of_le Sys z (by omega) (hi false)

private theorem ite_getD_eq (p₁ p₂ : Prop) [Decidable p₁] [Decidable p₂] :
    (if (if p₁ then some true else none).getD false = (if p₂ then some true else none).getD false
      then 0 else 1 : ℝ≥0) = if (p₁ ↔ p₂) then 0 else 1 := by
  by_cases p₁ <;> by_cases p₂ <;> simp_all

private theorem zero_query_probe
    (hD : ∀ s, ∃ r s', ((D κ Cset).handle q).run s = pure (r, s'))
    (π : Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) N M) (z : List Bool)
    (bZ fuel₁ fuel₂ : ℕ) :
    Game.advantage
      (typedPushGame (ucTypedPushSystem π (dummyAdversary 2 _ _) Cset
        (repeatPushProbeEnv q bZ) κ) z fuel₁)
      (typedPushGame (ucTypedPushSystem (fsfePolyTime 2 wIn wOut F).toProtocol D Cset
        (repeatPushProbeEnv q bZ) κ) z fuel₂) =
      if (ucPullBridgeFuel bZ 1 ≤ fuel₁ ↔ ucPullBridgeFuel bZ 0 ≤ fuel₂) then 0 else 1 := by
  have pick {p : ℕ → PMF (Option Bool)} {t : ℕ} (h : (∀ f, f < t → p f = PMF.pure none) ∧
      ∀ f, t ≤ f → p f = PMF.pure (some true)) (f : ℕ) :
      p f = PMF.pure (if t ≤ f then some true else none) := by
    split_ifs with hf
    · exact h.2 f hf
    · exact h.1 f (not_le.mp hf)
  exact (advantage_typedPushGame_of_eval_run_eq_pure
    (pick (eval_run_repeatPushProbeEnv_dummy π Cset q κ z bZ) fuel₁)
    (pick (eval_run_repeatPushProbeEnv_of_reply _ D Cset q κ z bZ hD) fuel₂)).trans
      (ite_getD_eq _ _)

private theorem two_query_probe
    (hD : ∀ s, ∃ f : GMWCircuitFamilyIdealR 2 → _, ((D κ Cset).handle q).run s =
      queryNet (.inr .query) >>= fun r₁ => queryNet (.inr .abort) >>= fun _ => pure (f r₁))
    (π : Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) N M) (z : List Bool)
    (fuel₁ fuel₂ : ℕ) :
    Game.advantage
      (typedPushGame (ucTypedPushSystem π (dummyAdversary 2 _ _) Cset (pushProbeEnv q) κ) z
        fuel₁)
      (typedPushGame (ucTypedPushSystem (fsfePolyTime 2 wIn wOut F).toProtocol D Cset
        (pushProbeEnv q) κ) z fuel₂) =
      if (5 ≤ fuel₁ ↔ 7 ≤ fuel₂) then 0 else 1 := by
  have hr : (TypedPush.run (ucTypedPushSystem π (dummyAdversary 2 _ _) Cset (pushProbeEnv q)
      κ) z fuel₁).eval = PMF.pure (if 5 ≤ fuel₁ then some true else none) := by
    split_ifs with hf
    · exact eval_run_typedPush_pushProbeEnv_five π Cset _ κ z hf
    · exact eval_run_eq_pure_none_of_le _ z (by omega)
        (eval_run_typedPush_pushProbeEnv_four π Cset _ κ z)
  exact (advantage_typedPushGame_of_eval_run_eq_pure hr
    (ideal_two_query_threshold hD z fuel₂)).trans (ite_getD_eq _ _)

end Probes

/-- **Exact fuel thresholds over `(fHCom2Word, fMulOTWord)`**, for every `F`, circuit family, `κ`,
`Cset`, and pair of fuels, as the exact distinguishing advantage of the real run against
`dummyAdversary` and the ideal run against the simulator. On `bZ` queries to the outer `Unit`
channel, the real run completes from `4 * bZ + 1` steps on and the ideal run from `2 * bZ + 1`; on
one `AGMWNetQ.abort` under partial corruption, the real run completes from `5` and the ideal run
from `7`. Each advantage is `0` when both or neither run completes and `1` otherwise. -/
theorem advantage_typedPushGame_maliciousGMW2OfHCom2_fsfePolyTime_probe {wIn wOut : ℕ → ℕ}
    (F : ℕ × List Bool → List Bool)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) (κ : ℕ)
    (Cset : Finset (Fin 2)) (z : List Bool) :
    let adv Z fuel₁ fuel₂ := Game.advantage
      (typedPushGame (ucTypedPushSystem (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C)
        (dummyAdversary 2 _ _) Cset Z κ) z fuel₁)
      (typedPushGame (ucTypedPushSystem (fsfePolyTime 2 wIn wOut F).toProtocol
        (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) Cset Z κ) z fuel₂)
    (∀ bZ fuel₁ fuel₂, adv (repeatPushProbeEnv (.inr (.inl ())) bZ) fuel₁ fuel₂ =
      if (ucPullBridgeFuel bZ 1 ≤ fuel₁ ↔ ucPullBridgeFuel bZ 0 ≤ fuel₂) then 0 else 1) ∧
    (Cset ≠ ∅ → Cset ≠ Finset.univ → ∀ fuel₁ fuel₂,
      adv (pushProbeEnv (.inr (.inr (.inr (.inl .abort))))) fuel₁ fuel₂ =
        if (5 ≤ fuel₁ ↔ 7 ≤ fuel₂) then 0 else 1) := by
  have h₁ := zero_query_probe (wIn := wIn) (wOut := wOut) (F := F) (κ := κ) (Cset := Cset)
    (D := maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) (q := .inr (.inl ()))
    (fun _ => ⟨_, _, rfl⟩) (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C) z
  have h₂ h0 hU := two_query_probe (wIn := wIn) (wOut := wOut) (F := F)
    (D := maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C)
    (q := .inr (.inr (.inr (.inl .abort))))
    (familySim_abort wIn wOut C (((outerForwards_simWord _ κ Cset).comp _).comp _) h0 hU)
    (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C) z
  dsimp only
  exact ⟨h₁, h₂⟩

/-- **Exact fuel thresholds over `(fHComAndWord, fMulOTWord)`**, for every `F`, circuit family, `κ`,
`Cset`, and pair of fuels, as the exact distinguishing advantage of the real run against
`dummyAdversary` and the ideal run against the simulator. On `bZ` queries to the outer `Unit`
channel, the real run completes from `4 * bZ + 1` steps on and the ideal run from `2 * bZ + 1`; on
one `AGMWNetQ.abort` under partial corruption, the real run completes from `5` and the ideal run
from `7`. Each advantage is `0` when both or neither run completes and `1` otherwise. -/
theorem advantage_typedPushGame_maliciousGMW2OfHComAnd_fsfePolyTime_probe {wIn wOut : ℕ → ℕ}
    (F : ℕ × List Bool → List Bool)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) (κ : ℕ)
    (Cset : Finset (Fin 2)) (z : List Bool) :
    let adv Z fuel₁ fuel₂ := Game.advantage
      (typedPushGame (ucTypedPushSystem (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C)
        (dummyAdversary 2 _ _) Cset Z κ) z fuel₁)
      (typedPushGame (ucTypedPushSystem (fsfePolyTime 2 wIn wOut F).toProtocol
        (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) Cset Z κ) z fuel₂)
    (∀ bZ fuel₁ fuel₂, adv (repeatPushProbeEnv (.inr (.inl ())) bZ) fuel₁ fuel₂ =
      if (ucPullBridgeFuel bZ 1 ≤ fuel₁ ↔ ucPullBridgeFuel bZ 0 ≤ fuel₂) then 0 else 1) ∧
    (Cset ≠ ∅ → Cset ≠ Finset.univ → ∀ fuel₁ fuel₂,
      adv (pushProbeEnv (.inr (.inr (.inr (.inl .abort))))) fuel₁ fuel₂ =
        if (5 ≤ fuel₁ ↔ 7 ≤ fuel₂) then 0 else 1) := by
  have h₁ := zero_query_probe (wIn := wIn) (wOut := wOut) (F := F) (κ := κ) (Cset := Cset)
    (D := maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) (q := .inr (.inl ()))
    (fun _ => ⟨_, _, rfl⟩) (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C) z
  have h₂ h0 hU := two_query_probe (wIn := wIn) (wOut := wOut) (F := F)
    (D := maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C)
    (q := .inr (.inr (.inr (.inl .abort))))
    (familySim_abort wIn wOut C ((outerForwards_simWord _ κ Cset).comp _) h0 hU)
    (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C) z
  dsimp only
  exact ⟨h₁, h₂⟩

/-- **Exact fuel thresholds over `fot Bool`**, for every `F`, circuit family, `κ`, `Cset`, and pair
of fuels, as the exact distinguishing advantage of the real run against `dummyAdversary` and the
ideal run against the simulator. On `bZ` queries to the outer `Unit` channel, the real run completes
from `4 * bZ + 1` steps on and the ideal run from `2 * bZ + 1`; on one `AGMWNetQ.abort` under
partial corruption, the real run completes from `5` and the ideal run from `7`. Each advantage is
`0` when both or neither run completes and `1` otherwise. -/
theorem advantage_typedPushGame_maliciousGMW2OfBitOT_fsfePolyTime_probe {wIn wOut : ℕ → ℕ}
    (F : ℕ × List Bool → List Bool)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) (κ : ℕ)
    (Cset : Finset (Fin 2)) (z : List Bool) :
    let adv Z fuel₁ fuel₂ := Game.advantage
      (typedPushGame (ucTypedPushSystem (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C)
        (dummyAdversary 2 _ _) Cset Z κ) z fuel₁)
      (typedPushGame (ucTypedPushSystem (fsfePolyTime 2 wIn wOut F).toProtocol
        (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) Cset Z κ) z fuel₂)
    (∀ bZ fuel₁ fuel₂, adv (repeatPushProbeEnv (.inr (.inl ())) bZ) fuel₁ fuel₂ =
      if (ucPullBridgeFuel bZ 1 ≤ fuel₁ ↔ ucPullBridgeFuel bZ 0 ≤ fuel₂) then 0 else 1) ∧
    (Cset ≠ ∅ → Cset ≠ Finset.univ → ∀ fuel₁ fuel₂,
      adv (pushProbeEnv (.inr (.inr (.inr (.inl .abort))))) fuel₁ fuel₂ =
        if (5 ≤ fuel₁ ↔ 7 ≤ fuel₂) then 0 else 1) := by
  have h₁ := zero_query_probe (wIn := wIn) (wOut := wOut) (F := F) (κ := κ) (Cset := Cset)
    (D := maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) (q := .inr (.inl ()))
    (fun _ => ⟨_, _, rfl⟩) (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C) z
  have h₂ h0 hU := two_query_probe (wIn := wIn) (wOut := wOut) (F := F)
    (D := maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C)
    (q := .inr (.inr (.inr (.inl .abort))))
    (familySim_abort wIn wOut C ((outerForwards_simWord _ κ Cset).comp _) h0 hU)
    (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C) z
  dsimp only
  exact ⟨h₁, h₂⟩

end Cslib.Crypto.Protocols.UC
