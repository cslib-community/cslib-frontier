/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TwoParty
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# External-Query Budgets and Outer Reductions for Two-Party Randomized SFE Simulators

Proves the exact worst-case per-activation external-query budget of `randSFE2SimOfBitOT`,
`randSFE2SimOfHCom2`, and `randSFE2SimOfHComAnd`, with intermediate `hybridSim` budgets,
subroutine-query collapse, and outer-query / `.abort` reductions for
`RandSFE.TypedPushPolyTimeTwoParty`, `.Sharpness`, and `.Thresholds`.

## Model and scope

Original library infrastructure supporting `#1212` and `#5285` for the fixed-`n` (`n = 2`),
single-session, static-corruption, pull-based simulators of `RandSFE.TwoParty` (no hardness
assumptions). `authGMW2SimWord` answers every `.inr (.inr subQ)` query locally (`0` external
queries), preserved across every lower `hybridSim` layer without unfolding subroutine simulators.
`randSFE2SimExtBound Cset` equals `0` at `Finset.univ`, `2` at `∅`, and `6` at `{0}`/`{1}`,
independent of `κ`, widths, and `C` (sharpness: `.Sharpness`). Total sampling-call
`Machine.IsBounded` bounds are omitted (`eval_exec_ucTypedPushSystem` needs only
`Machine.IsExtQueryBounded`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.randSFE2SimExtBound`: per-activation external-query budget.
* `Cslib.Crypto.Protocols.UC.randSFE2OuterQ`: outer `AGMWNetQ` query embedding.

## Main results

* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFE2OfBitOT_midSim`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFE2OfHCom2_midSim`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFE2OfHComAnd_midSim`: intermediate budgets.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_randSFE2SimOfBitOT_sub_zero`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_randSFE2SimOfHCom2_sub_zero`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_randSFE2SimOfHComAnd_sub_zero`: zero subroutine cost.
* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFE2SimOfBitOT`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFE2SimOfHCom2`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFE2SimOfHComAnd`: full simulator budgets.
* `Cslib.Crypto.Protocols.UC.randSFE2OfBitOT_exists_outer_handle`,
  `Cslib.Crypto.Protocols.UC.randSFE2OfHCom2_exists_outer_handle`,
  `Cslib.Crypto.Protocols.UC.randSFE2OfHComAnd_exists_outer_handle`: outer-query reductions.
* `Cslib.Crypto.Protocols.UC.randSFE2OfBitOT_honest_handle_abort`,
  `Cslib.Crypto.Protocols.UC.randSFE2OfHCom2_honest_handle_abort`,
  `Cslib.Crypto.Protocols.UC.randSFE2OfHComAnd_honest_handle_abort`: `.abort` reductions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability

/-! ### External-query budget and outer-query embedding -/

/-- Worst-case per-activation external-query budget of `randSFE2SimOfBitOT`, `randSFE2SimOfHCom2`,
and `randSFE2SimOfHComAnd` for static corruption set `Cset : Finset (Fin 2)`: `0` under full
corruption, `2` when both parties are honest, and `6` when one party is corrupted. Independent of
`κ`, widths, and the circuit. -/
@[expose] def randSFE2SimExtBound (Cset : Finset (Fin 2)) : ℕ :=
  if Cset = Finset.univ then 0 else if Cset = ∅ then 2 else 6

/-- Embed an outer `AGMWNetQ` scheduling query into the routed real-network port shared by all
three two-party randomized SFE protocols. -/
@[expose] def randSFE2OuterQ {NQ : Type} (nq : AGMWNetQ) :
    RoutedNetQ 2 (SFEInput (List Bool))
      (Unit ⊕ RoutedNetQ 2 (SFEInput (List Bool))
        (Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) (AGMWNetQ ⊕ NQ))) :=
  .inr (.inr (.inr (.inr (.inr (.inl nq)))))

/-! ### Shared cost models and parametric `hybridSim` combinators -/

private abbrev LiftAGMW {SubIn SubOut SubQ SubR α : Type}
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 SubIn SubQ) (RoutedNetR SubOut SubR)) α) :=
  liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
    (NetQ := Unit) (NetR := Unit) p

private abbrev AGMW2SimT (SubQ SubR : Type) :=
  Adversary 2 (RoutedNetQ 2 (AuthGMWInput 2) (AGMWNetQ ⊕ SubQ))
    (RoutedNetR AuthGMWOutput (AGMWNetR ⊕ SubR))
    (RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
    (RoutedNetR AuthGMWOutput (AuthGMWBackR 2))

private abbrev OuterProto2 (SubQ SubR : Type) :=
  Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ RoutedNetQ 2 (SFEInput (List Bool))
      (Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) (AGMWNetQ ⊕ SubQ)))
    (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR AuthGMWOutput (AGMWNetR ⊕ SubR)))

private abbrev GMW2Sim (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ)) :=
  maliciousGMWCircuitFamilySim 2 (fun κ => wIn κ + wRand κ) wOut
    (xorRandCircuit 2 wIn wRand wOut C)

private abbrev HonSim2 {SubQ SubR : Type} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (S : AGMW2SimT SubQ SubR) :=
  compSim (randSFEHonestSim 2 wIn wRand)
    (hybridSim (compSim (GMW2Sim wIn wRand wOut C) (hybridSim S)))

private abbrev OuterAck (SubR : Type) : RoutedNetR AuthGMWOutput (AGMWNetR ⊕ SubR) :=
  .inr (.inl .ack)

private def agmw2IdealCost (Cset : Finset (Fin 2)) :
    RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2) → ℕ
  | .inl (_, .queryOpen _) => 2
  | .inl (_, _) => 1
  | .inr .abort => 2
  | .inr (.deliverOpen _ _) => Cset.card + 2
  | .inr _ => 1

private def gmw2RealCost (Cset : Finset (Fin 2)) : GMWCircuitFamilyRealQ 2 → ℕ
  | .inr (.inr q) => agmw2IdealCost Cset q
  | _ => 0

private def agmwOuterCost {SubQ : Type} (B : ℕ) :
    RoutedNetQ 2 (AuthGMWInput 2) (AGMWNetQ ⊕ SubQ) → ℕ
  | .inr (.inl _) => B
  | _ => 0

private theorem card_eq_one_of_ne {Cset : Finset (Fin 2)} (hne0 : Cset ≠ ∅)
    (hneU : Cset ≠ Finset.univ) : Cset.card = 1 := by
  have hpos : 0 < Cset.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hne0)
  have hlt : Cset.card < 2 := by
    have hle : Cset.card ≤ 2 := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ Cset
    refine lt_of_le_of_ne hle fun heq => hneU ?_
    exact Finset.eq_univ_of_card Cset (by simpa only [Fintype.card_fin] using heq)
  omega

private theorem isCostBounded_comp_run {ι₁ ι₂ : Type} {S₁ : ι₁ → Type} {S₂ : ι₂ → Type}
    {α σ₁ : Type} {c₁ : ι₁ → ℕ} {c₂ : ι₂ → ℕ} {b : ℕ} {M : Machine S₂ S₁}
    (hM : ∀ q s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c₂) ((M.handle q).run s) (c₁ q))
    {p : ProbOracleComp S₁ (α × σ₁)}
    (hp : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c₁) p b) (s₂ : M.State) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c₂)
      (Equiv.prodAssoc α σ₁ M.State <$> M.runFrom p s₂) b :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsCostBounded.run_interpret hM hp s₂)

private theorem isCostBounded_hybridSim_agmwOuter {SubQ₁ SubR₁ SubQ₂ SubR₂ : Type}
    (S : AGMW2SimT (RoutedNetQ 2 HComMulInput SubQ₁) (RoutedNetR HComMulOutput SubR₁))
    (M : Adversary 2 (RoutedNetQ 2 HComMulInput SubQ₂) (RoutedNetR HComMulOutput SubR₂)
      (RoutedNetQ 2 HComMulInput SubQ₁) (RoutedNetR HComMulOutput SubR₁))
    (κ : ℕ) (Cset : Finset (Fin 2)) (B : ℕ)
    (hS : ∀ q s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (agmw2IdealCost Cset))
      (((S κ Cset).handle q).run s) (agmwOuterCost B q)) :
    ∀ q s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (agmw2IdealCost Cset))
      ((((compSim S (hybridSim M)) κ Cset).handle q).run s) (agmwOuterCost B q) := by
  intro q s
  have hH : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (agmwOuterCost (SubQ := RoutedNetQ 2 HComMulInput SubQ₁) B))
      (((hybridSim M κ Cset).handle q).run s.1)
      (agmwOuterCost (SubQ := RoutedNetQ 2 HComMulInput SubQ₂) B q) := by
    rcases q with p | nq | sq
    · exact (OracleComp.isCostBounded_run_lift_map s.1).mpr
        (ProbOracleComp.isCostBounded_query (agmwOuterCost B) (Sum.inl p))
    · exact (OracleComp.isCostBounded_run_lift_map s.1).mpr
        (ProbOracleComp.isCostBounded_query (agmwOuterCost B) (Sum.inr (Sum.inl nq)))
    · exact (OracleComp.IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0)
        (fun _ => rfl) _).interpret fun
        | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
        | .inr q' => (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (ProbOracleComp.isCostBounded_query (agmwOuterCost B) (Sum.inr (Sum.inr q')))
  exact isCostBounded_comp_run (M := S κ Cset) hS hH s.2

private theorem isCostBounded_agmwSimNetWord (c : ℕ) {Cset : Finset (Fin 2)}
    (hneU : Cset ≠ Finset.univ) (nq : AGMWNetQ) (s : AGMWSimWordState) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (agmw2IdealCost Cset))
      (agmwSimNetWord c Cset nq s) (if Cset = ∅ then 2 else 6) := by
  let cost := agmw2IdealCost Cset
  set B := if Cset = ∅ then 2 else 6
  have hB (bq : AuthGMWBackQ 2) : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (qAGMWIdealBack bq) (cost (.inr bq)) :=
    (ProbOracleComp.isCostBounded_query (spec := AGMWIdealNetSpec) cost (.inr bq)).bind_zero_right
      fun r => by cases r <;> exact .pure _ 0
  have hP (i : Fin 2) (x : AuthGMWInput 2) : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (qAGMWIdealParty i x) (cost (.inl (i, x))) :=
    (ProbOracleComp.isCostBounded_query (spec := AGMWIdealNetSpec) cost (.inl (i, x))
      ).bind_zero_right fun r => by cases r <;> exact .pure _ 0
  have hvote (hm w op) : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (agmwSubmitCorruptVoteWord Cset hm w op) 1 := by
    dsimp only [agmwSubmitCorruptVoteWord]
    split_ifs
    · cases op <;> exact (hP 0 _).bind_pure
    · cases op <;> exact (hP 1 _).bind_pure
    · exact .pure _ 1
  have hB2 : 2 ≤ B := by by_cases he : Cset = ∅ <;> simp [B, he]
  have hB6 {x : Fin 2} (hx : x ∈ Cset) : B = 6 ∧ Cset.card = 1 :=
    ⟨by simp [B, Finset.ne_empty_of_mem hx], card_eq_one_of_ne (Finset.ne_empty_of_mem hx) hneU⟩
  have h2 {k : ℕ} (hk : k ≤ 2) : k ≤ B := hk.trans hB2
  have hback (bq : AuthGMWBackQ 2) : cost (.inr bq) ≤ B := by
    cases bq with
    | deliverOpen _ _ =>
      by_cases he : Cset = ∅
      · simp [cost, agmw2IdealCost, B, he]
      · simp [cost, agmw2IdealCost, B, he, card_eq_one_of_ne he hneU]
    | _ => exact h2 (by simp [cost, agmw2IdealCost])
  cases nq with
  | initZero _ | finishAndShare _ _ => exact .pure _ B
  | startWire _ _ _ | startOpen _ _ _ =>
    dsimp only [agmwSimNetWord, agmwSimStartWireWord, agmwSimStartOpenWord]
    split_ifs <;> first | exact (hB _).bind_pure.mono (hback _) | exact .pure _ B
  | finalizeWire _ _ =>
    dsimp only [agmwSimNetWord, agmwSimFinalizeWireWord]
    split_ifs <;>
      first | exact ((hvote _ _ _).bind fun _ => (hB _).bind_pure).mono hB2 | exact .pure _ B
  | sendOpen w r =>
    dsimp only [agmwSimNetWord, agmwSimSendOpenWord]
    split_ifs with _ hr
    · obtain ⟨hBe, hc1⟩ := hB6 hr
      refine ((hP r (.openTo w r)).bind fun _ =>
        (hB (.deliverOpen w r)).bind fun _ => (hP r (.queryOpen w)).bind_pure).mono ?_
      simp [cost, agmw2IdealCost, hBe, hc1]
    · exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ B
    · exact .pure _ B
  | finalizeOpen w r =>
    dsimp only [agmwSimNetWord, agmwSimFinalizeOpenWord]
    split_ifs with _ hsr
    · obtain ⟨hBe, hc1⟩ := hB6 hsr
      refine (((hP (1 - r) (.openTo w r)).bind_pure).bind fun _ =>
        (hB (.deliverOpen w r)).bind_pure).mono ?_
      simp [cost, agmw2IdealCost, hBe, hc1]
    · simp only [pure_bind]
      exact (hB (.deliverOpen w r)).bind_pure.mono (hback _)
    · exact .pure _ B
  | abort =>
    dsimp only [agmwSimNetWord, agmwSimAbortWord]
    split_ifs <;> first | exact .pure _ B | exact (hB .abort).bind_pure.mono hB2

private theorem isCostBounded_authGMW2SimWord (cap : ℕ → ℕ) (κ : ℕ) {Cset : Finset (Fin 2)}
    (hneU : Cset ≠ Finset.univ) (q : AGMWRealQ) (s : AGMWSimWordState) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (agmw2IdealCost Cset))
      (((authGMW2SimWord cap κ Cset).handle q).run s)
      (agmwOuterCost (if Cset = ∅ then 2 else 6) q) := by
  rcases q with _ | nq | _
  · exact .pure _ 0
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (isCostBounded_agmwSimNetWord (cap κ) hneU nq s)
  · exact .pure _ 0

private theorem isQueryBounded_gmw2Flush (wI : ℕ) (Cset : Finset (Fin 2)) (s₁ : DenseAuthState 2) :
    ProbOracleComp.IsQueryBounded (gmwFamilyFlushCorrupt wI Cset s₁) Cset.card := by
  have h (l : List (Fin 2)) : ProbOracleComp.IsQueryBounded
      (l.foldlM (fun _ c =>
        if c ∈ Cset then
          queryNet (NetR := GMWCircuitFamilyIdealR 2)
            (Sum.inl (c, SFEInput.input (gmwFamilyExtractInput wI s₁ c)) :
              GMWCircuitFamilyIdealQ 2) >>= fun _ => pure ()
        else pure ()) ()) (l.countP fun x => decide (x ∈ Cset)) := by
    induction l with
    | nil => exact .pure () 0
    | cons c l ih =>
      simp only [List.foldlM_cons, List.countP_cons]
      by_cases hc : c ∈ Cset
      · simp only [hc, ↓reduceIte, decide_true]
        exact (((ProbOracleComp.IsQueryBounded.query _).bind_pure).bind fun _ => ih).mono
          (Nat.add_comm 1 _).le
      · simp only [hc, ↓reduceIte, decide_false, pure_bind]
        exact ih
  have hc : (List.finRange 2).countP (fun x => decide (x ∈ Cset)) = Cset.card := by
    have h1 : (Finset.univ.filter (· ∈ Cset)).card = Cset.card := by simp
    have h2 : (Finset.univ : Finset (Fin 2)).val = ↑(List.finRange 2) := rfl
    rw [← h1, Finset.card_def, Finset.filter_val, h2, Multiset.filter_coe,
      Multiset.coe_card, List.countP_eq_length_filter]
  exact hc ▸ h (List.finRange 2)

private theorem isCostBounded_gmw2FamilySim (wI wOut : ℕ → ℕ)
    (D : (κ : ℕ) → Circuit Boolean.signature (2 * wI κ) (2 * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin 2)) (q : GMWCircuitFamilyRealQ 2) (s : DenseAuthState 2) :
    ProbOracleComp.IsQueryBounded
      (((maliciousGMWCircuitFamilySim 2 wI wOut D κ Cset).handle q).run s)
      (gmw2RealCost Cset q) := by
  have hpoll : ProbOracleComp.IsQueryBounded (gmwFamilyPollSubmitted 2) 1 :=
    (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun r => by
      rcases r with _ | (_ | _) <;> exact .pure _ 0
  rcases q with _ | ⟨⟩ | (⟨i, x⟩ | bq)
  · exact .pure _ 0
  · exact .pure _ 0
  · dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run,
      gmw2RealCost]
    split_ifs
    · exact .pure _ _
    · cases x with
      | queryOpen _ =>
        refine hpoll.bind (m := 1) fun _ => OracleComp.IsCostBounded.bind_pure ?_
        dsimp only [gmwFamilyCorruptOpenReply]
        split_ifs
        · exact .pure _ 1
        · exact (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun r => by
            rcases r with (_ | (_ | _)) | _ <;> exact .pure _ 0
        all_goals exact .pure _ 1
      | _ => exact hpoll.bind_zero_right fun _ => .pure _ 0
    · exact .pure _ _
  · dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run,
      gmw2RealCost]
    split
    · exact .pure _ _
    · cases bq with
      | abort =>
        refine hpoll.bind (m := 1) fun _ => ?_
        dsimp only
        split_ifs
        · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
        · exact .pure _ 1
      | deliverOpen _ _ =>
        refine (hpoll.bind (m := Cset.card + 1) fun _ =>
          OracleComp.IsCostBounded.bind_pure ?_).mono
          (show 1 + (Cset.card + 1) ≤ Cset.card + 2 by omega)
        dsimp only [gmwFamilyDeliverOpenSync]
        split
        · refine (isQueryBounded_gmw2Flush _ Cset _).bind fun _ => ?_
          split
          · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
          · exact .pure _ 1
        · exact .pure _ _
      | _ => exact hpoll.bind_zero_right fun _ => .pure _ 0

private theorem isCostBounded_liftSubNet_gmw2 {α : Type} (Cset : Finset (Fin 2))
    {p : ProbOracleComp AGMWIdealNetSpec α} {b : ℕ}
    (hp : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (agmw2IdealCost Cset)) p b) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (gmw2RealCost Cset)) (LiftAGMW p) b :=
  hp.interpret fun
    | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
    | .inr q => (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.isCostBounded_query (gmw2RealCost Cset) (Sum.inr (Sum.inr q)))

private theorem isExtQueryBounded_randSFE2HonestSim (wIn wRand : ℕ → ℕ)
    (κ : ℕ) (Cset : Finset (Fin 2)) :
    (randSFEHonestSim 2 wIn wRand κ Cset).IsExtQueryBounded 1 := fun q s =>
  (OracleComp.isCostBounded_run_lift_map s).mpr
    (ProbOracleComp.isCostBounded_query (fun _ => 1) (randSFESimQuery (wIn κ) (wRand κ) q))

private theorem isExtQueryBounded_midSim_of_cost {SubQ SubR : Type}
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (S : AGMW2SimT SubQ SubR) (κ : ℕ) {Cset : Finset (Fin 2)} (hneU : Cset ≠ Finset.univ)
    (hS : ∀ q s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (agmw2IdealCost Cset))
      (((S κ Cset).handle q).run s) (agmwOuterCost (if Cset = ∅ then 2 else 6) q)) :
    (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (NetQ := Unit) (NetR := Unit)
      (compSim (GMW2Sim wIn wRand wOut C) (hybridSim S)) κ Cset).IsExtQueryBounded
      (randSFE2SimExtBound Cset) := by
  have h1 : 1 ≤ randSFE2SimExtBound Cset := by
    simp only [randSFE2SimExtBound, hneU, ↓reduceIte]
    split_ifs <;> omega
  refine (hybridSim_isExtQueryBounded (tS := randSFE2SimExtBound Cset) fun q s => ?_).mono
    (max_le le_rfl h1)
  refine isCostBounded_comp_run (M := GMW2Sim wIn wRand wOut C κ Cset)
    (isCostBounded_gmw2FamilySim _ wOut _ κ Cset) ?_ s.2
  rcases q with p' | ⟨⟩ | aq
  · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
      (ProbOracleComp.isCostBounded_query (gmw2RealCost Cset) (Sum.inl p'))).mono (Nat.zero_le _)
  · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
      (ProbOracleComp.isCostBounded_query (gmw2RealCost Cset) (Sum.inr (Sum.inl ())))).mono
      (Nat.zero_le _)
  · refine isCostBounded_liftSubNet_gmw2 Cset ((hS aq s.1).bind_pure.mono ?_)
    rcases aq with _ | _ | _ <;> simp [agmwOuterCost, randSFE2SimExtBound, hneU]

private theorem isQueryBounded_sub_zero_of_cost {SubQ SubR : Type}
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (π : OuterProto2 SubQ SubR) (S : AGMW2SimT SubQ SubR)
    (κ : ℕ) (Cset : Finset (Fin 2)) (sq : SubQ)
    (hS : Cset ≠ Finset.univ →
      ∀ q s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (agmw2IdealCost Cset))
        (((S κ Cset).handle q).run s) (agmwOuterCost (if Cset = ∅ then 2 else 6) q))
    (s : (fullCorruptionSim π (HonSim2 wIn wRand wOut C S) κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((fullCorruptionSim π (HonSim2 wIn wRand wOut C S) κ Cset).handle
        (.inr (.inr (.inr (.inr (.inr (.inr sq))))))).run s) 0 := by
  revert s
  by_cases hC : Cset = Finset.univ
  · rw [show fullCorruptionSim π _ κ Cset = localSim π κ Cset from ite_eq_left hC]
    exact fun _ => ProbOracleComp.IsQueryBounded.sample _
  · rw [show fullCorruptionSim π _ κ Cset = _ from ite_eq_right hC]
    rintro ⟨⟨sA, sD⟩, sH⟩
    have hg : ProbOracleComp.IsQueryBounded
        (((compSim (GMW2Sim wIn wRand wOut C) (hybridSim S) κ Cset).handle
          (.inr (.inr (.inr (.inr sq))))).run (sA, sD)) 0 :=
      isCostBounded_comp_run (M := GMW2Sim wIn wRand wOut C κ Cset)
        (isCostBounded_gmw2FamilySim _ wOut _ κ Cset)
        (isCostBounded_liftSubNet_gmw2 Cset ((hS hC (.inr (.inr sq)) sA).bind_pure)) sD
    exact isCostBounded_comp_run (M := randSFEHonestSim 2 wIn wRand κ Cset)
      (isExtQueryBounded_randSFE2HonestSim wIn wRand κ Cset)
      (isExtQueryBounded_liftSubNet hg.bind_pure) sH

private theorem isExtQueryBounded_sim_of_cost {SubQ SubR : Type}
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (π : OuterProto2 SubQ SubR) (S : AGMW2SimT SubQ SubR) (κ : ℕ) (Cset : Finset (Fin 2))
    (hS : Cset ≠ Finset.univ →
      ∀ q s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (agmw2IdealCost Cset))
        (((S κ Cset).handle q).run s) (agmwOuterCost (if Cset = ∅ then 2 else 6) q)) :
    (fullCorruptionSim π (HonSim2 wIn wRand wOut C S) κ Cset).IsExtQueryBounded
      (randSFE2SimExtBound Cset) := by
  dsimp only [fullCorruptionSim]
  by_cases hC : Cset = Finset.univ
  · simp only [hC, ↓reduceIte, randSFE2SimExtBound]
    exact fun _ _ => ProbOracleComp.IsQueryBounded.sample _
  · simp only [hC, ↓reduceIte]
    exact ((isExtQueryBounded_midSim_of_cost wIn wRand wOut C S κ hC (hS hC)).comp
      (isExtQueryBounded_randSFE2HonestSim wIn wRand κ Cset)).mono (Nat.mul_one _).le

/-! ### Outer-query reductions -/

private theorem agmw2_outer_comp_hybridSim {SubQ₁ SubR₁ SubQ₂ SubR₂ : Type}
    (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin 2))
    (S : AGMW2SimT (RoutedNetQ 2 HComMulInput SubQ₁) (RoutedNetR HComMulOutput SubR₁))
    (M : Adversary 2 (RoutedNetQ 2 HComMulInput SubQ₂) (RoutedNetR HComMulOutput SubR₂)
      (RoutedNetQ 2 HComMulInput SubQ₁) (RoutedNetR HComMulOutput SubR₁))
    (proj : (S κ Cset).State → AGMWSimWordState)
    (put : (S κ Cset).State → AGMWSimWordState → (S κ Cset).State)
    (hS : ∀ nq sS, ((S κ Cset).handle (.inr (.inl nq))).run sS =
      (fun sAG' => (Sum.inr (Sum.inl .ack), put sS sAG')) <$>
        agmwSimNetWord (cap κ) Cset nq (proj sS))
    (nq : AGMWNetQ) (s : (hybridSim M κ Cset).State × (S κ Cset).State) :
    (((compSim S (hybridSim M)) κ Cset).handle (.inr (.inl nq))).run s =
      (fun sAG' => (OuterAck (RoutedNetR HComMulOutput SubR₂), (s.1, put s.2 sAG'))) <$>
        agmwSimNetWord (cap κ) Cset nq (proj s.2) := by
  change Equiv.prodAssoc _ _ _ <$> (S κ Cset).runFrom
    ((fun r => (outerReply r, s.1)) <$> ProbOracleComp.query (.inr (.inl nq))) s.2 = _
  simp only [Machine.runFrom_map, Machine.runFrom_query, hS, Functor.map_map]
  rfl

private theorem randSFE2_honest_handle_outer_gen {SubQ SubR : Type}
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (S : AGMW2SimT SubQ SubR) (κ : ℕ) (Cset : Finset (Fin 2)) (nq : AGMWNetQ)
    (proj : (S κ Cset).State → AGMWSimWordState)
    (put : (S κ Cset).State → AGMWSimWordState → (S κ Cset).State)
    (hS : ∀ q sS, ((S κ Cset).handle (.inr (.inl q))).run sS =
      (fun sAG' => (OuterAck SubR, put sS sAG')) <$>
        agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C) κ) Cset q (proj sS))
    (sS : (S κ Cset).State) (sD : DenseAuthState 2) :
    ((HonSim2 wIn wRand wOut C S κ Cset).handle (randSFE2OuterQ nq)).run ((sS, sD), PUnit.unit) =
      (fun ⟨⟨⟨_, sAG'⟩, sD'⟩, sH'⟩ =>
        (.inr (.inr (.inr (.inr (.inr (.inl .ack))))), ((put sS sAG', sD'), sH'))) <$>
        (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
          (LiftAGMW ((GMW2Sim wIn wRand wOut C κ Cset).runFrom
            (LiftAGMW ((fun sAG' => (OuterAck SubR, sAG')) <$>
              agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
                (xorRandCircuit 2 wIn wRand wOut C) κ) Cset nq (proj sS))) sD)) PUnit.unit := by
  let GA := GMW2Sim wIn wRand wOut C
  let SH := hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
    (NetQ := Unit) (NetR := Unit) S
  have hM : ((compSim GA SH κ Cset).handle (.inr (.inr (.inr (.inl nq))))).run (sS, sD) =
      (fun ⟨⟨_, sAG'⟩, sD'⟩ => (.inr (.inr (.inr (.inl AGMWNetR.ack))), (put sS sAG', sD'))) <$>
        (GA κ Cset).runFrom (LiftAGMW ((fun sAG' => (OuterAck SubR, sAG')) <$>
          agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit 2 wIn wRand wOut C) κ) Cset nq (proj sS))) sD := by
    change Equiv.prodAssoc _ _ _ <$> (GA κ Cset).runFrom (LiftAGMW
      (((fun r => Sum.inr (Sum.inr r)) <$> (S κ Cset).handle (.inr (.inl nq))).run sS)) sD = _
    rw [StateT.run_map, hS]
    simp only [LiftAGMW, liftSubNet, Functor.map_map, OracleComp.interpret_map]
    refine (congrArg (Equiv.prodAssoc _ _ _ <$> ·)
      (Machine.runFrom_map (GA κ Cset) _ _ sD)).trans ?_
    refine (Functor.map_map _ _ _).trans (Eq.symm ?_)
    let g := fun (x : (RoutedNetR AuthGMWOutput (AGMWNetR ⊕ SubR) × AGMWSimWordState) ×
        DenseAuthState 2) =>
      match x with
      | ((_, sAG'), sD') =>
        ((Sum.inr (Sum.inr (Sum.inr (Sum.inl AGMWNetR.ack))) :
          RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR AuthGMWOutput (AGMWNetR ⊕ SubR))),
          (put sS sAG', sD'))
    refine (congrArg (g <$> ·)
      (Machine.runFrom_map (GA κ Cset) _ _ sD)).trans (Functor.map_map _ _ _)
  let sSD : (compSim GA SH κ Cset).State := (sS, sD)
  change Equiv.prodAssoc _ _ _ <$> (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
    (liftSubNet (((fun r => Sum.inr (Sum.inr r)) <$>
      (compSim GA SH κ Cset).handle (.inr (.inr (.inr (.inl nq))))).run sSD)) PUnit.unit = _
  rw [StateT.run_map, show ((compSim GA SH κ Cset).handle
      (.inr (.inr (.inr (.inl nq))))).run sSD = _ from hM]
  dsimp only [LiftAGMW, liftSubNet, compSim, hybridSim, hybridSimMachine, Machine.comp, netSpec,
    RoutedNetQ, RoutedNetR]
  rw [OracleComp.interpret_map, OracleComp.interpret_map, Functor.map_map]
  refine (congrArg (Equiv.prodAssoc _ _ _ <$> ·) (Machine.runFrom_map _ _ _ _)).trans ?_
  rw [Functor.map_map]
  rfl

private theorem gmw2FamilySim_handle_abort (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ)) {κ : ℕ}
    {Cset : Finset (Fin 2)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (sD : DenseAuthState 2) :
    ∃ stOf : GMWCircuitFamilyIdealR 2 → DenseAuthState 2,
      (GMW2Sim wIn wRand wOut C κ Cset).runFrom (LiftAGMW (queryNet (.inr .abort))) sD =
        queryNet (Sum.inr SFEBackdoor.query) >>= fun r =>
          queryNet (Sum.inr SFEBackdoor.abort) >>= fun _ =>
            pure ((.inr AuthGMWBackR.ack : RoutedNetR AuthGMWOutput (AuthGMWBackR 2)), stOf r) := by
  let subOf : GMWCircuitFamilyIdealR 2 → Fin 2 → Bool := fun
    | .inr (.status st) => st.submitted
    | _ => fun _ => false
  let M := gmwCodeCap 2 (wIn κ + wRand κ) (xorRandCircuit 2 wIn wRand wOut C κ).code
  refine ⟨fun r => { (sD.normalizeCap M).syncHonest M (wIn κ + wRand κ)
      (gmwCodeWireSpec 2 (wIn κ + wRand κ) (xorRandCircuit 2 wIn wRand wOut C κ).code)
      (gmwCodePartyOpenWires 2 (wIn κ + wRand κ) (xorRandCircuit 2 wIn wRand wOut C κ).code)
      Cset (subOf r) with aborted := true }, ?_⟩
  simp only [LiftAGMW, liftSubNet, queryNet, ProbOracleComp.query, OracleComp.interpret_query,
    OracleComp.sumHandler]
  refine ((Machine.runFrom_map (GMW2Sim wIn wRand wOut C κ Cset) subReply
      (ProbOracleComp.query (.inr (.inr (.inr AuthGMWBackQ.abort)))) sD).trans
    (congrArg (Prod.map subReply id <$> ·) (Machine.runFrom_query (GMW2Sim wIn wRand wOut C κ Cset)
        (.inr (.inr (.inr AuthGMWBackQ.abort))) sD))).trans ?_
  change Prod.map subReply id <$> (maliciousGMWCircuitFamilySimHandle 2 (fun κ => wIn κ + wRand κ)
    wOut (xorRandCircuit 2 wIn wRand wOut C) κ Cset (.inr (.inr (.inr .abort)))).run sD = _
  dsimp only [maliciousGMWCircuitFamilySimHandle, StateT.run, gmwFamilyPollSubmitted]
  rw [ite_eq_right hneU]
  simp only [hne0, ↓reduceIte, map_bind, map_pure, bind_assoc]
  exact congrArg (OracleComp.query (Sum.inr (Sum.inr SFEBackdoor.query)) >>= ·) (funext fun r => by
    rcases r with _ | (_ | _) <;> exact congrArg
      (OracleComp.query (Sum.inr (Sum.inr SFEBackdoor.abort)) >>= ·) (funext fun _ => rfl))

private theorem randSFE2_honest_handle_back_abort {SubQ SubR : Type} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (S : AGMW2SimT SubQ SubR) {κ : ℕ} {Cset : Finset (Fin 2)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) (proj : (S κ Cset).State → AGMWSimWordState)
    (put : (S κ Cset).State → AGMWSimWordState → (S κ Cset).State)
    (hS : ∀ q sS, ((S κ Cset).handle (.inr (.inl q))).run sS =
      (fun sAG' => (OuterAck SubR, put sS sAG')) <$> agmwSimNetWord
        (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C) κ) Cset q (proj sS))
    (sS : (S κ Cset).State) (sD : DenseAuthState 2) :
    ∃ k : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2) → _,
      ((HonSim2 wIn wRand wOut C S κ Cset).handle (randSFE2OuterQ .abort)).run
        ((sS, sD), PUnit.unit) =
      queryNet (.inr .query) >>= fun r => queryNet (.inr .abort) >>= fun _ =>
        pure (.inr (.inr (.inr (.inr (.inr (.inl .ack))))), k r) := by
  have hab : ((0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∈ Cset) ∧
      ¬ ((0 : Fin 2) ∈ Cset ∧ (1 : Fin 2) ∈ Cset) :=
    ⟨by obtain ⟨i, hi⟩ := hne0
        fin_cases i <;> [exact .inl hi; exact .inr hi],
      fun ⟨h0, h1⟩ => hneU (Finset.eq_univ_of_forall fun i => by fin_cases i <;> tauto)⟩
  have hnet : agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit 2 wIn wRand wOut C) κ) Cset .abort (proj sS) =
      queryNet (Sum.inr AuthGMWBackQ.abort) >>= fun _ =>
        pure (AGMWSimWordState.mk (agmwSetAbortWord Cset (proj sS).parties) (proj sS).hm) := by
    dsimp only [agmwSimNetWord, agmwSimAbortWord, qAGMWIdealBack]
    rw [ite_eq_left hab.1, ite_eq_right hab.2]
    simp only [bind_assoc]
    exact congrArg (queryNet (Sum.inr AuthGMWBackQ.abort) >>= ·) (funext fun r => by
      cases r <;> rfl)
  rw [randSFE2_honest_handle_outer_gen wIn wRand wOut C S κ Cset .abort proj put hS sS sD, hnet]
  let GA := GMW2Sim wIn wRand wOut C
  let outP : RoutedNetR AuthGMWOutput (AGMWNetR ⊕ SubR) × AGMWSimWordState :=
    (OuterAck SubR, AGMWSimWordState.mk (agmwSetAbortWord Cset (proj sS).parties) (proj sS).hm)
  obtain ⟨stOf, hG⟩ := gmw2FamilySim_handle_abort wIn wRand wOut C (κ := κ) hne0 hneU sD
  rw [map_bind, map_pure]
  have hinner : (GA κ Cset).runFrom (LiftAGMW (queryNet (Sum.inr AuthGMWBackQ.abort) >>= fun _ =>
        pure outP)) sD = queryNet (Sum.inr SFEBackdoor.query) >>= fun r =>
        queryNet (Sum.inr SFEBackdoor.abort) >>= fun _ => pure (outP, stOf r) := by
    rw [show LiftAGMW (queryNet (Sum.inr AuthGMWBackQ.abort) >>= fun _ => pure outP) =
      LiftAGMW (queryNet (Sum.inr AuthGMWBackQ.abort)) >>= fun _ => pure outP from
      OracleComp.interpret_bind _ _ _]
    refine (Machine.runFrom_bind (GA κ Cset) _ _ sD).trans ?_
    exact (congrArg (· >>= fun x => (GA κ Cset).runFrom (pure outP) x.2) hG).trans <|
      (bind_assoc _ _ _).trans <| congrArg (queryNet (Sum.inr SFEBackdoor.query) >>= ·) <|
        funext fun r => (bind_assoc _ _ _).trans <|
          congrArg (queryNet (Sum.inr SFEBackdoor.abort) >>= ·) <| funext fun _ =>
            (pure_bind _ _).trans (Machine.runFrom_pure _ _ _)
  rw [hinner]
  simp only [LiftAGMW, liftSubNet, queryNet, ProbOracleComp.query, randSFEHonestSim,
    randSFESimQuery]
  exact ⟨fun r => ((put sS outP.2, stOf (subReply (randSFESimReply (.inr (.inr (.inr .query)))
    r))), PUnit.unit), congrArg (OracleComp.query (Sum.inr (Sum.inr SFEBackdoor.query)) >>= ·)
      (funext fun _ => congrArg (OracleComp.query (Sum.inr (Sum.inr SFEBackdoor.abort)) >>= ·)
        (funext fun _ => rfl))⟩

/-! ### Specialized budgets, outer reductions, and `.abort` reductions -/

private theorem agmw2SimWord_handle_outer (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin 2))
    (nq : AGMWNetQ) (sS : AGMWSimWordState) :
    ((authGMW2SimWord cap κ Cset).handle (.inr (.inl nq))).run sS =
      (fun sAG' => (Sum.inr (Sum.inl .ack), sAG')) <$>
        agmwSimNetWord (cap κ) Cset nq sS := rfl

private theorem ex_proj_comp {α β γ : Type} {μ : PMF α} (p : β → γ)
    (hp : ∀ c, ∃ b, p b = c) (c : γ) : ∃ x : α × β, p x.2 = c := by
  obtain ⟨a, _⟩ := μ.support_nonempty
  obtain ⟨b, hb⟩ := hp c
  exact ⟨(a, b), hb⟩

private theorem exists_outer_handle_of_agmw {SubQ SubR : Type}
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (S : AGMW2SimT SubQ SubR) (κ : ℕ) (Cset : Finset (Fin 2)) (nq : AGMWNetQ)
    (sAG : AGMWSimWordState) (sD : DenseAuthState 2) (proj : (S κ Cset).State → AGMWSimWordState)
    (put : (S κ Cset).State → AGMWSimWordState → (S κ Cset).State)
    (hS : ∀ q sS, ((S κ Cset).handle (.inr (.inl q))).run sS =
      (fun sAG' => (OuterAck SubR, put sS sAG')) <$>
        agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C) κ) Cset q (proj sS))
    (hex : ∃ sS, proj sS = sAG) :
    ∃ (s : (HonSim2 wIn wRand wOut C S κ Cset).State), ∃ f,
      ((HonSim2 wIn wRand wOut C S κ Cset).handle (randSFE2OuterQ nq)).run s =
      f <$> (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
        (LiftAGMW ((GMW2Sim wIn wRand wOut C κ Cset).runFrom
          (LiftAGMW ((fun sAG' => (OuterAck SubR, sAG')) <$>
            agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
              (xorRandCircuit 2 wIn wRand wOut C) κ) Cset nq sAG)) sD)) PUnit.unit := by
  obtain ⟨sS, hproj⟩ := hex
  subst sAG
  exact ⟨((sS, sD), PUnit.unit), _,
    randSFE2_honest_handle_outer_gen wIn wRand wOut C S κ Cset nq proj put hS sS sD⟩

/-- Two-query reduction helper for `.abort` on a single-layer `hybridSim` wrapper. -/
private theorem randSFE2_single_handle_abort {SubQ₂ SubR₂ : Type}
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (M : Adversary 2 (RoutedNetQ 2 HComMulInput SubQ₂) (RoutedNetR HComMulOutput SubR₂)
      (RoutedNetQ 2 HComMulInput HComMulBackdoor) (RoutedNetR HComMulOutput HComMulBackR))
    {κ : ℕ} {Cset : Finset (Fin 2)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (s : (HonSim2 wIn wRand wOut C
      (compSim (authGMW2SimWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C))) (hybridSim M)) κ Cset).State) :
    ∃ k : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2) → _,
      ((HonSim2 wIn wRand wOut C
        (compSim (authGMW2SimWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C))) (hybridSim M)) κ Cset).handle
        (randSFE2OuterQ (NQ := RoutedNetQ 2 HComMulInput SubQ₂) .abort)).run s =
      queryNet (.inr .query) >>= fun r => queryNet (.inr .abort) >>= fun _ =>
        pure (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))))), k r) := by
  rcases s with ⟨⟨sS, sD⟩, ⟨⟩⟩
  let gcap := gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
    (xorRandCircuit 2 wIn wRand wOut C)
  exact randSFE2_honest_handle_back_abort wIn wRand wOut C (compSim (authGMW2SimWord gcap)
    (hybridSim M)) hne0 hneU Prod.snd (fun x a => (x.1, a))
    (agmw2_outer_comp_hybridSim gcap κ Cset (authGMW2SimWord gcap) M id (fun _ a => a)
      (agmw2SimWord_handle_outer gcap κ Cset)) sS sD

private theorem randSFE2_single_outer_handle {SubQ₂ SubR₂ : Type}
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (M : Adversary 2 (RoutedNetQ 2 HComMulInput SubQ₂) (RoutedNetR HComMulOutput SubR₂)
      (RoutedNetQ 2 HComMulInput HComMulBackdoor) (RoutedNetR HComMulOutput HComMulBackR))
    (κ : ℕ) (Cset : Finset (Fin 2)) (nq : AGMWNetQ) (sAG : AGMWSimWordState)
    (sD : DenseAuthState 2) :
    let gcap := gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit 2 wIn wRand wOut C)
    let S := compSim (authGMW2SimWord gcap) (hybridSim M)
    ∃ (s : (HonSim2 wIn wRand wOut C S κ Cset).State), ∃ f,
      ((HonSim2 wIn wRand wOut C S κ Cset).handle
        (randSFE2OuterQ (NQ := RoutedNetQ 2 HComMulInput SubQ₂) nq)).run s =
      f <$> (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
        (LiftAGMW ((GMW2Sim wIn wRand wOut C κ Cset).runFrom
          (LiftAGMW ((fun sAG' => (OuterAck (RoutedNetR HComMulOutput SubR₂), sAG')) <$>
            agmwSimNetWord (gcap κ) Cset nq sAG)) sD)) PUnit.unit := by
  intro gcap S
  exact exists_outer_handle_of_agmw (SubQ := RoutedNetQ 2 HComMulInput SubQ₂)
    (SubR := RoutedNetR HComMulOutput SubR₂) wIn wRand wOut C S κ Cset nq sAG sD Prod.snd
    (fun x a => (x.1, a))
    (agmw2_outer_comp_hybridSim gcap κ Cset (authGMW2SimWord gcap) M id (fun _ a => a)
      (agmw2SimWord_handle_outer gcap κ Cset))
    (ex_proj_comp (μ := (M κ Cset).init.eval) id (fun c => ⟨c, rfl⟩) sAG)

/-- Intermediate `hybridSim` external-query budget for `randSFE2ProtocolOfBitOT`. -/
theorem isExtQueryBounded_randSFE2OfBitOT_midSim (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) {Cset : Finset (Fin 2)} (hneU : Cset ≠ Finset.univ) :
    (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (NetQ := Unit)
      (NetR := Unit) (maliciousGMW2CircuitFamilyDummySimOfBitOT (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C)) κ Cset).IsExtQueryBounded
      (randSFE2SimExtBound Cset) :=
  isExtQueryBounded_midSim_of_cost wIn wRand wOut C _ κ hneU
    (isCostBounded_hybridSim_agmwOuter _ _ κ Cset _ (isCostBounded_authGMW2SimWord _ κ hneU))

/-- Intermediate `hybridSim` external-query budget for `randSFE2ProtocolOfHCom2`. -/
theorem isExtQueryBounded_randSFE2OfHCom2_midSim (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) {Cset : Finset (Fin 2)} (hneU : Cset ≠ Finset.univ) :
    (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (NetQ := Unit)
      (NetR := Unit) (maliciousGMW2CircuitFamilyDummySimOfHCom2 (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C)) κ Cset).IsExtQueryBounded
      (randSFE2SimExtBound Cset) :=
  isExtQueryBounded_midSim_of_cost wIn wRand wOut C _ κ hneU
    (isCostBounded_hybridSim_agmwOuter _ _ κ Cset _
      (isCostBounded_hybridSim_agmwOuter _ _ κ Cset _ (isCostBounded_authGMW2SimWord _ κ hneU)))

/-- Intermediate `hybridSim` external-query budget for `randSFE2ProtocolOfHComAnd`. -/
theorem isExtQueryBounded_randSFE2OfHComAnd_midSim (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) {Cset : Finset (Fin 2)} (hneU : Cset ≠ Finset.univ) :
    (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (NetQ := Unit)
      (NetR := Unit) (maliciousGMW2CircuitFamilyDummySimOfHComAnd (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C)) κ Cset).IsExtQueryBounded
      (randSFE2SimExtBound Cset) :=
  isExtQueryBounded_midSim_of_cost wIn wRand wOut C _ κ hneU
    (isCostBounded_hybridSim_agmwOuter _ _ κ Cset _ (isCostBounded_authGMW2SimWord _ κ hneU))

/-- Zero external queries on every nested subroutine activation of `randSFE2SimOfBitOT`. -/
theorem isQueryBounded_randSFE2SimOfBitOT_sub_zero (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin 2)) (sq : HComMulOfBitOTRealQ)
    (s : (randSFE2SimOfBitOT wIn wRand wOut C κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((randSFE2SimOfBitOT wIn wRand wOut C κ Cset).handle
        (.inr (.inr (.inr (.inr (.inr (.inr sq))))))).run s) 0 :=
  isQueryBounded_sub_zero_of_cost wIn wRand wOut C _ _ κ Cset sq
    (fun hne => isCostBounded_hybridSim_agmwOuter _ _ κ Cset _
      (isCostBounded_authGMW2SimWord _ κ hne)) s

/-- Zero external queries on every nested subroutine activation of `randSFE2SimOfHCom2`. -/
theorem isQueryBounded_randSFE2SimOfHCom2_sub_zero (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin 2)) (sq : HComMulOfHCom2RealQ)
    (s : (randSFE2SimOfHCom2 wIn wRand wOut C κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((randSFE2SimOfHCom2 wIn wRand wOut C κ Cset).handle
        (.inr (.inr (.inr (.inr (.inr (.inr sq))))))).run s) 0 :=
  isQueryBounded_sub_zero_of_cost wIn wRand wOut C _ _ κ Cset sq
    (fun hne => isCostBounded_hybridSim_agmwOuter _ _ κ Cset _
      (isCostBounded_hybridSim_agmwOuter _ _ κ Cset _ (isCostBounded_authGMW2SimWord _ κ hne))) s

/-- Zero external queries on every nested subroutine activation of `randSFE2SimOfHComAnd`. -/
theorem isQueryBounded_randSFE2SimOfHComAnd_sub_zero (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin 2)) (sq : RoutedNetQ 2 HComMulInput HComMulCompNetQ)
    (s : (randSFE2SimOfHComAnd wIn wRand wOut C κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((randSFE2SimOfHComAnd wIn wRand wOut C κ Cset).handle
        (.inr (.inr (.inr (.inr (.inr (.inr sq))))))).run s) 0 :=
  isQueryBounded_sub_zero_of_cost wIn wRand wOut C _ _ κ Cset sq
    (fun hne => isCostBounded_hybridSim_agmwOuter _ _ κ Cset _
      (isCostBounded_authGMW2SimWord _ κ hne)) s

/-- Per-activation external-query budget `randSFE2SimExtBound Cset` for `randSFE2SimOfBitOT`. -/
theorem isExtQueryBounded_randSFE2SimOfBitOT (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin 2)) :
    (randSFE2SimOfBitOT wIn wRand wOut C κ Cset).IsExtQueryBounded (randSFE2SimExtBound Cset) :=
  isExtQueryBounded_sim_of_cost wIn wRand wOut C _ _ κ Cset
    (fun hne => isCostBounded_hybridSim_agmwOuter _ _ κ Cset _
      (isCostBounded_authGMW2SimWord _ κ hne))

/-- Per-activation external-query budget `randSFE2SimExtBound Cset` for `randSFE2SimOfHCom2`. -/
theorem isExtQueryBounded_randSFE2SimOfHCom2 (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin 2)) :
    (randSFE2SimOfHCom2 wIn wRand wOut C κ Cset).IsExtQueryBounded (randSFE2SimExtBound Cset) :=
  isExtQueryBounded_sim_of_cost wIn wRand wOut C _ _ κ Cset
    (fun hne => isCostBounded_hybridSim_agmwOuter _ _ κ Cset _
      (isCostBounded_hybridSim_agmwOuter _ _ κ Cset _ (isCostBounded_authGMW2SimWord _ κ hne)))

/-- Per-activation external-query budget `randSFE2SimExtBound Cset` for `randSFE2SimOfHComAnd`. -/
theorem isExtQueryBounded_randSFE2SimOfHComAnd (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin 2)) :
    (randSFE2SimOfHComAnd wIn wRand wOut C κ Cset).IsExtQueryBounded (randSFE2SimExtBound Cset) :=
  isExtQueryBounded_sim_of_cost wIn wRand wOut C _ _ κ Cset
    (fun hne => isCostBounded_hybridSim_agmwOuter _ _ κ Cset _
      (isCostBounded_authGMW2SimWord _ κ hne))

/-- Outer-query reduction for the honest-branch simulator of `randSFE2SimOfBitOT` on
`randSFE2OuterQ nq`, realizing any chosen `(sAG, sD)` shadow state pair. -/
theorem randSFE2OfBitOT_exists_outer_handle (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin 2)) (nq : AGMWNetQ) (sAG : AGMWSimWordState)
    (sD : DenseAuthState 2) :
    ∃ (s : (compSim (randSFEHonestSim 2 wIn wRand)
        (hybridSim (maliciousGMW2CircuitFamilyDummySimOfBitOT (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C))) κ Cset).State),
      ∃ f, ((compSim (randSFEHonestSim 2 wIn wRand)
        (hybridSim (maliciousGMW2CircuitFamilyDummySimOfBitOT (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C))) κ Cset).handle
        (randSFE2OuterQ nq)).run s =
      f <$> (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit)
          ((maliciousGMWCircuitFamilySim 2 (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit 2 wIn wRand wOut C) κ Cset).runFrom
            (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
              (NetQ := Unit) (NetR := Unit)
              ((fun sAG' =>
                ((Sum.inr (Sum.inl AGMWNetR.ack) :
                  RoutedNetR AuthGMWOutput (AGMWNetR ⊕ HComMulOfBitOTRealR)), sAG')) <$>
                agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
                  (xorRandCircuit 2 wIn wRand wOut C) κ) Cset nq sAG)) sD)) PUnit.unit :=
  randSFE2_single_outer_handle wIn wRand wOut C _ κ Cset nq sAG sD

/-- Outer-query reduction for the honest-branch simulator of `randSFE2SimOfHCom2` on
`randSFE2OuterQ nq`, realizing any chosen `(sAG, sD)` shadow state pair. -/
theorem randSFE2OfHCom2_exists_outer_handle (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin 2)) (nq : AGMWNetQ) (sAG : AGMWSimWordState)
    (sD : DenseAuthState 2) :
    ∃ (s : (compSim (randSFEHonestSim 2 wIn wRand)
        (hybridSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C))) κ Cset).State),
      ∃ f, ((compSim (randSFEHonestSim 2 wIn wRand)
        (hybridSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C))) κ Cset).handle
        (randSFE2OuterQ nq)).run s =
      f <$> (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit)
          ((maliciousGMWCircuitFamilySim 2 (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit 2 wIn wRand wOut C) κ Cset).runFrom
            (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
              (NetQ := Unit) (NetR := Unit)
              ((fun sAG' =>
                ((Sum.inr (Sum.inl AGMWNetR.ack) :
                  RoutedNetR AuthGMWOutput (AGMWNetR ⊕ HComMulOfHCom2RealR)), sAG')) <$>
                agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
                  (xorRandCircuit 2 wIn wRand wOut C) κ) Cset nq sAG)) sD)) PUnit.unit :=
  let cap := authGMW2MulCap (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
    (xorRandCircuit 2 wIn wRand wOut C))
  exists_outer_handle_of_agmw wIn wRand wOut C _ κ Cset nq sAG sD (fun ⟨_, _, a⟩ => a)
    (fun ⟨x, y, _⟩ a => (x, (y, a)))
    (agmw2_outer_comp_hybridSim _ κ Cset (authGMW2WordSimOfHComAnd _)
      (hComMulWordSlotSimOfHCom2 cap) Prod.snd (fun x a => (x.1, a))
      (agmw2_outer_comp_hybridSim _ κ Cset (authGMW2SimWord _) (hComMulSimWord cap)
        id (fun _ a => a) (agmw2SimWord_handle_outer _ κ Cset)))
    (ex_proj_comp (μ := (hComMulWordSlotSimOfHCom2 cap κ Cset).init.eval) Prod.snd
      (ex_proj_comp (μ := (hComMulSimWord cap κ Cset).init.eval) id fun c => ⟨c, rfl⟩) sAG)

/-- Outer-query reduction for the honest-branch simulator of `randSFE2SimOfHComAnd` on
`randSFE2OuterQ nq`, realizing any chosen `(sAG, sD)` shadow state pair. -/
theorem randSFE2OfHComAnd_exists_outer_handle (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin 2)) (nq : AGMWNetQ) (sAG : AGMWSimWordState)
    (sD : DenseAuthState 2) :
    ∃ (s : (compSim (randSFEHonestSim 2 wIn wRand)
        (hybridSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C))) κ Cset).State),
      ∃ f, ((compSim (randSFEHonestSim 2 wIn wRand)
        (hybridSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C))) κ Cset).handle
        (randSFE2OuterQ nq)).run s =
      f <$> (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit)
          ((maliciousGMWCircuitFamilySim 2 (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit 2 wIn wRand wOut C) κ Cset).runFrom
            (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
              (NetQ := Unit) (NetR := Unit)
              ((fun sAG' =>
                ((Sum.inr (Sum.inl AGMWNetR.ack) :
                  RoutedNetR AuthGMWOutput
                    (AGMWNetR ⊕ RoutedNetR HComMulOutput HComMulCompNetR)), sAG')) <$>
                agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
                  (xorRandCircuit 2 wIn wRand wOut C) κ) Cset nq sAG)) sD)) PUnit.unit :=
  randSFE2_single_outer_handle wIn wRand wOut C _ κ Cset nq sAG sD

/-- Two-query (`.query` then `.abort`) reduction of the honest-branch simulator of
`randSFE2SimOfBitOT` on `randSFE2OuterQ .abort` under partial corruption. -/
theorem randSFE2OfBitOT_honest_handle_abort (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    {κ : ℕ} {Cset : Finset (Fin 2)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (s : (compSim (randSFEHonestSim 2 wIn wRand)
      (hybridSim (maliciousGMW2CircuitFamilyDummySimOfBitOT (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C))) κ Cset).State) :
    ∃ k : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2) → _,
      ((compSim (randSFEHonestSim 2 wIn wRand)
      (hybridSim (maliciousGMW2CircuitFamilyDummySimOfBitOT (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C))) κ Cset).handle
      (randSFE2OuterQ .abort)).run s =
      queryNet (.inr .query) >>= fun r => queryNet (.inr .abort) >>= fun _ =>
        pure (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))))), k r) :=
  randSFE2_single_handle_abort wIn wRand wOut C _ hne0 hneU s

/-- Two-query (`.query` then `.abort`) reduction of the honest-branch simulator of
`randSFE2SimOfHCom2` on `randSFE2OuterQ .abort` under partial corruption. -/
theorem randSFE2OfHCom2_honest_handle_abort (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    {κ : ℕ} {Cset : Finset (Fin 2)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (s : (compSim (randSFEHonestSim 2 wIn wRand)
      (hybridSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C))) κ Cset).State) :
    ∃ k : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2) → _,
      ((compSim (randSFEHonestSim 2 wIn wRand)
      (hybridSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C))) κ Cset).handle
      (randSFE2OuterQ .abort)).run s =
      queryNet (.inr .query) >>= fun r => queryNet (.inr .abort) >>= fun _ =>
        pure (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))))), k r) := by
  rcases s with ⟨⟨sS, sD⟩, ⟨⟩⟩
  let gcap := gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
    (xorRandCircuit 2 wIn wRand wOut C)
  exact randSFE2_honest_handle_back_abort wIn wRand wOut C (authGMW2WordSimOfHCom2 gcap)
    (κ := κ) hne0 hneU (fun ⟨_, _, a⟩ => a) (fun ⟨x, y, _⟩ a => (x, (y, a)))
    (agmw2_outer_comp_hybridSim gcap κ Cset (authGMW2WordSimOfHComAnd gcap)
      (hComMulWordSlotSimOfHCom2 (authGMW2MulCap gcap)) Prod.snd (fun x a => (x.1, a))
      (agmw2_outer_comp_hybridSim gcap κ Cset (authGMW2SimWord gcap)
        (hComMulSimWord (authGMW2MulCap gcap))
        id (fun _ a => a) (agmw2SimWord_handle_outer gcap κ Cset))) sS sD

/-- Two-query (`.query` then `.abort`) reduction of the honest-branch simulator of
`randSFE2SimOfHComAnd` on `randSFE2OuterQ .abort` under partial corruption. -/
theorem randSFE2OfHComAnd_honest_handle_abort (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    {κ : ℕ} {Cset : Finset (Fin 2)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (s : (compSim (randSFEHonestSim 2 wIn wRand)
      (hybridSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C))) κ Cset).State) :
    ∃ k : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2) → _,
      ((compSim (randSFEHonestSim 2 wIn wRand)
      (hybridSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C))) κ Cset).handle
      (randSFE2OuterQ .abort)).run s =
      queryNet (.inr .query) >>= fun r => queryNet (.inr .abort) >>= fun _ =>
        pure (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))))), k r) :=
  randSFE2_single_handle_abort wIn wRand wOut C _ hne0 hneU s

end Cslib.Crypto.Protocols.UC
