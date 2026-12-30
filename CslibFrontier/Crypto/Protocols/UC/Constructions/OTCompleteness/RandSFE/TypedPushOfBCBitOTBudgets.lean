/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.OfBCBitOT
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete

/-!
# External-Query Budgets for `RandSFE/OfBCBitOT`

Proves `κ`-independent, capacity-independent external-query budgets (`Machine.IsExtQueryBounded`,
where private coin draws cost `0`) across all five layers of the verbatim word-state simulator
`randSFESimOfBCBitOT` (reusing `multiHComSimWord_isExtQueryBounded` from `MultiHComSimWord.lean`)
and the total-call bound `1` for `fsfeRandCircuitFamily`.

## Main definitions

In `Cslib.Crypto.Protocols.UC`:

* `authGMWSimWordOfBCExtBudget`, `multiHComSimOfBCBitOTExtBudget`,
  `randSFESimOfBCBitOTExtBudget`: closed-form `κ`- and capacity-independent external-query budgets.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `isExtQueryBounded_hybridSim`, `isExtQueryBounded_hetMultiHybridSim`,
  `isExtQueryBounded_embedDummySim`, `isExtQueryBounded_dynHybridSimWord`: combinator preservation
  laws for `Machine.IsExtQueryBounded`.
* `fsfeRandCircuitFamily_isBounded`: total-call bound `1` for the ideal functionality.
* `randSFEHonestSim_isExtQueryBounded`, `maliciousGMWCircuitFamilySim_isExtQueryBounded`,
  `hComSim0Word_isExtQueryBounded`, `hCom2BitOTSimWord_isExtQueryBounded`,
  `comAndSimWord_isExtQueryBounded`, `hComMulSimWord_isExtQueryBounded`,
  `hComMulWordSimOfBitOT_isExtQueryBounded`, `multiHComBCRelay_isExtQueryBounded`,
  `multiHComWordSimOfBCBitOT_isExtQueryBounded`, `authGMWSimWord_isExtQueryBounded`,
  `authGMWSimWordOfBC_isExtQueryBounded`, `randSFESimOfBCBitOT_isExtQueryBounded`: uniform
  per-layer and composed external-query budgets.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability
open scoped NNReal

/-! ### Combinator preservation laws for `Machine.IsExtQueryBounded` -/

section Combinators

variable {n m : ℕ} {In Out NetQ NetR SubIn SubOut : Type}

private theorem isExt_pure {ι : Type} {I : ι → Type} {α : Type} (a : α) (k : ℕ) :
    ProbOracleComp.IsQueryBounded (spec := I) (pure a) k :=
  OracleComp.IsCostBounded.pure a k

private theorem isExt_sample_bind {ι : Type} {I : ι → Type} {α β : Type}
    (p : ProbComp α) {f : α → ProbOracleComp I β} {k : ℕ}
    (hf : ∀ a, ProbOracleComp.IsQueryBounded (f a) k) :
    ProbOracleComp.IsQueryBounded (ProbOracleComp.sample (spec := I) p >>= f) k := by
  simpa only [Nat.zero_add] using (ProbOracleComp.IsQueryBounded.sample (spec := I) p).bind hf

private theorem isExt_query_bind {ι : Type} {I : ι → Type} {α : Type}
    (q : ι) {f : I q → ProbOracleComp I α} {k : ℕ}
    (hf : ∀ r, ProbOracleComp.IsQueryBounded (f r) k) :
    ProbOracleComp.IsQueryBounded (ProbOracleComp.query (spec := I) q >>= f) (k + 1) := by
  simpa only [Nat.add_comm] using (ProbOracleComp.IsQueryBounded.query (spec := I) q).bind hf

private theorem isExt_query_map {ι : Type} {I : ι → Type} {α : Type}
    (q : ι) (f : I q → α) {k : ℕ} (hk : 1 ≤ k) :
    ProbOracleComp.IsQueryBounded (f <$> ProbOracleComp.query (spec := I) q) k :=
  (OracleComp.isCostBounded_map_iff f _ _).mpr ((ProbOracleComp.IsQueryBounded.query q).mono hk)

private theorem isExt_run_lift_query {ι : Type} {I : ι → Type} {σ α : Type}
    (q : ι) (f : I q → α) (s : σ) {k : ℕ} (hk : 1 ≤ k) :
    ProbOracleComp.IsQueryBounded
      ((StateT.lift (f <$> ProbOracleComp.query (spec := I) q)).run s) k := by
  rw [StateT.run_lift]
  simpa only [Nat.add_zero] using (isExt_query_map q f hk).bind fun _ => isExt_pure _ 0

private theorem isExt_foldlM_list {ι : Type} {I : ι → Type} {α : Type}
    (L : List α) (f : α → ProbOracleComp I Unit)
    (hf : ∀ a, ProbOracleComp.IsQueryBounded (f a) 1) :
    ProbOracleComp.IsQueryBounded (L.foldlM (fun _ a => f a) ()) L.length := by
  induction L with
  | nil => exact isExt_pure () 0
  | cons a as ih =>
    simp only [List.foldlM_cons, List.length_cons]
    simpa only [Nat.add_comm] using (hf a).bind fun _ => ih

/-- `hybridSim` preserves per-activation external-query budgets with floor `1`. -/
theorem isExtQueryBounded_hybridSim {NQ₁ NR₁ NQ₂ NR₂ : Type}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {κ qS : ℕ} {C : Finset (Fin n)} (hS : (S κ C).IsExtQueryBounded qS) :
    (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S κ C).IsExtQueryBounded
      (max qS 1) := by
  intro q s
  rcases q with p | (oq | sq)
  · exact isExt_run_lift_query _ _ s (le_max_right qS 1)
  · exact isExt_run_lift_query _ _ s (le_max_right qS 1)
  · dsimp only [hybridSim, hybridSimMachine, liftSubNet, StateT.run, Functor.map, StateT.map]
    refine (OracleComp.IsCostBounded.interpret (cost := Sum.elim (fun _ => 0) fun _ => 1)
      (fun q' => ?_) ?_).mono (le_max_left qS 1)
    · dsimp only [OracleComp.sumHandler]
      cases q' with
      | inl c => exact OracleComp.IsCostBounded.query (Sum.inl c)
      | inr sq' => exact isExt_query_map _ _ le_rfl
    · exact (OracleComp.IsCostBounded.bind (hS sq s) (m := 0)
        fun x => OracleComp.IsCostBounded.pure (Sum.inr (Sum.inr x.1), x.2) 0).mono (le_refl _)

/-- `multiHybridSim` preserves per-activation external-query budgets with floor `1`. -/
private theorem isExtQueryBounded_multiHybridSim {SubIn' SubOut' NQ₁ NR₁ NQ₂ NR₂ : Type}
    {S : Fin m → Adversary n (RoutedNetQ n SubIn' NQ₁) (RoutedNetR SubOut' NR₁)
      (RoutedNetQ n SubIn' NQ₂) (RoutedNetR SubOut' NR₂)}
    {κ qS : ℕ} {C : Finset (Fin n)} (hS : ∀ j, (S j κ C).IsExtQueryBounded qS) :
    (multiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      S κ C).IsExtQueryBounded (max qS 1) := by
  intro q s
  rcases q with p | (oq | ⟨j, sq⟩)
  · exact isExt_run_lift_query _ _ s (le_max_right qS 1)
  · exact isExt_run_lift_query _ _ s (le_max_right qS 1)
  · dsimp only [multiHybridSim, pkgMultiHybridSim, StateT.run]
    refine (OracleComp.IsCostBounded.interpret (fun q' => ?_)
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hS j sq (s j)))).mono (le_max_left qS 1)
    cases q' with
    | inl c => exact OracleComp.IsCostBounded.query (Sum.inl c)
    | inr sq' => exact isExt_query_map _ _ le_rfl

/-- `hetMultiHybridSim` preserves per-activation external-query budgets with floor `1`. -/
theorem isExtQueryBounded_hetMultiHybridSim {SubIn' SubOut' NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    {S : (j : Fin m) → Adversary n (RoutedNetQ n (SubIn' j) (NQ₁ j))
      (RoutedNetR (SubOut' j) (NR₁ j)) (RoutedNetQ n (SubIn' j) (NQ₂ j))
      (RoutedNetR (SubOut' j) (NR₂ j))}
    {κ qS : ℕ} {C : Finset (Fin n)} (hS : ∀ j, (S j κ C).IsExtQueryBounded qS) :
    (hetMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      S κ C).IsExtQueryBounded (max qS 1) := by
  rw [hetMultiHybridSim_apply]
  intro q s
  rcases q with p | (oq | ⟨j, sq⟩)
  · exact isExt_run_lift_query _ _ s (le_max_right qS 1)
  · exact isExt_run_lift_query _ _ s (le_max_right qS 1)
  · dsimp only
    refine (OracleComp.IsCostBounded.interpret (fun q' => ?_)
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hS j sq (s j)))).mono (le_max_left qS 1)
    cases q' with
    | inl c => exact OracleComp.IsCostBounded.query (Sum.inl c)
    | inr sq' => exact isExt_query_map _ _ le_rfl

/-- `embedDummySim` preserves per-activation external-query budgets verbatim. -/
theorem isExtQueryBounded_embedDummySim {NQ₁ NR₁ NQ₂ NR₂ : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {S : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)}
    {κ qS : ℕ} {C : Finset (Fin n)} (hS : (S κ (pairCorrupt p0 p1 hne C)).IsExtQueryBounded qS) :
    (embedDummySim p0 p1 hne S κ C).IsExtQueryBounded qS := by
  intro q s
  rcases q with ⟨i, x⟩ | nq
  · dsimp only [embedDummySim, liftRoutedProgram, StateT.run]
    cases pairIndex p0 p1 hne i with
    | none => exact isExt_pure _ qS
    | some j =>
      refine OracleComp.IsCostBounded.interpret (fun q' => ?_) (hS (Sum.inl (j, x)) s)
      cases q' with
      | inl c => exact OracleComp.IsCostBounded.query (Sum.inl c)
      | inr q' => exact OracleComp.IsCostBounded.query _
  · dsimp only [embedDummySim, liftRoutedProgram, StateT.run]
    refine OracleComp.IsCostBounded.interpret (fun q' => ?_) (hS (Sum.inr nq) s)
    cases q' with
    | inl c => exact OracleComp.IsCostBounded.query (Sum.inl c)
    | inr q' => exact OracleComp.IsCostBounded.query _

/-- `dynHybridSimWord` preserves per-activation external-query budgets with floor `1`. -/
theorem isExtQueryBounded_dynHybridSimWord {SID NQ₁ NR₁ NQ₂ NR₂ : Type} [DecidableEq SID]
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {κ qS : ℕ} {C : Finset (Fin n)} (hS : (S κ C).IsExtQueryBounded qS) :
    (dynHybridSimWord (SID := SID) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      S κ C).IsExtQueryBounded (max qS 1) := by
  intro q tbl
  rcases q with p | (oq | ⟨sid, sq⟩)
  · exact isExt_run_lift_query _ _ tbl (le_max_right qS 1)
  · exact isExt_run_lift_query _ _ tbl (le_max_right qS 1)
  · have hrun (st : (S κ C).State) :
        ProbOracleComp.IsQueryBounded
          (liftDynSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (NQ := NQ₂)
            (NR := NR₂) sid
            ((fun x => (Sum.inr (Sum.inr x.1), Cslib.ForMathlib.List.upsertAssoc sid x.2 tbl)) <$>
              ((S κ C).handle sq).run st :
              ProbOracleComp _ (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) × _)))
          (max qS 1) := by
      dsimp only [liftDynSubNet]
      refine (OracleComp.IsCostBounded.interpret (fun q' => ?_)
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hS sq st))).mono (le_max_left qS 1)
      cases q' with
      | inl c => exact OracleComp.IsCostBounded.query (Sum.inl c)
      | inr q' => exact isExt_query_map _ _ le_rfl
    dsimp only [dynHybridSimWord, dynHybridSimWordMachine, StateT.run]
    cases tbl.lookup sid with
    | some st => exact hrun st
    | none => exact isExt_sample_bind (S κ C).init hrun

private theorem isExtQueryBounded_singleSlotSim {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type}
    {TailNQ TailNR : Fin m → Type} {SubIn' SubOut' : Fin (m + 1) → Type}
    {S₀ : Adversary n (RoutedNetQ n (SubIn' 0) NQ₁₀) (RoutedNetR (SubOut' 0) NR₁₀)
      (RoutedNetQ n (SubIn' 0) NQ₂₀) (RoutedNetR (SubOut' 0) NR₂₀)}
    {κ qS : ℕ} {C : Finset (Fin n)} (hS : (S₀ κ C).IsExtQueryBounded qS) :
    (singleSlotSim (m := m) (SubIn := SubIn') (SubOut := SubOut')
      (NQ₁₀ := NQ₁₀) (NR₁₀ := NR₁₀) (NQ₂₀ := NQ₂₀) (NR₂₀ := NR₂₀)
      (TailNQ := TailNQ) (TailNR := TailNR) In Out NetQ NetR S₀ κ C).IsExtQueryBounded
      (max qS 1) := by
  intro q s
  rcases q with p | (oq | ⟨j, sq⟩)
  · exact isExt_run_lift_query _ _ s (le_max_right qS 1)
  · exact isExt_run_lift_query _ _ s (le_max_right qS 1)
  · cases j using Fin.cases with
    | zero =>
      dsimp only [singleSlotSim, singleSlotLiftSub0]
      refine (OracleComp.IsCostBounded.interpret (fun q' => ?_)
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hS sq s))).mono (le_max_left qS 1)
      cases q' with
      | inl c => exact OracleComp.IsCostBounded.query (Sum.inl c)
      | inr q' => exact isExt_query_map _ _ le_rfl
    | succ e =>
      dsimp only [singleSlotSim]
      exact isExt_query_map _ _ (le_max_right qS 1)

private theorem isExtQueryBounded_cast_execAdv {NQ₁ NR₁ : Type}
    {SubIn' SubOut' A B C' D' : Fin (m + 1) → Type} (hA : A = B) (hC : C' = D')
    {κ qS : ℕ} {C : Finset (Fin n)}
    (M : ExecAdversary n In Out
      (HetMultiNetQ (m + 1) NetQ fun j => RoutedNetQ n (SubIn' j) (A j))
      (NetR ⊕ ((i : Fin (m + 1)) × RoutedNetR (SubOut' i) (C' i))) NQ₁ NR₁)
    (hM : (M κ C).IsExtQueryBounded qS) :
    ((cast (by rw [hA, hC]) M : ExecAdversary n In Out
      (HetMultiNetQ (m + 1) NetQ fun j => RoutedNetQ n (SubIn' j) (B j))
      (NetR ⊕ ((i : Fin (m + 1)) × RoutedNetR (SubOut' i) (D' i))) NQ₁ NR₁) κ
      C).IsExtQueryBounded qS := by
  subst hA
  subst hC
  exact hM

private theorem isExtQueryBounded_singleSlotSimAt {NQ₁₀ NR₁₀ : Type}
    {SubIn' SubOut' NQ₂ NR₂ : Fin (m + 1) → Type}
    {S₀ : Adversary n (RoutedNetQ n (SubIn' 0) NQ₁₀) (RoutedNetR (SubOut' 0) NR₁₀)
      (RoutedNetQ n (SubIn' 0) (NQ₂ 0)) (RoutedNetR (SubOut' 0) (NR₂ 0))}
    {κ qS : ℕ} {C : Finset (Fin n)} (hS : (S₀ κ C).IsExtQueryBounded qS) :
    (singleSlotSimAt (m := m) (SubIn := SubIn') (SubOut := SubOut')
      (NQ₁₀ := NQ₁₀) (NR₁₀ := NR₁₀) (NQ₂ := NQ₂) (NR₂ := NR₂)
      In Out NetQ NetR S₀ κ C).IsExtQueryBounded (max qS 1) := by
  dsimp only [singleSlotSimAt]
  exact isExtQueryBounded_cast_execAdv
    (funext (Fin.cases rfl fun _ => rfl)) (funext (Fin.cases rfl fun _ => rfl)) _
    (isExtQueryBounded_singleSlotSim (NQ₂₀ := NQ₂ 0) (NR₂₀ := NR₂ 0)
      (TailNQ := fun e => NQ₂ e.succ) (TailNR := fun e => NR₂ e.succ) hS)

private theorem isExtQueryBounded_slot1Sim {SubIn' SubOut' NQ₂ NR₂ : Fin 2 → Type} {NQ₁ NR₁ : Type}
    {S : Adversary n (RoutedNetQ n (SubIn' 1) NQ₁) (RoutedNetR (SubOut' 1) NR₁)
      (RoutedNetQ n (SubIn' 1) (NQ₂ 1)) (RoutedNetR (SubOut' 1) (NR₂ 1))}
    {κ qS : ℕ} {C : Finset (Fin n)} (hS : (S κ C).IsExtQueryBounded qS) :
    (slot1Sim (SubIn := SubIn') (SubOut := SubOut') (NQ₂ := NQ₂) (NR₂ := NR₂)
      (NQ₁ := NQ₁) (NR₁ := NR₁) In Out NetQ NetR S κ C).IsExtQueryBounded (max qS 1) := by
  have hrel {Q R Q' R' : Type} (fq : Q → Q') (fr : Q → R' → R) :
      (relayAdversary n fq fr κ C).IsExtQueryBounded 1 :=
    fun _ _ => isExt_query_map _ _ le_rfl
  have h2 := isExtQueryBounded_singleSlotSim (m := 1) (In := In) (Out := Out)
    (NetQ := NetQ) (NetR := NetR)
    (SubIn' := fun j => SubIn' j.rev) (SubOut' := fun j => SubOut' j.rev)
    (NQ₁₀ := NQ₁) (NR₁₀ := NR₁) (NQ₂₀ := NQ₂ 1) (NR₂₀ := NR₂ 1)
    (TailNQ := fun _ => NQ₂ 0) (TailNR := fun _ => NR₂ 0) hS
  dsimp only [slot1Sim, compSim]
  simpa only [Nat.one_mul, Nat.mul_one] using (hrel _ _).comp (h2.comp (hrel _ _))

end Combinators

/-! ### Ideal functionality total-call bound -/

/-- Every activation of `fsfeRandCircuitFamily` makes at most `1` call (sampling the random tape
when the last party submits). -/
theorem fsfeRandCircuitFamily_isBounded (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) :
    ((fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol κ Cset).IsBounded 1 := by
  refine ⟨.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, val | _⟩ | bq
  · dsimp only [IdealFunctionality.toProtocol, fsfeRandCircuitFamily, RandSFEFamilyState.input,
      RandSFEFamilyState.inputWith, StateT.run]
    split_ifs
    · exact Machine.isQueryBounded_sample
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (BitString.uniformBits_isQueryBounded _))
    · exact .pure _ 1
  · exact .pure _ 1
  · exact .pure _ 1

/-! ### Leaf external-query budgets for the five-layer simulator stack -/

section LeafBudgets

/-- Every activation of `randSFEHonestSim` makes at most `1` external query. -/
theorem randSFEHonestSim_isExtQueryBounded (n : ℕ) (wIn wRand : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) :
    (randSFEHonestSim n wIn wRand κ Cset).IsExtQueryBounded 1 := fun q s => by
  rw [show ((randSFEHonestSim n wIn wRand κ Cset).handle q).run s =
      ((randSFEHonestSim n wIn wRand κ Cset).handle q).run PUnit.unit from rfl,
    randSFEHonestSim_handle_run]
  exact isExt_query_map _ _ le_rfl

/-- Every activation of `maliciousGMWCircuitFamilySim` makes at most `n + 2` external queries. -/
theorem maliciousGMWCircuitFamilySim_isExtQueryBounded (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) :
    (maliciousGMWCircuitFamilySim n wIn wOut C κ Cset).IsExtQueryBounded (n + 2) :=
  fun q s => (isQueryBounded_maliciousGMWCircuitFamilySimHandle n wIn wOut C κ Cset q s).of_le
    fun c => by cases c <;> simp

/-- Every activation of `hComSim0Word` makes at most `2` external queries (all GF(2) and mask
sampling draws are private coins). -/
theorem hComSim0Word_isExtQueryBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (hComSim0Word cap κ C).IsExtQueryBounded 2 := by
  have hsettle (ids : List ℕ) (y : Bool) (tag delta : List Bool) (s : HCom.HComSimWordState) :
      ProbOracleComp.IsQueryBounded (s.settleOpen κ ids y tag delta) 2 := by
    dsimp only [HCom.HComSimWordState.settleOpen]
    split_ifs
    · exact isExt_query_bind _ fun _ => isExt_query_bind _ fun _ => isExt_pure _ 0
    · exact isExt_query_bind _ fun _ => isExt_pure _ 1
  intro q s
  rcases q with _ | (nq | ⟨sid, rq⟩)
  · exact isExt_pure _ 2
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    cases nq <;>
      (dsimp only [HCom.HComSimWordState.netHandle, HCom.HComSimWordState.netSendSetupChallenge,
        HCom.HComSimWordState.netSendSetupResponse, HCom.HComSimWordState.netVerifySetup,
        HCom.HComSimWordState.netSendCommit, HCom.HComSimWordState.netSendOpen,
        HCom.HComSimWordState.netRecvCommit, HCom.HComSimWordState.netRecvOpen]
       repeat (first
        | exact isExt_pure _ 2
        | exact hsettle _ _ _ _ _
        | exact isExt_query_bind _ fun _ => isExt_query_bind _ fun _ => isExt_pure _ 0
        | exact isExt_query_bind _ fun _ => isExt_pure _ 1
        | refine isExt_query_bind _ fun _ => ?_
        | refine isExt_sample_bind _ fun _ => ?_
        | exact isExt_pure _ 1
        | split_ifs
        | split))
  · dsimp only [hComSim0Word, StateT.run]
    split_ifs
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le 2))
    · exact isExt_pure _ 2

/-- Every activation of `hCom2BitOTSimWord` makes at most `16` external queries, independently of
`cap`, `κ`, and `C`. -/
theorem hCom2BitOTSimWord_isExtQueryBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (hCom2BitOTSimWord cap κ C).IsExtQueryBounded 16 := by
  have h0 (C' : Finset (Fin 2)) : (hComBitOTSimWord cap κ C').IsExtQueryBounded 16 := by
    have hot' : (stringOTSimWord (hComOTLen cap) κ C').IsExtQueryBounded 8 := by
      have h := (stringOTSimWord_polyBounded (hComOTLen cap) κ C').isExtQueryBounded
      simpa only [Polynomial.eval_ofNat] using h
    have hdyn' := isExtQueryBounded_dynHybridSimWord (SID := ℕ) (In := HComInput)
      (Out := HComOutput) (NetQ := HCom.HComNetQ) (NetR := HCom.HComNetR) hot'
    dsimp only [hComBitOTSimWord, compSim]
    exact (hdyn'.comp (hComSim0Word_isExtQueryBounded cap κ C')).mono (by decide)
  have hpair : (multiHybridSim (In := HComInput) (Out := HComOutput) (NetQ := Empty) (NetR := Empty)
      ![hComBitOTSimWord cap,
        embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide) (hComBitOTSimWord cap)]
      κ C).IsExtQueryBounded 16 := by
    have hf : ∀ j : Fin 2,
        ((![hComBitOTSimWord cap,
            embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide) (hComBitOTSimWord cap)] j)
          κ C).IsExtQueryBounded 16 :=
      Fin.forall_fin_two.mpr ⟨h0 C,
        isExtQueryBounded_embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide)
          (h0 (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C))⟩
    have hm := isExtQueryBounded_multiHybridSim
      (In := HComInput) (Out := HComOutput) (NetQ := Empty) (NetR := Empty) hf
    exact hm.mono (by decide : max 16 1 ≤ 16)
  dsimp only [hCom2BitOTSimWord, compSim]
  exact (hpair.comp (hCom2Sim_isBounded κ C).isExtQueryBounded).mono (by decide : 16 * 1 ≤ 16)

/-- Every activation of `comAndSimWord` makes at most `2` external queries. -/
theorem comAndSimWord_isExtQueryBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (comAndSimWord cap κ C).IsExtQueryBounded 2 := by
  have hmaybe (c : Bool) (q : RoutedNetQ 2 HComAndInput HComAndBackdoor) :
      ProbOracleComp.IsQueryBounded (ComAndWordInternal.maybeQueryNetWord c q) 1 := by
    cases c
    · exact isExt_pure _ 1
    · exact isExt_query_bind _ fun _ => isExt_pure _ 0
  have hsyncIf (skip : Bool) (q : HComAndBackdoor) (f) (s) :
      ProbOracleComp.IsQueryBounded (ComAndWordInternal.syncIfWord skip q f s) 1 := by
    cases skip
    · exact isExt_query_bind _ fun _ => isExt_pure _ 0
    · exact isExt_pure _ 1
  have hsyncS (sender : Fin 2) (id : ℕ) (s) :
      ProbOracleComp.IsQueryBounded (ComAndWordInternal.simSyncSlotWord C (cap κ) κ sender id s)
        1 := by
    dsimp only [ComAndWordInternal.simSyncSlotWord, ComAndWordInternal.simSyncProofWord]
    repeat (first | exact isExt_pure _ 1 | exact hsyncIf _ _ _ _ | split_ifs)
  have hif {ι : Type} {I : ι → Type} {α : Type} {P : Prop} [Decidable P] (a : α)
      {p : ProbOracleComp I α} (hp : ¬P → ProbOracleComp.IsQueryBounded p 2) :
      ProbOracleComp.IsQueryBounded (if P then pure a else p) 2 := by
    by_cases h : P
    · rw [ite_eq_left h]
      exact isExt_pure _ 2
    · rw [ite_eq_right h]
      exact hp h
  intro q (s : ComAndWordInternal.ComAndSimWordState)
  rcases q with _ | (nq | (⟨i, cmd⟩ | ⟨sender, bq⟩))
  · exact isExt_pure _ 2
  · dsimp only [comAndSimWord, ComAndWordInternal.comAndSimWordHandle,
      ComAndWordInternal.simSyncProofWord, StateT.run]
    cases nq with
    | readProof sender _ =>
      exact hif _ fun _ => ((hsyncIf _ _ _ _).bind fun _ => isExt_pure _ 0).mono (by decide)
    | sendChallenge sender _ _ _ =>
      refine hif _ fun _ => ((hsyncIf _ _ _ _).bind (m := 1) fun s1 => ?_).mono (by decide)
      cases s1.verifier _ _ <;> dsimp only <;> repeat (first
        | exact isExt_pure _ 1 | refine isExt_sample_bind _ fun _ => ?_ | split_ifs)
    | deliverChallenge sender _ _ =>
      refine hif _ fun _ => ((hsyncIf _ _ _ _).bind (m := 1) fun s1 => ?_).mono (by decide)
      cases s1.prover _ _ <;> repeat (first
        | exact isExt_pure _ 1 | refine isExt_sample_bind _ fun _ => ?_ | split_ifs)
    | finishVerify sender _ =>
      refine hif _ fun _ => ?_
      cases s.verifier _ _ <;> repeat (first
        | exact isExt_pure _ 2 | exact isExt_query_bind _ fun _ => isExt_pure _ 1
        | exact ((hmaybe _ _).bind (m := 1) fun _ =>
            isExt_query_bind _ fun _ => isExt_pure _ 0).mono (by decide) | split_ifs | split)
  · dsimp only [comAndSimWord, ComAndWordInternal.comAndSimWordHandle, StateT.run]
    refine hif _ fun _ => ?_
    cases cmd <;> dsimp only <;> first
      | exact isExt_pure _ 2
      | exact ((hmaybe _ _).bind (m := 0) fun _ => isExt_pure _ 0).mono (by decide)
  · cases bq with
    | queryCommit id | deliverCommit id =>
      exact (hsyncS sender id s).bind fun _ => (hmaybe _ _).bind fun _ => isExt_pure _ 0
    | queryOpen _ | deliverOpen _ =>
      exact (hsyncIf _ _ _ s).bind fun _ => (hmaybe _ _).bind fun _ => isExt_pure _ 0
    | abort => exact ((hmaybe true _).bind fun _ => isExt_pure _ 0).mono (by decide)

private theorem isExt_hComMul_q :
    (∀ i x, ProbOracleComp.IsQueryBounded (spec := HComMulIdealNetSpec) (qIdealParty i x) 1) ∧
    (∀ b, ProbOracleComp.IsQueryBounded (spec := HComMulIdealNetSpec) (qIdealBack b) 1) ∧
    (∀ b, ProbOracleComp.IsQueryBounded (spec := HComMulIdealNetSpec) (qIdealHComBack b) 1) :=
  ⟨fun _ _ => isExt_query_bind _ fun r => by cases r <;> exact isExt_pure _ 0,
   fun _ => isExt_query_bind _ fun r => by cases r <;> exact isExt_pure _ 0,
   fun _ => isExt_query_bind _ fun r => by
     cases r with
     | inl _ => exact isExt_pure _ 0
     | inr r' => cases r' <;> exact isExt_pure _ 0⟩

private theorem isExt_hComMul_commit {β : Type} (qhb : ProbOracleComp HComMulIdealNetSpec β)
    (h1 : ProbOracleComp.IsQueryBounded qhb 1)
    {α : Type} {f : β → ProbOracleComp HComMulIdealNetSpec α}
    (hf : ∀ r, ProbOracleComp.IsQueryBounded (f r) 3) :
    ProbOracleComp.IsQueryBounded (qhb >>= f) 4 :=
  (h1.bind hf).mono (by decide)

/-- Every activation of `hComMulSimWord` makes at most `4` external queries. -/
theorem hComMulSimWord_isExtQueryBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (hComMulSimWord cap κ C).IsExtQueryBounded 4 := by
  obtain ⟨hqp, hqb, hqhb⟩ := isExt_hComMul_q
  have hsample (K : ℕ) (o : Option (List Bool)) (k : ℕ) :
      ProbOracleComp.IsQueryBounded (HComMulSimWord.Internal.sampleOrPure K o) k := by
    cases o <;> first
      | exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le k) | exact isExt_pure _ k
  have hsub0 (subQ) (s) :
      ProbOracleComp.IsQueryBounded (HComMulSimWord.Internal.simSub0Word (cap κ) C subQ s) 1 := by
    rcases subQ with ⟨i, x⟩ | bq
    · dsimp only [HComMulSimWord.Internal.simSub0Word, HComMulSimWord.Internal.simSub0PartyWord]
      split_ifs
      · cases x <;> dsimp only <;> repeat first
          | exact isExt_pure _ 1 | exact (hqp _ _).bind (m := 0) fun _ => isExt_pure _ 0
          | exact (hqhb _).bind (m := 0) fun _ => by split_ifs <;> exact isExt_pure _ 0
          | split_ifs
      · exact isExt_pure _ 1
    · dsimp only [HComMulSimWord.Internal.simSub0Word, HComMulSimWord.Internal.simSub0BackWord]
      cases bq with
      | hcom h =>
        cases h with | mk _ cmd => cases cmd <;> dsimp only <;> repeat first
          | exact isExt_pure _ 1 | exact (hqb _).bind fun _ => isExt_pure _ 0
          | exact (hqhb _).bind fun _ => isExt_pure _ 0 | split_ifs
      | queryAnd _ _ | deliverAnd _ _ | abortAnd _ _ =>
        dsimp only
        repeat first
          | exact isExt_pure _ 1 | exact (hqb _).bind fun _ => isExt_pure _ 0
          | exact (hqhb _).bind fun _ => isExt_pure _ 0 | split_ifs
  intro q s
  rcases q with _ | (nq | ⟨j, subQ⟩)
  · exact isExt_pure _ 4
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    cases nq <;>
      (dsimp only [HComMulSimWord.Internal.simNetWord, HComMulSimWord.Internal.simInitRWord,
        HComMulSimWord.Internal.simStartOT1Word, HComMulSimWord.Internal.simOpenDWord,
        HComMulSimWord.Internal.simOpenEWord, HComMulSimWord.Internal.simCommitOT1Word,
        HComMulSimWord.Internal.simVerifyChal1Word, HComMulSimWord.Internal.simRespondChal2Word,
        HComMulSimWord.Internal.simVerifyChal2Word, HComMulSimWord.Internal.simFinish0Word,
        HComMulSimWord.Internal.simFinish1Word, HComMulSimWord.Internal.simCheck0ComWord,
        HComMulSimWord.Internal.simSendChal1Word, HComMulSimWord.Internal.simRespondChal1Word,
        HComMulSimWord.Internal.simSendChal2Word, HComMulSimWord.Internal.simCommitUWord,
        HComMulSimWord.Internal.simCommitVWord, HComMulSimWord.Internal.simAbortPartyWord]
       repeat first
        | exact isExt_pure _ _ | refine isExt_sample_bind _ fun _ => ?_
        | refine isExt_hComMul_commit _ (hqhb _) fun _ => ?_
        | refine ((hqb _).bind (m := 3) fun _ => ?_).mono (by decide)
        | refine ((hsample _ _ 0).bind (m := 3) fun _ => ?_).mono (by decide)
        | exact ((hqp _ _).bind fun _ => (hqb _).bind fun _ =>
            (hqb _).bind fun _ => isExt_pure _ 0).mono (by decide)
        | exact ((hqb _).bind fun _ => (hqb _).bind fun _ => isExt_pure _ 0).mono (by decide)
        | exact ((hqb _).bind fun _ => isExt_pure _ 0).mono (by decide) | split_ifs | split)
  · cases j using Fin.cases with
    | zero => exact (OracleComp.isCostBounded_map_iff _ _ _).mpr ((hsub0 subQ s).mono (by decide))
    | succ e =>
      cases Fin.eq_zero e
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      dsimp only [HComMulSimWord.Internal.simSub1Word, HComMulSimWord.Internal.simSub1BackWord]
      rcases subQ with ⟨i, x⟩ | bq <;> dsimp only <;> repeat first
        | exact isExt_pure _ 4 | refine isExt_sample_bind _ fun _ => ?_
        | refine (hsample _ _ 0).bind (m := 4) fun _ => ?_ | split_ifs | split

/-- Every activation of `hComMulWordSimOfBitOT` makes at most `4480` (`4 * 2 * 35 * 16`) external
queries, independently of `cap`, `κ`, and `C`. -/
theorem hComMulWordSimOfBitOT_isExtQueryBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (hComMulWordSimOfBitOT cap κ C).IsExtQueryBounded 4480 := by
  dsimp only [hComMulWordSimOfBitOT, hComMulWordSimOfHCom2OT, hComMulWordSimOfHCom2,
    hComMulWordSlotSimOfHCom2, hComMulWordSlotSimOfOT, hComMulWordSlotSimOfBitOT, compSim]
  have hslot2 := isExtQueryBounded_singleSlotSimAt (m := 1) (In := HComMulInput)
    (Out := HComMulOutput) (NetQ := MulNetQ) (NetR := MulNetR) (SubIn' := HComMulSubIn)
    (SubOut' := HComMulSubOut) (NQ₂ := HComMulIdealNQ) (NR₂ := HComMulIdealNR)
    (comAndSimWord_isExtQueryBounded (mulExtCap cap) κ C)
  have hot : (dynStringOTWordSim MulOTSID mulOTLen κ C).IsExtQueryBounded 35 := by
    simpa only [Polynomial.eval_ofNat] using
      (dynStringOTWordSim_polyBounded MulOTSID mulOTLen κ C).isExtQueryBounded
  have hslotOT := isExtQueryBounded_slot1Sim (In := HComMulInput) (Out := HComMulOutput)
    (NetQ := MulNetQ) (NetR := MulNetR) (SubIn' := HComMulSubIn) (SubOut' := HComMulSubOut)
    (NQ₂ := HComMulOfHCom2NQ) (NR₂ := HComMulOfHCom2NR) hot
  have hbit := isExtQueryBounded_singleSlotSim (m := 1) (In := HComMulInput)
    (Out := HComMulOutput) (NetQ := MulNetQ) (NetR := MulNetR) (SubIn' := HComMulSubIn)
    (SubOut' := HComMulSubOut) (TailNQ := fun _ => DynStringOTCompNetQ MulOTSID)
    (TailNR := fun _ => DynStringOTCompNetR)
    (isExtQueryBounded_hybridSim (In := HComAndInput) (Out := HComAndOutput)
      (NetQ := ComAndNetQ) (NetR := ComAndNetR)
      (hCom2BitOTSimWord_isExtQueryBounded (extCap (mulExtCap cap)) κ C))
  exact (hbit.comp (hslotOT.comp (hslot2.comp (hComMulSimWord_isExtQueryBounded cap κ C)))).mono
    (by decide)

/-- Every activation of `multiHComBCRelay` makes at most `2 * n + 4` external queries. -/
theorem multiHComBCRelay_isExtQueryBounded (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    (multiHComBCRelay n cap κ C).IsExtQueryBounded (2 * n + 4) := by
  have hrc (q) : ProbOracleComp.IsQueryBounded (MultiHComBCRelay.relayCall (n := n) q) 1 :=
    isExt_query_map _ _ le_rfl
  have hsync (f : Fin n → MultiHComNetQ n) :
      ProbOracleComp.IsQueryBounded (MultiHComBCRelay.relaySyncPeers C f) n := by
    simpa only [MultiHComBCRelay.relaySyncPeers, List.length_finRange] using
      isExt_foldlM_list (List.finRange n)
        (fun j => if j ∈ C then MultiHComBCRelay.relayCall (.outer (f j)) >>= fun _ => pure ()
          else pure ())
        (fun j => by
          split_ifs
          · exact (hrc _).bind fun _ => isExt_pure _ 0
          · exact isExt_pure _ 1)
  have hvert (vk : VerKey n) (ch z : Bool) (log) :
      ProbOracleComp.IsQueryBounded (MultiHComBCRelay.relayVerify κ C vk ch z log) (2 * n + 4) := by
    dsimp only [MultiHComBCRelay.relayVerify]
    split_ifs
    · refine ((hrc _).bind (m := 2 * n + 3) fun _ => ?_).mono (by omega)
      split_ifs
      · exact ((hsync _).bind fun _ => (hrc _).bind fun _ => (hrc _).bind fun _ =>
          (hsync _).bind fun _ => (hrc _).bind fun _ => isExt_pure _ 0).mono (by omega)
      · exact isExt_pure _ (2 * n + 3)
    · exact isExt_pure _ (2 * n + 4)
    · exact isExt_pure _ (2 * n + 4)
  intro q s
  rcases q with _ | (q' | ⟨j, jq⟩)
  · exact isExt_pure _ (2 * n + 4)
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    dsimp only [MultiHComBCRelay.relayOuter, MultiHComBCRelay.relayEstablish]
    repeat (first
      | exact isExt_pure _ _
      | exact hvert _ _ _ _
      | refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      | exact ((hsync _).bind fun _ => (hrc _).bind fun _ =>
          (hrc _).bind fun _ => isExt_pure _ 0).mono (by omega)
      | exact ((hsync _).bind fun _ => (hrc _).bind fun _ => isExt_pure _ 0).mono (by omega)
      | exact ((hrc _).bind fun _ => isExt_pure _ 0).mono (by omega)
      | split_ifs
      | split)
  · cases j using Fin.cases with
    | zero => dsimp only [multiHComBCRelay]; exact isExt_pure _ (2 * n + 4)
    | succ _ =>
      dsimp only [multiHComBCRelay]
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      dsimp only [MultiHComBCRelay.relayPair]
      rcases jq with _ | _
      · dsimp only
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((hrc _).mono (Nat.succ_le_succ (Nat.zero_le _)))
      · dsimp only
        exact ((hrc _).bind fun _ => (hrc _).bind fun _ => isExt_pure _ 0).mono
          (by change 0 + 1 + 1 ≤ 2 * n + 4; omega)

/-- External-query budget `64 * n + 128` of `multiHComWordSimOfBCBitOT n cap`. -/
@[expose] def multiHComSimOfBCBitOTExtBudget (n : ℕ) : ℕ :=
  64 * n + 128

/-- Every activation of `multiHComWordSimOfBCBitOT n cap` makes at most
`multiHComSimOfBCBitOTExtBudget n` (`64 * n + 128`) external queries, independently of `cap`, `κ`,
and `C`. -/
theorem multiHComWordSimOfBCBitOT_isExtQueryBounded (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) :
    (multiHComWordSimOfBCBitOT n cap κ C).IsExtQueryBounded (multiHComSimOfBCBitOTExtBudget n) := by
  have hbc : (multiHComSimWordOfBC n cap κ C).IsExtQueryBounded (4 * n + 8) :=
    ((multiHComBCRelay_isExtQueryBounded n cap κ C).comp
      (multiHComSimWord_isExtQueryBounded n cap κ C)).mono (by omega)
  have hslot : (multiHComPairSlotSimOfBitOT n cap (MultiBCBackQ n)
      (BroadcastBackR n (List Bool)) κ C).IsExtQueryBounded 16 := by
    refine (isExtQueryBounded_hetMultiHybridSim (qS := 16) (Fin.cases ?_ fun e => ?_)).mono
      (by decide)
    · exact (Machine.isExtQueryBounded_id _).mono (by decide)
    · exact isExtQueryBounded_embedDummySim (pair0 e) (pair1 e) (pair0_ne_pair1 e)
        (hCom2BitOTSimWord_isExtQueryBounded (multiHComPairCap n cap) κ _)
  exact (hslot.comp hbc).mono (by dsimp only [multiHComSimOfBCBitOTExtBudget]; omega)

/-- Every activation of `authGMWSimWord` makes at most `n + 2` external queries. -/
theorem authGMWSimWord_isExtQueryBounded (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    (authGMWSimWord n cap κ C).IsExtQueryBounded (n + 2) := by
  have hqp (i : Fin n) (x : AuthGMWInput n) :
      ProbOracleComp.IsQueryBounded (AuthGMWSim.qIdealParty i x) 1 :=
    isExt_query_bind _ fun r => by cases r <;> exact isExt_pure _ 0
  have hqb (b : AuthGMWBackQ n) :
      ProbOracleComp.IsQueryBounded (AuthGMWSim.qIdealBack b) 1 :=
    isExt_query_bind _ fun r => by cases r <;> exact isExt_pure _ 0
  have hfc (f : Fin n → AuthGMWInput n) :
      ProbOracleComp.IsQueryBounded (AuthGMWSim.forCorrupt C f) n := by
    simpa only [AuthGMWSim.forCorrupt, List.length_finRange] using
      isExt_foldlM_list (List.finRange n)
        (fun j => if j ∈ C then AuthGMWSim.qIdealParty j (f j) >>= fun _ => pure () else pure ())
        (fun j => by
          split_ifs
          · exact (hqp j _).bind fun _ => isExt_pure _ 0
          · exact isExt_pure _ 1)
  intro q s
  rcases q with _ | (nq | ⟨j, subQ⟩)
  · exact isExt_pure _ (n + 2)
  · dsimp only [authGMWSimWord, AuthGMWSimWordState.handleWord]
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    cases nq <;>
      (dsimp only [AuthGMWSimWordState.simNetWord,
        AuthGMWSimWordState.simStartWireWord,
        AuthGMWSimWordState.simSacStartWord, AuthGMWSimWordState.simSacCommitCoinWord,
        AuthGMWSimWordState.simSacOpenCoinWord, AuthGMWSimWordState.simSacOpenDWord,
        AuthGMWSimWordState.simSyncCommitMaskWord, AuthGMWSimWordState.simSyncChallengeWord,
        AuthGMWSimWordState.simSyncRespondWord,
        AuthGMWSimWordState.simStartOpenWord, AuthGMWSimWordState.simAbortWord,
        AuthGMWSimWordState.simSendOpenWord, AuthGMWSimWordState.simFinalizeOpenWord,
        AuthGMWSimWordState.simFinalizeWireWord]
       repeat (first
        | exact isExt_pure _ (n + 2)
        | refine isExt_sample_bind _ fun _ => ?_
        | refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
        | exact ((hfc _).bind (m := 2) fun _ => (hqb _).bind (m := 1) fun _ =>
            (hqp _ _).bind (m := 0) fun _ => isExt_pure _ 0).mono (by omega)
        | exact ((hfc _).bind (m := 1) fun _ => (hqb _).bind (m := 0) fun _ =>
            isExt_pure _ 0).mono (by omega)
        | exact ((hqb _).bind (m := 0) fun _ => isExt_pure _ 0).mono (by omega)
        | exact ((hqb _).bind (m := 0) fun _ => by split_ifs <;> exact isExt_pure _ 0).mono
            (by omega)
        | split_ifs
        | split))
  · cases j using Fin.cases with
    | zero => dsimp only [authGMWSimWord, AuthGMWSimWordState.handleWord,
        AuthGMWSimWordState.simSubWord]; exact isExt_pure _ (n + 2)
    | succ _ => dsimp only [authGMWSimWord, AuthGMWSimWordState.handleWord,
        AuthGMWSimWordState.simSubWord]; exact isExt_sample_bind _ fun _ => isExt_pure _ (n + 2)

/-- External-query budget of `authGMWSimWordOfBC n cap`. -/
@[expose] def authGMWSimWordOfBCExtBudget (n : ℕ) : ℕ :=
  if n = 1 then 9 else (n + 2) * max (n + 1) 2

/-- Every activation of `authGMWSimWordOfBC n cap` makes at most
`authGMWSimWordOfBCExtBudget n` external queries. -/
theorem authGMWSimWordOfBC_isExtQueryBounded (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    (authGMWSimWordOfBC n cap κ C).IsExtQueryBounded (authGMWSimWordOfBCExtBudget n) := by
  have hq1 {ι : Type} {I : ι → Type} {α β : Type} (p : ProbOracleComp I α)
      (hp : ProbOracleComp.IsQueryBounded p 1) (b : β) :
      ProbOracleComp.IsQueryBounded (p >>= fun _ => pure b) 1 :=
    hp.bind fun _ => isExt_pure b 0
  by_cases hn : n = 1
  · subst hn
    have hpeek : (AuthGMWBCRelay.peekSim (authGMWSimWord 1 cap) κ C).IsExtQueryBounded 3 :=
      fun | .inl _, _ => isExt_query_map _ _ (by decide)
          | .inr rq, s => (OracleComp.isCostBounded_map_iff _ _ _).mpr
              (authGMWSimWord_isExtQueryBounded 1 cap κ C rq s)
    have h1 : (AuthGMWBCRelay.relayOne cap κ C).IsExtQueryBounded 3 := fun q _ => by
      rcases q with _ | (oq | ⟨j, _⟩)
      · exact isExt_pure _ 3
      · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
        dsimp only [AuthGMWBCRelay.relay1Outer, AuthGMWBCRelay.relay1OpenReady]
        repeat first
          | exact isExt_pure _ 3 | refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
          | exact (hq1 _ (isExt_query_map _ _ le_rfl) _).mono (by decide)
          | exact ((isExt_query_map _ _ le_rfl).bind fun _ => (isExt_query_map _ _ le_rfl).bind
              fun _ => hq1 _ (isExt_query_map _ _ le_rfl) _).mono (by decide)
          | split_ifs | split
      · cases j using Fin.cases with
        | zero => exact isExt_pure _ 3
        | succ _ =>
          exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (isExt_query_map _ _ (by decide))
    exact h1.comp hpeek
  · have hsync (f : Fin n → AuthGMWNetQ n) :
        ProbOracleComp.IsQueryBounded (AuthGMWBCRelay.relaySyncPeers C f) n := by
      simpa only [AuthGMWBCRelay.relaySyncPeers, List.length_finRange] using
        isExt_foldlM_list (List.finRange n) (fun j =>
          if j ∈ C then AuthGMWBCRelay.relayCall (.outer (f j)) >>= fun _ => pure () else pure ())
          fun _ => by
            split_ifs
            · exact hq1 _ (isExt_query_map _ _ le_rfl) ()
            · exact isExt_pure _ 1
    have hrel : (authGMWBCRelay n cap κ C).IsExtQueryBounded (max (n + 1) 2) := fun q _ => by
      rcases q with _ | (oq | ⟨j, _⟩)
      · exact isExt_pure _ _
      · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
        dsimp only [AuthGMWBCRelay.relayOuter, AuthGMWBCRelay.relayPrivate,
          AuthGMWBCRelay.relayEstablish]
        repeat first
          | exact isExt_pure _ _ | refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
          | exact ((hsync _).bind fun _ => hq1 _ (isExt_query_map _ _ le_rfl) _).mono (by omega)
          | exact ((isExt_query_map _ _ le_rfl).bind fun _ =>
              isExt_query_map _ _ le_rfl).mono (by omega)
          | exact (hq1 _ (isExt_query_map _ _ le_rfl) _).mono (by omega)
          | exact (isExt_query_map _ _ le_rfl).mono (by omega) | split_ifs | split
      · cases j using Fin.cases with
        | zero => exact isExt_pure _ _
        | succ _ =>
          exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (isExt_query_map _ _ (by omega))
    have hcs : (compSim (authGMWSimWord n cap) (authGMWBCRelay n cap) κ C).IsExtQueryBounded
        (authGMWSimWordOfBCExtBudget n) := by
      simpa only [compSim, authGMWSimWordOfBCExtBudget, hn, ↓reduceIte, Nat.mul_comm] using
        hrel.comp (authGMWSimWord_isExtQueryBounded n cap κ C)
    match n with
    | 0 | _ + 2 => exact hcs
    | 1 => exact absurd rfl hn

/-- External-query budget of `randSFESimOfBCBitOT n wIn wRand wOut C` when some party is honest
(`Cset ≠ Finset.univ`). -/
@[expose] def randSFESimOfBCBitOTExtBudget (n : ℕ) : ℕ :=
  (n + 2) * (authGMWSimWordOfBCExtBudget n * max (multiHComSimOfBCBitOTExtBudget n) 4480)

/-- Every activation of the verbatim word-state simulator `randSFESimOfBCBitOT` makes `0` external
queries when `Cset = Finset.univ` and at most `randSFESimOfBCBitOTExtBudget n` otherwise. -/
theorem randSFESimOfBCBitOT_isExtQueryBounded (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) :
    (randSFESimOfBCBitOT n wIn wRand wOut C κ Cset).IsExtQueryBounded
      (if Cset = Finset.univ then 0 else randSFESimOfBCBitOTExtBudget n) := by
  dsimp only [randSFESimOfBCBitOT, fullCorruptionSim]
  split_ifs with hU
  · intro q s
    exact (ProbOracleComp.IsQueryBounded.sample _).mono le_rfl
  · let gmwCap := gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C)
    have htail : (authGMWWordTailSimOfBCBitOT n gmwCap κ Cset).IsExtQueryBounded
        (max (multiHComSimOfBCBitOTExtBudget n) 4480) := by
      refine (isExtQueryBounded_hetMultiHybridSim
        (qS := max (multiHComSimOfBCBitOTExtBudget n) 4480)
        (Fin.cases ?_ (Fin.cases ?_ fun e => ?_))).mono
        (max_le le_rfl (le_trans (by decide : 1 ≤ 4480) (le_max_right _ _)))
      · exact (Machine.isExtQueryBounded_id _).mono
          (le_trans (by decide : 1 ≤ 4480) (le_max_right _ _))
      · exact (multiHComWordSimOfBCBitOT_isExtQueryBounded n _ κ Cset).mono (le_max_left _ _)
      · exact (isExtQueryBounded_embedDummySim (pair0 e) (pair1 e) (pair0_ne_pair1 e)
          (hComMulWordSimOfBitOT_isExtQueryBounded (authGMWPairCap gmwCap) κ _)).mono
          (le_max_right _ _)
    have hauth : (authGMWWordSimOfBCBitOT n gmwCap κ Cset).IsExtQueryBounded
        (authGMWSimWordOfBCExtBudget n * max (multiHComSimOfBCBitOTExtBudget n) 4480) :=
      (htail.comp (authGMWSimWordOfBC_isExtQueryBounded n gmwCap κ Cset)).mono
        (Nat.mul_comm _ _).le
    have hpos : 1 ≤ authGMWSimWordOfBCExtBudget n * max (multiHComSimOfBCBitOTExtBudget n) 4480 :=
      Nat.mul_pos (by
        dsimp only [authGMWSimWordOfBCExtBudget]
        split_ifs
        · decide
        · exact Nat.mul_pos (by omega) (by omega))
        (le_trans (by decide : 1 ≤ 4480) (le_max_right _ _))
    have hmal : (maliciousGMWCircuitFamilySimOfBCBitOT n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C) κ Cset).IsExtQueryBounded
        (randSFESimOfBCBitOTExtBudget n) := by
      refine ((isExtQueryBounded_hybridSim hauth).comp
        (maliciousGMWCircuitFamilySim_isExtQueryBounded n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C) κ Cset)).mono ?_
      rw [max_eq_left hpos, Nat.mul_comm]
      exact le_rfl
    have hpos' : 1 ≤ randSFESimOfBCBitOTExtBudget n :=
      Nat.mul_pos (by omega) hpos
    refine ((isExtQueryBounded_hybridSim hmal).comp
      (randSFEHonestSim_isExtQueryBounded n wIn wRand κ Cset)).mono ?_
    rw [max_eq_left hpos', Nat.mul_one]

end LeafBudgets

end Cslib.Crypto.Protocols.UC
