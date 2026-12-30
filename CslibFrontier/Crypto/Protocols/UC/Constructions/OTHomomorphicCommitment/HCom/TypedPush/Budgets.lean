/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.BitOTWordRealize
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# External-Query Budgets and Tightness for Typed-Push `HCom` Simulators

Original library infrastructure (independent formulation; no cited quantitative theorem, zero
computational hardness assumptions) establishing exact per-activation external-query budgets
(`Machine.IsExtQueryBounded`) over arbitrary simulator states for both the word-state
fixed-length-OT-hybrid simulator `hComSim0Word cap` and the bit-OT-composed simulator
`hComBitOTSimWord cap`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.hComSimExtQueries`: exact worst-case external
  ideal-network queries per activation of `hComSim0Word cap κ C` and `hComBitOTSimWord cap κ C`:
  `0` for `{0, 1}`, `1` for `{1}` and `∅`, and `2` for `{0}` (independent of `cap` and `κ`).

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.hComBitOTSimWord_handle_outer_eq`: outer-network query
  delegation from `hComBitOTSimWord cap κ C` at empty subroutine table `[]` to `hComSim0Word`
  (shared by `Budgets.lean` and `Sharpness.lean`).
* `Cslib.Crypto.Protocols.UC.TypedPush.hComSim0Word_isExtQueryBounded_iff`: exact
  `Machine.IsExtQueryBounded` characterization for `hComSim0Word cap κ C` across all `cap`, `κ`,
  and static corruption sets `C`.
* `Cslib.Crypto.Protocols.UC.TypedPush.hComBitOTSimWord_isExtQueryBounded_iff`: exact
  `Machine.IsExtQueryBounded` characterization for `hComBitOTSimWord cap κ C` across all `cap`,
  `κ`, and `C`.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_isExtQueryBounded_hComSim0Word_sub_one`,
  `Cslib.Crypto.Protocols.UC.TypedPush.not_isExtQueryBounded_hComBitOTSimWord_sub_one`: sharp
  pre-state tightness refutations showing `hComSimExtQueries C - 1` fails whenever
  `C ≠ Finset.univ`.

## Scope and model boundary

All bounds quantify over every simulator pre-state (`Machine.IsExtQueryBounded`), including states
not necessarily reachable in a single activation from `{}`. In particular, the `2`-query witness
for `C = {0}` uses `recvOpen [] false (List.replicate (4 * κ) false)` from a pre-state with
`setupPassed = true`, and the `1`-query witnesses for `C ∈ {∅, {1}}` use `sendCommit 0` from a
pre-state with `committerSetup = true`; both hold for every `cap : ℕ → ℕ` (including `cap κ = 0`)
and every `κ : ℕ`. For `C = {0, 1}`, `hComSimExtQueries {0, 1} = 0` cannot be lowered further.
No equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto.Protocols.UC HCom Cslib.Probability

/-- Exact worst-case number of external ideal-network queries emitted in a single activation of
`hComSim0Word cap κ C` (and `hComBitOTSimWord cap κ C`) at static corruption set `C`:
`0` for `{0, 1}`, `1` for `{1}` and `∅`, and `2` for `{0}` (independent of `cap` and `κ`). -/
@[expose] def hComSimExtQueries (C : Finset (Fin 2)) : ℕ :=
  if (1 : Fin 2) ∈ C then (if (0 : Fin 2) ∈ C then 0 else 1)
  else if (0 : Fin 2) ∈ C then 2 else 1

private abbrev hComExtCost : ℕ ⊕ RoutedNetQ 2 HComInput HComBackdoor → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

private theorem extQB_qIdeal {q : RoutedNetQ 2 HComInput HComBackdoor} :
    OracleComp.IsCostBounded hComExtCost (qIdeal q) 1 :=
  OracleComp.IsCostBounded.query (cost := hComExtCost) (.inr q)

private theorem extQB_qIdeal_bind {α : Type} {q : RoutedNetQ 2 HComInput HComBackdoor}
    {k : RoutedNetR HComOutput (Option HComOutput) → ProbOracleComp HComIdealNetSpec α}
    {n : ℕ} (hk : ∀ r, OracleComp.IsCostBounded hComExtCost (k r) n) :
    OracleComp.IsCostBounded hComExtCost (qIdeal q >>= k) (n + 1) :=
  (extQB_qIdeal.bind hk).mono (Nat.add_comm 1 n).le

private theorem extQB_ite {α : Type} {P : Prop} [Decidable P]
    {a b : ProbOracleComp HComIdealNetSpec α} {n : ℕ}
    (ha : P → OracleComp.IsCostBounded hComExtCost a n)
    (hb : ¬P → OracleComp.IsCostBounded hComExtCost b n) :
    OracleComp.IsCostBounded hComExtCost (if P then a else b) n :=
  iteInduction (motive := (OracleComp.IsCostBounded hComExtCost · n)) ha hb

private theorem extQB_settleOpen (κ : ℕ) (ids : List ℕ) (y : Bool) (tag delta : List Bool)
    (s : HComSimWordState) {n : ℕ} (hn : 2 ≤ n) :
    OracleComp.IsCostBounded hComExtCost (s.settleOpen κ ids y tag delta) n := by
  dsimp only [HComSimWordState.settleOpen]
  refine extQB_ite (fun _ => ?_) (fun _ => ?_)
  · exact (extQB_qIdeal_bind fun _ => extQB_qIdeal_bind fun _ => .pure _ 0).mono hn
  · exact (extQB_qIdeal_bind fun _ => .pure _ 0).mono (by omega)

private theorem extQB_netOpt (q : RoutedNetQ 2 HComInput HComBackdoor) {C : Finset (Fin 2)}
    (h : 1 ≤ hComSimExtQueries C)
    {k : RoutedNetR HComOutput (Option HComOutput) →
      ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState)}
    (hk : ∀ r, OracleComp.IsCostBounded hComExtCost (k r) 0) :
    OracleComp.IsCostBounded hComExtCost (qIdeal q >>= k) (hComSimExtQueries C) :=
  (extQB_qIdeal.mono h).bind_zero_right hk

private theorem extQB_netSendCommit (C : Finset (Fin 2)) (id : ℕ) (s : HComSimWordState)
    (hC0 : (0 : Fin 2) ∉ C → 1 ≤ hComSimExtQueries C) :
    OracleComp.IsCostBounded hComExtCost (s.netSendCommit C id) (hComSimExtQueries C) := by
  dsimp only [HComSimWordState.netSendCommit]
  refine extQB_ite (fun _ => .pure _ _) fun h0 => ?_
  cases s.sentD.lookup id
  · exact extQB_ite (fun _ => .pure _ _) fun _ => extQB_netOpt _ (hC0 h0) fun r => by
      rcases r with _ | (_ | (_ | _ | _)) <;>
        first | exact .pure _ 0
              | exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
  · exact .pure _ _

private theorem extQB_netSendOpen (c κ : ℕ) (C : Finset (Fin 2)) (ids : List ℕ)
    (s : HComSimWordState) (hC0 : (0 : Fin 2) ∉ C → 1 ≤ hComSimExtQueries C) :
    OracleComp.IsCostBounded hComExtCost (s.netSendOpen c κ C ids) (hComSimExtQueries C) := by
  dsimp only [HComSimWordState.netSendOpen]
  refine extQB_ite (fun _ => .pure _ _) fun h0 => ?_
  cases s.sentOpen.lookup ids
  · exact extQB_ite (fun _ => .pure _ _) fun _ => extQB_netOpt _ (hC0 h0) fun r => by
      rcases r with _ | (_ | (_ | _ | _)) <;>
        first | exact .pure _ 0
              | exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
  · exact .pure _ _

private theorem extQB_netHandle_le (c κ : ℕ) (C : Finset (Fin 2)) (nq : HComNetQ)
    (s : HComSimWordState) :
    OracleComp.IsCostBounded hComExtCost (s.netHandle c κ C nq) (hComSimExtQueries C) := by
  have hC0 : (0 : Fin 2) ∉ C → 1 ≤ hComSimExtQueries C := fun h0 => by
    dsimp only [hComSimExtQueries]
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp [h1, h0]
  have hC1 : (1 : Fin 2) ∉ C → 1 ≤ hComSimExtQueries C := fun h1 => by
    dsimp only [hComSimExtQueries]
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp [h1, h0]
  have hC01 : (0 : Fin 2) ∈ C → (1 : Fin 2) ∉ C → 2 ≤ hComSimExtQueries C := fun h0 h1 => by
    simp [hComSimExtQueries, h0, h1]
  have hqPure {α : Type} (q : RoutedNetQ 2 HComInput HComBackdoor) (f : _ → α)
      (h : 1 ≤ hComSimExtQueries C) :
      OracleComp.IsCostBounded hComExtCost (qIdeal q >>= fun r => pure (f r))
        (hComSimExtQueries C) :=
    (extQB_qIdeal_bind fun _ => .pure _ 0).mono h
  cases nq with
  | startCommitterSetup | startVerifierSetup => exact .pure _ _
  | sendSetupChallenge =>
    dsimp only [HComSimWordState.netHandle, HComSimWordState.netSendSetupChallenge]
    refine extQB_ite (fun _ => .pure _ _) fun h1 => ?_
    cases s.chalEs
    · refine extQB_ite (fun _ => .pure _ _) fun _ => ?_
      cases pollFixedLenSubState (s.sub.toSub (c + κ)) (4 * κ) with
      | aborted => exact hqPure _ _ (hC1 h1)
      | pending => exact .pure _ _
      | ready _ => exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ _
    · exact .pure _ _
  | sendSetupResponse _ =>
    dsimp only [HComSimWordState.netHandle, HComSimWordState.netSendSetupResponse]
    refine extQB_ite (fun _ => .pure _ _) fun _ => ?_
    cases s.setupResp
    · exact extQB_ite (fun _ => ProbOracleComp.isCostBounded_sample_bind fun _ =>
        ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ _) fun _ => .pure _ _
    · exact .pure _ _
  | verifySetup _ =>
    dsimp only [HComSimWordState.netHandle, HComSimWordState.netVerifySetup]
    refine extQB_ite (fun _ => .pure _ _) fun h1 => ?_
    have h1' : (1 : Fin 2) ∉ C := fun hm => h1 (by simp [hm])
    cases s.chalEs
    · exact .pure _ _
    · exact extQB_ite (fun _ => ProbOracleComp.isCostBounded_sample_bind fun _ =>
        extQB_ite (fun _ => .pure _ _) fun _ => hqPure _ _ (hC1 h1')) fun _ =>
        extQB_ite (fun _ => .pure _ _) fun _ => .pure _ _
  | sendCommit id => exact extQB_netSendCommit C id s hC0
  | recvCommit _ _ =>
    dsimp only [HComSimWordState.netHandle, HComSimWordState.netRecvCommit]
    refine extQB_ite (fun _ => .pure _ _) fun h1 => ?_
    have h1' : (1 : Fin 2) ∉ C := fun hm => h1 (by simp [hm])
    exact extQB_ite (fun h0 => (extQB_qIdeal_bind fun _ => extQB_qIdeal_bind fun _ =>
        .pure _ 0).mono (hC01 h0 h1'))
      fun _ => extQB_ite (fun _ => hqPure _ _ (hC1 h1')) fun _ => .pure _ _
  | sendOpen ids => exact extQB_netSendOpen c κ C ids s hC0
  | recvOpen ids y tag =>
    dsimp only [HComSimWordState.netHandle, HComSimWordState.netRecvOpen]
    refine extQB_ite (fun _ => .pure _ _) fun h1 => ?_
    have h1' : (1 : Fin 2) ∉ C := fun hm => h1 (by simp [hm])
    exact extQB_ite (fun h0 => extQB_ite (fun _ => extQB_settleOpen κ ids y tag _ _ (hC01 h0 h1'))
        fun _ => ProbOracleComp.isCostBounded_sample_bind fun _ =>
          extQB_settleOpen κ ids y tag _ _ (hC01 h0 h1'))
      fun _ => extQB_ite (fun _ => hqPure _ _ (hC1 h1')) fun _ => .pure _ _

private theorem hComSim0Word_handle_extQB_zero_inl (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (pq : Fin 2 × HComInput) (s : HComSimWordState) :
    ProbOracleComp.IsQueryBounded (((hComSim0Word cap κ C).handle (.inl pq)).run s) 0 :=
  .pure _ 0

private theorem hComSim0Word_handle_extQB_zero_sub (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sid : ℕ) (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) (s : HComSimWordState) :
    ProbOracleComp.IsQueryBounded (((hComSim0Word cap κ C).handle (.inr (.sub sid rq))).run s)
      0 := by
  dsimp only [hComSim0Word, StateT.run]
  split_ifs
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.isCostBounded_sample _ _)
  · exact .pure _ 0

private theorem hComSim0Word_extQB_le (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (hComSim0Word cap κ C).IsExtQueryBounded (hComSimExtQueries C) := fun q s => by
  rcases q with pq | (nq | ⟨sid, rq⟩)
  · exact (hComSim0Word_handle_extQB_zero_inl cap κ C pq s).mono (Nat.zero_le _)
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (extQB_netHandle_le (cap κ) κ C nq s)
  · exact (hComSim0Word_handle_extQB_zero_sub cap κ C sid rq s).mono (Nat.zero_le _)

private theorem isCostBounded_liftDynSubNet_extZero {α : Type}
    (cost : RoutedNetQ 2 HComInput HComCompNetQ → ℕ) (sid : ℕ)
    (hsub : ∀ rq, cost (.inr (.sub sid rq)) = 0)
    (prog : ProbOracleComp StringOT.IdealNetSpec α) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (liftDynSubNet (In := HComInput) (Out := HComOutput) (NetQ := HComNetQ) (NetR := HComNetR)
        sid prog) 0 :=
  (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun _ => rfl) prog).interpret
    (cost' := Sum.elim (fun _ => 0) cost) fun
      | .inl m => OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) cost) (.inl m)
      | .inr rq => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) cost)
            (.inr (.inr (.sub sid rq)))).mono (hsub rq).le)

private theorem hComBitOTSimWord_extQB_le (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (hComBitOTSimWord cap κ C).IsExtQueryBounded (hComSimExtQueries C) := by
  let cost : RoutedNetQ 2 HComInput HComCompNetQ → ℕ
    | .inr (.outer _) => hComSimExtQueries C
    | _ => 0
  have hsim0 (q : RoutedNetQ 2 HComInput HComCompNetQ) (s : HComSimWordState) :
      OracleComp.IsCostBounded hComExtCost (((hComSim0Word cap κ C).handle q).run s) (cost q) :=
    match q with
    | .inl pq => hComSim0Word_handle_extQB_zero_inl cap κ C pq s
    | .inr (.outer nq) => (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (extQB_netHandle_le (cap κ) κ C nq s)
    | .inr (.sub sid rq) => hComSim0Word_handle_extQB_zero_sub cap κ C sid rq s
  rintro q ⟨tbl, sH⟩
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsCostBounded.run_interpret hsim0 ?_ sH)
  rcases q with pq | (nq | ⟨sid, sq⟩)
  · dsimp only [dynHybridSimWord, dynHybridSimWordMachine, StateT.run_lift]
    exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) cost)
        (.inr (.inl pq)))).bind_pure.mono (Nat.zero_le _)
  · dsimp only [dynHybridSimWord, dynHybridSimWordMachine, StateT.run_lift]
    exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) cost)
        (.inr (.inr (.outer nq))))).bind_pure
  · refine (?_ : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) _ 0).mono (Nat.zero_le _)
    dsimp only [dynHybridSimWord, dynHybridSimWordMachine, stringOTSimWord, StateT.run]
    split
    · exact (OracleComp.IsCostBounded.pure _ 0).bind_zero_left fun _ =>
        isCostBounded_liftDynSubNet_extZero cost sid (fun _ => rfl) _
    · exact (ProbOracleComp.isCostBounded_sample _ _).bind_zero_left fun _ =>
        isCostBounded_liftDynSubNet_extZero cost sid (fun _ => rfl) _

private theorem checkOpenMsg_empty_zero_tag (κ : ℕ) (delta : List Bool) (qs : List (List Bool)) :
    checkOpenMsg κ delta qs (fun _ => none) [] false (List.replicate (4 * κ) false) = true := by
  rw [checkOpenMsg_eq_true_iff]
  refine ⟨List.length_replicate, by simp, fun j => ?_⟩
  simp [xorList, xorBits]

private theorem hComSimExtQueries_le_of_netHandle (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {q : ℕ}
    (h : ∀ (nq : HComNetQ) (s : HComSimWordState),
      ProbOracleComp.IsQueryBounded (s.netHandle (cap κ) κ C nq) q) :
    hComSimExtQueries C ≤ q := by
  dsimp only [hComSimExtQueries]
  by_cases h1 : (1 : Fin 2) ∈ C <;> by_cases h0 : (0 : Fin 2) ∈ C <;>
    simp only [h1, h0, ↓reduceIte]
  · exact Nat.zero_le q
  · have hs := h (.sendCommit 0) { committerSetup := true }
    simp only [HComSimWordState.netHandle, HComSimWordState.netSendCommit, h0, ↓reduceIte,
      Bool.false_eq_true, List.lookup_nil, Bool.not_true] at hs
    exact (OracleComp.IsCostBounded.liftBind_iff.mp hs).1
  · have hs := h (.recvOpen [] false (List.replicate (4 * κ) false)) { setupPassed := true }
    let delta0 := (List.range (4 * κ)).map fun j => ([] : List Bool).getD j false
    have hchk := checkOpenMsg_empty_zero_tag κ delta0 (SimOTTables.selectAll (4 * κ) {} delta0)
    have hdot : dotMain (cap κ) (linVecWord (cap κ) []) [] = false := by
      unfold dotMain dotProduct
      have : (∑ i : Fin (cap κ),
          BitString.ofList (cap κ) (linVecWord (cap κ) []) i *
            BitString.ofList (cap κ) [] i) = 0 :=
        Finset.sum_eq_zero fun _ _ => by
          simp only [BitString.ofList, List.getD_nil, Bool.mul_eq_and, Bool.and_false]
          rfl
      exact this
    simp only [HComSimWordState.netHandle, HComSimWordState.netRecvOpen,
      HComSimWordState.settleOpen, h1, h0, ↓reduceIte, Bool.or_false,
      Bool.not_true, List.lookup_nil, List.all_nil, Option.isSome_none, Option.getD_none,
      xorBits, hdot, qIdeal, queryNet] at hs
    change ProbOracleComp.IsQueryBounded (if checkOpenMsg κ delta0
      (SimOTTables.selectAll (4 * κ) {} delta0) (fun _ => none) [] false
        (List.replicate (4 * κ) false) = true then _ else _) q at hs
    simp only [hchk, ↓reduceIte] at hs
    have ⟨h1', hk1⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hs
    have ⟨h2', _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (hk1 (.inl none))
    simp only [Sum.elim_inr] at h1' h2'
    omega
  · have hs := h (.sendCommit 0) { committerSetup := true }
    simp only [HComSimWordState.netHandle, HComSimWordState.netSendCommit, h0, ↓reduceIte,
      Bool.false_eq_true, List.lookup_nil, Bool.not_true] at hs
    exact (OracleComp.IsCostBounded.liftBind_iff.mp hs).1

/-- On an outer network query from an empty subroutine table `[]`, `hComBitOTSimWord cap κ C`
delegates directly to `hComSim0Word cap κ C` and wraps the reply with `outerReply`. -/
theorem hComBitOTSimWord_handle_outer_eq (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (nq : HComNetQ) (s : HComSimWordState) :
    ((hComBitOTSimWord cap κ C).handle (.inr (.outer nq))).run ([], s) =
      (fun p => (outerReply p.1, ([], p.2))) <$>
        ((hComSim0Word cap κ C).handle (.inr (.outer nq))).run s := by
  let M := hComSim0Word cap κ C
  let s' : M.State := s
  let prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
      (RoutedNetR HComOutput HComBitOTCompNetR ×
        List (ℕ × (stringOTSimWord (hComOTLen cap) κ C).State)) :=
    (outerReply <$> ProbOracleComp.query (.inr (.outer nq))) >>= fun a => pure (a, [])
  change Equiv.prodAssoc _ _ _ <$> M.runFrom prog s' = _
  dsimp only [prog]
  rw [bind_map_left, Machine.runFrom_bind, Machine.runFrom_query]
  simp only [Machine.runFrom_pure, Functor.map_map, bind_pure_comp,
    Equiv.prodAssoc_apply]
  rfl

private theorem hComSimExtQueries_le_of_bitOT (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {q : ℕ} (h : (hComBitOTSimWord cap κ C).IsExtQueryBounded q) :
    hComSimExtQueries C ≤ q :=
  hComSimExtQueries_le_of_netHandle cap κ C fun nq s => by
    have hq := h (.inr (.outer nq)) ([], s)
    rw [hComBitOTSimWord_handle_outer_eq] at hq
    have hq' := (OracleComp.isCostBounded_map_iff _ _ _).mp hq
    dsimp only [hComSim0Word] at hq'
    exact (OracleComp.isCostBounded_map_iff _ _ _).mp hq'

/-- Exact characterization of the per-activation external-query budget of `hComSim0Word cap κ C`
over all simulator pre-states, for every `cap : ℕ → ℕ`, `κ : ℕ`, and `C : Finset (Fin 2)`. -/
theorem hComSim0Word_isExtQueryBounded_iff (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : ℕ) :
    (hComSim0Word cap κ C).IsExtQueryBounded q ↔ hComSimExtQueries C ≤ q :=
  ⟨fun h => hComSimExtQueries_le_of_netHandle cap κ C fun nq s =>
      (OracleComp.isCostBounded_map_iff _ _ _).mp (h (.inr (.outer nq)) s),
    fun hq => (hComSim0Word_extQB_le cap κ C).mono hq⟩

/-- Exact characterization of the per-activation external-query budget of
`hComBitOTSimWord cap κ C` over all simulator pre-states, for every `cap : ℕ → ℕ`, `κ : ℕ`, and
`C : Finset (Fin 2)`. -/
theorem hComBitOTSimWord_isExtQueryBounded_iff (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : ℕ) :
    (hComBitOTSimWord cap κ C).IsExtQueryBounded q ↔ hComSimExtQueries C ≤ q :=
  ⟨hComSimExtQueries_le_of_bitOT cap κ C, fun hq => (hComBitOTSimWord_extQB_le cap κ C).mono hq⟩

private theorem hComSimExtQueries_pos {C : Finset (Fin 2)} (hC : C ≠ Finset.univ) :
    0 < hComSimExtQueries C := by
  dsimp only [hComSimExtQueries]
  by_cases h1 : (1 : Fin 2) ∈ C <;> by_cases h0 : (0 : Fin 2) ∈ C
  · exact absurd (Finset.eq_univ_iff_forall.mpr fun i => by fin_cases i <;> assumption) hC
  · simp [h1, h0]
  · simp [h1, h0]
  · simp [h1, h0]

/-- Pre-state tightness refutation for `hComSim0Word cap κ C`: whenever `C ≠ Finset.univ` (so
`hComSimExtQueries C ≥ 1`), the external-query bound cannot be lowered by `1`. -/
theorem not_isExtQueryBounded_hComSim0Word_sub_one (cap : ℕ → ℕ) (κ : ℕ)
    {C : Finset (Fin 2)} (hC : C ≠ Finset.univ) :
    ¬ (hComSim0Word cap κ C).IsExtQueryBounded (hComSimExtQueries C - 1) := fun h => by
  have hle := (hComSim0Word_isExtQueryBounded_iff cap κ C _).mp h
  have hpos := hComSimExtQueries_pos hC
  omega

/-- Pre-state tightness refutation for `hComBitOTSimWord cap κ C`: whenever `C ≠ Finset.univ` (so
`hComSimExtQueries C ≥ 1`), the external-query bound cannot be lowered by `1`. -/
theorem not_isExtQueryBounded_hComBitOTSimWord_sub_one (cap : ℕ → ℕ) (κ : ℕ)
    {C : Finset (Fin 2)} (hC : C ≠ Finset.univ) :
    ¬ (hComBitOTSimWord cap κ C).IsExtQueryBounded (hComSimExtQueries C - 1) := fun h => by
  have hle := (hComBitOTSimWord_isExtQueryBounded_iff cap κ C _).mp h
  have hpos := hComSimExtQueries_pos hC
  omega

end Cslib.Crypto.Protocols.UC.TypedPush

end
