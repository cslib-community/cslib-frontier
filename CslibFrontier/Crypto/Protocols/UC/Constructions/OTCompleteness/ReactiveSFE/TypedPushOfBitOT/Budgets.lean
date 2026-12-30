/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.OfBitOT
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import Batteries.Data.Vector.Lemmas
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.QueryBounds
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Exact External-Query Budgets for `reactiveSFESimOfBitOT`

Unconditional `↔` worst-case per-activation external-query budgets (over all simulator pre-states)
for `reactiveSFESimOfBitOT` and its intermediate `fAuthGMWWord`-hybrid simulator
`hybridSim (authGMWWordSimOfBitOT n (reactiveSFECap n cfg C))`, plus subroutine-query collapse,
outer-query forwarding, and per-constructor lower-bound witnesses, supporting
`ReactiveSFE.TypedPushOfBitOT`.

## Model and scope

Original library infrastructure for the fixed-`n`, single-session,
static-corruption, pull-based simulator `reactiveSFESimOfBitOT` (all `n : ℕ` including `0`,
arbitrary `ReactiveSFEParams` and possibly non-uniform `ReactiveSFECircuitFamily`, zero hardness
assumptions; not ITM UC [Canetti2020]).

* **Subroutine-query collapse:** `authGMWSimWord` answers `.sub j sq` from private coins and local
  state, and `hetMultiHybridSim` / `singleSlotSim` keep `.sub` inside `.sub`, giving `0` external
  queries on nested commitment, multiplication, and bit-OT calls without unfolding
  `multiHComSimWord` or lower simulators.
* **Exact budgets:** `reactiveSFESimOfBitOTExtBound R wOut Cset` is `0` for `Cset = Finset.univ` or
  `(R = 0 ∧ Cset = ∅)`, `1` for `R = 0` and nonempty proper `Cset` (`.abort` does not poll), `2` for
  `R > 0 ∧ Cset = ∅` (`n ≥ 1`, `.finalizeOpen`), `3` for `R > 0`, `Cset.card = 1`,
  `Cset ≠ Finset.univ`, `wOut > 0` (`.sendOpen`), and `Cset.card + 1` otherwise (`.finalizeWire` on
  a zero barrier). `reactiveSFEOfBitOTMidSimExtBound R Cset` is `1` if
  `Cset = Finset.univ ∨ Cset = ∅ ∨ R = 0`, else `Cset.card + 2` (neither dominates the other). Both
  are independent of `κ`, `wState`, `wIn`, and the circuit.
* **Pre-state sharpness:** `Machine.IsExtQueryBounded` ranges over all pre-states and replies. The
  `.finalizeOpen`, `.sendOpen`, and `.finalizeWire` witnesses use explicit (not necessarily
  `init`-reachable) pre-states; `.abort` at `R = 0` holds from every pre-state, including `init`.
* **No `Machine.IsBounded`:** omitted for `reactiveSFESimOfBitOT` (`multiHComSimWord` is not
  `@[expose]` and exports no public `IsBounded`/`PolyBounded` lemma) and for
  `reactiveSFEProtocolOfBitOT` (`multiHComHybridWord`, `hComMulHybridWord`, `comAndHybridWord`
  export none; `fReactiveSFE` already has `fReactiveSFE_polyBounded` at `0`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.reactiveSFESimOfBitOTExtBound`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEOfBitOTMidSimExtBound`: exact worst-case per-activation
  external-query budgets of `reactiveSFESimOfBitOT` and its intermediate `hybridSim`.
* `Cslib.Crypto.Protocols.UC.reactiveSFEOfBitOTOuterQ`: embedding of `AuthGMWNetQ n` into the routed
  real-network port of `reactiveSFEProtocolOfBitOT`.

## Main results

* `Cslib.Crypto.Protocols.UC.isQueryBounded_reactiveSFESimOfBitOT_sub_zero`,
  `Cslib.Crypto.Protocols.UC.reactiveSFESimOfBitOT_handle_outer`: subroutine-query collapse and
  outer-query forwarding reduction.
* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_reactiveSFEOfBitOT_midSim_iff`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_reactiveSFESimOfBitOT_iff`: exact `↔` budget
  characterizations.
* `Cslib.Crypto.Protocols.UC.exists_reactiveSFESimOfBitOT_finalizeOpen_gt_one`,
  `Cslib.Crypto.Protocols.UC.exists_reactiveSFESimOfBitOT_sendOpen_gt_two`,
  `Cslib.Crypto.Protocols.UC.exists_reactiveSFESimOfBitOT_finalizeWire_gt_card`: explicit pre-state
  lower-bound witnesses for the three `maxRounds > 0` branches.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability AuthGMWSimWordState
open AuthGMWSim (IdealNetSpec pivot? isPivot forCorrupt)
open AuthGMWWordState (allSyncVerified wireOpAsInput wireOpAsAnd allOpenStarted)
open List (getD_eq_getElem?_getD)

/-! ### Budget formulas and outer-query embedding -/

/-- Exact worst-case per-activation external-query budget of `reactiveSFESimOfBitOT` over arbitrary
simulator pre-states at round count `maxRounds`, per-party output width `wOut`, and static
corruption set `Cset`. Independent of `κ`, `wState`, `wIn`, and the transition circuit. -/
@[expose] def reactiveSFESimOfBitOTExtBound {n : ℕ} (maxRounds wOut : ℕ)
    (Cset : Finset (Fin n)) : ℕ :=
  if Cset = Finset.univ then 0
  else if maxRounds = 0 then if Cset = ∅ then 0 else 1
  else if Cset = ∅ then 2
  else if Cset.card = 1 ∧ 0 < wOut then 3 else Cset.card + 1

/-- Exact worst-case per-activation external-query budget of the intermediate simulator
`hybridSim (authGMWWordSimOfBitOT n (reactiveSFECap n cfg C))` over arbitrary simulator pre-states
at round count `maxRounds` and static corruption set `Cset`. -/
@[expose] def reactiveSFEOfBitOTMidSimExtBound {n : ℕ} (maxRounds : ℕ)
    (Cset : Finset (Fin n)) : ℕ :=
  if Cset = Finset.univ ∨ Cset = ∅ ∨ maxRounds = 0 then 1 else Cset.card + 2

/-- Embed an outer `AuthGMWNetQ n` scheduling query into the routed real-network port of
`reactiveSFEProtocolOfBitOT`. -/
@[expose] def reactiveSFEOfBitOTOuterQ {n : ℕ} (nq : AuthGMWNetQ n) :
    RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfBitOTRealQ n) :=
  .inr (.inr (.inr (.outer nq)))

/-! ### Weighted external-query cost bounds and subroutine-query collapse -/

private abbrev extCost {ι : Type} (c : ι → ℕ) : ℕ ⊕ ι → ℕ := Sum.elim (fun _ => 0) c
private abbrev liftR {n : ℕ} {α : Type} (p : ProbOracleComp (IdealNetSpec n) α) :=
  liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
    (NetQ := Unit) (NetR := Unit) p
private noncomputable abbrev runR {n : ℕ} {α : Type} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n))
    (p : ProbOracleComp (IdealNetSpec n) α) (s : DenseAuthState n) :
    ProbOracleComp (netSpec (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)) (α × DenseAuthState n) :=
  (reactiveSFESim n cfg C κ Cset).runFrom (liftR p) s

private def reactiveWeights {n : ℕ} (maxRounds wOut : ℕ) (Cset : Finset (Fin n)) :
    QueryWeights where
  coin := 0
  vote := 0
  partyQueryOpen := if Cset = Finset.univ ∨ maxRounds = 0 ∨ wOut = 0 then 0 else 1
  backQuery := if Cset = Finset.univ ∨ maxRounds = 0 then 0 else 1
  deliverWire := if Cset = Finset.univ ∨ maxRounds = 0 then 0 else Cset.card + 1
  deliverOpen := if Cset = Finset.univ ∨ maxRounds = 0 then 0 else 2
  abort := if Cset = Finset.univ ∨ Cset = ∅ then 0 else 1

private def unitWeights : QueryWeights where
  coin := 0
  vote := 1
  partyQueryOpen := 1
  backQuery := 1
  deliverWire := 1
  deliverOpen := 1
  abort := 1

private def reactiveRealCost {n : ℕ} (maxRounds wOut : ℕ) (Cset : Finset (Fin n)) :
    ReactiveSFERealQ n → ℕ
  | .inr (.inr q) => (reactiveWeights maxRounds wOut Cset).ideal q
  | _ => 0

private def hetOuterCost {n : ℕ} {SubQ : Fin (pairCount n + 1) → Type} (B : ℕ) :
    RoutedNetQ n (AuthGMWInput n) (HetMultiNetQ (pairCount n + 1) (AuthGMWNetQ n) SubQ) → ℕ
  | .inr (.outer _) => B
  | _ => 0

private abbrev AuthGMWSubRQ (n : ℕ) (NQ : Fin (pairCount n + 1) → Type)
    (i : Fin (pairCount n + 1)) : Type := RoutedNetQ n (AuthGMWSubIn n i) (NQ i)
private abbrev AuthGMWSubSim (n : ℕ) (NQ₁ NR₁ NQ₂ NR₂ : Fin (pairCount n + 1) → Type) :=
  (j : Fin (pairCount n + 1)) →
    Adversary n (AuthGMWSubRQ n NQ₁ j) (RoutedNetR (AuthGMWSubOut n j) (NR₁ j))
      (AuthGMWSubRQ n NQ₂ j) (RoutedNetR (AuthGMWSubOut n j) (NR₂ j))

private theorem foldl_and_eq_true {α : Type} (P : α → Bool) (l : List α) :
    l.foldl (fun ok x => ok && P x) true = true ↔ ∀ x ∈ l, P x = true := by
  let rec hf : ∀ xs : List α, xs.foldl (fun ok x => ok && P x) false = false
    | [] => rfl
    | _ :: xs => hf xs
  induction l with
  | nil => simp
  | cons a _ ih => cases ha : P a <;> simp [List.foldl_cons, ha, hf, ih]

private theorem isCostBounded_hetSub_map {n : ℕ} {NQ : Fin (pairCount n + 1) → Type}
    {R α : Type} (B : ℕ) (j : Fin (pairCount n + 1)) (q : AuthGMWSubRQ n NQ j) (f : R → α) :
    OracleComp.IsCostBounded (extCost (hetOuterCost (SubQ := AuthGMWSubRQ n NQ) B))
      (f <$> ProbOracleComp.query (spec := netSpec _ R) (Sum.inr (.sub j q))) 0 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.isCostBounded_query (hetOuterCost (SubQ := AuthGMWSubRQ n NQ) B)
      (Sum.inr (.sub j q)))

private theorem isCostBounded_hetMulti_outer {n : ℕ}
    {NQ₁ NR₁ NQ₂ NR₂ : Fin (pairCount n + 1) → Type} (S : AuthGMWSubSim n NQ₁ NR₁ NQ₂ NR₂)
    (κ : ℕ) (Cset : Finset (Fin n)) (B : ℕ) :
    ∀ q s, OracleComp.IsCostBounded (extCost (hetOuterCost B))
      (((hetMultiHybridSim (In := AuthGMWInput n) (Out := AuthGMWOutput)
        (NetQ := AuthGMWNetQ n) (NetR := AuthGMWNetR) S κ Cset).handle q).run s)
      (hetOuterCost B q) := by
  rw [hetMultiHybridSim_eq_pkg]
  rintro (p | nq | ⟨j, sq⟩) s
  · exact (OracleComp.isCostBounded_run_lift_map s).mpr
      (ProbOracleComp.isCostBounded_query (hetOuterCost B) (.inl p))
  · exact (OracleComp.isCostBounded_run_lift_map s).mpr
      (ProbOracleComp.isCostBounded_query (hetOuterCost B) (.inr (.outer nq)))
  · exact (OracleComp.IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0)
      (fun _ => rfl) _).interpret fun
      | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
      | .inr q' => isCostBounded_hetSub_map (NQ := NQ₂) B j q' _

private theorem sdiff_nonempty_of_ne_univ {n : ℕ} {Cset : Finset (Fin n)}
    (hneU : Cset ≠ Finset.univ) : (Finset.univ \ Cset).Nonempty :=
  Finset.sdiff_nonempty.mpr fun hs =>
    hneU (Finset.eq_univ_of_forall fun i => hs (Finset.mem_univ i))

private theorem ne_univ_of_notMem {n : ℕ} {Cset : Finset (Fin n)} {i : Fin n} (hi : i ∉ Cset) :
    Cset ≠ Finset.univ := fun h => hi (h ▸ Finset.mem_univ i)

private theorem maxRounds_ne_zero_of_lt_cap {n κ w : ℕ} {cfg : ReactiveSFEParams}
    {C : ReactiveSFECircuitFamily n cfg} (hw : w < reactiveSFECap n cfg C κ) :
    cfg.maxRounds κ ≠ 0 := fun h0 => by simp [reactiveSFECap, h0] at hw

private theorem isCostBounded_authGMWWordSimOfBitOT {n B : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) {cost : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n) → ℕ}
    (hAG : ∀ q s, OracleComp.IsCostBounded (extCost cost)
      (((authGMWSimWord n cap κ Cset).handle q).run s) (hetOuterCost B q))
    (q : AuthGMWOfBitOTRealQ n) (s : (authGMWWordSimOfBitOT n cap κ Cset).State) :
    OracleComp.IsCostBounded (extCost cost)
      (((authGMWWordSimOfBitOT n cap κ Cset).handle q).run s) (hetOuterCost B q) := by
  have h1 : ∀ q' s', OracleComp.IsCostBounded (extCost (hetOuterCost B))
      (((authGMWWordSimOfHCom2 n cap κ Cset).handle q').run s') (hetOuterCost B q') := by
    rintro (p | nq | ⟨j, sq⟩) s'
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.isCostBounded_query (hetOuterCost B) (.inl p))
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.isCostBounded_query (hetOuterCost B) (.inr (.outer nq)))
    · exact Fin.cases (motive := fun j => ∀ sq', OracleComp.IsCostBounded
          (extCost (hetOuterCost B))
          (((authGMWWordSimOfHCom2 n cap κ Cset).handle (.inr (.sub j sq'))).run s') 0)
        (fun _ => (OracleComp.IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0)
            (fun _ => rfl) _).interpret fun
          | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
          | .inr q₀ => isCostBounded_hetSub_map (NQ := AuthGMWSubBackQ n) B 0 q₀ _)
        (fun e qₑ => isCostBounded_hetSub_map (NQ := AuthGMWSubBackQ n) B e.succ qₑ _) j sq
  have h2 (q' : AuthGMWOfHCom2OTRealQ n)
      (s' : (authGMWWordTailSimOfHCom2OT n cap κ Cset).State × _) :=
    isCostBounded_comp_run (M := authGMWWordSimOfHCom2 n cap κ Cset) h1
      (isCostBounded_hetMulti_outer _ κ Cset B q' s'.1) s'.2
  have h3 := fun q' (s' : _ × _) =>
    isCostBounded_comp_run (M := authGMWSimWord n cap κ Cset) hAG (h2 q' s'.1) s'.2
  exact isCostBounded_comp_run (M := authGMWWordSimOfHCom2OT n cap κ Cset) h3
    (isCostBounded_hetMulti_outer _ κ Cset B q s.1) s.2

private theorem isCostBounded_reactiveSFESim {n : ℕ} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n))
    (q : ReactiveSFERealQ n) (s : DenseAuthState n) :
    ProbOracleComp.IsQueryBounded (((reactiveSFESim n cfg C κ Cset).handle q).run s)
      (reactiveRealCost (cfg.maxRounds κ) (cfg.wOut κ) Cset q) := by
  have hpoll (r : ℕ) : ProbOracleComp.IsQueryBounded (reactiveSFEPollSubmitted n r) 1 :=
    (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun rep => by
      rcases rep with _ | (_ | _) <;> exact .pure _ 0
  rcases q with _ | ⟨⟩ | (⟨i, x⟩ | bq) <;> try exact .pure _ 0
  · dsimp only [reactiveSFESim, reactiveSFESimHandle, StateT.run, reactiveRealCost]
    split_ifs with hU hi <;> try exact .pure _ _
    cases x with
    | queryOpen w =>
      refine OracleComp.IsCostBounded.bind_pure ?_
      dsimp only [reactiveSFECorruptOpenReply]
      split_ifs with hw _ hout <;> try exact .pure _ _
      have hR := maxRounds_ne_zero_of_lt_cap
        (decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp hw).left)
      have hO : cfg.wOut κ ≠ 0 := fun h0 => by
        have hm := Nat.mod_lt w (reactiveSFECodeStride_pos n (cfg.wState κ) (cfg.wIn κ) (C κ).code)
        simp only [reactiveSFECodeStride, gmwCodeCap, Circuit.code, List.length_ofFn, h0,
          Nat.mul_zero, Nat.add_zero] at hm hout
        omega
      simp only [QueryWeights.ideal, reactiveWeights, hU, hR, hO, or_self, ↓reduceIte]
      exact (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun rep => by
        rcases rep with (_ | (_ | _)) | _ <;> exact .pure _ 0
    | _ => exact .pure _ 0
  · dsimp only [reactiveSFESim, reactiveSFESimHandle, StateT.run, reactiveRealCost]
    split_ifs with hU <;> try exact .pure _ _
    dsimp only [reactiveSFESimBack]
    cases bq <;> dsimp only [reactiveSFEBackQWire?] <;> split_ifs with hc <;> try exact .pure _ _
    · simp only [QueryWeights.ideal, reactiveWeights, hU, maxRounds_ne_zero_of_lt_cap hc,
        or_self, ↓reduceIte]
      exact (hpoll _).bind_zero_right fun _ => .pure _ 0
    · simp only [QueryWeights.ideal, reactiveWeights, hU, maxRounds_ne_zero_of_lt_cap hc,
        or_self, ↓reduceIte]
      exact (hpoll _).bind_zero_right fun _ => .pure _ 0
    · simp only [QueryWeights.ideal, reactiveWeights, hU, maxRounds_ne_zero_of_lt_cap hc,
        or_self, ↓reduceIte]
      refine ((hpoll _).bind (m := Cset.card) fun _ => .bind_pure ?_).mono (Nat.add_comm 1 _).le
      dsimp only [reactiveSFEDeliverWireSync, reactiveSFEFlushCorrupt]
      split_ifs <;> try exact .pure _ _
      simpa only [Nat.mul_one] using isCostBounded_foldlM_corrupt Cset 1 _
        fun _ _ => (ProbOracleComp.IsQueryBounded.query _).bind_pure
    · simp only [QueryWeights.ideal, reactiveWeights, hU, maxRounds_ne_zero_of_lt_cap hc,
        or_self, ↓reduceIte]
      refine (hpoll _).bind (m := 1) fun _ => .bind_pure ?_
      dsimp only [reactiveSFEDeliverOpenSync]
      split_ifs <;>
        first | exact (ProbOracleComp.IsQueryBounded.query _).bind_pure | exact .pure _ 1
    · simp only [QueryWeights.ideal, reactiveWeights, hU, hc.ne_empty, or_self, ↓reduceIte]
      exact (ProbOracleComp.IsQueryBounded.query _).bind_pure

private theorem isCostBounded_authGMWWordSim_reactive {n : ℕ} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n))
    (q : AuthGMWOfBitOTRealQ n)
    (s : (authGMWWordSimOfBitOT n (reactiveSFECap n cfg C) κ Cset).State) :
    OracleComp.IsCostBounded
      (extCost (reactiveWeights (cfg.maxRounds κ) (cfg.wOut κ) Cset).ideal)
      (((authGMWWordSimOfBitOT n (reactiveSFECap n cfg C) κ Cset).handle q).run s)
      (hetOuterCost (reactiveSFESimOfBitOTExtBound (cfg.maxRounds κ) (cfg.wOut κ) Cset) q) := by
  refine isCostBounded_authGMWWordSimOfBitOT _ κ Cset (fun q' s' => ?_) q s
  refine ((reactiveWeights (cfg.maxRounds κ) (cfg.wOut κ) Cset).isCostBounded_authGMWSimWord
    _ κ Cset q' s').mono ?_
  have hcard : Cset = ∅ ↔ Cset.card = 0 := Finset.card_eq_zero.symm
  rcases q' with _ | nq | ⟨j, _⟩
  · exact le_rfl
  · cases nq <;> dsimp only [QueryWeights.real, reactiveWeights, hetOuterCost,
        reactiveSFESimOfBitOTExtBound] <;>
      simp only [hcard] <;>
      (repeat' split_ifs) <;>
      first | omega | simp_all [Finset.eq_empty_iff_forall_notMem]
  · dsimp only [QueryWeights.real, reactiveWeights, hetOuterCost]
    exact Fin.cases le_rfl (fun _ => le_rfl) j

/-- **Subroutine-query collapse:** every nested commitment, multiplication, or bit-OT subroutine
activation of `reactiveSFESimOfBitOT` emits `0` external queries to `fReactiveSFE`, for every `n`
(including `0`), `cfg`, `C`, `κ`, corruption set `Cset`, and simulator state `s`. -/
theorem isQueryBounded_reactiveSFESimOfBitOT_sub_zero (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n))
    (j : Fin (pairCount n + 1)) (sq : RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWOfBitOTNQ n j))
    (s : (reactiveSFESimOfBitOT n cfg C κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((reactiveSFESimOfBitOT n cfg C κ Cset).handle (.inr (.inr (.inr (.sub j sq))))).run s) 0 :=
  isCostBounded_comp_run (M := reactiveSFESim n cfg C κ Cset)
    (isCostBounded_reactiveSFESim cfg C κ Cset)
    (isCostBounded_liftSubNet_of_cost (fun _ => le_rfl)
      (isCostBounded_authGMWWordSim_reactive cfg C κ Cset (.inr (.sub j sq)) s.1).bind_pure) s.2

/-! ### Outer-query forwarding reduction -/

private theorem hybridSim_authGMW_handle_outer {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (nq : AuthGMWNetQ n)
    (sSlot : (authGMWWordSlotSimOfBitOT n cap κ Cset).State)
    (sTail : (authGMWWordTailSimOfHCom2OT n cap κ Cset).State)
    (sMH : (authGMWWordSimOfHCom2 n cap κ Cset).State) (sAG : AuthGMWSimWordState n) :
    ((hybridSim (In := ReactiveSFEInput) (Out := SFEOutput (List Bool)) (NetQ := Unit)
        (NetR := Unit) (authGMWWordSimOfBitOT n cap) κ Cset).handle
        (reactiveSFEOfBitOTOuterQ nq)).run (sSlot, (sTail, sMH), sAG) =
      (fun res => ((Sum.inr (Sum.inr (Sum.inr (Sum.inl res.1))) :
          RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR n)),
        ((sSlot, (sTail, sMH), res.2) : (authGMWWordSimOfBitOT n cap κ Cset).State))) <$>
        liftR (simNetWord κ (cap κ) Cset nq sAG) := by
  have hHet {NQ₁ NR₁ NQ₂ NR₂} (S : AuthGMWSubSim n NQ₁ NR₁ NQ₂ NR₂) :
      ∀ st, ((hetMultiHybridSim (In := AuthGMWInput n) (Out := AuthGMWOutput)
          (NetQ := AuthGMWNetQ n) (NetR := AuthGMWNetR) S κ Cset).handle (.inr (.outer nq))).run
          st = (fun r => (outerReply r, st)) <$> ProbOracleComp.query (.inr (.outer nq)) := by
    rw [hetMultiHybridSim_eq_pkg]
    exact StateT.run_lift_map outerReply _
  let sAG₀ : (authGMWSimWord n cap κ Cset).State := sAG
  let sMid : (authGMWWordSimOfHCom2OT n cap κ Cset).State := ((sTail, sMH), sAG)
  let mkA (x : AuthGMWSimWordState n) : (authGMWWordSimOfBitOT n cap κ Cset).State :=
    (sSlot, (sTail, sMH), x)
  have hS3 : ((authGMWWordSimOfHCom2 n cap κ Cset).handle (.inr (.outer nq))).run sMH =
      (fun r => (outerReply r, sMH)) <$> ProbOracleComp.query (.inr (.outer nq)) := rfl
  have hS4 : ((authGMWSimWord n cap κ Cset).handle (.inr (.outer nq))).run sAG₀ =
      (fun res => (Sum.inr (Sum.inl res.1), res.2)) <$> simNetWord κ (cap κ) Cset nq sAG := rfl
  have hmid : ((authGMWWordSimOfHCom2OT n cap κ Cset).handle (.inr (.outer nq))).run sMid =
      (fun res => (Sum.inr (Sum.inl res.1), ((sTail, sMH), res.2))) <$>
        simNetWord κ (cap κ) Cset nq sAG := by
    refine (congrArg (fun p => Equiv.prodAssoc _ _ _ <$> (authGMWSimWord n cap κ Cset).runFrom
      (Equiv.prodAssoc _ _ _ <$> (authGMWWordSimOfHCom2 n cap κ Cset).runFrom p sMH) sAG₀)
      (hHet _ sTail)).trans ?_
    simp only [Machine.runFrom_map, Machine.runFrom_query, hS3, hS4, Functor.map_map]
    exact (congrArg _ (Functor.map_map _ _ _)).trans (Functor.map_map _ _ _)
  have hA : ((authGMWWordSimOfBitOT n cap κ Cset).handle (.inr (.outer nq))).run (mkA sAG) =
      (fun res => (Sum.inr (Sum.inl res.1), mkA res.2)) <$> simNetWord κ (cap κ) Cset nq sAG := by
    refine (congrArg (fun p => Equiv.prodAssoc _ _ _ <$>
      (authGMWWordSimOfHCom2OT n cap κ Cset).runFrom p sMid) (hHet _ sSlot)).trans ?_
    simp only [Machine.runFrom_map, Machine.runFrom_query, hmid]
    exact (congrArg _ (Functor.map_map _ _ _)).trans (Functor.map_map _ _ _)
  change liftR (((fun r => Sum.inr (Sum.inr r)) <$>
    (authGMWWordSimOfBitOT n cap κ Cset).handle (.inr (.outer nq))).run (mkA sAG)) = _
  rw [StateT.run_map, hA]
  simp only [liftR, liftSubNet, Functor.map_map, OracleComp.interpret_map]
  rfl

/-- On every outer scheduling query `reactiveSFEOfBitOTOuterQ nq`, `reactiveSFESimOfBitOT` leaves
all three nested subroutine-simulator states unchanged and runs `simNetWord` directly through
`reactiveSFESim`, for every `n`, `cfg`, `C`, `κ`, and `Cset` (including `Finset.univ`). -/
theorem reactiveSFESimOfBitOT_handle_outer {n : ℕ} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n)) (nq : AuthGMWNetQ n)
    (sSlot : (authGMWWordSlotSimOfBitOT n (reactiveSFECap n cfg C) κ Cset).State)
    (sTail : (authGMWWordTailSimOfHCom2OT n (reactiveSFECap n cfg C) κ Cset).State)
    (sMH : (authGMWWordSimOfHCom2 n (reactiveSFECap n cfg C) κ Cset).State)
    (sAG : AuthGMWSimWordState n) (sD : DenseAuthState n) :
    ((reactiveSFESimOfBitOT n cfg C κ Cset).handle (reactiveSFEOfBitOTOuterQ nq)).run
        ((sSlot, (sTail, sMH), sAG), sD) =
      (fun ((r, sAG'), sD') =>
        ((Sum.inr (Sum.inr (Sum.inr (Sum.inl r))) :
            RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR n)),
          ((sSlot, (sTail, sMH), sAG'), sD'))) <$>
        (reactiveSFESim n cfg C κ Cset).runFrom
          (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit)
            (simNetWord κ (reactiveSFECap n cfg C κ) Cset nq sAG)) sD := by
  let sD₀ : (reactiveSFESim n cfg C κ Cset).State := sD
  refine (congrArg (fun p => Equiv.prodAssoc _ _ _ <$>
    (reactiveSFESim n cfg C κ Cset).runFrom p sD₀)
    (hybridSim_authGMW_handle_outer _ κ Cset nq sSlot sTail sMH sAG)).trans ?_
  exact (congrArg _ (Machine.runFrom_map _ _ _ _)).trans (Functor.map_map _ _ _)

/-! ### Shared pre-state witness and peeling helpers -/

private theorem exists_sub_states {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n)) :
    Nonempty ((authGMWWordSlotSimOfBitOT n cap κ Cset).State ×
      (authGMWWordTailSimOfHCom2OT n cap κ Cset).State ×
      (authGMWWordSimOfHCom2 n cap κ Cset).State) :=
  ⟨((authGMWWordSlotSimOfBitOT n cap κ Cset).init.eval.support_nonempty.some,
    (authGMWWordTailSimOfHCom2OT n cap κ Cset).init.eval.support_nonempty.some,
    (authGMWWordSimOfHCom2 n cap κ Cset).init.eval.support_nonempty.some)⟩

private theorem countP_finRange_mem {n : ℕ} (Cset : Finset (Fin n)) :
    (List.finRange n).countP (fun x => decide (x ∈ Cset)) = Cset.card := by
  rw [List.countP_eq_length_filter, ← Multiset.coe_card, ← Multiset.filter_coe,
    show (↑(List.finRange n) : Multiset (Fin n)) = Finset.univ.val from rfl,
    ← Finset.filter_val, ← Finset.card_def, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem peel_foldlM_corrupt {n : ℕ} {ι α : Type} {spec : ι → Type}
    (Cset : Finset (Fin n)) (P : OracleComp spec α → ℕ → Prop)
    (step : Fin n → OracleComp spec Unit)
    (hstep : ∀ j ∈ Cset, ∀ (k : Unit → OracleComp spec α) b,
      P (step j >>= k) b → 1 ≤ b ∧ P (k ()) (b - 1))
    (k : Unit → OracleComp spec α) {b : ℕ}
    (h : P ((List.finRange n).foldlM (fun _ j => if j ∈ Cset then step j else pure ()) () >>= k)
      b) : Cset.card ≤ b ∧ P (k ()) (b - Cset.card) := by
  suffices haux : ∀ (l : List (Fin n)) {m : ℕ},
      P (l.foldlM (fun _ j => if j ∈ Cset then step j else pure ()) () >>= k) m →
      l.countP (fun x => decide (x ∈ Cset)) ≤ m ∧
        P (k ()) (m - l.countP fun x => decide (x ∈ Cset)) from
    countP_finRange_mem Cset ▸ haux (List.finRange n) h
  intro l
  induction l with
  | nil => exact fun hm => ⟨Nat.zero_le _, by simpa using hm⟩
  | cons j l ih =>
    intro m hm
    by_cases hj : j ∈ Cset
    · simp only [List.foldlM_cons, List.countP_cons, hj, ↓reduceIte, decide_true,
        bind_assoc] at hm ⊢
      obtain ⟨h1, hm'⟩ := hstep j hj _ m hm
      obtain ⟨hle, hk⟩ := ih hm'
      exact ⟨by omega, by simpa only [Nat.sub_sub, Nat.add_comm 1] using hk⟩
    · simp only [List.foldlM_cons, List.countP_cons, hj, ↓reduceIte, decide_false,
        pure_bind] at hm ⊢
      exact ih hm

private def mkPairWitness (cP mId : ℕ) (ids : List ℕ) : HComMulWordState :=
  let bk : HComWordState := { cap := cP, opened := [(ids, false)], openDelivered := [ids] }
  { flags := { shares := [(mId, (false, false))], deliv0 := [mId], deliv1 := [mId] }
    hcomAnd := { hcom := { bank0 := bk, bank1 := bk } } }

private theorem pairReply_mkPairWitness_mul {n cP mId : ℕ} (ids : List ℕ) (hm : mId < cP)
    {i j : Fin n} (hne : i ≠ j) :
    authGMWExtractMulShare (pairReplyWord (fun _ => mkPairWitness cP mId ids) i j
      (.queryMul mId)) = some false := by
  dsimp only [pairReplyWord, findPair?]
  rw [dite_eq_left hne, congrArg Prod.fst (HComMulWordState.stepInput_toHComMulState _ _ _)]
  dsimp only [HComMulState.stepInput]
  rw [HComMulWordState.toHComMulState_cap]
  simp [mkPairWitness, HComMulWordState.toHComMulState, HComMulWordState.mulSlot,
    HComMulWordState.cap, mkBool2, hm, authGMWExtractMulShare]

private theorem exists_sendOpen_witness_sim {n : ℕ} (κ M w : ℕ) (hw : w < M)
    {Cset : Finset (Fin n)} {r : Fin n} (hr : r ∈ Cset) (hneU : Cset ≠ Finset.univ) :
    ∃ h₀ sAG f, simNetWord κ M Cset (.sendOpen h₀ w r) sAG =
      forCorrupt Cset (fun _ => .openTo w r) >>= fun _ =>
        AuthGMWSim.qIdealBack (.deliverOpen w r) >>= fun _ =>
          AuthGMWSim.qIdealParty r (.queryOpen w) >>= f := by
  have hH := sdiff_nonempty_of_ne_univ hneU
  let h₀ := (Finset.univ \ Cset).min' hH
  have hh₀ : h₀ ∉ Cset := (Finset.mem_sdiff.mp (Finset.min'_mem _ hH)).right
  have hne : h₀ ≠ r := fun he => hh₀ (he ▸ hr)
  let mId := mpGMWMulId κ w (.pad (pairRoleOf r h₀))
  have hpad := pairReply_mkPairWitness_mul (cP := mId + 1) (mId := mId) [] (Nat.lt_succ_self _) hne
  let sAG : AuthGMWSimWordState n := { AuthGMWSimWordState.init n κ M Cset with
    st := { party := fun _ => { openSt := { openStarted := [(w, r)] } }
            pub := { openReady := (List.finRange n).map fun j => (j, w, r) } }
    hm := fun _ => mkPairWitness (mId + 1) mId [] }
  have hallO : allOpenStarted sAG.st.pub w r = true := by simp [allOpenStarted, sAG]
  have hpiv : isPivot Cset h₀ = true := by simp [isPivot, pivot?, hH, h₀]
  refine ⟨h₀, sAG, ?_⟩
  dsimp only [simNetWord, simSendOpenWord]
  rw [ite_eq_left hne, ite_eq_right hh₀, hallO]
  simp only [sAG, decide_eq_true hw, Bool.not_false, List.contains_cons, beq_self_eq_true,
    Bool.true_or, List.contains_nil, Bool.and_self, ↓reduceIte, hpad, hpiv, hr, map_eq_pure_bind,
    bind_assoc, mId]
  exact ⟨_, rfl⟩

section Peel
variable {n κ : ℕ} {cfg : ReactiveSFEParams} {C : ReactiveSFECircuitFamily n cfg}
  {Cset : Finset (Fin n)}

private theorem runR_query_bind {α : Type} (q : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
    (k : RoutedNetR AuthGMWOutput (AuthGMWBackR n) → ProbOracleComp (IdealNetSpec n) α)
    (s : DenseAuthState n) :
    runR cfg C κ Cset (queryNet q >>= k) s =
      reactiveSFESimHandle n cfg C κ Cset (.inr (.inr q)) s >>= fun p =>
        runR cfg C κ Cset (k (subReply p.1)) p.2 := by
  simp only [runR, liftR, liftSubNet, queryNet, ProbOracleComp.query, OracleComp.interpret_bind,
    OracleComp.interpret_query, bind_map_left]
  rfl

private theorem runR_forCorrupt_noop {α : Type} (hneU : Cset ≠ Finset.univ) {sD : DenseAuthState n}
    (hsD : sD.Valid (reactiveSFECap n cfg C κ)) (f : Fin n → AuthGMWInput n)
    (hnoQ : ∀ j w, f j ≠ .queryOpen w)
    (hfix : ∀ j ∈ Cset, (sD.stepInput (reactiveSFECap n cfg C κ) j (f j)).2 = sD)
    (k : Unit → ProbOracleComp (IdealNetSpec n) α) :
    runR cfg C κ Cset (forCorrupt Cset f >>= k) sD = runR cfg C κ Cset (k ()) sD := by
  dsimp only [forCorrupt, AuthGMWSim.qIdealParty]
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    by_cases hj : j ∈ Cset
    · simp only [List.foldlM_cons, hj, ↓reduceIte, bind_assoc, pure_bind] at ih ⊢
      rw [runR_query_bind]
      dsimp only [reactiveSFESimHandle]
      rw [ite_eq_right hneU, ite_eq_left hj, DenseAuthState.normalizeCap_eq_self_of_valid hsD]
      have hfx := hfix j hj
      cases hfj : f j with
      | queryOpen w => exact (hnoQ j w hfj).elim
      | _ =>
        rw [hfj] at hfx
        simpa only [hfx, pure_bind, subReply] using ih
    · simpa only [List.foldlM_cons, hj, ↓reduceIte, pure_bind] using ih

private theorem exists_outer_not_bounded {b : ℕ} (nq : AuthGMWNetQ n) (sAG : AuthGMWSimWordState n)
    (sD : DenseAuthState n) (hbad : ¬ ProbOracleComp.IsQueryBounded
      (runR cfg C κ Cset (simNetWord κ (reactiveSFECap n cfg C κ) Cset nq sAG) sD) b) :
    ∃ s, ¬ ProbOracleComp.IsQueryBounded
      (((reactiveSFESimOfBitOT n cfg C κ Cset).handle (reactiveSFEOfBitOTOuterQ nq)).run s) b := by
  obtain ⟨⟨sSlot, sTail, sMH⟩⟩ := exists_sub_states (reactiveSFECap n cfg C) κ Cset
  refine ⟨((sSlot, (sTail, sMH), sAG), sD), fun h => hbad ?_⟩
  rw [reactiveSFESimOfBitOT_handle_outer] at h
  exact (OracleComp.isCostBounded_map_iff _ _ _).mp h

private theorem peel_reactive_back_poll {w b : ℕ} {α : Type} (hneU : Cset ≠ Finset.univ)
    {sD : DenseAuthState n} (hsD : sD.Valid (reactiveSFECap n cfg C κ)) {bq : AuthGMWBackQ n}
    (hbq : reactiveSFEBackQWire? bq = some w) (hw : w < reactiveSFECap n cfg C κ)
    (k : AuthGMWBackR n → ProbOracleComp (IdealNetSpec n) α)
    (h : ProbOracleComp.IsQueryBounded (runR cfg C κ Cset (AuthGMWSim.qIdealBack bq >>= k) sD) b) :
    1 ≤ b ∧ ProbOracleComp.IsQueryBounded
      (reactiveSFESimBackPost (reactiveSFECap n cfg C κ) (cfg.wState κ) (cfg.wIn κ) (C κ).code
          Cset bq w sD (fun _ => true) >>= fun p =>
        runR cfg C κ Cset (k (match subReply p.1 with | .inr br => br | _ => .ack)) p.2)
        (b - 1) := by
  simp only [AuthGMWSim.qIdealBack, bind_assoc] at h
  rw [runR_query_bind] at h
  dsimp only [reactiveSFESimHandle, reactiveSFESimBack, reactiveSFEPollSubmitted] at h
  rw [ite_eq_right hneU, hbq] at h
  dsimp only at h
  rw [ite_eq_left hw, DenseAuthState.normalizeCap_eq_self_of_valid hsD, bind_assoc,
    bind_assoc] at h
  obtain ⟨h1, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
  have h2 := hcont (.inr (.status ⟨fun _ => true, fun _ => false, false⟩))
  refine ⟨h1, (congrArg (fun g => ProbOracleComp.IsQueryBounded (reactiveSFESimBackPost _ _ _ _
      Cset bq w sD (fun _ => true) >>= g) (b - 1))
    (funext fun p => by cases subReply p.1 <;> rfl)).mpr h2⟩

private theorem setRow_update_getD_self {n w : ℕ} {opd : List (Fin n → Bool)}
    (hw : w < opd.length) (r : Fin n) :
    (DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) r true)).getD
      w (fun _ => false) r = true := by
  simp [DenseAuthState.setRow, List.getD_eq_getElem?_getD, hw, Vector.get_ofFn]

private def mkWitnessDense {n : ℕ} (M : ℕ) (wires : List (Option Bool))
    (cmd : Option (AuthGMWWireOp n)) (opd : List (Fin n → Bool)) : DenseAuthState n :=
  { wires, inputVal := List.replicate M (fun _ => none), wireCmd := List.replicate M (fun _ => cmd)
    openVote := List.replicate M (fun _ _ => true), opened := opd, aborted := false,
    canAbort := false }

private theorem mkWitnessDense_valid {n M : ℕ} {wires : List (Option Bool)}
    {cmd : Option (AuthGMWWireOp n)} {opd : List (Fin n → Bool)} (hw : wires.length = M)
    (hopd : opd.length = M) (hcmd : ∀ op, cmd = some op → op.inBounds M = true) :
    (mkWitnessDense M wires cmd opd).Valid M :=
  ⟨hw, by simp [mkWitnessDense], by simp [mkWitnessDense], by simp [mkWitnessDense], hopd,
    fun _ hr _ _ h => hcmd _ (by rwa [List.eq_of_mem_replicate hr] at h)⟩

private abbrev openWitnessDense {n : ℕ} (M : ℕ) (opd : List (Fin n → Bool)) : DenseAuthState n :=
  mkWitnessDense M (List.replicate M (some false)) none opd

private theorem openWitnessDense_valid {n M : ℕ} {opd : List (Fin n → Bool)}
    (hopd : opd.length = M) : (openWitnessDense M opd).Valid M :=
  mkWitnessDense_valid List.length_replicate hopd fun _ hc => nomatch hc

private theorem peel_deliverOpen_openWitness {w b : ℕ} {α : Type} (hneU : Cset ≠ Finset.univ)
    {opd : List (Fin n → Bool)} (hopd : opd.length = reactiveSFECap n cfg C κ)
    (hwS : w < reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code)
    (hw : w < reactiveSFECap n cfg C κ) {r : Fin n}
    (hmem : w ∈ reactiveSFERoundOpenWires n (cfg.wState κ) (cfg.wIn κ) (C κ).code 0 r)
    (hfalse : opd.getD w (fun _ => false) r = false)
    (hsend : r ∈ Cset ∨ ∀ u ∈ reactiveSFERoundOpenWires n (cfg.wState κ) (cfg.wIn κ) (C κ).code 0 r,
      (DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) r true)).getD
        u (fun _ => false) r = true)
    (k : AuthGMWBackR n → ProbOracleComp (IdealNetSpec n) α)
    (h : ProbOracleComp.IsQueryBounded (runR cfg C κ Cset
      (AuthGMWSim.qIdealBack (.deliverOpen w r) >>= k)
      (openWitnessDense (reactiveSFECap n cfg C κ) opd)) b) :
    2 ≤ b ∧ ∃ s₂ : DenseAuthState n, s₂.Valid (reactiveSFECap n cfg C κ) ∧
      s₂.opened.getD w (fun _ => false) r = true ∧
      ProbOracleComp.IsQueryBounded (runR cfg C κ Cset (k .ack) s₂) (b - 2) := by
  set M := reactiveSFECap n cfg C κ
  have hv0 := openWitnessDense_valid hopd
  obtain ⟨h1, hp⟩ := peel_reactive_back_poll hneU hv0 rfl hw k h
  dsimp only [reactiveSFESimBackPost] at hp
  rw [show w / gmwCodeCap 1 (cfg.wState κ + n * cfg.wIn κ) (C κ).code = 0 from
    Nat.div_eq_of_lt hwS] at hp
  set s₁ := reactiveSFESyncWire M (cfg.wState κ) (cfg.wIn κ) (C κ).code Cset
    (fun _ => true) 0 w (openWitnessDense M opd)
  have hvote : (List.finRange n).all (fun j => s₁.openVote.getD w (fun _ _ => false) r j) = true :=
    List.all_eq_true.mpr fun j _ => by
      simp [s₁, reactiveSFESyncWire, DenseAuthState.setRow, openWitnessDense, mkWitnessDense,
        List.getD_eq_getElem?_getD, hw, Vector.get_ofFn, hmem]
  have hws : s₁.wires.getD w none = some false := by
    simp [s₁, reactiveSFESyncWire, openWitnessDense, mkWitnessDense, List.getD_eq_getElem?_getD, hw]
  let opd' := DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) r true)
  have hsb : s₁.stepBackdoor M (.deliverOpen w r) = (.ack, { s₁ with opened := opd' }) := by
    simp only [DenseAuthState.stepBackdoor, decide_eq_true hw, hvote, hws, Option.isSome_some,
      show s₁.opened = opd from rfl, show s₁.aborted = false from rfl, hfalse, Bool.not_false,
      Bool.and_self, ↓reduceIte, opd']
  have htrue : opd'.getD w (fun _ => false) r = true := setRow_update_getD_self (hopd.symm ▸ hw) r
  have hgo : (if r ∈ Cset then true else
      (reactiveSFERoundOpenWires n (cfg.wState κ) (cfg.wIn κ) (C κ).code 0 r).all fun u =>
        opd'.toArray.getD u (fun _ => false) r) = true := by
    rcases hsend with hr | hall
    · simp [hr]
    · split_ifs <;> try rfl
      exact List.all_eq_true.mpr fun u hu => by
        simpa only [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
          ← List.getD_eq_getElem?_getD] using hall u hu
  rw [hsb] at hp
  dsimp only [reactiveSFEDeliverOpenSync] at hp
  rw [show s₁.opened = opd from rfl, htrue, hfalse] at hp
  simp only [Bool.not_false, Bool.and_self, ↓reduceIte, hgo, bind_assoc, pure_bind] at hp
  obtain ⟨h2, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hp
  have h2' : 1 ≤ b - 1 := h2
  exact ⟨by omega, _, congrArg Prod.snd hsb ▸
      (reactiveSFESyncWire_valid hv0 _ _ _ _ _ _ _).stepBackdoor _, htrue,
    Nat.sub_sub b 1 1 ▸ hcont (.inr .ack)⟩

private theorem lt_cap_of_lt_stride {w : ℕ} (hR : 0 < cfg.maxRounds κ)
    (hw : w < reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code) :
    w < reactiveSFECap n cfg C κ := hw.trans_le (Nat.le_mul_of_pos_left _ hR)

end Peel

private theorem zeroBarrier_lt_stride {n wS wI : ℕ} (code : Cslib.Complexity.CircuitCode) :
    gmwZeroBarrier 1 (wS + n * wI) < reactiveSFECodeStride n wS wI code := by
  simp only [reactiveSFECodeStride, gmwCodeCap, gmwCodeOutBase, gmwGateBase, gmwZeroBarrier]
  omega

/-! ### Exact intermediate-simulator budget -/

private theorem isCostBounded_authGMWSimWord_cap_zero {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (hcap : cap κ = 0) (Cset : Finset (Fin n)) (q : AuthGMWRealQ n)
    (s : AuthGMWSimWordState n) :
    OracleComp.IsCostBounded (extCost (unitWeights.ideal (n := n)))
      (((authGMWSimWord n cap κ Cset).handle q).run s) (hetOuterCost 1 q) := by
  rcases q with _ | (nq | ⟨j, _⟩)
  · exact .pure _ 0
  · cases nq with
    | sendOpen _ _ _ | finalizeOpen _ _ =>
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      dsimp only [simNetWord, simSendOpenWord, simFinalizeOpenWord, hetOuterCost]
      simp only [hcap, Nat.not_lt_zero, decide_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]
      split_ifs <;> exact .pure _ _
    | finalizeWire _ _ =>
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      dsimp only [simNetWord, simFinalizeWireWord, hetOuterCost]
      split
      · exact .pure _ _
      · rename_i h₀ hpiv
        simp only [pivot?] at hpiv
        split_ifs at hpiv with hH
        have hh₀ := (Finset.mem_sdiff.mp (Option.some.inj hpiv ▸ Finset.min'_mem _ hH)).right
        split_ifs with hcan
        · have hpf := (foldl_and_eq_true _ _).mp hcan h₀ (List.mem_finRange h₀)
          simp [partyCanFinalizeWord, hh₀, hcap] at hpf
        · exact .pure _ _
    | _ =>
      exact (unitWeights.isCostBounded_authGMWSimWord cap κ Cset _ s).mono
        (by dsimp only [QueryWeights.real, unitWeights, hetOuterCost]
            (try split_ifs) <;> omega)
  · exact (unitWeights.isCostBounded_authGMWSimWord cap κ Cset _ s).mono
      (by dsimp only [QueryWeights.real, unitWeights, hetOuterCost]
          exact Fin.cases le_rfl (fun _ => le_rfl) j)

/-- **Exact intermediate-simulator external-query budget:** over all simulator pre-states,
`hybridSim (authGMWWordSimOfBitOT n (reactiveSFECap n cfg C)) κ Cset` is `b`-external-query-bounded
iff `reactiveSFEOfBitOTMidSimExtBound (cfg.maxRounds κ) Cset ≤ b`, for all `n`, `cfg`, `C`, `κ`,
`Cset`, and `b`. -/
theorem isExtQueryBounded_reactiveSFEOfBitOT_midSim_iff (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n)) (b : ℕ) :
    (hybridSim (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
      (NetQ := Unit) (NetR := Unit)
      (authGMWWordSimOfBitOT n (reactiveSFECap n cfg C)) κ Cset).IsExtQueryBounded b ↔
      reactiveSFEOfBitOTMidSimExtBound (cfg.maxRounds κ) Cset ≤ b := by
  set cap := reactiveSFECap n cfg C
  set B := reactiveSFEOfBitOTMidSimExtBound (cfg.maxRounds κ) Cset
  have hB1 : 1 ≤ B := by
    dsimp only [B, reactiveSFEOfBitOTMidSimExtBound]
    split_ifs <;> omega
  constructor
  · intro h
    obtain ⟨⟨sSlot, sTail, sMH⟩⟩ := exists_sub_states cap κ Cset
    dsimp only [B, reactiveSFEOfBitOTMidSimExtBound]
    split_ifs with htriv
    · exact (OracleComp.IsCostBounded.liftBind_iff.mp ((OracleComp.isCostBounded_run_lift_map _).mp
        (h (.inr (.inl ())) (sSlot, (sTail, sMH), .init n κ (cap κ) Cset)))).left
    · push Not at htriv
      obtain ⟨hneU, ⟨r, hr⟩, hRne⟩ := htriv
      obtain ⟨h₀, sAG, f, hf⟩ := exists_sendOpen_witness_sim κ (cap κ) 0
        (lt_cap_of_lt_stride (C := C) (Nat.pos_of_ne_zero hRne) (reactiveSFECodeStride_pos ..))
        hr hneU
      have hq := h (reactiveSFEOfBitOTOuterQ (.sendOpen h₀ 0 r)) (sSlot, (sTail, sMH), sAG)
      rw [hybridSim_authGMW_handle_outer, hf] at hq
      replace hq := (OracleComp.isCostBounded_map_iff _ _ _).mp hq
      have hpeel {α q'} {k : _ → ProbOracleComp (IdealNetSpec n) α} {m}
          (hm : ProbOracleComp.IsQueryBounded (liftR (queryNet q' >>= k)) m) :
          1 ≤ m ∧ ProbOracleComp.IsQueryBounded (liftR (k (.inl none))) (m - 1) := by
        simp only [liftR, liftSubNet, queryNet, ProbOracleComp.query, OracleComp.interpret_bind,
          OracleComp.interpret_query, bind_map_left] at hm
        exact (OracleComp.IsCostBounded.liftBind_iff.mp hm).imp_right (· (.inl none))
      obtain ⟨_, h2⟩ := peel_foldlM_corrupt Cset (fun p m => ProbOracleComp.IsQueryBounded (liftR p)
        m) _ (fun _ _ _ _ hm => hpeel (by simpa only [AuthGMWSim.qIdealParty, bind_assoc, pure_bind]
        using hm)) _ hq
      simp only [AuthGMWSim.qIdealBack, AuthGMWSim.qIdealParty, bind_assoc] at h2
      have := (hpeel (by simpa only [pure_bind] using (hpeel h2).right)).left
      omega
  · intro hb
    have hcost : unitWeights.ideal (n := n) = fun _ => 1 := funext fun
      | .inl (_, x) => by cases x <;> rfl
      | .inr bq => by cases bq <;> rfl
    have hAG q' s' : OracleComp.IsCostBounded (extCost (fun _ => 1))
        (((authGMWSimWord n cap κ Cset).handle q').run s') (hetOuterCost B q') := by
      rw [← hcost]
      by_cases hR0 : cfg.maxRounds κ = 0
      · rw [show B = 1 by simp [B, reactiveSFEOfBitOTMidSimExtBound, hR0]]
        exact isCostBounded_authGMWSimWord_cap_zero cap κ (by simp [cap, reactiveSFECap, hR0])
          Cset q' s'
      · refine (unitWeights.isCostBounded_authGMWSimWord cap κ Cset q' s').mono ?_
        rcases q' with _ | nq | ⟨j, _⟩
        · exact le_rfl
        · cases nq <;> dsimp only [QueryWeights.real, unitWeights, hetOuterCost, B,
              reactiveSFEOfBitOTMidSimExtBound] <;> simp only [hR0, or_false] <;>
            (repeat' split_ifs) <;> first | omega | (rcases ‹_ ∨ _› with rfl | rfl <;> simp_all)
        · dsimp only [QueryWeights.real, unitWeights, hetOuterCost]
          exact Fin.cases le_rfl (fun _ => le_rfl) j
    exact (hybridSim_isExtQueryBounded (tS := B) fun q s =>
      (isCostBounded_authGMWWordSimOfBitOT cap κ Cset hAG q s).mono
        (by rcases q with _ | _ | _ <;> simp [hetOuterCost])).mono ((max_eq_left hB1).le.trans hb)

/-! ### Explicit pre-state lower-bound witnesses and exact `reactiveSFESimOfBitOT` budget -/

private theorem pairReply_mkPairWitness_open {n cP mId : ℕ} {ids : List ℕ}
    (hall : ids.all (· < cP) = true) {i j : Fin n} (hne : i ≠ j) (hrole : pairRoleOf i j = 0) :
    authGMWExtractPairOpened ids (pairReplyWord (fun _ => mkPairWitness cP mId ids) i j
      (.queryOpen ids)) = some false := by
  dsimp only [pairReplyWord, findPair?]
  rw [dite_eq_left hne, hrole, congrArg Prod.fst (HComMulWordState.stepInput_toHComMulState _ _ _)]
  dsimp only [HComMulState.stepInput]
  rw [HComMulWordState.toHComMulState_cap, show (mkPairWitness cP mId ids).cap = cP from rfl]
  split_ifs
  simp [mkPairWitness, HComMulState.stepHComAnd, HComMulWordState.toHComMulState,
    HComAndState.stepInput, HCom2State.stepInput, HCom2WordState.toHCom2State,
    HCom2WordState.bank, HComWordState.toHComState, HComState.stepReceiver, HComOutput.toAnd,
    HComAndOutput.toMul, authGMWExtractPairOpened]

/-- **All-honest `.finalizeOpen` witness (all `n ≥ 1`, `maxRounds > 0`):** on the round-`0`
zero-barrier wire, some (not necessarily `init`-reachable) pre-state of `reactiveSFESimOfBitOT` at
`Cset = ∅` forces strictly more than `1` external query (a status poll followed by `.deliver 0 0`).
-/
theorem exists_reactiveSFESimOfBitOT_finalizeOpen_gt_one {n κ : ℕ} (hn : 0 < n)
    (cfg : ReactiveSFEParams) (C : ReactiveSFECircuitFamily n cfg) (hR : 0 < cfg.maxRounds κ) :
    ∃ s, ¬ ProbOracleComp.IsQueryBounded
      (((reactiveSFESimOfBitOT n cfg C κ ∅).handle (reactiveSFEOfBitOTOuterQ
        (.finalizeOpen (gmwZeroBarrier 1 (cfg.wState κ + n * cfg.wIn κ)) ⟨0, hn⟩))).run s) 1 := by
  let w := gmwZeroBarrier 1 (cfg.wState κ + n * cfg.wIn κ)
  let r₀ : Fin n := ⟨0, hn⟩
  let M := reactiveSFECap n cfg C κ
  have hwS : w < reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code :=
    zeroBarrier_lt_stride (C κ).code
  have hw : w < M := lt_cap_of_lt_stride hR hwS
  let mId := mpGMWMulId κ w (.pad 0)
  let ids := mpGMWPairLinOpen κ w 0
  let cP := mId + mpGMWPairSlot κ w .share + mpGMWPairSlot κ w (.pad 0) + 1
  let sAG : AuthGMWSimWordState n := { AuthGMWSimWordState.init n κ M ∅ with
    st := { party := fun _ => { openSt := { openStarted := [(w, r₀)] } } }
    hm := fun _ => mkPairWitness cP mId ids }
  have hcol : collectPeerOpenWord κ w sAG.hm r₀ = some false := by
    have hall : ids.all (· < cP) = true := by
      simp only [ids, mpGMWPairLinOpen, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq, cP]
      omega
    dsimp only [collectPeerOpenWord, foldOptXorPeersWord, sAG]
    generalize List.finRange n = l
    induction l with
    | nil => rfl
    | cons j l ih =>
      by_cases hne : r₀ ≠ j
      · have hrole : pairRoleOf r₀ j = 0 :=
          ite_eq_left (Nat.pos_of_ne_zero fun hz => hne (Fin.ext hz.symm))
        have hop := pairReply_mkPairWitness_open (mId := mId) hall hne hrole
        have hmul := pairReply_mkPairWitness_mul (cP := cP) (mId := mId) ids (by omega) hne
        rw [List.foldl_cons, ite_eq_left hne, hrole]
        simpa only [show mpGMWMulId κ w (.pad 0) = mId from rfl,
          show mpGMWPairLinOpen κ w 0 = ids from rfl, hmul, hop, Bool.xor_self] using ih
      · simpa only [List.foldl_cons, hne, ↓reduceIte] using ih
  let opd : List (Fin n → Bool) := (List.replicate M (fun _ => true)).set w (fun _ => false)
  have hneU : (∅ : Finset (Fin n)) ≠ Finset.univ := ne_univ_of_notMem (Finset.notMem_empty r₀)
  obtain ⟨f, hsim⟩ : ∃ f, simNetWord κ M ∅ (.finalizeOpen w r₀) sAG =
      forCorrupt ∅ (fun _ => .openTo w r₀) >>= fun _ =>
        AuthGMWSim.qIdealBack (.deliverOpen w r₀) >>= f := by
    dsimp only [simNetWord, simFinalizeOpenWord]
    rw [ite_eq_right (Finset.notMem_empty r₀), hcol]
    simp only [sAG, decide_eq_true hw, Bool.not_false, List.contains_cons, beq_self_eq_true,
      Bool.true_or, List.lookup_nil, Option.isNone_none, Bool.and_self, ↓reduceIte,
      map_eq_pure_bind, bind_assoc]
    exact ⟨_, rfl⟩
  refine exists_outer_not_bounded (.finalizeOpen w r₀) sAG (openWitnessDense M opd) fun h => ?_
  rw [show reactiveSFECap n cfg C κ = M from rfl, hsim, runR_forCorrupt_noop hneU
    (openWitnessDense_valid (by simp [opd, M])) _ (fun _ _ => by simp)
    (fun _ hj => by simp at hj)] at h
  have h2 := (peel_deliverOpen_openWitness hneU (by simp [opd, M]) hwS hw
    (by simp [reactiveSFERoundOpenWires, w]) (by simp [opd, List.getD_eq_getElem?_getD, hw])
    (.inr fun u hu => by
      have huM : u < M := lt_cap_of_lt_stride (C := C) hR
        (by simpa using (reactiveSFERoundOpenWires_bounds (C κ).code 0 r₀ hu).right)
      by_cases huw : u = w
      · subst huw
        exact setRow_update_getD_self (by simp [opd, hw]) r₀
      · simp [DenseAuthState.setRow, opd, List.getD_eq_getElem?_getD, huM, Ne.symm huw]) f h).left
  omega

/-- **Partial-corruption `.sendOpen` witness (`maxRounds > 0`, `wOut > 0`):** for every corrupted
party `r ∈ Cset` with `Cset ≠ Finset.univ`, on `r`'s first round-`0` output wire, some honest sender
`h₀` and (not necessarily `init`-reachable) pre-state of `reactiveSFESimOfBitOT` force strictly more
than `2` external queries (a status poll, `.deliver 0 r`, and a corrupted-party `.query 0`). -/
theorem exists_reactiveSFESimOfBitOT_sendOpen_gt_two {n κ : ℕ} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (hR : 0 < cfg.maxRounds κ) (hwOut : 0 < cfg.wOut κ)
    {Cset : Finset (Fin n)} {r : Fin n} (hr : r ∈ Cset) (hneU : Cset ≠ Finset.univ) :
    ∃ h₀ s, ¬ ProbOracleComp.IsQueryBounded
      (((reactiveSFESimOfBitOT n cfg C κ Cset).handle (reactiveSFEOfBitOTOuterQ (.sendOpen h₀
        (gmwCodeOutBase 1 (cfg.wState κ + n * cfg.wIn κ) (C κ).code + cfg.wState κ +
          r.val * cfg.wOut κ) r))).run s) 2 := by
  let mIn := cfg.wState κ + n * cfg.wIn κ
  let outStart := gmwCodeOutBase 1 mIn (C κ).code + cfg.wState κ
  let w := outStart + r.val * cfg.wOut κ
  let M := reactiveSFECap n cfg C κ
  have hrw : r.val * cfg.wOut κ < n * cfg.wOut κ := Nat.mul_lt_mul_of_pos_right r.isLt hwOut
  have hwS : w < reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code := by
    simp only [w, outStart, mIn, reactiveSFECodeStride, gmwCodeCap, Circuit.code, List.length_ofFn]
    omega
  have hw : w < M := lt_cap_of_lt_stride hR hwS
  have hwz : w ≠ gmwZeroBarrier 1 mIn := by
    simp only [w, outStart, gmwCodeOutBase, gmwGateBase, gmwZeroBarrier]
    omega
  obtain ⟨h₀, sAG, f, hf⟩ := exists_sendOpen_witness_sim κ M w hw hr hneU
  let opd : List (Fin n → Bool) := List.replicate M (fun _ => false)
  refine ⟨h₀, exists_outer_not_bounded (.sendOpen h₀ w r) sAG (openWitnessDense M opd) fun h => ?_⟩
  rw [show reactiveSFECap n cfg C κ = M from rfl, hf, runR_forCorrupt_noop hneU
    (openWitnessDense_valid List.length_replicate) _ (fun _ _ => by simp) (fun _ _ => by
      simp [DenseAuthState.stepInput, openWitnessDense, mkWitnessDense, M, hw,
        List.getD_eq_getElem?_getD])] at h
  have hmem : w ∈ reactiveSFERoundOpenWires n (cfg.wState κ) (cfg.wIn κ) (C κ).code 0 r :=
    (mem_reactiveSFERoundOpenWires_iff (C := C κ)).mpr
      (.inr ⟨0, hwOut, by simp [w, outStart, mIn]⟩)
  obtain ⟨_, s₂, hs₂v, hop, h2⟩ := peel_deliverOpen_openWitness hneU List.length_replicate hwS hw
    hmem (by simp [List.getD_eq_getElem?_getD, show w < reactiveSFECap n cfg C κ from hw])
    (.inl hr) _ h
  simp only [AuthGMWSim.qIdealParty, bind_assoc] at h2
  rw [runR_query_bind] at h2
  dsimp only [reactiveSFESimHandle, reactiveSFECorruptOpenReply] at h2
  rw [ite_eq_right hneU, ite_eq_left hr, DenseAuthState.normalizeCap_eq_self_of_valid hs₂v,
    show decide (w < reactiveSFECap n cfg C κ) = true from decide_eq_true hw, hop, Bool.and_self,
    ite_eq_left rfl, show w % gmwCodeCap 1 mIn (C κ).code = w from Nat.mod_eq_of_lt hwS,
    ite_eq_right hwz, ite_eq_left (Nat.le_add_right outStart _), bind_assoc, bind_assoc] at h2
  exact Nat.not_succ_le_zero 0 (OracleComp.IsCostBounded.liftBind_iff.mp h2).left

private theorem exists_finalizeWire_xor_sim {n : ℕ} (κ M w u : ℕ) (hu : u < M) (hw : w < M)
    {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ) :
    ∃ sAG f, simNetWord κ M Cset (.finalizeWire w (.gate (.xor u u))) sAG =
      forCorrupt Cset (fun _ => .gate w (.xor u u)) >>= fun _ =>
        AuthGMWSim.qIdealBack (.deliverWire w (.gate (.xor u u))) >>= f := by
  let ids := [mpGMWMultiSlot n κ w .share, mpGMWMultiSlot n κ u .share, mpGMWMultiSlot n κ u .share]
  let fr := List.finRange n
  let sAG : AuthGMWSimWordState n := { AuthGMWSimWordState.init n κ M Cset with
    st := { party := fun i =>
      { wire := { wireCmd := [(w, .gate (.xor u u))], share := [(w, false)] }
        syncVerified := fr.flatMap fun j => (List.range (κ + 1)).map (⟨j, i, .share, w, ·⟩) } }
    mh := { cap := 0, opened := fr.map fun j => ((j.val, ids), false)
            openDelivered := fr.flatMap fun j => fr.map fun i => (j.val, ids, i.val) } }
  let rec hlk (j : Fin n) : ∀ l : List (Fin n), j ∈ l →
      (l.map fun k => ((k.val, ids), false)).lookup (j.val, ids) = some false
    | [], hm => nomatch hm
    | k :: l, hm => if hk : (j.val, ids) == (k.val, ids) then by simp [List.lookup_cons, hk]
      else by
        simpa [List.lookup_cons, hk] using
          hlk j l ((List.mem_cons.mp hm).resolve_left fun he => hk (by simp [he]))
  have hcan : canFinalizeWord κ M Cset sAG.st sAG.mh sAG.hm w (.gate (.xor u u)) = true := by
    refine (foldl_and_eq_true _ _).mpr fun i _ => ?_
    simp only [partyCanFinalizeWord, wireOpAsAnd, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte]
    split_ifs with hi hcond <;> try rfl
    · have hP (ok : Bool) (j : Fin n) : (if i ≠ j then ok && checkPeerWireWord κ i j
          (sAG.st.party i) sAG.mh sAG.hm w (.gate (.xor u u)) else ok) = (ok && true) := by
        by_cases hij : i ≠ j <;> simp [hij, checkPeerWireWord, allSyncVerified, wireOpAsInput,
          wireOpAsAnd, mpGMWGateOpen, mhReplyWord, MultiHComWordState.stepInput, sAG, fr, ids,
          hlk j _ (List.mem_finRange j)]
      simp only [allPeersWord, hP]
      exact (foldl_and_eq_true _ _).mpr fun _ _ => rfl
    · exact (hcond (by simp [sAG, hw, hu, AuthGMWWordState.PartyState.wireCmdAt,
        AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds])).elim
  refine ⟨sAG, ?_⟩
  simp only [simNetWord, simFinalizeWireWord, pivot?, sdiff_nonempty_of_ne_univ hneU, ↓reduceDIte,
    hcan, ↓reduceIte, corruptWireVoteWord, map_eq_pure_bind, bind_assoc]
  exact ⟨_, rfl⟩

/-- **Zero-barrier `.finalizeWire` witness (`Cset ≠ Finset.univ`, `maxRounds > 0`):** on the
round-`0` zero-barrier wire, some (not necessarily `init`-reachable) pre-state of
`reactiveSFESimOfBitOT` forces strictly more than `Cset.card` external queries (a status poll
followed by `Cset.card` corrupted-input submissions in `reactiveSFEFlushCorrupt`). -/
theorem exists_reactiveSFESimOfBitOT_finalizeWire_gt_card {n κ : ℕ} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (hR : 0 < cfg.maxRounds κ)
    {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ) :
    ∃ s, ¬ ProbOracleComp.IsQueryBounded (((reactiveSFESimOfBitOT n cfg C κ Cset).handle
      (reactiveSFEOfBitOTOuterQ (.finalizeWire (gmwZeroBarrier 1 (cfg.wState κ + n * cfg.wIn κ))
        (.gate (.xor (2 * (cfg.wState κ + n * cfg.wIn κ))
          (2 * (cfg.wState κ + n * cfg.wIn κ))))))).run s) Cset.card := by
  let mIn := cfg.wState κ + n * cfg.wIn κ
  let w := gmwZeroBarrier 1 mIn
  let op : AuthGMWWireOp n := .gate (.xor (2 * mIn) (2 * mIn))
  let M := reactiveSFECap n cfg C κ
  have huw : 2 * mIn < w := by simp [w, gmwZeroBarrier]
  have hwS := zeroBarrier_lt_stride (n := n) (wS := cfg.wState κ) (wI := cfg.wIn κ) (C κ).code
  have hw : w < M := lt_cap_of_lt_stride hR hwS
  have hinb : op.inBounds M = true := by
    simp [op, AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds, huw.trans hw]
  have hspec : reactiveSFERoundSpecOp n (cfg.wState κ) (cfg.wIn κ) (C κ).code 0 w = some op := by
    refine (reactiveSFERoundSpecOp_eq_some_iff (C := C κ)).mpr (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(w, .gate (.xor (2 * mIn) (2 * mIn))), ?_, by
        simp [reactiveSFEShiftGate, op]⟩)))
    simp [gmwCodeWireSpec, gmwBarrierSpec, show List.finRange 1 = [0] from rfl, List.drop_append,
      gmwBarrier, w, mIn, Nat.two_mul]
  obtain ⟨sAG, f, hf⟩ := exists_finalizeWire_xor_sim κ M w (2 * mIn) (huw.trans hw) hw hneU
  let sD := mkWitnessDense M ((List.replicate M (some false)).set w none) (some op)
    (List.replicate M (fun _ => false))
  have hsDv : sD.Valid M :=
    mkWitnessDense_valid (by simp) List.length_replicate fun _ hc => Option.some.inj hc ▸ hinb
  refine exists_outer_not_bounded (.finalizeWire w op) sAG sD fun h => ?_
  rw [show reactiveSFECap n cfg C κ = M from rfl, hf, runR_forCorrupt_noop hneU hsDv _
    (fun _ _ => by simp) (fun _ _ => by
      simp [DenseAuthState.stepInput, sD, mkWitnessDense, M, hw, getD_eq_getElem?_getD])] at h
  obtain ⟨h1, hp⟩ := peel_reactive_back_poll hneU hsDv rfl hw f h
  dsimp only [reactiveSFESimBackPost, reactiveSFEDeliverWireSync] at hp
  rw [show w / gmwCodeCap 1 mIn (C κ).code = 0 from Nat.div_eq_of_lt hwS,
    show w % gmwCodeCap 1 mIn (C κ).code = w from Nat.mod_eq_of_lt hwS] at hp
  set s₁ := reactiveSFESyncWire M (cfg.wState κ) (cfg.wIn κ) (C κ).code Cset (fun _ => true) 0 w sD
  have hws : s₁.wires = (List.replicate M (some false)).set w none := rfl
  have hwn : s₁.wires.getD w none = none := by simp [hws, getD_eq_getElem?_getD, hw]
  have hvote : (List.finRange n).all (fun j => s₁.wireCmd.getD w (fun _ => none) j == some op) =
      true := List.all_eq_true.mpr fun _ _ => by
    simp [s₁, reactiveSFESyncWire, DenseAuthState.setRow, sD, mkWitnessDense, hspec, hinb,
      getD_eq_getElem?_getD, hw, Vector.get_ofFn, Option.filter_some]
  have hev : s₁.evalWireOp w op = some false := by
    simp [DenseAuthState.evalWireOp, AuthGMWWireOp.eval, AuthGMWState.evalWireOp, op, hws,
      getD_eq_getElem?_getD, huw.trans hw, Ne.symm huw.ne]
  have hws2 : ((s₁.stepBackdoor M (.deliverWire w op)).2.wires.getD w none).isSome = true := by
    simp only [DenseAuthState.stepBackdoor, decide_eq_true hw, hinb, hwn, Option.isNone_none, hvote,
      hev, show s₁.aborted = false from rfl, Bool.not_false, Bool.and_self, ↓reduceIte]
    simp [hws, getD_eq_getElem?_getD, hw]
  rw [decide_eq_true rfl, hwn, Option.isNone_none, hws2, Bool.and_self, Bool.and_self,
    ite_eq_left rfl, reactiveSFEFlushCorrupt, bind_assoc] at hp
  have hcard := (peel_foldlM_corrupt Cset (fun p m => ProbOracleComp.IsQueryBounded p m) _
    (fun _ _ _ _ hm => by
      simp only [bind_assoc, pure_bind] at hm
      exact (OracleComp.IsCostBounded.liftBind_iff.mp hm).imp_right (· (.inl none))) _ hp).left
  omega

/-- **Exact external-query budget of `reactiveSFESimOfBitOT`:** over all simulator pre-states,
`reactiveSFESimOfBitOT n cfg C κ Cset` is `b`-external-query-bounded iff
`reactiveSFESimOfBitOTExtBound (cfg.maxRounds κ) (cfg.wOut κ) Cset ≤ b`, for every `n` (including
`0`), `cfg`, `C`, `κ`, static corruption set `Cset`, and `b`. -/
theorem isExtQueryBounded_reactiveSFESimOfBitOT_iff (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n)) (b : ℕ) :
    (reactiveSFESimOfBitOT n cfg C κ Cset).IsExtQueryBounded b ↔
      reactiveSFESimOfBitOTExtBound (cfg.maxRounds κ) (cfg.wOut κ) Cset ≤ b := by
  constructor
  · intro h
    dsimp only [reactiveSFESimOfBitOTExtBound]
    split_ifs with hU hR0 hE hE' h1 <;> try exact Nat.zero_le b
    · have hne0 := Finset.ne_empty_iff_nonempty.mp hE
      obtain ⟨s, hs⟩ := exists_outer_not_bounded (cfg := cfg) (C := C) (κ := κ) (Cset := Cset)
        (b := 0) .abort (.init n κ (reactiveSFECap n cfg C κ) Cset) (.empty 0 true) fun ha => by
          have hpiv : (pivot? Cset).isNone = false := by
            simp [pivot?, sdiff_nonempty_of_ne_univ hU]
          dsimp only [simNetWord, simAbortWord, AuthGMWSim.qIdealBack] at ha
          simp only [hne0, hpiv, Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind,
            bind_assoc] at ha
          rw [runR_query_bind] at ha
          dsimp only [reactiveSFESimHandle, reactiveSFESimBack, reactiveSFEBackQWire?] at ha
          rw [ite_eq_right hU, ite_eq_left hne0, bind_assoc] at ha
          exact Nat.not_succ_le_zero 0 (OracleComp.IsCostBounded.liftBind_iff.mp ha).left
      exact Nat.le_of_not_lt fun hlt => hs ((h _ s).mono (by omega))
    · subst hE'
      obtain ⟨i, _⟩ := sdiff_nonempty_of_ne_univ hU
      obtain ⟨s, hs⟩ := exists_reactiveSFESimOfBitOT_finalizeOpen_gt_one i.pos cfg C
        (Nat.pos_of_ne_zero hR0)
      exact Nat.le_of_not_lt fun hlt => hs ((h _ s).mono (by omega))
    · obtain ⟨r, hr⟩ := Finset.ne_empty_iff_nonempty.mp hE'
      obtain ⟨_, s, hs⟩ := exists_reactiveSFESimOfBitOT_sendOpen_gt_two cfg C
        (Nat.pos_of_ne_zero hR0) h1.right hr hU
      exact Nat.le_of_not_lt fun hlt => hs ((h _ s).mono (by omega))
    · obtain ⟨s, hs⟩ := exists_reactiveSFESimOfBitOT_finalizeWire_gt_card cfg C
        (Nat.pos_of_ne_zero hR0) hU
      exact Nat.le_of_not_lt fun hlt => hs ((h _ s).mono (by omega))
  · intro hb q s
    refine (isCostBounded_comp_run (M := reactiveSFESim n cfg C κ Cset)
      (isCostBounded_reactiveSFESim cfg C κ Cset) ?_ s.2).mono hb
    rcases q with p | ⟨⟩ | aq
    · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
        (ProbOracleComp.isCostBounded_query (reactiveRealCost _ _ Cset) _)).mono (Nat.zero_le _)
    · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
        (ProbOracleComp.isCostBounded_query (reactiveRealCost _ _ Cset) _)).mono (Nat.zero_le _)
    · exact isCostBounded_liftSubNet_of_cost (fun _ => le_rfl)
        ((isCostBounded_authGMWWordSim_reactive cfg C κ Cset aq s.1).bind_pure.mono
          (by rcases aq with _ | _ | _ <;> simp [hetOuterCost]))

end Cslib.Crypto.Protocols.UC

end
