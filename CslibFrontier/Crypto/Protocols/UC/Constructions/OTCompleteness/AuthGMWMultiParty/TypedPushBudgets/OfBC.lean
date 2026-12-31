/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.QueryBounds
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.HandlerBounds
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Shared Query Budgets, Protocol Call Budgets, and Witnesses for `AuthGMWWordOfBC`

Original library infrastructure (no cited external theorem)
factoring the weighted per-activation query/call budgets, pure-party-handler composition budget,
outer-query reductions, and pre-state sharpness witnesses for `authGMWWordProtocolOfBC` and
`authGMWSimWordOfBC` across downstream `UC.TypedPush` lifts (reactive SFE and multi-party polytime
SFE).

## Model and scope

All declarations hold for every `n : ℕ` (including `n = 0` and `n = 1`), every capacity schedule
`cap : ℕ → ℕ`, every `κ : ℕ`, every static corruption set `Cset : Finset (Fin n)`, and every
simulator state in this library's static-corruption, pull-based UC model (not ITM UC [Canetti2020]).
Weighted bounds are parameterized by `AuthGMWSimWordState.QueryWeights`, covering both external-only
(`wt.coin = 0`) and total-call (`wt.coin = 1`) budgets for `authGMWSimWordOfBC` as well as outer
simulators (`reactiveSFESim` and `maliciousGMWCircuitFamilySim`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMWSimWordOfBCExtBudget`: sufficient `κ`-independent external-query
  budget of `authGMWSimWordOfBC n cap κ Cset`.
* `Cslib.Crypto.Protocols.UC.authGMWBCRelayCap`: weighted per-activation outer-query cap of
  `authGMWSimWordOfBC` induced by `wt : AuthGMWSimWordState.QueryWeights`.
* `Cslib.Crypto.Protocols.UC.authGMWBCRealCost`: per-query weighted cost on `AuthGMWBCRealQ n`
  (collapsing to `0` on `.inl` and on `.sub` whenever `wt.coin = 0`).

## Main results

* `Cslib.Crypto.Protocols.UC.isCostBounded_authGMWSimWordOfBC_one`,
  `Cslib.Crypto.Protocols.UC.isCostBounded_authGMWSimWordOfBC_ne_one`,
  `Cslib.Crypto.Protocols.UC.isCostBounded_authGMWSimWordOfBC`: weighted per-activation cost bounds
  for `authGMWSimWordOfBC n cap κ Cset`.
* `Cslib.Crypto.Protocols.UC.authGMWSimWordOfBC_isExtQueryBounded`: constant-in-`κ` external-query
  budget for `authGMWSimWordOfBC`.
* `Cslib.Crypto.Protocols.UC.isBounded_compose_authGMWWordProtocolOfBC`: composing any
  zero-coin-handler outer hybrid with `authGMWWordProtocolOfBC` inherits `authGMWBCProtocolBudget`.
* `Cslib.Crypto.Protocols.UC.authGMWSimWordOfBC_handle_private`,
  `Cslib.Crypto.Protocols.UC.authGMWSimWordOfBC_one_startOpen`,
  `Cslib.Crypto.Protocols.UC.authGMWSimWordOfBC_one_startOpen_zero`,
  `Cslib.Crypto.Protocols.UC.authGMWSimWordOfBC_handle_abort`,
  `Cslib.Crypto.Protocols.UC.exists_sendOpen_authGMWSimWordOfBC`: outer-query reductions and
  pre-state witnesses for `authGMWSimWordOfBC`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC simulation
  and hybrid composition, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability AuthGMWSimWordState AuthGMWBCRelay AuthGMWWordState
open AuthGMWSim (pivot? isPivot forCorrupt)

/-! ### Weighted query/call budgets for `authGMWSimWordOfBC` -/

/-- Sufficient per-activation external-query budget of `authGMWSimWordOfBC n cap κ Cset`
(constant in `κ` and independent of `cap`). -/
@[expose] def authGMWSimWordOfBCExtBudget (n : ℕ) (Cset : Finset (Fin n)) : ℕ :=
  if Cset = Finset.univ then 0
  else if n = 1 then 3
  else if Cset = ∅ then 1
  else Cset.card + 2

/-- Weighted per-activation outer-query cap of `authGMWSimWordOfBC n cap κ Cset` induced by
`wt : AuthGMWSimWordState.QueryWeights`. -/
@[expose] def authGMWBCRelayCap (wt : QueryWeights) (n : ℕ) (Cset : Finset (Fin n)) : ℕ :=
  if Cset = Finset.univ then (if 2 ≤ n then wt.coin else 0)
  else if n = 1 then max (3 * wt.backQuery) (max wt.coin (max wt.deliverOpen wt.deliverWire))
  else if Cset = ∅ then
    max (2 * wt.coin) (max (wt.backQuery + wt.coin) (max wt.deliverOpen wt.deliverWire))
  else max (2 * wt.coin) (max (wt.backQuery + wt.coin)
    (max (Cset.card * wt.vote + wt.deliverOpen + wt.partyQueryOpen)
      (max (Cset.card * wt.vote + wt.deliverWire) wt.abort)))

/-- Per-query weighted cost bound for `authGMWSimWordOfBC` on `AuthGMWBCRealQ n`: `0` on routed
party inputs, `authGMWBCRelayCap wt n Cset` on outer scheduling queries, `0` on broadcast/HCom
subroutine slots `0` and `1`, and `wt.coin` on pairwise slots `≥ 2`. -/
@[expose] def authGMWBCRealCost (wt : QueryWeights) {n : ℕ} (Cset : Finset (Fin n)) :
    AuthGMWBCRealQ n → ℕ
  | .inl _ => 0
  | .inr (.outer _) => authGMWBCRelayCap wt n Cset
  | .inr (.sub j _) => Fin.cases 0 (Fin.cases 0 fun _ => wt.coin) j

/-- Every `authGMWBCRealCost wt Cset q` is bounded above by `authGMWBCRelayCap wt n Cset`. -/
theorem authGMWBCRealCost_le_cap (wt : QueryWeights) {n : ℕ} (Cset : Finset (Fin n))
    (q : AuthGMWBCRealQ n) :
    authGMWBCRealCost wt Cset q ≤ authGMWBCRelayCap wt n Cset := by
  rcases q with _ | _ | ⟨j, _⟩
  · exact Nat.zero_le _
  · exact le_rfl
  · dsimp only [authGMWBCRealCost]
    refine Fin.cases (Nat.zero_le _) (Fin.cases (Nat.zero_le _) fun e => ?_) j
    have hn : 2 ≤ n := by
      match n with
      | 0 | 1 => exact Fin.elim0 e
      | _ + 2 => omega
    simp only [authGMWBCRelayCap, Fin.cases_succ, hn, ↓reduceIte]
    split_ifs <;> omega

private theorem real_le_authGMWBCRelayCap {n : ℕ} (wt : QueryWeights) (Cset : Finset (Fin n))
    (q : AuthGMWRealQ n) : wt.real Cset q ≤ authGMWBCRelayCap wt n Cset := by
  rcases q with _ | (nq | ⟨j, _⟩)
  · exact Nat.zero_le _
  · by_cases hu : Cset = Finset.univ
    · subst hu
      cases nq <;> simp [QueryWeights.real, authGMWBCRelayCap]
    · by_cases h1 : n = 1
      · subst h1
        have he : Cset = ∅ := Cset.eq_empty_or_nonempty.resolve_right fun ⟨i, hi⟩ =>
          hu (Finset.eq_univ_of_forall fun j => (Fin.eq_zero j).trans (Fin.eq_zero i).symm ▸ hi)
        subst he
        cases nq <;> simp only [QueryWeights.real, authGMWBCRelayCap, hu, Finset.notMem_empty,
          Finset.card_empty, Nat.zero_mul, Nat.zero_add, or_true, ↓reduceIte] <;> omega
      · by_cases he : Cset = ∅
        · subst he
          cases nq <;> simp [QueryWeights.real, authGMWBCRelayCap, hu, h1]
        · cases nq <;> simp only [QueryWeights.real, authGMWBCRelayCap, hu, h1, he, ↓reduceIte,
            false_or] <;> (try split_ifs) <;> omega
  · dsimp only [QueryWeights.real]
    refine Fin.cases (Nat.zero_le _) (fun e => ?_) j
    have hn : 2 ≤ n := by
      match n with
      | 0 | 1 => exact Fin.elim0 e
      | _ + 2 => omega
    simp only [authGMWBCRelayCap, Fin.cases_succ, hn, ↓reduceIte]
    split_ifs <;> omega

/-- Weighted per-activation cost bound for `authGMWSimWordOfBC 1 cap κ Cset`. -/
theorem isCostBounded_authGMWSimWordOfBC_one (wt : QueryWeights) (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin 1)) (q : AuthGMWBCRealQ 1)
    (s : (authGMWSimWordOfBC 1 cap κ Cset).State) :
    (((authGMWSimWordOfBC 1 cap κ Cset).handle q).run s).IsCostBounded
      (Sum.elim (fun _ => wt.coin) wt.ideal) (authGMWBCRealCost wt Cset q) := by
  let cP := Sum.elim (wt.ideal (n := 1)) (wt.real Cset)
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (Machine.isCostBounded_runFrom (cJ := cP) (fun pq st => ?_) ?_ s.2)
  · rcases pq with iq | rq
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (Sum.inr iq))
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (wt.isCostBounded_authGMWSimWord cap κ Cset rq st)
  · have hsim (rq : AuthGMWCompNetQ 1) : (relay1SimCall rq).IsCostBounded
        (Sum.elim (fun _ => wt.coin) cP) (wt.real Cset (.inr rq)) :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr (Sum.inr rq))))
    have hbk (bq : AuthGMWBackQ 1) : (relay1BackCall bq).IsCostBounded
        (Sum.elim (fun _ => wt.coin) cP) (wt.ideal (.inr bq)) :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (Sum.inr (Sum.inl (Sum.inr bq))))
    rcases q with _ | ((nq | ⟨_, _⟩) | ⟨j, sq⟩)
    · exact .pure _ _
    · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      dsimp only [relay1Outer, authGMWBCRealCost]
      cases nq.bcKey with
      | none =>
        cases privateRead? nq with
        | some _ => exact .pure _ _
        | none => exact (hsim (.outer nq)).bind_pure.mono (real_le_authGMWBCRelayCap wt Cset _)
      | some key =>
        dsimp only
        split_ifs with hg <;> try exact .pure _ _
        rcases key with _ | _ | ⟨_, w, _⟩ <;> try exact .pure _ _
        refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
        dsimp only [relay1OpenReady]
        cases (s.1.base.view 0).get (.openReady 0 w 0) with
        | some _ => exact .pure _ _
        | none =>
          have hu : Cset ≠ Finset.univ := fun h => hg.1 (h ▸ Finset.mem_univ _)
          refine ((hbk _).bind fun _ => (hbk _).bind fun _ => (hsim _).bind_pure).mono ?_
          simp only [QueryWeights.ideal, QueryWeights.real, authGMWBCRelayCap, hu, ↓reduceIte]
          split_ifs <;> omega
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ _)
    · refine Fin.cases (fun _ => .pure _ 0) (fun j' sq' => ?_) j sq
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hsim (.sub j' sq'))

/-- Weighted per-activation cost bound for `compSim (authGMWSimWord n cap) (authGMWBCRelay n cap)`
when `n ≠ 1`. -/
theorem isCostBounded_authGMWSimWordOfBC_ne_one {n : ℕ} (hn : n ≠ 1) (wt : QueryWeights)
    (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n)) (q : AuthGMWBCRealQ n)
    (s : (compSim (authGMWSimWord n cap) (authGMWBCRelay n cap) κ Cset).State) :
    (((compSim (authGMWSimWord n cap) (authGMWBCRelay n cap) κ Cset).handle q).run s).IsCostBounded
      (Sum.elim (fun _ => wt.coin) wt.ideal) (authGMWBCRealCost wt Cset q) := by
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (Machine.isCostBounded_runFrom (wt.isCostBounded_authGMWSimWord cap κ Cset) ?_ s.2)
  have hcall (rq : AuthGMWCompNetQ n) : (relayCall rq).IsCostBounded
      (Sum.elim (fun _ => wt.coin) (wt.real Cset)) (wt.real Cset (.inr rq)) :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr rq)))
  have hle (rq : AuthGMWCompNetQ n) := real_le_authGMWBCRelayCap wt Cset (.inr rq)
  rcases q with _ | ((nq | ⟨_, _⟩) | ⟨j, sq⟩)
  · exact .pure _ _
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    dsimp only [relayOuter, authGMWBCRealCost]
    cases nq.bcKey with
    | none =>
      dsimp only [relayPrivate]
      cases hpr : privateRead? nq with
      | none => exact (hcall (.outer nq)).bind_pure.mono (hle _)
      | some pr =>
        rcases pr with sk | ⟨_, w, r⟩ <;> dsimp only <;> split_ifs <;> try exact .pure _ _
        · cases (s.1.view sk.verifier).syncChallenge.lookup sk <;>
            cases (s.1.view sk.verifier).syncResponse.lookup sk <;> try exact .pure _ _
          have hnq : nq = .syncVerify sk := by cases nq <;> cases hpr; rfl
          subst hnq
          exact ((hcall _).bind fun _ => (hcall _).bind_pure).mono (by
            simpa only [QueryWeights.real, Nat.add_zero] using hle (.outer (.syncRespond sk false)))
        · have hsp : (relaySyncPeers Cset fun j => .startOpen j w r).IsCostBounded
              (Sum.elim (fun _ => wt.coin) (wt.real Cset)) 0 := by
            simpa only [Nat.mul_zero, relaySyncPeers] using
              isCostBounded_foldlM_corrupt Cset 0 _ fun j hj =>
                (hcall (.outer (.startOpen j w r))).bind_pure.mono (by simp [QueryWeights.real, hj])
          exact (hsp.bind fun _ => (hcall (.outer nq)).bind_pure).mono
            (by simpa only [Nat.zero_add] using hle _)
    | some key =>
      dsimp only
      split_ifs with hg <;> try exact .pure _ _
      have hu : Cset ≠ Finset.univ := fun h => hg.1 (h ▸ Finset.mem_univ _)
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      dsimp only [relayEstablish]
      cases (s.1.view key.sender).get key <;> dsimp only <;> try exact .pure _ _
      split_ifs <;> try exact .pure _ _
      rcases key with _ | _ | ⟨i, _, r⟩ <;> dsimp only
      · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hcall _)).mono (hle _)
      · refine ((hcall _).bind fun _ =>
          (OracleComp.isCostBounded_map_iff _ _ _).mpr (hcall _)).mono ?_
        simp only [QueryWeights.real, authGMWBCRelayCap, hu, hn, ↓reduceIte]
        split_ifs <;> omega
      · cases openProbe? i r <;> try exact .pure _ _
        refine ((hcall _).bind fun _ => (hcall _).bind_pure).mono ?_
        simp only [QueryWeights.real, authGMWBCRelayCap, hu, hn, ↓reduceIte, Fin.cases_succ]
        split_ifs <;> omega
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ _)
  · refine Fin.cases (fun _ => .pure _ 0) (fun j' sq' => ?_) j sq
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hcall (.sub j' sq'))

/-- Unified weighted per-activation cost bound for `authGMWSimWordOfBC n cap κ Cset` for all
`n : ℕ`. -/
theorem isCostBounded_authGMWSimWordOfBC {n : ℕ} (wt : QueryWeights) (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (q : AuthGMWBCRealQ n)
    (s : (authGMWSimWordOfBC n cap κ Cset).State) :
    (((authGMWSimWordOfBC n cap κ Cset).handle q).run s).IsCostBounded
      (Sum.elim (fun _ => wt.coin) wt.ideal) (authGMWBCRealCost wt Cset q) :=
  match n with
  | 0 => isCostBounded_authGMWSimWordOfBC_ne_one (by decide) wt cap κ Cset q s
  | 1 => isCostBounded_authGMWSimWordOfBC_one wt cap κ Cset q s
  | _ + 2 => isCostBounded_authGMWSimWordOfBC_ne_one (by omega) wt cap κ Cset q s

/-- Every activation of `authGMWSimWordOfBC n cap κ Cset` makes at most
`authGMWSimWordOfBCExtBudget n Cset` external ideal-network queries (all `n : ℕ`, `cap`, `κ`,
`Cset`). -/
theorem authGMWSimWordOfBC_isExtQueryBounded (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) :
    (authGMWSimWordOfBC n cap κ Cset).IsExtQueryBounded (authGMWSimWordOfBCExtBudget n Cset) := by
  intro q s
  let wt : QueryWeights := ⟨0, 1, 1, 1, 1, 1, 1⟩
  have hid : wt.ideal (n := n) = fun _ => 1 := funext fun
    | .inl (_, x) => by cases x <;> rfl
    | .inr bq => by cases bq <;> rfl
  have h := (isCostBounded_authGMWSimWordOfBC wt cap κ Cset q s).mono
    (authGMWBCRealCost_le_cap wt Cset q)
  rw [hid] at h
  refine h.mono ?_
  simp only [authGMWBCRelayCap, authGMWSimWordOfBCExtBudget, wt, Nat.mul_one, Nat.mul_zero]
  split_ifs <;> omega

/-! ### Total-call budget for outer hybrids composed with `authGMWWordProtocolOfBC` -/

/-- Composing any outer hybrid protocol `H` whose initialization and party/network handlers draw
zero private coins with `authGMWWordProtocolOfBC n cap` inherits the constant-in-`κ` total-call
budget `authGMWBCProtocolBudget n`, because `authGMWHybridWordOfBC`'s party handler is pure. -/
theorem isBounded_compose_authGMWWordProtocolOfBC {n : ℕ} {In Out NetQ NetR : Type}
    (H : HybridProtocol n In Out NetQ NetR (AuthGMWInput n) AuthGMWOutput) (cap : ℕ → ℕ)
    (κ : ℕ) (Cset : Finset (Fin n))
    (hInit : ((H κ Cset).init).IsQueryBounded 0)
    (hParty : ∀ p s, (((H κ Cset).handle (.inl p)).run s).IsCostBounded
      (Sum.elim (fun _ => 1) fun _ => 0) 0)
    (hNet : ∀ nq s, (((H κ Cset).handle (.inr nq)).run s).IsCostBounded
      (Sum.elim (fun _ => 1) fun _ => 0) 0) :
    (compose H (authGMWWordProtocolOfBC n cap) κ Cset).IsBounded
      (authGMWBCProtocolBudget n) := by
  let sub := authGMWWordProtocolOfBC n cap κ Cset
  have hsub : sub.IsBounded (authGMWBCProtocolBudget n) := by
    simpa only [Polynomial.eval_C] using authGMWWordProtocolOfBC_polyBounded n cap κ Cset
  have hrout := isBounded_routeCorrupt Cset hsub
  have hinit : (compose H (authGMWWordProtocolOfBC n cap) κ Cset).init.IsQueryBounded
      (authGMWBCProtocolBudget n) := by
    simp only [compose, Machine.comp, hybridWrap, hybridWrapWith, corruptRouter]
    exact (hsub.1.bind fun _ => hInit.bind_pure).mono (Nat.add_zero _).le
  refine ⟨hinit, fun q ⟨sH, sP⟩ => ?_⟩
  let cSub : (Fin n × AuthGMWInput n) ⊕ AuthGMWBCRealQ n → ℕ :=
    Sum.elim (fun _ => 0) (fun _ => authGMWBCProtocolBudget n)
  have hM : ∀ u st, (((corruptRouter Cset sub).handle u).run st).IsCostBounded
      (Sum.elim (fun _ => 1) fun _ => 1) (cSub u) := fun u st => by
    rcases u with ⟨i, x⟩ | rq
    · by_cases hi : i ∈ Cset
      · rw [corruptRouter_handle_inl_of_mem _ _ hi]
        exact .pure _ 0
      · rw [corruptRouter_handle_inl_of_notMem _ _ hi]
        rcases st with ⟨sB, sS⟩
        simp only [sub, authGMWWordProtocolOfBC, composeHetFamily, pkgComposeHetFamily,
          Machine.comp, pkgMultiHybridWrap, authGMWHybridWordOfBC, StateT.run, hi, ↓reduceIte,
          liftHetMultiParty]
        exact .pure _ 0
    · exact (hrout.2 (.inr rq) st).of_le fun | .inl _ => le_rfl
  refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (Machine.isCostBounded_runFrom (M := corruptRouter Cset sub) (cJ := cSub) hM ?_ sP)).of_le
    fun | .inl _ => le_rfl
  rcases q with p | (nq | rq)
  · dsimp only [hybridWrap, hybridWrapWith, StateT.run, liftParty]
    exact (OracleComp.IsCostBounded.interpret (cost := Sum.elim (fun _ => 1) fun _ => 0) (fun
      | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
      | .inr p' => OracleComp.IsCostBounded.query (Sum.inr (Sum.inl p'))) (hParty p sH)).mono
      (Nat.zero_le _)
  · dsimp only [hybridWrap, hybridWrapWith, StateT.run, liftParty]
    let sH' : (H κ Cset).State := sH
    refine (OracleComp.IsCostBounded.interpret (cost := Sum.elim (fun _ => 1) fun _ => 0) (fun
      | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
      | .inr p' => OracleComp.IsCostBounded.query (Sum.inr (Sum.inl p'))) ?_).mono
      (Nat.zero_le _)
    change (((Sum.inl (β := AuthGMWBCRealR n)) <$>
      (H κ Cset).handle (.inr nq)).run sH').IsCostBounded _ _
    rw [StateT.run_map]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hNet nq sH')
  · exact (OracleComp.isCostBounded_run_lift_map sH).mpr
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr rq)))

/-! ### Outer-query reductions and pre-state witnesses for `authGMWSimWordOfBC` -/

/-- For `n = m + 2` parties, on a private outer query (`nq.bcKey = none`, `privateRead? nq = none`),
`authGMWSimWordOfBC` leaves the broadcast relay state unchanged and delegates directly to
`simNetWord`. -/
theorem authGMWSimWordOfBC_handle_private {m : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin (m + 2))) {nq : AuthGMWNetQ (m + 2)}
    (hbk : nq.bcKey = none) (hpr : privateRead? nq = none)
    (sR : AuthGMWBCRelayState (m + 2)) (sAG : AuthGMWSimWordState (m + 2)) :
    ((authGMWSimWordOfBC (m + 2) cap κ Cset).handle (.inr (.outer (.step nq)))).run (sR, sAG) =
      (fun res => (Sum.inr (Sum.inl AuthGMWNetR.ack), (sR, res.2))) <$>
        simNetWord κ (cap κ) Cset nq sAG := by
  change ((compSim (authGMWSimWord (m + 2) cap) (authGMWBCRelay (m + 2) cap) κ Cset).handle
    (.inr (.outer (.step nq)))).run (sR, sAG) = _
  dsimp only [compSim, Machine.comp, authGMWBCRelay, relayOuter, StateT.run]
  rw [hbk]
  dsimp only [relayPrivate]
  rw [hpr]
  simp only [relayCall, bind_pure_comp, Functor.map_map, Machine.runFrom_map,
    Machine.runFrom_query, authGMWSimWord, handleWord, StateT.run]
  rfl

/-- At `n = 1, Cset = ∅`, when `w < cap κ` and `(sR.base.view 0).get (.openReady 0 w 0) = none`,
`authGMWSimWordOfBC 1` on `.step (.startOpen 0 w 0)` issues `queryWire w (.gate (.const false))`
and `queryOpen w 0`, updates `sR`, and runs `simStartOpenWord`. -/
theorem authGMWSimWordOfBC_one_startOpen (cap : ℕ → ℕ) {κ w : ℕ} (hw : w < cap κ)
    (sR : Relay1State) (hv : (sR.base.view 0).get (.openReady 0 w 0) = none)
    (sAG : AuthGMWSimWordState 1) :
    let upd (a₁ a₂ : RoutedNetR AuthGMWOutput (AuthGMWBackR 1)) : Relay1State :=
      let rw0 := match a₁ with | .inr r => r | _ => .ack
      let ro0 := match a₂ with | .inr r => r | _ => .ack
      { sR with
        base := (if sR.zeroInit && backWireDefined rw0 && backOpenVoted ro0 then some true
          else none).elim sR.base fun b => emit κ (cap κ) (.openReady 0 w 0) b sR.base }
    ((authGMWSimWordOfBC 1 cap κ ∅).handle (.inr (.outer (.step (.startOpen 0 w 0))))).run
        (sR, sAG) =
      queryNet (.inr (.queryWire w (.gate (.const false)))) >>= fun a₁ =>
        queryNet (.inr (.queryOpen w 0)) >>= fun a₂ =>
          (fun sAG' => (Sum.inr (Sum.inl AuthGMWNetR.ack), (upd a₁ a₂, sAG'))) <$>
            simStartOpenWord κ (cap κ) ∅ 0 w 0 sAG := by
  intro upd
  change ((compSim (peekSim (authGMWSimWord 1 cap)) (relayOne cap) κ ∅).handle
    (.inr (.outer (.step (.startOpen 0 w 0))))).run (sR, sAG) = _
  dsimp only [compSim, Machine.comp, relayOne, relay1Outer, AuthGMWNetQ.bcKey,
    AuthGMWBCKey.sender, AuthGMWBCKey.valid, StateT.run, relay1OpenReady, relay1BackCall,
    relay1SimCall, peekSim, authGMWSimWord, handleWord, simNetWord]
  simp only [Finset.notMem_empty, not_false_eq_true, decide_eq_true hw, and_self, ↓reduceIte, hv,
    queryNet, Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query, StateT.run,
    bind_map_left, map_bind, bind_pure_comp, Functor.map_map, upd]
  refine bind_congr fun a₁ => bind_congr fun a₂ => ?_
  cases a₁ <;> cases a₂ <;> rfl

/-- Specialization of `authGMWSimWordOfBC_one_startOpen` to `{ base := { bc := bc } }` at `w = 0`,
where `zeroInit = false` leaves the relay state unchanged. -/
theorem authGMWSimWordOfBC_one_startOpen_zero (cap : ℕ → ℕ) {κ : ℕ} (h0 : 0 < cap κ)
    (bc : MultiBCState 1) (sAG : AuthGMWSimWordState 1) :
    ((authGMWSimWordOfBC 1 cap κ ∅).handle (.inr (.outer (.step (.startOpen 0 0 0))))).run
        ({ base := { bc := bc } }, sAG) =
      AuthGMWSim.qIdealBack (.queryWire 0 (.gate (.const false))) >>= fun _ =>
        AuthGMWSim.qIdealBack (.queryOpen 0 0) >>= fun _ =>
          (fun sAG' => (Sum.inr (Sum.inl AuthGMWNetR.ack), ({ base := { bc := bc } }, sAG'))) <$>
            simStartOpenWord κ (cap κ) ∅ 0 0 0 sAG := by
  refine (authGMWSimWordOfBC_one_startOpen cap h0 { base := { bc := bc } } rfl sAG).trans ?_
  simp only [AuthGMWSim.qIdealBack, bind_assoc, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Option.elim_none]
  refine bind_congr fun a₁ => ?_
  cases a₁ <;> simp only [pure_bind] <;> refine bind_congr fun a₂ => ?_ <;>
    cases a₂ <;> simp only [pure_bind] <;> rfl

/-- For every `m` and proper corruption set `C' ≠ Finset.univ`, `authGMWSimWordOfBC` on
`.step .abort` delegates directly to `simAbortWord`. -/
theorem authGMWSimWordOfBC_handle_abort {m : ℕ} (cap : ℕ → ℕ) (κ : ℕ) {C' : Finset (Fin m)}
    (hC' : C' ≠ Finset.univ) (sBC : (authGMWSimWordOfBC m cap κ C').State) :
    ∃ (upd : AuthGMWSimWordState m → (authGMWSimWordOfBC m cap κ C').State)
      (sAG : AuthGMWSimWordState m),
      ((authGMWSimWordOfBC m cap κ C').handle (.inr (.outer (.step .abort)))).run sBC =
        (fun s' => (Sum.inr (Sum.inl AuthGMWNetR.ack), upd s')) <$> simAbortWord C' sAG := by
  rcases m with _ | _ | _
  · exact absurd (Finset.eq_univ_of_forall fun i => i.elim0) hC'
  · rcases sBC with ⟨sR, sAG⟩
    refine ⟨fun s' => (sR, s'), sAG, ?_⟩
    change ((compSim (peekSim (authGMWSimWord 1 cap)) (relayOne cap) κ C').handle
      (.inr (.outer (.step .abort)))).run (sR, sAG) = _
    dsimp only [compSim, Machine.comp, relayOne, relay1Outer, AuthGMWNetQ.bcKey, privateRead?,
      isInitZero, relay1SimCall, StateT.run]
    simp only [Bool.false_and, Bool.or_false, bind_pure_comp, Functor.map_map]
    rw [Machine.runFrom_map, Machine.runFrom_query]
    dsimp only [peekSim, authGMWSimWord, handleWord, simNetWord, StateT.run]
    simp only [Functor.map_map]
    rfl
  · rcases sBC with ⟨sR, sAG⟩
    refine ⟨fun s' => (sR, s'), sAG,
      (authGMWSimWordOfBC_handle_private cap κ C' rfl rfl sR sAG).trans ?_⟩
    simp only [simNetWord, Functor.map_map]
    rfl

/-- Pre-state witness for `authGMWSimWordOfBC (m + 2)` on `.step (.sendOpen h₀ w r)`: triggers
`forCorrupt Cset (openTo w r)`, `deliverOpen w r`, and `queryOpen w`. -/
theorem exists_sendOpen_authGMWSimWordOfBC {m : ℕ} (cap : ℕ → ℕ) (κ w : ℕ) (hw : w < cap κ)
    {Cset : Finset (Fin (m + 2))} {r : Fin (m + 2)} (hr : r ∈ Cset) (hneU : Cset ≠ Finset.univ) :
    ∃ h₀ sBC f, ((authGMWSimWordOfBC (m + 2) cap κ Cset).handle
        (.inr (.outer (.step (.sendOpen h₀ w r))))).run sBC =
      forCorrupt Cset (fun _ => .openTo w r) >>= fun _ =>
        AuthGMWSim.qIdealBack (.deliverOpen w r) >>= fun _ =>
          AuthGMWSim.qIdealParty r (.queryOpen w) >>= f := by
  have hH : (Finset.univ \ Cset).Nonempty := Finset.sdiff_nonempty.mpr fun hs =>
    hneU (Finset.eq_univ_of_forall fun i => hs (Finset.mem_univ i))
  let h₀ := (Finset.univ \ Cset).min' hH
  have hh₀ : h₀ ∉ Cset := (Finset.mem_sdiff.mp (Finset.min'_mem _ hH)).2
  have hne : h₀ ≠ r := fun he => hh₀ (he ▸ hr)
  let mId := mpGMWMulId κ w (.pad (pairRoleOf r h₀))
  let pub0 : PubState (m + 2) := { openReady := (List.finRange (m + 2)).map fun j => (j, w, r) }
  have hallO : allOpenStarted pub0 w r = true := by simp [allOpenStarted, pub0]
  let sAG : AuthGMWSimWordState (m + 2) := { AuthGMWSimWordState.init (m + 2) κ (cap κ) Cset with
    st := { party := fun _ => { openSt := { openStarted := [(w, r)] } }, pub := pub0 }
    hm := fun _ => witnessPadHM mId [] }
  have hsync : (authGMWSimWord (m + 2) cap κ Cset).runFrom
      (relaySyncPeers Cset fun j => .startOpen j w r) sAG = pure ((), sAG) := by
    by_contra hbad
    refine (peel_foldlM_corrupt (k := 0) Cset
      (fun p _ => (authGMWSimWord (m + 2) cap κ Cset).runFrom p sAG ≠ pure ((), sAG))
      (fun j => relayCall (.outer (.startOpen j w r)) >>= fun _ => pure ())
      (fun j hj {_} _ hm => ⟨Nat.zero_le _, by
        simpa only [relayCall, bind_assoc, bind_map_left, pure_bind, Machine.runFrom_bind,
          Machine.runFrom_query, authGMWSimWord, handleWord, simNetWord, simStartOpenWord,
          StateT.run, sAG, hj, ↓reduceIte, show pub0.openReady.contains (j, w, r) = true by
            simp [pub0], Bool.not_true, Bool.and_false, Bool.false_eq_true, map_pure] using hm⟩)
      pure (b := 0) (by simpa only [relaySyncPeers, bind_pure] using hbad)).2 rfl
  refine ⟨h₀, (⟨MultiBCState.init 0 1 Cset, fun _ => pub0⟩, sAG), ?_⟩
  change ∃ f, ((compSim (authGMWSimWord (m + 2) cap) (authGMWBCRelay (m + 2) cap) κ Cset).handle
    (.inr (.outer (.step (.sendOpen h₀ w r))))).run
    (⟨MultiBCState.init 0 1 Cset, fun _ => pub0⟩, sAG) = _
  dsimp only [compSim, Machine.comp, authGMWBCRelay, authGMWSimWord, relayOuter,
    AuthGMWNetQ.bcKey, relayPrivate, privateRead?, StateT.run] at hsync ⊢
  rw [ite_eq_left ⟨hh₀, hallO⟩, Machine.runFrom_map, Machine.runFrom_bind, hsync, pure_bind]
  simp only [relayCall, bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query, handleWord,
    simNetWord, simSendOpenWord, StateT.run, ne_eq, hne, not_false_eq_true, hh₀, ↓reduceIte, sAG,
    decide_eq_true hw, Bool.not_false, List.contains_cons, beq_self_eq_true, Bool.true_or,
    List.contains_nil, hallO, Bool.and_self, pairReply_witnessPadHM_mul mId [] hne,
    show isPivot Cset h₀ = true by simp [isPivot, pivot?, hH, h₀], hr, mId, map_bind]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  exact ⟨_, rfl⟩

end Cslib.Crypto.Protocols.UC

end
