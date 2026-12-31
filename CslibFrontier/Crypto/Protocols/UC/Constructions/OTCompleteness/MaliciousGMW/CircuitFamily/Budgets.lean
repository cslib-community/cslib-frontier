/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.QueryBounds
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Simulator
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith

/-!
# Per-Query External-Query Budgets for the Circuit-Family Malicious GMW Simulator

Original library infrastructure (no cited external theorem) supporting `#1212` and `#5285`:
per-query external-query weights and bounds for the `n`-party uniform straight-line simulator
`maliciousGMWCircuitFamilySim`, together with the single-query `liftSubNet` unfolding and
`DenseAuthState` pre-state helpers shared by downstream `UC.TypedPush` budget and sharpness proofs
(such as `RandSFE.TypedPushOfBitOT.Budgets` and `TypedPushPolyTimeSFETwoParty.Budgets`).

## Model and scope

Every statement holds for every `n : ℕ` (including `n = 0`), every static corruption set
`Cset : Finset (Fin n)`, every security parameter `κ`, arbitrary width schedules and circuit
families, and arbitrary `DenseAuthState n` pre-states (not claimed reachable from `init`), with no
computational hardness assumptions, in this library's static-corruption, pull-based UC model (not
interactive Turing machine UC [Canetti2020]).

Unlike the uniform `n + 2` bound `isQueryBounded_maliciousGMWCircuitFamilySimHandle` in
`CircuitFamily.Simulator`, `gmwFamilyRealCost` assigns `0` to outer-port and `Unit`-channel queries
and to every query when `Cset = Finset.univ`, `1` to ordinary `fAuthGMW` queries, `2` to
corrupted-party `queryOpen` and backdoor `abort`, and `Cset.card + 2` to `deliverOpen`. The
underlying `authGMWIdealCost` is left unguarded at `Cset = Finset.univ` so callers bounding inner
authenticated-GMW simulators can reuse it without case-splitting on full corruption.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMWIdealCost`: unguarded per-query ideal-SFE weight of a routed
  `fAuthGMW` query.
* `Cslib.Crypto.Protocols.UC.gmwFamilyRealCost`: per-query external-query budget of
  `maliciousGMWCircuitFamilySim`, collapsing to `0` on outer ports and at `Cset = Finset.univ`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilySimExtBound`: shared worst-case per-activation
  external-query budget (`0` at `Finset.univ`, `2` at `∅`, `2 * Cset.card + 4` otherwise).
* `Cslib.Crypto.Protocols.UC.gmwWeights`: `AuthGMWSimWordState.QueryWeights` profile matching
  `authGMWIdealCost Cset` with caller-supplied private-coin weight `coin`.
* `Cslib.Crypto.Protocols.UC.witnessDenseWith`, `Cslib.Crypto.Protocols.UC.witnessDense`: explicit
  `DenseAuthState n` pre-states for sharpness proofs.

## Main results

* `Cslib.Crypto.Protocols.UC.gmwWeights_ideal_eq`,
  `Cslib.Crypto.Protocols.UC.gmwFamilyRealCost_le_gmwWeights`: exact identity between
  `(gmwWeights coin Cset).ideal` and `authGMWIdealCost Cset`, and dominance over
  `gmwFamilyRealCost`.
* `Cslib.Crypto.Protocols.UC.isCostBounded_gmwFamilySim`,
  `Cslib.Crypto.Protocols.UC.isCostBounded_gmwFamilySim_coin`: each activation of
  `maliciousGMWCircuitFamilySim` on `q` issues at most `gmwFamilyRealCost Cset q` external queries
  (and `0` private coins).
* `Cslib.Crypto.Protocols.UC.runFrom_gmw_query_bind`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilySim_handle_abort`,
  `Cslib.Crypto.Protocols.UC.gmw_runFrom_back`: single-query, abort-handler, and one-backdoor-query
  peeling through `maliciousGMWCircuitFamilySim`.
* `Cslib.Crypto.Protocols.UC.setRow_getD_self`, `Cslib.Crypto.Protocols.UC.setRow_update_getD_self`:
  row-update lookup lemmas for `DenseAuthState.setRow`.
* `Cslib.Crypto.Protocols.UC.witnessDenseWith_valid`,
  `Cslib.Crypto.Protocols.UC.witnessDense_valid`: capacity validity of `witnessDenseWith` and
  `witnessDense`.
* `Cslib.Crypto.Protocols.UC.DenseAuthState.syncHonest_false_eq`: `DenseAuthState.syncHonest` is the
  identity on `Valid M` states when no party has submitted.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC simulation
  and hybrid composition, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits

/-- Unguarded ideal-SFE query weight of one routed `fAuthGMW` query answered by
`maliciousGMWCircuitFamilySim` when at least one party is honest (`2` for corrupted-party
`queryOpen` and backdoor `abort`, `Cset.card + 2` for `deliverOpen`, and `1` otherwise). Under full
corruption `Cset = Finset.univ`, `gmwFamilyRealCost` collapses the weight to `0`. -/
@[expose] def authGMWIdealCost {n : ℕ} (Cset : Finset (Fin n)) :
    RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n) → ℕ
  | .inl (_, .queryOpen _) => 2
  | .inl (_, _) => 1
  | .inr .abort => 2
  | .inr (.deliverOpen _ _) => Cset.card + 2
  | .inr _ => 1

/-- Per-query external-query budget of `maliciousGMWCircuitFamilySim` at static corruption set
`Cset`: `0` on outer-party and outer `Unit`-channel queries and whenever `Cset = Finset.univ`, and
`authGMWIdealCost Cset q` on forwarded `fAuthGMW` queries otherwise. -/
@[expose] def gmwFamilyRealCost {n : ℕ} (Cset : Finset (Fin n)) : GMWCircuitFamilyRealQ n → ℕ
  | .inr (.inr q) => if Cset = Finset.univ then 0 else authGMWIdealCost Cset q
  | _ => 0

/-- Shared worst-case per-activation external-query budget for `maliciousGMWCircuitFamilySim`
composed over authenticated GMW simulators (e.g. `OfHCom2`, `OfHCom2OT`, `OfBitOT`) at static
corruption set `Cset`: `0` under full corruption (including `n = 0`), `2` when `Cset = ∅` and
`n ≥ 1`, and `2 * Cset.card + 4` under partial corruption. -/
@[expose] def maliciousGMWCircuitFamilySimExtBound {n : ℕ} (Cset : Finset (Fin n)) : ℕ :=
  if Cset = Finset.univ then 0 else if Cset = ∅ then 2 else 2 * Cset.card + 4

/-- `AuthGMWSimWordState.QueryWeights` profile matching `authGMWIdealCost Cset` with private-coin
weight `coin`. -/
@[expose] def gmwWeights {n : ℕ} (coin : ℕ) (Cset : Finset (Fin n)) :
    AuthGMWSimWordState.QueryWeights where
  coin := coin
  vote := 1
  partyQueryOpen := 2
  backQuery := 1
  deliverWire := 1
  deliverOpen := Cset.card + 2
  abort := 2

/-- The ideal-network cost induced by `gmwWeights coin Cset` equals `authGMWIdealCost Cset`. -/
theorem gmwWeights_ideal_eq {n : ℕ} (coin : ℕ) (Cset : Finset (Fin n)) :
    (gmwWeights coin Cset).ideal = authGMWIdealCost Cset := by
  funext q
  rcases q with ⟨_, x⟩ | bq
  · cases x <;> rfl
  · cases bq <;> rfl

/-- `gmwFamilyRealCost Cset` on forwarded `fAuthGMW` queries is bounded above by
`(gmwWeights coin Cset).ideal`. -/
theorem gmwFamilyRealCost_le_gmwWeights {n : ℕ} (coin : ℕ) (Cset : Finset (Fin n))
    (q : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n)) :
    gmwFamilyRealCost Cset (.inr (.inr q)) ≤ (gmwWeights coin Cset).ideal q := by
  rw [gmwWeights_ideal_eq]
  dsimp only [gmwFamilyRealCost]
  split_ifs <;> omega

private theorem isQueryBounded_gmwFamilyFlushCorrupt {n : ℕ} (wIn : ℕ) (Cset : Finset (Fin n))
    (s : DenseAuthState n) :
    ProbOracleComp.IsQueryBounded (gmwFamilyFlushCorrupt wIn Cset s) Cset.card := by
  have hlen : ((List.finRange n).filter fun c => decide (c ∈ Cset)).length = Cset.card := by
    have h : (Finset.univ.filter (· ∈ Cset)).card = Cset.card := by simp
    rwa [Finset.card_def, Finset.filter_val,
      show (Finset.univ : Finset (Fin n)).val = ↑(List.finRange n) from rfl,
      Multiset.filter_coe, Multiset.coe_card] at h
  have hfl := List.foldlM_filter (p := fun c : Fin n => decide (c ∈ Cset))
    (g := fun (_ : Unit) c => do
      let _ ← queryNet (NetQ := GMWCircuitFamilyIdealQ n) (NetR := GMWCircuitFamilyIdealR n)
        (.inl (c, .input (gmwFamilyExtractInput wIn s c)))
      pure ()) (l := List.finRange n) (init := ())
  simp only [decide_eq_true_eq] at hfl
  rw [gmwFamilyFlushCorrupt, ← hfl, ← hlen, ← Nat.mul_one ((List.finRange n).filter _).length]
  exact OracleComp.IsCostBounded.foldlM
    (fun _ _ => (ProbOracleComp.IsQueryBounded.query _).bind_pure) () _

/-- Each activation of `maliciousGMWCircuitFamilySim` on `q` issues at most
`gmwFamilyRealCost Cset q` external ideal-network queries, for every `n`, width schedule, circuit
family, `κ`, corruption set `Cset` (including `Cset = Finset.univ`, where the bound is `0`), and
pre-state `s`. -/
theorem isCostBounded_gmwFamilySim {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (q : GMWCircuitFamilyRealQ n) (s : DenseAuthState n) :
    ProbOracleComp.IsQueryBounded
      (((maliciousGMWCircuitFamilySim n wIn wOut C κ Cset).handle q).run s)
      (gmwFamilyRealCost Cset q) := by
  have hpoll : ProbOracleComp.IsQueryBounded (gmwFamilyPollSubmitted n) 1 :=
    (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun r => by
      rcases r with _ | (_ | _) <;> exact .pure _ 0
  rcases q with _ | ⟨⟩ | aq
  · exact .pure _ 0
  · exact .pure _ 0
  by_cases hU : Cset = Finset.univ
  · rcases aq with ⟨i, x⟩ | bq <;>
      simp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run, hU,
        ↓reduceIte] <;> exact .pure _ _
  rcases aq with ⟨i, x⟩ | bq <;>
    simp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run, hU,
      ↓reduceIte, gmwFamilyRealCost, authGMWIdealCost]
  · split_ifs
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
  · cases bq with
    | abort =>
      refine hpoll.bind (m := 1) fun _ => ?_
      dsimp only
      split_ifs
      · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
      · exact .pure _ 1
    | deliverOpen _ _ =>
      refine (hpoll.bind (m := Cset.card + 1) fun _ => OracleComp.IsCostBounded.bind_pure ?_).mono
        (show 1 + (Cset.card + 1) ≤ Cset.card + 2 by omega)
      dsimp only [gmwFamilyDeliverOpenSync]
      split_ifs
      · exact (isQueryBounded_gmwFamilyFlushCorrupt _ Cset _).bind fun _ =>
          (ProbOracleComp.IsQueryBounded.query _).bind_pure
      · exact (isQueryBounded_gmwFamilyFlushCorrupt _ Cset _).bind fun _ => .pure _ 1
      · exact .pure _ _
    | _ => exact hpoll.bind_zero_right fun _ => .pure _ 0

/-- Because `maliciousGMWCircuitFamilySim` draws no private coins, `isCostBounded_gmwFamilySim`
holds for any private-coin weight `coin : ℕ`. -/
theorem isCostBounded_gmwFamilySim_coin {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (coin κ : ℕ) (Cset : Finset (Fin n)) (q : GMWCircuitFamilyRealQ n) (s : DenseAuthState n) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => coin) fun _ => 1)
      (((maliciousGMWCircuitFamilySim n wIn wOut C κ Cset).handle q).run s)
      (gmwFamilyRealCost Cset q) := by
  have hdet := queriesSatisfy_maliciousGMWCircuitFamilySimHandle n wIn wOut C κ Cset q s
  have hb := isCostBounded_gmwFamilySim wIn wOut C κ Cset q s
  change OracleComp.QueriesSatisfy _
    (((maliciousGMWCircuitFamilySim n wIn wOut C κ Cset).handle q).run s) at hdet
  generalize ((maliciousGMWCircuitFamilySim n wIn wOut C κ Cset).handle q).run s = p at hdet hb
  generalize gmwFamilyRealCost Cset q = b at hb
  induction p generalizing b with
  | pure _ => exact .pure _ _
  | liftBind iq _ ih =>
    obtain ⟨hq, hkd⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hdet
    obtain ⟨hc, hkb⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hb
    rcases iq with _ | _
    · exact hq.elim
    · exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨hc, fun r => ih r (hkd r) _ (hkb r)⟩

/-- Peel one `liftSubNet`-embedded `queryNet` call through `maliciousGMWCircuitFamilySim`. -/
theorem runFrom_gmw_query_bind {n : ℕ} {α : Type} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (q : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
    (k : RoutedNetR AuthGMWOutput (AuthGMWBackR n) →
      ProbOracleComp (netSpec (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
        (RoutedNetR AuthGMWOutput (AuthGMWBackR n))) α)
    (s : DenseAuthState n) :
    (maliciousGMWCircuitFamilySim n wIn wOut C κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) (queryNet q >>= k)) s =
      ((maliciousGMWCircuitFamilySim n wIn wOut C κ Cset).handle (.inr (.inr q))).run s >>=
        fun p => (maliciousGMWCircuitFamilySim n wIn wOut C κ Cset).runFrom
          (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit) (k (subReply p.1))) p.2 :=
  rfl

/-- Unfolding of `maliciousGMWCircuitFamilySim` on backdoor `.abort` when `Cset ≠ Finset.univ`:
polls `.inr .query`, syncs honest inputs, and if `Cset.Nonempty` issues `.inr .abort` and marks
`aborted := true`. -/
theorem maliciousGMWCircuitFamilySim_handle_abort {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ) (sD : DenseAuthState n) :
    let M := gmwCodeCap n (wIn κ) (C κ).code
    ((maliciousGMWCircuitFamilySim n wIn wOut C κ Cset).handle (.inr (.inr (.inr .abort)))).run
        sD =
      queryNet (.inr .query) >>= fun r₁ =>
        let sub := match r₁ with | .inr (.status st) => st.submitted | _ => fun _ => false
        let s₁ := (sD.normalizeCap M).syncHonest M (wIn κ) (gmwCodeWireSpec n (wIn κ) (C κ).code)
          (gmwCodePartyOpenWires n (wIn κ) (C κ).code) Cset sub
        if Cset.Nonempty then
          queryNet (.inr .abort) >>= fun _ =>
            pure (.inr (.inr (.inr .ack)), { s₁ with aborted := true })
        else pure (.inr (.inr (.inr .ack)), s₁) := by
  intro M
  dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run,
    gmwFamilyPollSubmitted]
  rw [ite_eq_right hneU, bind_assoc]
  refine congrArg _ (funext fun r₁ => ?_)
  rcases r₁ with _ | (_ | _) <;> rw [pure_bind]

/-- One-backdoor-query reduction through `maliciousGMWCircuitFamilySim`: when `Cset ≠ Finset.univ`
and any `.deliverOpen` occurs at `Cset = ∅` (so no corrupted-input flush is emitted), peeling
`queryNet (.inr bq) >>= k` polls `.inr .query`, issues at most one follow-up `SFEBackdoor` query,
and resumes `k (.inr br)`. -/
theorem gmw_runFrom_back {n : ℕ} {α : Type} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ)
    {bq : AuthGMWBackQ n} (hnoFlush : ∀ w r, bq = .deliverOpen w r → Cset = ∅)
    (k : RoutedNetR AuthGMWOutput (AuthGMWBackR n) →
      ProbOracleComp (netSpec (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
        (RoutedNetR AuthGMWOutput (AuthGMWBackR n))) α)
    (sD : DenseAuthState n) :
    let M := gmwCodeCap n (wIn κ) (C κ).code
    let step (s₁ : DenseAuthState n) :
        Option (SFEBackdoor n) × AuthGMWBackR n × DenseAuthState n :=
      match bq with
      | .abort =>
        if Cset.Nonempty then (some .abort, .ack, { s₁ with aborted := true })
        else (none, .ack, s₁)
      | .deliverOpen w r =>
        let s₂ := (s₁.stepBackdoor M (.deliverOpen w r)).2
        let go := (s₂.opened.getD w (fun _ => false) r && !s₁.opened.getD w (fun _ => false) r) &&
          (gmwCodePartyOpenWires n (wIn κ) (C κ).code r).all
            (fun u => s₂.opened.toArray.getD u (fun _ => false) r)
        (if go then some (.deliver r) else none, .ack, s₂)
      | _ => (none, s₁.stepBackdoor M bq)
    (maliciousGMWCircuitFamilySim n wIn wOut C κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) (queryNet (.inr bq) >>= k)) sD =
      queryNet (.inr .query) >>= fun r₁ =>
        let sub := match r₁ with | .inr (.status st) => st.submitted | _ => fun _ => false
        let s₁ := (sD.normalizeCap M).syncHonest M (wIn κ) (gmwCodeWireSpec n (wIn κ) (C κ).code)
          (gmwCodePartyOpenWires n (wIn κ) (C κ).code) Cset sub
        match step s₁ with
        | (none, br, s₂) =>
          (maliciousGMWCircuitFamilySim n wIn wOut C κ Cset).runFrom
            (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
              (NetQ := Unit) (NetR := Unit) (k (.inr br))) s₂
        | (some bd, br, s₂) =>
          queryNet (.inr bd) >>= fun _ =>
            (maliciousGMWCircuitFamilySim n wIn wOut C κ Cset).runFrom
              (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
                (NetQ := Unit) (NetR := Unit) (k (.inr br))) s₂ := by
  intro M step
  have hfl (l : List (Fin n)) : l.foldlM (m := ProbOracleComp (netSpec
      (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n))) (fun _ _ => pure ()) () =
      pure () := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simpa only [List.foldlM_cons, pure_bind] using ih
  refine (runFrom_gmw_query_bind wIn wOut C κ Cset (.inr bq) k sD).trans ?_
  dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run,
    gmwFamilyPollSubmitted]
  rw [ite_eq_right hneU]
  refine Eq.trans (bind_assoc _ _ _) (Eq.trans (bind_assoc _ _ _)
    (congrArg _ (funext fun r₁ => ?_)))
  rcases r₁ with _ | (_ | _) <;>
    · dsimp only [M, step]
      rw [pure_bind]
      cases bq with
      | abort => split_ifs <;> rfl
      | deliverOpen w r =>
        dsimp only [gmwFamilyDeliverOpenSync, gmwFamilyFlushCorrupt]
        simp only [hnoFlush w r rfl, Finset.notMem_empty, ↓reduceIte, decide_false, Bool.false_or,
          hfl, pure_bind, Bool.and_eq_true, ite_and]
        split_ifs <;> simp only [bind_assoc, pure_bind] <;> rfl
      | _ => rfl

/-- Looking up entry `j` in row `w` after `DenseAuthState.setRow l w row` returns `row j` whenever
`w < l.length`. -/
theorem setRow_getD_self {n : ℕ} {α : Type} {l : List (Fin n → α)} {w : ℕ}
    (hw : w < l.length) (row d : Fin n → α) (j : Fin n) :
    (DenseAuthState.setRow l w row).getD w d j = row j := by
  simp only [DenseAuthState.setRow, List.getD_eq_getElem?_getD, List.getElem?_set_self hw,
    Option.getD_some]
  change (Vector.ofFn row)[j.val] = row j
  rw [Vector.getElem_ofFn, Fin.eta]

/-- Updating entry `r` in row `w` to `true` via `DenseAuthState.setRow` yields `true` at `(w, r)`.
-/
theorem setRow_update_getD_self {n : ℕ} {opd : List (Fin n → Bool)} {w : ℕ}
    (hw : w < opd.length) (r : Fin n) :
    (DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) r true)).getD
      w (fun _ => false) r = true := by
  rw [setRow_getD_self hw, Function.update_self]

/-- Parameterized `DenseAuthState n` pre-state of capacity `M` for query-budget sharpness proofs:
caller-supplied `wires`, uniform `wireCmd` entry `cmd`, every party voting `true` to open every
wire, `aborted = false`, and caller-supplied `opened` and `canAbort`. Not claimed reachable from
`DenseAuthState.empty`. -/
@[expose] def witnessDenseWith {n : ℕ} (M : ℕ) (wires : List (Option Bool))
    (cmd : Option (AuthGMWWireOp n)) (opd : List (Fin n → Bool)) (ca : Bool) :
    DenseAuthState n where
  wires := wires
  inputVal := List.replicate M (fun _ => none)
  wireCmd := List.replicate M (fun _ => cmd)
  openVote := List.replicate M (fun _ _ => true)
  opened := opd
  aborted := false
  canAbort := ca

/-- `witnessDenseWith M wires cmd opd ca` is valid at capacity `M` when `wires` and `opd` have
length `M` and `cmd` is in bounds for `M`. -/
theorem witnessDenseWith_valid {n : ℕ} (M : ℕ) {wires : List (Option Bool)}
    {cmd : Option (AuthGMWWireOp n)} {opd : List (Fin n → Bool)}
    (hw : wires.length = M) (hcmd : ∀ op, cmd = some op → op.inBounds M = true)
    (hopd : opd.length = M) (ca : Bool) : (witnessDenseWith M wires cmd opd ca).Valid M :=
  ⟨hw, by simp [witnessDenseWith], by simp [witnessDenseWith], by simp [witnessDenseWith], hopd,
    fun _ hr _ _ h => hcmd _ (by rwa [List.eq_of_mem_replicate hr] at h)⟩

/-- Explicit `DenseAuthState n` pre-state of capacity `M` for query-budget sharpness proofs: every
wire stores `some false`, no inputs or wire commands are recorded, every party has voted to open
every wire to every party, `aborted = false`, and `opened` and `canAbort` are supplied directly.
Not claimed reachable from `DenseAuthState.empty`. -/
@[expose] def witnessDense {n : ℕ} (M : ℕ) (opd : List (Fin n → Bool)) (ca : Bool) :
    DenseAuthState n where
  wires := List.replicate M (some false)
  inputVal := List.replicate M (fun _ => none)
  wireCmd := List.replicate M (fun _ => none)
  openVote := List.replicate M (fun _ _ => true)
  opened := opd
  aborted := false
  canAbort := ca

/-- `witnessDense M opd ca` is valid at capacity `M` whenever `opd.length = M`. -/
theorem witnessDense_valid {n : ℕ} (M : ℕ) {opd : List (Fin n → Bool)}
    (hopd : opd.length = M) (ca : Bool) : (witnessDense M opd ca).Valid M :=
  witnessDenseWith_valid M (cmd := none) List.length_replicate (fun _ h => by cases h) hopd ca

/-- When no party is marked submitted, `DenseAuthState.syncHonest` leaves every `Valid M` state
unchanged. -/
theorem DenseAuthState.syncHonest_false_eq {n : ℕ} (M wIn : ℕ) (spec : List (ℕ × AuthGMWWireOp n))
    (ow : Fin n → List ℕ) (Cset : Finset (Fin n)) {s : DenseAuthState n} (hs : s.Valid M) :
    s.syncHonest M wIn spec ow Cset (fun _ => false) = s := by
  rw [DenseAuthState.syncHonest_eq]
  rcases s with ⟨_, _, _, _, _, _, _⟩
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, DenseAuthState.mk.injEq,
    true_and, and_true]
  refine ⟨?_, ?_, ?_⟩ <;>
    exact List.ext_getElem
      (by simp [hs.inputVal_length, hs.wireCmd_length, hs.openVote_length]) fun i _ hi => by
        simp [List.getD_eq_getElem?_getD, hi]

end Cslib.Crypto.Protocols.UC
