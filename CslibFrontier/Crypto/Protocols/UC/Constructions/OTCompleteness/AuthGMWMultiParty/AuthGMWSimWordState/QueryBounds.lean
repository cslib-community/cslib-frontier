/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.Core
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale

/-!
# Weighted Per-Activation Query-Cost Bounds for `authGMWSimWord`

Original library infrastructure (no cited external theorem; supporting `#1212` and `#5285`)
providing a corrupt-party `List.foldlM` cost bound and a single weighted per-activation cost bound
for `authGMWSimWord n cap κ Cset` parameterized by `AuthGMWSimWordState.QueryWeights`. Separating
corrupt-party `AuthGMWInput.queryOpen` queries from ideal backdoor polls (`queryWire` and
`queryOpen`) and from private coin draws lets downstream SFE simulator budget modules (both
randomized and reactive, and both external-query and total-call counts) compose `authGMWSimWord`
with outer simulators at linear rather than multiplicative cost.

## Model and scope

All declarations hold for every `n : ℕ` (including `n = 0` and `n = 1`), every capacity function
`cap`, every `κ`, every static corruption set `Cset : Finset (Fin n)`, and every simulator state
`s : AuthGMWSimWordState n` in the pull-based UC machine model, with no `[NeZero n]` or PPT
hypothesis. This module is kept outside `AuthGMWSimWordState.lean` so callers of the strict-PPT
certificate do not rebuild when query-budget helpers evolve.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.QueryWeights`: per-kind cost weights for private
  coin draws and outgoing ideal-network queries of `authGMWSimWord`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.QueryWeights.ideal`: induced cost function on
  `RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n)`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.QueryWeights.real`: induced per-activation upper
  bound on `AuthGMWRealQ n` for a static corruption set `Cset`.

## Main results

* `Cslib.Crypto.Protocols.UC.foldl_fix`, `Cslib.Crypto.Protocols.UC.countP_finRange_mem`,
  `Cslib.Crypto.Protocols.UC.peel_foldlM_corrupt`,
  `Cslib.Crypto.Protocols.UC.isCostBounded_foldlM_corrupt`: list-fold and corrupt-party `foldlM`
  peeling and cost-bound lemmas.
* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.QueryWeights.isCostBounded_authGMWSimWord`,
  `Cslib.Crypto.Protocols.UC.isCostBounded_authGMWSimWord_cap_zero`: weighted per-activation cost
  bounds for `authGMWSimWord n cap κ Cset` (including the zero-capacity collapse).
* `Cslib.Crypto.Protocols.UC.witnessPadHM`, `Cslib.Crypto.Protocols.UC.pairReply_witnessPadHM_mul`,
  `Cslib.Crypto.Protocols.UC.pairReply_witnessPadHM_open`,
  `Cslib.Crypto.Protocols.UC.exists_sendOpen_witness_sim`,
  `Cslib.Crypto.Protocols.UC.exists_finalizeWire_xor_sim`: pre-state sharpness witnesses for
  `simNetWord`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC simulation context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-- If a left-fold step fixes `a` on every element of `l`, then `l.foldl f a = a`. -/
theorem foldl_fix {α β : Type*} (f : α → β → α) (a : α) (l : List β)
    (h : ∀ x ∈ l, f a x = a) : l.foldl f a = a := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, h x List.mem_cons_self]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- Counting elements of `List.finRange n` that belong to `Cset : Finset (Fin n)` equals
`Cset.card`. -/
theorem countP_finRange_mem {n : ℕ} (Cset : Finset (Fin n)) :
    (List.finRange n).countP (fun x => decide (x ∈ Cset)) = Cset.card := by
  have h : (Finset.univ.filter (· ∈ Cset)).card = Cset.card := by simp
  have hu : (Finset.univ : Finset (Fin n)).val = ↑(List.finRange n) := rfl
  rw [← h, Finset.card_def, Finset.filter_val, hu, Multiset.filter_coe,
    Multiset.coe_card, List.countP_eq_length_filter]

/-- Peeling a corrupt-party `List.foldlM` prefix where each `j ∈ Cset` step consumes at least `k`
from a budget-indexed predicate `P` deducts `k * Cset.card` from the budget. -/
theorem peel_foldlM_corrupt {n k : ℕ} {m : Type → Type} [Monad m] [LawfulMonad m]
    {α : Type} (Cset : Finset (Fin n)) (P : m α → ℕ → Prop) (step : Fin n → m Unit)
    (hstep : ∀ j ∈ Cset, ∀ {b} (g : Unit → m α),
      P (step j >>= g) b → k ≤ b ∧ P (g ()) (b - k))
    (g : Unit → m α) {b : ℕ}
    (h : P ((List.finRange n).foldlM (fun _ j => if j ∈ Cset then step j else pure ()) () >>= g)
      b) :
    k * Cset.card ≤ b ∧ P (g ()) (b - k * Cset.card) := by
  suffices ∀ (l : List (Fin n)) {b},
      P (l.foldlM (fun _ j => if j ∈ Cset then step j else pure ()) () >>= g) b →
        k * l.countP (fun x => decide (x ∈ Cset)) ≤ b ∧
          P (g ()) (b - k * l.countP (fun x => decide (x ∈ Cset))) from
    countP_finRange_mem Cset ▸ this (List.finRange n) h
  intro l
  induction l with
  | nil => exact fun hm => ⟨Nat.zero_le _, by simpa using hm⟩
  | cons j l ih =>
    intro b hm
    simp only [List.foldlM_cons, List.countP_cons] at hm ⊢
    by_cases hj : j ∈ Cset
    · simp only [hj, ↓reduceIte, decide_true, bind_assoc, Nat.mul_add, Nat.mul_one] at hm ⊢
      obtain ⟨h1, h2⟩ := hstep j hj _ hm
      obtain ⟨h3, h4⟩ := ih h2
      exact ⟨by omega, by rwa [Nat.add_comm, ← Nat.sub_sub]⟩
    · simp only [hj, ↓reduceIte, decide_false, pure_bind] at hm ⊢
      exact ih hm

/-- Folding a step of cost at most `k` over every party `j ∈ Cset` in `List.finRange n` (and
returning `pure ()` for `j ∉ Cset`) has total cost at most `Cset.card * k`. -/
theorem isCostBounded_foldlM_corrupt {n : ℕ} {ι : Type} {spec : ι → Type} {cost : ι → ℕ}
    (Cset : Finset (Fin n)) (k : ℕ) (step : Fin n → OracleComp spec Unit)
    (hstep : ∀ j ∈ Cset, OracleComp.IsCostBounded cost (step j) k) :
    OracleComp.IsCostBounded cost
      ((List.finRange n).foldlM (fun _ j => if j ∈ Cset then step j else pure ()) ())
      (Cset.card * k) := by
  have hlist : ∀ l : List (Fin n), OracleComp.IsCostBounded cost
      (l.foldlM (fun _ j => if j ∈ Cset then step j else pure ()) ())
      ((l.filter fun j => decide (j ∈ Cset)).length * k) := fun l => by
    induction l with
    | nil => exact .pure () _
    | cons j js ih =>
      simp only [List.foldlM_cons, List.filter_cons]
      by_cases hj : j ∈ Cset
      · simp only [hj, ↓reduceIte, decide_true, List.length_cons, Nat.succ_mul, Nat.add_comm _ k]
        exact (hstep j hj).bind fun _ => ih
      · simpa only [hj, ↓reduceIte, decide_false, Bool.false_eq_true, pure_bind] using ih
  have hlen : ((List.finRange n).filter fun j => decide (j ∈ Cset)).length = Cset.card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1
    ext j
    simp
  exact hlen ▸ hlist (List.finRange n)

namespace AuthGMWSimWordState

/-- Per-kind cost weights assigned to private coin draws and outgoing ideal-network queries of
`authGMWSimWord`. Corrupt-party `AuthGMWInput.queryOpen` queries are weighted separately from
ideal backdoor polls (`queryWire` and `queryOpen`) because outer SFE simulators may charge them
differently (e.g. `maliciousGMWCircuitFamilySim` charges `2` vs. `1`). -/
structure QueryWeights where
  /-- Cost of each private random sample (`ProbComp.unifFin`). -/
  coin : ℕ
  /-- Cost of each corrupt-party ideal input other than `AuthGMWInput.queryOpen`. -/
  vote : ℕ
  /-- Cost of each corrupt-party `AuthGMWInput.queryOpen` query (`.inl (_, .queryOpen _)`). -/
  partyQueryOpen : ℕ
  /-- Cost of each ideal backdoor poll (`.inr (.queryWire _ _)` or `.inr (.queryOpen _ _)`). -/
  backQuery : ℕ
  /-- Cost of each ideal `.inr (.deliverWire _ _)` backdoor query. -/
  deliverWire : ℕ
  /-- Cost of each ideal `.inr (.deliverOpen _ _)` backdoor query. -/
  deliverOpen : ℕ
  /-- Cost of each ideal `.inr .abort` backdoor query. -/
  abort : ℕ

/-- Outgoing ideal-network query cost induced by `wt` on
`RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n)`. -/
@[expose] def QueryWeights.ideal {n : ℕ} (wt : QueryWeights) :
    RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n) → ℕ
  | .inl (_, .queryOpen _) => wt.partyQueryOpen
  | .inl _ => wt.vote
  | .inr (.queryWire _ _) | .inr (.queryOpen _ _) => wt.backQuery
  | .inr (.deliverWire _ _) => wt.deliverWire
  | .inr (.deliverOpen _ _) => wt.deliverOpen
  | .inr .abort => wt.abort

/-- Per-activation upper bound on the weighted cost of `authGMWSimWord n cap κ Cset` for an
incoming query `q : AuthGMWRealQ n` under static corruption set `Cset`. -/
@[expose] def QueryWeights.real {n : ℕ} (wt : QueryWeights) (Cset : Finset (Fin n)) :
    AuthGMWRealQ n → ℕ
  | .inl _ => 0
  | .inr (.sub j _) => Fin.cases 0 (fun _ => wt.coin) j
  | .inr (.outer nq) => match nq with
    | .initZero _ | .finishInputShare _ _ | .finishAndShare _ _ | .sacFinishProd _ _ _
    | .sacOpenV _ _ _ | .sacVerify _ _ _ | .syncVerify _ => 0
    | .sacStart i _ _ | .sacCommitCoin i _ _ | .sacOpenCoin i _ _ | .sacOpenD i _ _ =>
      if i ∈ Cset then 0 else wt.coin
    | .syncCommitMask sk | .syncRespond sk _ => if sk.sender ∈ Cset then 0 else wt.coin
    | .syncChallenge sk _ => if sk.verifier ∈ Cset then 0 else wt.coin
    | .startWire i _ _ | .startOpen i _ _ => if i ∈ Cset then 0 else wt.backQuery
    | .sendOpen s _ r =>
      if s ∈ Cset then 0
      else if r ∈ Cset then Cset.card * wt.vote + wt.deliverOpen + wt.partyQueryOpen
      else wt.coin
    | .finalizeOpen _ r => if r ∈ Cset then 0 else Cset.card * wt.vote + wt.deliverOpen
    | .finalizeWire _ _ => if Cset = Finset.univ then 0 else Cset.card * wt.vote + wt.deliverWire
    | .abort => if Cset = Finset.univ ∨ Cset = ∅ then 0 else wt.abort

/-- Every activation of `authGMWSimWord n cap κ Cset` on `q : AuthGMWRealQ n` from any state `s`
has total cost at most `wt.real Cset q` when private coin draws cost `wt.coin` and outgoing
ideal-network queries cost `wt.ideal`. -/
theorem QueryWeights.isCostBounded_authGMWSimWord {n : ℕ} (wt : QueryWeights) (cap : ℕ → ℕ)
    (κ : ℕ) (Cset : Finset (Fin n)) (q : AuthGMWRealQ n) (s : AuthGMWSimWordState n) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => wt.coin) wt.ideal)
      (((authGMWSimWord n cap κ Cset).handle q).run s) (wt.real Cset q) := by
  let c : ℕ ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n) → ℕ :=
    Sum.elim (fun _ => wt.coin) wt.ideal
  have hcoin {α : Type} {p : ProbComp α} (hp : p.IsQueryBounded 1) :
      (ProbOracleComp.sample (spec := AuthGMWSim.IdealNetSpec n) p).IsCostBounded c wt.coin := by
    have hh := OracleComp.IsCostBounded.interpret (cost' := c)
      (fun k => OracleComp.IsCostBounded.query (spec := probOracleSpec (AuthGMWSim.IdealNetSpec n))
        (Sum.inl k))
      (hp.mul_of_le (c := wt.coin) (cost' := fun _ => wt.coin) fun _ => by simp)
    simpa only [ProbOracleComp.sample, OracleComp.substitute_eq_interpret, Nat.one_mul] using hh
  have hqB (bq : AuthGMWBackQ n) :
      (AuthGMWSim.qIdealBack bq).IsCostBounded c (wt.ideal (.inr bq)) :=
    (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr bq))).bind_zero_right fun r => by
      cases r <;> exact .pure _ 0
  have hqP (i : Fin n) (x : AuthGMWInput n) :
      (AuthGMWSim.qIdealParty i x).IsCostBounded c (wt.ideal (.inl (i, x))) :=
    (OracleComp.IsCostBounded.query (Sum.inr (Sum.inl (i, x)))).bind_zero_right fun r => by
      cases r <;> exact .pure _ 0
  have hfc (f : Fin n → AuthGMWInput n) (hf : ∀ j, wt.ideal (.inl (j, f j)) ≤ wt.vote) :
      (AuthGMWSim.forCorrupt Cset f).IsCostBounded c (Cset.card * wt.vote) :=
    isCostBounded_foldlM_corrupt Cset wt.vote _ fun j _ => ((hqP j (f j)).mono (hf j)).bind_pure
  have hneU (hp : AuthGMWSim.pivot? Cset ≠ none) : Cset ≠ Finset.univ := fun h =>
    hp (by simp [h, AuthGMWSim.pivot?])
  have hneE : Cset.Nonempty → Cset ≠ ∅ := Finset.Nonempty.ne_empty
  rcases q with _ | (nq | ⟨j, subQ⟩)
  · exact .pure _ 0
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    cases nq <;> dsimp only [simNetWord, QueryWeights.real, simStartWireWord, simSacStartWord,
      simSacCommitCoinWord, simSacOpenCoinWord, simSacOpenDWord, simSyncCommitMaskWord,
      simSyncChallengeWord, simSyncRespondWord, simStartOpenWord, simSendOpenWord,
      simFinalizeOpenWord, simFinalizeWireWord, simAbortWord]
    all_goals repeat' (first
      | exact .pure _ _
      | refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      | split
      | exact (hcoin unifBool_isQueryBounded).bind_pure
      | exact (hqB _).bind_pure
      | exact (hqB _).bind_zero_right fun _ => by split <;> exact .pure _ 0
      | exact (hfc _ fun _ => le_rfl).bind fun _ => (hqB _).bind_pure
      | exact (hfc _ fun _ => by cases ‹AuthGMWWireOp n› <;> exact le_rfl).bind fun _ =>
          (hqB _).bind_pure
      | exact ((hfc _ fun _ => le_rfl).bind fun _ => (hqB _).bind fun _ =>
          (hqP _ _).bind_pure).mono (Nat.add_assoc _ _ _).ge)
    all_goals exact False.elim (by simp_all)
  · refine Fin.cases (fun _ => .pure _ 0) (fun e subQ => ?_) j subQ
    simp only [authGMWSimWord, StateT.run, handleWord, simSubWord, QueryWeights.real,
      Fin.cases_succ]
    refine (hcoin ?_).bind_pure
    rcases subQ with ⟨i, x⟩ | bq
    · dsimp only [simPairRoutedWord]
      repeat' (first | exact .pure _ 1 | split)
    · refine OracleComp.IsCostBounded.bind_pure ?_
      cases bq <;> dsimp only [simPairBackdoorWord]
      all_goals repeat' (first | exact unifBool_isQueryBounded.bind_pure | exact .pure _ 1 | split)

end AuthGMWSimWordState

/-- When `cap κ = 0`, every activation of `authGMWSimWord n cap κ Cset` issues at most `1` external
query on outer scheduling queries and `0` on routed party or subroutine queries. -/
theorem isCostBounded_authGMWSimWord_cap_zero {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (hcap : cap κ = 0) (Cset : Finset (Fin n)) (q : AuthGMWRealQ n)
    (s : AuthGMWSimWordState n) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
      (((authGMWSimWord n cap κ Cset).handle q).run s)
      (match q with | .inr (.outer _) => 1 | _ => 0) := by
  let wt : AuthGMWSimWordState.QueryWeights := ⟨0, 1, 1, 1, 1, 1, 1⟩
  have hid : wt.ideal (n := n) = fun _ => 1 := funext fun
    | .inl (_, x) => by cases x <;> rfl
    | .inr bq => by cases bq <;> rfl
  rw [← hid]
  rcases q with _ | (nq | ⟨j, _⟩)
  · exact .pure _ 0
  · cases nq with
    | sendOpen _ _ _ | finalizeOpen _ _ =>
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      dsimp only [AuthGMWSimWordState.simNetWord, AuthGMWSimWordState.simSendOpenWord,
        AuthGMWSimWordState.simFinalizeOpenWord]
      simp only [hcap, Nat.not_lt_zero, decide_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]
      split_ifs <;> exact .pure _ _
    | finalizeWire _ _ =>
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      dsimp only [AuthGMWSimWordState.simNetWord, AuthGMWSimWordState.simFinalizeWireWord]
      split
      · exact .pure _ _
      · rename_i h₀ hpiv
        simp only [AuthGMWSim.pivot?] at hpiv
        split_ifs at hpiv with hH
        have hh₀ := (Finset.mem_sdiff.mp (Option.some.inj hpiv ▸ Finset.min'_mem _ hH)).2
        split_ifs with hcan
        · have hcf : ∀ (P : Fin n → Bool) (l : List (Fin n)) (b : Bool),
              l.foldl (fun ok i => ok && P i) b = true → b = true ∧ ∀ i ∈ l, P i = true := by
            intro P l
            induction l with
            | nil => intro b hb; exact ⟨hb, fun _ hm => nomatch hm⟩
            | cons x xs ih =>
              intro b hb
              obtain ⟨hbx, hxs⟩ := ih _ hb
              obtain ⟨hb', hx'⟩ := Bool.and_eq_true _ _ |>.mp hbx
              exact ⟨hb', fun i hi => (List.mem_cons.mp hi).elim (· ▸ hx') (hxs i)⟩
          have hpf := (hcf _ _ true hcan).2 h₀ (List.mem_finRange h₀)
          simp [AuthGMWSimWordState.partyCanFinalizeWord, hh₀, hcap] at hpf
        · exact .pure _ _
    | _ =>
      exact (wt.isCostBounded_authGMWSimWord cap κ Cset _ s).mono
        (by dsimp only [AuthGMWSimWordState.QueryWeights.real, wt]
            (try split_ifs) <;> omega)
  · exact (wt.isCostBounded_authGMWSimWord cap κ Cset _ s).mono
      (by dsimp only [AuthGMWSimWordState.QueryWeights.real, wt]
          exact Fin.cases le_rfl (fun _ => le_rfl) j)

/-- Explicit pairwise `HComMulWordState` pre-state with multiplication slot `mId` and linear opening
`ids` both pre-populated and delivered as `false` (for pre-state sharpness witnesses). -/
@[expose] def witnessPadHM (mId : ℕ) (ids : List ℕ) : HComMulWordState :=
  let c := mId + ids.sum + 1
  let bk : HComWordState := { cap := c, opened := [(ids, false)], openDelivered := [ids] }
  { HComMulWordState.init c ∅ with
    hcomAnd := { HComAndWordState.init c with hcom := { bank0 := bk, bank1 := bk } }
    flags := { shares := [(mId, (false, false))], deliv0 := [mId], deliv1 := [mId] } }

/-- Querying multiplication share `mId` on `witnessPadHM mId ids` between distinct parties returns
`some false`. -/
theorem pairReply_witnessPadHM_mul {n : ℕ} (mId : ℕ) (ids : List ℕ)
    {i j : Fin n} (hne : i ≠ j) :
    authGMWExtractMulShare
      (AuthGMWSimWordState.pairReplyWord (fun _ => witnessPadHM mId ids) i j (.queryMul mId)) =
      some false := by
  dsimp only [AuthGMWSimWordState.pairReplyWord, findPair?]
  rw [dite_eq_left hne, congrArg Prod.fst (HComMulWordState.stepInput_toHComMulState _ _ _)]
  dsimp only [HComMulState.stepInput]
  rw [HComMulWordState.toHComMulState_cap]
  simp [HComMulWordState.toHComMulState, HComMulWordState.mulSlot, HComMulWordState.cap,
    HComMulWordState.init, mkBool2, witnessPadHM, authGMWExtractMulShare,
    Nat.lt_succ_of_le (Nat.le_add_right mId ids.sum)]

/-- Querying linear opening `ids` on `witnessPadHM mId ids` between distinct parties returns
`some false`. -/
theorem pairReply_witnessPadHM_open {n : ℕ} (mId : ℕ) (ids : List ℕ)
    {i j : Fin n} (hne : i ≠ j) :
    authGMWExtractPairOpened ids
      (AuthGMWSimWordState.pairReplyWord (fun _ => witnessPadHM mId ids) i j (.queryOpen ids)) =
      some false := by
  have hle : ∀ x ∈ ids, x ≤ mId + ids.sum := fun x hx =>
    Nat.le_add_left_of_le (List.single_le_sum (fun _ _ => Nat.zero_le _) x hx)
  dsimp only [AuthGMWSimWordState.pairReplyWord, findPair?]
  rw [dite_eq_left hne, congrArg Prod.fst (HComMulWordState.stepInput_toHComMulState _ _ _)]
  dsimp only [HComMulState.stepInput]
  rw [HComMulWordState.toHComMulState_cap]
  rcases (by omega : pairRoleOf i j = 0 ∨ pairRoleOf i j = 1) with hr | hr <;>
    simp [hr, HComMulState.stepHComAnd, HComAndState.stepInput, HCom2State.stepInput,
      HComState.stepReceiver, HComMulWordState.toHComMulState, HComMulWordState.cap,
      HComAndWordState.toHComAndState_hcom, HCom2WordState.toHCom2State, HCom2WordState.bank,
      HComWordState.toHComState, HComAndOutput.toMul, HComOutput.toAnd, witnessPadHM,
      authGMWExtractPairOpened, ite_eq_left hle]

/-- Pre-state witness for `simNetWord` on `.sendOpen h₀ w r` from the honest pivot `h₀` to a
corrupted party `r ∈ Cset`: triggers `forCorrupt Cset (openTo w r)`, `deliverOpen w r`, and
`queryOpen w`. -/
theorem exists_sendOpen_witness_sim {n : ℕ} (κ M w : ℕ) (hw : w < M)
    {Cset : Finset (Fin n)} {r : Fin n} (hr : r ∈ Cset) (hneU : Cset ≠ Finset.univ) :
    ∃ h₀ sAG f, AuthGMWSimWordState.simNetWord κ M Cset (.sendOpen h₀ w r) sAG =
      AuthGMWSim.forCorrupt Cset (fun _ => .openTo w r) >>= fun _ =>
        AuthGMWSim.qIdealBack (.deliverOpen w r) >>= fun _ =>
          AuthGMWSim.qIdealParty r (.queryOpen w) >>= f := by
  have hH : (Finset.univ \ Cset).Nonempty := Finset.sdiff_nonempty.mpr fun hs =>
    hneU (Finset.eq_univ_of_forall fun i => hs (Finset.mem_univ i))
  let h₀ := (Finset.univ \ Cset).min' hH
  have hh₀ : h₀ ∉ Cset := (Finset.mem_sdiff.mp (Finset.min'_mem _ hH)).2
  have hne : h₀ ≠ r := fun he => hh₀ (he ▸ hr)
  let mId := mpGMWMulId κ w (.pad (pairRoleOf r h₀))
  have hpad := pairReply_witnessPadHM_mul mId [] hne
  let sAG : AuthGMWSimWordState n := { AuthGMWSimWordState.init n κ M Cset with
    st := { party := fun _ => { openSt := { openStarted := [(w, r)] } }
            pub := { openReady := (List.finRange n).map fun j => (j, w, r) } }
    hm := fun _ => witnessPadHM mId [] }
  have hallO : AuthGMWWordState.allOpenStarted sAG.st.pub w r = true := by
    simp [AuthGMWWordState.allOpenStarted, sAG]
  have hpiv : AuthGMWSim.isPivot Cset h₀ = true := by
    simp [AuthGMWSim.isPivot, AuthGMWSim.pivot?, hH, h₀]
  refine ⟨h₀, sAG, ?_⟩
  dsimp only [AuthGMWSimWordState.simNetWord, AuthGMWSimWordState.simSendOpenWord]
  rw [ite_eq_left hne, ite_eq_right hh₀, hallO]
  simp only [sAG, decide_eq_true hw, Bool.not_false, List.contains_cons, beq_self_eq_true,
    Bool.true_or, List.contains_nil, Bool.and_self, ↓reduceIte, hpad, hpiv, hr, map_eq_pure_bind,
    bind_assoc, mId]
  exact ⟨_, rfl⟩

/-- Pre-state witness for `simNetWord` on `.finalizeWire w (.gate (.xor u u))`: triggers
`forCorrupt Cset (.gate w (.xor u u))` followed by `deliverWire w (.gate (.xor u u))`. -/
theorem exists_finalizeWire_xor_sim {n : ℕ} (κ M u w : ℕ) (hu : u < M) (hw : w < M)
    {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ) :
    ∃ sAG k, AuthGMWSimWordState.simNetWord κ M Cset (.finalizeWire w (.gate (.xor u u))) sAG =
      AuthGMWSim.forCorrupt Cset (fun _ => .gate w (.xor u u)) >>= fun _ =>
        AuthGMWSim.qIdealBack (.deliverWire w (.gate (.xor u u))) >>= k := by
  have hH : (Finset.univ \ Cset).Nonempty := Finset.sdiff_nonempty.mpr fun hs =>
    hneU (Finset.eq_univ_of_forall fun i => hs (Finset.mem_univ i))
  let ids := [mpGMWMultiSlot n κ w .share, mpGMWMultiSlot n κ u .share, mpGMWMultiSlot n κ u .share]
  let fr := List.finRange n
  let sAG : AuthGMWSimWordState n := { AuthGMWSimWordState.init n κ M Cset with
    st.party := fun _ => { wire := { share := [(w, false)], wireCmd := [(w, .gate (.xor u u))] }
                           syncVerified := fr.flatMap fun j => fr.flatMap fun i =>
                             (List.range (κ + 1)).map fun r => ⟨j, i, .share, w, r⟩ }
    mh.opened := fr.map fun j => ((j.val, ids), false)
    mh.openDelivered := fr.flatMap fun j => fr.map fun i => (j.val, ids, i.val) }
  have hlk (j : Fin n) : ∀ l : List (Fin n), j ∈ l →
      (l.map fun x => ((x.val, ids), false)).lookup (j.val, ids) = some false :=
    List.rec (by simp) fun x _ _ _ => by
      rw [List.map_cons, List.lookup_cons]
      cases h : ((j.val, ids) == (x.val, ids)) <;> simp_all [Fin.ext_iff]
  have hcan : AuthGMWSimWordState.canFinalizeWord κ M Cset sAG.st sAG.mh sAG.hm w
      (.gate (.xor u u)) = true :=
    foldl_fix _ true fr fun i _ =>
      if hi : i ∈ Cset then by simp [AuthGMWSimWordState.partyCanFinalizeWord, hi] else by
        simp only [AuthGMWSimWordState.partyCanFinalizeWord, hi, ↓reduceIte, sAG, hw, hu, and_self,
          decide_true, Bool.not_false, List.contains_nil, List.lookup_cons_self, Option.isSome_some,
          AuthGMWWordState.wireOpAsAnd, Option.isSome_none, Bool.false_eq_true,
          AuthGMWWordState.PartyState.wireCmdAt, AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds,
          Bool.and_self, Bool.true_and, AuthGMWSimWordState.allPeersWord]
        exact foldl_fix _ true fr fun j _ => by
          by_cases hij : i ≠ j <;> simp [hij, AuthGMWSimWordState.checkPeerWireWord,
            AuthGMWWordState.allSyncVerified, AuthGMWWordState.wireOpAsInput,
            AuthGMWWordState.wireOpAsAnd, mpGMWGateOpen, AuthGMWSimWordState.mhReplyWord,
            MultiHComWordState.stepInput, hlk j fr (List.mem_finRange j),
            AuthGMWSimWordState.init, fr, ids]
  refine ⟨sAG, ?_⟩
  simp only [AuthGMWSimWordState.simNetWord, AuthGMWSimWordState.simFinalizeWireWord,
    AuthGMWSim.pivot?, hH, ↓reduceDIte, hcan, ↓reduceIte, AuthGMWSimWordState.corruptWireVoteWord,
    map_eq_pure_bind, bind_assoc]
  exact ⟨_, rfl⟩

end Cslib.Crypto.Protocols.UC

end
