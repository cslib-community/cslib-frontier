/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.QueryBounds
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Simulator
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Shared Query Budgets, Peeling Helpers, and Latch Witness for `ReactiveSFE` in `UC.TypedPush`

Original library infrastructure (no cited external theorem)
factoring the weighted per-activation cost bounds for `reactiveSFESim`, the shared
`reactiveSFESimOfBCExtBudget` / `reactiveSFESimOfBCCallBudget` budget formulas, the
`reactiveSFESim` peeling helpers (`runFrom` query bind, corrupt-party no-op fold, single-party
backdoor poll), and the shared 2-round single-party 1-bit latch parameters and circuit
(`reactiveSFEOfBCLatch1Cfg`, `reactiveSFEOfBCLatch1Circuit`) across downstream `ReactiveSFE`
`UC.TypedPush` modules (`TypedPushOfBC`, `TypedPushOfBitOT`, `TypedPushRandOfEUFCMA`).

## Model and scope

Every statement holds for all `n : ℕ` (including `n = 0`), arbitrary `ReactiveSFEParams`, arbitrary
(possibly non-uniform) `ReactiveSFECircuitFamily`, every `κ`, every static corruption set `Cset`,
and arbitrary `DenseAuthState n` pre-states in this library's static-corruption, pull-based UC model
(not ITM UC [Canetti2020]). This module imports only `ReactiveSFE.Simulator` (not
`ReactiveSFE.OfBC` or `ReactiveSFE.OfBitOT`) so every `ReactiveSFE` backend can reuse it with
minimal rebuild footprint.

## Main definitions

* `Cslib.Crypto.Protocols.UC.reactiveSFESimOfBCExtBudget`,
  `Cslib.Crypto.Protocols.UC.reactiveSFESimOfBCCallBudget`: shared `κ`-independent external-query
  and total-call budget formulas for explicit-broadcast reactive SFE simulators.
* `Cslib.Crypto.Protocols.UC.reactiveSFEQueryWeights`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEQueryWeightsSimple`,
  `Cslib.Crypto.Protocols.UC.reactiveSFERealCost`: weighted `AuthGMWSimWordState.QueryWeights`
  profiles for `reactiveSFESim` (both `(maxRounds, wOut)`-refined and coarse).
* `Cslib.Crypto.Protocols.UC.reactiveSFEOfBCLatch1Cfg`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEOfBCLatch1Circuit`: shared 2-round single-party 1-bit latch
  parameters and zero-gate swap circuit.

## Main results

* `Cslib.Crypto.Protocols.UC.isCostBounded_reactiveSFESim`,
  `Cslib.Crypto.Protocols.UC.isCostBounded_reactiveSFESim_simple`: weighted per-activation cost
  bounds for `reactiveSFESim` at any private-coin weight `coin : ℕ`.
* `Cslib.Crypto.Protocols.UC.reactiveSFESim_runFrom_query_bind`,
  `Cslib.Crypto.Protocols.UC.reactiveSFESim_runFrom_forCorrupt_noop`,
  `Cslib.Crypto.Protocols.UC.reactiveSFESim_poll_back_eq`: peeling and single-party poll reductions
  for `reactiveSFESim`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC simulation
  and hybrid composition, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability AuthGMWSimWordState
open AuthGMWSim (IdealNetSpec forCorrupt)

/-! ### Shared reactive-SFE budget formulas and `QueryWeights` profiles -/

/-- Per-activation external-query budget of `reactiveSFESimOfBC n cfg C κ Cset` (and
`reactiveRandSimOfEUFCMA`; constant in `κ` and independent of `cfg` and `C`). -/
@[expose] def reactiveSFESimOfBCExtBudget (n : ℕ) (Cset : Finset (Fin n)) : ℕ :=
  if Cset = Finset.univ then 0
  else if n = 1 then 3
  else if Cset = ∅ then 2
  else max 3 (Cset.card + 1)

/-- Sufficient per-activation total-call budget (external queries plus private coin draws) of
`reactiveSFESimOfBC n cfg C κ Cset` over arbitrary states. At `Cset = Finset.univ` and `n ≥ 2`,
the `1` accounts for a single `unifBool` draw in `simPairBackdoorWord` on off-image pairwise
states; whenever `Cset ≠ Finset.univ`, this equals `reactiveSFESimOfBCExtBudget n Cset`. -/
@[expose] def reactiveSFESimOfBCCallBudget (n : ℕ) (Cset : Finset (Fin n)) : ℕ :=
  max (reactiveSFESimOfBCExtBudget n Cset) (if 2 ≤ n then 1 else 0)

/-- Fine-grained `QueryWeights` profile for `reactiveSFESim` parameterized by private-coin weight
`coin`, round count `maxRounds`, output width `wOut`, and corruption set `Cset`. -/
@[expose] def reactiveSFEQueryWeights {n : ℕ} (coin maxRounds wOut : ℕ) (Cset : Finset (Fin n)) :
    QueryWeights where
  coin := coin
  vote := 0
  partyQueryOpen := if Cset = Finset.univ ∨ maxRounds = 0 ∨ wOut = 0 then 0 else 1
  backQuery := if Cset = Finset.univ ∨ maxRounds = 0 then 0 else 1
  deliverWire := if Cset = Finset.univ ∨ maxRounds = 0 then 0 else Cset.card + 1
  deliverOpen := if Cset = Finset.univ ∨ maxRounds = 0 then 0 else 2
  abort := if Cset = Finset.univ ∨ Cset = ∅ then 0 else 1

/-- Coarse (`maxRounds`- and `wOut`-independent) `QueryWeights` profile for `reactiveSFESim`. -/
@[expose] def reactiveSFEQueryWeightsSimple {n : ℕ} (coin : ℕ) (Cset : Finset (Fin n)) :
    QueryWeights where
  coin := coin
  vote := 0
  partyQueryOpen := 1
  backQuery := 1
  deliverWire := Cset.card + 1
  deliverOpen := 2
  abort := 1

/-- Per-query cost on `ReactiveSFERealQ n` induced by `wt : QueryWeights`. -/
@[expose] def reactiveSFERealCost {n : ℕ} (wt : QueryWeights) : ReactiveSFERealQ n → ℕ
  | .inr (.inr iq) => wt.ideal iq
  | _ => 0

private theorem maxRounds_ne_zero_of_lt_cap {n κ w : ℕ} {cfg : ReactiveSFEParams}
    {C : ReactiveSFECircuitFamily n cfg} (hw : w < reactiveSFECap n cfg C κ) :
    cfg.maxRounds κ ≠ 0 := fun h0 => by simp [reactiveSFECap, h0] at hw

/-- Weighted per-activation cost bound for `reactiveSFESimHandle n cfg C κ Cset` at arbitrary
private-coin weight `coin : ℕ`, refined by `cfg.maxRounds κ` and `cfg.wOut κ`. -/
theorem isCostBounded_reactiveSFESim {n : ℕ} (coin : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n))
    (q : ReactiveSFERealQ n) (s : DenseAuthState n) :
    ((reactiveSFESimHandle n cfg C κ Cset q).run s).IsCostBounded
      (Sum.elim (fun _ => coin) fun _ => 1)
      (reactiveSFERealCost
        (reactiveSFEQueryWeights coin (cfg.maxRounds κ) (cfg.wOut κ) Cset) q) := by
  let c : ℕ ⊕ ReactiveSFEIdealQ n → ℕ := Sum.elim (fun _ => coin) fun _ => 1
  have hq (nq : ReactiveSFEIdealQ n) :
      (queryNet (NetR := ReactiveSFEIdealR n) nq).IsCostBounded c 1 :=
    OracleComp.IsCostBounded.query (Sum.inr nq)
  have hpoll (r : ℕ) : (reactiveSFEPollSubmitted n r).IsCostBounded c 1 :=
    (hq _).bind_zero_right fun rep => by rcases rep with _ | (_ | _) <;> exact .pure _ 0
  rcases q with _ | ⟨⟩ | (⟨_, x⟩ | bq) <;> try exact .pure _ 0
  · dsimp only [reactiveSFESimHandle, StateT.run, reactiveSFERealCost]
    split_ifs with hU hi <;> try exact .pure _ _
    cases x with
    | queryOpen w =>
      refine OracleComp.IsCostBounded.bind_pure ?_
      dsimp only [reactiveSFECorruptOpenReply]
      split_ifs with hw _ hout <;> try exact .pure _ _
      have hR := maxRounds_ne_zero_of_lt_cap
        (decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp hw).1)
      have hO : cfg.wOut κ ≠ 0 := fun h0 => by
        have hm := Nat.mod_lt w
          (reactiveSFECodeStride_pos n (cfg.wState κ) (cfg.wIn κ) (C κ).code)
        simp only [reactiveSFECodeStride, gmwCodeCap, Circuit.code, List.length_ofFn, h0,
          Nat.mul_zero, Nat.add_zero] at hm hout
        omega
      simp only [QueryWeights.ideal, reactiveSFEQueryWeights, hU, hR, hO, or_self, ↓reduceIte]
      exact (hq _).bind_zero_right fun rep => by
        rcases rep with (_ | (_ | _)) | _ <;> exact .pure _ 0
    | _ => exact .pure _ 0
  · dsimp only [reactiveSFESimHandle, StateT.run, reactiveSFERealCost]
    split_ifs with hU <;> try exact .pure _ _
    dsimp only [reactiveSFESimBack]
    cases bq <;> dsimp only [reactiveSFEBackQWire?] <;> split_ifs with hc <;> try exact .pure _ _
    · simp only [QueryWeights.ideal, reactiveSFEQueryWeights, hU, maxRounds_ne_zero_of_lt_cap hc,
        or_self, ↓reduceIte]
      exact (hpoll _).bind_pure
    · simp only [QueryWeights.ideal, reactiveSFEQueryWeights, hU, maxRounds_ne_zero_of_lt_cap hc,
        or_self, ↓reduceIte]
      exact (hpoll _).bind_pure
    · simp only [QueryWeights.ideal, reactiveSFEQueryWeights, hU, maxRounds_ne_zero_of_lt_cap hc,
        or_self, ↓reduceIte]
      refine ((hpoll _).bind (m := Cset.card) fun _ => .bind_pure ?_).mono (Nat.add_comm 1 _).le
      dsimp only [reactiveSFEDeliverWireSync, reactiveSFEFlushCorrupt]
      split_ifs <;> try exact .pure _ _
      simpa only [Nat.mul_one] using isCostBounded_foldlM_corrupt Cset 1 _ fun _ _ =>
        (hq _).bind_pure
    · simp only [QueryWeights.ideal, reactiveSFEQueryWeights, hU, maxRounds_ne_zero_of_lt_cap hc,
        or_self, ↓reduceIte]
      refine (hpoll _).bind (m := 1) fun _ => .bind_pure ?_
      dsimp only [reactiveSFEDeliverOpenSync]
      split_ifs <;> first | exact (hq _).bind_pure | exact .pure _ _
    · simp only [QueryWeights.ideal, reactiveSFEQueryWeights, hU, hc.ne_empty, or_self, ↓reduceIte]
      exact (hq _).bind_pure

/-- Coarse (`maxRounds`- and `wOut`-independent) weighted per-activation cost bound for
`reactiveSFESimHandle n cfg C κ Cset` at arbitrary private-coin weight `coin : ℕ`. -/
theorem isCostBounded_reactiveSFESim_simple {n : ℕ} (coin : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n))
    (q : ReactiveSFERealQ n) (s : DenseAuthState n) :
    ((reactiveSFESimHandle n cfg C κ Cset q).run s).IsCostBounded
      (Sum.elim (fun _ => coin) fun _ => 1)
      (reactiveSFERealCost (reactiveSFEQueryWeightsSimple coin Cset) q) := by
  refine (isCostBounded_reactiveSFESim coin cfg C κ Cset q s).mono ?_
  rcases q with _ | ⟨⟩ | (⟨_, x⟩ | bq)
  · exact le_rfl
  · exact le_rfl
  · cases x <;> simp only [reactiveSFERealCost, QueryWeights.ideal, reactiveSFEQueryWeights,
      reactiveSFEQueryWeightsSimple] <;> (try split_ifs) <;> omega
  · cases bq <;> simp only [reactiveSFERealCost, QueryWeights.ideal, reactiveSFEQueryWeights,
      reactiveSFEQueryWeightsSimple] <;> split_ifs <;> omega

/-! ### Peeling and single-party poll reductions for `reactiveSFESim` -/

/-- Peel one `liftSubNet`-embedded `queryNet` call through `reactiveSFESim`. -/
theorem reactiveSFESim_runFrom_query_bind {n : ℕ} {α : Type} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n))
    (q : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
    (k : RoutedNetR AuthGMWOutput (AuthGMWBackR n) → ProbOracleComp (IdealNetSpec n) α)
    (s : DenseAuthState n) :
    (reactiveSFESim n cfg C κ Cset).runFrom
        (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) (queryNet q >>= k)) s =
      reactiveSFESimHandle n cfg C κ Cset (.inr (.inr q)) s >>= fun p =>
        (reactiveSFESim n cfg C κ Cset).runFrom
          (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit) (k (subReply p.1))) p.2 :=
  rfl

/-- Running `forCorrupt Cset f` (with no `.queryOpen`) through `reactiveSFESim` from a valid
`DenseAuthState` fixed by every corrupted party's `stepInput` is a no-op. -/
theorem reactiveSFESim_runFrom_forCorrupt_noop {n : ℕ} {α : Type} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ)
    {sD : DenseAuthState n} (hsD : sD.Valid (reactiveSFECap n cfg C κ))
    (f : Fin n → AuthGMWInput n) (hnoQ : ∀ j w, f j ≠ .queryOpen w)
    (hfix : ∀ j ∈ Cset, (sD.stepInput (reactiveSFECap n cfg C κ) j (f j)).2 = sD)
    (k : Unit → ProbOracleComp (IdealNetSpec n) α) :
    (reactiveSFESim n cfg C κ Cset).runFrom
        (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) (forCorrupt Cset f >>= k)) sD =
      (reactiveSFESim n cfg C κ Cset).runFrom
        (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) (k ())) sD := by
  dsimp only [forCorrupt, AuthGMWSim.qIdealParty]
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    by_cases hj : j ∈ Cset
    · simp only [List.foldlM_cons, hj, ↓reduceIte, bind_assoc, pure_bind] at ih ⊢
      rw [reactiveSFESim_runFrom_query_bind]
      dsimp only [reactiveSFESimHandle]
      rw [ite_eq_right hneU, ite_eq_left hj, DenseAuthState.normalizeCap_eq_self_of_valid hsD]
      have hfx := hfix j hj
      cases hfj : f j with
      | queryOpen w => exact (hnoQ j w hfj).elim
      | _ =>
        rw [hfj] at hfx
        simpa only [hfx, pure_bind, subReply] using ih
    · simpa only [List.foldlM_cons, hj, ↓reduceIte, pure_bind] using ih

/-- At `n = 1, Cset = ∅`, when `0 < reactiveSFECap 1 cfg C κ`, `reactiveSFESim` on `.queryWire 0
(.gate (.const false))` or `.queryOpen 0 0` issues a single round-`0` status poll `.inr (.query 0)`
and returns a pure function of the reply. -/
theorem reactiveSFESim_poll_back_eq (cfg : ReactiveSFEParams) (C : ReactiveSFECircuitFamily 1 cfg)
    (κ : ℕ) (hM : 0 < reactiveSFECap 1 cfg C κ) (bq : AuthGMWBackQ 1)
    (hbq : bq = .queryWire 0 (.gate (.const false)) ∨ bq = .queryOpen 0 0)
    (sD : DenseAuthState 1) :
    ∃ f : ReactiveSFEIdealR 1 → ReactiveSFERealR 1 × DenseAuthState 1,
      ((reactiveSFESim 1 cfg C κ ∅).handle (.inr (.inr (.inr bq)))).run sD =
        queryNet (NetR := ReactiveSFEIdealR 1) (.inr (.query 0)) >>= fun r => pure (f r) := by
  have hne : (∅ : Finset (Fin 1)) ≠ Finset.univ := fun h =>
    Finset.notMem_empty (0 : Fin 1) (h ▸ Finset.mem_univ 0)
  let M := reactiveSFECap 1 cfg C κ
  let f : ReactiveSFEIdealR 1 → ReactiveSFERealR 1 × DenseAuthState 1 := fun rep =>
    let sub : Fin 1 → Bool :=
      match rep with | .inr (.status st) => st.submitted | _ => fun _ => false
    let s₁ := reactiveSFESyncWire M (cfg.wState κ) (cfg.wIn κ) (C κ).code ∅ sub 0 0
      (sD.normalizeCap M)
    let res := s₁.stepBackdoor M bq
    (.inr (.inr (.inr res.1)), res.2)
  refine ⟨f, ?_⟩
  rcases hbq with rfl | rfl <;>
    simp only [reactiveSFESim, reactiveSFESimHandle, StateT.run, hne, ↓reduceIte,
      reactiveSFESimBack, reactiveSFEBackQWire?, hM, Nat.zero_div, reactiveSFEPollSubmitted,
      bind_assoc] <;>
    refine bind_congr fun rep => ?_ <;>
    rcases rep with _ | (_ | _) <;>
    simp only [pure_bind, reactiveSFESimBackPost, Nat.zero_div, f, M]

/-! ### Shared single-party 2-round stateful 1-bit latch parameters and circuit -/

/-- Two-round, 1-bit-state/input/output parameters for the single-party reactive latch witness. -/
@[expose] def reactiveSFEOfBCLatch1Cfg : ReactiveSFEParams :=
  ⟨fun _ => 2, fun _ => 1, fun _ => 1, fun _ => 1⟩

/-- Zero-gate single-party stateful 1-bit latch circuit `(st, x) ↦ (x, st)` storing each round's
input bit in the unopened hidden state and outputting the prior round's state bit. -/
@[expose] def reactiveSFEOfBCLatch1Circuit : ReactiveSFECircuitFamily 1 reactiveSFEOfBCLatch1Cfg :=
  fun _ => { size := 0, program := .empty, outputs := fun
    | ⟨0, _⟩ => .input ⟨1, Nat.one_lt_two⟩
    | ⟨1, _⟩ => .input ⟨0, Nat.zero_lt_two⟩ }

end Cslib.Crypto.Protocols.UC

end
