/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.OfEUFCMA
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Simulation
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Budgets, Bounds, and Separations for EUF-CMA Dolev–Strong Broadcast

Original local-model concrete query/call budgets, zero-error endpoints, conditional EUF-CMA
transfers, and advantage-`1` separations (no cited theorem claimed; closed background issues
#10521, #1212, #5293, #8377) for `dsWordProtocolOfEUFCMA` against `fbc` with `dsWordSimOfEUFCMA`,
complementing `CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/Concrete.lean`,
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/OfEUFCMA.lean`, and
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/OfEUFCMAExecCut.lean`.

## Model and scope

Fixed-party, single-session, static-corruption, pull-based, adversary-scheduled UC port model over
`fSyncNet` (signature-free synchronous channel, round-`0` rogue-key-capable key registration, no
ideal signature functionality, not ITM UC [Canetti2020]). As in `dsHybrid`, the two-value relay cap
of [DolevStrong1983] (§4, Theorem 3, pp. 662–663) is omitted (no `O(n²)` communication bound).
`Machine.IsExtQueryBounded`, `ProbOracleComp.IsQueryBounded`, and `Game.WithinAllQueries` count
external queries; `Machine.IsBounded` and `ucWithinCalls` also charge `1` per private coin sample.
Neither bounds local computation.

* **Composed simulator.** `dsWordSim` answers `syncSigSim` queries purely in `SyncSigWordState`:
  tight uniform `2` external queries for `dsWordSimOfEUFCMA`, `0` total calls at `C = Finset.univ`,
  and `max ((n - |C|) * qK) 2` for qK-coin key generation and `0`-coin signing.
* **Forger signing queries.** Caller-independent `Game.WithinAllQueries` bounds: `0` at
  `C = Finset.univ`, `1` for `syncSigForgerAt` at the sender and `dsWordOfEUFCMAForger` at
  `C = Finset.univ.erase sender` (all `t`), `0`/`1` (`sender ∈ C`/`sender ∉ C`) at `t = 0`, tight
  via a `2`-call environment when `sender ∉ C` (`t ≥ 1` with honest non-sender not claimed).
* **Conditional transfers (background #5285).** Assume caller-supplied reduction admissibility on
  `WordSignatureScheme.eufCmaGame` ([GoldwasserMicaliRivest1988]); not standalone computational
  security. Do not instantiate with `Game.WithinAllQueries`, asymptotic `IsOraclePPT`, or
  unbounded-control halting time: an unbounded `0`-query forger breaks every `WordSignatureScheme`
  with probability `1`.
* **Separations.** Empty/full `C` (hence `n ≤ 1`, `DSThresholdWithin 0`) give exact `0` error.
  `dsForgeBreakTest` (`t = 1`, `Finset.univ.erase sender`, `2 ≤ n`) breaks `dsAcceptAllSig` with
  advantage `1` in exact `8` calls against every simulator (`DSThresholdWithin 1` and `t = n - 1`
  at `n = 2`; `t ≠ 1`, `1 ≤ |C| < n - 1` not claimed). `dsThresholdBreakTest` (`t = 0`,
  `|C| = n - 2`, `3 ≤ n`; `|C| = 1 = t + 1` at `n = 3`) breaks every `S` in exact `9` calls
  (`n = 2` with `sender ∈ C` makes `fbc` agreement vacuous; `t ≥ 1`, `1 ≤ |C| < n - 2` not claimed).

## Main definitions

* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordOfEUFCMAForger`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsAcceptAllSig`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsForgeBreakTest`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsThresholdBreakTest`.

## Main results

* **Budgets** — `Cslib.Crypto.Protocols.UC.DolevStrong.dsHybrid_isBounded_univ`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.not_isExtQueryBounded_one_dsHybrid`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordSimOfEUFCMA_isExtQueryBounded_two`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.not_isExtQueryBounded_one_dsWordSimOfEUFCMA`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordSimOfEUFCMA_isBounded_univ`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordSimOfEUFCMA_isBounded_of_detSign`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.withinAllQueries_dsWordOfEUFCMAForger_univ`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.withinAllQueries_dsWordOfEUFCMAForger_at_sender`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.withinAllQueries_dsWordOfEUFCMAForger_erase_sender`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.withinAllQueries_dsWordOfEUFCMAForger_zero`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.not_withinAllQueries_zero_dsWordOfEUFCMAForger`.
* **Bounds and transfers** —
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsOfEUFCMA_indistinguishableWithin_empty_or_univ`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsOfEUFCMA_indistinguishableWithin_of_le_one`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.ucAdvantage_dsWordProtocolOfEUFCMA_le_eufCma_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsOfEUFCMA_indistinguishableWithin_at_of_transfer`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsOfEUFCMA_indistinguishableWithin_card_le_of_transfer`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsOfEUFCMA_indistinguishableWithin_of_transfer`.
* **Separations** — `Cslib.Crypto.Protocols.UC.DolevStrong.dsForgeBreakTest_ucWithinCalls_iff`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.ucDummyGame_dsOfEUFCMA_forgeBreak_eq_pure_true`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.ucGame_fbc_forgeBreak_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.advantage_dsAcceptAllSig_forgeBreak_eq_one`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.not_indistinguishableWithin_dsAcceptAllSig`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.not_realizes_dsWordProtocolOfEUFCMA_acceptAll`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsThresholdBreakTest_ucWithinCalls_iff`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.ucDummyGame_dsOfEUFCMA_thresholdBreak_eq_pure_true`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.ucGame_fbc_thresholdBreak_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.advantage_dsOfEUFCMA_thresholdBreak_eq_one`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.not_indistinguishableWithin_of_threshold_zero`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.not_realizes_dsWordProtocolOfEUFCMA_zero`.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983], §4.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4.
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988].
-/

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open OracleComp (IsCostBounded isCostBounded_map_iff)
open ProbOracleComp (isCostBounded_sample_bind runWith runWith_bind runWith_query runWith_pure)
open Cslib.Crypto.Protocols.UC.Machine (closeEval runFrom_bind runFrom_query runFrom_pure)
open Function (update update_self update_of_ne update_eq_self)
open Cslib.Crypto.Protocols.UC.SyncNetState (onInput onBackdoor registerKey prevInbox)
open scoped NNReal BigOperators

/-! ### Shared definitions and local helpers -/

/-- Explicit EUF-CMA forger of `advantage_dsWordProtocolOfEUFCMA_le_eufCma_of_card_le`. -/
@[expose] def dsWordOfEUFCMAForger {n : ℕ} {AdvQ AdvR : Type} (S : WordSignatureScheme)
    (sender : Fin n) (t : ℕ) (A : ExecAdversary n (BroadcastInput (List Bool))
      (BroadcastOutput (List Bool)) (DSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n (BroadcastInput (List Bool))
      (BroadcastOutput (List Bool)) AdvQ AdvR) (draw : Computational.Sampler) : Forger :=
  syncSigForger S n sender (t + 1) C
    (absorbHybrid C (dsHybrid n sender t (List Bool)) (absorbAdversary C A Z)) draw

/-- Deterministic, zero-coin `WordSignatureScheme` whose verifier unconditionally returns `true`. -/
@[expose] def dsAcceptAllSig : WordSignatureScheme :=
  { keyGen := fun _ => pure ([], []), sign := fun _ _ => pure [], verify := fun _ _ _ => true
    keyGen_ppt := by realize_ppt, sign_ppt := by realize_ppt, verify_polyTime := by realize_ppt
    verify_sign := fun _ _ _ _ _ _ _ => rfl }

private abbrev DSSigQ (n : ℕ) := RoutedNetQ n (BroadcastInput (List Bool)) (DSSigFullNetQ n)
private abbrev DSSigR (n : ℕ) := RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n)
private abbrev DSSigSpec (n : ℕ) :=
  execSpec n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) (DSSigQ n) (DSSigR n)
private abbrev DSSigEnv (n : ℕ) :=
  Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) (DSSigQ n) (DSSigR n)
private abbrev DSH (n : ℕ) := DSHybridState n (List Bool)
private abbrev SN (n : ℕ) := SyncNetState n (SyncSignedChain n)

private theorem peel_query_bind {Q β : Type} {spec : Q → Type} {coin : ℕ → ℕ} {q : Q} (r : spec q)
    {k : spec q → ProbOracleComp spec β} {B : ℕ}
    (h : IsCostBounded (Sum.elim coin (fun _ => 1)) (ProbOracleComp.query q >>= k) B) :
    1 ≤ B ∧ IsCostBounded (Sum.elim coin (fun _ => 1)) (k r) (B - 1) :=
  ⟨(IsCostBounded.liftBind_iff.mp h).1, (IsCostBounded.liftBind_iff.mp h).2 r⟩

private theorem mapM_cost_zero {ι α β : Type} {spec : OracleSpec.{0, 0} ι} {c : ι → ℕ}
    {f : α → OracleComp spec β} (l : List α) (h : ∀ a, IsCostBounded c (f a) 0) :
    IsCostBounded c (l.mapM f) 0 := by
  simpa only [Nat.mul_zero] using IsCostBounded.mapM (cost := c) (n := 0) fun a (_ : a ∈ l) => h a

private theorem exists_valid_sig (S : WordSignatureScheme) (κ : ℕ) :
    ∃ pk sig : List Bool, S.verify pk [] sig = true :=
  let ⟨⟨pk, sk⟩, hkp⟩ := (S.keyGen κ).eval.support_nonempty
  let ⟨sig, hs⟩ := (S.sign sk []).eval.support_nonempty
  ⟨pk, sig, S.verify_sign κ pk sk hkp [] sig hs⟩

private def dsInbox {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (net : SN n) (i : Fin n) :=
  (verifiedInbox S sender net.pks net.currentRound
    (if net.currentRound = 0 then ∅ else net.prevInbox i)).image SyncSignedChain.toChain

/-! ### 1. Concrete query and call budgets with tight lower bounds -/

section Budgets

/-- At `C = Finset.univ`, the open machine `dsHybrid` makes `0` subroutine calls and `0` coins. -/
theorem dsHybrid_isBounded_univ {n : ℕ} (sender : Fin n) (t κ : ℕ) (M : Type) [DecidableEq M] :
    (dsHybrid n sender t M κ Finset.univ).IsBounded 0 := ⟨.pure _ 0, fun q _ => by
  rcases q with ⟨_, _⟩ | ⟨⟨_⟩⟩ <;>
    simp only [dsHybrid, StateT.run, Finset.mem_univ, ↓reduceIte] <;> exact .pure _ 0⟩

/-- Tightness of `dsHybrid_polyBounded`'s budget `2` for nonempty `M` and `C ≠ Finset.univ`. -/
theorem not_isExtQueryBounded_one_dsHybrid {n : ℕ} (sender : Fin n) (t κ : ℕ) (M : Type)
    [DecidableEq M] [Nonempty M] {C : Finset (Fin n)} (hC : C ≠ Finset.univ) :
    ¬ (dsHybrid n sender t M κ C).IsExtQueryBounded 1 := fun hb => by
  obtain ⟨i, hi⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hC)
  have hq := hb (.inr (.stepParty i)) { senderInput := some (Classical.arbitrary M) }
  simp only [dsHybrid, StateT.run, hi, ↓reduceIte] at hq
  obtain ⟨-, hc⟩ := peel_query_bind (some (.inbox 0 ∅)) hq
  by_cases his : i = sender <;> simp only [dsRoundCompute, his, ne_eq, not_true_eq_false,
    Nat.not_lt_zero, or_self, ↓reduceIte, Nat.sub_self] at hc <;>
    exact Nat.not_succ_le_zero 0 (peel_query_bind none hc).1

variable {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (t κ : ℕ)

private theorem runFrom_lift_query {C : Finset (Fin n)} (a : SyncSigSimState n)
    (d : (dsWordSim n sender t κ C).State)
    (q : RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool))) :
    (dsWordSim n sender t κ C).runFrom
        ((outerReply (OuterR₁ := SyncSigRealR n) <$> queryNet q) >>= fun r => pure (r, a)) d =
      Prod.map (outerReply ·, a) id <$> ((dsWordSim n sender t κ C).handle q).run d := by
  rw [bind_map_left, bind_pure_comp, Machine.runFrom_map, queryNet, runFrom_query]

private theorem dsWordSimOfEUFCMA_handle_cost (C : Finset (Fin n)) (coin : ℕ → ℕ)
    (hcoin : ∀ k, coin k ≤ 1) (q : DSSigQ n) (sA : (syncSigSim S n sender (t + 1) κ C).State)
    (sD : (dsWordSim n sender t κ C).State) (hsub : ∀ sq, IsCostBounded (Sum.elim coin (fun _ => 0))
      (((syncSigSim S n sender (t + 1) κ C).handle sq).run sA) 0) :
    IsCostBounded (Sum.elim coin (fun _ => 1))
      (((dsWordSimOfEUFCMA S n sender t κ C).handle q).run (sA, sD))
      (if C = Finset.univ then 0 else 2) := by
  have hD : (dsWordSim n sender t κ C).IsBounded 2 := by
    simpa only [Polynomial.eval_ofNat] using dsWordSim_polyBounded n sender t κ C
  have hle : ∀ r, Sum.elim coin (fun _ : RoutedNetQ n (BroadcastInput (List Bool))
      (BroadcastBackQ n (List Bool)) => 1) r ≤ 1 := fun r => by cases r <;> simp [hcoin]
  refine (isCostBounded_map_iff _ _ _).mpr ?_
  rcases q with p | (⟨⟨i⟩⟩ | sq)
  · exact (runFrom_lift_query sender t κ sA sD (.inl p)).symm ▸
      (isCostBounded_map_iff _ _ _).mpr (.pure _ _)
  · refine (runFrom_lift_query sender t κ sA sD (.inr (.inl (.stepParty i)))).symm ▸
      (isCostBounded_map_iff _ _ _).mpr ?_
    rcases eq_or_ne C Finset.univ with rfl | hU
    · simpa only [dsWordSim, StateT.run, Finset.mem_univ, ↓reduceIte] using .pure _ 0
    · simpa only [hU, ↓reduceIte] using (hD.2 (.inr (.inl (.stepParty i))) sD).of_le hle
  · let cMid : ℕ ⊕ RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)) → ℕ
      | .inl k => coin k | .inr (.inr (.inr _)) => 0 | .inr _ => 2
    let f : SyncSigRealR n → DSSigR n := fun r => .inr (.inr r)
    have hs : IsCostBounded (Sum.elim coin (fun _ => 0))
        ((f <$> (syncSigSim S n sender (t + 1) κ C).handle sq).run sA) 0 := by
      simpa only [StateT.run_map, isCostBounded_map_iff] using hsub sq
    have hlift : IsCostBounded cMid (liftSubNet (In := BroadcastInput (List Bool))
        (Out := BroadcastOutput (List Bool)) (NetQ := DSNetQ n) (NetR := DSNetR)
        ((f <$> (syncSigSim S n sender (t + 1) κ C).handle sq).run sA)) 0 := hs.interpret fun
      | .inl k => IsCostBounded.query (cost := cMid) (Sum.inl k)
      | .inr iq => (isCostBounded_map_iff _ _ _).mpr (.query (cost := cMid) (.inr (.inr (.inr iq))))
    refine (IsCostBounded.run_interpret (cost := cMid) (fun req s => ?_) hlift sD).mono (by omega)
    rcases req with k | (_ | (_ | _)) <;> try exact .pure _ _
    · change IsCostBounded _ (ProbOracleComp.sample (ProbComp.unifFin k) >>= fun u => pure (u, s)) _
      exact (IsCostBounded.query (cost := Sum.elim coin (fun _ => 1)) (Sum.inl k)).bind_pure
    · exact (hD.2 _ s).of_le hle

/-- `dsWordSimOfEUFCMA` makes at most `2` external `fbc` queries per activation, uniformly. -/
theorem dsWordSimOfEUFCMA_isExtQueryBounded_two (C : Finset (Fin n)) :
    (dsWordSimOfEUFCMA S n sender t κ C).IsExtQueryBounded 2 := fun q ⟨sA, sD⟩ =>
  (dsWordSimOfEUFCMA_handle_cost S sender t κ C (fun _ => 0) (fun _ => Nat.zero_le 1) q sA sD
    fun _ => .of_forall_cost_eq_zero (fun r => by cases r <;> rfl) _).mono (by split_ifs <;> omega)

/-- Tightness of `dsWordSimOfEUFCMA_isExtQueryBounded_two` whenever `C ≠ Finset.univ`. -/
theorem not_isExtQueryBounded_one_dsWordSimOfEUFCMA {C : Finset (Fin n)} (hC : C ≠ Finset.univ) :
    ¬ (dsWordSimOfEUFCMA S n sender t κ C).IsExtQueryBounded 1 := fun hb => by
  obtain ⟨i, hi⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hC)
  let sA : SyncSigSimState n := { keys := fun _ => ⟨[], []⟩, net := { corrupt := C } }
  let sD : DSWordSimState n :=
    { hybrid.nextRound := fun _ => t + 1, syncSig := { corrupt := C, currentRound := t + 1 } }
  have hq := (isCostBounded_map_iff _ _ _).mp
    (runFrom_lift_query sender t κ sA sD (.inr (.inl (.stepParty i))) ▸
      (isCostBounded_map_iff _ _ _).mp (hb (.inr (.inl (.stepParty i))) (sA, sD)))
  simp only [dsWordSim, StateT.run, sD, hi, Nat.succ_ne_zero, false_and, and_self, ↓reduceIte] at hq
  exact Nat.not_succ_le_zero 0 (peel_query_bind (.inr .ack) (peel_query_bind (.inr .ack) hq).2).1

private theorem dsWordSimOfEUFCMA_isBounded_aux {qK : ℕ} (C : Finset (Fin n))
    (hK : ∀ i ∉ C, (S.keyGen κ).IsQueryBounded qK)
    (hS : ∀ i ∉ C, ∀ sk m, (S.sign sk m).IsQueryBounded 0) :
    (dsWordSimOfEUFCMA S n sender t κ C).IsBounded
      (max ((n - C.card) * qK) (if C = Finset.univ then 0 else 2)) := by
  refine ⟨?_, fun q ⟨a, d⟩ => ((dsWordSimOfEUFCMA_handle_cost S sender t κ C (fun _ => 1)
    (fun _ => le_rfl) q a d fun sq => ?_).of_le fun r => by cases r <;> rfl).mono (le_max_right ..)⟩
  · have hk := OracleComp.isCostBounded_pi_sum (cost := fun _ => 1) (programs := fun i : Fin n =>
        if i ∈ C then pure ⟨[], []⟩ else (fun p => (⟨p.1, p.2⟩ : SyncSigKeyPair)) <$> S.keyGen κ)
      (c := fun i => if i ∉ C then qK else 0) fun i => by
        by_cases hi : i ∈ C <;> simp only [hi, not_true_eq_false, not_false_eq_true, ↓reduceIte]
        · exact .pure _ 0
        · exact (isCostBounded_map_iff _ _ _).mpr (hK i hi)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      Finset.filter_notMem_eq_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin] at hk
    exact ((IsCostBounded.pure _ 0).bind_zero_left fun _ =>
      ((isCostBounded_map_iff _ _ _).mpr hk).bind_pure).mono (le_max_left _ _)
  · let cost : ℕ ⊕ SyncSigIdealQ n → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)
    have hq : ∀ iq, IsCostBounded cost (queryNet (NetR := SyncSigIdealR n) iq) 0 :=
      fun iq => IsCostBounded.query (cost := cost) (Sum.inr iq)
    have hs : ∀ {α : Type} {p : ProbComp α}, p.IsQueryBounded 0 →
        IsCostBounded cost (ProbOracleComp.sample (spec := netSpec _ (SyncSigIdealR n)) p) 0 :=
      fun hp => (Machine.isQueryBounded_sample hp).of_le fun r => by cases r <;> simp [cost]
    have hb : ∀ i ∉ C, ∀ sk r pks prev chs, (signRoundBatch S sender i sk r pks prev
        chs).IsQueryBounded 0 := fun i hi sk _ _ _ _ =>
      (isCostBounded_map_iff _ _ _).mpr (mapM_cost_zero _ (hS i hi sk))
    have hpoll : IsCostBounded cost (pollSyncSigParties n) 0 := by
      simpa only [pollSyncSigParties, Nat.mul_zero] using OracleComp.isCostBounded_pi (cost := cost)
        (c := 0) fun i => (isCostBounded_map_iff _ _ _).mpr (hq (.inr (.inspectParty i)))
    rcases sq with _ | ⟨⟨_⟩⟩ | ⟨i, x⟩ | (_ | i | ⟨_, _⟩ | _) <;>
      dsimp only [syncSigSim, StateT.run] <;> try exact .pure _ 0
    all_goals try (split_ifs <;> first | exact .pure _ 0 | exact (hq _).bind_pure)
    · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] <;> try exact .pure _ 0
      cases x <;> first | exact .pure _ 0 | exact hpoll.bind_pure
    · split_ifs with hc <;> try exact .pure _ 0
      refine (hq _).bind_zero_left fun _ => ?_
      split_ifs <;> first | exact (hs (hb i hc.1 _ _ _ _ _)).bind_pure | exact .pure _ 0
    · split_ifs <;> try exact .pure _ 0
      refine hpoll.bind_zero_left fun _ => ?_
      split_ifs <;> try exact .pure _ 0
      refine (mapM_cost_zero _ fun p : _ × _ => hq (.inr (.inject p.1 p.2))).bind_zero_left fun _ =>
        (hs ?_).bind_zero_left fun _ => (hq _).bind_pure
      simpa only [sampleMissingOutboxes, Nat.mul_zero] using OracleComp.isCostBounded_pi (c := 0)
        fun j => by split_ifs with hj <;> first | exact hb j hj.1 _ _ _ _ _ | exact .pure _ 0

/-- At `C = Finset.univ`, `dsWordSimOfEUFCMA` makes `0` external queries and `0` private coins. -/
theorem dsWordSimOfEUFCMA_isBounded_univ :
    (dsWordSimOfEUFCMA S n sender t κ Finset.univ).IsBounded 0 := by
  simpa using dsWordSimOfEUFCMA_isBounded_aux (qK := 0) S sender t κ Finset.univ
    (fun i hi => (hi (Finset.mem_univ i)).elim) (fun i hi => (hi (Finset.mem_univ i)).elim)

/-- Total-call budget `max ((n - C.card) * qK) 2` for `qK`-coin `S.keyGen κ` and `0`-coin `sign`. -/
theorem dsWordSimOfEUFCMA_isBounded_of_detSign {qK : ℕ} (C : Finset (Fin n))
    (hK : (S.keyGen κ).IsQueryBounded qK) (hS : ∀ sk m, (S.sign sk m).IsQueryBounded 0) :
    (dsWordSimOfEUFCMA S n sender t κ C).IsBounded (max ((n - C.card) * qK) 2) :=
  (dsWordSimOfEUFCMA_isBounded_aux S sender t κ C (fun _ _ => hK) (fun _ _ => hS)).mono
    (by split_ifs <;> omega)

private abbrev dsForgeComp (C : Finset (Fin n)) (target : Fin n) :=
  (dsRoutedHybrid sender t κ C (SyncSigRealQ n) (SyncSigRealR n)).comp
    (syncSigForgeMachine S n sender (t + 1) C target)
private abbrev dsHW (C : Finset (Fin n)) :=
  hybridWrap (NQ := SyncSigRealQ n) (NR := SyncSigRealR n) (dsHybrid n sender t (List Bool) κ C)

private theorem runFrom_forge_absorbHybrid (C : Finset (Fin n)) (target : Fin n) (Z' : DSSigEnv n)
    (z : List Bool) (sF : (syncSigForgeMachine S n sender (t + 1) C target).State) :
    (syncSigForgeMachine S n sender (t + 1) C target).runFrom
        (absorbHybrid C (dsHybrid n sender t (List Bool)) Z' κ z) sF =
      (fun ⟨a, _, sF'⟩ => (a, sF')) <$> (dsForgeComp S sender t κ C target).runFrom (Z' κ z)
        (({} : DSH n), sF) := by
  let W := dsRoutedHybrid sender t κ C (SyncSigRealQ n) (SyncSigRealR n)
  let F := syncSigForgeMachine S n sender (t + 1) C target
  rw [show absorbHybrid C (dsHybrid n sender t (List Bool)) Z' κ z = Prod.fst <$> W.runFrom (Z' κ z)
    ({} : DSH n) from (congrArg (· >>= _) (ProbOracleComp.sample_pure _)).trans (pure_bind _ _)]
  exact (Machine.runFrom_map F Prod.fst _ sF).trans ((congrArg ((fun ⟨a, _, sF'⟩ => (a, sF')) <$> ·)
    (Machine.runFrom_comp W F (Z' κ z) _ sF)).trans (Functor.map_map _ _ _)).symm

private theorem dsForgeComp_of_pure {C : Finset (Fin n)} {target : Fin n} {q} {sH : DSH n}
    {sF : SyncSigForgeState n} {y}
    (hr : ((routeCorrupt C (dsHW sender t κ C)).handle q).run sH = pure y) :
    ((dsForgeComp S sender t κ C target).handle q).run (sH, sF) = pure (y.1, (y.2, sF)) :=
  (congrArg (fun p => Equiv.prodAssoc _ _ _ <$>
    (syncSigForgeMachine S n sender (t + 1) C target).runFrom p sF) hr).trans (map_pure _ _)

private theorem dsForgeComp_inr_inr {C : Finset (Fin n)} {target : Fin n} {α : Type}
    (nq : DSNetQ n ⊕ SyncSigRealQ n) (sH : DSH n) (sF : SyncSigForgeState n)
    {f : α → (DSNetR ⊕ SyncSigRealR n) × DSH n} {p}
    (h : ((dsHW sender t κ C).handle (.inr nq)).run sH = f <$> p) :
    ((dsForgeComp S sender t κ C target).handle (.inr (.inr nq))).run (sH, sF) =
      (fun ⟨a, sF'⟩ => ((.inr (f a).1 : DSSigR n), ((f a).2, sF'))) <$>
        (syncSigForgeMachine S n sender (t + 1) C target).runFrom p sF :=
  let F := syncSigForgeMachine S n sender (t + 1) C target
  ((congrArg (fun u => Equiv.prodAssoc _ _ _ <$> F.runFrom u sF)
    ((routeCorrupt_handle_inr_inr C (dsHW sender t κ C) nq sH).trans
      ((congrArg _ h).trans (Functor.map_map _ _ _)))).trans
    ((congrArg _ (Machine.runFrom_map F _ _ sF)).trans (Functor.map_map _ _ _)))

private theorem dsForgeComp_handle_inl (C : Finset (Fin n)) (target i : Fin n)
    (x : BroadcastInput (List Bool)) (sH : DSH n) (sF : SyncSigForgeState n) :
    ((dsForgeComp S sender t κ C target).handle (.inl (i, x))).run (sH, sF) =
      pure (if i ∈ C then (none, (sH, sF)) else match x with
        | .broadcast m => (none, (sH.recordSenderInput sender i m, sF))
        | .poll => ((sH.decided t i).map .delivered, (sH, sF))) := by
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
  · exact dsForgeComp_of_pure S sender t κ
      ((routeCorrupt_handle_inl C (dsHW sender t κ C) i x sH).trans (ite_eq_left hi))
  · cases x <;> refine dsForgeComp_of_pure S sender t κ (y := (_, _)) ((routeCorrupt_handle_inl C
      (dsHW sender t κ C) i _ sH).trans ((ite_eq_right hi).trans ((hybridWrap_handle_inl
        (dsHybrid n sender t (List Bool) κ C) (i, _) sH).trans ?_))) <;>
      simp only [dsHybrid, StateT.run, hi, ↓reduceIte, liftParty_pure] <;> rfl

private theorem dsForgeComp_handle_stepParty (C : Finset (Fin n)) (target i : Fin n)
    (sH : DSH n) (sF : SyncSigForgeState n) :
    ((dsForgeComp S sender t κ C target).handle (.inr (.inr (.inl (.stepParty i))))).run (sH, sF) =
      if i ∈ C ∨ sF.latch.isSome then pure (.inr (.inl .ack), (sH, sF))
      else
        let step := dsRoundCompute sender t i sF.net.currentRound (dsInbox S sender sF.net i) sH
        match step.2 with
        | none => pure (.inr (.inl .ack), (step.1, sF))
        | some chains => (fun y => (.inr (.inl .ack), (step.1, y.2))) <$>
            syncSigForgeLive S sender (t + 1) C target (fun msg => ProbOracleComp.query ((), msg))
              (.inl (i, .sendRound sF.net.currentRound chains)) sF := by
  let F := syncSigForgeMachine S n sender (t + 1) C target
  let g : (DSNetR × DSH n) × F.State → DSSigR n × (DSH n × SyncSigForgeState n) :=
    fun ⟨⟨r, sH'⟩, sF'⟩ => (.inr (.inl r), (sH', sF'))
  refine (dsForgeComp_inr_inr S sender t κ (.inl (.stepParty i)) sH sF
    (hybridWrap_handle_inr_inl (dsHybrid n sender t (List Bool) κ C) (.stepParty i) sH)).trans ?_
  change g <$> F.runFrom (liftParty (((dsHybrid n sender t (List Bool) κ C).handle
    (.inr (.stepParty i))).run sH)) sF = _
  by_cases hi : i ∈ C
  · simp only [dsHybrid, StateT.run, hi, true_or, ↓reduceIte, liftParty_pure]
    exact (congrArg (g <$> ·) (runFrom_pure F _ sF)).trans (map_pure _ _)
  simp only [dsHybrid, StateT.run, hi, false_or, ↓reduceIte, liftParty_bind, liftParty_query]
  refine (congrArg (g <$> ·) ((runFrom_bind F _ _ sF).trans
    (congrArg (· >>= _) (runFrom_query F _ sF)))).trans ?_
  cases hl : sF.latch with
  | some _ =>
    refine (congrArg (g <$> ·) ((congrArg (· >>= _) (show (F.handle (.inl (i, .readInbox))).run sF =
      pure (none, sF) by simp [F, syncSigForgeMachine, StateT.run, hl, syncSigExecDefault])).trans
      (pure_bind _ _))).trans ?_
    simp only [Option.isSome_some, ↓reduceIte, liftParty_pure]
    exact (congrArg (g <$> ·) (runFrom_pure F _ sF)).trans (map_pure _ _)
  | none =>
    have hF : ∀ q, (F.handle q).run sF = syncSigForgeLive S sender (t + 1) C target
        (fun msg => ProbOracleComp.query ((), msg)) q sF :=
      fun q => by simp [F, syncSigForgeMachine, StateT.run, hl]
    refine (congrArg (g <$> ·) ((congrArg (· >>= _) ((hF _).trans (show _ = pure (some (.inbox
      sF.net.currentRound (dsInbox S sender sF.net i)), sF) by
        simp [syncSigForgeLive, hi, dsInbox]))).trans (pure_bind _ _))).trans ?_
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    cases (dsRoundCompute sender t i sF.net.currentRound (dsInbox S sender sF.net i) sH).2 with
    | none => exact (congrArg (g <$> ·) ((congrArg (F.runFrom · sF) (liftParty_pure _)).trans
        (runFrom_pure F _ sF))).trans (map_pure _ _)
    | some chains =>
      exact (congrArg (g <$> ·) ((congrArg (F.runFrom · sF) ((congrArg liftParty
        (bind_pure_comp _ _)).trans ((liftParty_map _ _).trans (congrArg _ (liftParty_query _ _))))
        ).trans ((Machine.runFrom_map F _ _ sF).trans (congrArg _ ((runFrom_query F _ sF).trans
          (hF _)))))).trans (Functor.map_map _ _ _)

private def remOne (u : Fin n) (s : SN n) : ℕ :=
  if u = sender ∧ s.currentRound = 0 ∧ s.ready sender = false then 1 else 0

private theorem dsForge_step_le_one {C : Finset (Fin n)} {u : Fin n} {γ : Type} (i : Fin n)
    (hr : u = sender ∨ t = 0) (h : DSH n) (s : SyncSigForgeState n) (hc0 : s.net.corrupt = C)
    (K : DSSigR n × (DSH n × SyncSigForgeState n) → FunctionOracleComp Unit γ)
    (hK : ∀ r a b, b.net.corrupt = C → (K (r, a, b)).IsQueryBounded (remOne sender u b.net)) :
    (((dsForgeComp S sender t κ C u).handle (.inr (.inr (.inl (.stepParty i))))).run (h, s)
      >>= K).IsQueryBounded (remOne sender u s.net) := by
  refine (congrArg (· >>= K) (dsForgeComp_handle_stepParty S sender t κ C u i h s)).symm ▸ ?_
  by_cases hst : i ∈ C ∨ s.latch.isSome <;> simp only [hst, ↓reduceIte, pure_bind] <;>
    try exact hK _ h s hc0
  have hiC : i ∉ C := (not_or.mp hst).1
  split <;> try (simpa only [pure_bind] using hK _ _ s hc0)
  rename_i chs hc
  simp only [syncSigForgeLive, hiC, ↓reduceIte, bind_map_left, true_and]
  by_cases hgo : s.net.currentRound < t + 1 ∧ s.net.ready i = false <;>
    simp only [hgo, and_self, ↓reduceIte, bind_assoc, pure_bind, signRoundBatchM] <;>
    try exact hK _ _ s hc0
  by_cases hit : i = u <;> simp only [hit, ↓reduceIte]
  · subst u
    set vl := validSendList S sender i s.net.currentRound s.net.pks
      (if s.net.currentRound = 0 then ∅ else s.net.prevInbox i) chs
    have hl : vl.length ≤ remOne sender i s.net := by
      simp only [vl, validSendList, sortedFinsetList, Finset.length_sort]
      by_cases hr0 : s.net.currentRound = 0
      · dsimp only [dsRoundCompute] at hc
        split_ifs at hc with _ his
        · cases hs : h.senderInput <;> simp only [hs, Option.some.injEq, reduceCtorEq] at hc
          exact (Finset.card_filter_le _ _).trans (by simp [remOne, ← his, hr0, hgo.2, ← hc])
        · simp [← Option.some.inj hc, validSendChains]
      · obtain rfl : i = sender := hr.resolve_right fun _ => by omega
        refine (Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun c hm => by
          obtain ⟨-, hn, hmem⟩ := of_decide_eq_true (by
            simpa only [canSendFrom, hr0, ↓reduceIte] using (Finset.mem_filter.mp hm).2)
          obtain ⟨sc, hsc, hto⟩ := Finset.mem_image.mp hmem
          rw [verifiedInbox, ite_eq_right hr0] at hsc
          exact hn (Eq.mp (congrArg (i ∈ SyncSigChain.signers ·) hto) (List.mem_of_mem_head?
            (SyncSignedChain.verify_iff.mp (Finset.mem_filter.mp hsc).2).1)))).le.trans (by omega)
    refine ((isCostBounded_map_iff _ _ _).mpr ((IsCostBounded.mapM (n := 1) fun m
      (_ : m ∈ vl.map SyncSigChain.msg) => ProbOracleComp.IsQueryBounded.query (spec := fun _ :
        Unit × List Bool => List Bool) ((), m)).mono (by simpa using hl))).bind_zero_right fun _ =>
      (hK _ _ _ (by simp [onInput, hc0, hiC, hgo])).mono ?_
    by_cases his : i = sender <;>
      solve | simp [remOne, his] | simp [remOne, onInput, hc0, hiC, hgo, ← his]
  · refine ((isCostBounded_map_iff _ _ _).mpr (mapM_cost_zero _ fun m =>
      ProbOracleComp.IsQueryBounded.sample (S.sign (s.keys i).sk m))).bind_zero_left fun _ =>
      (hK _ _ _ (by simp [onInput, hc0, hiC, hgo])).mono ?_
    by_cases his : sender = i <;> simp [remOne, onInput, hc0, hiC, hgo, his]

private theorem dsForge_run_le_one {C : Finset (Fin n)} {u : Fin n} (hr : u = sender ∨ t = 0)
    (prog : ProbOracleComp (DSSigSpec n) Bool) : ∀ (h : DSH n) (s : SyncSigForgeState n),
      s.net.corrupt = C → ((dsForgeComp S sender t κ C u).runFrom prog (h, s)).IsQueryBounded
        (remOne sender u s.net) := by
  let M := dsForgeComp S sender t κ C u
  let F := syncSigForgeMachine S n sender (t + 1) C u
  induction prog using ProbOracleComp.induction with
  | pure _ => exact fun _ _ _ => .pure _ _
  | sample_bind m c ih => exact fun h s hc => ((runFrom_bind M _ c (h, s)).trans
      ((congrArg (· >>= _) (Machine.runFrom_query_inl M m (h, s))).trans
        (bind_map_left _ _ _))).symm ▸ isCostBounded_sample_bind fun v => ih v h s hc
  | query_bind q c ih =>
    intro h s hc
    refine ((runFrom_bind M _ c (h, s)).trans (congrArg (· >>= _) (runFrom_query M q _))).symm ▸ ?_
    have hp {x} (he : (M.handle q).run (h, s) = pure x) :=
      (congrArg (· >>= fun y => M.runFrom (c y.1) y.2) he).trans (pure_bind x _)
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (⟨⟨i⟩⟩ | sq))
    · refine (hp (dsForgeComp_handle_inl S sender t κ C u i x h s)).symm ▸ ?_
      by_cases hi : i ∈ C <;> cases x <;> simp only [hi, ↓reduceIte] <;> exact ih _ _ s hc
    · refine (hp (dsForgeComp_of_pure S sender t κ (q := .inr (.inl (i, x))) (y := (.inl none, h))
        ((routeCorrupt_handle_inr_inl C (dsHW sender t κ C) i x h).trans ?_))).symm ▸
        ih (.inl none) h s hc
      by_cases hi : i ∈ C <;> try exact ite_eq_right hi
      exact (ite_eq_left hi).trans ((congrArg _ ((hybridWrap_handle_inl (dsHybrid n sender t
        (List Bool) κ C) (i, x) h).trans (show _ = pure (none, h) by
          simp [dsHybrid, StateT.run, hi, liftParty_pure]))).trans (map_pure _ _))
    · exact dsForge_step_le_one S sender t κ i hr h s hc _ fun r a b => ih r a b
    · obtain ⟨r, b, hF, hb, hl⟩ : ∃ (r : _) (b : SyncSigForgeState n), (F.handle (.inr sq)).run s =
          pure (r, b) ∧ b.net.corrupt = C ∧ remOne sender u b.net ≤ remOne sender u s.net := by
        dsimp only [F, syncSigForgeMachine, StateT.run]
        split_ifs <;> try exact ⟨_, s, rfl, hc, le_rfl⟩
        rcases sq with _ | ⟨⟨i⟩⟩ | ⟨i, x⟩ | (_ | _ | ⟨_, _⟩ | _) <;>
          dsimp only [syncSigForgeLive] <;> try exact ⟨_, _, rfl, hc, le_rfl⟩
        · split_ifs <;> exact ⟨_, _, rfl, by simp [hc], by simp [remOne]⟩
        · refine ⟨_, _, rfl, ?_, ?_⟩ <;> rw [routedPure_inl] <;> by_cases hi : i ∈ C <;>
            cases x <;> simp [hi, onInput, hc, remOne]
        all_goals refine ⟨_, _, rfl, ?_, ?_⟩ <;> rw [routedPure_inr] <;>
          dsimp only [onBackdoor] <;> split_ifs <;> simp [hc, remOne]
      exact (hp ((dsForgeComp_inr_inr S sender t κ (.inr sq) h s (hybridWrap_handle_inr_inr
        (dsHybrid n sender t (List Bool) κ C) sq h)).trans ((congrArg _
          ((runFrom_query F _ s).trans hF)).trans (map_pure _ _)))).symm ▸ (ih _ h b hb).mono hl

private theorem withinAllQueries_forgerAt_le_one (C : Finset (Fin n)) (u : Fin n)
    (hr : u = sender ∨ t = 0) (Z' : DSSigEnv n) (draw : Computational.Sampler) :
    Game.WithinAllQueries κ (if u = sender then 1 else 0) (syncSigForgerAt S n sender (t + 1) C
      (absorbHybrid C (dsHybrid n sender t (List Bool)) Z') draw u) := fun pk =>
  isCostBounded_sample_bind fun z => isCostBounded_sample_bind fun keys => by
    let s : SyncSigForgeState n := { keys := update keys u ⟨pk, []⟩, net := { corrupt := C } }
    change IsCostBounded _ ((syncSigForgeMachine S n sender (t + 1) C u).runFrom _ s >>= _) _
    rw [runFrom_forge_absorbHybrid S sender t κ C u Z' z s, bind_map_left]
    refine IsCostBounded.bind_pure ?_
    simpa [remOne, s] using dsForge_run_le_one S sender t κ hr (Z' κ z) {} s rfl

variable {AdvQ AdvR : Type} (A : ExecAdversary n (BroadcastInput (List Bool))
    (BroadcastOutput (List Bool)) (DSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR)
  (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) AdvQ AdvR)
  (draw : Computational.Sampler)

/-- At `C = Finset.univ`, `dsWordOfEUFCMAForger` makes `0` signing-oracle queries. -/
theorem withinAllQueries_dsWordOfEUFCMAForger_univ :
    Game.WithinAllQueries κ 0 (dsWordOfEUFCMAForger S sender t A Finset.univ Z draw) := fun _ => by
  simpa only [dsWordOfEUFCMAForger, syncSigForger, length_honestSignersList, Finset.card_univ,
    Fintype.card_fin, Nat.sub_self, ↓reduceIte] using .pure _ 0

/-- At `target = sender`, `syncSigForgerAt` behind `dsHybrid` makes at most `1` signing query. -/
theorem withinAllQueries_dsWordOfEUFCMAForger_at_sender (C : Finset (Fin n))
    (Z' : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (RoutedNetQ n (BroadcastInput (List Bool)) (DSSigFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n))) :
    Game.WithinAllQueries κ 1 (syncSigForgerAt S n sender (t + 1) C
      (absorbHybrid C (dsHybrid n sender t (List Bool)) Z') draw sender) := by
  simpa using withinAllQueries_forgerAt_le_one S sender t κ C sender (Or.inl rfl) Z' draw

/-- At `C = Finset.univ.erase sender`, `dsWordOfEUFCMAForger` makes at most `1` signing query. -/
theorem withinAllQueries_dsWordOfEUFCMAForger_erase_sender : Game.WithinAllQueries κ 1
    (dsWordOfEUFCMAForger S sender t A (Finset.univ.erase sender) Z draw) := fun pk => by
  dsimp only [dsWordOfEUFCMAForger, syncSigForger]
  by_cases h0 : (honestSignersList (Finset.univ.erase sender)).length = 0 <;>
    simp only [h0, ↓reduceIte] <;> try exact .pure _ 1
  refine isCostBounded_sample_bind fun idx => ?_
  have hidx : idx.val < (honestSignersList (Finset.univ.erase sender)).length := by omega
  set tgt := (honestSignersList (Finset.univ.erase sender)).getD idx.val sender
  have ht : tgt ∉ Finset.univ.erase sender :=
    mem_honestSignersList.mp (by simp [tgt, List.getD_eq_getElem?_getD, hidx])
  rw [show tgt = sender by simpa using ht]
  exact withinAllQueries_dsWordOfEUFCMAForger_at_sender S sender t κ draw _ _ pk

/-- At `t = 0`, `dsWordOfEUFCMAForger` makes `0` signing queries if `sender ∈ C`, else `≤ 1`. -/
theorem withinAllQueries_dsWordOfEUFCMAForger_zero (C : Finset (Fin n)) :
    Game.WithinAllQueries κ (if sender ∈ C then 0 else 1)
      (dsWordOfEUFCMAForger S sender 0 A C Z draw) := fun pk => by
  dsimp only [dsWordOfEUFCMAForger, syncSigForger]
  by_cases h0 : (honestSignersList C).length = 0 <;> simp only [h0, ↓reduceIte] <;>
    try exact .pure _ _
  refine isCostBounded_sample_bind fun idx => ?_
  have hidx : idx.val < (honestSignersList C).length := by omega
  set tgt := (honestSignersList C).getD idx.val sender
  have htC : tgt ∉ C := mem_honestSignersList.mp (by simp [tgt, List.getD_eq_getElem?_getD, hidx])
  refine (withinAllQueries_forgerAt_le_one S sender 0 κ C tgt (Or.inr rfl) _ draw pk).mono ?_
  by_cases hts : tgt = sender <;> simp [hts, show tgt = sender → sender ∉ C from (· ▸ htC)]

/-- Whenever `sender ∉ C`, a `2`-call environment forces at least `1` forger signing query. -/
theorem not_withinAllQueries_zero_dsWordOfEUFCMAForger {C : Finset (Fin n)} (hs : sender ∉ C) :
    let Z₀ : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
        (RoutedNetQ n (BroadcastInput (List Bool)) (DSSigFullNetQ n))
        (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n)) := fun _ _ => do
      let _ ← queryParty sender (.broadcast [])
      let _ ← queryAdv (.inr (.inl (.stepParty sender)))
      return true
    (∀ z, ucWithinCalls κ 2 ⟨C, Z₀, z⟩) ∧ ¬ Game.WithinAllQueries κ 0
      (dsWordOfEUFCMAForger S sender t (dummyAdversary n _ _) C Z₀ draw) := by
  intro Z₀
  refine ⟨fun _ => .liftBind (cost := fun _ => 1) _ _ 1 fun _ =>
    .liftBind (cost := fun _ => 1) _ _ 0 fun _ => .pure _ 0, fun hb => ?_⟩
  have hps : ∀ {α β : Type} (p : ProbComp α) (k : α → FunctionOracleComp Unit β),
      IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) (ProbOracleComp.sample p >>= k) 0 →
      ∃ a, IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) (k a) 0 := fun p => by
    induction p using OracleComp.induction with
    | pure a => exact fun k h => ⟨a, by simpa only [ProbOracleComp.sample_pure, pure_bind] using h⟩
    | query_bind _ _ ih => exact fun k h => ih 0 k ((IsCostBounded.liftBind_iff.mp
        (by rwa [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.sample_bind, bind_assoc] at h)).2 0)
  obtain ⟨j, hj, hget⟩ := List.getElem_of_mem (mem_honestSignersList.mpr hs)
  have h0 := hb []
  simp only [dsWordOfEUFCMAForger, absorbAdversary_dummy, syncSigForger,
    Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hj), ↓reduceIte,
    ProbOracleComp.sample_unifFin] at h0
  have h1 := (IsCostBounded.liftBind_iff.mp h0).2 ⟨j, by omega⟩
  rw [PFunctor.FreeM.bind_eq_bind, pure_bind] at h1
  dsimp only at h1
  rw [show (honestSignersList C).getD j sender = sender by
    simp [List.getD_eq_getElem?_getD, hj, hget]] at h1
  simp only [Sum.elim_inl, Nat.sub_zero, syncSigForgerAt] at h1
  obtain ⟨z, h2⟩ := hps _ _ h1
  obtain ⟨keys, h3⟩ := hps _ _ h2
  let M := dsForgeComp S sender t κ C sender
  let sF : SyncSigForgeState n := { keys := update keys sender ⟨[], []⟩, net := { corrupt := C } }
  change IsCostBounded _ ((syncSigForgeMachine S n sender (t + 1) C sender).runFrom _ sF >>= _) 0
    at h3
  rw [runFrom_forge_absorbHybrid S sender t κ C sender Z₀ z sF, bind_map_left, bind_pure_comp,
    isCostBounded_map_iff] at h3
  have hbc : (M.handle (.inl (sender, .broadcast []))).run ({}, sF) =
      pure (none, ({ senderInput := some [] }, sF)) :=
    (dsForgeComp_handle_inl S sender t κ C sender sender (.broadcast []) {} sF).trans (by
      simp only [hs, ↓reduceIte, DSHybridState.recordSenderInput, Option.isNone_none, and_self]
      rfl)
  have hrun : M.runFrom (Z₀ κ z) ({}, sF) = (M.handle (.inr (.inr (.inl (.stepParty sender))))).run
      ({ senderInput := some [] }, sF) >>= fun x => pure (true, x.2) :=
    (runFrom_bind M _ _ _).trans ((congrArg (· >>= _) ((runFrom_query M _ _).trans hbc)).trans
      ((pure_bind _ _).trans ((runFrom_bind M _ _ _).trans
        (congrArg (· >>= _) (runFrom_query M _ _)))))
  have h4 : IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) _ 0 := hrun ▸ h3
  rw [dsForgeComp_handle_stepParty] at h4
  simp only [sF, hs, Option.isSome_none, Bool.false_eq_true, or_self, ↓reduceIte, dsRoundCompute,
    ne_eq, not_true_eq_false, Nat.not_lt_zero, syncSigForgeLive, Nat.zero_lt_succ, and_self,
    signRoundBatchM, validSendList, validSendChains, canSendFrom, decide_true,
    Finset.filter_singleton, sortedFinsetList_singleton, List.map_cons, List.map_nil,
    List.mapM_cons, List.mapM_nil, bind_assoc, bind_map_left] at h4
  exact Nat.not_succ_le_zero 0 (peel_query_bind [] h4).1

end Budgets

/-! ### 2. Unconditional zero-error endpoints and conditional EUF-CMA transfers -/

section ConcreteBounds

variable {n : ℕ} {AdvQ AdvR : Type} (S : WordSignatureScheme) (sender : Fin n)
  (A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
    (DSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR)

/-- Unconditional `0`-error bound on `C = ∅ ∨ C = Finset.univ` (covering `DSThresholdWithin 0`). -/
theorem dsOfEUFCMA_indistinguishableWithin_empty_or_univ (t : ℕ) {Resource : Type*} :
    Game.IndistinguishableWithin (ucGame (dsWordProtocolOfEUFCMA S n sender t) A)
      (ucGame (fbc n sender (List Bool)).toProtocol (compSim (dsWordSimOfEUFCMA S n sender t) A))
      (fun (_ : ℕ) (_ : Resource) test => test.corrupted = ∅ ∨ test.corrupted = Finset.univ)
      (fun _ _ => 0) := fun κ _ test hC => by
  dsimp only [ucGame]
  rw [exec_dsWordProtocolOfEUFCMA_eq, eval_exec_fbc_dsWordSimOfEUFCMA_eq S sender t A
    test.corrupted (hC.imp (fun h => by simp [h]) id)]
  rcases hC with h | h <;> rw [h] <;>
    (first | rw [eval_exec_syncSigProtocol_of_empty] | rw [eval_exec_syncSigProtocol_of_univ]) <;>
    rw [exec_compSim, absorbAdversary_dummy, Game.advantage_self]

/-- Unconditional `0`-error `Game.IndistinguishableWithin` when `n ≤ 1`, for arbitrary `Within`. -/
theorem dsOfEUFCMA_indistinguishableWithin_of_le_one (hn : n ≤ 1) (t : ℕ) {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) AdvQ AdvR → Prop} :
    Game.IndistinguishableWithin (ucGame (dsWordProtocolOfEUFCMA S n sender t) A)
      (ucGame (fbc n sender (List Bool)).toProtocol (compSim (dsWordSimOfEUFCMA S n sender t) A))
      Within (fun _ _ => 0) := fun κ _ test _ =>
  dsOfEUFCMA_indistinguishableWithin_empty_or_univ S sender A t κ () test <| by
    by_cases hs : sender ∈ test.corrupted
    · exact Or.inr (Finset.eq_univ_iff_forall.mpr fun i => (Fin.ext (by omega) : i = sender) ▸ hs)
    · exact Or.inl (Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
        hs ((Fin.ext (by omega) : i = sender) ▸ hi))

/-- Unconditional pointwise `ucGame` EUF-CMA bound with loss `n - test.corrupted.card`. -/
theorem ucAdvantage_dsWordProtocolOfEUFCMA_le_eufCma_of_card_le (t : ℕ)
    (test : UCTest n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) AdvQ AdvR)
    (hC : test.corrupted.card ≤ t ∨ test.corrupted = Finset.univ) (κ : ℕ) :
    Game.advantage (ucGame (dsWordProtocolOfEUFCMA S n sender t) A test κ)
        (ucGame (fbc n sender (List Bool)).toProtocol
          (compSim (dsWordSimOfEUFCMA S n sender t) A) test κ) ≤
      ((n - test.corrupted.card : ℕ) : ℝ≥0) * Game.succProbability (S.eufCmaGame
        (dsWordOfEUFCMAForger S sender t A test.corrupted test.env (fun _ => pure test.aux))
        κ).eval := by
  simpa only [ucGame, dsWordOfEUFCMAForger, Computational.sampled, ProbComp.eval_pure,
    PMF.pure_bind] using advantage_dsWordProtocolOfEUFCMA_le_eufCma_of_card_le S sender t A
      test.corrupted hC test.env (fun _ => pure test.aux) κ

variable {UCRes SigRes : Type*} {WithinUC : ℕ → UCRes →
    UCTest n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) AdvQ AdvR → Prop}
  {WithinSig : ℕ → SigRes → Forger → Prop} {ε : ℕ → SigRes → ℝ≥0} (mapRes : ℕ → UCRes → SigRes)
  (hSig : Game.SuccWithin (fun F κ => (S.eufCmaGame F κ).eval) WithinSig ε)
include hSig

/-- **Conditional transfer helper (#5285, not a standalone computational security theorem):**
assumes caller-supplied reduction admissibility `htransfer` at fixed `C` with loss `n - C.card`. -/
theorem dsOfEUFCMA_indistinguishableWithin_at_of_transfer (t : ℕ) (C : Finset (Fin n))
    (hC : C.card ≤ t ∨ C = Finset.univ)
    (htransfer : ∀ κ r test, test.corrupted = C → WithinUC κ r test → C.Nonempty →
      C ≠ Finset.univ → WithinSig κ (mapRes κ r)
        (dsWordOfEUFCMAForger S sender t A C test.env (fun _ => pure test.aux))) :
    Game.IndistinguishableWithin (ucGame (dsWordProtocolOfEUFCMA S n sender t) A)
      (ucGame (fbc n sender (List Bool)).toProtocol (compSim (dsWordSimOfEUFCMA S n sender t) A))
      (fun κ r test => test.corrupted = C ∧ WithinUC κ r test)
      (fun κ r => ((n - C.card : ℕ) : ℝ≥0) * ε κ (mapRes κ r)) := fun κ r test ⟨htC, hw⟩ => by
  by_cases h0 : C = ∅ ∨ C = Finset.univ
  · exact (dsOfEUFCMA_indistinguishableWithin_empty_or_univ S sender A t κ () test
      (by simpa only [htC] using h0)).trans zero_le
  push Not at h0
  refine (ucAdvantage_dsWordProtocolOfEUFCMA_le_eufCma_of_card_le S sender A t test
    (htC.symm ▸ hC) κ).trans ?_
  rw [htC]
  exact mul_le_mul_of_nonneg_left (hSig κ (mapRes κ r) _
    (htransfer κ r test htC hw h0.1 h0.2)) zero_le

/-- **Conditional transfer helper (#5285, not a standalone computational security theorem):**
assumes caller-supplied `htransfer` across `DSThresholdWithin t` with loss `n - 1`. -/
theorem dsOfEUFCMA_indistinguishableWithin_card_le_of_transfer (t : ℕ)
    (htransfer : ∀ κ r test, DSThresholdWithin t κ r test → WithinUC κ r test →
      test.corrupted.Nonempty → test.corrupted ≠ Finset.univ → WithinSig κ (mapRes κ r)
        (dsWordOfEUFCMAForger S sender t A test.corrupted test.env (fun _ => pure test.aux))) :
    Game.IndistinguishableWithin (ucGame (dsWordProtocolOfEUFCMA S n sender t) A)
      (ucGame (fbc n sender (List Bool)).toProtocol (compSim (dsWordSimOfEUFCMA S n sender t) A))
      (fun κ r test => DSThresholdWithin t κ r test ∧ WithinUC κ r test)
      (fun κ r => ((n - 1 : ℕ) : ℝ≥0) * ε κ (mapRes κ r)) := fun κ r test ⟨hC, hw⟩ => by
  by_cases h0 : test.corrupted = ∅
  · exact (dsOfEUFCMA_indistinguishableWithin_empty_or_univ S sender A t κ () test
      (Or.inl h0)).trans zero_le
  refine (dsOfEUFCMA_indistinguishableWithin_at_of_transfer S sender A
    (WithinUC := fun κ' r' t' => DSThresholdWithin t κ' r' t' ∧ WithinUC κ' r' t') mapRes hSig t
    test.corrupted hC (fun κ' r' t' heq ⟨hc', hw'⟩ hn' hu' => by
      rw [← heq] at hn' hu' ⊢
      exact htransfer κ' r' t' hc' hw' hn' hu') κ r test ⟨rfl, hC, hw⟩).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Nat.sub_le_sub_left (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h0)) n)) zero_le

/-- **Conditional transfer helper (#5285, not a standalone computational security theorem):**
dishonest-majority (`t = n - 1`) specialization across all `C : Finset (Fin n)`. -/
theorem dsOfEUFCMA_indistinguishableWithin_of_transfer
    (htransfer : ∀ κ r test, WithinUC κ r test → test.corrupted.Nonempty →
      test.corrupted ≠ Finset.univ → WithinSig κ (mapRes κ r) (dsWordOfEUFCMAForger S sender
        (n - 1) A test.corrupted test.env (fun _ => pure test.aux))) :
    Game.IndistinguishableWithin (ucGame (dsWordProtocolOfEUFCMA S n sender (n - 1)) A)
      (ucGame (fbc n sender (List Bool)).toProtocol
        (compSim (dsWordSimOfEUFCMA S n sender (n - 1)) A))
      WithinUC (fun κ r => ((n - 1 : ℕ) : ℝ≥0) * ε κ (mapRes κ r)) := fun κ r test hw =>
  dsOfEUFCMA_indistinguishableWithin_card_le_of_transfer S sender A mapRes hSig (n - 1)
    (fun κ' r' t' _ => htransfer κ' r' t') κ r test ⟨card_le_pred_or_eq_univ _, hw⟩

end ConcreteBounds

/-! ### 3. Sharp concrete separations -/

section Separations

/-- Validity-breaking `8`-call `UCTest` (`t = 1`, `C = Finset.univ.erase sender`): broadcasts
`[false]`, injects `⟨[true], [⟨sender, []⟩]⟩`, drives round `2`, checks `some (.delivered none)`. -/
@[expose] def dsForgeBreakTest {n : ℕ} (sender : Fin n) :
    UCTest n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (RoutedNetQ n (BroadcastInput (List Bool)) (DSSigFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n)) where
  corrupted := Finset.univ.erase sender
  aux := []
  env _ _ := do
    let _ ← queryParty sender (.broadcast [false])
    let _ ← queryAdv (.inr (.inr (.inr (.inr (.inr (.inject sender ⟨[true], [⟨sender, []⟩]⟩))))))
    let _ ← queryAdv (.inr (.inl (.stepParty sender)))
    let _ ← queryAdv (.inr (.inr (.inr (.inr (.inr .advanceRound)))))
    let _ ← queryAdv (.inr (.inl (.stepParty sender)))
    let _ ← queryAdv (.inr (.inr (.inr (.inr (.inr .advanceRound)))))
    let _ ← queryAdv (.inr (.inl (.stepParty sender)))
    let out ← queryParty sender .poll
    return decide (out = some (.delivered none))

/-- Agreement-breaking `9`-call `UCTest` (`t = 0`, `C = (Finset.univ.erase i).erase j`): registers
`pk`, injects `⟨[], [⟨sender, sig⟩]⟩` to `i` alone, checks `i` gets `some []` and `j` `none`. -/
@[expose] def dsThresholdBreakTest {n : ℕ} (sender i j : Fin n) (pk sig : List Bool) :
    UCTest n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (RoutedNetQ n (BroadcastInput (List Bool)) (DSSigFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n)) where
  corrupted := (Finset.univ.erase i).erase j
  aux := []
  env _ _ := do
    let _ ← queryAdv (.inr (.inr (.inr (.inr (.inl (sender, .registerKey pk))))))
    let _ ← queryAdv (.inr (.inr (.inr (.inr (.inr (.inject i ⟨[], [⟨sender, sig⟩]⟩))))))
    let _ ← queryAdv (.inr (.inl (.stepParty i)))
    let _ ← queryAdv (.inr (.inl (.stepParty j)))
    let _ ← queryAdv (.inr (.inr (.inr (.inr (.inr .advanceRound)))))
    let _ ← queryAdv (.inr (.inl (.stepParty i)))
    let _ ← queryAdv (.inr (.inl (.stepParty j)))
    let o₁ ← queryParty i .poll
    let o₂ ← queryParty j .poll
    return decide (o₁ = some (.delivered (some [])) ∧ o₂ = some (.delivered none))

/-- Exact total-call count of `dsForgeBreakTest`: `8` calls (independent of `n`). -/
theorem dsForgeBreakTest_ucWithinCalls_iff {n : ℕ} (sender : Fin n) (κ q : ℕ) :
    ucWithinCalls κ q (dsForgeBreakTest sender) ↔ 8 ≤ q := by
  refine ⟨fun hb => ?_, fun hq => IsCostBounded.mono ?_ hq⟩
  · have h := hb.of_le (cost' := Sum.elim (fun _ => 1) (fun _ => 1)) fun r => by cases r <;> rfl
    repeat first | obtain ⟨_, h⟩ := peel_query_bind none h |
      obtain ⟨_, h⟩ := peel_query_bind (.inl none) h
    omega
  · repeat first | exact .pure _ 0 | refine .liftBind (cost := fun _ => 1) _ _ _ fun _ => ?_

/-- Exact total-call count of `dsThresholdBreakTest`: `9` calls (independent of `n`). -/
theorem dsThresholdBreakTest_ucWithinCalls_iff {n : ℕ} (sender i j : Fin n) (pk sig : List Bool)
    (κ q : ℕ) : ucWithinCalls κ q (dsThresholdBreakTest sender i j pk sig) ↔ 9 ≤ q := by
  refine ⟨fun hb => ?_, fun hq => IsCostBounded.mono ?_ hq⟩
  · have h := hb.of_le (cost' := Sum.elim (fun _ => 1) (fun _ => 1)) fun r => by cases r <;> rfl
    iterate 7 obtain ⟨_, h⟩ := peel_query_bind (Sum.inl none) h
    iterate 2 obtain ⟨_, h⟩ := peel_query_bind none h
    omega
  · repeat first | exact .pure _ 0 | refine .liftBind (cost := fun _ => 1) _ _ _ fun _ => ?_

private theorem mem_runFrom_bind {ι α β : Type} {E : ι → Type} {M : Machine OracleSpec.empty E}
    {p : ProbOracleComp E α} {k : α → ProbOracleComp E β} {s y}
    (h : y ∈ (closeEval (M.runFrom (p >>= k) s)).support) :
    ∃ x ∈ (closeEval (M.runFrom p s)).support, y ∈ (closeEval (M.runFrom (k x.1) x.2)).support :=
  Machine.mem_support_closeEval_bind.mp (runFrom_bind M p k s ▸ h)

variable {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)

private abbrev dsSigRealM (t κ : ℕ) (C : Finset (Fin n)) :=
  corruptRouter C (dsWordProtocolOfEUFCMA S n sender t κ C)

private theorem dsSig_mem_sub {t κ : ℕ} {C : Finset (Fin n)} {subQ} {stH : DSH n}
    {keys : Fin n → SyncSigKeyPair} {net net' : SN n} {k : _ → ProbOracleComp _ Bool} {y}
    (hm : y ∈ (closeEval ((dsSigRealM S sender t κ C).runFrom
      (queryAdv (.inr (.inr (.inr (.inr subQ)))) >>= k) (stH, (keys, net)))).support)
    (hr : (routedPure C (onInput (t + 1)) (onBackdoor (t + 1)) subQ net).2 = net') :
    y ∈ (closeEval ((dsSigRealM S sender t κ C).runFrom (k (.inr (.inr (.inr (.inr
      (routedPure C (onInput (t + 1)) (onBackdoor (t + 1)) subQ net).1)))))
      (stH, (keys, net')))).support :=
  let res := routedPure C (onInput (t + 1)) (onBackdoor (t + 1)) subQ net
  Eq.mp (congrArg (y ∈ PMF.support ·) (Machine.closeEval_runFrom_query_pure
    (dsSigRealM S sender t κ C) (.inr (.inr (.inr (.inr (.inr subQ))))) (stH, (keys, net)) _ _ k
    ((closeEval_corruptRouter_compose_subNet (dsHybrid n sender t (List Bool))
      (syncSigProtocol S n sender (t + 1)) κ C (.inr (.inr subQ)) stH (keys, net)).trans
      ((congrArg (PMF.map _) ((closeEval_corruptRouter_syncSigProtocol S sender (t + 1) κ C
        (.inr (.inr (.inr subQ))) (keys, net)).trans (show _ = PMF.pure (.inr (.inr res.1),
          (keys, net')) by simp [res, ← hr, syncSigRoutedProtoStep, syncSigProtocolStep]))).trans
        (PMF.pure_map _ _))))) hm

private theorem dsSig_mem_stepParty {t κ : ℕ} {C : Finset (Fin n)} {p : Fin n} (hp : p ∉ C)
    {stH : DSH n} {keys : Fin n → SyncSigKeyPair} {net : SN n} {k : _ → ProbOracleComp _ Bool} {y}
    (hm : y ∈ (closeEval ((dsSigRealM S sender t κ C).runFrom
      (queryAdv (.inr (.inl (.stepParty p))) >>= k) (stH, (keys, net)))).support) :
    let step := dsRoundCompute sender t p net.currentRound (dsInbox S sender net p) stH
    ∃ (r : DSSigR n) (stH' : DSH n) (stP' : SyncSigProtoState n),
      (r, (stH', stP')) ∈ (match step.2 with
        | none => PMF.pure ((.inr (.inl .ack) : DSSigR n), (step.1, (keys, net)))
        | some chains => (syncSigProtocolStep S sender (t + 1) C
            (.inl (p, .sendRound net.currentRound chains)) (keys, net)).eval.map
            fun (z : Option (SyncSigOut n (List Bool)) × SyncSigProtoState n) =>
              ((.inr (.inl .ack) : DSSigR n), (step.1, z.2))).support ∧
      y ∈ (closeEval ((dsSigRealM S sender t κ C).runFrom (k r) (stH', stP'))).support := by
  obtain ⟨⟨r, stH', stP'⟩, hq, hk⟩ := mem_runFrom_bind hm
  refine ⟨r, stH', stP', ?_, hk⟩
  let P := corruptRouter C (syncSigProtocol S n sender (t + 1) κ C)
  let orac : ∀ _ : Fin n × SyncSigIn n (List Bool), SyncSigProtoState n →
      PMF (Option (SyncSigOut n (List Bool)) × SyncSigProtoState n) :=
    fun q st => closeEval ((P.handle (.inl q)).run st)
  let g : (DSNetR × DSH n) × SyncSigProtoState n → DSSigR n × (DSH n × SyncSigProtoState n) :=
    fun ⟨⟨a, sH'⟩, sP'⟩ => (.inr (.inl a), (sH', sP'))
  have hq := ((congrArg closeEval (runFrom_query (dsSigRealM S sender t κ C)
    (.inr (.inr (.inl (.stepParty p)))) (stH, (keys, net)))).trans
    (closeEval_corruptHybrid_inr_inr_inl (M := dsHybrid n sender t (List Bool) κ C) (P := P) C
      (.stepParty p))) ▸ hq
  change (r, (stH', stP')) ∈ (PMF.map g (runWith orac (((dsHybrid n sender t (List Bool) κ C).handle
    (.inr (.stepParty p))).run stH) (keys, net))).support at hq
  refine Eq.subst (motive := fun d : PMF (DSSigR n × (DSH n × SyncSigProtoState n)) =>
    (r, (stH', stP')) ∈ d.support) ?_ hq
  have hP : ∀ q st, orac q st = (syncSigRoutedProtoStep S sender (t + 1) C st.1 (.inl q)
      st.2).eval.map fun z => (z.1, (st.1, z.2)) :=
    fun q st => closeEval_corruptRouter_syncSigProtocol S sender (t + 1) κ C (.inl q) st
  have hread : orac (p, .readInbox) (keys, net) = PMF.pure (some (.inbox net.currentRound
      (dsInbox S sender net p)), (keys, net)) := by
    simp [hP, syncSigRoutedProtoStep, syncSigProtocolStep, hp, dsInbox]
  simp only [dsHybrid, StateT.run, hp, ↓reduceIte, runWith_bind, runWith_query, hread,
    PMF.pure_bind]
  cases (dsRoundCompute sender t p net.currentRound (dsInbox S sender net p) stH).2 with
  | none => simp [g, runWith_pure]
  | some chains =>
    dsimp only
    rw [bind_pure_comp, ProbOracleComp.runWith_map, runWith_query, hP]
    simp only [syncSigRoutedProtoStep, syncSigProtocolStep, hp, ↓reduceIte, true_and]
    by_cases hgo : net.currentRound < t + 1 ∧ net.ready p = false <;>
      simp only [hgo, and_self, ↓reduceIte] <;>
      simp [g, ProbComp.eval_map, PMF.map_comp, Function.comp_def]

private theorem dsSig_mem_party {t κ : ℕ} {C : Finset (Fin n)} {p : Fin n} (hp : p ∉ C)
    {x : BroadcastInput (List Bool)} {stH : DSH n} {stP : SyncSigProtoState n}
    {k : _ → ProbOracleComp _ Bool} {y}
    (hm : y ∈ (closeEval ((dsSigRealM S sender t κ C).runFrom
      (queryParty p x >>= k) (stH, stP))).support) :
    let res : Option (BroadcastOutput (List Bool)) × DSH n := match x with
      | .broadcast m => (none, stH.recordSenderInput sender p m)
      | .poll => ((stH.decided t p).map .delivered, stH)
    y ∈ (closeEval ((dsSigRealM S sender t κ C).runFrom (k res.1) (res.2, stP))).support := by
  refine Eq.mp (congrArg (y ∈ PMF.support ·) (Machine.closeEval_runFrom_query_pure
    (dsSigRealM S sender t κ C) (.inl (p, x)) (stH, stP) _ _ k ?_)) hm
  cases x <;> exact (closeEval_corruptRouter_compose_party_pure (dsHybrid n sender t (List Bool))
    (syncSigProtocol S n sender (t + 1)) κ C p _ stH _ stP _ fun hp' => by
      simp [dsHybrid, StateT.run, hp']).trans (ite_eq_right hp)

private theorem dsSig_run_eq_pure_true (t κ : ℕ) (C : Finset (Fin n))
    (p : ProbOracleComp (DSSigSpec n) Bool) (h : ∀ ks ∈ (sampleHonestKeys S n κ C).eval.support,
      ∀ x ∈ (closeEval ((dsSigRealM S sender t κ C).runFrom p
        ({}, (ks, { corrupt := C })))).support, x.1 = true) :
    (exec (dsWordProtocolOfEUFCMA S n sender t) (dummyAdversary n _ _) C
      (fun _ _ => p) κ []).eval = PMF.pure true := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s₀ hs₀ => ?_
  let f : (Fin n → SyncSigKeyPair) → DSH n × SyncSigProtoState n :=
    fun keys => ({}, (keys, { corrupt := C }))
  have h1 : (dsSigRealM S sender t κ C).init = f <$> sampleHonestKeys S n κ C :=
    (congrArg (· >>= _) (syncSigProtocol_init_eq S sender (t + 1) κ C)).trans
      ((bind_congr fun _ => pure_bind _ _).trans ((bind_map_left _ _ _).trans (bind_pure_comp _ _)))
  obtain ⟨keys, hk, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
    (((congrArg ProbComp.eval h1).trans (ProbComp.eval_map f _)) ▸ hs₀)
  exact Probability.PMF.map_eq_pure_iff.mpr (h keys hk)

private theorem not_realizes_of_dummy_adv_one (t q : ℕ) (C : Finset (Fin n)) (Z : DSSigEnv n)
    (hZ : ∀ κ z, OracleComp.IsQueryBounded (Z κ z) q) (hadv : ∀ Sim κ, Game.advantage
      (ucDummyGame (dsWordProtocolOfEUFCMA S n sender t) ⟨C, Z, []⟩ κ)
      (ucGame (fbc n sender (List Bool)).toProtocol Sim ⟨C, Z, []⟩ κ) = 1) :
    ¬ Realizes (dsWordProtocolOfEUFCMA S n sender t) (fbc n sender (List Bool)) := fun hReal =>
  let ⟨Sim, _, _, hbound⟩ := (emulates_iff_emulatesDummy _ _).mp hReal
  let ⟨_, hν, hle⟩ := hbound (Polynomial.C q)
  not_negligible_const one_ne_zero (negligible_of_eventually_le hν (.of_forall fun κ =>
    (hadv Sim κ).symm.le.trans
      (hle C Z (fun κ' z' => by simpa only [Polynomial.eval_C] using hZ κ' z') κ [])))

private theorem exists_two_ne_sender (hn : 3 ≤ n) :
    ∃ i j : Fin n, sender ≠ i ∧ sender ≠ j ∧ i ≠ j := by
  obtain ⟨i, hi, j, hj, hij⟩ := (Finset.one_lt_card (s := Finset.univ.erase sender)).mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ sender), Finset.card_univ, Fintype.card_fin]
    omega)
  exact ⟨i, j, (Finset.mem_erase.mp hi).1.symm, (Finset.mem_erase.mp hj).1.symm, hij⟩

variable (Sim : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
  (BroadcastBackQ n (List Bool)) (BroadcastBackR n (List Bool))
  (RoutedNetQ n (BroadcastInput (List Bool)) (DSSigFullNetQ n))
  (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n)))

/-- Real-world `dsForgeBreakTest` at `t = 1` outputs `true` when `2 ≤ n` and every supported
public key of `S.keyGen κ` accepts signature `[]` on `[true]`. -/
theorem ucDummyGame_dsOfEUFCMA_forgeBreak_eq_pure_true (hn : 2 ≤ n) (κ : ℕ)
    (hforge : ∀ kp ∈ (S.keyGen κ).eval.support, S.verify kp.1 [true] [] = true) :
    ucDummyGame (dsWordProtocolOfEUFCMA S n sender 1) (dsForgeBreakTest sender) κ =
      PMF.pure true := by
  let C := Finset.univ.erase sender
  have hs : sender ∉ C := Finset.notMem_erase _ _
  have hC : C.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ sender), Finset.card_univ, Fintype.card_fin]
    omega)
  have hall : ∀ p ∉ C, Function.update (fun _ => false) sender true p = true := fun p hp => by
    simp [show p = sender by simpa [C] using hp]
  refine dsSig_run_eq_pure_true S sender 1 κ C ((dsForgeBreakTest sender).env κ [])
    fun keys hk ⟨b, _⟩ hm => ?_
  dsimp only [dsForgeBreakTest] at hm
  have hver := hforge _ (syncSigKeysOk_of_mem_support hk sender hs)
  have hm := dsSig_mem_party S sender hs hm
  have hm := dsSig_mem_sub S sender hm
    (net' := { corrupt := C, injected := update (fun _ => ∅) sender {⟨[true], [⟨sender, []⟩]⟩} })
    (by simp [routedPure_inr, onBackdoor, hC])
  obtain ⟨_, sH₀, ⟨k₀, net₀⟩, hs0, hm⟩ := dsSig_mem_stepParty S sender hs hm
  simp only [DSHybridState.recordSenderInput, Option.isNone_none, dsRoundCompute, ne_eq,
    not_true_eq_false, Nat.not_lt_zero, or_self, ↓reduceIte, syncSigProtocolStep, hs,
    Nat.zero_lt_succ, and_self, ProbComp.eval_map, PMF.map_comp, registerKey, onInput,
    not_false_eq_true] at hs0
  obtain ⟨_, -, he0⟩ := (PMF.mem_support_map_iff _ _ _).mp hs0
  cases he0
  have hm := dsSig_mem_sub S sender hm rfl
  obtain ⟨_, sH₁, ⟨k₁, net₁⟩, hs1, hm⟩ := dsSig_mem_stepParty S sender hs hm
  simp only [routedPure_inr, onBackdoor, eq_true hall, Nat.zero_lt_succ, and_self, ↓reduceIte,
    Nat.zero_add, dsRoundCompute, update_self, ne_eq, not_true_eq_false, Nat.one_ne_zero,
    show ¬ (1 + 1 < 1) by omega, Nat.lt_succ_self, or_self, syncSigProtocolStep, hs,
    ProbComp.eval_map, PMF.map_comp, registerKey, onInput, false_and, not_false_eq_true] at hs1
  obtain ⟨_, -, he1⟩ := (PMF.mem_support_map_iff _ _ _).mp hs1
  cases he1
  have hm := dsSig_mem_sub S sender hm rfl
  obtain ⟨_, sH₂, ⟨k₂, net₂⟩, hs2, hm⟩ := dsSig_mem_stepParty S sender hs hm
  simp only [routedPure_inr, onBackdoor, eq_true hall, Nat.lt_succ_self, and_self, ↓reduceIte,
    dsRoundCompute, update_self, ne_eq, not_true_eq_false, Nat.lt_irrefl, or_self,
    Nat.succ_ne_zero] at hs2
  cases (PMF.mem_support_pure_iff _ _).mp hs2
  have hm := dsSig_mem_party S sender hs hm
  rw [(Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hm)).1]
  simp only [DSHybridState.decided, Function.update_self, ↓reduceIte, Option.map_some,
    Option.some.injEq, BroadcastOutput.delivered.injEq, decide_eq_true_eq]
  have hdec : ∀ s : Finset (List Bool), [false] ∈ s → [true] ∈ s → decideSingleton s = none :=
    fun s hf ht => by
      cases hd : decideSingleton s <;> try rfl
      have he := decideSingleton_eq_some_iff.mp hd
      exact absurd ((Finset.mem_singleton.mp (he ▸ hf)).trans
        (Finset.mem_singleton.mp (he ▸ ht)).symm) (by decide)
  exact hdec _ (by simp [extractNew]) (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨⟨[true], [sender]⟩, Finset.mem_image.mpr ⟨⟨[true], [⟨sender, []⟩]⟩, by
      simp [verifiedInbox, prevInbox, SyncSignedChain.verify_iff, SyncSignedChain.toChain,
        hver], rfl⟩, rfl⟩)))

/-- Ideal-world `dsForgeBreakTest` outputs `false` against every simulator `Sim`. -/
theorem ucGame_fbc_forgeBreak_eq_pure_false (κ : ℕ) :
    ucGame (fbc n sender (List Bool)).toProtocol Sim (dsForgeBreakTest sender) κ =
      PMF.pure false := by
  let F := fbc n sender (List Bool)
  let C := Finset.univ.erase sender
  let M := execMachine F.toProtocol Sim κ C
  have hs : sender ∉ C := Finset.notMem_erase _ _
  change (M.run _).eval = PMF.pure false
  rw [Machine.eval_run_eq_bind_closeEval]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun st₀ hst₀ =>
    Probability.PMF.map_eq_pure_iff.mpr fun ⟨b, sf⟩ hm => ?_
  have hs₀ := mem_support_execMachine_ideal_init_of_pure (F := F) rfl hst₀
  have hstep : ∀ {α} {p : ProbOracleComp (DSSigSpec n) α} {k : α → ProbOracleComp (DSSigSpec n)
      Bool} {s : M.State}, BroadcastStepRel st₀.2 s.2 →
      (b, sf) ∈ (closeEval (M.runFrom (p >>= k) s)).support → ∃ a s', BroadcastStepRel st₀.2 s'.2 ∧
        (b, sf) ∈ (closeEval (M.runFrom (k a) s')).support := fun hr h =>
    let ⟨⟨a, s'⟩, hp, hk⟩ := mem_runFrom_bind h
    ⟨a, s', hr.trans (execMachine_ideal_rel_of_pure F Sim κ C (fun _ _ _ => rfl) (fun _ _ => rfl)
      BroadcastStepRel (SubmitLatchRel.refl _ _ _) (fun x y => SubmitLatchRel.trans x y)
      (broadcastStepRel_onInput sender) broadcastStepRel_onBackdoor _ _ hp), hk⟩
  have hr : BroadcastStepRel st₀.2 st₀.2 := SubmitLatchRel.refl _ _ _ _
  iterate 7 obtain ⟨_, _, hr, hm⟩ := hstep hr hm
  obtain ⟨⟨_, _⟩, hp, hret⟩ := mem_runFrom_bind hm
  obtain ⟨rfl, -, -⟩ := mem_support_execMachine_ideal_queryParty_of_pure hs rfl hp
  rw [(Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hret)).1, decide_eq_false_iff_not]
  intro hbad
  obtain ⟨_, hv, hve⟩ := outcome_of_poll_eq_some (sender := sender) hbad
  obtain ⟨_, -, hvm⟩ := hr.honest_outcome_of_none (by simp [hs₀, hs]) (by simp [hs₀]) hv
  cases (BroadcastOutput.delivered.inj hve).trans hvm

/-- Exact advantage `1` of `dsForgeBreakTest` on `dsAcceptAllSig` at `t = 1` against every `Sim`. -/
theorem advantage_dsAcceptAllSig_forgeBreak_eq_one (hn : 2 ≤ n) (κ : ℕ) :
    Game.advantage (ucDummyGame (dsWordProtocolOfEUFCMA dsAcceptAllSig n sender 1)
        (dsForgeBreakTest sender) κ)
      (ucGame (fbc n sender (List Bool)).toProtocol Sim (dsForgeBreakTest sender) κ) = 1 := by
  rw [ucDummyGame_dsOfEUFCMA_forgeBreak_eq_pure_true dsAcceptAllSig sender hn κ (fun _ _ => rfl),
    ucGame_fbc_forgeBreak_eq_pure_false sender Sim κ, Game.advantage_pure_false,
    Game.succProbability_pure_true]

/-- Concrete refutation of `Game.IndistinguishableWithin` for `dsAcceptAllSig` at `t = 1` in `8`
calls for all `2 ≤ n` (hitting `DSThresholdWithin 1` and `t = n - 1` at `n = 2`). -/
theorem not_indistinguishableWithin_dsAcceptAllSig (hn : 2 ≤ n) {ε : ℕ → ℕ → ℝ≥0} {κ q : ℕ}
    (hq : 8 ≤ q) (hε : ε κ q < 1) :
    ¬ Game.IndistinguishableWithin (ucDummyGame (dsWordProtocolOfEUFCMA dsAcceptAllSig n sender 1))
      (ucGame (fbc n sender (List Bool)).toProtocol Sim)
      (fun κ' q' test => test.corrupted = Finset.univ.erase sender ∧ ucWithinCalls κ' q' test) ε :=
  Game.IndistinguishableWithin.not_of_lt κ q (dsForgeBreakTest sender)
    ⟨rfl, (dsForgeBreakTest_ucWithinCalls_iff sender κ q).mpr hq⟩
    (by rwa [advantage_dsAcceptAllSig_forgeBreak_eq_one sender Sim hn κ])

/-- For `2 ≤ n`, `dsWordProtocolOfEUFCMA dsAcceptAllSig n sender 1` fails `Realizes` (`8` calls). -/
theorem not_realizes_dsWordProtocolOfEUFCMA_acceptAll (hn : 2 ≤ n) :
    ¬ Realizes (dsWordProtocolOfEUFCMA dsAcceptAllSig n sender 1) (fbc n sender (List Bool)) :=
  not_realizes_of_dummy_adv_one dsAcceptAllSig sender 1 8 (Finset.univ.erase sender)
    (dsForgeBreakTest sender).env
    (fun κ _ => (dsForgeBreakTest_ucWithinCalls_iff sender κ 8).mpr le_rfl)
    (fun S' κ => advantage_dsAcceptAllSig_forgeBreak_eq_one sender S' hn κ)

/-- Real-world `dsThresholdBreakTest` at `t = 0` outputs `true` for every `S` when `sender, i, j`
are distinct and `S.verify pk [] sig = true`. -/
theorem ucDummyGame_dsOfEUFCMA_thresholdBreak_eq_pure_true {i j : Fin n}
    (hsi : sender ≠ i) (hsj : sender ≠ j) (hij : i ≠ j) (κ : ℕ)
    {pk sig : List Bool} (hver : S.verify pk [] sig = true) :
    ucDummyGame (dsWordProtocolOfEUFCMA S n sender 0)
      (dsThresholdBreakTest sender i j pk sig) κ = PMF.pure true := by
  let C := (Finset.univ.erase i).erase j
  obtain ⟨hiC, hjC, hsC⟩ : i ∉ C ∧ j ∉ C ∧ sender ∈ C := by simp [C, hsi, hsj]
  have hall : ∀ p ∉ C, update (update (fun _ => false) i true) j true p = true := fun p hp => by
    simp only [C, Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not] at hp
    rcases hp with rfl | rfl <;> simp [hij]
  have hsb : ∀ a sk q, signRoundBatch S sender a sk 0 q ∅ ∅ = pure ∅ := fun a _ q => by
    have hv : validSendChains S sender a 0 q ∅ ∅ = ∅ := Finset.filter_empty _
    simp [signRoundBatch, signRoundBatchM, validSendList, hv, sortedFinsetList, assembleSignedBatch]
  refine dsSig_run_eq_pure_true S sender 0 κ C ((dsThresholdBreakTest sender i j pk sig).env κ [])
    fun keys _ ⟨b, _⟩ hm => ?_
  dsimp only [dsThresholdBreakTest] at hm
  have hm := dsSig_mem_sub S sender hm
    (net' := { corrupt := C, pks := update (fun _ => none) sender (some pk) })
    (by simp [routedPure_inl, hsC, onInput, registerKey])
  have hm := dsSig_mem_sub S sender hm
    (net' := { corrupt := C, pks := update (fun _ => none) sender (some pk)
               injected := update (fun _ => ∅) i {⟨[], [⟨sender, sig⟩]⟩} })
    (by simp [routedPure_inr, onBackdoor, show C.Nonempty from ⟨sender, hsC⟩])
  obtain ⟨_, sH₁, ⟨k₁, n₁⟩, h1, hm⟩ := dsSig_mem_stepParty S sender hiC hm
  simp only [dsRoundCompute, hsi.symm, ne_eq, not_true_eq_false, Nat.not_lt_zero, or_self,
    ↓reduceIte, syncSigProtocolStep, hiC, Nat.zero_lt_succ, and_self, hsb, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.pure_map, registerKey, onInput, update_of_ne hsi.symm, update_eq_self,
    not_false_eq_true, PMF.mem_support_pure_iff] at h1
  cases h1
  obtain ⟨_, sH₂, ⟨k₂, n₂⟩, h2, hm⟩ := dsSig_mem_stepParty S sender hjC hm
  simp only [dsRoundCompute, update_of_ne hij.symm, update_of_ne hsj.symm, hsj.symm, ne_eq,
    not_true_eq_false, Nat.not_lt_zero, or_self, ↓reduceIte, syncSigProtocolStep, hjC,
    Nat.zero_lt_succ, and_self, hsb, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map,
    registerKey, onInput, update_eq_self, not_false_eq_true, PMF.mem_support_pure_iff] at h2
  cases h2
  have hm := dsSig_mem_sub S sender hm rfl
  obtain ⟨_, sH₃, ⟨k₃, n₃⟩, h3, hm⟩ := dsSig_mem_stepParty S sender hiC hm
  simp only [routedPure_inr, onBackdoor, eq_true hall, Nat.zero_lt_succ, and_self, ↓reduceIte,
    Nat.zero_add, dsRoundCompute, update_of_ne hij, update_self, ne_eq, not_true_eq_false,
    Nat.lt_irrefl, or_self, Nat.one_ne_zero, PMF.mem_support_pure_iff] at h3
  cases h3
  obtain ⟨_, sH₄, ⟨k₄, n₄⟩, h4, hm⟩ := dsSig_mem_stepParty S sender hjC hm
  simp only [dsRoundCompute, update_of_ne hij.symm, update_self, ne_eq, not_true_eq_false,
    Nat.lt_irrefl, or_self, Nat.one_ne_zero, ↓reduceIte, PMF.mem_support_pure_iff] at h4
  cases h4
  have hm := dsSig_mem_party S sender hiC hm
  have hm := dsSig_mem_party S sender hjC hm
  rw [(Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hm)).1]
  have hho : honestOutboxPkts C (fun _ => (∅ : Finset (SyncSignedChain n))) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr (by simp [honestOutboxPkts])
  simp [DSHybridState.decided, Function.update_apply, hij, hij.symm, hsi, hsj, dsInbox,
    verifiedInbox, prevInbox, hho, Finset.filter_singleton, SyncSignedChain.verify_iff, hver,
    extractNew, SyncSignedChain.toChain,
    decideSingleton_eq_some_iff.mpr (rfl : ({[]} : Finset (List Bool)) = {[]}),
    show decideSingleton (∅ : Finset (List Bool)) = none from rfl]

/-- Ideal-world `dsThresholdBreakTest` outputs `false` against every simulator `Sim`. -/
theorem ucGame_fbc_thresholdBreak_eq_pure_false (i j : Fin n) (pk sig : List Bool) (κ : ℕ) :
    ucGame (fbc n sender (List Bool)).toProtocol Sim (dsThresholdBreakTest sender i j pk sig) κ =
      PMF.pure false := by
  obtain ⟨hi, hj⟩ : i ∉ (Finset.univ.erase i).erase j ∧ j ∉ (Finset.univ.erase i).erase j := by simp
  change ((execMachine (fbc n sender (List Bool)).toProtocol Sim κ _).run _).eval = PMF.pure false
  rw [Machine.eval_run_eq_bind_closeEval]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
    Probability.PMF.map_eq_pure_iff.mpr fun ⟨b, _⟩ hm => ?_
  iterate 6 obtain ⟨_, -, hm⟩ := mem_runFrom_bind hm
  obtain ⟨⟨_, _, st₁⟩, -, hm⟩ := mem_runFrom_bind hm
  obtain ⟨⟨_, _, st₂⟩, hpi, hm⟩ := mem_runFrom_bind hm
  obtain ⟨⟨_, _⟩, hpj, hret⟩ := mem_runFrom_bind hm
  obtain ⟨rfl, -, hs₂⟩ := mem_support_execMachine_ideal_queryParty_of_pure hi rfl hpi
  obtain ⟨rfl, -, -⟩ := mem_support_execMachine_ideal_queryParty_of_pure hj rfl hpj
  rw [(Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hret)).1, decide_eq_false_iff_not]
  rintro ⟨h1, h2⟩
  obtain ⟨_, hv₁, he₁⟩ := outcome_of_poll_eq_some (sender := sender) h1
  obtain ⟨_, hv₂, he₂⟩ := outcome_of_poll_eq_some (sender := sender) h2
  have heq := hv₁.symm.trans ((BroadcastState.onInput_outcome_eq sender i .poll st₁).symm.trans
    ((congrArg BroadcastState.outcome hs₂).symm.trans hv₂))
  simp only [BroadcastOutput.delivered.injEq] at he₁ he₂
  simp [← he₁, ← he₂] at heq

/-- Exact advantage `1` of `dsThresholdBreakTest` at `t = 0` for every `S` and simulator `Sim`. -/
theorem advantage_dsOfEUFCMA_thresholdBreak_eq_one {i j : Fin n} (hsi : sender ≠ i)
    (hsj : sender ≠ j) (hij : i ≠ j) (κ : ℕ) {pk sig : List Bool}
    (hver : S.verify pk [] sig = true) :
    Game.advantage (ucDummyGame (dsWordProtocolOfEUFCMA S n sender 0)
        (dsThresholdBreakTest sender i j pk sig) κ)
      (ucGame (fbc n sender (List Bool)).toProtocol Sim
        (dsThresholdBreakTest sender i j pk sig) κ) = 1 := by
  rw [ucDummyGame_dsOfEUFCMA_thresholdBreak_eq_pure_true S sender hsi hsj hij κ hver,
    ucGame_fbc_thresholdBreak_eq_pure_false sender Sim i j pk sig κ,
    Game.advantage_pure_false, Game.succProbability_pure_true]

/-- Concrete refutation of `Game.IndistinguishableWithin` at `t = 0` for every `S`, `Sim`, and
`3 ≤ n` (corrupting `n - 2` parties, i.e. `1 = t + 1` at `n = 3`, in `9` calls). -/
theorem not_indistinguishableWithin_of_threshold_zero (hn : 3 ≤ n) {ε : ℕ → ℕ → ℝ≥0} {κ q : ℕ}
    (hq : 9 ≤ q) (hε : ε κ q < 1) :
    ¬ Game.IndistinguishableWithin (ucDummyGame (dsWordProtocolOfEUFCMA S n sender 0))
      (ucGame (fbc n sender (List Bool)).toProtocol Sim)
      (fun κ' q' test => test.corrupted.card = n - 2 ∧ ucWithinCalls κ' q' test) ε := by
  obtain ⟨i, j, hsi, hsj, hij⟩ := exists_two_ne_sender sender hn
  obtain ⟨pk, sig, hver⟩ := exists_valid_sig S κ
  exact Game.IndistinguishableWithin.not_of_lt κ q (dsThresholdBreakTest sender i j pk sig)
    ⟨by simp [dsThresholdBreakTest, Finset.card_erase_of_mem, hij.symm, Nat.sub_sub],
      (dsThresholdBreakTest_ucWithinCalls_iff sender i j pk sig κ q).mpr hq⟩
    (by rwa [advantage_dsOfEUFCMA_thresholdBreak_eq_one S sender Sim hsi hsj hij κ hver])

/-- For all `S` and `3 ≤ n`, `dsWordProtocolOfEUFCMA S n sender 0` fails `Realizes` (`9` calls). -/
theorem not_realizes_dsWordProtocolOfEUFCMA_zero (hn : 3 ≤ n) :
    ¬ Realizes (dsWordProtocolOfEUFCMA S n sender 0) (fbc n sender (List Bool)) := by
  obtain ⟨i, j, hsi, hsj, hij⟩ := exists_two_ne_sender sender hn
  obtain ⟨pk, sig, hver⟩ := exists_valid_sig S 0
  exact not_realizes_of_dummy_adv_one S sender 0 9 ((Finset.univ.erase i).erase j)
    (dsThresholdBreakTest sender i j pk sig).env
    (fun κ _ => (dsThresholdBreakTest_ucWithinCalls_iff sender i j pk sig κ 9).mpr le_rfl)
    (fun S' κ => advantage_dsOfEUFCMA_thresholdBreak_eq_one S sender S' hsi hsj hij κ hver)

end Separations

/-! ### 4. Inline non-vacuity, budget, and boundary witnesses -/

/-- Closed non-vacuity witness for `dsOfEUFCMA_indistinguishableWithin_at_of_transfer` (`n = 2`). -/
private example : ∃ S : WordSignatureScheme,
    Game.IndistinguishableWithin (ucGame (dsWordProtocolOfEUFCMA S 2 0 1) (dummyAdversary 2 _ _))
      (ucGame (fbc 2 0 (List Bool)).toProtocol
        (compSim (dsWordSimOfEUFCMA S 2 0 1) (dummyAdversary 2 _ _)))
      (fun κ (_ : ℕ) test => test.corrupted = {1} ∧ test.env κ test.aux = pure true)
      (fun _ _ => ((2 - ({1} : Finset (Fin 2)).card : ℕ) : ℝ≥0) * 0) := by
  let tagSig : WordSignatureScheme :=
    { keyGen := fun _ => pure ([], []), sign := fun _ _ => pure [true],
      verify := fun _ _ sig => sig == [true], keyGen_ppt := by realize_ppt
      sign_ppt := by realize_ppt, verify_polyTime := by realize_ppt
      verify_sign := fun _ _ _ _ _ _ hs => by simpa using (PMF.mem_support_pure_iff _ _).mp hs }
  refine ⟨tagSig, dsOfEUFCMA_indistinguishableWithin_at_of_transfer tagSig 0 (dummyAdversary 2 _ _)
    (WithinUC := fun κ _ test => test.env κ test.aux = pure true)
    (WithinSig := fun κ q F => Game.WithinAllQueries κ q F ∧
      ∀ pk, ∀ out ∈ OracleComp.support (F κ pk), out.2 = [])
    (ε := fun _ _ => 0) (fun _ _ => 1) (fun κ _ F ⟨_, he⟩ => ?_) 1 {1} (Or.inl (by decide))
    (fun κ _ test _ hpure _ _ => ⟨?_, fun pk out hout => ?_⟩)⟩
  · have h0 : (tagSig.eufCmaGame F κ).eval = PMF.pure false :=
      (eval_eufCmaGame_eq tagSig F κ).trans (Probability.PMF.bind_eq_pure_of_forall_mem_support
        fun p _ => Probability.PMF.map_eq_pure_iff.mpr fun ⟨⟨m, s⟩, _⟩ hm => by
          simp [tagSig, show s = [] from he p.1 (m, s) (ProbOracleComp.mem_support_of_mem _ hm)])
    simp [h0, Game.succProbability_pure_false]
  · simpa [show Finset.univ.erase (0 : Fin 2) = {1} by decide] using
      withinAllQueries_dsWordOfEUFCMAForger_erase_sender tagSig 0 1 κ _ test.env _
  · simp only [dsWordOfEUFCMAForger, absorbAdversary_dummy, syncSigForger,
      show honestSignersList ({1} : Finset (Fin 2)) = [0] by decide, List.length_singleton,
      Nat.one_ne_zero, ↓reduceIte, syncSigForgerAt, OracleComp.support,
      OracleComp.mem_supportWith_bind_iff, ProbOracleComp.support_sample, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hout
    rcases hout with ⟨_, -, _, rfl, _, -, ⟨_, _⟩, hrun, hret⟩
    have hrun := ((runFrom_forge_absorbHybrid tagSig 0 1 κ {1} _ test.env test.aux _).trans
      ((congrArg _ ((congrArg (fun p => (dsForgeComp tagSig 0 1 κ {1} _).runFrom p _) hpure).trans
        (runFrom_pure _ _ _))).trans (map_pure _ _))) ▸ hrun
    simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hrun hret
    simp [hret, (Prod.mk.inj hrun).2]

/-- Contrapositive instantiation of `dsOfEUFCMA_indistinguishableWithin_of_transfer` (`8` calls). -/
private example : ¬ Game.SuccWithin (fun F κ => (dsAcceptAllSig.eufCmaGame F κ).eval)
    Game.WithinAllQueries (fun _ _ => (1 / 2 : ℝ≥0)) := fun hSig =>
  not_indistinguishableWithin_dsAcceptAllSig (0 : Fin 2) _ (by decide) (κ := 0) (q := 8) le_rfl
    (by norm_num) (dsOfEUFCMA_indistinguishableWithin_of_transfer dsAcceptAllSig (0 : Fin 2)
      (dummyAdversary 2 _ _)
      (WithinUC := fun κ q test => test.corrupted = Finset.univ.erase 0 ∧ ucWithinCalls κ q test)
      (fun _ _ => 1) hSig fun κ _ test ⟨hC, _⟩ _ _ => hC.symm ▸
        withinAllQueries_dsWordOfEUFCMAForger_erase_sender dsAcceptAllSig 0 1 κ _ _ _)

/-- Tight budgets, `0`-call drops, `n = 1` `Realizes`, and exact `8`- and `9`-call counts. -/
private example : (dsHybrid 2 0 1 (List Bool) 0 Finset.univ).IsBounded 0 ∧
    ¬ (dsHybrid 2 0 1 (List Bool) 0 {1}).IsExtQueryBounded 1 ∧
    (dsWordSimOfEUFCMA dsAcceptAllSig 2 0 1 0 {1}).IsBounded 2 ∧
    ¬ (dsWordSimOfEUFCMA dsAcceptAllSig 2 0 1 0 {1}).IsExtQueryBounded 1 ∧
    (dsWordSimOfEUFCMA dsAcceptAllSig 2 0 1 0 Finset.univ).IsBounded 0 ∧
    Realizes (dsWordProtocolOfEUFCMA dsAcceptAllSig 1 0 1) (fbc 1 0 (List Bool)) ∧
    (∀ q, ucWithinCalls 0 q (dsForgeBreakTest (0 : Fin 2)) ↔ 8 ≤ q) ∧
    (∀ q, ucWithinCalls 0 q (dsThresholdBreakTest (0 : Fin 3) 1 2 [] []) ↔ 9 ≤ q) := by
  have h2 : ∀ {n} (s : Fin n) t κ C, (dsWordSimOfEUFCMA dsAcceptAllSig n s t κ C).IsBounded 2 :=
    fun s t κ C => by
      simpa using dsWordSimOfEUFCMA_isBounded_of_detSign (qK := 0) dsAcceptAllSig s t κ C
        (.pure _ 0) (fun _ _ => .pure _ 0)
  refine ⟨dsHybrid_isBounded_univ 0 1 0 _, not_isExtQueryBounded_one_dsHybrid 0 1 0 _ (by decide),
    h2 0 1 0 {1}, not_isExtQueryBounded_one_dsWordSimOfEUFCMA dsAcceptAllSig 0 1 0 (by decide),
    dsWordSimOfEUFCMA_isBounded_univ dsAcceptAllSig 0 1 0, ?_,
    dsForgeBreakTest_ucWithinCalls_iff (0 : Fin 2) 0,
    dsThresholdBreakTest_ucWithinCalls_iff (0 : Fin 3) 1 2 [] [] 0⟩
  exact (emulates_iff_emulatesDummy _ _).mpr ⟨dsWordSimOfEUFCMA dsAcceptAllSig 1 0 1, 2,
    fun κ C => by simpa using h2 (0 : Fin 1) 1 κ C, fun _ => ⟨fun _ => 0, negligible_zero,
      fun C Z _ κ z => by
        simpa only [advantage, ucGame, exec_compSim, absorbAdversary_dummy] using
          dsOfEUFCMA_indistinguishableWithin_of_le_one dsAcceptAllSig (0 : Fin 1)
            (dummyAdversary 1 _ _) le_rfl 1 (Within := fun _ (_ : Unit) _ => True) κ () ⟨C, Z, z⟩
            trivial⟩⟩

end Cslib.Crypto.Protocols.UC.DolevStrong

end
