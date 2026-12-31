/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.AnonymousCreditToken.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Tactic.UniformRelabel

/-!
# Real-World Laws and the Silence Bound for Plain-Network ACT Protocols

This module analyzes the real executions (`C = empty`, dummy adversary) of the spend-linking and
delivery-completeness environments of
`CslibFrontier/Crypto/Protocols/UC/Impossibility/AnonymousCreditToken/Defs.lean` against any
`PlainACTProtocol`.

* **Swapped spender emits nothing as `c1`.** When client `c2 != c1` spends, only `c2`'s activation
  happens between the two header reads, and every packet it emits is tagged with sender `c2`, so
  `spendProbeEnv pre c1 c2 ctx d true` outputs `false` with probability `1`.
* **Silence bound.** If client `c1`'s spend activation emits no packet, the network and all other
  local states are unchanged, so every follow-up schedule that never activates `c1`
  (`AvoidsQuery c1`) has the same output law as without the spend. Hence across pairwise distinct
  debits `d j`, the issuer can report `c1`'s pending spend with debit `d j` with total probability
  at most `1` plus the total emission probability.

* **Honest-relay witness.** `relayACT` (a spending client sends `(ctx, debit)` to issuer `0`)
  completes every spend under the schedule `relayPost` and emits on every spend, so both
  probabilities equal `1`; it shows that the completeness hypotheses are satisfiable.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ACT.relayACT`, `relayPre`, `relayPost`: honest-relay protocol,
  query-free issuance prefix, and delivery schedule.

## Main results

* `Cslib.Crypto.Protocols.UC.ACT.eval_exec_real_spendProbeEnv_right`: the swapped-spender
  environment outputs `PMF.pure false` in the real world.
* `Cslib.Crypto.Protocols.UC.ACT.deliverProb_sum_le_one_add_emitProb`: the silence bound
  `sum_j deliverProb (d j) <= 1 + sum_j emitProb (d j)` for injective debits.
* `Cslib.Crypto.Protocols.UC.ACT.relayPre_issueOnly`, `relayPost_avoids`, `deliverProb_relayACT`,
  `emitProb_relayACT`: guards and exact completeness/emission `1` of the honest relay.
-/

public section

namespace Cslib.Crypto.Protocols.UC.ACT

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

variable {n : ℕ} {LState Msg : Type}

/-! ### The corruption-free real router -/

/-- The corruption-free real router of `P` at security parameter `kappa`. -/
local notation "router(" P ", " κ ")" => corruptRouter ∅ (PlainACTProtocol.toProtocol P κ ∅)

/-- View a global plain-network state as a router state. -/
private def rst (P : PlainACTProtocol n LState Msg) (κ : ℕ) (s : PlainACTState n LState Msg) :
    (router(P, κ)).State :=
  s

/-- View a router state as a global plain-network state. -/
private def unrst (P : PlainACTProtocol n LState Msg) (κ : ℕ) (st : (router(P, κ)).State) :
    PlainACTState n LState Msg :=
  st

private theorem router_party_bind {β : Type} (P : PlainACTProtocol n LState Msg) (κ : ℕ)
    {i : Fin (n + 1)} (x : ACTInput) (t : (router(P, κ)).State)
    (k : Option (ACTOutput n) × (router(P, κ)).State → ProbOracleComp OracleSpec.empty β) :
    (((router(P, κ)).handle (.inl (i, x))).run t >>= k) =
      (ProbOracleComp.sample (P.onInput κ i x ((unrst P κ t).loc i)) >>= fun r =>
        k ((applyInput i (unrst P κ t) r).1, rst P κ (applyInput i (unrst P κ t) r).2)) :=
  (congrArg (fun m => StateT.run m t >>= k)
    (corruptRouter_handle_inl_of_notMem ∅ (P.toProtocol κ ∅) (Finset.notMem_empty i) x)).trans
    ((congrArg (· >>= k) (ProbOracleComp.sample_map (applyInput i (unrst P κ t)) _)).trans
      (bind_map_left _ _ _))

private theorem router_net_bind {β : Type} (P : PlainACTProtocol n LState Msg) (κ : ℕ)
    (q : PlainACTNetQ n) (t : (router(P, κ)).State)
    (k : RoutedNetR (ACTOutput n) (PlainACTNetR n) × (router(P, κ)).State →
      ProbOracleComp OracleSpec.empty β) :
    (((router(P, κ)).handle (.inr (.inr q))).run t >>= k) =
      (ProbOracleComp.sample (plainACTOnNet P κ q (unrst P κ t)) >>= fun rs =>
        k (.inr rs.1, rst P κ rs.2)) :=
  (congrArg (fun m => StateT.run m t >>= k)
    (corruptRouter_handle_inr_inr ∅ (P.toProtocol κ ∅) q)).trans
    ((congrArg (· >>= k) (StateT.run_map _ _ _)).trans (bind_map_left _ _ _))

private theorem party_step {α : Type} (P : PlainACTProtocol n LState Msg) (κ : ℕ)
    (i : Fin (n + 1)) (x : ACTInput)
    (k : Option (ACTOutput n) → ProbOracleComp (PlainACTEnvSpec n) α)
    (s : PlainACTState n LState Msg) :
    Machine.closeEval ((router(P, κ)).runFrom (queryParty i x >>= k) (rst P κ s)) =
      (P.onInput κ i x (s.loc i)).eval.bind fun r =>
        Machine.closeEval ((router(P, κ)).runFrom (k (applyInput i s r).1)
          (rst P κ (applyInput i s r).2)) := by
  rw [queryParty, Machine.runFrom_bind, Machine.runFrom_query, router_party_bind,
    Machine.closeEval_bind, Machine.closeEval_sample]
  rfl

private theorem net_step {α : Type} (P : PlainACTProtocol n LState Msg) (κ : ℕ)
    (q : PlainACTNetQ n)
    (k : RoutedNetR (ACTOutput n) (PlainACTNetR n) → ProbOracleComp (PlainACTEnvSpec n) α)
    (s : PlainACTState n LState Msg) :
    Machine.closeEval ((router(P, κ)).runFrom (queryAdv (.inr q) >>= k) (rst P κ s)) =
      (plainACTOnNet P κ q s).eval.bind fun rs =>
        Machine.closeEval ((router(P, κ)).runFrom (k (.inr rs.1)) (rst P κ rs.2)) := by
  rw [queryAdv, Machine.runFrom_bind, Machine.runFrom_query, router_net_bind,
    Machine.closeEval_bind, Machine.closeEval_sample]
  rfl

private theorem headers_step {α : Type} (P : PlainACTProtocol n LState Msg) (κ : ℕ)
    (k : RoutedNetR (ACTOutput n) (PlainACTNetR n) → ProbOracleComp (PlainACTEnvSpec n) α)
    (s : PlainACTState n LState Msg) :
    Machine.closeEval ((router(P, κ)).runFrom (queryAdv (.inr .headers) >>= k) (rst P κ s)) =
      Machine.closeEval ((router(P, κ)).runFrom (k (.inr (.headers (headersOf s.net))))
        (rst P κ s)) := by
  rw [net_step]
  exact PMF.pure_bind _ _

private theorem pure_step {α : Type} (P : PlainACTProtocol n LState Msg) (κ : ℕ) (a : α)
    (st : (router(P, κ)).State) :
    (Machine.closeEval ((router(P, κ)).runFrom (pure a) st)).map Prod.fst = PMF.pure a := by
  rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

private theorem party_last (P : PlainACTProtocol n LState Msg) (κ : ℕ) (i : Fin (n + 1))
    (x : ACTInput) (s : PlainACTState n LState Msg) :
    (Machine.closeEval ((router(P, κ)).runFrom (queryParty i x) (rst P κ s))).map Prod.fst =
      (P.onInput κ i x (s.loc i)).eval.map fun r => (applyInput i s r).1 := by
  rw [← bind_pure (queryParty i x), party_step, PMF.map_bind]
  simp only [pure_step]
  rfl

/-! ### Factoring the issuance prefix and the polls -/

/-- Joint law of the poll outcome and the real state after the issuance prefix and both polls. -/
private noncomputable def pollMeasure (P : PlainACTProtocol n LState Msg)
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ)) (c₁ c₂ : Fin (n + 1))
    (κ : ℕ) (z : List Bool) : PMF (Option (ℕ × ℕ) × (router(P, κ)).State) :=
  (router(P, κ)).init.eval.bind fun s =>
    Machine.closeEval ((router(P, κ)).runFrom (pre κ z >>= fun rs => pollNotes c₁ c₂ rs.1 rs.2) s)

private theorem eval_exec_onIssued (P : PlainACTProtocol n LState Msg)
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ)) (c₁ c₂ : Fin (n + 1))
    (G : ℕ → List Bool → ℕ → ℕ → ProbOracleComp (PlainACTEnvSpec n) Bool)
    (Z : Environment (n + 1) ACTInput (ACTOutput n) (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n))
      (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (hZ : ∀ κ z, Z κ z = pre κ z >>= fun rs => pollNotes c₁ c₂ rs.1 rs.2 >>= onIssued (G κ z))
    (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary (n + 1) _ _) ∅ Z κ z).eval =
      (pollMeasure P pre c₁ c₂ κ z).bind fun y =>
        (Machine.closeEval ((router(P, κ)).runFrom (onIssued (G κ z) y.1) y.2)).map Prod.fst := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval, hZ, pollMeasure, PMF.bind_bind]
  refine congrArg _ (funext fun s => ?_)
  rw [← bind_assoc, Machine.closeEval_runFrom_bind, PMF.map_bind]

/-! ### Stage laws -/

private theorem senderCount_append (c i : Fin (n + 1)) (net : List (Packet n Msg))
    (out : List (Fin (n + 1) × Msg)) :
    senderCount c (.inr (.headers (headersOf (net ++ tagFrom i out)))) =
      senderCount c (.inr (.headers (headersOf net))) + if i = c then out.length else 0 := by
  simp only [senderCount, headersOf, tagFrom, List.map_append, List.countP_append, List.map_map]
  split_ifs with h
  · subst h
    simp [List.countP_map, Function.comp_def]
  · simp [List.countP_map, Function.comp_def, h]

/-- Whether a party activation emitted at least one packet. -/
private def emits : Option (ACTOutput n) × LState × List (Fin (n + 1) × Msg) → Bool
  | (_, _, out) => !out.isEmpty

private theorem stage_right (P : PlainACTProtocol n LState Msg) (κ : ℕ) {c₁ c₂ : Fin (n + 1)}
    (hne : c₁ ≠ c₂) (ctx : List Bool) (d u₁ u₂ : ℕ) (s : PlainACTState n LState Msg) :
    (Machine.closeEval ((router(P, κ)).runFrom (spendProbeStage c₁ c₂ ctx d true u₁ u₂)
      (rst P κ s))).map Prod.fst = PMF.pure false := by
  simp only [spendProbeStage, ↓reduceIte, headers_step, party_step, PMF.map_bind]
  drop_uniform with r
  obtain ⟨o, l, out⟩ := r
  simp only [applyInput, pure_step, senderCount_append, Ne.symm hne, ↓reduceIte,
    Nat.add_zero, lt_self_iff_false, decide_false]

private theorem stage_left (P : PlainACTProtocol n LState Msg) (κ : ℕ) (c₁ c₂ : Fin (n + 1))
    (ctx : List Bool) (d u₁ u₂ : ℕ) (s : PlainACTState n LState Msg) :
    (Machine.closeEval ((router(P, κ)).runFrom (spendProbeStage c₁ c₂ ctx d false u₁ u₂)
      (rst P κ s))).map Prod.fst =
      (P.onInput κ c₁ (.spendReq u₁ ctx d) (s.loc c₁)).eval.map emits := by
  simp only [spendProbeStage, Bool.false_eq_true, ↓reduceIte, headers_step, party_step,
    PMF.map_bind]
  refine (congrArg _ (funext fun ⟨o, l, out⟩ => ?_)).trans (PMF.bind_pure_comp _ _)
  rcases out with _ | ⟨p, out⟩ <;>
    simp [applyInput, senderCount_append, emits]

private theorem stage_deliver (P : PlainACTProtocol n LState Msg) (κ : ℕ) (c₁ : Fin (n + 1))
    (ctx : List Bool) (d u₁ : ℕ) (post : ProbOracleComp (PlainACTEnvSpec n) (Option (ACTOutput n)))
    (s : PlainACTState n LState Msg) :
    (Machine.closeEval ((router(P, κ)).runFrom (spendDeliverStage c₁ ctx d post u₁)
      (rst P κ s))).map Prod.fst =
      (P.onInput κ c₁ (.spendReq u₁ ctx d) (s.loc c₁)).eval.bind fun r =>
        ((Machine.closeEval ((router(P, κ)).runFrom post (rst P κ (applyInput c₁ s r).2))).map
          Prod.fst).map (isPendingSpendOf d) := by
  simp only [spendDeliverStage, party_step, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  rw [Machine.closeEval_runFrom_bind, PMF.map_bind, PMF.map_comp]
  simp only [pure_step]
  rfl

/-! ### Frame lemma: schedules avoiding `c` ignore `c`'s local state -/

/-- Router states agreeing on the network and on every local state except that of party `c`. -/
private def AgreeOff (P : PlainACTProtocol n LState Msg) (κ : ℕ) (c : Fin (n + 1))
    (t₁ t₂ : (router(P, κ)).State) : Prop :=
  (unrst P κ t₁).net = (unrst P κ t₂).net ∧
    ∀ j, j ≠ c → (unrst P κ t₁).loc j = (unrst P κ t₂).loc j

private theorem update_agree {β : Type} {c i : Fin (n + 1)} {f g : Fin (n + 1) → β}
    (h : ∀ j, j ≠ c → f j = g j) (b : β) (j : Fin (n + 1)) (hj : j ≠ c) :
    Function.update f i b j = Function.update g i b j := by
  by_cases hji : j = i
  · subst hji
    simp
  · simp [Function.update_of_ne hji, h j hj]

private theorem agreeOff_applyInput {P : PlainACTProtocol n LState Msg} {κ : ℕ}
    {c i : Fin (n + 1)} {t₁ t₂ : (router(P, κ)).State} (h : AgreeOff P κ c t₁ t₂)
    (r : Option (ACTOutput n) × LState × List (Fin (n + 1) × Msg)) :
    AgreeOff P κ c (rst P κ (applyInput i (unrst P κ t₁) r).2)
      (rst P κ (applyInput i (unrst P κ t₂) r).2) := by
  obtain ⟨o, l, out⟩ := r
  exact ⟨congrArg (· ++ tagFrom i out) h.1, update_agree h.2 l⟩

private theorem agreeOff_applyRecv {P : PlainACTProtocol n LState Msg} {κ : ℕ}
    {c j : Fin (n + 1)} {idx : ℕ} {t₁ t₂ : (router(P, κ)).State} (h : AgreeOff P κ c t₁ t₂)
    (r : LState × List (Fin (n + 1) × Msg)) :
    AgreeOff P κ c (rst P κ (applyRecv j idx (unrst P κ t₁) r).2)
      (rst P κ (applyRecv j idx (unrst P κ t₂) r).2) := by
  obtain ⟨l, out⟩ := r
  exact ⟨congrArg (fun (net : List (Packet n Msg)) => net.eraseIdx idx ++ tagFrom j out) h.1,
    update_agree h.2 l⟩

private theorem frame_party {β : Type} (P : PlainACTProtocol n LState Msg) (κ : ℕ)
    {c i : Fin (n + 1)} (x : ACTInput) (hi : i ≠ c) {t₁ t₂ : (router(P, κ)).State}
    (h : AgreeOff P κ c t₁ t₂)
    (k₁ k₂ : Option (ACTOutput n) × (router(P, κ)).State → ProbOracleComp OracleSpec.empty β)
    (hk : ∀ r s₁ s₂, AgreeOff P κ c s₁ s₂ → k₁ (r, s₁) = k₂ (r, s₂)) :
    (((router(P, κ)).handle (.inl (i, x))).run t₁ >>= k₁) =
      (((router(P, κ)).handle (.inl (i, x))).run t₂ >>= k₂) := by
  rw [router_party_bind, router_party_bind, h.2 i hi]
  exact bind_congr fun r => hk _ _ _ (agreeOff_applyInput h r)

private theorem frame_deliver {β : Type} (P : PlainACTProtocol n LState Msg) (κ : ℕ)
    {c j : Fin (n + 1)} (idx : ℕ) (hj : j ≠ c) {t₁ t₂ : (router(P, κ)).State}
    (h : AgreeOff P κ c t₁ t₂)
    (k₁ k₂ : RoutedNetR (ACTOutput n) (PlainACTNetR n) × (router(P, κ)).State →
      ProbOracleComp OracleSpec.empty β)
    (hk : ∀ r s₁ s₂, AgreeOff P κ c s₁ s₂ → k₁ (r, s₁) = k₂ (r, s₂)) :
    (ProbOracleComp.sample (plainACTOnNet P κ (.deliver j idx) (unrst P κ t₁)) >>= fun rs =>
        k₁ (.inr rs.1, rst P κ rs.2)) =
      (ProbOracleComp.sample (plainACTOnNet P κ (.deliver j idx) (unrst P κ t₂)) >>= fun rs =>
        k₂ (.inr rs.1, rst P κ rs.2)) := by
  simp only [plainACTOnNet, h.1]
  rcases hx : (unrst P κ t₂).net[idx]? with _ | p
  · exact hk _ _ _ h
  · dsimp only
    split_ifs
    · rw [h.2 j hj, ProbOracleComp.sample_map, ProbOracleComp.sample_map, bind_map_left,
        bind_map_left]
      exact bind_congr fun r => hk _ _ _ (agreeOff_applyRecv h r)
    · exact hk _ _ _ h

private theorem frame_net {β : Type} (P : PlainACTProtocol n LState Msg) (κ : ℕ)
    {c : Fin (n + 1)} (q : PlainACTNetQ n) (hq : AvoidsQuery c (.inr (.inr q)))
    {t₁ t₂ : (router(P, κ)).State} (h : AgreeOff P κ c t₁ t₂)
    (k₁ k₂ : RoutedNetR (ACTOutput n) (PlainACTNetR n) × (router(P, κ)).State →
      ProbOracleComp OracleSpec.empty β)
    (hk : ∀ r s₁ s₂, AgreeOff P κ c s₁ s₂ → k₁ (r, s₁) = k₂ (r, s₂)) :
    (((router(P, κ)).handle (.inr (.inr q))).run t₁ >>= k₁) =
      (((router(P, κ)).handle (.inr (.inr q))).run t₂ >>= k₂) := by
  rw [router_net_bind, router_net_bind]
  rcases q with _ | ⟨j, idx⟩
  · simp only [plainACTOnNet, h.1, ProbOracleComp.sample_pure, pure_bind]
    exact hk _ _ _ h
  · exact frame_deliver P κ idx hq h k₁ k₂ hk

/-- **Frame lemma:** a schedule that never activates party `c` has the same output law from any two
router states agreeing on the network and on every local state except `c`'s. -/
private theorem frame {α : Type} (P : PlainACTProtocol n LState Msg) (κ : ℕ) {c : Fin (n + 1)}
    (prog : ProbOracleComp (PlainACTEnvSpec n) α)
    (hprog : ProbOracleComp.QueriesSatisfy (AvoidsQuery c) prog)
    {t₁ t₂ : (router(P, κ)).State} (h : AgreeOff P κ c t₁ t₂) :
    (Machine.closeEval ((router(P, κ)).runFrom prog t₁)).map Prod.fst =
      (Machine.closeEval ((router(P, κ)).runFrom prog t₂)).map Prod.fst := by
  rw [← Machine.closeEval_map, ← Machine.closeEval_map, map_eq_pure_bind, map_eq_pure_bind]
  refine congrArg Machine.closeEval (Machine.runFrom_intertwine (router(P, κ)) (router(P, κ))
    (AvoidsQuery c) (AgreeOff P κ c) prog hprog t₁ t₂ h _ _ (fun _ _ _ _ => rfl) ?_)
  rintro (⟨i, x⟩ | ⟨i, x⟩ | q) s₁ s₂ k₁ k₂ hq hR hk
  · exact frame_party P κ x hq hR k₁ k₂ hk
  · rw [corruptRouter_handle_inr_inl_of_notMem ∅ _ (Finset.notMem_empty i)]
    exact hk _ _ _ hR
  · exact frame_net P κ q hq hR k₁ k₂ hk

/-! ### The silence bound -/

/-- Linear lift of a pointwise sum bound through a common outer `PMF.bind`. -/
private theorem sum_bind_le {α ι : Type*} (μ : PMF α) (J : Finset ι) (f g : ι → α → PMF Bool)
    (h : ∀ a, ∑ j ∈ J, f j a true ≤ 1 + ∑ j ∈ J, g j a true) :
    ∑ j ∈ J, (μ.bind (f j)) true ≤ 1 + ∑ j ∈ J, (μ.bind (g j)) true := by
  simp only [PMF.bind_apply]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable,
    ← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  calc ∑' a, ∑ j ∈ J, μ a * f j a true ≤ ∑' a, (μ a + ∑ j ∈ J, μ a * g j a true) :=
        tsum_le_tsum fun a => by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          calc μ a * ∑ j ∈ J, f j a true ≤ μ a * (1 + ∑ j ∈ J, g j a true) := by
                gcongr
                exact h a
            _ = μ a + μ a * ∑ j ∈ J, g j a true := by rw [mul_add, mul_one]
    _ = 1 + ∑' a, ∑ j ∈ J, μ a * g j a true := by rw [tsum_add, PMF.tsum_coe]

/-- A Boolean `PMF.bind` succeeds with probability at most the probability of the flag `e` plus
any bound `c` on the success probability of the unflagged branches. -/
private theorem bind_true_le {α : Type*} (ν : PMF α) (f : α → PMF Bool) (e : α → Bool)
    (c : ℝ≥0∞) (h : ∀ a, e a = false → f a true ≤ c) : (ν.bind f) true ≤ (ν.map e) true + c := by
  rw [PMF.bind_apply]
  calc ∑' a, ν a * f a true ≤ ∑' a, (ν a * (PMF.pure (e a)) true + ν a * c) :=
        tsum_le_tsum fun a => by
          cases he : e a
          · have hc : ν a * f a true ≤ ν a * c := by
              gcongr
              exact h a he
            simpa using hc
          · have h1 : ν a * f a true ≤ ν a * 1 := by
              gcongr
              exact PMF.coe_le_one _ _
            simpa using le_add_right h1
    _ = (ν.map e) true + c := by
        rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        rfl

private theorem isPendingSpendOf_inj {d₁ d₂ : ℕ} {o : Option (ACTOutput n)}
    (h₁ : isPendingSpendOf d₁ o = true) (h₂ : isPendingSpendOf d₂ o = true) : d₁ = d₂ := by
  rcases o with _ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_, _, d'⟩ <;>
    simp only [isPendingSpendOf, decide_eq_true_eq, Bool.false_eq_true] at h₁ h₂
  exact h₁.symm.trans h₂

/-- At most one of the pairwise distinct debits `d j` matches a given party output. -/
private theorem sum_pure_isPendingSpendOf_le {ι : Type*} (J : Finset ι) (d : ι → ℕ)
    (hd : Set.InjOn d J) (o : Option (ACTOutput n)) :
    ∑ j ∈ J, (PMF.pure (isPendingSpendOf (d j) o)) true ≤ 1 := by
  by_cases hex : ∃ j₀ ∈ J, isPendingSpendOf (d j₀) o = true
  · obtain ⟨j₀, hj₀, hp₀⟩ := hex
    rw [Finset.sum_eq_single_of_mem j₀ hj₀ fun j hj hne => ?_]
    · exact PMF.coe_le_one _ _
    · have hf : isPendingSpendOf (d j) o = false := by
        by_contra hc
        exact hne (hd hj hj₀ (isPendingSpendOf_inj (by simpa using hc) hp₀))
      simp [hf]
  · simp only [not_exists, not_and, Bool.not_eq_true] at hex
    exact (Finset.sum_eq_zero fun j hj => by simp [hex j hj]).le.trans zero_le_one

/-- Pending-spend reports with pairwise distinct debits are disjoint events. -/
private theorem sum_isPendingSpendOf_le {ι : Type*} (Q : PMF (Option (ACTOutput n)))
    (J : Finset ι) (d : ι → ℕ) (hd : Set.InjOn d J) :
    ∑ j ∈ J, (Q.map (isPendingSpendOf (d j))) true ≤ 1 := by
  calc ∑ j ∈ J, (Q.map (isPendingSpendOf (d j))) true =
        ∑' o, Q o * ∑ j ∈ J, (PMF.pure (isPendingSpendOf (d j) o)) true := by
        simp only [← PMF.bind_pure_comp, PMF.bind_apply, Function.comp_apply, Finset.mul_sum]
        exact (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm
    _ ≤ ∑' o, Q o * 1 := tsum_le_tsum fun o => by
        gcongr
        exact sum_pure_isPendingSpendOf_le J d hd o
    _ = 1 := by simp only [mul_one, PMF.tsum_coe]

private theorem eval_exec_probe (P : PlainACTProtocol n LState Msg)
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ)) (c₁ c₂ : Fin (n + 1))
    (ctx : List Bool) (d : ℕ) (right : Bool) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary (n + 1) _ _) ∅
        (spendProbeEnv pre c₁ c₂ ctx d right) κ z).eval =
      (pollMeasure P pre c₁ c₂ κ z).bind fun y =>
        (Machine.closeEval ((router(P, κ)).runFrom
          (onIssued (spendProbeStage c₁ c₂ ctx d right) y.1) y.2)).map Prod.fst :=
  eval_exec_onIssued P pre c₁ c₂ (fun _ _ => spendProbeStage c₁ c₂ ctx d right) _
    (fun _ _ => rfl) κ z

private theorem eval_exec_deliver (P : PlainACTProtocol n LState Msg)
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ))
    (post : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (Option (ACTOutput n)))
    (c₁ c₂ : Fin (n + 1)) (ctx : List Bool) (d κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary (n + 1) _ _) ∅
        (spendDeliverEnv pre post c₁ c₂ ctx d) κ z).eval =
      (pollMeasure P pre c₁ c₂ κ z).bind fun y =>
        (Machine.closeEval ((router(P, κ)).runFrom
          (onIssued (fun u₁ _ => spendDeliverStage c₁ ctx d (post κ z) u₁) y.1) y.2)).map
          Prod.fst :=
  eval_exec_onIssued P pre c₁ c₂ (fun κ z u₁ _ => spendDeliverStage c₁ ctx d (post κ z) u₁) _
    (fun _ _ => rfl) κ z

/-- Pointwise silence bound after the issuance prefix and both polls. -/
private theorem silence_pointwise (P : PlainACTProtocol n LState Msg) (κ : ℕ)
    {c₁ : Fin (n + 1)} (c₂ : Fin (n + 1)) (ctx : List Bool)
    (post : ProbOracleComp (PlainACTEnvSpec n) (Option (ACTOutput n)))
    (hpost : ProbOracleComp.QueriesSatisfy (AvoidsQuery c₁) post) {ι : Type*} (J : Finset ι)
    (d : ι → ℕ) (hd : Set.InjOn d J) (y : Option (ℕ × ℕ) × (router(P, κ)).State) :
    ∑ j ∈ J, ((Machine.closeEval ((router(P, κ)).runFrom
        (onIssued (fun u₁ _ => spendDeliverStage c₁ ctx (d j) post u₁) y.1) y.2)).map
          Prod.fst) true ≤
      1 + ∑ j ∈ J, ((Machine.closeEval ((router(P, κ)).runFrom
        (onIssued (spendProbeStage c₁ c₂ ctx (d j) false) y.1) y.2)).map Prod.fst) true := by
  obtain ⟨o, st⟩ := y
  obtain ⟨s, rfl⟩ : ∃ s, rst P κ s = st := ⟨unrst P κ st, rfl⟩
  rcases o with _ | ⟨u₁, u₂⟩
  · simp [onIssued]
  · simp only [onIssued, stage_deliver, stage_left]
    let Q₀ := (Machine.closeEval ((router(P, κ)).runFrom post (rst P κ s))).map Prod.fst
    have hle (j : ι) := bind_true_le (P.onInput κ c₁ (.spendReq u₁ ctx (d j)) (s.loc c₁)).eval
      (fun r => ((Machine.closeEval ((router(P, κ)).runFrom post
        (rst P κ (applyInput c₁ s r).2))).map Prod.fst).map (isPendingSpendOf (d j)))
      emits ((Q₀.map (isPendingSpendOf (d j))) true) fun r he => by
        obtain ⟨o', l, out⟩ := r
        obtain rfl : out = [] := by simpa [emits] using he
        have hfr := frame P κ post hpost (t₁ := rst P κ (applyInput c₁ s (o', l, [])).2)
          (t₂ := rst P κ s) ⟨List.append_nil _, fun i hi => Function.update_of_ne hi _ _⟩
        exact le_of_eq (congrArg (fun Q => (Q.map (isPendingSpendOf (d j))) true) hfr)
    refine (Finset.sum_le_sum fun j _ => hle j).trans ?_
    rw [Finset.sum_add_distrib, add_comm]
    gcongr
    exact sum_isPendingSpendOf_le Q₀ J d hd

/-- **Real-world swapped-spender law:** when client `c2 != c1` spends, `spendProbeEnv` never sees a
new `c1`-sent packet and outputs `false` with probability `1`, for every `PlainACTProtocol`. -/
theorem eval_exec_real_spendProbeEnv_right (P : PlainACTProtocol n LState Msg)
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ)) {c₁ c₂ : Fin (n + 1)}
    (hne : c₁ ≠ c₂) (ctx : List Bool) (d κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary (n + 1) _ _) ∅
        (spendProbeEnv pre c₁ c₂ ctx d true) κ z).eval = PMF.pure false := by
  rw [eval_exec_probe]
  drop_uniform with y
  obtain ⟨o, st⟩ := y
  obtain ⟨s, rfl⟩ : ∃ s, rst P κ s = st := ⟨unrst P κ st, rfl⟩
  rcases o with _ | ⟨u₁, u₂⟩
  · exact pure_step P κ false _
  · exact stage_right P κ hne ctx d u₁ u₂ s

/-- **Silence bound:** for every `PlainACTProtocol`, issuance prefix `pre`, follow-up schedules
`post` never activating client `c1`, and pairwise distinct debits `d j` (`j in J`),
`sum_j deliverProb (d j) <= 1 + sum_j emitProb (d j)`. -/
theorem deliverProb_sum_le_one_add_emitProb (P : PlainACTProtocol n LState Msg)
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ))
    (post : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (Option (ACTOutput n)))
    (c₁ c₂ : Fin (n + 1)) (ctx : List Bool)
    (hpost : ∀ κ z, ProbOracleComp.QueriesSatisfy (AvoidsQuery c₁) (post κ z)) {ι : Type*}
    (J : Finset ι) (d : ι → ℕ) (hd : Set.InjOn d J) (κ : ℕ) (z : List Bool) :
    ∑ j ∈ J, deliverProb P pre post c₁ c₂ ctx (d j) κ z ≤
      1 + ∑ j ∈ J, emitProb P pre c₁ c₂ ctx (d j) κ z := by
  rw [← ENNReal.coe_le_coe]
  push_cast
  simp only [deliverProb, emitProb, Game.coe_succProbability_ennreal, eval_exec_probe,
    eval_exec_deliver]
  exact sum_bind_le _ J _ _ (silence_pointwise P κ c₂ ctx (post κ z) (hpost κ z) J d hd)

/-! ### Closed honest-relay witness -/

/-- Honest-relay plain-network ACT protocol: a spending client sends `(ctx, debit)` to issuer `0`,
which reports the last received spend on `pollPendingSpend`; every `pollIssue` reports note `0`.
It completes every single spend under `relayPost` and emits a packet on every spend. -/
@[expose] def relayACT (n : ℕ) : PlainACTProtocol n (Option (List Bool × ℕ)) (List Bool × ℕ) where
  init _ := pure fun _ => none
  onInput _ _ x l :=
    match x with
    | .spendReq _ ctx d => pure (none, l, [(0, (ctx, d))])
    | .pollIssue _ => pure (some (.issueResult (some 0)), l, [])
    | .pollPendingSpend => pure (l.map fun (ctx, d) => .pendingSpend 0 ctx d, l, [])
    | _ => pure (none, l, [])
  onRecv _ _ _ m _ := pure (some m, [])

/-- Query-free issuance prefix returning request handles `(0, 0)`. -/
@[expose] def relayPre (n : ℕ) : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ) :=
  fun _ _ => pure (0, 0)

/-- Follow-up schedule: deliver pending packet `0` to issuer `0` and poll its pending spend. -/
@[expose] def relayPost (n : ℕ) :
    ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (Option (ACTOutput n)) :=
  fun _ _ => queryAdv (.inr (.deliver 0 0)) >>= fun _ => queryParty 0 .pollPendingSpend

/-- `relayPre` submits no party input at all. -/
theorem relayPre_issueOnly (n : ℕ) (ctx : List Bool) (dmax κ : ℕ) (z : List Bool) :
    ProbOracleComp.QueriesSatisfy (IssueOnlyQuery ctx dmax) (relayPre n κ z) :=
  OracleComp.QueriesSatisfy.pure _

/-- `relayPost` activates only issuer `0`. -/
theorem relayPost_avoids {c₁ : Fin (n + 1)} (hc₁ : c₁ ≠ 0) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.QueriesSatisfy (AvoidsQuery c₁) (relayPost n κ z) :=
  OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query (Ne.symm hc₁))
    fun _ => ProbOracleComp.QueriesSatisfy.query (Ne.symm hc₁)

private theorem relay_init (κ : ℕ) :
    ((router((relayACT n), κ)).init).eval = PMF.pure (rst (relayACT n) κ ⟨fun _ => none, []⟩) := by
  change ((fun l => (⟨l, []⟩ : PlainACTState n _ _)) <$>
    (pure fun _ => none : ProbComp (Fin (n + 1) → Option (List Bool × ℕ)))).eval = _
  rw [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
  rfl

private theorem pollMeasure_relay (c₁ c₂ : Fin (n + 1)) (κ : ℕ) (z : List Bool) :
    pollMeasure (relayACT n) (relayPre n) c₁ c₂ κ z =
      PMF.pure (some (0, 0), rst (relayACT n) κ ⟨fun _ => none, []⟩) := by
  rw [pollMeasure, relay_init, PMF.pure_bind]
  simp only [relayPre, pure_bind, pollNotes, party_step, relayACT, ProbComp.eval_pure,
    PMF.pure_bind, applyInput, tagFrom, List.map_nil, List.append_nil, Function.update_eq_self]
  exact (Machine.closeEval_pure _).trans rfl

/-- The honest relay completes `c1`'s spend with probability `1`. -/
theorem deliverProb_relayACT (c₁ c₂ : Fin (n + 1)) (ctx : List Bool) (d κ : ℕ) (z : List Bool) :
    deliverProb (relayACT n) (relayPre n) (relayPost n) c₁ c₂ ctx d κ z = 1 := by
  rw [deliverProb, eval_exec_deliver, pollMeasure_relay, PMF.pure_bind]
  simp only [onIssued, stage_deliver, relayACT, ProbComp.eval_pure, PMF.pure_bind, applyInput,
    relayPost, net_step, plainACTOnNet, tagFrom, List.map_cons, List.map_nil, List.nil_append,
    List.getElem?_cons_zero, ↓reduceIte, applyRecv, ProbComp.eval_map, PMF.pure_map,
    party_last, Function.update_self, Option.map_some, isPendingSpendOf, decide_true]
  exact Game.succProbability_eq_one_iff.mpr rfl

/-- The honest relay's spend activation always emits a packet. -/
theorem emitProb_relayACT (c₁ c₂ : Fin (n + 1)) (ctx : List Bool) (d κ : ℕ) (z : List Bool) :
    emitProb (relayACT n) (relayPre n) c₁ c₂ ctx d κ z = 1 := by
  rw [emitProb, eval_exec_probe, pollMeasure_relay, PMF.pure_bind]
  simp only [onIssued, stage_left, relayACT, ProbComp.eval_pure, PMF.pure_map]
  exact Game.succProbability_eq_one_iff.mpr rfl

end Cslib.Crypto.Protocols.UC.ACT
