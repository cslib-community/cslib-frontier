/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Typed-Push Realizations of `syncSigProtocol`

Original library results (no cited theorem is claimed) lifting the signature-based synchronous
broadcast-signature protocol `syncSigProtocol` and its simulator `syncSigSim` from the pull-model
execution `UC.exec` to the statically typed pull-to-push bridge `TypedPush.ucTypedPushSystem`
(toward `#8377`; related to `#10521`, `#11047`).

## Why the simulator is capped

The bridge requires a per-activation external-query budget that holds from every adversary state.
`syncSigSim` has none for `1 ≤ rounds` (`not_isExtQueryBounded_syncSigSim`): `.advanceRound`
forwards every buffered injection that verifies, and the budget quantifies over unreachable states
with arbitrarily large buffers. `syncSigCapSim` therefore fails closed above a buffer cap `B κ`. One
activation buffers at most one new injection, so an environment making at most `B κ` external
queries cannot reach the cut, and `absorbAdversary_syncSigCapSim` is an equality of programs.

## Model and scope

* Bounds live in this library's fixed-party, fixed-round, single-session, static-corruption UC port
  model. The typed-push systems embed pull-model components only: arbitrary native push components
  are out of scope, and no equivalence with interactive Turing machine UC [Canetti2020] is claimed.
* `SyncSigPushBudget` counts external queries only (private coins are free). Its budgets are
  explicit hypotheses and are not derived from strict PPT. The ideal simulator depends on the cap
  `B`, hence on the query budget of the environments it serves.
* The strict-PPT statements concern output laws. No running-time certificate is given for the
  scheduler or for `syncSigCapSim`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.syncSigCapSim`: `syncSigSim` cut at `B κ` buffered injections.
* `Cslib.Crypto.Protocols.UC.TypedPush.SyncSigPushBudget`: pointwise query and step budgets.
* `Cslib.Crypto.Protocols.UC.TypedPush.syncSigPushReal`,
  `Cslib.Crypto.Protocols.UC.TypedPush.syncSigPushIdeal`: real and ideal typed-push runs.
* `Cslib.Crypto.Protocols.UC.TypedPush.pushProbeEnv`: one-query environment for the fuel separation.

## Main results

* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_syncSigCapSim`,
  `Cslib.Crypto.Protocols.UC.absorbAdversary_syncSigCapSim`: uniform budget `n + 1 + B κ`, and
  invisibility of the cut.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_typedPush_syncSigProtocol`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_typedPush_syncSigCapSim`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_typedPush_syncSig_none_eq_zero`: exact pull-model
  output laws and zero timeout probability.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_syncSigPush_of_exact`,
  `Cslib.Crypto.Protocols.UC.TypedPush.advantage_syncSigPush_le_eufCma`,
  `Cslib.Crypto.Protocols.UC.TypedPush.advantage_syncSigPush_fsyncSig_le_eufCma`,
  `Cslib.Crypto.Protocols.UC.TypedPush.syncSigPush_indistinguishableWithin_of_reduction_within`:
  concrete security with the factor `n - C.card`, and error `0` on `IsExactSyncSigRegime`.
* `Cslib.Crypto.Protocols.UC.TypedPush.syncSigPush_close_of_eufCma`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isPPT_syncSigPush`: closeness under `S.EUFCMA` and strict-PPT
  output laws on `syncSigExecCutSource` tests.
* `Cslib.Crypto.Protocols.UC.TypedPush.advantage_syncSigPush_pushProbeEnv`,
  `Cslib.Crypto.Protocols.UC.TypedPush.not_syncSigPush_indistinguishableWithin_four`: exact step
  threshold `ucPullBridgeFuel 1 1 = 5`, with advantage `1` one step below it.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: background for the UC execution
  model and the dummy adversary; no statement is imported from it.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM (encBool)
open scoped NNReal

/-! ### 1. A per-activation-bounded cut of `syncSigSim` -/

section CapSim

variable {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ)

/-- Fail-closed cut of `syncSigSim`: an activation from a state buffering more than `B κ` raw
injections returns `.inl none` without external queries; every other activation is that of
`syncSigSim`. The cut makes the per-activation external-query budget uniform in the state
(`isExtQueryBounded_syncSigCapSim`), which `syncSigSim` itself lacks for `1 ≤ rounds`
(`not_isExtQueryBounded_syncSigSim`). -/
@[expose] def syncSigCapSim (S : WordSignatureScheme) (n : ℕ) (sender : Fin n) (rounds : ℕ)
    (B : ℕ → ℕ) :
    ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool))
      (SyncSigRealQ n) (SyncSigRealR n) := fun κ C =>
  { syncSigSim S n sender rounds κ C with
    handle := fun q st =>
      if SyncSigSimState.bufferedCount st ≤ B κ then
        ((syncSigSim S n sender rounds κ C).handle q).run st
      else pure (.inl none, st) }

/-- `syncSigCapSim` makes at most `n + 1 + B κ` external queries per activation from every state,
including unreachable ones (private coins are free). -/
theorem isExtQueryBounded_syncSigCapSim (B : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    (syncSigCapSim S n sender rounds B κ C).IsExtQueryBounded (n + 1 + B κ) := by
  intro q st
  change ProbOracleComp.IsQueryBounded (if SyncSigSimState.bufferedCount st ≤ B κ then
    ((syncSigSim S n sender rounds κ C).handle q).run st else pure (.inl none, st)) _
  split_ifs with h
  · refine (isExtQueryBounded_syncSigSim_handle S sender rounds κ C q st).mono ?_
    split_ifs <;> omega
  · exact .pure _ _

private theorem bufferedCount_inject_le (st : SyncSigSimState n) (j : Fin n)
    (pkt : SyncSignedChain n) :
    SyncSigSimState.bufferedCount
      { st with net := (st.net.onBackdoor rounds (.inject j pkt)).2 } ≤ st.bufferedCount + 1 := by
  dsimp only [SyncNetState.onBackdoor, SyncSigSimState.bufferedCount]
  split_ifs
  · rw [Finset.sum_congr rfl fun k _ =>
        Function.apply_update (fun _ s => Finset.card s) st.net.injected j
          (insert pkt (st.net.injected j)) k,
      Finset.sum_update_of_mem (Finset.mem_univ j),
      Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j)
        (fun k => (st.net.injected k).card)]
    have := Finset.card_insert_le pkt (st.net.injected j)
    omega
  · exact Nat.le_succ _

/-- One activation of `syncSigSim` buffers at most one additional raw injection. -/
theorem bufferedCount_syncSigSim_step_le (κ : ℕ) (C : Finset (Fin n)) (q : SyncSigRealQ n)
    (st : SyncSigSimState n) (y : SyncSigRealR n × SyncSigSimState n)
    (hy : y ∈ OracleComp.support (((syncSigSim S n sender rounds κ C).handle q).run st)) :
    y.2.bufferedCount ≤ st.bufferedCount + 1 := by
  have hsame : ∀ s' : SyncSigSimState n, s'.net.injected = st.net.injected →
      s'.bufferedCount ≤ st.bufferedCount + 1 := fun s' hs' => by
    simp only [SyncSigSimState.bufferedCount, hs']
    exact Nat.le_succ _
  rcases q with _ | ⟨⟨i⟩⟩ | ⟨i, x⟩ | (i | i | ⟨j, pkt⟩ | _) <;>
    dsimp only [syncSigSim, StateT.run] at hy
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    exact hsame _ rfl
  · split_ifs at hy <;> obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    · exact hsame _ rfl
    · exact hsame _ (SyncNetState.registerKey_injected _ _ _)
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hy
    · cases x with
      | registerKey _ =>
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
        exact hsame _ (SyncNetState.registerKey_injected _ _ _)
      | sendRound _ _ =>
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
        exact hsame _ rfl
      | readInbox =>
        supp_cases hy with ⟨_, -, rfl⟩
        exact hsame _ rfl
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact hsame _ rfl
  · split_ifs at hy
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact hsame _ rfl
    · supp_cases hy with ⟨_, -, rfl⟩
      exact hsame _ rfl
  · split_ifs at hy
    · obtain ⟨_, -, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      split_ifs at hy'
      · supp_cases hy' with ⟨_, -, rfl⟩
        exact hsame _ (SyncNetState.registerKey_injected _ _ _)
      · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
        exact hsame _ rfl
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact hsame _ rfl
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    exact bufferedCount_inject_le rounds st j pkt
  · split_ifs at hy
    · obtain ⟨_, -, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      split_ifs at hy'
      · supp_cases hy' with ⟨_, -, _, -, _, -, rfl⟩
        simp [SyncSigSimState.bufferedCount, SyncSigSimState.advance]
      · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
        exact hsame _ rfl
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact hsame _ rfl

private theorem liftAdversary_runFrom_party {In Out NQ NR Q R α : Type}
    (M : Machine (netSpec NQ NR) (netSpec Q R)) (p : Fin n × In)
    (cont : Option Out → ProbOracleComp (execSpec n In Out Q R) α) (s : M.State) :
    (liftAdversary (Out := Out) M).runFrom
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (.inl p))) cont) s =
      ProbOracleComp.query (Sum.inl p) >>= fun r =>
        (liftAdversary (Out := Out) M).runFrom (cont r) s := by
  let LA := liftAdversary (n := n) (In := In) (Out := Out) M
  let sL : LA.State := s
  have hL : (LA.handle (.inl p)).run sL =
      (fun a => (a, sL)) <$> ProbOracleComp.query (Sum.inl p) := liftAdversary_handle_inl M p s
  exact (Machine.runFrom_bind LA (ProbOracleComp.query (.inl p)) cont sL).trans
    (by rw [Machine.runFrom_query, hL, bind_map_left])

private theorem liftAdversary_runFrom_control {In Out NQ NR Q R α : Type}
    (M : Machine (netSpec NQ NR) (netSpec Q R)) (q : Q)
    (cont : R → ProbOracleComp (execSpec n In Out Q R) α) (s : M.State) :
    (liftAdversary (Out := Out) M).runFrom
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (.inr q))) cont) s =
      Machine.liftRightProgram (partySpec n In Out) ((M.handle q).run s) >>= fun y =>
        (liftAdversary (Out := Out) M).runFrom (cont y.1) y.2 := by
  let LA := liftAdversary (n := n) (In := In) (Out := Out) M
  let sL : LA.State := s
  exact (Machine.runFrom_bind LA (ProbOracleComp.query (.inr q)) cont sL).trans
    (congrArg (· >>= _) (Machine.runFrom_query LA (.inr q) sL))

private theorem liftAdversary_runFrom_congr {In Out NQ NR Q R α : Type}
    (M : Machine (netSpec NQ NR) (netSpec Q R))
    (h : (q : Q) → StateT M.State (ProbOracleComp (netSpec NQ NR)) (netSpec Q R q))
    (pot : M.State → ℕ) (B : ℕ)
    (hagree : ∀ q s, pot s ≤ B → (h q).run s = (M.handle q).run s)
    (hgrow : ∀ q s, ∀ y ∈ OracleComp.support ((M.handle q).run s), pot y.2 ≤ pot s + 1)
    (prog : ProbOracleComp (execSpec n In Out Q R) α) {k : ℕ}
    (hprog : ProbOracleComp.IsQueryBounded prog k) (s : M.State) (hs : pot s + k ≤ B) :
    (liftAdversary (n := n) (In := In) (Out := Out) { M with handle := h }).runFrom prog s =
      (liftAdversary (n := n) (In := In) (Out := Out) M).runFrom prog s := by
  let M' : Machine (netSpec NQ NR) (netSpec Q R) := { M with handle := h }
  induction prog using OracleComp.induction generalizing k s with
  | pure a => rfl
  | query_bind u cont ih =>
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hprog
    rcases u with m | (p | q)
    · refine (machine_runFrom_sample (liftAdversary M') m cont s).trans
        (Eq.trans ?_ (machine_runFrom_sample (liftAdversary M) m cont s).symm)
      exact bind_congr fun a => ih a (hcont a) s hs
    · simp only [Sum.elim_inr] at hle hcont
      refine (liftAdversary_runFrom_party M' p cont s).trans
        (Eq.trans ?_ (liftAdversary_runFrom_party M p cont s).symm)
      exact bind_congr fun a => ih a (hcont a) s (by omega)
    · simp only [Sum.elim_inr] at hle hcont
      refine (liftAdversary_runFrom_control M' q cont s).trans
        (Eq.trans ?_ (liftAdversary_runFrom_control M q cont s).symm)
      rw [show (M'.handle q).run s = (M.handle q).run s from hagree q s (by omega)]
      refine OracleComp.bind_congr_on_support fun y hy => ih y.1 (hcont y.1) y.2 ?_
      simp only [Machine.liftRightProgram, OracleComp.support,
        OracleComp.supportWith_interpret] at hy
      have := hgrow q s y (OracleComp.supportWith_mono (fun _ _ _ => Set.mem_univ _) _ hy)
      omega

/-- The cut is invisible to every environment making at most `B κ` external queries: absorbing
`syncSigCapSim` or `syncSigSim` gives the same program (an equality of programs, not only of output
laws). -/
theorem absorbAdversary_syncSigCapSim (B : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigRealQ n) (SyncSigRealR n)) (κ : ℕ) (z : List Bool)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) (B κ)) :
    absorbAdversary C (syncSigCapSim S n sender rounds B) Z κ z =
      absorbAdversary C (syncSigSim S n sender rounds) Z κ z := by
  refine OracleComp.bind_congr_on_support fun s hs => congrArg (Functor.map Prod.fst) ?_
  have hst : s ∈ (syncSigSim S n sender rounds κ C).init.eval.support :=
    ProbOracleComp.support_sample _ ▸ hs
  dsimp only [syncSigSim] at hst
  rw [ProbComp.eval_map] at hst
  obtain ⟨keys, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hst
  exact liftAdversary_runFrom_congr (syncSigSim S n sender rounds κ C)
    (syncSigCapSim S n sender rounds B κ C).handle SyncSigSimState.bufferedCount (B κ)
    (fun q s hs => ite_eq_left hs) (bufferedCount_syncSigSim_step_le S sender rounds κ C)
    (Z κ z) hZ _ (by simp [SyncSigSimState.bufferedCount])

end CapSim

/-! ### 2. Typed-push realizations -/

namespace TypedPush

section Realize

variable {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ) {Q R : Type}

/-- Pointwise resource condition at `(κ, z)` for the typed-push runs below. For some `qZ` and `qA`,
the environment makes at most `qZ` external queries, the adversary makes at most `qA` external
queries per activation, the simulator cap `B κ` covers all `max qA 1 * qZ` queries of the absorbed
environment, and `fuel κ z` covers `ucPullBridgeFuel` for the capped composed simulator. -/
@[expose] def SyncSigPushBudget {n : ℕ} {Q R : Type}
    (A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) Q R) (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) Q R)
    (B : ℕ → ℕ) (fuel : ℕ → List Bool → ℕ) (κ : ℕ) (z : List Bool) : Prop :=
  ∃ qZ qA : ℕ, ProbOracleComp.IsQueryBounded (Z κ z) qZ ∧ (A κ C).IsExtQueryBounded qA ∧
    max qA 1 * qZ ≤ B κ ∧ ucPullBridgeFuel qZ (qA * (n + 1 + B κ)) ≤ fuel κ z

variable {A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
    (SyncSigFullNetQ n) (SyncSigFullNetR n) Q R} {C : Finset (Fin n)}
  {Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) Q R}
  {B : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}

/-- Within `SyncSigPushBudget`, the typed-push run of `syncSigProtocol` never times out and has the
output law of the pull-model execution. -/
theorem eval_run_typedPush_syncSigProtocol {κ : ℕ} {z : List Bool}
    (h : SyncSigPushBudget A C Z B fuel κ z) :
    (run (ucTypedPushSystem (syncSigProtocol S n sender rounds) A C Z κ) z (fuel κ z)).eval =
      (UC.exec (syncSigProtocol S n sender rounds) A C Z κ z).eval.map some := by
  obtain ⟨qZ, qA, hZ, hA, -, hf⟩ := h
  refine eval_run_ucTypedPushSystem _ A C Z κ z hZ hA (le_trans ?_ hf)
  have hq : qA ≤ qA * (n + 1 + B κ) := Nat.le_mul_of_pos_right _ (by omega)
  unfold ucPullBridgeFuel
  gcongr

/-- Within `SyncSigPushBudget`, the typed-push run of any `φ` on the `fSyncSigWord` backdoor
interface with the capped simulator `compSim (syncSigCapSim S n sender rounds B) A` never times out
and has the output law of the pull-model execution with the uncapped `compSim (syncSigSim ..) A`.
-/
theorem eval_run_typedPush_syncSigCapSim
    (φ : UC.Protocol n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool))) {κ : ℕ} {z : List Bool}
    (h : SyncSigPushBudget A C Z B fuel κ z) :
    (run (ucTypedPushSystem φ (compSim (syncSigCapSim S n sender rounds B) A) C Z κ) z
        (fuel κ z)).eval =
      (UC.exec φ (compSim (syncSigSim S n sender rounds) A) C Z κ z).eval.map some := by
  obtain ⟨qZ, qA, hZ, hA, hB, hf⟩ := h
  rw [eval_run_ucTypedPushSystem φ (compSim (syncSigCapSim S n sender rounds B) A) C Z κ z hZ
    (hA.comp (isExtQueryBounded_syncSigCapSim S sender rounds B κ C)) hf, exec_compSim,
    exec_compSim, exec_eq_exec_dummy, exec_eq_exec_dummy φ (syncSigSim S n sender rounds)]
  have habs := absorbAdversary_syncSigCapSim S sender rounds B C (absorbAdversary C A Z) κ z
    ((Machine.isExtQueryBounded_link
      (Machine.isExtQueryBounded_liftRight (partySpec n _ _) hA) hZ).mono hB)
  simp only [exec_dummyAdversary, habs]

private theorem eval_exec_of_eval_run {Node : Type} [DecidableEq Node] [FinEnum Node]
    {eSig : PortSig} {nSig : Node → PortSig} {Sys : TypedSystem eSig nSig} {z : List Bool}
    {f : ℕ} {G : ProbComp Bool} (h : (run Sys z f).eval = G.eval.map some) :
    (exec Sys z f).eval = G.eval := by
  rw [exec, ProbComp.eval_map, h, PMF.map_comp]
  exact PMF.map_id _

/-- Typed-push run of `syncSigProtocol` against `A` and `Z` at step budget `fuel`, with timeouts
decided as `false`. -/
@[expose] def syncSigPushReal {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ)
    {Q R : Type} (A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) Q R) (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) Q R)
    (fuel : ℕ → List Bool → ℕ) : Computational.Run := fun κ z =>
  exec (ucTypedPushSystem (syncSigProtocol S n sender rounds) A C Z κ) z (fuel κ z)

/-- Typed-push run of an ideal protocol `φ` against the capped composed simulator and `Z` at step
budget `fuel`, with timeouts decided as `false`. -/
@[expose] def syncSigPushIdeal {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ)
    (φ : UC.Protocol n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)))
    {Q R : Type} (A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) Q R) (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) Q R)
    (B : ℕ → ℕ) (fuel : ℕ → List Bool → ℕ) : Computational.Run := fun κ z =>
  exec (ucTypedPushSystem φ (compSim (syncSigCapSim S n sender rounds B) A) C Z κ) z (fuel κ z)

/-- `syncSigPushReal` has the pull-model output law within `SyncSigPushBudget`. -/
theorem eval_syncSigPushReal {κ : ℕ} {z : List Bool} (h : SyncSigPushBudget A C Z B fuel κ z) :
    (syncSigPushReal S sender rounds A C Z fuel κ z).eval =
      (UC.exec (syncSigProtocol S n sender rounds) A C Z κ z).eval :=
  eval_exec_of_eval_run (eval_run_typedPush_syncSigProtocol S sender rounds h)

/-- `syncSigPushIdeal` has the pull-model output law of the uncapped simulator within
`SyncSigPushBudget`. -/
theorem eval_syncSigPushIdeal
    (φ : UC.Protocol n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool))) {κ : ℕ} {z : List Bool}
    (h : SyncSigPushBudget A C Z B fuel κ z) :
    (syncSigPushIdeal S sender rounds φ A C Z B fuel κ z).eval =
      (UC.exec φ (compSim (syncSigSim S n sender rounds) A) C Z κ z).eval :=
  eval_exec_of_eval_run (eval_run_typedPush_syncSigCapSim S sender rounds φ h)

/-- Both typed-push runs have timeout probability exactly `0` within `SyncSigPushBudget`. -/
theorem eval_run_typedPush_syncSig_none_eq_zero
    (φ : UC.Protocol n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool))) {κ : ℕ} {z : List Bool}
    (h : SyncSigPushBudget A C Z B fuel κ z) :
    (run (ucTypedPushSystem (syncSigProtocol S n sender rounds) A C Z κ) z
        (fuel κ z)).eval none = 0 ∧
      (run (ucTypedPushSystem φ (compSim (syncSigCapSim S n sender rounds B) A) C Z κ) z
        (fuel κ z)).eval none = 0 := by
  rw [eval_run_typedPush_syncSigProtocol S sender rounds h,
    eval_run_typedPush_syncSigCapSim S sender rounds φ h, PMF.map_apply, PMF.map_apply]
  simp

/-! ### 3. Concrete security -/

/-- On `IsExactSyncSigRegime`, the real and ideal typed-push runs have equal output laws, with no
assumption on `S`. -/
theorem eval_syncSigPush_of_exact (hex : IsExactSyncSigRegime rounds sender C) {κ : ℕ}
    {z : List Bool} (h : SyncSigPushBudget A C Z B fuel κ z) :
    (syncSigPushReal S sender rounds A C Z fuel κ z).eval =
      (syncSigPushIdeal S sender rounds (fSyncSigWord n sender rounds).toProtocol
        A C Z B fuel κ z).eval := by
  rw [eval_syncSigPushReal S sender rounds h, eval_syncSigPushIdeal S sender rounds _ h]
  exact eval_exec_syncSigProtocol_of_exact S sender rounds A Z hex κ z

/-- Concrete security of the typed-push runs for every corruption set and round count: the sampled
distinguishing advantage against `fSyncSigWord` is at most `n - C.card` times the EUF-CMA success of
the explicit forger `syncSigForger`. -/
theorem advantage_syncSigPush_le_eufCma (draw : Computational.Sampler) (κ : ℕ)
    (h : ∀ z, SyncSigPushBudget A C Z B fuel κ z) :
    Game.advantage
        (Computational.sampled (syncSigPushReal S sender rounds A C Z fuel) draw κ)
        (Computational.sampled (syncSigPushIdeal S sender rounds
          (fSyncSigWord n sender rounds).toProtocol A C Z B fuel) draw κ) ≤
      ((n - C.card : ℕ) : ℝ≥0) * Game.succProbability
        (S.eufCmaGame (syncSigForger S n sender rounds C (absorbAdversary C A Z) draw) κ).eval := by
  simp only [Computational.sampled, eval_syncSigPushReal S sender rounds (h _),
    eval_syncSigPushIdeal S sender rounds _ (h _)]
  exact advantage_syncSigProtocol_le_eufCma S sender rounds A C Z draw κ

/-- `fsyncSig` counterpart of `advantage_syncSigPush_le_eufCma`. -/
theorem advantage_syncSigPush_fsyncSig_le_eufCma (draw : Computational.Sampler) (κ : ℕ)
    (h : ∀ z, SyncSigPushBudget A C Z B fuel κ z) :
    Game.advantage
        (Computational.sampled (syncSigPushReal S sender rounds A C Z fuel) draw κ)
        (Computational.sampled (syncSigPushIdeal S sender rounds
          (fsyncSig n sender rounds (List Bool)).toProtocol A C Z B fuel) draw κ) ≤
      ((n - C.card : ℕ) : ℝ≥0) * Game.succProbability
        (S.eufCmaGame (syncSigForger S n sender rounds C (absorbAdversary C A Z) draw) κ).eval := by
  simp only [Computational.sampled, eval_syncSigPushReal S sender rounds (h _),
    eval_syncSigPushIdeal S sender rounds _ (h _)]
  exact advantage_syncSigProtocol_fsyncSig_le_eufCma S sender rounds A C Z draw κ

/-- Conditional resource form of `advantage_syncSigPush_le_eufCma`: concrete EUF-CMA security on
`WithinF` lifts to typed-push indistinguishability on `WithinUC`, with error `0` on
`IsExactSyncSigRegime`. The caller supplies the admissibility `hMap` of the reduction. Since
`verify` is deterministic, a bound `εF < 1` requires `WithinF` to restrict forgers
computationally. -/
theorem syncSigPush_indistinguishableWithin_of_reduction_within {UCRes FRes : Type*}
    (draw : Computational.Sampler)
    {WithinUC : ℕ → UCRes → Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      Q R → Prop}
    {WithinF : ℕ → FRes → Forger → Prop} {εF : ℕ → FRes → ℝ≥0} (mapRes : ℕ → UCRes → FRes)
    (hEUF : Game.SuccWithin (fun f κ => (S.eufCmaGame f κ).eval) WithinF εF)
    (hMap : ∀ κ r Z, WithinUC κ r Z → ¬ IsExactSyncSigRegime rounds sender C →
      WithinF κ (mapRes κ r) (syncSigForger S n sender rounds C (absorbAdversary C A Z) draw))
    (hBudget : ∀ κ r Z, WithinUC κ r Z → ∀ z, SyncSigPushBudget A C Z B fuel κ z) :
    Game.IndistinguishableWithin
      (fun Z κ => Computational.sampled (syncSigPushReal S sender rounds A C Z fuel) draw κ)
      (fun Z κ => Computational.sampled (syncSigPushIdeal S sender rounds
        (fSyncSigWord n sender rounds).toProtocol A C Z B fuel) draw κ)
      WithinUC
      (fun κ r =>
        if IsExactSyncSigRegime rounds sender C then 0
        else ((n - C.card : ℕ) : ℝ≥0) * εF κ (mapRes κ r)) := fun κ r Z hW => by
  simp only [Computational.sampled, eval_syncSigPushReal S sender rounds (hBudget κ r Z hW _),
    eval_syncSigPushIdeal S sender rounds _ (hBudget κ r Z hW _)]
  exact syncSig_indistinguishableWithin_of_eufCma_of_reduction_within S sender rounds A C draw
    mapRes hEUF hMap κ r Z hW

/-! ### 4. EUF-CMA closeness and strict-PPT output laws -/

/-- Under `S.EUFCMA`, the typed-push runs of `syncSigProtocol` are computationally close to those of
both `fSyncSigWord` and `fsyncSig`, for every `syncSigExecCutSource`-eligible adversary and admitted
test that also satisfies `SyncSigPushBudget` everywhere. The query budgets are separate hypotheses;
strict PPT alone does not supply them, and the simulator depends on the cap `B`. -/
theorem syncSigPush_close_of_eufCma [NeZero n] (hS : S.EUFCMA) (control : WordPort Q R)
    (hA : (syncSigExecCutSource n control).Eligible control A)
    (hZ : (syncSigExecCutSource n control).Tests (syncSigPartyPort n) control A C Z)
    (h : ∀ κ z, SyncSigPushBudget A C Z B fuel κ z) :
    Computational.Close (syncSigPushReal S sender rounds A C Z fuel)
        (syncSigPushIdeal S sender rounds (fSyncSigWord n sender rounds).toProtocol
          A C Z B fuel) ∧
      Computational.Close (syncSigPushReal S sender rounds A C Z fuel)
        (syncSigPushIdeal S sender rounds (fsyncSig n sender rounds (List Bool)).toProtocol
          A C Z B fuel) := by
  have hR := Computational.Close.of_eval_eq fun κ z =>
    eval_syncSigPushReal S sender rounds (h κ z)
  have hI (φ) := Computational.Close.of_eval_eq fun κ z =>
    (eval_syncSigPushIdeal S sender rounds φ (h κ z)).symm
  exact ⟨hR.trans (((syncSig_execCut_admissible_witness S hS n sender rounds control hA).close
      C Z hZ).trans (hI _)),
    hR.trans (((syncSig_execCut_fsyncSig_admissible_witness S hS n sender rounds control hA).close
      C Z hZ).trans (hI _))⟩

/-- Uniform strict-PPT output laws: the real run and both ideal runs have output laws realized by
strict-PPT machines in `(1^κ, z)`, without `S.EUFCMA`. This concerns output laws only and gives no
running-time certificate for the scheduler or for `syncSigCapSim`. -/
theorem isPPT_syncSigPush [NeZero n] (control : WordPort Q R)
    (hA : A.IsPPT (syncSigRealNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (syncSigRealNetPort n) control A)
    (hZ : (syncSigExecCutSource n control).Tests (syncSigPartyPort n) control A C Z)
    (h : ∀ κ z, SyncSigPushBudget A C Z B fuel κ z) :
    IsPPT encBool (syncSigPushReal S sender rounds A C Z fuel) ∧
      IsPPT encBool (syncSigPushIdeal S sender rounds (fSyncSigWord n sender rounds).toProtocol
        A C Z B fuel) ∧
      IsPPT encBool (syncSigPushIdeal S sender rounds
        (fsyncSig n sender rounds (List Bool)).toProtocol A C Z B fuel) :=
  ⟨(isPPT_real_exec_syncSig_execCut S n sender rounds control hA hA_cost C hZ).congr
      fun κ z => (eval_syncSigPushReal S sender rounds (h κ z)).symm,
    (isPPT_ideal_exec_syncSig_execCut S n sender rounds control hA hA_cost C hZ).congr
      fun κ z => (eval_syncSigPushIdeal S sender rounds _ (h κ z)).symm,
    (isPPT_ideal_exec_fsyncSig_execCut S n sender rounds control hA hA_cost C hZ).congr
      fun κ z => (eval_syncSigPushIdeal S sender rounds _ (h κ z)).symm⟩

end Realize

/-! ### 5. Fuel-timeout sharpness -/

section Sharp

variable {n : ℕ} {In Out NetQ NetR : Type}

/-- The environment that makes the single adversary-port query `q` and then outputs `true`. -/
@[expose] def pushProbeEnv {n : ℕ} {In Out AdvQ AdvR : Type} (q : AdvQ) :
    UC.Environment n In Out AdvQ AdvR :=
  fun _ _ => (fun _ => true) <$> queryAdv q

private theorem exists_netReply_of_mem_support (π : UC.Protocol n In Out NetQ NetR) (κ : ℕ)
    (C : Finset (Fin n)) (rq : UC.RoutedNetQ n In NetQ) (sP : (π κ C).State)
    {y : PushOutcome (ucProtoSig n In Out NetQ NetR) × (π κ C).State}
    (hy : y ∈ ((ucProtoComp π κ C).handle ⟨.netQuery, rq⟩ sP).eval.support) :
    ∃ r s, y = (.emit .netReply r, s) := by
  have hy' : y ∈ (((fun x : UC.RoutedNetR Out NetR × (π κ C).State =>
      ((.emit .netReply x.1, x.2) : PushOutcome (ucProtoSig n In Out NetQ NetR) ×
        (π κ C).State)) <$>
      Machine.closeProgram (((UC.corruptRouter C (π κ C)).handle (.inr rq)).run sP)) :
        ProbComp _).eval.support := by
    rw [← bind_pure_comp]
    exact hy
  rw [ProbComp.eval_map] at hy'
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy'
  exact ⟨_, _, rfl⟩

/-- Against the dummy adversary, `pushProbeEnv q` always times out at `4` scheduler steps, one below
`ucPullBridgeFuel 1 1 = 5`, for every protocol. -/
theorem eval_run_typedPush_pushProbeEnv_four (π : UC.Protocol n In Out NetQ NetR)
    (C : Finset (Fin n)) (q : UC.RoutedNetQ n In NetQ) (κ : ℕ) (z : List Bool) :
    (run (ucTypedPushSystem π (dummyAdversary n _ _) C (pushProbeEnv q) κ) z 4).eval =
      PMF.pure none := by
  let Sys := ucTypedPushSystem π (dummyAdversary n _ (UC.RoutedNetR Out NetR)) C (pushProbeEnv q) κ
  have hrun (sP : (π κ C).State) :
      ((runFrom Sys 4 (SchedulerState.initial z)
        (SystemState.mk none fun i => PushRole.casesOn i (UCAdvState.idle PUnit.unit) sP)).eval).map
          (fun x => x.1.output) = PMF.pure none := by
    rw [runFrom_succ_env_of_pure Sys 3 rfl rfl rfl,
      runFrom_succ_node_of_pure Sys 2 (i := .adv) rfl rfl (Finset.notMem_empty _) rfl,
      runFrom_succ_node Sys 1 (i := .proto) rfl rfl (Finset.notMem_empty _), ProbComp.eval_bind,
      PMF.map_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun y hy => ?_
    obtain ⟨r, s', rfl⟩ := exists_netReply_of_mem_support π κ C q sP hy
    rw [runFrom_succ_node_of_pure Sys 0 (i := .adv) rfl rfl (Finset.notMem_empty _) rfl,
      runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
    rfl
  rw [eval_run, eval_init_ucTypedPushSystem]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun st hst => ?_
  supp_cases hst with ⟨sA, -, sP, -, rfl⟩
  exact hrun sP

/-- Every pull-model execution of `pushProbeEnv q` outputs `true`. -/
theorem eval_exec_pushProbeEnv {AdvQ AdvR : Type} (π : UC.Protocol n In Out NetQ NetR)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : Finset (Fin n)) (q : AdvQ)
    (κ : ℕ) (z : List Bool) :
    (UC.exec π A C (pushProbeEnv q) κ z).eval = PMF.pure true := by
  rw [UC.exec, Machine.eval_run_eq_bind_closeEval]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ => ?_
  rw [pushProbeEnv, Machine.runFrom_map, Machine.closeEval_map, PMF.map_comp]
  exact PMF.map_const _ _

/-- Against the dummy adversary, `pushProbeEnv q` completes with output `true` from `5` scheduler
steps on. -/
theorem eval_run_typedPush_pushProbeEnv_five (π : UC.Protocol n In Out NetQ NetR)
    (C : Finset (Fin n)) (q : UC.RoutedNetQ n In NetQ) (κ : ℕ) (z : List Bool) {fuel : ℕ}
    (hf : 5 ≤ fuel) :
    (run (ucTypedPushSystem π (dummyAdversary n _ _) C (pushProbeEnv q) κ) z fuel).eval =
      PMF.pure (some true) := by
  rw [eval_run_ucTypedPushSystem π (dummyAdversary n _ _) C (pushProbeEnv q) κ z (bZ := 1) (tA := 1)
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
    (Machine.isExtQueryBounded_id _) hf, eval_exec_pushProbeEnv, PMF.pure_map]

/-- The step budget `ucPullBridgeFuel 1 1 = 5` is sharp for `syncSigProtocol`: against every
pull-model ideal execution, `pushProbeEnv q` has advantage `1` at `4` steps and `0` at `5`. The gap
at `4` steps is caused by the scheduler timeout alone, not by a protocol attack. -/
theorem advantage_syncSigPush_pushProbeEnv {m : ℕ} (S : WordSignatureScheme) (sender : Fin m)
    (rounds : ℕ) {NetQ₂ NetR₂ : Type}
    (φ : UC.Protocol m (SyncSigIn m (List Bool)) (SyncSigOut m (List Bool)) NetQ₂ NetR₂)
    (Sim : ExecAdversary m (SyncSigIn m (List Bool)) (SyncSigOut m (List Bool)) NetQ₂ NetR₂
      (SyncSigRealQ m) (SyncSigRealR m))
    (C : Finset (Fin m)) (q : SyncSigRealQ m) (κ : ℕ) (z : List Bool) :
    Game.advantage
        (ucTypedPushGame (syncSigProtocol S m sender rounds) (dummyAdversary m _ _)
          (fun _ _ => 4) ⟨C, pushProbeEnv q, z⟩ κ)
        (ucGame φ Sim ⟨C, pushProbeEnv q, z⟩ κ) = 1 ∧
      Game.advantage
        (ucTypedPushGame (syncSigProtocol S m sender rounds) (dummyAdversary m _ _)
          (fun _ _ => 5) ⟨C, pushProbeEnv q, z⟩ κ)
        (ucGame φ Sim ⟨C, pushProbeEnv q, z⟩ κ) = 0 := by
  simp only [ucTypedPushGame, typedPushGame, exec, ProbComp.eval_map, ucGame,
    eval_exec_pushProbeEnv, eval_run_typedPush_pushProbeEnv_four,
    eval_run_typedPush_pushProbeEnv_five _ _ _ _ _ le_rfl, PMF.pure_map, Option.getD_none,
    Option.getD_some, Game.advantage_self, and_true]
  exact Game.advantage_pure_of_ne (by decide)

/-- One scheduler step below `ucPullBridgeFuel 1 1`, no error `ε < 1` is achievable on any class
admitting `pushProbeEnv q`, for any ideal protocol and simulator. -/
theorem not_syncSigPush_indistinguishableWithin_four {m : ℕ} (S : WordSignatureScheme)
    (sender : Fin m) (rounds : ℕ) {NetQ₂ NetR₂ : Type} {Resource : Type*}
    (φ : UC.Protocol m (SyncSigIn m (List Bool)) (SyncSigOut m (List Bool)) NetQ₂ NetR₂)
    (Sim : ExecAdversary m (SyncSigIn m (List Bool)) (SyncSigOut m (List Bool)) NetQ₂ NetR₂
      (SyncSigRealQ m) (SyncSigRealR m))
    {Within : ℕ → Resource → UCTest m (SyncSigIn m (List Bool)) (SyncSigOut m (List Bool))
      (SyncSigRealQ m) (SyncSigRealR m) → Prop} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} {C : Finset (Fin m)} {q : SyncSigRealQ m} {z : List Bool}
    (hW : Within κ r ⟨C, pushProbeEnv q, z⟩) (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (syncSigProtocol S m sender rounds) (dummyAdversary m _ _) fun _ _ => 4)
        (ucGame φ Sim) Within ε := fun h =>
  (((advantage_syncSigPush_pushProbeEnv S sender rounds φ Sim C q κ z).1.symm.le.trans
    (h κ r _ hW)).trans_lt hε).false

end Sharp

/-! ### 6. Closed instances -/

private example (S : WordSignatureScheme) (κ : ℕ) (z : List Bool) :
    let Z : Environment 2 (SyncSigIn 2 (List Bool)) (SyncSigOut 2 (List Bool))
      (SyncSigRealQ 2) (SyncSigRealR 2) := pushProbeEnv (.inr (.inr (.inr .advanceRound)))
    (syncSigPushReal S 0 1 (dummyAdversary 2 _ _) {0} Z (fun _ _ => 11) κ z).eval =
        PMF.pure true ∧
      (syncSigPushIdeal S 0 1 (fSyncSigWord 2 0 1).toProtocol (dummyAdversary 2 _ _) {0} Z
        (fun _ => 1) (fun _ _ => 11) κ z).eval = PMF.pure true := by
  intro Z
  have h : SyncSigPushBudget (dummyAdversary 2 _ _) {0} Z (fun _ => 1) (fun _ _ => 11) κ z :=
    ⟨1, 1, (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _),
      Machine.isExtQueryBounded_id _, le_rfl, le_rfl⟩
  exact ⟨(eval_syncSigPushReal S 0 1 h).trans (eval_exec_pushProbeEnv ..),
    (eval_syncSigPushIdeal S 0 1 _ h).trans (eval_exec_pushProbeEnv ..)⟩

private example (S : WordSignatureScheme)
    (Sim : ExecAdversary 2 (SyncSigIn 2 (List Bool)) (SyncSigOut 2 (List Bool))
      (SyncSigBackQ 2 (List Bool)) (SyncSigBackR 2 (List Bool))
      (SyncSigRealQ 2) (SyncSigRealR 2)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (syncSigProtocol S 2 0 1) (dummyAdversary 2 _ _) fun _ _ => 4)
        (ucGame (fSyncSigWord 2 0 1).toProtocol Sim) ucWithinCalls (fun _ _ => (1 : ℝ≥0) / 2) :=
  not_syncSigPush_indistinguishableWithin_four S 0 1 _ Sim (κ := 0) (r := 1) (C := {0})
    (q := .inr (.inr (.inr .advanceRound))) (z := [])
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _))
    (by norm_num)

end TypedPush

end Cslib.Crypto.Protocols.UC
