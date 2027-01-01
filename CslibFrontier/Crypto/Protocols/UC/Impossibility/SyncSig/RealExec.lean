/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncSig.Defs
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Exact Real-World Execution Laws for Plain-Model `fsyncSig` Impossibility

This module proves that passive honest execution (`honestSyncSigEnv` at `C = empty`), active
peer impersonation (`forgeSyncSigEnv` at any `C` with `recv notin C`), and active MITM message
substitution (`mitmSyncSigEnv` at any `C` with `recv notin C`) all induce the exact same output
distribution `PlainSyncSigProtocol.acceptGame` against `P.toProtocol` and `dummyAdversary`.

## Main results

* `Cslib.Crypto.Protocols.UC.SyncSig.eval_exec_real_honestSyncSigEnv`: exact real-world law for
  passive honest relaying at `C = empty`.
* `Cslib.Crypto.Protocols.UC.SyncSig.eval_exec_real_forgeSyncSigEnv`: exact real-world law for
  active peer impersonation at any `C` with `recv notin C`.
* `Cslib.Crypto.Protocols.UC.SyncSig.eval_exec_real_mitmSyncSigEnv`: exact real-world law for
  active MITM message substitution at any `C` with `recv notin C`.
-/

namespace Cslib.Crypto.Protocols.UC.SyncSig

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Vector masking and independent product-init lemmas -/

private def maskRecv {n : ℕ} {S : Type} (recv : Fin n) (st : Vector S n) :
    Vector (Option S) n :=
  Vector.ofFn fun i => if i = recv then none else some st[i]

private theorem getElem_maskRecv_ne {n : ℕ} {S : Type} {recv i : Fin n} (hi : i ≠ recv)
    (st : Vector S n) : (maskRecv recv st)[i] = some st[i] := by
  simp [maskRecv, hi]

private theorem set_maskRecv_ne {n : ℕ} {S : Type} {recv i : Fin n} (hi : i ≠ recv)
    (st : Vector S n) (s' : S) :
    (maskRecv recv st).set i (some s') = maskRecv recv (st.set i s') := by
  refine Vector.ext fun j hj => ?_
  by_cases hji : i.val = j
  · have hjeq : (⟨j, hj⟩ : Fin n) = i := Fin.ext hji.symm
    subst hji
    simp [maskRecv, hi]
  · simp [maskRecv, Vector.getElem_set_ne _ _ hji]

private theorem maskRecv_set_self {n : ℕ} {S : Type} (recv : Fin n) (st : Vector S n) (s' : S) :
    maskRecv recv (st.set recv s') = maskRecv recv st := by
  refine Vector.ext fun j hj => ?_
  by_cases hjr : (⟨j, hj⟩ : Fin n) = recv
  · simp [maskRecv, hjr]
  · have hne : recv.val ≠ j := fun h => hjr (Fin.ext h.symm)
    simp [maskRecv, hjr, Vector.getElem_set_ne _ _ hne]

private theorem set_set_self {n : ℕ} {S : Type} (st : Vector S n) (i : Fin n) (a b : S) :
    (st.set i a).set i b = st.set i b := by
  refine Vector.ext fun j hj => ?_
  by_cases hji : i.val = j
  · subst hji
    simp
  · simp [Vector.getElem_set_ne _ _ hji]

private theorem set_self_getElem {n : ℕ} {S : Type} (st : Vector S n) (i : Fin n) :
    st.set i st[i] = st := by
  refine Vector.ext fun j hj => ?_
  by_cases hji : i.val = j
  · subst hji
    simp
  · simp

private theorem getElem_set_self_fin {n : ℕ} {S : Type} (st : Vector S n) (i : Fin n) (x : S) :
    (st.set i x)[i] = x :=
  Vector.getElem_set_self i.isLt

private theorem eval_bind_pi_shadow {m : ℕ} {S : Type} (f : Fin m → ProbComp S) (j : Fin m) :
    (ProbComp.eval (OracleComp.pi f)).bind (fun real =>
      (ProbComp.eval (OracleComp.pi fun i => if i = j then pure none else some <$> f i)).map
        fun shadow i => (shadow i).getD (real i)) =
      ProbComp.eval (OracleComp.pi f) := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [OracleComp.pi_succ, ↓reduceIte, Fin.succ_ne_zero,
        ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind, PMF.bind_map]
      have htail : ProbComp.eval (OracleComp.pi fun i : Fin m => some <$> f i.succ) =
          (ProbComp.eval (OracleComp.pi fun i : Fin m => f i.succ)).map fun s i => some (s i) :=
        ProbComp.eval_pi_map (fun i => f i.succ) (fun _ => some)
      refine congrArg (PMF.bind _) (funext fun a => ?_)
      simp only [htail, PMF.map_comp, Function.comp_def]
      have heq (r : Fin m → S) :
          (fun s : Fin m → S => fun i : Fin (m + 1) =>
            (Fin.cons (α := fun _ => Option S) none (fun k => some (s k)) i).getD
              (Fin.cons (α := fun _ => S) a r i)) = Fin.cons (α := fun _ => S) a :=
        funext fun s => funext (Fin.cases rfl fun _ => rfl)
      simp_rw [heq]
      exact PMF.bind_const _ _
    · have hne0 : (0 : Fin (m + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      have hsucc : (fun i : Fin m =>
          if i.succ = j'.succ then (pure none : ProbComp (Option S)) else some <$> f i.succ) =
          fun i : Fin m => if i = j' then pure none else some <$> f i.succ :=
        funext fun i => by simp only [Fin.succ_inj]
      simp only [OracleComp.pi_succ, hne0, ↓reduceIte, hsucc,
        ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
        PMF.map_comp, Function.comp_def]
      have hcons (a b : S) (r : Fin m → S) (sh : Fin m → Option S) :
          (fun i : Fin (m + 1) =>
            (Fin.cons (α := fun _ => Option S) (some b) sh i).getD
              (Fin.cons (α := fun _ => S) a r i)) =
          Fin.cons (α := fun _ => S) b fun i => (sh i).getD (r i) :=
        funext (Fin.cases rfl fun _ => rfl)
      refine (congrArg (PMF.bind _) (funext fun a =>
        congrArg (PMF.bind _) (funext fun r =>
          congrArg (PMF.bind _) (funext fun b =>
            congrArg (fun g => PMF.map g _) (funext fun sh => hcons a b r sh))))).trans ?_
      rw [PMF.bind_const, PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun b => ?_)
      conv_rhs => rw [← ih (fun i => f i.succ) j']
      rw [PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      rw [PMF.map_comp]
      rfl

/-! ### Step-level `corruptRouter` laws -/

private def plainSyncSigSt {n : ℕ} {M S Msg : Type} (P : PlainSyncSigProtocol n M S Msg)
    (κ : ℕ) (C : Finset (Fin n)) (st : Vector S n) :
    (corruptRouter C (P.toProtocol κ C)).State :=
  st

private theorem runFrom_plain_inl {n : ℕ} {M S Msg α : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (C : Finset (Fin n))
    {i : Fin n} (hi : i ∉ C) (x : SyncSigIn n M)
    (k : Option (SyncSigOut n M) → ProbOracleComp
      (execSpec n (SyncSigIn n M) (SyncSigOut n M)
        (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
        (RoutedNetR (SyncSigOut n M) (Option Msg))) α)
    (st : Vector S n) :
    Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
        (queryParty i x >>= k) (plainSyncSigSt P κ C st)) =
      (P.onInput κ i x st[i]).eval.bind fun p =>
        Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
          (k p.1) (plainSyncSigSt P κ C (st.set i p.2))) := by
  rw [queryParty, Machine.closeEval_runFrom_query_bind, corruptRouter_handle_inl_of_notMem C _ hi]
  have hstep : Machine.closeEval
      (((P.toProtocol κ C).handle (Sum.inl (i, x))).run (plainSyncSigSt P κ C st)) =
      (P.onInput κ i x st[i]).eval.bind fun p =>
        PMF.pure (p.1, plainSyncSigSt P κ C (st.set i p.2)) := by
    simp only [PlainSyncSigProtocol.toProtocol, plainSyncSigSt, StateT.run,
      Machine.closeEval_sample, ProbComp.eval_bind, ProbComp.eval_pure]
    rfl
  exact (congrArg (fun μ => PMF.bind μ _) hstep).trans <|
    (PMF.bind_bind (P.onInput κ i x st[i]).eval _ _).trans <|
      congrArg (PMF.bind _) (funext fun p =>
        PMF.pure_bind (p.1, plainSyncSigSt P κ C (st.set i p.2)) _)

private theorem runFrom_plain_inr {n : ℕ} {M S Msg α : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (C : Finset (Fin n))
    (nq : PlainSyncSigNetQ n Msg)
    (k : RoutedNetR (SyncSigOut n M) (Option Msg) → ProbOracleComp
      (execSpec n (SyncSigIn n M) (SyncSigOut n M)
        (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
        (RoutedNetR (SyncSigOut n M) (Option Msg))) α)
    (st : Vector S n) :
    Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
        (queryAdv (.inr nq) >>= k) (plainSyncSigSt P κ C st)) =
      match nq with
      | .step src dst =>
        (P.send κ src dst st[src]).eval.bind fun p =>
          Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
            (k (.inr p.1)) (plainSyncSigSt P κ C (st.set src p.2)))
      | .deliver src dst m =>
        (P.recv κ dst src m st[dst]).eval.bind fun s' =>
          Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
            (k (.inr none)) (plainSyncSigSt P κ C (st.set dst s'))) := by
  rw [queryAdv, Machine.closeEval_runFrom_query_bind]
  have hstep : Machine.closeEval
      (((corruptRouter C (P.toProtocol κ C)).handle (Sum.inr (Sum.inr nq))).run
        (plainSyncSigSt P κ C st)) =
      match nq with
      | .step src dst =>
        (P.send κ src dst st[src]).eval.bind fun p =>
          PMF.pure (Sum.inr p.1, plainSyncSigSt P κ C (st.set src p.2))
      | .deliver src dst m =>
        (P.recv κ dst src m st[dst]).eval.bind fun s' =>
          PMF.pure (Sum.inr none, plainSyncSigSt P κ C (st.set dst s')) := by
    refine (closeEval_corruptRouter_inr_inr C (P.toProtocol κ C) nq st).trans ?_
    cases nq <;>
      simp only [PlainSyncSigProtocol.toProtocol, StateT.run, Machine.closeEval_sample,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    all_goals rfl
  refine (congrArg (fun μ => PMF.bind μ _) hstep).trans ?_
  cases nq <;> simp only [PMF.bind_bind, PMF.pure_bind]

private theorem runFrom_runHonestSched {n : ℕ} {M S Msg α : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (sched : List (SyncSigSchedStep n M))
    (k : Unit → ProbOracleComp
      (execSpec n (SyncSigIn n M) (SyncSigOut n M)
        (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
        (RoutedNetR (SyncSigOut n M) (Option Msg))) α)
    (st : Vector S n) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        (runHonestSched n M Msg sched >>= k) (plainSyncSigSt P κ ∅ st)) =
      (runDirectSched P κ sched st).eval.bind fun st' =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (k ()) (plainSyncSigSt P κ ∅ st')) := by
  induction sched generalizing st with
  | nil =>
    simp only [runHonestSched, runDirectSched, pure_bind, ProbComp.eval_pure, PMF.pure_bind]
  | cons step rest ih =>
    cases step with
    | partyInput i x =>
      simp only [runHonestSched, runDirectSched, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      rw [runFrom_plain_inl P κ ∅ (Finset.notMem_empty i)]
      exact congrArg (PMF.bind _) (funext fun ⟨_, s'⟩ => ih (st.set i s'))
    | relay src dst =>
      simp only [runHonestSched, runDirectSched, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      rw [runFrom_plain_inr]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s'⟩ => ?_)
      cases m? with
      | none => exact ih (st.set src s')
      | some m =>
        dsimp only
        rw [bind_assoc, runFrom_plain_inr]
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun sDst' => ih ((st.set src s').set dst sDst'))

private theorem runFrom_runForgeSched_deliver {n : ℕ} {M S Msg α : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (C : Finset (Fin n))
    (recv src dst : Fin n) (m : Msg) (rest : List (SyncSigSchedStep n M))
    (k : Vector (Option S) n → ProbOracleComp
      (execSpec n (SyncSigIn n M) (SyncSigOut n M)
        (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
        (RoutedNetR (SyncSigOut n M) (Option Msg))) α)
    (realSt st : Vector S n) (hrecv : realSt[recv] = st[recv])
    (ih : ∀ realSt' st', realSt'[recv] = st'[recv] →
      Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
          (runForgeSched P κ recv rest (maskRecv recv st') >>= k)
          (plainSyncSigSt P κ C realSt')) =
        (runDirectSched P κ rest st').eval.bind fun st'' =>
          Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
            (k (maskRecv recv st'')) (plainSyncSigSt P κ C (realSt'.set recv st''[recv])))) :
    Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
        ((if dst = recv then do
            let _ ← queryAdv (.inr (.deliver src recv m))
            runForgeSched P κ recv rest (maskRecv recv st)
          else
            match (maskRecv recv st)[dst] with
            | some sDst => do
              let sDst' ← ProbOracleComp.sample (P.recv κ dst src m sDst)
              runForgeSched P κ recv rest ((maskRecv recv st).set dst (some sDst'))
            | none => runForgeSched P κ recv rest (maskRecv recv st)) >>= k)
        (plainSyncSigSt P κ C realSt)) =
      (P.recv κ dst src m st[dst]).eval.bind fun sDst' =>
        (runDirectSched P κ rest (st.set dst sDst')).eval.bind fun st' =>
          Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
            (k (maskRecv recv st')) (plainSyncSigSt P κ C (realSt.set recv st'[recv]))) := by
  by_cases hdst : dst = recv
  · subst hdst
    simp only [↓reduceIte, bind_assoc]
    rw [runFrom_plain_inr]
    dsimp only
    rw [hrecv]
    refine congrArg (PMF.bind _) (funext fun sDst' => ?_)
    rw [← maskRecv_set_self dst st sDst']
    simpa only [set_set_self] using ih (realSt.set dst sDst') (st.set dst sDst') (by simp)
  · simp only [hdst, ↓reduceIte, getElem_maskRecv_ne hdst, bind_assoc]
    rw [Machine.closeEval_runFrom_sample_bind]
    refine congrArg (PMF.bind _) (funext fun sDst' => ?_)
    rw [set_maskRecv_ne hdst]
    have hdst_get : (st.set dst sDst')[recv] = st[recv] :=
      Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne hdst)
    exact ih realSt (st.set dst sDst') (hrecv.trans hdst_get.symm)

private theorem runFrom_runForgeSched_relay {n : ℕ} {M S Msg α : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (C : Finset (Fin n))
    (recv src dst : Fin n) (rest : List (SyncSigSchedStep n M))
    (k : Vector (Option S) n → ProbOracleComp
      (execSpec n (SyncSigIn n M) (SyncSigOut n M)
        (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
        (RoutedNetR (SyncSigOut n M) (Option Msg))) α)
    (realSt st : Vector S n) (hrecv : realSt[recv] = st[recv])
    (ih : ∀ realSt' st', realSt'[recv] = st'[recv] →
      Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
          (runForgeSched P κ recv rest (maskRecv recv st') >>= k)
          (plainSyncSigSt P κ C realSt')) =
        (runDirectSched P κ rest st').eval.bind fun st'' =>
          Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
            (k (maskRecv recv st'')) (plainSyncSigSt P κ C (realSt'.set recv st''[recv])))) :
    Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
        (runForgeSched P κ recv (.relay src dst :: rest) (maskRecv recv st) >>= k)
        (plainSyncSigSt P κ C realSt)) =
      (runDirectSched P κ (.relay src dst :: rest) st).eval.bind fun st' =>
        Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
          (k (maskRecv recv st')) (plainSyncSigSt P κ C (realSt.set recv st'[recv]))) := by
  dsimp only [runForgeSched, runDirectSched]
  simp only [ProbComp.eval_bind, PMF.bind_bind]
  by_cases hsrc : src = recv
  · subst hsrc
    simp only [↓reduceIte, bind_assoc]
    rw [runFrom_plain_inr]
    dsimp only
    rw [hrecv]
    refine congrArg (PMF.bind _) (funext fun ⟨m?, s'⟩ => ?_)
    rw [← maskRecv_set_self src st s']
    cases m? with
    | none => simpa only [set_set_self] using ih (realSt.set src s') (st.set src s') (by simp)
    | some m =>
      dsimp only
      simp only [ProbComp.eval_bind, PMF.bind_bind]
      exact (runFrom_runForgeSched_deliver P κ C src src dst m rest k
        (realSt.set src s') (st.set src s') (by simp) ih).trans (by simp only [set_set_self])
  · simp only [hsrc, ↓reduceIte, getElem_maskRecv_ne hsrc, bind_assoc]
    rw [Machine.closeEval_runFrom_sample_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨m?, s'⟩ => ?_)
    rw [set_maskRecv_ne hsrc]
    have hagree : realSt[recv] = (st.set src s')[recv] :=
      hrecv.trans (Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne hsrc)).symm
    cases m? with
    | none => exact ih realSt (st.set src s') hagree
    | some m =>
      simp only [ProbComp.eval_bind, PMF.bind_bind]
      exact runFrom_runForgeSched_deliver P κ C recv src dst m rest k realSt (st.set src s')
        hagree ih

private theorem runFrom_runForgeSched {n : ℕ} {M S Msg α : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (C : Finset (Fin n))
    {recv : Fin n} (hR : recv ∉ C) (sched : List (SyncSigSchedStep n M))
    (k : Vector (Option S) n → ProbOracleComp
      (execSpec n (SyncSigIn n M) (SyncSigOut n M)
        (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
        (RoutedNetR (SyncSigOut n M) (Option Msg))) α)
    (realSt st : Vector S n) (hrecv : realSt[recv] = st[recv]) :
    Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
        (runForgeSched P κ recv sched (maskRecv recv st) >>= k)
        (plainSyncSigSt P κ C realSt)) =
      (runDirectSched P κ sched st).eval.bind fun st' =>
        Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
          (k (maskRecv recv st')) (plainSyncSigSt P κ C (realSt.set recv st'[recv]))) := by
  induction sched generalizing realSt st with
  | nil =>
    simp only [runForgeSched, runDirectSched, pure_bind, ProbComp.eval_pure, PMF.pure_bind,
      hrecv.symm, set_self_getElem]
  | cons step rest ih =>
    cases step with
    | partyInput i x =>
      dsimp only [runForgeSched, runDirectSched]
      simp only [ProbComp.eval_bind, PMF.bind_bind]
      by_cases hi : i = recv
      · subst hi
        simp only [↓reduceIte, bind_assoc]
        rw [runFrom_plain_inl P κ C hR, hrecv]
        refine congrArg (PMF.bind _) (funext fun ⟨_, s'⟩ => ?_)
        rw [← maskRecv_set_self i st s']
        simpa only [set_set_self] using ih (realSt.set i s') (st.set i s') (by simp)
      · simp only [hi, ↓reduceIte, getElem_maskRecv_ne hi, bind_assoc]
        rw [Machine.closeEval_runFrom_sample_bind]
        refine congrArg (PMF.bind _) (funext fun ⟨_, s'⟩ => ?_)
        rw [set_maskRecv_ne hi]
        have hi_get : (st.set i s')[recv] = st[recv] :=
          Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne hi)
        exact ih realSt (st.set i s') (hrecv.trans hi_get.symm)
    | relay src dst =>
      exact runFrom_runForgeSched_relay P κ C recv src dst rest k realSt st hrecv ih

private theorem runFrom_activatePeersRound0_const {n : ℕ} {M S Msg α : Type} [DecidableEq M]
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (C : Finset (Fin n))
    (sender recv : Fin n) (m₀ : M) (ps : List (Fin n)) (hps : ∀ i ∈ ps, i ≠ recv)
    (k : Unit → ProbOracleComp
      (execSpec n (SyncSigIn n M) (SyncSigOut n M)
        (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
        (RoutedNetR (SyncSigOut n M) (Option Msg))) α)
    (μ : S → PMF α)
    (hk : ∀ st : Vector S n,
      (Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
        (k ()) (plainSyncSigSt P κ C st))).map Prod.fst = μ st[recv])
    (st : Vector S n) :
    (Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
        (activatePeersRound0 (Msg := Msg) sender m₀ ps >>= k)
        (plainSyncSigSt P κ C st))).map Prod.fst = μ st[recv] := by
  induction ps generalizing st with
  | nil => simpa [activatePeersRound0] using hk st
  | cons i rest ih =>
    have hi : i ≠ recv := hps i (List.mem_cons_self ..)
    have hrest : ∀ j ∈ rest, j ≠ recv := fun j hj => hps j (List.mem_cons_of_mem _ hj)
    dsimp only [activatePeersRound0]
    rw [bind_assoc]
    by_cases hiC : i ∈ C
    · rw [queryParty, Machine.closeEval_runFrom_query_bind,
        corruptRouter_handle_inl_of_mem C _ hiC, StateT.run_pure, Machine.closeEval_pure,
        PMF.pure_bind]
      exact ih hrest st
    · rw [runFrom_plain_inl P κ C hiC, PMF.map_bind]
      refine (congrArg (PMF.bind _) (funext fun ⟨_, s'⟩ => ?_)).trans (PMF.bind_const _ _)
      have hi_get : (st.set i s')[recv] = st[recv] :=
        Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne hi)
      exact (ih hrest (st.set i s')).trans (congrArg μ hi_get)

/-! ### Exact real-world execution laws -/

/-- Exact real-world execution law of `honestSyncSigEnv` against `P.toProtocol` and
`dummyAdversary` at `C = empty`. -/
public theorem eval_exec_real_honestSyncSigEnv {n : ℕ} {M S Msg : Type} [DecidableEq M]
    (P : PlainSyncSigProtocol n M S Msg) (recv : Fin n)
    (sched : ℕ → List (SyncSigSchedStep n M)) (m : ℕ → M) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary n _ _) ∅
        (honestSyncSigEnv n M Msg recv sched m) κ z).eval =
      P.acceptGame κ recv (sched κ) (m κ) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  rw [show (corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).init =
      ((fun f => plainSyncSigSt P κ ∅ (Vector.ofFn f)) <$> OracleComp.pi (P.init κ)) from rfl]
  simp only [PlainSyncSigProtocol.acceptGame, honestSyncSigEnv,
    ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun f => ?_)
  dsimp only [Function.comp_def]
  change (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom _
    (plainSyncSigSt P κ ∅ (Vector.ofFn f)))).map Prod.fst = _
  rw [runFrom_runHonestSched, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun st' => ?_)
  rw [runFrom_plain_inl P κ ∅ (Finset.notMem_empty recv)]
  simp only [PMF.map_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map,
    ProbComp.eval_pure]

private theorem eval_forge_body_eq {n : ℕ} {M S Msg : Type} [DecidableEq M]
    (P : PlainSyncSigProtocol n M S Msg) (C : Finset (Fin n))
    {recv : Fin n} (hR : recv ∉ C) (sched : ℕ → List (SyncSigSchedStep n M))
    (m : ℕ → M) (κ : ℕ) (realSt : Vector S n) :
    (Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
      (do
        let localSt ← ProbOracleComp.sample (initShadow P κ recv)
        let _ ← runForgeSched P κ recv (sched κ) localSt
        let out ← queryParty recv .readInbox
        pure (hasInboxMsg (m κ) out))
      (plainSyncSigSt P κ C realSt))).map Prod.fst =
    (ProbComp.eval (OracleComp.pi fun i =>
      if i = recv then pure none else some <$> P.init κ i)).bind fun shadow =>
        let merged : Vector S n := Vector.ofFn fun i => (shadow i).getD realSt[recv]
        (runDirectSched P κ (sched κ) merged).eval.bind fun st' =>
          (P.onInput κ recv .readInbox st'[recv]).eval.bind fun p =>
            PMF.pure (hasInboxMsg (m κ) p.1) := by
  rw [Machine.closeEval_runFrom_sample_bind, initShadow, ProbComp.eval_map, PMF.bind_map,
    PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun shadow hsh => ?_
  dsimp only [Function.comp_def]
  have hsh' := (ProbComp.mem_support_pi_iff _ shadow).mp hsh
  have h0 : shadow recv = none := by
    simpa [ProbComp.eval_pure, PMF.mem_support_pure_iff] using hsh' recv
  have hmask : Vector.ofFn shadow =
      maskRecv recv (Vector.ofFn fun i => (shadow i).getD realSt[recv]) := by
    refine Vector.ext fun j hj => ?_
    by_cases hjr : (⟨j, hj⟩ : Fin n) = recv
    · simp [maskRecv, hjr, h0]
    · have hi := hsh' ⟨j, hj⟩
      simp only [hjr, ↓reduceIte, ProbComp.eval_map, PMF.mem_support_map_iff] at hi
      obtain ⟨s, _, hs⟩ := hi
      simp [maskRecv, hjr, ← hs]
  have hagree : realSt[recv] = (Vector.ofFn fun i => (shadow i).getD realSt[recv])[recv] := by
    simp [h0]
  rw [hmask, runFrom_runForgeSched P κ C hR (sched κ) _ realSt _ hagree, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun st' => ?_)
  rw [runFrom_plain_inl P κ C hR, getElem_set_self_fin]
  simp only [PMF.map_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

/-- Exact real-world execution law of the active peer-impersonation environment `forgeSyncSigEnv`
against `P.toProtocol` and `dummyAdversary` at any corruption set `C` with `recv notin C` (in
particular `C = empty`): identical to `P.acceptGame`. -/
public theorem eval_exec_real_forgeSyncSigEnv {n : ℕ} {M S Msg : Type} [DecidableEq M]
    (P : PlainSyncSigProtocol n M S Msg) (C : Finset (Fin n))
    {recv : Fin n} (hR : recv ∉ C) (sched : ℕ → List (SyncSigSchedStep n M))
    (m : ℕ → M) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary n _ _) C
        (forgeSyncSigEnv P recv sched m) κ z).eval =
      P.acceptGame κ recv (sched κ) (m κ) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  rw [show (corruptRouter C (P.toProtocol κ C)).init =
      ((fun f => plainSyncSigSt P κ C (Vector.ofFn f)) <$> OracleComp.pi (P.init κ)) from rfl]
  simp only [PlainSyncSigProtocol.acceptGame, forgeSyncSigEnv,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map]
  have hrew : (ProbComp.eval (OracleComp.pi (P.init κ))).bind (fun real =>
      (Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
        (do
          let localSt ← ProbOracleComp.sample (initShadow P κ recv)
          let _ ← runForgeSched P κ recv (sched κ) localSt
          let out ← queryParty recv .readInbox
          pure (hasInboxMsg (m κ) out))
        (plainSyncSigSt P κ C (Vector.ofFn real)))).map Prod.fst) =
      ((ProbComp.eval (OracleComp.pi (P.init κ))).bind fun real =>
        (ProbComp.eval (OracleComp.pi fun i =>
          if i = recv then pure none else some <$> P.init κ i)).map
          fun shadow i => (shadow i).getD (real i)).bind fun f =>
            (runDirectSched P κ (sched κ) (Vector.ofFn f)).eval.bind fun st' =>
              (P.onInput κ recv .readInbox st'[recv]).eval.bind fun p =>
                PMF.pure (hasInboxMsg (m κ) p.1) := by
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun real => ?_)
    rw [eval_forge_body_eq P C hR sched m κ (Vector.ofFn real)]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun shadow hsh => ?_
    have hsh' := (ProbComp.mem_support_pi_iff _ shadow).mp hsh
    have hvec : (Vector.ofFn fun i => (shadow i).getD (Vector.ofFn real)[recv]) =
        Vector.ofFn fun i => (shadow i).getD (real i) := by
      refine Vector.ext fun j hj => ?_
      by_cases hjr : (⟨j, hj⟩ : Fin n) = recv
      · simp [hjr]
      · have hi := hsh' ⟨j, hj⟩
        simp only [hjr, ↓reduceIte, ProbComp.eval_map, PMF.mem_support_map_iff] at hi
        obtain ⟨s, _, hs⟩ := hi
        simp [← hs]
    rw [hvec]
  refine hrew.trans ?_
  rw [eval_bind_pi_shadow (P.init κ) recv]
  rfl

/-- Exact real-world execution law of the active MITM message-substitution environment
`mitmSyncSigEnv` against `P.toProtocol` and `dummyAdversary` at any corruption set `C` with
`recv notin C`: activating honest peers `i != recv` in round `0` leaves honest `recv`'s state
untouched, so the output law is identical to `P.acceptGame` for `m1 kappa`. -/
public theorem eval_exec_real_mitmSyncSigEnv {n : ℕ} {M S Msg : Type} [DecidableEq M]
    (P : PlainSyncSigProtocol n M S Msg) (C : Finset (Fin n))
    (sender : Fin n) {recv : Fin n} (hR : recv ∉ C)
    (sched : ℕ → List (SyncSigSchedStep n M)) (m₀ m₁ : ℕ → M) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary n _ _) C
        (mitmSyncSigEnv P sender recv sched m₀ m₁) κ z).eval =
      P.acceptGame κ recv (sched κ) (m₁ κ) := by
  rw [← eval_exec_real_forgeSyncSigEnv P C hR sched m₁ κ z]
  rw [exec_dummyAdversary, exec_dummyAdversary, Machine.run, Machine.run, Machine.link,
    Machine.link]
  uc_norm
  rw [show (corruptRouter C (P.toProtocol κ C)).init =
      ((fun f => plainSyncSigSt P κ C (Vector.ofFn f)) <$> OracleComp.pi (P.init κ)) from rfl]
  simp only [ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  dsimp only [mitmSyncSigEnv, forgeSyncSigEnv]
  refine congrArg (PMF.bind _) (funext fun real => ?_)
  have hps : ∀ i ∈ (List.finRange n).filter (· ≠ recv), i ≠ recv := fun i hi => by
    simpa [List.mem_filter] using hi
  exact (runFrom_activatePeersRound0_const P κ C sender recv (m₀ κ)
    ((List.finRange n).filter (· ≠ recv)) hps _
    (fun sRecv => (ProbComp.eval (OracleComp.pi fun i =>
      if i = recv then pure none else some <$> P.init κ i)).bind fun shadow =>
        let merged : Vector S n := Vector.ofFn fun i => (shadow i).getD sRecv
        (runDirectSched P κ (sched κ) merged).eval.bind fun st' =>
          (P.onInput κ recv .readInbox st'[recv]).eval.bind fun p =>
            PMF.pure (hasInboxMsg (m₁ κ) p.1))
    (eval_forge_body_eq P C hR sched m₁ κ) (Vector.ofFn real)).trans
    (eval_forge_body_eq P C hR sched m₁ κ (Vector.ofFn real)).symm

end Cslib.Crypto.Protocols.UC.SyncSig
