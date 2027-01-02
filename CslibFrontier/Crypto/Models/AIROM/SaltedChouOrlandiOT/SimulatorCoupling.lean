/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Helpers
import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.SimulatorResample
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bit-Fixing Real-vs-Simulator Coupling for Salted Chou-Orlandi OT

Combines the single-branch and two-branch resampling lemmas in `SimulatorResample.lean` with a
stage-1 `cylinderAcc` induction to prove that for any `P`-bit-fixing oracle `O` and any good
challenge `(s, a)` avoiding `O.fixed` with `(a * a) smul g != 0`,
`|Pr[saltedCoOtRealLoop] - Pr[saltedCoOtSimLoop]| <= Pr[saltedCoOtBadSimLoop]`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.saltedCoOtBadSimLoop`: bad-event experiment matching
  `saltedCoOtSimLoop` (true iff both `q0` and `q1` are queried across stages 1 and 2).

## Main results

* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.abs_realLoop_sub_simLoop_le_badSim`: pointwise
  bit-fixing real-vs-simulator coupling bound.
-/

namespace Cslib.Crypto.AIROM.SaltedChouOrlandiOT

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section Coupling

variable {Salt G State : Type} {q mLen P : ℕ}

/-- Stage-2 bad-event continuation shared between `saltedCoOtBadSimLoop` and
`SimulatorExtract.lean`. -/
@[expose] public noncomputable def saltedCoOtBadSimLeaf [DecidableEq Salt] [Sub G]
    [SMul (ZMod q) G] [DecidableEq G] (g : G) (m0 m1 : BitString mLen) (s : Salt) (a : ZMod q)
    (B : SaltedCoOtOnline Salt G State mLen) (out1 : SaltedCoOtStage1Out G State)
    (log1 : List (SaltedCoOtDomain Salt G)) :
    ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool :=
  let A := saltedCoOtSenderMsg g a
  let q0 := saltedCoOtKey0Input s a A out1.recvMsg
  let q1 := saltedCoOtKey1Input s a A out1.recvMsg
  if q0 ∈ log1 then
    if q1 ∈ log1 then pure true
    else
      ProbOracleComp.query q0 >>= fun k0 =>
        ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct1 =>
          (ProbOracleComp.simulateState
            (OracleComp.latchHandler
              (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen))
              (fun x _ => decide (x = q1)))
            (B (Sum.inr ⟨s, A, out1.state, ⟨m0 + k0, ct1⟩⟩))).run false >>= fun (_, bad) => pure bad
  else if q1 ∈ log1 then
    ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct0 =>
      ProbOracleComp.query q1 >>= fun k1 =>
        (ProbOracleComp.simulateState
          (OracleComp.latchHandler
            (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen))
            (fun x _ => decide (x = q0)))
          (B (Sum.inr ⟨s, A, out1.state, ⟨ct0, m1 + k1⟩⟩))).run false >>= fun (_, bad) => pure bad
  else
    ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct0 =>
      ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct1 =>
        (ProbOracleComp.simulateState
          (OracleComp.withLatch (coOtSimStage2Handler q0 q1 (ct0 + m0) (ct1 + m1))
            (fun extracted x _ _ => coOtStage2Bad q0 q1 extracted x))
          (B (Sum.inr ⟨s, A, out1.state, ⟨ct0, ct1⟩⟩))).run (none, false) >>=
            fun (_, (_, bad)) => pure bad

/-- Bad-event experiment matching `saltedCoOtSimLoop`: returns `true` iff both `q0` and `q1` are
queried across stage 1 and stage 2 in the simulator execution. -/
@[expose] public noncomputable def saltedCoOtBadSimLoop [DecidableEq Salt] [Sub G]
    [SMul (ZMod q) G] [DecidableEq G] (g : G) (m0 m1 : BitString mLen) (s : Salt) (a : ZMod q)
    (B : SaltedCoOtOnline Salt G State mLen) :
    ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool := do
  let A := saltedCoOtSenderMsg g a
  let (r1, log1) ← (ProbOracleComp.simulateState coOtTrace (B (Sum.inl (s, A)))).run []
  match r1 with
  | Sum.inr _ => return false
  | Sum.inl out1 => saltedCoOtBadSimLeaf g m0 m1 s a B out1 log1

private noncomputable def coOtRealCont [Sub G] [SMul (ZMod q) G]
    (g : G) (m0 m1 : BitString mLen) (s : Salt) (a : ZMod q)
    (B : SaltedCoOtOnline Salt G State mLen) (r1 : SaltedCoOtStage1Out G State ⊕ Bool) :
    ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool :=
  let A := saltedCoOtSenderMsg g a
  match r1 with
  | Sum.inr guess => pure guess
  | Sum.inl out1 =>
    ProbOracleComp.query (saltedCoOtKey0Input s a A out1.recvMsg) >>= fun k0 =>
      ProbOracleComp.query (saltedCoOtKey1Input s a A out1.recvMsg) >>= fun k1 =>
        B (Sum.inr ⟨s, A, out1.state, ⟨m0 + k0, m1 + k1⟩⟩) >>= fun r2 =>
          match r2 with
          | Sum.inr guess => pure guess
          | Sum.inl _ => pure false

private noncomputable def coOtSimCont [DecidableEq Salt] [Sub G] [SMul (ZMod q) G] [DecidableEq G]
    (g : G) (m0 m1 : BitString mLen) (s : Salt) (a : ZMod q)
    (B : SaltedCoOtOnline Salt G State mLen)
    (r1 : SaltedCoOtStage1Out G State ⊕ Bool) (log1 : List (SaltedCoOtDomain Salt G)) :
    ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool :=
  let A := saltedCoOtSenderMsg g a
  match r1 with
  | Sum.inr guess => pure guess
  | Sum.inl out1 =>
    let q0 := saltedCoOtKey0Input s a A out1.recvMsg
    let q1 := saltedCoOtKey1Input s a A out1.recvMsg
    if q0 ∈ log1 then
      ProbOracleComp.query q0 >>= fun k0 =>
        ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct1 =>
          B (Sum.inr ⟨s, A, out1.state, ⟨m0 + k0, ct1⟩⟩) >>= fun r2 =>
            match r2 with
            | Sum.inr guess => pure guess
            | Sum.inl _ => pure false
    else if q1 ∈ log1 then
      ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct0 =>
        ProbOracleComp.query q1 >>= fun k1 =>
          B (Sum.inr ⟨s, A, out1.state, ⟨ct0, m1 + k1⟩⟩) >>= fun r2 =>
            match r2 with
            | Sum.inr guess => pure guess
            | Sum.inl _ => pure false
    else
      ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct0 =>
        ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct1 =>
          (ProbOracleComp.simulateState (coOtSimStage2Handler q0 q1 (ct0 + m0) (ct1 + m1))
            (B (Sum.inr ⟨s, A, out1.state, ⟨ct0, ct1⟩⟩))).run none >>= fun (r2, _) =>
              match r2 with
              | Sum.inr guess => pure guess
              | Sum.inl _ => pure false

private noncomputable def coOtBadCont [DecidableEq Salt] [Sub G] [SMul (ZMod q) G] [DecidableEq G]
    (g : G) (m0 m1 : BitString mLen) (s : Salt) (a : ZMod q)
    (B : SaltedCoOtOnline Salt G State mLen)
    (r1 : SaltedCoOtStage1Out G State ⊕ Bool) (log1 : List (SaltedCoOtDomain Salt G)) :
    ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool :=
  let A := saltedCoOtSenderMsg g a
  match r1 with
  | Sum.inr _ => pure false
  | Sum.inl out1 =>
    let q0 := saltedCoOtKey0Input s a A out1.recvMsg
    let q1 := saltedCoOtKey1Input s a A out1.recvMsg
    if q0 ∈ log1 then
      if q1 ∈ log1 then pure true
      else
        ProbOracleComp.query q0 >>= fun k0 =>
          ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct1 =>
            (ProbOracleComp.simulateState
              (OracleComp.latchHandler
                (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen))
                (fun x _ => decide (x = q1)))
              (B (Sum.inr ⟨s, A, out1.state, ⟨m0 + k0, ct1⟩⟩))).run false >>= fun (_, b) => pure b
    else if q1 ∈ log1 then
      ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct0 =>
        ProbOracleComp.query q1 >>= fun k1 =>
          (ProbOracleComp.simulateState
            (OracleComp.latchHandler
              (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen))
              (fun x _ => decide (x = q0)))
            (B (Sum.inr ⟨s, A, out1.state, ⟨ct0, m1 + k1⟩⟩))).run false >>= fun (_, b) => pure b
    else
      ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct0 =>
        ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct1 =>
          (ProbOracleComp.simulateState
            (OracleComp.withLatch (coOtSimStage2Handler q0 q1 (ct0 + m0) (ct1 + m1))
              (fun extracted x _ _ => coOtStage2Bad q0 q1 extracted x))
            (B (Sum.inr ⟨s, A, out1.state, ⟨ct0, ct1⟩⟩))).run (none, false) >>=
              fun (_, (_, bad)) => pure bad

private theorem evalAgainstOracle_query_fixed [Fintype Salt] [DecidableEq Salt] [Fintype G]
    [DecidableEq G] {P' : ℕ}
    (O' : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P')
    {q : SaltedCoOtDomain Salt G} (hq : q ∈ O'.fixed)
    (f : BitString mLen →
      ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool) :
    evalAgainstOracle O'.toPMF (ProbOracleComp.query q >>= f) =
      evalAgainstOracle O'.toPMF (f (O'.vals q)) := by
  simp only [evalAgainstOracle]
  refine Probability.PMF.bind_congr_on_support O'.toPMF _ _ fun H hH => ?_
  simp only [run_bind, run_query, pure_bind, (O'.mem_support_toPMF_iff H).mp hH q hq]

private theorem simulateState_bind_stage2 {σ : Type}
    (h : SaltedCoOtDomain Salt G →
      StateT σ (ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen))
        (BitString mLen))
    (s0 : σ) (f : Bool → σ → Bool)
    (p : ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen)
      (SaltedCoOtStage1Out G State ⊕ Bool)) :
    ((ProbOracleComp.simulateState h (p >>= fun r2 =>
        match r2 with | Sum.inr guess => pure guess | Sum.inl _ => pure false)).run s0 >>=
        fun (b, st) => pure (f b st)) =
      ((ProbOracleComp.simulateState h p).run s0 >>= fun (r2, st) =>
        pure (f (match r2 with | Sum.inr guess => guess | Sum.inl _ => false) st)) := by
  simp only [simulateState_bind, StateT.run_bind, bind_assoc]
  refine congrArg (_ >>= ·) (funext fun (r2, st) => ?_)
  cases r2 with
  | inr _ => simp only [simulateState_pure, StateT.run_pure, pure_bind]
  | inl _ => simp only [simulateState_pure, StateT.run_pure, pure_bind]

private theorem evalAgainstOracle_congr_fixed [Fintype Salt] [DecidableEq Salt] [Fintype G]
    [DecidableEq G] {P' : ℕ} (O' : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P')
    {q : SaltedCoOtDomain Salt G} (hq : q ∈ O'.fixed)
    {p1 p2 : ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool}
    (heq : ∀ H : SaltedCoOtDomain Salt G → BitString mLen,
      H q = O'.vals q → p1.run (fun x => pure (H x)) = p2.run (fun x => pure (H x))) :
    evalAgainstOracle O'.toPMF p1 = evalAgainstOracle O'.toPMF p2 := by
  simp only [evalAgainstOracle]
  refine Probability.PMF.bind_congr_on_support O'.toPMF _ _ fun H hH => ?_
  rw [heq H ((O'.mem_support_toPMF_iff H).mp hH q hq)]

private theorem abs_realSim_leaf_q0_only [Fintype Salt] [DecidableEq Salt] [Sub G]
    [SMul (ZMod q) G] [Fintype G] [DecidableEq G] {P' : ℕ}
    (O' : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P')
    (g : G) (m0 m1 : BitString mLen) (s : Salt) (a : ZMod q)
    (B : SaltedCoOtOnline Salt G State mLen) (out1 : SaltedCoOtStage1Out G State)
    (log1 : List (SaltedCoOtDomain Salt G))
    (h0l : saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out1.recvMsg ∈ log1)
    (h1l : saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out1.recvMsg ∉ log1)
    (hq0O' : saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out1.recvMsg ∈ O'.fixed)
    (hq1O' : saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out1.recvMsg ∉ O'.fixed) :
    |Pr[evalAgainstOracle O'.toPMF (coOtRealCont g m0 m1 s a B (Sum.inl out1))] -
      Pr[evalAgainstOracle O'.toPMF (coOtSimCont g m0 m1 s a B (Sum.inl out1) log1)]| ≤
      Pr[evalAgainstOracle O'.toPMF (coOtBadCont g m0 m1 s a B (Sum.inl out1) log1)] := by
  let A := saltedCoOtSenderMsg g a
  let q0 := saltedCoOtKey0Input s a A out1.recvMsg
  have hstep := abs_single_branch_resample_le O' hq1O' m1 fun ct1 =>
    B (Sum.inr ⟨s, A, out1.state, ⟨m0 + O'.vals q0, ct1⟩⟩) >>= fun r2 =>
      match r2 with | Sum.inr guess => pure guess | Sum.inl _ => pure false
  simp only [coOtRealCont, coOtSimCont, coOtBadCont, h0l, h1l, ↓reduceIte]
  rw [evalAgainstOracle_query_fixed O' hq0O', evalAgainstOracle_query_fixed O' hq0O',
    evalAgainstOracle_query_fixed O' hq0O']
  dsimp only [A, q0] at hstep
  simpa only [simulateState_bind_stage2 (State := State) _ false (fun _ b => b)] using hstep

private theorem abs_realSim_leaf_q1_only [Fintype Salt] [DecidableEq Salt] [Sub G]
    [SMul (ZMod q) G] [Fintype G] [DecidableEq G] {P' : ℕ}
    (O' : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P')
    (g : G) (m0 m1 : BitString mLen) (s : Salt) (a : ZMod q)
    (B : SaltedCoOtOnline Salt G State mLen) (out1 : SaltedCoOtStage1Out G State)
    (log1 : List (SaltedCoOtDomain Salt G))
    (h0l : saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out1.recvMsg ∉ log1)
    (h1l : saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out1.recvMsg ∈ log1)
    (hq0O' : saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out1.recvMsg ∉ O'.fixed)
    (hq1O' : saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out1.recvMsg ∈ O'.fixed) :
    |Pr[evalAgainstOracle O'.toPMF (coOtRealCont g m0 m1 s a B (Sum.inl out1))] -
      Pr[evalAgainstOracle O'.toPMF (coOtSimCont g m0 m1 s a B (Sum.inl out1) log1)]| ≤
      Pr[evalAgainstOracle O'.toPMF (coOtBadCont g m0 m1 s a B (Sum.inl out1) log1)] := by
  let A := saltedCoOtSenderMsg g a
  let q0 := saltedCoOtKey0Input s a A out1.recvMsg
  let q1 := saltedCoOtKey1Input s a A out1.recvMsg
  let stage2 (ct : SaltedCoOtCiphertext mLen) :
      ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool :=
    B (Sum.inr ⟨s, A, out1.state, ct⟩) >>= fun r2 =>
      match r2 with | Sum.inr guess => pure guess | Sum.inl _ => pure false
  have hR := evalAgainstOracle_congr_fixed O' hq1O'
    (p1 := coOtRealCont g m0 m1 s a B (Sum.inl out1))
    (p2 := ProbOracleComp.query q0 >>= fun k0 => stage2 ⟨m0 + k0, m1 + O'.vals q1⟩)
    fun H hval => by
      simp only [coOtRealCont, stage2, A, q0, q1, run_bind, run_query, pure_bind, hval]
  have hS := evalAgainstOracle_congr_fixed O' hq1O'
    (p1 := coOtSimCont g m0 m1 s a B (Sum.inl out1) log1)
    (p2 := ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct0 => stage2 ⟨ct0, m1 + O'.vals q1⟩)
    fun H hval => by
      simp only [coOtSimCont, h0l, h1l, ↓reduceIte, stage2, A, q1, run_bind, run_sample, run_query,
        pure_bind, hval]
  have hB := evalAgainstOracle_congr_fixed O' hq1O'
    (p1 := coOtBadCont g m0 m1 s a B (Sum.inl out1) log1)
    (p2 := ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct0 =>
      (ProbOracleComp.simulateState (OracleComp.latchHandler
        (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen))
        (fun x _ => decide (x = q0))) (stage2 ⟨ct0, m1 + O'.vals q1⟩)).run false >>=
          fun (_, b) => pure b)
    fun H hval => by
      simp only [coOtBadCont, h0l, h1l, ↓reduceIte, stage2,
        simulateState_bind_stage2 (State := State) _ false (fun _ b => b), A, q0, q1, run_bind,
        run_sample, run_query, pure_bind, hval]
  rw [hR, hS, hB]
  exact abs_single_branch_resample_le O' hq0O' m0 (fun ct0 => stage2 ⟨ct0, m1 + O'.vals q1⟩)

private theorem abs_realSim_leaf_neither [Fintype Salt] [DecidableEq Salt] [AddCommGroup G]
    [Module (ZMod q) G] [Fintype G] [DecidableEq G] {P' : ℕ}
    (O' : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P')
    (g : G) (m0 m1 : BitString mLen) (s : Salt) (a : ZMod q) (hsq : (a * a) • g ≠ 0)
    (B : SaltedCoOtOnline Salt G State mLen) (out1 : SaltedCoOtStage1Out G State)
    (log1 : List (SaltedCoOtDomain Salt G))
    (h0l : saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out1.recvMsg ∉ log1)
    (h1l : saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out1.recvMsg ∉ log1)
    (hq0O' : saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out1.recvMsg ∉ O'.fixed)
    (hq1O' : saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out1.recvMsg ∉ O'.fixed) :
    |Pr[evalAgainstOracle O'.toPMF (coOtRealCont g m0 m1 s a B (Sum.inl out1))] -
      Pr[evalAgainstOracle O'.toPMF (coOtSimCont g m0 m1 s a B (Sum.inl out1) log1)]| ≤
      Pr[evalAgainstOracle O'.toPMF (coOtBadCont g m0 m1 s a B (Sum.inl out1) log1)] := by
  have hstep := abs_two_branch_resample_le O' hq0O' hq1O'
    ((saltedCoOtKey0Input_ne_key1Input s g out1.recvMsg a).mpr hsq) m0 m1 fun ct =>
      B (Sum.inr ⟨s, saltedCoOtSenderMsg g a, out1.state, ct⟩) >>= fun r2 =>
        match r2 with | Sum.inr guess => pure guess | Sum.inl _ => pure false
  have hmatch (r2 : SaltedCoOtStage1Out G State ⊕ Bool) :
      (pure (match r2 with | Sum.inr guess => guess | Sum.inl _ => false) :
        ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool) =
      match r2 with | Sum.inr guess => pure guess | Sum.inl _ => pure false := by
    cases r2 with | inr _ => rfl | inl _ => rfl
  simp only [coOtRealCont, coOtSimCont, coOtBadCont, h0l, h1l, ↓reduceIte]
  simpa only [simulateState_bind_stage2 (State := State) _ none (fun b _ => b),
    simulateState_bind_stage2 (State := State) _ (none, false) (fun _ st => st.2), hmatch]
    using hstep

private theorem abs_realSim_leaf_le [Fintype Salt] [DecidableEq Salt] [AddCommGroup G]
    [Module (ZMod q) G] [Fintype G] [DecidableEq G]
    (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P)
    {J : Finset (SaltedCoOtDomain Salt G)} (hJI : Disjoint J O.fixed)
    (z : SaltedCoOtDomain Salt G → BitString mLen) (log1 : List (SaltedCoOtDomain Salt G))
    (hlog : ∀ x, x ∉ O.fixed → (x ∈ log1 ↔ x ∈ J))
    (g : G) (m0 m1 : BitString mLen) (s : Salt) (a : ZMod q)
    (hgood : ¬ ∃ t : SaltedCoOtTag G, (s, t) ∈ O.fixed ∧ t.senderMsg = a • g)
    (hsq : (a * a) • g ≠ 0) (B : SaltedCoOtOnline Salt G State mLen)
    (r1 : SaltedCoOtStage1Out G State ⊕ Bool) :
    |cylinderAcc O.toPMF J z (coOtRealCont g m0 m1 s a B r1) -
      cylinderAcc O.toPMF J z (coOtSimCont g m0 m1 s a B r1 log1)| ≤
      cylinderAcc O.toPMF J z (coOtBadCont g m0 m1 s a B r1 log1) := by
  cases r1 with
  | inr _ =>
    simp only [coOtRealCont, coOtSimCont, coOtBadCont, sub_self, abs_zero, cylinderAcc_pure_false,
      le_rfl]
  | inl out1 =>
    let A := saltedCoOtSenderMsg g a
    let q0 := saltedCoOtKey0Input s a A out1.recvMsg
    let q1 := saltedCoOtKey1Input s a A out1.recvMsg
    have hq0F : q0 ∉ O.fixed := fun h => hgood ⟨⟨A, out1.recvMsg, a • out1.recvMsg⟩, h, rfl⟩
    have hq1F : q1 ∉ O.fixed := fun h => hgood ⟨⟨A, out1.recvMsg, a • (out1.recvMsg - A)⟩, h, rfl⟩
    let O' := extendBitFixingOracle O J z
    rw [cylinderAcc_eq_scaled_bfrom O hJI z, cylinderAcc_eq_scaled_bfrom O hJI z,
      cylinderAcc_eq_scaled_bfrom O hJI z, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases h0 : q0 ∈ J
    · have h0l := (hlog q0 hq0F).mpr h0
      by_cases h1 : q1 ∈ J
      · have h1l := (hlog q1 hq1F).mpr h1
        dsimp only [A, q0, q1] at h0l h1l
        simp only [coOtBadCont, h0l, h1l, ↓reduceIte, evalAgainstOracle_pure, PMF.pure_apply_self,
          ENNReal.toReal_one]
        have hR1 : Pr[evalAgainstOracle O'.toPMF (coOtRealCont g m0 m1 s a B (Sum.inl out1))] ≤ 1 :=
          Probability.PMF.toReal_apply_le_one _ _
        have hS1 : Pr[evalAgainstOracle O'.toPMF
            (coOtSimCont g m0 m1 s a B (Sum.inl out1) log1)] ≤ 1 :=
          Probability.PMF.toReal_apply_le_one _ _
        exact abs_le.mpr
          ⟨by linarith [ENNReal.toReal_nonneg (a := evalAgainstOracle O'.toPMF
              (coOtRealCont g m0 m1 s a B (Sum.inl out1)) true)],
           by linarith [ENNReal.toReal_nonneg (a := evalAgainstOracle O'.toPMF
              (coOtSimCont g m0 m1 s a B (Sum.inl out1) log1) true)]⟩
      · exact abs_realSim_leaf_q0_only O' g m0 m1 s a B out1 log1 h0l
          (fun h => h1 ((hlog q1 hq1F).mp h))
          (Finset.mem_union_right O.fixed h0) (fun h => (Finset.mem_union.mp h).elim hq1F h1)
    · have h0l : q0 ∉ log1 := fun h => h0 ((hlog q0 hq0F).mp h)
      have hq0O' : q0 ∉ O'.fixed := fun h => (Finset.mem_union.mp h).elim hq0F h0
      by_cases h1 : q1 ∈ J
      · exact abs_realSim_leaf_q1_only O' g m0 m1 s a B out1 log1 h0l
          ((hlog q1 hq1F).mpr h1) hq0O' (Finset.mem_union_right O.fixed h1)
      · exact abs_realSim_leaf_neither O' g m0 m1 s a hsq B out1 log1 h0l
          (fun h => h1 ((hlog q1 hq1F).mp h)) hq0O' (fun h => (Finset.mem_union.mp h).elim hq1F h1)

/-- **Bit-Fixing Real-vs-Simulator Coupling.** For any `P`-bit-fixing oracle `O` and any good
challenge `(s, a)` avoiding `O.fixed` with `(a * a) smul g != 0`, the real and simulator executions
differ by at most `Pr[saltedCoOtBadSimLoop]`. -/
public theorem abs_realLoop_sub_simLoop_le_badSim [Fintype Salt] [DecidableEq Salt]
    [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]
    (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P)
    (g : G) (m0 m1 : BitString mLen) (s : Salt) (a : ZMod q)
    (hgood : ¬ ∃ t : SaltedCoOtTag G, (s, t) ∈ O.fixed ∧ t.senderMsg = a • g)
    (hsq : (a * a) • g ≠ 0) (B : SaltedCoOtOnline Salt G State mLen) :
    |Pr[evalAgainstOracle O.toPMF (saltedCoOtRealLoop g m0 m1 s a B)] -
      Pr[evalAgainstOracle O.toPMF (saltedCoOtSimLoop g m0 m1 s a B)]| ≤
      Pr[evalAgainstOracle O.toPMF (saltedCoOtBadSimLoop g m0 m1 s a B)] := by
  have hind := cylinderAcc_coOtTrace_abs_sub_le O 0
    (coOtRealCont g m0 m1 s a B) (coOtSimCont g m0 m1 s a B) (coOtBadCont g m0 m1 s a B)
    (fun J z log hJI hlog r1 => by
      rw [zero_mul, zero_add]
      exact abs_realSim_leaf_le O hJI z log hlog g m0 m1 s a hgood hsq B r1)
    (B (Sum.inl (s, saltedCoOtSenderMsg g a))) ∅ (fun _ => 0) []
    (Finset.disjoint_empty_left _) (fun _ _ => by simp)
  have hreal : saltedCoOtRealLoop g m0 m1 s a B =
      B (Sum.inl (s, saltedCoOtSenderMsg g a)) >>= coOtRealCont g m0 m1 s a B := by
    unfold saltedCoOtRealLoop
    exact congrArg (_ >>= ·) (funext fun r1 => by cases r1 <;> rfl)
  have hsim : saltedCoOtSimLoop g m0 m1 s a B =
      (ProbOracleComp.simulateState coOtTrace (B (Sum.inl (s, saltedCoOtSenderMsg g a)))).run []
        >>= fun (r1, log1) => coOtSimCont g m0 m1 s a B r1 log1 := by
    unfold saltedCoOtSimLoop
    exact congrArg (_ >>= ·) (funext fun ⟨r1, log1⟩ => by cases r1 <;> rfl)
  have hbad : saltedCoOtBadSimLoop g m0 m1 s a B =
      (ProbOracleComp.simulateState coOtTrace (B (Sum.inl (s, saltedCoOtSenderMsg g a)))).run []
        >>= fun (r1, log1) => coOtBadCont g m0 m1 s a B r1 log1 := by
    unfold saltedCoOtBadSimLoop
    exact congrArg (_ >>= ·) (funext fun ⟨r1, log1⟩ => by cases r1 <;> rfl)
  rw [cylinderAcc_empty, cylinderAcc_empty, cylinderAcc_empty, zero_mul, zero_add] at hind
  rwa [hreal, hsim, hbad]

end Coupling

end Cslib.Crypto.AIROM.SaltedChouOrlandiOT
