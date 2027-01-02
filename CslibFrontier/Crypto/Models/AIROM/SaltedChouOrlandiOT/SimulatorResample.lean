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
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Probability.PMF.Bind

/-!
# Single-Branch and Two-Branch Resampling Lemmas for Salted Chou-Orlandi OT

Isolates the single-coordinate (`abs_single_branch_resample_le`) and two-coordinate
(`abs_two_branch_resample_le`) bit-fixing resampling and identical-until-bad steps used by
`SimulatorCoupling.lean` to couple `saltedCoOtRealLoop` and `saltedCoOtSimLoop`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.coOtStage2Bad`: stage-2 bad-query predicate triggering
  when the second sender key is queried after the first key was latched.

## Main results

* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.abs_single_branch_resample_le`: resampling one unfixed
  key coordinate bounds the real-vs-simulator gap by the latch hit probability.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.abs_two_branch_resample_le`: resampling two distinct
  unfixed key coordinates bounds the real-vs-simulator gap by the `withLatch` both-key hit
  probability.
-/

namespace Cslib.Crypto.AIROM.SaltedChouOrlandiOT

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section Resample

variable {Salt G : Type} {mLen : ℕ}

private theorem eval_simulateState_flag_eq_toOuterMeasure {σ : Type}
    (H : SaltedCoOtDomain Salt G → BitString mLen)
    (h : SaltedCoOtDomain Salt G →
      StateT σ (ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen))
        (BitString mLen))
    (o : SaltedCoOtDomain Salt G → StateT σ PMF (BitString mLen))
    (hstep : ∀ x st, ProbComp.eval ((h x st).run fun u => pure (H u)) = o x st)
    (flagOf : σ → Bool) (s0 : σ)
    (prog : ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool) :
    ProbComp.eval (((ProbOracleComp.simulateState h prog).run s0 >>=
        fun (_, st) => pure (flagOf st)).run fun x => pure (H x)) true =
      (ProbOracleComp.runWith o prog s0).toOuterMeasure {x | flagOf x.2 = true} := by
  have hrun : ProbComp.eval (((ProbOracleComp.simulateState h prog).run s0).run
        fun x => pure (H x)) = ProbOracleComp.runWith o prog s0 := by
    rw [run_simulateState, eval_runState]
    congr 1
    funext x st
    exact hstep x st
  rw [run_bind, ProbComp.eval_bind, hrun, PMF.bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun ⟨_, st⟩ => ?_
  simp only [run_pure, ProbComp.eval_pure, PMF.pure_apply, Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases hf : flagOf st = true
  · simp [hf]
  · have hff : flagOf st = false := Bool.eq_false_iff.mpr hf
    simp [hff]

private theorem eval_latch_eq_predHitProb [DecidableEq Salt] [DecidableEq G]
    (H : SaltedCoOtDomain Salt G → BitString mLen) (qTarget : SaltedCoOtDomain Salt G)
    (prog : ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool) :
    let latch := OracleComp.latchHandler
      (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen))
      (fun x _ => decide (x = qTarget))
    Pr[((ProbOracleComp.simulateState latch prog).run false >>= fun (_, b) => pure b).run
        fun x => pure (H x)] =
      predHitProb H (fun x => decide (x = qTarget)) prog := by
  intro latch
  rw [predHitProb]
  exact congrArg ENNReal.toReal (eval_simulateState_flag_eq_toOuterMeasure H latch _
    (fun x b => by
      simp only [latch, OracleComp.latchHandler_apply, map_eq_pure_bind,
        run_bind, run_query, run_pure, pure_bind, ProbComp.eval_pure]
      exact (PMF.pure_bind (H x) fun r => PMF.pure (r, b || decide (x = qTarget))).symm)
    id false prog)

private theorem abs_pmf_bind_sub_le {α : Type} (μ : PMF α) (f g b : α → PMF Bool)
    (h : ∀ a, |Pr[f a] - Pr[g a]| ≤ Pr[b a]) :
    |Pr[μ.bind f] - Pr[μ.bind g]| ≤ Pr[μ.bind b] := by
  have hdir (p q : α → PMF Bool) (hpq : ∀ a, Pr[p a] ≤ Pr[q a] + Pr[b a]) :
      Pr[μ.bind p] ≤ Pr[μ.bind q] + Pr[μ.bind b] := by
    have henn := Probability.PMF.bind_apply_le_add_on_support μ true fun a _ => by
      have ha := hpq a
      rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at ha
      exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _)
        (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)).mp ha
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) henn
    rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at htr
  exact abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add'.mpr (hdir f g fun a => by linarith [(abs_le.mp (h a)).2]),
     sub_le_iff_le_add'.mpr (hdir g f fun a => by linarith [(abs_le.mp (h a)).1])⟩

/-- Resampling one unfixed coordinate `qFree` not in `O'.fixed` couples querying `qFree` against
uniform ciphertext replacement within the latch probability of querying `qFree`. -/
public theorem abs_single_branch_resample_le [Fintype Salt] [DecidableEq Salt] [Fintype G]
    [DecidableEq G] {P' : ℕ}
    (O' : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P')
    {qFree : SaltedCoOtDomain Salt G} (hqFree : qFree ∉ O'.fixed)
    (mFree : BitString mLen)
    (cont : BitString mLen →
      ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool) :
    let latch := OracleComp.latchHandler
      (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen))
      (fun x _ => decide (x = qFree))
    |Pr[evalAgainstOracle O'.toPMF (ProbOracleComp.query qFree >>= fun k => cont (mFree + k))] -
      Pr[evalAgainstOracle O'.toPMF (ProbOracleComp.sample ($ᵗ BitString mLen) >>= cont)]| ≤
      Pr[evalAgainstOracle O'.toPMF
        (ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct =>
          (ProbOracleComp.simulateState latch (cont ct)).run false >>= fun (_, b) => pure b)] := by
  intro latch
  have hreal :
      evalAgainstOracle O'.toPMF (ProbOracleComp.query qFree >>= fun k => cont (mFree + k)) =
      PMF.bind O'.toPMF fun H => (PMF.uniformOfFintype (BitString mLen)).bind fun ct =>
        ProbComp.eval ((cont ct).run fun x => pure (Function.update H qFree (ct + mFree) x)) := by
    rw [evalAgainstOracle]
    conv_lhs => rw [← O'.toPMF_bind_update_uniform hqFree]
    rw [PMF.bind_bind]
    refine congrArg (PMF.bind O'.toPMF) (funext fun H => ?_)
    conv_lhs => rw [← Probability.PMF.uniformOfFintype_map_equiv (Equiv.addRight mFree)]
    rw [PMF.bind_map, PMF.bind_map]
    refine congrArg ((PMF.uniformOfFintype (BitString mLen)).bind ·) (funext fun ct => ?_)
    have hkey : mFree + Function.update H qFree (ct + mFree) qFree = ct := by
      rw [Function.update_self, add_comm mFree, BitString.add_cancel_right]
    change ProbComp.eval ((ProbOracleComp.query qFree >>= fun k => cont (mFree + k)).run
        fun x => pure (Function.update H qFree (ct + mFree) x)) = _
    simp only [run_bind, run_query, pure_bind, hkey]
  rw [hreal]
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine abs_pmf_bind_sub_le O'.toPMF _ _ _ fun H =>
    abs_pmf_bind_sub_le (PMF.uniformOfFintype (BitString mLen)) _ _ _ fun ct => ?_
  rw [← ProbComp.eval_bind, ← run_bind, eval_latch_eq_predHitProb H qFree (cont ct)]
  exact abs_run_agree_sub_le (Function.update H qFree (ct + mFree)) H
    (fun x => decide (x = qFree))
    (fun x hx => Function.update_of_ne (of_decide_eq_false hx) _ H) (cont ct)

private noncomputable def coOtRealHandler [DecidableEq Salt] [DecidableEq G]
    (q0 q1 : SaltedCoOtDomain Salt G) (pad0 pad1 : BitString mLen)
    (H : SaltedCoOtDomain Salt G → BitString mLen) :
    SaltedCoOtDomain Salt G → StateT (Option Bool) PMF (BitString mLen) :=
  let H' := Function.update (Function.update H q1 pad1) q0 pad0
  fun x extracted => PMF.pure (H' x, match extracted with
    | none => if x = q0 then some false else if x = q1 then some true else none
    | some c => some c)

private noncomputable def coOtSimPMFHandler [DecidableEq Salt] [DecidableEq G]
    (q0 q1 : SaltedCoOtDomain Salt G) (pad0 pad1 : BitString mLen)
    (H : SaltedCoOtDomain Salt G → BitString mLen) :
    SaltedCoOtDomain Salt G → StateT (Option Bool) PMF (BitString mLen) :=
  fun x extracted => ProbComp.eval
    ((coOtSimStage2Handler q0 q1 pad0 pad1 x extracted).run fun u => pure (H u))

private theorem two_branch_agree [DecidableEq Salt] [DecidableEq G]
    (q0 q1 : SaltedCoOtDomain Salt G) (hne : q0 ≠ q1)
    (pad0 pad1 : BitString mLen) (H : SaltedCoOtDomain Salt G → BitString mLen)
    (x : SaltedCoOtDomain Salt G) (s : Option Bool) (r : BitString mLen) (s' : Option Bool)
    (hnb : coOtStage2Bad q0 q1 s x = false) :
    coOtRealHandler q0 q1 pad0 pad1 H x s (r, s') =
      coOtSimPMFHandler q0 q1 pad0 pad1 H x s (r, s') := by
  suffices hEq : coOtRealHandler q0 q1 pad0 pad1 H x s =
      coOtSimPMFHandler q0 q1 pad0 pad1 H x s by rw [hEq]
  cases s with
  | none =>
    dsimp only [coOtRealHandler, coOtSimPMFHandler, coOtSimStage2Handler]
    split_ifs <;> simp_all [hne.symm]
  | some c =>
    cases c <;> (dsimp only [coOtRealHandler, coOtSimPMFHandler, coOtSimStage2Handler]
                 split_ifs <;> simp_all [hne.symm, of_decide_eq_false hnb])

private theorem abs_two_branch_pointwise_le [DecidableEq Salt] [DecidableEq G]
    (q0 q1 : SaltedCoOtDomain Salt G) (hne : q0 ≠ q1)
    (pad0 pad1 : BitString mLen) (H : SaltedCoOtDomain Salt G → BitString mLen)
    (prog : ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool) :
    let H' := Function.update (Function.update H q1 pad1) q0 pad0
    let hbad := OracleComp.withLatch (coOtSimStage2Handler q0 q1 pad0 pad1)
      (fun extracted x _ _ => coOtStage2Bad q0 q1 extracted x)
    |Pr[prog.run fun x => pure (H' x)] -
      Pr[((ProbOracleComp.simulateState (coOtSimStage2Handler q0 q1 pad0 pad1) prog).run none >>=
        fun (b, _) => pure b).run fun x => pure (H x)]| ≤
      Pr[((ProbOracleComp.simulateState hbad prog).run (none, false) >>=
        fun (_, (_, bad)) => pure bad).run fun x => pure (H x)] := by
  intro H' hbad
  let oReal := coOtRealHandler q0 q1 pad0 pad1 H
  let oSim := coOtSimPMFHandler q0 q1 pad0 pad1 H
  let badPred : Option Bool → SaltedCoOtDomain Salt G → BitString mLen → Option Bool → Bool :=
    fun extracted x _ _ => coOtStage2Bad q0 q1 extracted x
  have hiub := identicalUntilBad_withLatch oReal oSim badPred
    (two_branch_agree q0 q1 hne pad0 pad1 H)
  have hdiff := hiub.abs_sub_le prog (none, false) (fun x => PMF.pure x.1) true
  have hfstR : ((ProbOracleComp.runWith (OracleComp.withLatch oReal badPred) prog
        (none, false)).bind fun x => PMF.pure x.1) =
      ProbComp.eval (prog.run fun x => pure (H' x)) := by
    change (ProbOracleComp.runWith _ prog _).map (Prod.fst ∘ Prod.map id Prod.fst) = _
    rw [← PMF.map_comp, runWith_withLatch_map_fst, eval_run, ← OracleComp.evalWith_eq_interpret]
    exact runWith_map_fst_of_reply oReal (fun x => PMF.pure (H' x))
      (fun x _ => by simp [oReal, coOtRealHandler, H', PMF.map]) prog none
  have hfstS : ((ProbOracleComp.runWith (OracleComp.withLatch oSim badPred) prog
        (none, false)).bind fun x => PMF.pure x.1) =
      ProbComp.eval (((ProbOracleComp.simulateState (coOtSimStage2Handler q0 q1 pad0 pad1)
        prog).run none >>= fun (b, _) => pure b).run fun x => pure (H x)) := by
    change (ProbOracleComp.runWith _ prog _).map (Prod.fst ∘ Prod.map id Prod.fst) = _
    rw [← PMF.map_comp, runWith_withLatch_map_fst, run_bind, ProbComp.eval_bind, run_simulateState,
      eval_runState]
    rfl
  have hbadEq : (ProbOracleComp.runWith (OracleComp.withLatch oSim badPred) prog
        (none, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} =
      ProbComp.eval (((ProbOracleComp.simulateState hbad prog).run (none, false) >>=
        fun (_, (_, bad)) => pure bad).run fun x => pure (H x)) true :=
    (eval_simulateState_flag_eq_toOuterMeasure H hbad (OracleComp.withLatch oSim badPred)
      (fun x ⟨s, b⟩ => by
        simp only [hbad, OracleComp.withLatch_apply, map_eq_pure_bind, run_bind,
          run_pure, ProbComp.eval_bind, ProbComp.eval_pure, oSim, coOtSimPMFHandler, badPred]
        rfl)
      Prod.snd (none, false) prog).symm
  rwa [hfstR, hfstS, hiub.bad_eq prog (none, false), hbadEq] at hdiff

/-- Resampling two distinct unfixed coordinates `q0, q1` not in `O'.fixed` couples querying both
keys against uniform ciphertexts with `coOtSimStage2Handler`, bounded by the `withLatch` both-key
query probability. -/
public theorem abs_two_branch_resample_le [Fintype Salt] [DecidableEq Salt] [Fintype G]
    [DecidableEq G] {P' : ℕ}
    (O' : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P')
    {q0 q1 : SaltedCoOtDomain Salt G} (hq0 : q0 ∉ O'.fixed) (hq1 : q1 ∉ O'.fixed) (hne : q0 ≠ q1)
    (m0 m1 : BitString mLen)
    (cont : SaltedCoOtCiphertext mLen →
      ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool) :
    |Pr[evalAgainstOracle O'.toPMF
        (ProbOracleComp.query q0 >>= fun k0 => ProbOracleComp.query q1 >>= fun k1 =>
          cont ⟨m0 + k0, m1 + k1⟩)] -
      Pr[evalAgainstOracle O'.toPMF
        (ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct0 =>
          ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct1 =>
            (ProbOracleComp.simulateState (coOtSimStage2Handler q0 q1 (ct0 + m0) (ct1 + m1))
              (cont ⟨ct0, ct1⟩)).run none >>= fun (b, _) => pure b)]| ≤
      Pr[evalAgainstOracle O'.toPMF
        (ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct0 =>
          ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct1 =>
            (ProbOracleComp.simulateState
              (OracleComp.withLatch (coOtSimStage2Handler q0 q1 (ct0 + m0) (ct1 + m1))
                (fun extracted x _ _ => coOtStage2Bad q0 q1 extracted x))
              (cont ⟨ct0, ct1⟩)).run (none, false) >>= fun (_, (_, bad)) => pure bad)] := by
  have hreal : evalAgainstOracle O'.toPMF
        (ProbOracleComp.query q0 >>= fun k0 => ProbOracleComp.query q1 >>= fun k1 =>
          cont ⟨m0 + k0, m1 + k1⟩) =
      PMF.bind O'.toPMF fun H => (PMF.uniformOfFintype (BitString mLen)).bind fun ct0 =>
        (PMF.uniformOfFintype (BitString mLen)).bind fun ct1 =>
          ProbComp.eval ((cont ⟨ct0, ct1⟩).run fun x =>
            pure (Function.update (Function.update H q1 (ct1 + m1)) q0 (ct0 + m0) x)) := by
    rw [evalAgainstOracle]
    conv_lhs =>
      rw [bitFixingOracle_toPMF_double_resample O' hq0 hq1 (Equiv.addRight m0) (Equiv.addRight m1)]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, Equiv.coe_addRight,
      run_bind, run_query, pure_bind, Function.update_self, Function.update_of_ne hne.symm,
      add_comm m0, add_comm m1, BitString.add_cancel_right]
  rw [hreal]
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine abs_pmf_bind_sub_le O'.toPMF _ _ _ fun H =>
    abs_pmf_bind_sub_le (PMF.uniformOfFintype (BitString mLen)) _ _ _ fun ct0 =>
      abs_pmf_bind_sub_le (PMF.uniformOfFintype (BitString mLen)) _ _ _ fun ct1 => ?_
  simpa only [run_bind, ProbComp.eval_bind] using
    abs_two_branch_pointwise_le q0 q1 hne (ct0 + m0) (ct1 + m1) H (cont ⟨ct0, ct1⟩)

end Resample

end Cslib.Crypto.AIROM.SaltedChouOrlandiOT
