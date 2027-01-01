/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.SecrecySample
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Uniform

/-!
# Trace-Coupling Core for `BF-ROM` Salted Verifiable Encryption Secrecy

This module proves the per-sample real-vs-random distinguishing bound `bfrom_unfixed_sel_rand_le`
used by `CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.SecrecyBFROM`: on any coupled sample
`s : VEncSecSample` whose `2 * kappa * |Lbl|` branch oracle keys avoid `O.fixed`, resampling those
masks decouples the ciphertext bodies into uniform random field elements unless the adversary
queries a branch key, which `prob_branchHit_le_cdhShift` converts into a `CDH` extraction event.

## Main results

* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.bfrom_unfixed_sel_rand_le`: per-sample real-vs-random
  `BF-ROM` bound on every unfixed challenge sample.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableEnc

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section TraceCore

variable {Salt G Lbl State Req : Type} {q κ : ℕ} [AddCommGroup G] [Module (ZMod q) G]

private noncomputable def secCoreLoop (g : G) (selLbl : Req → Lbl) (selWitness : Req → ZMod q)
    (a : Salt) (pkT : G) (r0 r1 w0 : Fin κ → ZMod q)
    (f : Lbl × Fin κ × Bool → VEncRange q κ) (B : VEncOnline Salt G Lbl State Req q κ) :
    ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) Bool := do
  match ← B ⟨a, pkT, none⟩ with
  | .guess b => pure b
  | .challenge req st =>
    let lbl := selLbl req
    let w := selWitness req
    let ct : VEncCiphertext G q κ :=
      { left := fun i => ⟨r0 i • g, w0 i + (f (lbl, i, false)).1⟩
        right := fun i => ⟨r1 i • g, (w - w0 i) + (f (lbl, i, true)).1⟩ }
    match ← B ⟨a, pkT, some (st, ct)⟩ with
    | .guess b => pure b
    | .challenge _ _ => pure false

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem uniformOracle_bind_branchMasks [Fintype Lbl] [DecidableEq Lbl] [NeZero q]
    {α : Type} (lbl : Lbl) (w : ZMod q) (w0 : Fin κ → ZMod q)
    (k : (Fin κ → ZMod q) → (Fin κ → ZMod q) → PMF α) :
    (uniformOracle (Lbl × Fin κ × Bool) (VEncRange q κ)).bind (fun f =>
      k (fun i => w0 i + (f (lbl, i, false)).1)
        (fun i => (w - w0 i) + (f (lbl, i, true)).1)) =
    (PMF.uniformOfFintype (Fin κ → ZMod q)).bind fun u0 =>
      (PMF.uniformOfFintype (Fin κ → ZMod q)).bind fun u1 => k u0 u1 := by
  let emb : (Fin κ × Bool) ↪ (Lbl × Fin κ × Bool) :=
    ⟨fun p => (lbl, p.1, p.2), fun ⟨i1, b1⟩ ⟨i2, b2⟩ h => by
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      rfl⟩
  let splitRng : (Fin κ × Bool → VEncRange q κ) ≃
      ((Fin κ → ZMod q) × (Fin κ → ZMod q)) × (Fin κ × Bool → BitString κ) :=
    { toFun := fun g => ((fun i => (g (i, false)).1, fun i => (g (i, true)).1), fun p => (g p).2)
      invFun := fun
        | ((v0, v1), bs) => fun
          | (i, false) => (v0 i, bs (i, false))
          | (i, true) => (v1 i, bs (i, true))
      left_inv := fun g => by
        funext ⟨i, b⟩
        cases b with
        | false => rfl
        | true => rfl
      right_inv := (fun
        | ((v0, v1), bs) => by
          refine Prod.ext rfl ?_
          funext ⟨i, b⟩
          cases b with
          | false => rfl
          | true => rfl) }
  have hproj : (uniformOracle (Lbl × Fin κ × Bool) (VEncRange q κ)).map
      (fun f => (fun i => (f (lbl, i, false)).1, fun i => (f (lbl, i, true)).1)) =
      PMF.uniformOfFintype ((Fin κ → ZMod q) × (Fin κ → ZMod q)) := by
    rw [uniformOracle, show (fun f : Lbl × Fin κ × Bool → VEncRange q κ =>
          (fun i => (f (lbl, i, false)).1, fun i => (f (lbl, i, true)).1)) =
        (Prod.fst ∘ splitRng) ∘ (fun f p => f (emb p)) from rfl,
      ← PMF.map_comp, Probability.PMF.uniformOfFintype_pi_map_comp_embedding emb,
      ← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv splitRng,
      Probability.PMF.uniformOfFintype_prod_map_fst]
  have hstep : (uniformOracle (Lbl × Fin κ × Bool) (VEncRange q κ)).bind (fun f =>
        k (fun i => w0 i + (f (lbl, i, false)).1)
          (fun i => (w - w0 i) + (f (lbl, i, true)).1)) =
      (PMF.uniformOfFintype ((Fin κ → ZMod q) × (Fin κ → ZMod q))).bind fun p =>
        k (fun i => w0 i + p.1 i) (fun i => (w - w0 i) + p.2 i) := by
    rw [← hproj, PMF.bind_map]
    rfl
  rw [hstep, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp_rw [PMF.bind_map, Function.comp_def]
  refine (Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addLeft w0)
    (fun u0 => (PMF.uniformOfFintype (Fin κ → ZMod q)).bind fun x =>
      k u0 (fun i => (w - w0 i) + x i))).trans ?_
  refine congrArg (PMF.bind _) (funext fun u0 => ?_)
  exact Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addLeft (fun i => w - w0 i)) (k u0)

private theorem run_saltedVEncRealLoop_extend (g : G) (selLbl : Req → Lbl)
    (selWitness : Req → ZMod q) (a : Salt) (skT : ZMod q) (w0 r0 r1 : Fin κ → ZMod q)
    (B : VEncOnline Salt G Lbl State Req q κ)
    (H : VEncDomain Salt G Lbl q κ → VEncRange q κ)
    (f : Lbl × Fin κ × Bool → VEncRange q κ) :
    (saltedVEncRealLoop g selLbl selWitness a skT w0 r0 r1 B).run
        (fun d => pure (Function.extend (branchKey g a skT r0 r1) f H d)) =
      (secCoreLoop g selLbl selWitness a (skT • g) r0 r1 w0 f B).run
        (fun d => pure (Function.extend (branchKey g a skT r0 r1) f H d)) := by
  have he := branchKey_injective (Lbl := Lbl) g a skT r0 r1
  simp only [saltedVEncRealLoop, secCoreLoop, run_bind]
  refine congrArg (_ >>= ·) (funext fun
    | .guess _ => rfl
    | .challenge req st => by
      simp only [run_bind, run_queryFin, pure_bind]
      simp_rw [show ∀ i, Function.extend (branchKey g a skT r0 r1) f H
          (a, .enc (skT • g) (r0 i • g) (r0 i • (skT • g)) (selLbl req) i false) =
          f (selLbl req, i, false) from fun i => he.extend_apply f H (selLbl req, i, false),
        show ∀ i, Function.extend (branchKey g a skT r0 r1) f H
          (a, .enc (skT • g) (r1 i • g) (r1 i • (skT • g)) (selLbl req) i true) =
          f (selLbl req, i, true) from fun i => he.extend_apply f H (selLbl req, i, true)]
      rfl)

private theorem unif_bind_secCoreLoop [Fintype Lbl] [DecidableEq Lbl] [NeZero q]
    (g : G) (selLbl : Req → Lbl) (selWitness : Req → ZMod q)
    (a : Salt) (skT : ZMod q) (w0 r0 r1 : Fin κ → ZMod q)
    (B : VEncOnline Salt G Lbl State Req q κ)
    (H : VEncDomain Salt G Lbl q κ → VEncRange q κ) :
    ((uniformOracle (Lbl × Fin κ × Bool) (VEncRange q κ)).bind fun f =>
      ProbComp.eval ((secCoreLoop g selLbl selWitness a (skT • g) r0 r1 w0 f B).run
        fun d => pure (H d))) =
    ProbComp.eval ((saltedVEncRandLoop g a skT r0 r1 B).run fun d => pure (H d)) := by
  simp only [secCoreLoop, saltedVEncRandLoop, run_bind, ProbComp.eval_bind]
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind _) (funext fun
    | .guess _ => by simp [run_pure, ProbComp.eval_pure, PMF.bind_const]
    | .challenge req st => by
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
      exact uniformOracle_bind_branchMasks (selLbl req) (selWitness req) w0 fun u0 u1 =>
        (ProbComp.eval ((B ⟨a, skT • g, some (st,
          ⟨fun i => ⟨r0 i • g, u0 i⟩, fun i => ⟨r1 i • g, u1 i⟩⟩)⟩).run
            fun d => pure (H d))).bind fun r =>
          ProbComp.eval (((match r with | .guess b => pure b | .challenge _ _ => pure false) :
            ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) Bool).run
              fun d => pure (H d)))

private theorem unif_bind_trace_secCoreLoop [Fintype Lbl] [DecidableEq Lbl] [NeZero q]
    (g : G) (selLbl : Req → Lbl) (selWitness : Req → ZMod q)
    (a : Salt) (pkT : G) (w0 r0 r1 : Fin κ → ZMod q)
    (B : VEncOnline Salt G Lbl State Req q κ)
    (H : VEncDomain Salt G Lbl q κ → VEncRange q κ) :
    ((uniformOracle (Lbl × Fin κ × Bool) (VEncRange q κ)).bind fun f =>
      (ProbComp.eval (((ProbOracleComp.simulateState (vencTrace Salt G Lbl q κ)
        (secCoreLoop g selLbl selWitness a pkT r0 r1 w0 f B)).run []).run
          fun d => pure (H d))).map Prod.snd) =
    ProbComp.eval ((twoStageVEncLog g a pkT r0 r1 B).run fun d => pure (H d)) := by
  simp only [secCoreLoop, twoStageVEncLog, simulateState_bind, StateT.run_bind, run_bind,
    ProbComp.eval_bind, PMF.map_bind]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun p => ?_)
  cases p.1 with
  | guess _ => simp [simulateState_pure, StateT.run_pure, run_pure, ProbComp.eval_pure]
  | challenge req st =>
    have hs2 (ct : VEncCiphertext G q κ) :
        (ProbComp.eval (((ProbOracleComp.simulateState (vencTrace Salt G Lbl q κ)
          (B ⟨a, pkT, some (st, ct)⟩ >>= fun r => match r with
            | .guess b => pure b | .challenge _ _ => pure false)).run p.2).run
              fun d => pure (H d))).map Prod.snd =
        (ProbComp.eval (((ProbOracleComp.simulateState (vencTrace Salt G Lbl q κ)
          (B ⟨a, pkT, some (st, ct)⟩)).run p.2).run fun d => pure (H d))).bind
            (fun q2 => PMF.pure q2.2) := by
      simp only [simulateState_bind, StateT.run_bind, run_bind, ProbComp.eval_bind, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun q2 => by
        cases q2.1
        · simp [simulateState_pure, StateT.run_pure, run_pure, ProbComp.eval_pure]
        · simp [simulateState_pure, StateT.run_pure, run_pure, ProbComp.eval_pure])
    simp_rw [hs2]
    simp only [run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    exact uniformOracle_bind_branchMasks (selLbl req) (selWitness req) w0 fun u0 u1 =>
      (ProbComp.eval (((ProbOracleComp.simulateState (vencTrace Salt G Lbl q κ)
        (B ⟨a, pkT, some (st,
          ⟨fun i => ⟨r0 i • g, u0 i⟩, fun i => ⟨r1 i • g, u1 i⟩⟩)⟩)).run p.2).run
            fun d => pure (H d))).bind fun q2 => PMF.pure q2.2

private theorem toOuterMeasure_le_mul_of_toReal {α β : Type} (μ : PMF α) (ν : PMF β)
    (E : Set α) (b : β) {c : ℕ}
    (h : (μ.toOuterMeasure E).toReal ≤ (c : ℝ) * (ν b).toReal) :
    μ.toOuterMeasure E ≤ (c : ℝ≥0∞) * ν b := by
  have h1 : μ.toOuterMeasure Set.univ = 1 := by simp [PMF.toOuterMeasure_apply]
  have hnt : μ.toOuterMeasure E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((μ.toOuterMeasure.mono (Set.subset_univ E)).trans_eq h1)
  rw [← ENNReal.ofReal_toReal hnt]
  exact (ENNReal.ofReal_le_ofReal h).trans_eq (by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg c), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)])

/-- Per-sample real-vs-random `BF-ROM` distinguishing bound on any sample whose `2 * kappa * |Lbl|`
branch oracle keys avoid `O.fixed`. -/
public theorem bfrom_unfixed_sel_rand_le [Fintype Salt] [DecidableEq Salt] [Fintype G]
    [DecidableEq G] [Fintype Lbl] [DecidableEq Lbl] [NeZero q] {P T : ℕ} (g : G)
    (selLbl : Req → Lbl) (selWitness : Req → ZMod q)
    (O : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) P)
    {B : VEncOnline Salt G Lbl State Req q κ} (hB : ∀ c, (B c).IsQueryBounded T)
    (s : VEncSecSample Salt q κ) (w0 : Fin κ → ZMod q)
    (hfree : ∀ x : Lbl × Fin κ × Bool,
      branchKey g s.salt s.skT (fun i => s.rStar + s.a0 i) (fun i => s.rStar + s.a1 i) x ∉
        O.fixed) :
    (Game.advantage
      (evalAgainstOracle O.toPMF (saltedVEncRealLoop g selLbl selWitness s.salt s.skT w0
        (fun i => s.rStar + s.a0 i) (fun i => s.rStar + s.a1 i) B))
      (evalAgainstOracle O.toPMF (saltedVEncRandLoop g s.salt s.skT
        (fun i => s.rStar + s.a0 i) (fun i => s.rStar + s.a1 i) B)) : ℝ) ≤
    2 * (T : ℝ) *
      Pr[evalAgainstOracle O.toPMF
        ((fun w => decide (w = (s.rStar * s.skT) • g)) <$> cdhShiftExperiment g T B s)] := by
  let r0 := fun i => s.rStar + s.a0 i
  let r1 := fun i => s.rStar + s.a1 i
  let e := branchKey (Lbl := Lbl) g s.salt s.skT r0 r1
  let U := uniformOracle (Lbl × Fin κ × Bool) (VEncRange q κ)
  let loop f := secCoreLoop g selLbl selWitness s.salt (s.skT • g) r0 r1 w0 f B
  let o (K : VEncDomain Salt G Lbl q κ → VEncRange q κ) d := (pure (K d) : ProbComp _)
  rw [← ENNReal.coe_toReal]
  refine (ENNReal.toReal_mono
    (b := ((2 * T : ℕ) : ℝ≥0∞) * (evalAgainstOracle O.toPMF
      ((fun w => decide (w = (s.rStar * s.skT) • g)) <$> cdhShiftExperiment g T B s)) true)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) ?_).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_ofNat])
  rw [show evalAgainstOracle O.toPMF
        (saltedVEncRealLoop g selLbl selWitness s.salt s.skT w0 r0 r1 B) =
      O.toPMF.bind fun H => U.bind fun f =>
        ProbComp.eval ((loop f).run (o (Function.extend e f H))) by
    rw [evalAgainstOracle, ← O.toPMF_bind_bind_extend (branchKey_injective g _ _ _ _) hfree]
    exact congrArg (PMF.bind O.toPMF) (funext fun H => congrArg (PMF.bind U) (funext fun f =>
      congrArg ProbComp.eval
        (run_saltedVEncRealLoop_extend g selLbl selWitness _ _ w0 r0 r1 B H f))),
    evalAgainstOracle]
  simp_rw [show ∀ H, ProbComp.eval ((saltedVEncRandLoop g s.salt s.skT (fun i => s.rStar + s.a0 i)
      (fun i => s.rStar + s.a1 i) B).run fun d => pure (H d)) =
      U.bind fun f => ProbComp.eval ((loop f).run (o H)) from
    fun H => (unif_bind_secCoreLoop g selLbl selWitness s.salt s.skT w0 r0 r1 B H).symm]
  refine (Game.coe_advantage_bind_le_tsum O.toPMF _ _).trans <|
    (tsum_le_tsum fun H => mul_le_mul_right ?_ _).trans_eq (by
      simp only [evalAgainstOracle, run_map, ProbComp.eval_map, PMF.bind_apply,
        ← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ => mul_left_comm _ _ _)
  refine (Game.coe_advantage_bind_le_tsum U _ _).trans <| le_trans ?_
    (toOuterMeasure_le_mul_of_toReal _ _ _ true
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using prob_branchHit_le_cdhShift g s H hB))
  rw [← unif_bind_trace_secCoreLoop g selLbl selWitness s.salt (s.skT • g) w0 r0 r1 B H,
    PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun f => mul_le_mul_right ?_ _
  have hc := ((OracleComp.identicalUntilBad_traceHandler (fun d => PMF.pure (H d))
    (fun d => PMF.pure (Function.extend e f H d)) (fun d _ => [d])
    (fun l => ∃ d ∈ l, isBranchHit g s.salt s.skT r0 r1 d = true)
    (fun hsub ⟨d, hd, hhit⟩ => ⟨d, hsub hd, hhit⟩) fun d _ hd => by
      rw [Function.extend_apply' _ _ _
        (not_exists_branchKey_of_isBranchHit_false g _ _ _ _ d
          (Bool.eq_false_iff.mpr fun ht => hd ⟨d, List.mem_singleton_self d, ht⟩))]
    ).probOracleComp.closeTo_run (loop f) []).map Prod.fst
  simp only [runWith_traceHandler_map_fst, interpret_pure_eq_eval_run] at hc
  rw [Game.closeTo_iff_coe_advantage_le, Game.advantage_comm] at hc
  rw [PMF.toOuterMeasure_map_apply]
  exact hc.trans_eq (by
    rw [← eval_run_vencTrace H (loop f) []]
    rfl)

end TraceCore

end Cslib.Crypto.AIROM.SaltedVerifiableEnc
