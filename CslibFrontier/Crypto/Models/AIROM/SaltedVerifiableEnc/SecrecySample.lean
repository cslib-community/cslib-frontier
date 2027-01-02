/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Games
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.PMF.UniformIndex
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Coupled Challenge Samples and Trace Extraction for Salted Verifiable Encryption

This internal support module defines the random-self-reducible challenge sample `VEncSecSample`,
the injective branch-mask key embedding `branchKey`, the two-stage query-logging trace
`twoStageVEncLog`, and the per-sample `CDH` extraction experiment `cdhShiftExperiment` shared by
`CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.SecrecyTrace` and
`CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.SecrecyBFROM`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.VEncSecSample`: coupled challenge sample.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.branchKey`: injective branch-mask oracle embedding.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.isBranchHit`: branch-hit predicate on oracle queries.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.twoStageVEncLog`: two-stage trace matching `vencToCDH`.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.cdhShiftExperiment`: per-sample `CDH` experiment.

## Main results

* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.uniformOfFintype_vencSecSample_bind`: expands the uniform
  measure on `VEncSecSample` into nested uniform binds.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.prob_branchHit_le_cdhShift`: any branch-key query in
  `twoStageVEncLog` yields a `2 * T`-scaled `CDH` extraction bound in `cdhShiftExperiment`.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.eval_extractCDH_eq_avg`: expresses
  `saltedVEncExtractCDHGame` as the uniform average of `cdhShiftExperiment` over `VEncSecSample`.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableEnc

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal Probability

/-! ### Challenge Samples and Branch Embedding -/

/-- Coupled challenge sample `(salt, skT, rStar, a0, a1)` for random-self-reducible `CDH`
embedding across all `2 * kappa` branches. -/
public structure VEncSecSample (Salt : Type) (q κ : ℕ) where
  /-- Public salt. -/
  salt : Salt
  /-- Trustee secret key `skT`. -/
  skT : ZMod q
  /-- Base `CDH` challenge exponent `rStar`. -/
  rStar : ZMod q
  /-- Left-branch shifts `a0 i` (`r0 i = rStar + a0 i`). -/
  a0 : Fin κ → ZMod q
  /-- Right-branch shifts `a1 i` (`r1 i = rStar + a1 i`). -/
  a1 : Fin κ → ZMod q

/-- Equivalence between `VEncSecSample` and a nested product. -/
private def vencSecSampleEquiv (Salt : Type) (q κ : ℕ) :
    VEncSecSample Salt q κ ≃
      Salt × ZMod q × ZMod q × (Fin κ → ZMod q) × (Fin κ → ZMod q) where
  toFun s := (s.salt, s.skT, s.rStar, s.a0, s.a1)
  invFun
    | (a, skT, rStar, a0, a1) => ⟨a, skT, rStar, a0, a1⟩
  left_inv _ := rfl
  right_inv _ := rfl

public instance {Salt : Type} {q κ : ℕ} [Fintype Salt] [NeZero q] :
    Fintype (VEncSecSample Salt q κ) :=
  Fintype.ofEquiv (Salt × ZMod q × ZMod q × (Fin κ → ZMod q) × (Fin κ → ZMod q))
    ⟨fun | (a, skT, rStar, a0, a1) => ⟨a, skT, rStar, a0, a1⟩,
      fun s => (s.salt, s.skT, s.rStar, s.a0, s.a1), fun _ => rfl, fun _ => rfl⟩

public instance {Salt : Type} {q κ : ℕ} [Nonempty Salt] :
    Nonempty (VEncSecSample Salt q κ) :=
  ⟨⟨Classical.arbitrary Salt, 0, 0, fun _ => 0, fun _ => 0⟩⟩

/-- Expand a uniform draw of `VEncSecSample` into five nested uniform draws. -/
public theorem uniformOfFintype_vencSecSample_bind {Salt α : Type} {q κ : ℕ}
    [Fintype Salt] [Nonempty Salt] [NeZero q] (k : VEncSecSample Salt q κ → PMF α) :
    (PMF.uniformOfFintype (VEncSecSample Salt q κ)).bind k =
      (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun skT =>
          (PMF.uniformOfFintype (ZMod q)).bind fun rStar =>
            (PMF.uniformOfFintype (Fin κ → ZMod q)).bind fun a0 =>
              (PMF.uniformOfFintype (Fin κ → ZMod q)).bind fun a1 =>
                k ⟨a, skT, rStar, a0, a1⟩ := by
  rw [← Probability.PMF.uniformOfFintype_map_equiv (vencSecSampleEquiv Salt q κ).symm,
    PMF.bind_map, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_map, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun skT => ?_)
  rw [PMF.bind_map, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun rStar => ?_)
  rw [PMF.bind_map, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun a0 => ?_)
  rw [PMF.bind_map]
  rfl

section SampleCore

variable {Salt G Lbl State Req : Type} {q κ : ℕ} [AddCommGroup G] [Module (ZMod q) G]

/-- Map `(lbl, slot, branch)` to the encryption-mask oracle point for `(a, skT, r0, r1)`. -/
@[expose] public def branchKey (g : G) (a : Salt) (skT : ZMod q) (r0 r1 : Fin κ → ZMod q)
    (x : Lbl × Fin κ × Bool) : VEncDomain Salt G Lbl q κ :=
  match x with
  | (lbl, i, b) =>
    let r := if b then r1 i else r0 i
    (a, .enc (skT • g) (r • g) (r • (skT • g)) lbl i b)

/-- `branchKey` is injective in `(lbl, slot, branch)`. -/
public theorem branchKey_injective (g : G) (a : Salt) (skT : ZMod q) (r0 r1 : Fin κ → ZMod q) :
    Function.Injective (branchKey (Lbl := Lbl) g a skT r0 r1) := by
  intro ⟨l1, i1, b1⟩ ⟨l2, i2, b2⟩ h
  simp only [branchKey, Prod.mk.injEq, VEncTag.enc.injEq] at h
  obtain ⟨-, -, -, -, hl, hi, hb⟩ := h
  exact Prod.ext hl (Prod.ext hi hb)

/-- Boolean predicate checking whether an oracle query hits any challenge branch key. -/
@[expose] public def isBranchHit [DecidableEq Salt] [DecidableEq G] (g : G) (a : Salt)
    (skT : ZMod q) (r0 r1 : Fin κ → ZMod q) (d : VEncDomain Salt G Lbl q κ) : Bool :=
  match d with
  | (a', .enc pk' eph' dh' _ i b) =>
    let r := if b then r1 i else r0 i
    decide (a' = a ∧ pk' = skT • g ∧ eph' = r • g ∧ dh' = r • (skT • g))
  | (_, .proof _ _ _ _) => false

/-- Any domain point with `isBranchHit = false` lies outside the range of `branchKey`. -/
public theorem not_exists_branchKey_of_isBranchHit_false [DecidableEq Salt] [DecidableEq G]
    (g : G) (a : Salt) (skT : ZMod q) (r0 r1 : Fin κ → ZMod q) (d : VEncDomain Salt G Lbl q κ)
    (hf : isBranchHit g a skT r0 r1 d = false) :
    ¬ ∃ x : Lbl × Fin κ × Bool, branchKey g a skT r0 r1 x = d := by
  rintro ⟨⟨lbl, i, b⟩, rfl⟩
  simp [isBranchHit, branchKey] at hf

/-- Trace handler recording every queried `VEncDomain` point. -/
public abbrev vencTrace (Salt G Lbl : Type) (q κ : ℕ) :=
  OracleComp.traceHandler
    (ProbOracleComp.query (spec := fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ))
    (fun d _ => [d])

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- Bridge `simulateState (vencTrace ...)` to `ProbOracleComp.runWith` on `traceHandler`. -/
public theorem eval_run_vencTrace {α : Type}
    (H : VEncDomain Salt G Lbl q κ → VEncRange q κ)
    (p : ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) α)
    (init : List (VEncDomain Salt G Lbl q κ)) :
    ProbComp.eval
        (((ProbOracleComp.simulateState (vencTrace Salt G Lbl q κ) p).run init).run
          fun d => pure (H d)) =
      ProbOracleComp.runWith
        (OracleComp.traceHandler (fun d => PMF.pure (H d)) (fun d _ => [d])) p init := by
  rw [← ProbOracleComp.interpret_pure_eq_eval_run,
    ProbOracleComp.interpret_simulateState_traceHandler]
  simp only [ProbOracleComp.query, OracleComp.interpret_query]

/-- Two-stage query-logging execution matching the trace phase of `vencToCDH`. -/
@[expose] public noncomputable def twoStageVEncLog [NeZero q] (g : G) (a : Salt) (pkT : G)
    (r0 r1 : Fin κ → ZMod q) (B : VEncOnline Salt G Lbl State Req q κ) :
    ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ)
      (List (VEncDomain Salt G Lbl q κ)) :=
  (ProbOracleComp.simulateState (vencTrace Salt G Lbl q κ) (B ⟨a, pkT, none⟩)).run [] >>=
    fun (res1, l1) =>
      match res1 with
      | .guess _ => pure l1
      | .challenge _ st => do
        let u0 ← ProbOracleComp.sample ($ᵗ (Fin κ → ZMod q))
        let u1 ← ProbOracleComp.sample ($ᵗ (Fin κ → ZMod q))
        let ct : VEncCiphertext G q κ :=
          { left := fun i => ⟨r0 i • g, u0 i⟩
            right := fun i => ⟨r1 i • g, u1 i⟩ }
        let (_, l2) ←
          (ProbOracleComp.simulateState (vencTrace Salt G Lbl q κ)
            (B ⟨a, pkT, some (st, ct)⟩)).run l1
        pure l2

/-- Per-sample `CDH` extraction experiment matching `vencToCDH` at fixed shifts `(a0, a1)`. -/
@[expose] public noncomputable def cdhShiftExperiment [NeZero q] (g : G) (T : ℕ)
    (B : VEncOnline Salt G Lbl State Req q κ) (s : VEncSecSample Salt q κ) :
    ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) G :=
  match T with
  | 0 => pure 0
  | t + 1 =>
    let r0 := fun i => s.rStar + s.a0 i
    let r1 := fun i => s.rStar + s.a1 i
    let pkT := s.skT • g
    twoStageVEncLog g s.salt pkT r0 r1 B >>= fun log =>
      ProbOracleComp.sample ($ᵗ Fin (2 * t + 2)) >>= fun idx =>
        let cands := log.map fun (_, tag) =>
          match tag with
          | .enc _ _ dh _ i b => dh - (if b then s.a1 i else s.a0 i) • pkT
          | .proof _ _ _ _ => 0
        pure (cands.getD idx.val 0)

private theorem length_twoStageVEncLog_le [NeZero q] {T : ℕ} (g : G) (a : Salt) (pkT : G)
    (r0 r1 : Fin κ → ZMod q) (H : VEncDomain Salt G Lbl q κ → VEncRange q κ)
    {B : VEncOnline Salt G Lbl State Req q κ} (hB : ∀ c, (B c).IsQueryBounded T)
    {l : List (VEncDomain Salt G Lbl q κ)}
    (hl : l ∈ (ProbComp.eval ((twoStageVEncLog g a pkT r0 r1 B).run fun d => pure (H d))).support) :
    l.length ≤ 2 * T := by
  unfold twoStageVEncLog at hl
  rw [run_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hl
  obtain ⟨⟨res1, l1⟩, h1, h2⟩ := hl
  rw [eval_run_vencTrace] at h1
  have hl1 : l1.length ≤ T := by
    simpa only [List.length_nil, zero_add] using
      length_le_of_mem_support_runWith_traceHandler (hB ⟨a, pkT, none⟩) _ _ (fun _ _ => le_rfl) h1
  cases res1 with
  | guess _ =>
    simp only [run_pure, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h2
    subst h2
    omega
  | challenge _ st =>
    rw [run_bind, run_sample, ProbComp.eval_bind, PMF.mem_support_bind_iff] at h2
    obtain ⟨u0, -, h3⟩ := h2
    rw [run_bind, run_sample, ProbComp.eval_bind, PMF.mem_support_bind_iff] at h3
    obtain ⟨u1, -, h4⟩ := h3
    rw [run_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at h4
    obtain ⟨⟨_, l2⟩, h5, h6⟩ := h4
    rw [eval_run_vencTrace] at h5
    have hl2 := length_le_of_mem_support_runWith_traceHandler (hB _) _ _ (fun _ _ => le_rfl) h5
    simp only [run_pure, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h6
    subst h6
    omega

/-- Any branch-key hit in `twoStageVEncLog` implies a `2 * T`-scaled `CDH` extraction bound in
`cdhShiftExperiment`. -/
public theorem prob_branchHit_le_cdhShift [DecidableEq Salt] [DecidableEq G] [NeZero q] {T : ℕ}
    (g : G) (s : VEncSecSample Salt q κ)
    (H : VEncDomain Salt G Lbl q κ → VEncRange q κ)
    {B : VEncOnline Salt G Lbl State Req q κ} (hB : ∀ c, (B c).IsQueryBounded T) :
    let r0 := fun i => s.rStar + s.a0 i
    let r1 := fun i => s.rStar + s.a1 i
    Pr[ProbComp.eval ((twoStageVEncLog g s.salt (s.skT • g) r0 r1 B).run
        fun d => pure (H d)),
      {l | ∃ d ∈ l, isBranchHit g s.salt s.skT r0 r1 d = true}] ≤
    2 * (T : ℝ) *
      Pr[(fun w' => decide (w' = (s.rStar * s.skT) • g)) <$>
        (cdhShiftExperiment g T B s).run fun d => pure (H d)] := by
  classical
  intro r0 r1
  refine (ENNReal.toReal_mono (b := ((2 * T : ℕ) : ℝ≥0∞) *
      (ProbComp.eval ((cdhShiftExperiment g T B s).run fun d => pure (H d))).map
        (fun w' => decide (w' = (s.rStar * s.skT) • g)) true)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) ?_).trans_eq
    (by rw [ProbComp.eval_map, ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_mul,
      Nat.cast_ofNat])
  cases T with
  | zero =>
    refine ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr <|
      Set.disjoint_left.mpr fun l hl hm => ?_).le.trans zero_le
    obtain ⟨d, hd, _⟩ := hm
    exact List.not_mem_nil (List.length_eq_zero_iff.mp
      (Nat.le_zero.mp (length_twoStageVEncLog_le g _ _ r0 r1 H hB hl)) ▸ hd)
  | succ t =>
    rw [← Probability.PMF.bind_pure_decide_apply_true, cdhShiftExperiment, run_bind,
      ProbComp.eval_bind, PMF.map_bind]
    refine Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun l hl => ?_
    by_cases hm : ∃ d ∈ l, isBranchHit g s.salt s.skT r0 r1 d = true
    · obtain ⟨d, hd, hhit⟩ := hm
      let extract : VEncDomain Salt G Lbl q κ → G := fun (_, tag) => match tag with
        | .enc _ _ dh _ i b => dh - (if b then s.a1 i else s.a0 i) • (s.skT • g)
        | .proof _ _ _ _ => 0
      have hcand : (s.rStar * s.skT) • g ∈ (l.map extract).take (2 * t + 2) := by
        rw [List.take_of_length_le (by
          simpa only [List.length_map] using
            (length_twoStageVEncLog_le g _ _ r0 r1 H hB hl).trans (by omega))]
        refine List.mem_map.mpr ⟨d, hd, ?_⟩
        rcases d with ⟨_, tag⟩
        cases tag with
        | proof _ _ _ _ => simp [isBranchHit] at hhit
        | enc _ _ _ _ i b =>
          have hbr : (if b then r1 i else r0 i) = s.rStar + (if b then s.a1 i else s.a0 i) := by
            cases b <;> rfl
          simp only [isBranchHit, decide_eq_true_eq] at hhit
          obtain ⟨-, -, -, hdh⟩ := hhit
          dsimp only [extract]
          rw [hdh, hbr, add_smul, add_sub_cancel_right, ← mul_smul]
      simp only [show ∃ d ∈ l, isBranchHit g s.salt s.skT r0 r1 d = true from ⟨d, hd, hhit⟩,
        decide_true, PMF.pure_apply_self, run_bind, run_sample, run_pure, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind, pmf_norm]
      change _ ≤ _ * (((PMF.uniformOfFintype (Fin (2 * t + 2))).bind
        ((fun w' => PMF.pure (decide (w' = (s.rStar * s.skT) • g))) ∘
          fun idx : Fin (2 * t + 2) => (l.map extract).getD idx.val 0)) true)
      rw [← PMF.bind_map, Probability.PMF.bind_pure_decide_eq_apply_true']
      exact (ENNReal.mul_inv_cancel (by simp : ((2 * t + 2 : ℕ) : ℝ≥0∞) ≠ 0)
        (ENNReal.natCast_ne_top _)).symm.le.trans <|
          mul_le_mul' (by norm_cast) (Probability.PMF.inv_le_map_uniformOfFintype_getD 0 hcand)
    · simp [hm]

/-- Expand `saltedVEncExtractCDHGame` as a uniform average over coupled samples `VEncSecSample`. -/
public theorem eval_extractCDH_eq_avg [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] [Fintype Lbl] [DecidableEq Lbl] [NeZero q] {P t : ℕ}
    (g : G) (O : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) P)
    (B : VEncOnline Salt G Lbl State Req q κ) :
    saltedVEncExtractCDHGame g (t + 1) O B =
      (PMF.uniformOfFintype (VEncSecSample Salt q κ)).bind fun s =>
        evalAgainstOracle O.toPMF
          ((fun w => decide (w = (s.rStar * s.skT) • g)) <$> cdhShiftExperiment g (t + 1) B s) := by
  have hbody (a : Salt) (skT rStar : ZMod q) :
      ((fun w => decide (w = (rStar * skT) • g)) <$> vencToCDH g (t + 1) B
        ⟨a, skT • g, rStar • g⟩) =
      ProbOracleComp.sample ($ᵗ (Fin κ → ZMod q)) >>= fun a0 =>
        ProbOracleComp.sample ($ᵗ (Fin κ → ZMod q)) >>= fun a1 =>
          (fun w => decide (w = (rStar * skT) • g)) <$>
            cdhShiftExperiment g (t + 1) B ⟨a, skT, rStar, a0, a1⟩ := by
    simp only [vencToCDH, cdhShiftExperiment, twoStageVEncLog, vencTrace, map_bind, map_pure,
      add_smul]
    rfl
  have hinner (H : VEncDomain Salt G Lbl q κ → VEncRange q κ) :
      ProbComp.eval ((saltedVEncCDHExp g (vencToCDH g (t + 1) B)).run fun d => pure (H d)) =
      (PMF.uniformOfFintype (VEncSecSample Salt q κ)).bind fun s =>
        ProbComp.eval (((fun w => decide (w = (s.rStar * s.skT) • g)) <$>
          cdhShiftExperiment g (t + 1) B s).run fun d => pure (H d)) := by
    rw [saltedVEncCDHExp, uniformOfFintype_vencSecSample_bind]
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun skT =>
      congrArg (PMF.bind _) (funext fun rStar => ?_)))
    have hdec : (ProbComp.eval ((vencToCDH g (t + 1) B ⟨a, skT • g, rStar • g⟩).run
          fun d => pure (H d))).bind (fun dh => ProbComp.eval ((pure
            (@decide (dh = (rStar * skT) • g) (Classical.propDecidable _)) :
              ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) Bool).run
            fun d => pure (H d))) =
        ProbComp.eval (((fun w => decide (w = (rStar * skT) • g)) <$>
          vencToCDH g (t + 1) B ⟨a, skT • g, rStar • g⟩).run fun d => pure (H d)) := by
      rw [run_map, ProbComp.eval_map, PMF.map]
      refine congrArg (PMF.bind _) (funext fun dh => ?_)
      simp only [run_pure, ProbComp.eval_pure, Function.comp_def]
      exact congrArg PMF.pure (decide_eq_decide.mpr Iff.rfl)
    rw [hdec, hbody, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    exact congrArg (PMF.bind _) (funext fun _ => by
      rw [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform])
  simp only [saltedVEncExtractCDHGame, bfromGame, evalAgainstOracle]
  exact (congrArg (O.toPMF.bind ·) (funext hinner)).trans (PMF.bind_comm ..)

private example :
    let B : VEncOnline Unit (ZMod 2) Unit Unit Unit 2 1 := fun _ => pure (.guess false)
    let s : VEncSecSample Unit 2 1 := ⟨(), 0, 0, fun _ => 0, fun _ => 0⟩
    Pr[(fun w => decide (w = (0 : ZMod 2))) <$>
      (cdhShiftExperiment (1 : ZMod 2) 0 B s).run fun _ => pure (0, fun _ => false)] = 1 := by
  simp [cdhShiftExperiment]

end SampleCore

end Cslib.Crypto.AIROM.SaltedVerifiableEnc
