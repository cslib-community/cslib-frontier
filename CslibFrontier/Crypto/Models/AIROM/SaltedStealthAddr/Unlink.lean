/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedStealthAddr.Defs
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformIndex
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# BF-ROM Recipient Unlinkability Bounds for Salted Dual-Key Stealth Addresses

This module proves concrete `(P, T)`-`BF-ROM` recipient unlinkability bounds (real stealth address
`B + H(a, r * V) * g` vs. fresh uniform group element `P <- G`):

* `bfrom_saltedStealthUnlink_le`: reduces `(P, T)`-`BF-ROM` unlinkability to the query-extraction
  `CDH` target game `saltedStealthCDHGame` with bound
  `P / (|Salt| * (|F| - 1)) + T * Pr[saltedStealthCDHGame]`.
* `bfrom_saltedStealthDDHRand_rand_le`: unconditionally bounds `saltedStealthDDHRandExp` vs.
  `saltedStealthRandExp` by `P / (|Salt| * |G|) + T / |G|`.
* `bfrom_saltedStealthUnlink_of_ddh_le`: triangle-inequality corollary conditional on a `DDH` hop.

**Scope disclosure (#25914):** `bfrom_saltedStealthUnlink_le` and
`bfrom_saltedStealthUnlink_of_ddh_le` are intermediate reduction steps whose hypotheses bound the
proof-built target games (`saltedStealthCDHGame`, `saltedStealthDDHRandExp`) directly without an
adversary efficiency class or reduction efficiency certificate.
-/

namespace Cslib.Crypto.AIROM.SaltedStealthAddr

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal Probability

/-! ### Shared Fixed-Oracle Averaging Helpers -/

section SharedHelpers

variable {Salt F G : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module F G]

private structure Inst (Salt F : Type) [Field F] where
  salt : Salt
  viewSK : Fˣ
  spendSK : F
  ephemSK : Fˣ
  deriving DecidableEq

private def instEquiv : (Salt × Fˣ × F × Fˣ) ≃ Inst Salt F where
  toFun := fun (a, v, b, r) => ⟨a, v, b, r⟩
  invFun t := (t.salt, t.viewSK, t.spendSK, t.ephemSK)
  left_inv := fun (_, _, _, _) => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

private instance [Fintype Salt] : Fintype (Inst Salt F) :=
  Fintype.ofEquiv (Salt × Fˣ × F × Fˣ) instEquiv

private instance [Nonempty Salt] : Nonempty (Inst Salt F) :=
  ⟨⟨Classical.arbitrary Salt, 1, 0, 1⟩⟩

omit [AddCommGroup G] [Module F G] in
private theorem eval_sample4_avg [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] {P : ℕ}
    (O : BitFixingOracle (SaltedStealthDomain Salt G) F P)
    (loop : Salt → Fˣ → F → Fˣ → ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) Bool) :
    evalAgainstOracle O.toPMF (do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let v ← ProbOracleComp.sample ($ᵗ Fˣ)
      let b ← ProbOracleComp.sample ($ᵗ F)
      let r ← ProbOracleComp.sample ($ᵗ Fˣ)
      loop a v b r) =
    (PMF.uniformOfFintype (Inst Salt F)).bind fun t =>
      evalAgainstOracle O.toPMF (loop t.salt t.viewSK t.spendSK t.ephemSK) := by
  have hprod (H : SaltedStealthDomain Salt G → F) :
      ((PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype Fˣ).bind fun v =>
        (PMF.uniformOfFintype F).bind fun b => (PMF.uniformOfFintype Fˣ).bind fun r =>
          ProbComp.eval ((loop a v b r).run fun d => pure (H d))) =
      (PMF.uniformOfFintype (Inst Salt F)).bind fun t =>
        ProbComp.eval ((loop t.salt t.viewSK t.spendSK t.ephemSK).run fun d => pure (H d)) := by
    refine (congrArg _ (funext fun a => congrArg _ (funext fun v =>
      Probability.PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl (F × Fˣ))
        fun ⟨b, r⟩ => ProbComp.eval ((loop a v b r).run fun d => pure (H d))))).trans ?_
    refine (congrArg _ (funext fun a =>
      Probability.PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl (Fˣ × F × Fˣ))
        fun ⟨v, b, r⟩ => ProbComp.eval ((loop a v b r).run fun d => pure (H d)))).trans ?_
    exact Probability.PMF.uniformOfFintype_bind_bind_equiv (instEquiv (Salt := Salt) (F := F))
      fun t => ProbComp.eval ((loop t.salt t.viewSK t.spendSK t.ephemSK).run fun d => pure (H d))
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  exact (congrArg (O.toPMF.bind ·) (funext hprod)).trans (PMF.bind_comm ..)

omit [Fintype G] in
private theorem sum_fixed_mul_div_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] {P : ℕ}
    (g : G) (hg : Function.Injective fun k : F => k • g)
    (O : BitFixingOracle (SaltedStealthDomain Salt G) F P) :
    (∑ t : Inst Salt F,
      if (t.salt, ((t.ephemSK : F) * (t.viewSK : F)) • g) ∈ O.fixed then (1 : ℝ) else 0) /
        (Fintype.card (Inst Salt F) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * ((Fintype.card F - 1 : ℕ) : ℝ)) := by
  let f (v : Fˣ) (p : Salt × Fˣ) := (p.1, ((p.2 : F) * (v : F)) • g)
  let e : (Fˣ × F) × (Salt × Fˣ) ≃ Inst Salt F :=
    ⟨fun ((v, b), (a, r)) => ⟨a, v, b, r⟩, fun t => ((t.viewSK, t.spendSK), (t.salt, t.ephemSK)),
      fun ((_, _), (_, _)) => rfl, fun ⟨_, _, _, _⟩ => rfl⟩
  have hfib (v : Fˣ) : ∑ p : Salt × Fˣ, (if f v p ∈ O.fixed then (1 : ℝ) else 0) ≤ (P : ℝ) := by
    rw [Finset.sum_boole]
    exact_mod_cast (Finset.card_le_card_of_injOn (f v) (t := O.fixed)
      (s := Finset.univ.filter fun p => f v p ∈ O.fixed) (fun _ hp => (Finset.mem_filter.mp hp).2)
      fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => Prod.ext (congrArg (Prod.fst (α := Salt) (β := G)) h)
        (Units.ext (mul_right_cancel₀ (Units.ne_zero v)
          (hg (congrArg (Prod.snd (α := Salt) (β := G)) h))))).trans
      O.card_le
  rw [← Fintype.sum_equiv e (fun ((v, _), p) => if f v p ∈ O.fixed then (1 : ℝ) else 0) _
    (fun ((_, _), (_, _)) => rfl), Fintype.sum_prod_type, Fintype.card_congr e.symm,
    ← congrArg (Nat.cast (R := ℝ)) (Fintype.card_units F)]
  refine (div_le_div_of_nonneg_right
    (Finset.sum_le_sum (g := fun _ => (P : ℝ)) fun (v, _) _ => hfib v) (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  field_simp

private abbrev traceHandler (Salt F G : Type) :=
  OracleComp.traceHandler
    (ProbOracleComp.query (spec := fun _ : SaltedStealthDomain Salt G => F))
    (fun d _ => [d])

private noncomputable def traceLog {α : Type} (H : SaltedStealthDomain Salt G → F)
    (p : ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) α) :
    PMF (List (SaltedStealthDomain Salt G)) :=
  (ProbComp.eval (((ProbOracleComp.simulateState (traceHandler Salt F G) p).run []).run
    fun d => pure (H d))).map Prod.snd

omit [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Module F G] in
private theorem eval_run_trace {α : Type} (H : SaltedStealthDomain Salt G → F)
    (p : ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) α) :
    ProbComp.eval
        (((ProbOracleComp.simulateState (traceHandler Salt F G) p).run []).run
          fun d => pure (H d)) =
      ProbOracleComp.runWith
        (OracleComp.traceHandler (fun d => PMF.pure (H d)) (fun d _ => [d])) p [] := by
  rw [← ProbOracleComp.interpret_pure_eq_eval_run,
    ProbOracleComp.interpret_simulateState_traceHandler]
  simp only [ProbOracleComp.query, OracleComp.interpret_query]

omit [DecidableEq F] in
private theorem bfrom_unfixed_point_le [Fintype Salt] [DecidableEq Salt] {P : ℕ}
    (g : G) (hg : Function.Bijective fun k : F => k • g)
    (O : BitFixingOracle (SaltedStealthDomain Salt G) F P)
    (B : SaltedStealthUnlinkOnline Salt F G)
    (a : Salt) (v r : Fˣ) (b : F) (w : G) (hfix : (a, w) ∉ O.fixed) :
    (Game.advantage
      (evalAgainstOracle O.toPMF (do
        let h ← ProbOracleComp.query (a, w)
        B ⟨a, (v : F) • g, b • g, (r : F) • g, b • g + h • g⟩))
      (evalAgainstOracle O.toPMF (saltedStealthRandLoop g a v r b B)) : ℝ) ≤
    ((O.toPMF.bind fun H => (PMF.uniformOfFintype G).bind fun p =>
      traceLog H (B ⟨a, (v : F) • g, b • g, (r : F) • g, p⟩)).toOuterMeasure
        {l | (a, w) ∈ l}).toReal := by
  classical
  let qStar : SaltedStealthDomain Salt G := (a, w)
  let o (K : SaltedStealthDomain Salt G → F) d := (pure (K d) : ProbComp F)
  let adv p := B ⟨a, (v : F) • g, b • g, (r : F) • g, p⟩
  let e : F ≃ G := (Equiv.ofBijective (fun k : F => k • g) hg).trans (Equiv.addLeft (b • g))
  have hupd : evalAgainstOracle O.toPMF (do
      let h ← ProbOracleComp.query qStar
      adv (b • g + h • g)) =
    O.toPMF.bind fun H => (PMF.uniformOfFintype G).bind fun p =>
      ProbComp.eval ((adv p).run (o (Function.update H qStar (e.symm p)))) := by
    conv_lhs => rw [evalAgainstOracle, ← O.toPMF_bind_update_uniform hfix]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, run_bind, run_query, pure_bind, o]
    refine congrArg _ (funext fun H => ?_)
    have hmap : (PMF.uniformOfFintype F).map e = PMF.uniformOfFintype G :=
      Probability.PMF.uniformOfFintype_map_equiv e
    rw [← hmap, PMF.bind_map]
    refine congrArg _ (funext fun y => ?_)
    simp [qStar, e]
  have hrand : evalAgainstOracle O.toPMF (saltedStealthRandLoop g a v r b B) =
    O.toPMF.bind fun H => (PMF.uniformOfFintype G).bind fun p =>
      ProbComp.eval ((adv p).run (o H)) := by
    simp [evalAgainstOracle, saltedStealthRandLoop, run_bind, run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform, adv, o]
  rw [← ENNReal.coe_toReal]
  refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _) ?_
  rw [hupd, hrand]
  refine (Game.coe_advantage_bind_le_tsum O.toPMF _ _).trans ?_
  rw [PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun H => mul_le_mul_right ?_ _
  refine (Game.coe_advantage_bind_le_tsum (PMF.uniformOfFintype G) _ _).trans ?_
  rw [PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun p => mul_le_mul_right ?_ _
  have hc := ((OracleComp.identicalUntilBad_traceHandler (fun d => PMF.pure (H d))
    (fun d => PMF.pure (Function.update H qStar (e.symm p) d)) (fun d _ => [d]) (qStar ∈ ·)
    (fun hsub hm => hsub hm) fun d _ hd => by
      simp [Function.update_of_ne (Ne.symm (by simpa using hd))]
    ).probOracleComp.closeTo_run (adv p) []).map Prod.fst
  simp only [runWith_traceHandler_map_fst, interpret_pure_eq_eval_run] at hc
  have hadv := Game.coe_advantage_map_le_of_closeTo hc.symm id
  simp only [PMF.map_id] at hadv
  exact hadv.trans_eq (by
    rw [← eval_run_trace H (adv p), traceLog, PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq])

omit [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Module F G] in
private theorem length_trace_le {T : ℕ} (H : SaltedStealthDomain Salt G → F)
    {α : Type} {p : ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) α}
    (hp : p.IsQueryBounded T) {l : List (SaltedStealthDomain Salt G)}
    (hl : l ∈ (traceLog H p).support) :
    l.length ≤ T := by
  rw [traceLog, PMF.mem_support_map_iff] at hl
  obtain ⟨⟨_, l'⟩, h1, rfl⟩ := hl
  rw [eval_run_trace] at h1
  simpa only [List.length_nil, zero_add] using
    length_le_of_mem_support_runWith_traceHandler hp _ _ (fun _ _ => le_rfl) h1

omit [Field F] [Fintype F] [DecidableEq F] [Fintype G] [Module F G] in
private theorem prob_hit_le_cdh_succ {k : ℕ} {α : Type} (a : Salt) (w : G)
    (H : SaltedStealthDomain Salt G → F)
    {q : ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) α}
    (hq : q.IsQueryBounded (k + 1)) :
    (traceLog H q).toOuterMeasure {l | (a, w) ∈ l} ≤
      ((k + 1 : ℕ) : ℝ≥0∞) * (ProbComp.eval ((do
        let (_, log) ← (ProbOracleComp.simulateState (traceHandler Salt F G) q).run []
        let idx ← ProbOracleComp.sample ($ᵗ Fin (k + 1))
        pure (decide ((log.map Prod.snd).getD idx.val 0 = w))).run fun d => pure (H d))) true := by
  classical
  set μ := ProbComp.eval
    (((ProbOracleComp.simulateState (traceHandler Salt F G) q).run []).run fun d => pure (H d))
  rw [run_bind, ProbComp.eval_bind, traceLog, PMF.toOuterMeasure_map_apply,
    Set.preimage_ofPred_eq, ← Probability.PMF.bind_pure_decide_apply_true μ]
  refine Probability.PMF.bind_apply_le_mul_bind_apply_on_support μ fun ⟨_, l⟩ hl => ?_
  by_cases hm : (a, w) ∈ l
  · have htake : w ∈ (l.map Prod.snd).take (k + 1) := by
      have hl' := length_trace_le H hq ((PMF.mem_support_map_iff _ _ _).mpr ⟨(_, l), hl, rfl⟩)
      rw [List.take_of_length_le (by simpa only [List.length_map] using hl')]
      exact List.mem_map.mpr ⟨(a, w), hm, rfl⟩
    simp only [hm, decide_true, PMF.pure_apply_self, run_bind, run_sample, run_pure,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    have hmap := (PMF.bind_map (PMF.uniformOfFintype (Fin (k + 1)))
      (fun i : Fin (k + 1) => (l.map Prod.snd).getD i.val 0)
      (fun w' => PMF.pure (decide (w' = w)))).symm
    rw [show (PMF.uniformOfFintype (Fin (k + 1))).bind (fun i =>
      PMF.pure (decide ((l.map Prod.snd).getD i.val 0 = w))) = _ from hmap,
      Probability.PMF.bind_pure_decide_eq_apply_true']
    exact (ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _)).symm.le.trans
      (mul_le_mul' (by norm_cast) (Probability.PMF.inv_le_map_uniformOfFintype_getD 0 htake))
  · simp [hm]

omit [Field F] [Fintype F] [DecidableEq F] [DecidableEq G] [Module F G] in
private theorem sum_toOuterMeasure_mem_le [Finite Salt] {T : ℕ} (a : Salt)
    (H : SaltedStealthDomain Salt G → F)
    {α : Type} {p : ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) α}
    (hp : p.IsQueryBounded T) :
    ∑ z : G, (traceLog H p).toOuterMeasure {l | (a, z) ∈ l} ≤ (T : ℝ≥0∞) := by
  have : Fintype Salt := Fintype.ofFinite Salt
  have : Nonempty Salt := ⟨a⟩
  have htsum := tsum_uniformOfFintype_toOuterMeasure_mem_runWith_traceHandler_le
    (Ev := SaltedStealthDomain Salt G) hp (fun d => PMF.pure (H d)) (fun d _ => [d])
    (fun _ _ => le_rfl)
  simp only [tsum_fintype, PMF.uniformOfFintype_apply, ← Finset.mul_sum] at htsum
  have hcard_ne_zero : (Fintype.card (SaltedStealthDomain Salt G) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hcard_ne_top : (Fintype.card (SaltedStealthDomain Salt G) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  have hall : ∑ d : SaltedStealthDomain Salt G,
      (traceLog H p).toOuterMeasure {l | d ∈ l} ≤ (T : ℝ≥0∞) := by
    have hmul := mul_le_mul_right htsum (Fintype.card (SaltedStealthDomain Salt G) : ℝ≥0∞)
    rw [← mul_assoc, ENNReal.mul_inv_cancel hcard_ne_zero hcard_ne_top, one_mul,
      mul_comm (T : ℝ≥0∞), ← mul_assoc, ENNReal.mul_inv_cancel hcard_ne_zero hcard_ne_top,
      one_mul] at hmul
    refine (Finset.sum_le_sum fun d _ => le_of_eq ?_).trans hmul
    rw [traceLog, eval_run_trace, PMF.toOuterMeasure_map_apply]
    rfl
  refine (Finset.single_le_sum
    (f := fun a' : Salt => ∑ z : G, (traceLog H p).toOuterMeasure {l | (a', z) ∈ l})
    (fun _ _ => zero_le) (Finset.mem_univ a)).trans ?_
  simpa only [Fintype.sum_prod_type] using hall

end SharedHelpers

/-! ### Public `BF-ROM` Unlinkability Bounds -/

section BFROMBounds

variable {Salt F G : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module F G]

omit [Nonempty Salt] [DecidableEq F] in
private noncomputable def cdhAt {P T : ℕ} (g : G)
    (O : BitFixingOracle (SaltedStealthDomain Salt G) F P)
    (B : SaltedStealthUnlinkOnline Salt F G) (t : Inst Salt F) : ℝ :=
  if hT : 0 < T then
    have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
    Pr[evalAgainstOracle O.toPMF do
      let p ← ProbOracleComp.sample ($ᵗ G)
      let (_, log) ← (ProbOracleComp.simulateState (traceHandler Salt F G)
        (B ⟨t.salt, (t.viewSK : F) • g, t.spendSK • g, (t.ephemSK : F) • g, p⟩)).run []
      let idx ← ProbOracleComp.sample ($ᵗ Fin T)
      pure (decide ((log.map Prod.snd).getD idx.val 0 =
        ((t.ephemSK : F) * (t.viewSK : F)) • g))]
  else 0

omit [Nonempty Salt] [DecidableEq F] in
private theorem cdhAt_nonneg {P T : ℕ} (g : G)
    (O : BitFixingOracle (SaltedStealthDomain Salt G) F P)
    (B : SaltedStealthUnlinkOnline Salt F G) (t : Inst Salt F) :
    0 ≤ cdhAt (T := T) g O B t := by
  dsimp only [cdhAt]
  split_ifs <;> positivity

omit [Nonempty Salt] [DecidableEq F] in
private theorem bfrom_unfixed_cdh_le {P T : ℕ} (g : G)
    (hg : Function.Bijective fun k : F => k • g)
    (O : BitFixingOracle (SaltedStealthDomain Salt G) F P)
    (B : SaltedStealthUnlinkOnline Salt F G) (hB : ∀ c, (B c).IsQueryBounded T)
    (t : Inst Salt F)
    (hfix : (t.salt, ((t.ephemSK : F) * (t.viewSK : F)) • g) ∉ O.fixed) :
    (Game.advantage
      (evalAgainstOracle O.toPMF (saltedStealthRealLoop g t.salt t.viewSK t.ephemSK t.spendSK B))
      (evalAgainstOracle O.toPMF (saltedStealthRandLoop g t.salt t.viewSK t.ephemSK t.spendSK B))
      : ℝ) ≤
    (T : ℝ) * cdhAt (T := T) g O B t := by
  refine (bfrom_unfixed_point_le g hg O B t.salt t.viewSK t.ephemSK t.spendSK _ hfix).trans ?_
  cases T with
  | zero =>
    refine ENNReal.toReal_le_of_le_ofReal (by simp [cdhAt]) ?_
    rw [cdhAt, dite_eq_right (Nat.not_lt_zero 0), Nat.cast_zero, zero_mul, ENNReal.ofReal_zero,
      PMF.toOuterMeasure_bind_apply, nonpos_iff_eq_zero, tsum_eq_zero_iff]
    exact fun H => mul_eq_zero.mpr (Or.inr <| by
      rw [PMF.toOuterMeasure_bind_apply, tsum_eq_zero_iff]
      exact fun p => mul_eq_zero.mpr (Or.inr <| (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr <|
        Set.disjoint_left.mpr fun l hl hm => List.not_mem_nil
          (List.length_eq_zero_iff.mp (Nat.le_zero.mp (length_trace_le H (hB _) hl)) ▸ hm)))
  | succ k =>
    have hpos : 0 < k + 1 := Nat.succ_pos k
    have : Nonempty (Fin (k + 1)) := ⟨⟨0, hpos⟩⟩
    refine ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (Nat.cast_nonneg _) (cdhAt_nonneg g O B t)) ?_
    rw [cdhAt, dite_eq_left hpos, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), evalAgainstOracle, PMF.bind_apply,
      PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun H => ?_
    rw [PMF.toOuterMeasure_bind_apply, run_bind, run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform, PMF.bind_apply, mul_left_comm]
    refine mul_le_mul_right ((tsum_le_tsum fun p => mul_le_mul_right
      (prob_hit_le_cdh_succ t.salt _ H (hB _)) _).trans_eq ?_) _
    simp_rw [mul_left_comm (PMF.uniformOfFintype G _) ((k + 1 : ℕ) : ℝ≥0∞), ENNReal.tsum_mul_left]

/-- **BF-ROM Salted Dual-Key Stealth Address Unlinkability (`CDH` Reduction).**
Intermediate reduction step (#25914): bounds unlinkability in terms of the proof-built
`saltedStealthCDHGame` without an adversary efficiency class or reduction efficiency certificate. -/
public theorem bfrom_saltedStealthUnlink_le {P T : ℕ} (g : G)
    (hg : Function.Bijective fun k : F => k • g)
    (O : BitFixingOracle (SaltedStealthDomain Salt G) F P)
    (B : SaltedStealthUnlinkOnline Salt F G) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedStealthRealExp g) B)
      (bfromGame O (saltedStealthRandExp g) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * ((Fintype.card F - 1 : ℕ) : ℝ)) +
        (T : ℝ) * (Game.succProbability (saltedStealthCDHGame g T O B) : ℝ) := by
  have hcdh_eq : (Game.succProbability (saltedStealthCDHGame g T O B) : ℝ) =
      (∑ t : Inst Salt F, cdhAt (T := T) g O B t) / (Fintype.card (Inst Salt F) : ℝ) := by
    cases T with
    | zero => simp [saltedStealthCDHGame, cdhAt, Game.succProbability]
    | succ k =>
      have : Nonempty (Fin (k + 1)) := ⟨⟨0, Nat.succ_pos k⟩⟩
      rw [Game.coe_succProbability, saltedStealthCDHGame, dite_eq_left (Nat.succ_pos k),
        eval_sample4_avg, Probability.PMF.uniformOfFintype_bind_apply_toReal]
      simp [cdhAt, Nat.succ_pos k]
  rw [bfromGame_eq, bfromGame_eq, saltedStealthRealExp, saltedStealthRandExp,
    eval_sample4_avg, eval_sample4_avg, hcdh_eq]
  refine (NNReal.coe_le_coe.mpr (Game.advantage_bind_uniformOfFintype_le_avg _ _)).trans ?_
  rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_sum]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (g := fun t =>
      (if (t.salt, ((t.ephemSK : F) * (t.viewSK : F)) • g) ∈ O.fixed then (1 : ℝ) else 0) +
        (T : ℝ) * cdhAt (T := T) g O B t) fun t _ => by
    by_cases hfix : (t.salt, ((t.ephemSK : F) * (t.viewSK : F)) • g) ∈ O.fixed
    · rw [ite_eq_left hfix]
      exact (NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)).trans
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (cdhAt_nonneg g O B t)))
    · rw [ite_eq_right hfix, zero_add]
      exact bfrom_unfixed_cdh_le g hg O B hB t hfix) (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  exact add_le_add (sum_fixed_mul_div_le g hg.injective O) le_rfl

omit [Module F G] in
private theorem sum_fixed_ddh_div_le {P : ℕ}
    (O : BitFixingOracle (SaltedStealthDomain Salt G) F P) :
    (∑ t : Inst Salt F, ∑ z : G, if (t.salt, z) ∈ O.fixed then (1 : ℝ) else 0) /
        ((Fintype.card (Inst Salt F) : ℝ) * (Fintype.card G : ℝ)) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card G : ℝ)) := by
  have hsalt : ∑ a : Salt, ∑ z : G, (if (a, z) ∈ O.fixed then (1 : ℝ) else 0) ≤ (P : ℝ) := by
    rw [← Fintype.sum_prod_type', Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact_mod_cast O.card_le
  have hinner (a : Salt) : ∑ _v : Fˣ, ∑ _b : F, ∑ _r : Fˣ,
      (∑ z : G, if (a, z) ∈ O.fixed then (1 : ℝ) else 0) =
      (Fintype.card Fˣ : ℝ) ^ 2 * (Fintype.card F : ℝ) *
        ∑ z : G, if (a, z) ∈ O.fixed then (1 : ℝ) else 0 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right hsalt (by positivity))
  rw [← Fintype.sum_equiv (instEquiv (Salt := Salt) (F := F))
    (fun p => ∑ z : G, if (p.1, z) ∈ O.fixed then (1 : ℝ) else 0) _ (fun _ => rfl),
    Fintype.card_congr (instEquiv (Salt := Salt) (F := F)).symm]
  simp_rw [Fintype.sum_prod_type, hinner]
  rw [← Finset.mul_sum]
  simp only [Fintype.card_prod, Nat.cast_mul]
  field_simp

omit [Nonempty Salt] [DecidableEq F] in
private theorem bfrom_ddh_loop_le {P T : ℕ} (g : G) (hg : Function.Bijective fun k : F => k • g)
    (O : BitFixingOracle (SaltedStealthDomain Salt G) F P) (B : SaltedStealthUnlinkOnline Salt F G)
    (hB : ∀ c, (B c).IsQueryBounded T) (t : Inst Salt F) :
    (Game.advantage
      (evalAgainstOracle O.toPMF (saltedStealthDDHRandLoop g t.salt t.viewSK t.ephemSK t.spendSK B))
      (evalAgainstOracle O.toPMF (saltedStealthRandLoop g t.salt t.viewSK t.ephemSK t.spendSK B))
      : ℝ) ≤ (∑ z : G, if (t.salt, z) ∈ O.fixed then (1 : ℝ) else 0) / (Fintype.card G : ℝ) +
        (T : ℝ) / (Fintype.card G : ℝ) := by
  let adv p := B ⟨t.salt, (t.viewSK : F) • g, t.spendSK • g, (t.ephemSK : F) • g, p⟩
  let hit z := (O.toPMF.bind fun H => (PMF.uniformOfFintype G).bind fun p =>
    traceLog H (adv p)).toOuterMeasure {l | (t.salt, z) ∈ l}
  have htsum : ∑ z : G, hit z ≤ (T : ℝ≥0∞) := by
    simp_rw [hit, PMF.toOuterMeasure_bind_apply]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine (tsum_le_tsum fun H => ?_).trans_eq
      (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe O.toPMF, one_mul])
    rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine mul_le_mul_right ((tsum_le_tsum fun p => ?_).trans_eq
      (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe (PMF.uniformOfFintype G), one_mul])) _
    rw [← Finset.mul_sum]
    exact mul_le_mul_right (sum_toOuterMeasure_mem_le t.salt H (hB _)) _
  have hD := PMF.bind_comm O.toPMF (PMF.uniformOfFintype G) fun H z =>
    ProbComp.eval ((do
      let h ← ProbOracleComp.query (t.salt, z)
      adv (t.spendSK • g + h • g)).run fun d => pure (H d))
  simp only [evalAgainstOracle, saltedStealthDDHRandLoop, run_bind, run_sample,
    ProbComp.eval_bind, ProbComp.eval_uniform] at hD ⊢
  rw [hD, show (O.toPMF.bind fun H => ProbComp.eval
      ((saltedStealthRandLoop g t.salt t.viewSK t.ephemSK t.spendSK B).run fun d => pure (H d))) =
      (PMF.uniformOfFintype G).bind fun _ => O.toPMF.bind fun H => ProbComp.eval
      ((saltedStealthRandLoop g t.salt t.viewSK t.ephemSK t.spendSK B).run fun d => pure (H d))
      from (PMF.bind_const _ _).symm]
  refine (NNReal.coe_le_coe.mpr (Game.advantage_bind_uniformOfFintype_le_avg _ _)).trans ?_
  rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_sum]
  refine (div_le_div_of_nonneg_right ((Finset.sum_le_sum (g := fun z =>
      (if (t.salt, z) ∈ O.fixed then (1 : ℝ) else 0) + (hit z).toReal) fun z _ => by
    by_cases hfix : (t.salt, z) ∈ O.fixed
    · rw [ite_eq_left hfix]
      exact (NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)).trans
        (le_add_of_nonneg_right ENNReal.toReal_nonneg)
    · rw [ite_eq_right hfix, zero_add]
      simpa only [evalAgainstOracle, run_bind, ProbComp.eval_bind] using
        bfrom_unfixed_point_le g hg O B t.salt t.viewSK t.ephemSK t.spendSK z hfix).trans ?_)
    (by positivity)).trans_eq (add_div _ _ _)
  rw [Finset.sum_add_distrib]
  exact add_le_add le_rfl
    ((ENNReal.toReal_sum fun _ _ => Probability.PMF.toOuterMeasure_ne_top _ _).symm.le.trans
    ((ENNReal.toReal_mono (ENNReal.natCast_ne_top T) htsum).trans_eq (ENNReal.toReal_natCast T)))

/-- **BF-ROM Random-DH-Element Indistinguishability (Unconditional).** -/
public theorem bfrom_saltedStealthDDHRand_rand_le {P T : ℕ} (g : G)
    (hg : Function.Bijective fun k : F => k • g)
    (O : BitFixingOracle (SaltedStealthDomain Salt G) F P)
    (B : SaltedStealthUnlinkOnline Salt F G) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedStealthDDHRandExp g) B)
      (bfromGame O (saltedStealthRandExp g) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card G : ℝ)) +
        (T : ℝ) / (Fintype.card G : ℝ) := by
  rw [bfromGame_eq, bfromGame_eq, saltedStealthDDHRandExp, saltedStealthRandExp,
    eval_sample4_avg, eval_sample4_avg]
  refine (NNReal.coe_le_coe.mpr (Game.advantage_bind_uniformOfFintype_le_avg _ _)).trans ?_
  rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_sum]
  refine (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun t _ => bfrom_ddh_loop_le g hg O B hB t) (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    add_div, mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero), div_div,
    mul_comm (Fintype.card G : ℝ)]
  exact add_le_add (sum_fixed_ddh_div_le O) le_rfl

/-- **BF-ROM Recipient Unlinkability Conditional on `DDH`.**
Intermediate reduction step (#25914): `hddh` bounds the distinguishing advantage against the
proof-built `saltedStealthDDHRandExp` directly without an adversary efficiency class. -/
public theorem bfrom_saltedStealthUnlink_of_ddh_le {P T : ℕ} (g : G)
    (hg : Function.Bijective fun k : F => k • g)
    (O : BitFixingOracle (SaltedStealthDomain Salt G) F P)
    (B : SaltedStealthUnlinkOnline Salt F G) (hB : ∀ c, (B c).IsQueryBounded T) {ε : ℝ}
    (hddh : (Game.advantage (bfromGame O (saltedStealthRealExp g) B)
      (bfromGame O (saltedStealthDDHRandExp g) B) : ℝ) ≤ ε) :
    (Game.advantage (bfromGame O (saltedStealthRealExp g) B)
      (bfromGame O (saltedStealthRandExp g) B) : ℝ) ≤
      ε + (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card G : ℝ)) +
        (T : ℝ) / (Fintype.card G : ℝ) := by
  have htri : (Game.advantage (bfromGame O (saltedStealthRealExp g) B)
      (bfromGame O (saltedStealthRandExp g) B) : ℝ) ≤
    (Game.advantage (bfromGame O (saltedStealthRealExp g) B)
      (bfromGame O (saltedStealthDDHRandExp g) B) : ℝ) +
    (Game.advantage (bfromGame O (saltedStealthDDHRandExp g) B)
      (bfromGame O (saltedStealthRandExp g) B) : ℝ) := by
    exact_mod_cast Game.advantage_triangle _ (bfromGame O (saltedStealthDDHRandExp g) B) _
  linarith [bfrom_saltedStealthDDHRand_rand_le g hg O B hB]

end BFROMBounds

end Cslib.Crypto.AIROM.SaltedStealthAddr
