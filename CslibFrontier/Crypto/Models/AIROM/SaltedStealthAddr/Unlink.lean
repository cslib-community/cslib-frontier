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
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformIndex
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# BF-ROM Recipient Unlinkability Bounds for Salted Dual-Key Stealth Addresses

This module proves concrete `(P, T)`-`BF-ROM` recipient unlinkability bounds (real stealth address
`B + H(a, r * V) * g` vs. fresh uniform group element `P <- G`) and the reusable fixed-oracle
averaging lemma `bfrom_avg_sample4_le` shared with `Spend.lean`:

* `bfrom_saltedStealthUnlink_le`: reduces `(P, T)`-`BF-ROM` unlinkability to the query-extraction
  `CDH` target game `saltedStealthCDHGame` with bound
  `P / (|Salt| * (|F| - 1)) + T * Pr[saltedStealthCDHGame]`.
* `bfrom_saltedStealthDDHRand_rand_le`: unconditionally bounds `saltedStealthDDHRandExp` vs.
  `saltedStealthRandExp` by `P / (|Salt| * |G|) + T / |G|`.
* `bfrom_saltedStealthUnlink_of_ddh_le`: triangle-inequality corollary conditional on a `DDH` hop.
-/

namespace Cslib.Crypto.AIROM.SaltedStealthAddr

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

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

private theorem toOuterMeasure_ne_top {α : Type} (μ : PMF α) (s : Set α) :
    μ.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top <| by
    have hu : μ.toOuterMeasure Set.univ = 1 := by simp [PMF.toOuterMeasure_apply]
    exact (μ.toOuterMeasure.mono (Set.subset_univ s)).trans_eq hu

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
private theorem card_fixed_mul_le [Fintype Salt] [DecidableEq Salt] {P : ℕ}
    (g : G) (hg : Function.Injective fun k : F => k • g)
    (O : BitFixingOracle (SaltedStealthDomain Salt G) F P) :
    (Finset.univ.filter fun t : Inst Salt F =>
      (t.salt, ((t.ephemSK : F) * (t.viewSK : F)) • g) ∈ O.fixed).card ≤
      P * Fintype.card Fˣ * Fintype.card F := by
  let S := Finset.univ.filter fun t : Inst Salt F =>
    (t.salt, ((t.ephemSK : F) * (t.viewSK : F)) • g) ∈ O.fixed
  let hfiber (p : Fˣ × F) : (S.filter fun t => (t.viewSK, t.spendSK) = p).card ≤ P := by
    let f : Inst Salt F → SaltedStealthDomain Salt G :=
      fun t => (t.salt, ((t.ephemSK : F) * (t.viewSK : F)) • g)
    refine (Finset.card_le_card_of_injOn f (s := S.filter fun t => (t.viewSK, t.spendSK) = p)
      (t := O.fixed) (fun _ ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2)
      fun ⟨a₁, v₁, b₁, r₁⟩ ht₁ ⟨a₂, v₂, b₂, r₂⟩ ht₂ heq => ?_).trans O.card_le
    have h₁ := (Finset.mem_filter.mp ht₁).2
    have h₂ := (Finset.mem_filter.mp ht₂).2
    have hvp : v₁ = v₂ := congrArg Prod.fst (h₁.trans h₂.symm)
    have hbp : b₁ = b₂ := congrArg Prod.snd (h₁.trans h₂.symm)
    simp only [f, Prod.mk.injEq] at heq
    rw [← hvp] at heq
    have hr : r₁ = r₂ := Units.ext (mul_right_cancel₀ (Units.ne_zero v₁) (hg heq.2))
    subst hvp hbp hr
    exact congrArg (fun a => Inst.mk a _ _ _) heq.1
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun t : Inst Salt F => (t.viewSK, t.spendSK)) (s := S) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  calc S.card = _ := hpart
    _ ≤ ∑ _p : Fˣ × F, P := Finset.sum_le_sum fun p _ => hfiber p
    _ = P * Fintype.card Fˣ * Fintype.card F := by
      simp [Finset.sum_const, Fintype.card_prod]
      ring

omit [Fintype G] in
private theorem sum_fixed_mul_div_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] {P : ℕ}
    (g : G) (hg : Function.Injective fun k : F => k • g)
    (O : BitFixingOracle (SaltedStealthDomain Salt G) F P) :
    (∑ t : Inst Salt F,
      if (t.salt, ((t.ephemSK : F) * (t.viewSK : F)) • g) ∈ O.fixed then (1 : ℝ) else 0) /
        (Fintype.card (Inst Salt F) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * ((Fintype.card F - 1 : ℕ) : ℝ)) := by
  have hcard : ((Finset.univ.filter fun t : Inst Salt F =>
      (t.salt, ((t.ephemSK : F) * (t.viewSK : F)) • g) ∈ O.fixed).card : ℝ) ≤
      (P : ℝ) * ((Fintype.card Fˣ : ℝ) * (Fintype.card F : ℝ)) := by
    have hc := Nat.cast_le (α := ℝ).mpr (card_fixed_mul_le g hg O)
    push_cast at hc
    linarith
  have hF : (Fintype.card Fˣ : ℝ) = ((Fintype.card F - 1 : ℕ) : ℝ) := by
    exact_mod_cast Fintype.card_units F
  have hden : (Fintype.card (Inst Salt F) : ℝ) =
      (Fintype.card Salt : ℝ) * (Fintype.card Fˣ : ℝ) * (Fintype.card F : ℝ) *
        (Fintype.card Fˣ : ℝ) := by
    rw [Fintype.card_congr (instEquiv (Salt := Salt) (F := F)).symm]
    simp only [Fintype.card_prod, Nat.cast_mul]
    ring
  rw [Finset.sum_boole, hden, ← hF]
  refine (div_le_div_of_nonneg_right hcard (by positivity)).trans_eq ?_
  have hSne : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
  have hFune : (Fintype.card Fˣ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Fˣ)
  have hFne : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := F)
  field_simp [hSne, hFune, hFne]

/-- Reusable fixed-oracle averaging bound over `(a, v, b, r)`: shared between recipient
unlinkability (`Unlink.lean`) and zero-query spend-key unforgeability (`Spend.lean`). -/
public theorem bfrom_avg_sample4_le {γ α : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] {P : ℕ}
    (g : G) (hg : Function.Injective fun k : F => k • g)
    (O : BitFixingOracle (SaltedStealthDomain Salt G) F P)
    (B : γ → ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) α)
    (loop : Salt → Fˣ → F → Fˣ →
      (γ → ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) α) →
      ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) Bool)
    (c : ℝ) (hc : 0 ≤ c)
    (hpt : ∀ (a : Salt) (v : Fˣ) (b : F) (r : Fˣ), (a, ((r : F) * (v : F)) • g) ∉ O.fixed →
      (Game.succProbability (bfromGame O (fun B' => loop a v b r B') B) : ℝ) ≤ c) :
    (Game.succProbability (bfromGame O (fun B' => do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let v ← ProbOracleComp.sample ($ᵗ Fˣ)
      let b ← ProbOracleComp.sample ($ᵗ F)
      let r ← ProbOracleComp.sample ($ᵗ Fˣ)
      loop a v b r B') B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * ((Fintype.card F - 1 : ℕ) : ℝ)) + c := by
  let f (t : Inst Salt F) := (t.salt, ((t.ephemSK : F) * (t.viewSK : F)) • g)
  have havg : (Game.succProbability (bfromGame O (fun B' => do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let v ← ProbOracleComp.sample ($ᵗ Fˣ)
      let b ← ProbOracleComp.sample ($ᵗ F)
      let r ← ProbOracleComp.sample ($ᵗ Fˣ)
      loop a v b r B') B) : ℝ) =
      (∑ t : Inst Salt F, (Game.succProbability
        (evalAgainstOracle O.toPMF (loop t.salt t.viewSK t.spendSK t.ephemSK B)) : ℝ)) /
        (Fintype.card (Inst Salt F) : ℝ) := by
    rw [Game.coe_succProbability, bfromGame_eq, eval_sample4_avg,
      Probability.PMF.uniformOfFintype_bind_apply_toReal]
    rfl
  rw [havg]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (g := fun t =>
      (if f t ∈ O.fixed then (1 : ℝ) else 0) + c) fun t _ => by
    by_cases hfix : f t ∈ O.fixed
    · rw [ite_eq_left hfix]
      linarith [NNReal.coe_le_one.mpr (Game.succProbability_le_one
        (evalAgainstOracle O.toPMF (loop t.salt t.viewSK t.spendSK t.ephemSK B)))]
    · rw [ite_eq_right hfix, zero_add]
      simpa only [bfromGame_eq] using hpt t.salt t.viewSK t.spendSK t.ephemSK hfix)
      (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)]
  exact add_le_add (sum_fixed_mul_div_le g hg O) le_rfl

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
  refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_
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

omit [Fintype F] [DecidableEq F] [Fintype G] in
private theorem prob_hit_le_cdh {T : ℕ} (a : Salt) (v r : Fˣ) (b : F) (p w : G) (g : G)
    (H : SaltedStealthDomain Salt G → F) {B : SaltedStealthUnlinkOnline Salt F G}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (traceLog H (B ⟨a, (v : F) • g, b • g, (r : F) • g, p⟩)).toOuterMeasure {l | (a, w) ∈ l} ≤
      (T : ℝ≥0∞) * (if hT : 0 < T then
        haveI : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
        (ProbComp.eval ((do
          let (_, log) ← (ProbOracleComp.simulateState (traceHandler Salt F G)
            (B ⟨a, (v : F) • g, b • g, (r : F) • g, p⟩)).run []
          let idx ← ProbOracleComp.sample ($ᵗ Fin T)
          pure (decide ((log.map Prod.snd).getD idx.val 0 = w))).run fun d => pure (H d))) true
      else 0) := by
  classical
  cases T with
  | zero =>
    refine ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr <|
      Set.disjoint_left.mpr fun l hl hm => ?_).le.trans zero_le
    have h0 : l.length = 0 := Nat.le_zero.mp (length_trace_le H (hB _) hl)
    exact List.not_mem_nil (List.length_eq_zero_iff.mp h0 ▸ hm)
  | succ t =>
    have hpos : 0 < t + 1 := Nat.succ_pos t
    rw [dite_eq_left hpos, run_bind, ProbComp.eval_bind, traceLog, PMF.toOuterMeasure_map_apply]
    have hlog : (ProbComp.eval (((ProbOracleComp.simulateState (traceHandler Salt F G)
        (B ⟨a, (v : F) • g, b • g, (r : F) • g, p⟩)).run []).run
          fun d => pure (H d))).toOuterMeasure (Prod.snd ⁻¹' {l | (a, w) ∈ l}) =
      ((ProbComp.eval (((ProbOracleComp.simulateState (traceHandler Salt F G)
        (B ⟨a, (v : F) • g, b • g, (r : F) • g, p⟩)).run []).run
          fun d => pure (H d))).bind fun z => PMF.pure (decide ((a, w) ∈ z.2))) true := by
      rw [Probability.PMF.bind_pure_decide_apply_true]
      rfl
    rw [hlog]
    refine Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun ⟨_, l⟩ hl => ?_
    by_cases hm : (a, w) ∈ l
    · have hl' : l.length ≤ t + 1 :=
        length_trace_le H (hB _) ((PMF.mem_support_map_iff _ _ _).mpr ⟨(_, l), hl, rfl⟩)
      have htake : w ∈ (l.map Prod.snd).take (t + 1) := by
        rw [List.take_of_length_le (by simpa only [List.length_map] using hl')]
        exact List.mem_map.mpr ⟨(a, w), hm, rfl⟩
      simp only [hm, decide_true, PMF.pure_apply_self, run_bind, run_sample, run_pure,
        ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
      have hmap : ((PMF.uniformOfFintype (Fin (t + 1))).bind fun i =>
          PMF.pure (decide ((l.map Prod.snd).getD i.val 0 = w))) =
        ((PMF.uniformOfFintype (Fin (t + 1))).map
          (fun i : Fin (t + 1) => (l.map Prod.snd).getD i.val 0)).bind
          fun w' => PMF.pure (decide (w' = w)) := by
        rw [PMF.bind_map]
        rfl
      rw [hmap, Probability.PMF.bind_pure_decide_eq_apply_true']
      exact (ENNReal.mul_inv_cancel (by simp : ((t + 1 : ℕ) : ℝ≥0∞) ≠ 0)
        (ENNReal.natCast_ne_top _)).symm.le.trans <|
          mul_le_mul' (by norm_cast) (Probability.PMF.inv_le_map_uniformOfFintype_getD 0 htake)
    · simp [hm]

omit [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [DecidableEq G] [Module F G] in
private theorem sum_toOuterMeasure_mem_le {T : ℕ} (a : Salt) (H : SaltedStealthDomain Salt G → F)
    {α : Type} {p : ProbOracleComp (fun _ : SaltedStealthDomain Salt G => F) α}
    (hp : p.IsQueryBounded T) :
    ∑ z : G, (traceLog H p).toOuterMeasure {l | (a, z) ∈ l} ≤ (T : ℝ≥0∞) := by
  classical
  let μ := traceLog H p
  have hpoint (l : List (SaltedStealthDomain Salt G)) (hl : l ∈ μ.support) :
      ∑ z : G, (if (a, z) ∈ l then (1 : ℝ≥0∞) else 0) ≤ (T : ℝ≥0∞) := by
    rw [Finset.sum_boole]
    have hsub : (Finset.univ.filter fun z : G => (a, z) ∈ l) ⊆ (l.map Prod.snd).toFinset :=
      fun z hz => List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨(a, z), (Finset.mem_filter.mp hz).2, rfl⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans
      (by simpa only [List.length_map] using length_trace_le H hp hl))
  have hrew (z : G) : μ.toOuterMeasure {l | (a, z) ∈ l} =
      ∑' l, μ l * (if (a, z) ∈ l then (1 : ℝ≥0∞) else 0) := by
    rw [PMF.toOuterMeasure_apply]
    exact tsum_congr fun l => by by_cases hm : (a, z) ∈ l <;> simp [Set.indicator, hm]
  change ∑ z : G, μ.toOuterMeasure {l | (a, z) ∈ l} ≤ (T : ℝ≥0∞)
  simp_rw [hrew]
  calc ∑ z : G, ∑' l, μ l * (if (a, z) ∈ l then (1 : ℝ≥0∞) else 0)
      = ∑' l, μ l * ∑ z : G, (if (a, z) ∈ l then (1 : ℝ≥0∞) else 0) := by
          rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
          exact tsum_congr fun l => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑' l, μ l * (T : ℝ≥0∞) := tsum_le_tsum fun l => by
          by_cases hl : l ∈ μ.support
          · exact mul_le_mul_right (hpoint l hl) _
          · rw [not_not.mp ((PMF.mem_support_iff μ l).not.mp hl), zero_mul, zero_mul]
    _ = (T : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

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
  refine (bfrom_unfixed_point_le g hg O B t.salt t.viewSK t.ephemSK t.spendSK
    (((t.ephemSK : F) * (t.viewSK : F)) • g) hfix).trans ?_
  dsimp only [cdhAt]
  cases T with
  | zero =>
    simp only [lt_self_iff_false, ↓reduceDIte, Nat.cast_zero, zero_mul]
    refine le_of_eq ((ENNReal.toReal_eq_zero_iff _).mpr (Or.inl ?_))
    rw [PMF.toOuterMeasure_bind_apply]
    refine tsum_eq_zero_iff.mpr fun H => ?_
    rw [PMF.toOuterMeasure_bind_apply]
    refine mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun p => ?_))
    have hh := prob_hit_le_cdh (T := 0) t.salt t.viewSK t.ephemSK t.spendSK p
      (((t.ephemSK : F) * (t.viewSK : F)) • g) g H hB
    simp only [Nat.cast_zero, zero_mul, nonpos_iff_eq_zero] at hh
    exact mul_eq_zero.mpr (Or.inr hh)
  | succ k =>
    have hpos : 0 < k + 1 := Nat.succ_pos k
    have : Nonempty (Fin (k + 1)) := ⟨⟨0, hpos⟩⟩
    rw [dite_eq_left hpos]
    change _ ≤ ((k + 1 : ℕ) : ℝ) * (evalAgainstOracle O.toPMF _ true).toReal
    rw [← ENNReal.toReal_natCast (k + 1), ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (PMF.apply_ne_top _ _)) ?_
    rw [PMF.toOuterMeasure_bind_apply, evalAgainstOracle, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun H => ?_
    rw [PMF.toOuterMeasure_bind_apply, run_bind, run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform, PMF.bind_apply]
    calc O.toPMF H * ∑' p, PMF.uniformOfFintype G p * _
        ≤ O.toPMF H * ∑' p, PMF.uniformOfFintype G p * (((k + 1 : ℕ) : ℝ≥0∞) * _) :=
          mul_le_mul_right (tsum_le_tsum fun p => mul_le_mul_right (by
            simpa only [dite_eq_left hpos] using prob_hit_le_cdh t.salt t.viewSK t.ephemSK t.spendSK
              p (((t.ephemSK : F) * (t.viewSK : F)) • g) g H hB) _) _
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * (O.toPMF H * ∑' p, PMF.uniformOfFintype G p * _) := by
          simp_rw [mul_left_comm (PMF.uniformOfFintype G _) ((k + 1 : ℕ) : ℝ≥0∞),
            ENNReal.tsum_mul_left]
          ring

/-- **BF-ROM Salted Dual-Key Stealth Address Unlinkability (`CDH` Reduction).** -/
public theorem bfrom_saltedStealthUnlink_le {P T : ℕ} (g : G)
    (hg : Function.Bijective fun k : F => k • g)
    (O : BitFixingOracle (SaltedStealthDomain Salt G) F P)
    (B : SaltedStealthUnlinkOnline Salt F G) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedStealthRealExp g) B)
      (bfromGame O (saltedStealthRandExp g) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * ((Fintype.card F - 1 : ℕ) : ℝ)) +
        (T : ℝ) * (Game.succProbability (saltedStealthCDHGame g T O B) : ℝ) := by
  let f (t : Inst Salt F) := (t.salt, ((t.ephemSK : F) * (t.viewSK : F)) • g)
  have hcdh_eq : (Game.succProbability (saltedStealthCDHGame g T O B) : ℝ) =
      (∑ t : Inst Salt F, cdhAt (T := T) g O B t) / (Fintype.card (Inst Salt F) : ℝ) := by
    cases T with
    | zero => simp [saltedStealthCDHGame, cdhAt, Game.succProbability]
    | succ k =>
      have hpos : 0 < k + 1 := Nat.succ_pos k
      have : Nonempty (Fin (k + 1)) := ⟨⟨0, hpos⟩⟩
      rw [Game.coe_succProbability, saltedStealthCDHGame, dite_eq_left hpos, eval_sample4_avg,
        Probability.PMF.uniformOfFintype_bind_apply_toReal]
      simp [cdhAt, hpos]
  rw [bfromGame_eq, bfromGame_eq, saltedStealthRealExp, saltedStealthRandExp,
    eval_sample4_avg, eval_sample4_avg, hcdh_eq]
  refine (NNReal.coe_le_coe.mpr (Game.advantage_bind_uniformOfFintype_le_avg _ _)).trans ?_
  rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_sum]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (g := fun t =>
      (if f t ∈ O.fixed then (1 : ℝ) else 0) + (T : ℝ) * cdhAt (T := T) g O B t) fun t _ => by
    by_cases hfix : f t ∈ O.fixed
    · rw [ite_eq_left hfix]
      have hnn : 0 ≤ (T : ℝ) * cdhAt (T := T) g O B t := by
        dsimp only [cdhAt]
        split_ifs <;> positivity
      linarith [NNReal.coe_le_one.mpr (Game.advantage_le_one
        (evalAgainstOracle O.toPMF (saltedStealthRealLoop g t.salt t.viewSK t.ephemSK t.spendSK B))
        (evalAgainstOracle O.toPMF
          (saltedStealthRandLoop g t.salt t.viewSK t.ephemSK t.spendSK B)))]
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
  have hinner (a : Salt) : ∑ z : G, (if (a, z) ∈ O.fixed then (1 : ℝ) else 0) =
      ((O.fixed.filter fun d => d.1 = a).card : ℝ) := by
    rw [Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun z _ => (a, z))
      (fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2, rfl⟩)
      (fun _ _ _ _ h => (Prod.mk.inj h).2) fun d hd => ?_
    rcases Finset.mem_filter.mp hd with ⟨hmem, rfl⟩
    exact ⟨d.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩
  have hsalt : ∑ a : Salt, ((O.fixed.filter fun d => d.1 = a).card : ℝ) ≤ (P : ℝ) := by
    have hnat := Finset.card_eq_sum_card_fiberwise
      (f := Prod.fst) (s := O.fixed) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    exact_mod_cast hnat.symm.le.trans O.card_le
  have hsum : ∑ t : Inst Salt F, ∑ z : G, (if (t.salt, z) ∈ O.fixed then (1 : ℝ) else 0) ≤
      (P : ℝ) * ((Fintype.card Fˣ : ℝ) * (Fintype.card F : ℝ) * (Fintype.card Fˣ : ℝ)) := by
    rw [← Fintype.sum_equiv (instEquiv (Salt := Salt) (F := F))
      (fun p => ∑ z : G, if (p.1, z) ∈ O.fixed then (1 : ℝ) else 0)
      (fun t => ∑ z : G, if (t.salt, z) ∈ O.fixed then (1 : ℝ) else 0) fun _ => rfl]
    simp_rw [hinner, Fintype.sum_prod_type]
    have hconst (a : Salt) : ∑ _v : Fˣ, ∑ _b : F, ∑ _r : Fˣ,
        ((O.fixed.filter fun d => d.1 = a).card : ℝ) =
        ((O.fixed.filter fun d => d.1 = a).card : ℝ) *
          ((Fintype.card Fˣ : ℝ) * (Fintype.card F : ℝ) * (Fintype.card Fˣ : ℝ)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    simp_rw [hconst, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hsalt (by positivity)
  have hden : (Fintype.card (Inst Salt F) : ℝ) * (Fintype.card G : ℝ) =
      ((Fintype.card Salt : ℝ) * (Fintype.card G : ℝ)) *
        ((Fintype.card Fˣ : ℝ) * (Fintype.card F : ℝ) * (Fintype.card Fˣ : ℝ)) := by
    rw [Fintype.card_congr (instEquiv (Salt := Salt) (F := F)).symm]
    simp only [Fintype.card_prod, Nat.cast_mul]
    ring
  rw [hden]
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans_eq ?_
  have hpos : (Fintype.card Fˣ : ℝ) * (Fintype.card F : ℝ) * (Fintype.card Fˣ : ℝ) ≠ 0 := by
    positivity
  field_simp [hpos]

omit [Nonempty Salt] [DecidableEq F] in
private theorem bfrom_ddh_loop_le {P T : ℕ} (g : G)
    (hg : Function.Bijective fun k : F => k • g)
    (O : BitFixingOracle (SaltedStealthDomain Salt G) F P)
    (B : SaltedStealthUnlinkOnline Salt F G) (hB : ∀ c, (B c).IsQueryBounded T)
    (t : Inst Salt F) :
    (Game.advantage
      (evalAgainstOracle O.toPMF
        (saltedStealthDDHRandLoop g t.salt t.viewSK t.ephemSK t.spendSK B))
      (evalAgainstOracle O.toPMF
        (saltedStealthRandLoop g t.salt t.viewSK t.ephemSK t.spendSK B)) : ℝ) ≤
      (∑ z : G, if (t.salt, z) ∈ O.fixed then (1 : ℝ) else 0) / (Fintype.card G : ℝ) +
        (T : ℝ) / (Fintype.card G : ℝ) := by
  have hD : evalAgainstOracle O.toPMF
      (saltedStealthDDHRandLoop g t.salt t.viewSK t.ephemSK t.spendSK B) =
    (PMF.uniformOfFintype G).bind fun z => evalAgainstOracle O.toPMF (do
      let h ← ProbOracleComp.query (t.salt, z)
      B ⟨t.salt, (t.viewSK : F) • g, t.spendSK • g, (t.ephemSK : F) • g,
        t.spendSK • g + h • g⟩) := by
    simp only [evalAgainstOracle, saltedStealthDDHRandLoop, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    exact PMF.bind_comm ..
  let hit (z : G) : ℝ≥0∞ :=
    (O.toPMF.bind fun H => (PMF.uniformOfFintype G).bind fun p =>
      traceLog H (B ⟨t.salt, (t.viewSK : F) • g, t.spendSK • g, (t.ephemSK : F) • g, p⟩))
        |>.toOuterMeasure {l | (t.salt, z) ∈ l}
  have htsum : ∑ z : G, hit z ≤ (T : ℝ≥0∞) := by
    simp_rw [hit, PMF.toOuterMeasure_bind_apply]
    calc ∑ z : G, ∑' H, O.toPMF H * ∑' p, PMF.uniformOfFintype G p * _
        = ∑' H, O.toPMF H * ∑' p, PMF.uniformOfFintype G p * ∑ z : G, _ := by
            rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
            refine tsum_congr fun H => ?_
            rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
            exact congrArg _ (tsum_congr fun p => (Finset.mul_sum _ _ _).symm)
      _ ≤ ∑' H, O.toPMF H * ∑' p, PMF.uniformOfFintype G p * (T : ℝ≥0∞) :=
            tsum_le_tsum fun H => mul_le_mul_right (tsum_le_tsum fun p =>
              mul_le_mul_right (sum_toOuterMeasure_mem_le t.salt H (hB _)) _) _
      _ = (T : ℝ≥0∞) := by simp_rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hD, show evalAgainstOracle O.toPMF
      (saltedStealthRandLoop g t.salt t.viewSK t.ephemSK t.spendSK B) =
      (PMF.uniformOfFintype G).bind fun _ => evalAgainstOracle O.toPMF
        (saltedStealthRandLoop g t.salt t.viewSK t.ephemSK t.spendSK B) from
      (PMF.bind_const _ _).symm]
  refine (NNReal.coe_le_coe.mpr (Game.advantage_bind_uniformOfFintype_le_avg _ _)).trans ?_
  rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_sum]
  refine (div_le_div_of_nonneg_right ((Finset.sum_le_sum (g := fun z =>
      (if (t.salt, z) ∈ O.fixed then (1 : ℝ) else 0) + (hit z).toReal) fun z _ => by
    by_cases hfix : (t.salt, z) ∈ O.fixed
    · rw [ite_eq_left hfix]
      exact (NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)).trans
        (le_add_of_nonneg_right ENNReal.toReal_nonneg)
    · rw [ite_eq_right hfix, zero_add]
      exact bfrom_unfixed_point_le g hg O B t.salt t.viewSK t.ephemSK t.spendSK z hfix).trans ?_)
    (by positivity)).trans_eq (add_div _ _ _)
  rw [Finset.sum_add_distrib]
  exact add_le_add le_rfl ((ENNReal.toReal_sum fun _ _ => toOuterMeasure_ne_top _ _).symm.le.trans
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

/-- **BF-ROM Recipient Unlinkability Conditional on `DDH`.** -/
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
