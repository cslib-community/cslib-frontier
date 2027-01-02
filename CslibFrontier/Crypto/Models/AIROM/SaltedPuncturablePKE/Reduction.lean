/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPuncturablePKE.Defs
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Product.Reindex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Internal Reduction Helpers for Salted Tag-Puncturable PKE

Internal module proving the `BitFixingOracle` reindexing lemma (`comapBF`, `eval_simulate_equiv`)
and the exact `1 / |Tag|` distinguishing advantage identity relating `wrapPunToECIES` over
`Salt x Tag` to the adaptive forward-secret `PUN-IND$-CPA` and `PUN-IND-CPA` experiments. Not
re-exported by `CslibFrontier.Crypto.Models.AIROM.SaltedPuncturablePKE`.
-/

namespace Cslib.Crypto.AIROM.SaltedPuncturablePKE

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-- Pull back a `BitFixingOracle` along an equivalence of query domains. -/
public def comapBF {D D' R : Type} {P : ℕ}
    (e : D ≃ D') (O : BitFixingOracle D' R P) : BitFixingOracle D R P where
  fixed := O.fixed.map e.symm.toEmbedding
  card_le := by simpa only [Finset.card_map] using O.card_le
  vals := fun d => O.vals (e d)

private theorem comapBF_toPMF {D D' R : Type} [Fintype D] [DecidableEq D] [Fintype D']
    [DecidableEq D'] [Fintype R] [Nonempty R] {P : ℕ}
    (e : D ≃ D') (O : BitFixingOracle D' R P) :
    (comapBF e O).toPMF = O.toPMF.map (fun H d => H (e d)) := by
  rw [BitFixingOracle.toPMF_eq_pi, BitFixingOracle.toPMF_eq_pi]
  let p : D' → PMF R := fun d' =>
    if d' ∈ O.fixed then PMF.pure (O.vals d') else PMF.uniformOfFintype R
  have h := Probability.PMF.pi_map_piCongrLeft_symm p e
  have hfun : (fun d => p (e d)) =
      (fun d => if d ∈ (comapBF e O).fixed then PMF.pure ((comapBF e O).vals d)
        else PMF.uniformOfFintype R) := funext fun d => by
    simp [p, comapBF]
  rw [hfun] at h
  exact h.symm

/-- Reindexing an oracle computation along `e : Equiv D D'` matches running against
`comapBF e O`. -/
public theorem eval_simulate_equiv {D D' R : Type} [Fintype D] [DecidableEq D] [Fintype D']
    [DecidableEq D'] [Fintype R] [Nonempty R] {P : ℕ}
    (e : D ≃ D') (O : BitFixingOracle D' R P)
    (prog : ProbOracleComp (fun _ : D => R) Bool) :
    evalAgainstOracle O.toPMF
        (ProbOracleComp.simulate (fun d => ProbOracleComp.query (e d)) prog) =
      evalAgainstOracle (comapBF e O).toPMF prog := by
  simp only [evalAgainstOracle, comapBF_toPMF, PMF.bind_map, Function.comp_def,
    run_simulate, run_query]

private theorem puncList_update_eq {Tag : Type} {q : ℕ} [DecidableEq Tag]
    (xRest : Tag → ZMod q) (gStar : Tag) (xStar : ZMod q) (extra : List Tag) :
    puncList (fun t => some (xRest t)) (gStar :: extra) =
      puncList (fun t => some (Function.update xRest gStar xStar t)) (gStar :: extra) := by
  funext t
  simp only [puncList_apply, List.mem_cons]
  by_cases ht : t = gStar <;> simp [ht]

private theorem uniform_update_sum_eq {Tag : Type} [Fintype Tag] [DecidableEq Tag]
    {q : ℕ} [NeZero q] (gStar : Tag) (f : (Tag → ZMod q) → ℝ) :
    (∑ xStar : ZMod q, ∑ xRest : Tag → ZMod q, f (Function.update xRest gStar xStar)) =
      (q : ℝ) * ∑ x : Tag → ZMod q, f x := by
  let swap : ZMod q × (Tag → ZMod q) → ZMod q × (Tag → ZMod q) :=
    fun (xStar, xRest) => (xRest gStar, Function.update xRest gStar xStar)
  have hinv : Function.Involutive swap := fun (_, _) =>
    Prod.ext (by simp [swap]) (by simp only [swap, Function.update_idem, Function.update_eq_self])
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv hinv.toPerm (fun p => f (Function.update p.2 gStar p.1))
    (fun p => f p.2) (fun _ => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

private abbrev PunCh (Salt Tag G Req : Type) (q mLen : ℕ) :=
  Salt → (Tag → ZMod q) → ZMod q → Tag → Req →
    ProbOracleComp (fun _ : SaltedPunPKEDomain Salt Tag G => BitString mLen) (BitString mLen)

private def runStage2 {Salt Tag G State Req : Type} {q mLen : ℕ}
    [DecidableEq Tag] [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (B : SaltedPunPKEOnline Salt Tag G State Req q mLen)
    (ch : PunCh Salt Tag G Req q mLen) (a : Salt) (x : Tag → ZMod q) (r : ZMod q)
    (tag : Tag) (extra : List Tag) (req : Req) (st : State) :
    ProbOracleComp (fun _ : SaltedPunPKEDomain Salt Tag G => BitString mLen) Bool :=
  ch a x r tag req >>= fun body =>
    B (a, fun t => x t • g, some (st, puncList (fun t => some (x t)) (tag :: extra),
      ⟨tag, r • g, body⟩)) >>= fun r2 =>
      match r2 with | Sum.inr b => pure b | Sum.inl _ => pure false

private noncomputable def runPunBody {Salt Tag G State Req : Type} {q mLen : ℕ}
    [DecidableEq Tag] [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (B : SaltedPunPKEOnline Salt Tag G State Req q mLen)
    (keep : Tag → Bool) (ch : PunCh Salt Tag G Req q mLen)
    (a : Salt) (x : Tag → ZMod q) (r : ZMod q) :
    ProbOracleComp (fun _ : SaltedPunPKEDomain Salt Tag G => BitString mLen) Bool :=
  B (a, fun t => x t • g, none) >>= fun r1 =>
    match r1 with
    | Sum.inr b => pure b
    | Sum.inl ((tag, extra, req), st) =>
      if keep tag then runStage2 g B ch a x r tag extra req st
      else ProbOracleComp.sample ($ᵗ Bool)

private theorem eval_stage_diff {Salt Tag G State Req : Type} {q mLen : ℕ}
    [DecidableEq Tag] [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (B : SaltedPunPKEOnline Salt Tag G State Req q mLen)
    (ch₀ ch₁ : PunCh Salt Tag G Req q mLen)
    (H : SaltedPunPKEDomain Salt Tag G → BitString mLen)
    (a : Salt) (x : Tag → ZMod q) (r : ZMod q) (keep : Tag → Bool) :
    ((ProbComp.eval ((runPunBody g B keep ch₀ a x r).run fun d => pure (H d))) true).toReal -
      ((ProbComp.eval ((runPunBody g B keep ch₁ a x r).run fun d => pure (H d))) true).toReal =
      ∑' r1 : (SaltedPunPKEReq Tag Req × State) ⊕ Bool,
        ((ProbComp.eval ((B (a, fun t => x t • g, none)).run fun d => pure (H d))) r1).toReal *
          match r1 with
          | Sum.inr _ => 0
          | Sum.inl ((tag, extra, req), st) =>
            if keep tag then
              ((ProbComp.eval ((runStage2 g B ch₀ a x r tag extra req st).run
                fun d => pure (H d))) true).toReal -
              ((ProbComp.eval ((runStage2 g B ch₁ a x r tag extra req st).run
                fun d => pure (H d))) true).toReal
            else 0 := by
  have hs (ch : PunCh Salt Tag G Req q mLen) := Probability.PMF.summable_toReal_mul_of_abs_le
    (ProbComp.eval ((B (a, fun t => x t • g, none)).run fun d => pure (H d)))
    (fun r1 => (ProbComp.eval ((match r1 with
      | Sum.inr b => pure b
      | Sum.inl ((tag, extra, req), st) =>
        if keep tag then runStage2 g B ch a x r tag extra req st
        else ProbOracleComp.sample ($ᵗ Bool)).run fun d => pure (H d)) true).toReal) (C := 1)
    fun _ _ => (abs_of_nonneg ENNReal.toReal_nonneg).trans_le (PMF.toReal_apply_le_one _ true)
  simp only [runPunBody, run_bind, ProbComp.eval_bind, Probability.PMF.bind_apply_toReal_tsum]
  refine ((hs ch₀).tsum_sub (hs ch₁)).symm.trans (congrArg tsum (funext fun r1 =>
    (mul_sub ..).symm.trans (congrArg _ ?_)))
  cases r1 with
  | inr _ => exact sub_self _
  | inl p => by_cases hk : keep p.1.1 <;> simp [hk]

private theorem abs_toReal_sub_le_one (μ ν : PMF Bool) :
    |(μ true).toReal - (ν true).toReal| ≤ 1 :=
  abs_sub_le_iff.mpr
    ⟨by linarith [PMF.toReal_apply_le_one μ true, ENNReal.toReal_nonneg (a := ν true)],
     by linarith [PMF.toReal_apply_le_one ν true, ENNReal.toReal_nonneg (a := μ true)]⟩

private theorem sum_tag_wrap_diff_eq {Salt Tag G State Req : Type} {q mLen : ℕ}
    [Fintype Tag] [DecidableEq Tag] [AddCommGroup G] [Module (ZMod q) G] [NeZero q]
    (g : G) (B : SaltedPunPKEOnline Salt Tag G State Req q mLen)
    (ch₀ ch₁ : PunCh Salt Tag G Req q mLen)
    (H : SaltedPunPKEDomain Salt Tag G → BitString mLen) (a : Salt) (r : ZMod q) :
    (∑ gStar : Tag, ∑ xStar : ZMod q, ∑ xRest : Tag → ZMod q,
      (((ProbComp.eval ((runPunBody g B (fun t => decide (t = gStar)) ch₀ a
          (Function.update xRest gStar xStar) r).run fun d => pure (H d))) true).toReal -
       ((ProbComp.eval ((runPunBody g B (fun t => decide (t = gStar)) ch₁ a
          (Function.update xRest gStar xStar) r).run fun d => pure (H d))) true).toReal)) =
    (q : ℝ) * ∑ x : Tag → ZMod q,
      (((ProbComp.eval ((runPunBody g B (fun _ => true) ch₀ a x r).run
          fun d => pure (H d))) true).toReal -
       ((ProbComp.eval ((runPunBody g B (fun _ => true) ch₁ a x r).run
          fun d => pure (H d))) true).toReal) := by
  have h1 (gStar : Tag) := uniform_update_sum_eq gStar fun x =>
    ((ProbComp.eval ((runPunBody g B (fun t => decide (t = gStar)) ch₀ a x r).run
      fun d => pure (H d))) true).toReal -
    ((ProbComp.eval ((runPunBody g B (fun t => decide (t = gStar)) ch₁ a x r).run
      fun d => pure (H d))) true).toReal
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  have hsum (gStar : Tag) := Probability.PMF.summable_toReal_mul_of_abs_le
    (ProbComp.eval ((B (a, fun t => x t • g, none)).run fun d => pure (H d)))
    (fun r1 => match r1 with
      | Sum.inr _ => 0
      | Sum.inl ((tag, extra, req), st) =>
        if decide (tag = gStar) then
          ((ProbComp.eval ((runStage2 g B ch₀ a x r tag extra req st).run
            fun d => pure (H d))) true).toReal -
          ((ProbComp.eval ((runStage2 g B ch₁ a x r tag extra req st).run
            fun d => pure (H d))) true).toReal
        else 0)
    (C := 1) fun r1 _ => by
      cases r1 with
      | inr _ => simp
      | inl p =>
        dsimp only
        split_ifs <;> first | exact abs_toReal_sub_le_one _ _ | simp
  simp_rw [eval_stage_diff]
  rw [← Summable.tsum_finsetSum (fun gStar _ => hsum gStar)]
  exact congrArg tsum (funext fun r1 => by
    cases r1 with
    | inr _ => simp
    | inl p => simp only [← Finset.mul_sum, ↓reduceIte, decide_eq_true_eq, Finset.sum_ite_eq,
        Finset.mem_univ])

private theorem eval_wrap_eq {Salt Tag G State Req : Type} {q mLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    [AddCommGroup G] [Module (ZMod q) G] [NeZero q]
    (g : G) (B : SaltedPunPKEOnline Salt Tag G State Req q mLen)
    (H : SaltedPunPKEDomain Salt Tag G → BitString mLen)
    (loop : Salt × Tag → ZMod q → ZMod q →
      ProbOracleComp (fun _ : SaltedECIES.SaltedECIESDomain (Salt × Tag) G => BitString mLen) Bool)
    (chE : Salt × Tag → ZMod q → ZMod q → Req → ProbOracleComp
      (fun _ : SaltedECIES.SaltedECIESDomain (Salt × Tag) G => BitString mLen) (BitString mLen))
    (ch : PunCh Salt Tag G Req q mLen)
    (hloop : ∀ ag xStar r,
      ProbComp.eval ((loop ag xStar r).run fun d => pure (H (punDomainEquiv Salt Tag G d))) =
        (ProbComp.eval ((wrapPunToECIES g B (ag, xStar • g, none)).run
          fun d => pure (H (punDomainEquiv Salt Tag G d)))).bind fun r1 =>
          ProbComp.eval ((match r1 with
            | Sum.inr b => pure b
            | Sum.inl (req, st) =>
              chE ag xStar r req >>= fun body =>
                wrapPunToECIES g B (ag, xStar • g, some (st, (r • g, body))) >>= fun r2 =>
                  match r2 with | Sum.inr b => pure b | Sum.inl _ => pure false).run
            fun d => pure (H (punDomainEquiv Salt Tag G d))))
    (hch : ∀ a gStar xStar r xRest req,
      (chE (a, gStar) xStar r req).run (fun d => pure (H (punDomainEquiv Salt Tag G d))) =
        (ch a (Function.update xRest gStar xStar) r gStar req).run (fun d => pure (H d))) :
    (PMF.uniformOfFintype (Salt × Tag)).bind (fun ag =>
      (PMF.uniformOfFintype (ZMod q)).bind fun xStar =>
        (PMF.uniformOfFintype (ZMod q)).bind fun r =>
          ProbComp.eval ((loop ag xStar r).run fun d => pure (H (punDomainEquiv Salt Tag G d)))) =
    (PMF.uniformOfFintype Salt).bind fun a =>
      (PMF.uniformOfFintype Tag).bind fun gStar => (PMF.uniformOfFintype (ZMod q)).bind
        fun xStar => (PMF.uniformOfFintype (ZMod q)).bind fun r =>
          (PMF.uniformOfFintype (Tag → ZMod q)).bind fun xRest =>
            ProbComp.eval ((runPunBody g B (fun t => decide (t = gStar)) ch a
              (Function.update xRest gStar xStar) r).run fun d => pure (H d)) := by
  simp_rw [hloop]
  simp only [← PMF.uniformOfFintype_prod, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun gStar =>
    congrArg (PMF.bind _) (funext fun xStar => congrArg (PMF.bind _) (funext fun r => ?_))))
  simp only [wrapPunToECIES, runPunBody, run_bind, run_sample, run_liftPunQuery,
    ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun xRest => ?_)
  have hpk : (fun t => if t = gStar then xStar • g else xRest t • g) =
      (fun t => Function.update xRest gStar xStar t • g) :=
    funext fun t => by by_cases ht : t = gStar <;> simp [ht]
  rw [hpk]
  refine congrArg (PMF.bind _) (funext fun r1 => ?_)
  cases r1 with
  | inr b => simp [PMF.pure_bind]
  | inl p =>
    rcases p with ⟨⟨tag, extra, req⟩, st⟩
    by_cases ht : tag = gStar
    · subst ht
      simp only [↓reduceIte, decide_true, runStage2, run_bind, run_pure, run_liftPunQuery,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind,
        puncList_update_eq xRest tag xStar extra, hch a tag xStar r xRest req]
      refine congrArg (PMF.bind _) (funext fun _ =>
        congrArg (PMF.bind _) (funext fun r2 => by cases r2 <;> simp [PMF.pure_bind]))
    · simp only [ht, ↓reduceIte, decide_false, Bool.false_eq_true, run_bind, run_sample, run_pure,
        ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind, PMF.bind_pure]

private theorem pun_diff_avg_eq {Salt Tag G State Req : Type} {q mLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    [AddCommGroup G] [Module (ZMod q) G] [NeZero q]
    (g : G) (B : SaltedPunPKEOnline Salt Tag G State Req q mLen)
    (ch₀ ch₁ : PunCh Salt Tag G Req q mLen)
    (H : SaltedPunPKEDomain Salt Tag G → BitString mLen) :
    (((PMF.uniformOfFintype Salt).bind fun a =>
      (PMF.uniformOfFintype Tag).bind fun gStar => (PMF.uniformOfFintype (ZMod q)).bind
        fun xStar => (PMF.uniformOfFintype (ZMod q)).bind fun r =>
          (PMF.uniformOfFintype (Tag → ZMod q)).bind fun xRest =>
            ProbComp.eval ((runPunBody g B (fun t => decide (t = gStar)) ch₀ a
              (Function.update xRest gStar xStar) r).run fun d => pure (H d))) true).toReal -
    (((PMF.uniformOfFintype Salt).bind fun a =>
      (PMF.uniformOfFintype Tag).bind fun gStar => (PMF.uniformOfFintype (ZMod q)).bind
        fun xStar => (PMF.uniformOfFintype (ZMod q)).bind fun r =>
          (PMF.uniformOfFintype (Tag → ZMod q)).bind fun xRest =>
            ProbComp.eval ((runPunBody g B (fun t => decide (t = gStar)) ch₁ a
              (Function.update xRest gStar xStar) r).run fun d => pure (H d))) true).toReal =
    (Fintype.card Tag : ℝ)⁻¹ *
      ((((PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype (Tag → ZMod q)).bind fun x => (PMF.uniformOfFintype (ZMod q)).bind
          fun r => ProbComp.eval ((runPunBody g B (fun _ => true) ch₀ a x r).run
            fun d => pure (H d))) true).toReal -
       (((PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype (Tag → ZMod q)).bind fun x => (PMF.uniformOfFintype (ZMod q)).bind
          fun r => ProbComp.eval ((runPunBody g B (fun _ => true) ch₁ a x r).run
            fun d => pure (H d))) true).toReal) := by
  simp only [Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal,
    ZMod.card, ← Finset.mul_sum, ← Finset.sum_sub_distrib, ← mul_sub]
  have hmid (a : Salt) :=
    ((Finset.sum_congr rfl fun (_ : Tag) _ =>
        Finset.sum_comm (s := Finset.univ (α := ZMod q)) (t := Finset.univ (α := ZMod q))).trans
      Finset.sum_comm).trans <|
      (Finset.sum_congr rfl fun r _ => sum_tag_wrap_diff_eq g B ch₀ ch₁ H a r).trans <|
        (Finset.mul_sum ..).symm.trans (congrArg _ Finset.sum_comm)
  simp_rw [hmid, ← Finset.mul_sum]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne q),
    Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Tag)),
    Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Salt)),
    Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Tag → ZMod q))]

/-- Exact `1 / |Tag|` scaling between the `BF-ROM` distinguishing advantage of `B` and that of
`wrapPunToECIES g B`. -/
public theorem bfrom_pun_adv_eq_mul_card {Salt Tag G State Req : Type} {q mLen P : ℕ}
    [Fintype Salt] [DecidableEq Salt]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]
    (g : G) (O : BitFixingOracle (SaltedPunPKEDomain Salt Tag G) (BitString mLen) P)
    (B : SaltedPunPKEOnline Salt Tag G State Req q mLen)
    (expE₀ expE₁ :
      SaltedECIES.SaltedECIESOnline (Salt × Tag) G (WrapPunState Tag G State q) Req mLen →
      ProbOracleComp (fun _ : SaltedECIES.SaltedECIESDomain (Salt × Tag) G => BitString mLen) Bool)
    (expP₀ expP₁ : ProbOracleComp (fun _ : SaltedPunPKEDomain Salt Tag G => BitString mLen) Bool)
    (hadvE : ∀ (H : SaltedPunPKEDomain Salt Tag G → BitString mLen),
      Pr[ProbComp.eval ((expE₀ (wrapPunToECIES g B)).run fun d =>
          pure (H (punDomainEquiv Salt Tag G d)))] -
      Pr[ProbComp.eval ((expE₁ (wrapPunToECIES g B)).run fun d =>
          pure (H (punDomainEquiv Salt Tag G d)))] =
      (Fintype.card Tag : ℝ)⁻¹ *
        (Pr[ProbComp.eval (expP₀.run fun d => pure (H d))] -
         Pr[ProbComp.eval (expP₁.run fun d => pure (H d))])) :
    (Game.advantage (evalAgainstOracle O.toPMF expP₀) (evalAgainstOracle O.toPMF expP₁) : ℝ) =
      (Fintype.card Tag : ℝ) *
        (Game.advantage
          (bfromGame (comapBF (punDomainEquiv Salt Tag G) O) expE₀ (wrapPunToECIES g B))
          (bfromGame (comapBF (punDomainEquiv Salt Tag G) O) expE₁ (wrapPunToECIES g B)) : ℝ) := by
  have hTpos : (0 : ℝ) < Fintype.card Tag := Nat.cast_pos.mpr Fintype.card_pos
  have hgap :
      ((evalAgainstOracle O.toPMF expP₀) true).toReal -
        ((evalAgainstOracle O.toPMF expP₁) true).toReal =
      (Fintype.card Tag : ℝ) *
        (((bfromGame (comapBF (punDomainEquiv Salt Tag G) O) expE₀ (wrapPunToECIES g B))
            true).toReal -
         ((bfromGame (comapBF (punDomainEquiv Salt Tag G) O) expE₁ (wrapPunToECIES g B))
            true).toReal) := by
    simp only [bfromGame, evalAgainstOracle, comapBF_toPMF, PMF.bind_map, Function.comp_def,
      Probability.PMF.bind_apply_toReal, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [← mul_sub, ← mul_sub, hadvE H]
    field_simp [hTpos.ne']
  rw [Game.coe_advantage, Game.coe_advantage]
  change |((evalAgainstOracle O.toPMF expP₀) true).toReal -
      ((evalAgainstOracle O.toPMF expP₁) true).toReal| =
    (Fintype.card Tag : ℝ) *
      |((bfromGame (comapBF (punDomainEquiv Salt Tag G) O) expE₀ (wrapPunToECIES g B))
          true).toReal -
       ((bfromGame (comapBF (punDomainEquiv Salt Tag G) O) expE₁ (wrapPunToECIES g B))
          true).toReal|
  rw [hgap, abs_mul, abs_of_pos hTpos]

/-- Exact per-oracle `1 / |Tag|` difference identity for `PUN-IND$-CPA`. -/
public theorem pun_real_rand_diff_eq {Salt Tag G State Req : Type} {q mLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    [AddCommGroup G] [Module (ZMod q) G] [NeZero q]
    (g : G) (sel : Req → BitString mLen) (B : SaltedPunPKEOnline Salt Tag G State Req q mLen)
    (H : SaltedPunPKEDomain Salt Tag G → BitString mLen) :
    Pr[ProbComp.eval ((SaltedECIES.saltedECIESRealExp (Salt := Salt × Tag) q g sel
        (wrapPunToECIES g B)).run fun d => pure (H (punDomainEquiv Salt Tag G d)))] -
    Pr[ProbComp.eval ((SaltedECIES.saltedECIESRandExp (Salt := Salt × Tag) q g
        (wrapPunToECIES g B)).run fun d => pure (H (punDomainEquiv Salt Tag G d)))] =
    (Fintype.card Tag : ℝ)⁻¹ *
      (Pr[ProbComp.eval ((saltedPunPKERealExp q g sel B).run fun d => pure (H d))] -
       Pr[ProbComp.eval ((saltedPunPKERandExp q g B).run fun d => pure (H d))]) := by
  let chR : PunCh Salt Tag G Req q mLen := fun a x r tag req =>
    ProbOracleComp.query (a, tag, x tag • g, r • g, (r * x tag) • g) >>= (pure <| sel req + ·)
  let chU : PunCh Salt Tag G Req q mLen := fun _ _ _ _ _ =>
    ProbOracleComp.sample ($ᵗ BitString mLen)
  have hE₀ := eval_wrap_eq g B H
    (fun ag xStar r => SaltedECIES.saltedECIESRealLoop g sel ag xStar r (wrapPunToECIES g B))
    (fun ag xStar r req => ProbOracleComp.query (ag, xStar • g, r • g, (r * xStar) • g) >>=
      (pure <| sel req + ·)) chR
    (fun _ _ _ => by
      rw [SaltedECIES.saltedECIESRealLoop, run_bind, ProbComp.eval_bind]
      exact congrArg (PMF.bind _) (funext fun r1 => by
        cases r1 with
        | inr _ => rfl
        | inl _ =>
          exact congrArg (fun q => ProbComp.eval (ProbOracleComp.run q _)) <| by
            simp only [bind_assoc, pure_bind]
            exact congrArg (Bind.bind _) (funext fun _ =>
              congrArg (Bind.bind _) (funext fun r2 => by cases r2 <;> rfl))))
    (fun _ _ _ _ _ _ => by
      simp only [chR, run_bind, run_query, run_pure, Function.update_self]
      rfl)
  have hE₁ := eval_wrap_eq g B H
    (fun ag xStar r => SaltedECIES.saltedECIESRandLoop g ag xStar r (wrapPunToECIES g B))
    (fun _ _ _ _ => ProbOracleComp.sample ($ᵗ BitString mLen)) chU
    (fun _ _ _ => by
      rw [SaltedECIES.saltedECIESRandLoop, run_bind, ProbComp.eval_bind]
      exact congrArg (PMF.bind _) (funext fun r1 => by
        cases r1 with
        | inr _ => rfl
        | inl _ =>
          exact congrArg (fun q => ProbComp.eval (ProbOracleComp.run q _))
            (congrArg (Bind.bind _) (funext fun _ =>
              congrArg (Bind.bind _) (funext fun r2 => by cases r2 <;> rfl)))))
    (fun _ _ _ _ _ _ => by simp only [chU, run_sample])
  change (ProbComp.eval _ true).toReal - (ProbComp.eval _ true).toReal =
    (Fintype.card Tag : ℝ)⁻¹ * ((ProbComp.eval _ true).toReal - (ProbComp.eval _ true).toReal)
  simp only [SaltedECIES.saltedECIESRealExp, SaltedECIES.saltedECIESRandExp,
    saltedPunPKERealExp, saltedPunPKERandExp, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  rw [hE₀, hE₁]
  refine (pun_diff_avg_eq g B chR chU H).trans (congrArg _ (congrArg₂ (· - ·) ?_ ?_))
  · refine congrArg (fun μ : PMF Bool => (μ true).toReal) ?_
    simp only [saltedPunPKERealLoop, runPunBody, runStage2, chR, run_bind,
      ProbComp.eval_bind, bind_assoc, pure_bind, ↓reduceIte]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg _ (funext fun r1 => by cases r1 <;> rfl))))
  · refine congrArg (fun μ : PMF Bool => (μ true).toReal) ?_
    simp only [saltedPunPKERandLoop, runPunBody, runStage2, chU, run_bind,
      ProbComp.eval_bind, ↓reduceIte]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg _ (funext fun r1 => by cases r1 <;> rfl))))

/-- Exact per-oracle `1 / |Tag|` difference identity for left-vs-right `PUN-IND-CPA`. -/
public theorem pun_lr_diff_eq {Salt Tag G State : Type} {q mLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    [AddCommGroup G] [Module (ZMod q) G] [NeZero q]
    (g : G) (B : SaltedPunPKEOnline Salt Tag G State (BitString mLen × BitString mLen) q mLen)
    (H : SaltedPunPKEDomain Salt Tag G → BitString mLen) :
    Pr[ProbComp.eval ((SaltedECIES.saltedECIESLRExp (Salt := Salt × Tag) q g false
        (wrapPunToECIES g B)).run fun d => pure (H (punDomainEquiv Salt Tag G d)))] -
    Pr[ProbComp.eval ((SaltedECIES.saltedECIESLRExp (Salt := Salt × Tag) q g true
        (wrapPunToECIES g B)).run fun d => pure (H (punDomainEquiv Salt Tag G d)))] =
    (Fintype.card Tag : ℝ)⁻¹ *
      (Pr[ProbComp.eval ((saltedPunPKELRExp q g false B).run fun d => pure (H d))] -
       Pr[ProbComp.eval ((saltedPunPKELRExp q g true B).run fun d => pure (H d))]) := by
  have hF := pun_real_rand_diff_eq g (fun p : BitString mLen × BitString mLen => p.1) B H
  have hT := pun_real_rand_diff_eq g (fun p : BitString mLen × BitString mLen => p.2) B H
  simp only [SaltedECIES.saltedECIESLRExp, saltedPunPKELRExp, Bool.false_eq_true, ↓reduceIte]
  linarith

end Cslib.Crypto.AIROM.SaltedPuncturablePKE
