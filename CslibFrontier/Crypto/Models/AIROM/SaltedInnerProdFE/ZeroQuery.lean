/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedInnerProdFE.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Positivity

/-!
# Unconditional `T = 0` `BF-ROM` Selective IND-CPA Bound for Salted RO IPFE

Proves `bfrom_saltedIPFE_zero_le`: against any `P`-bit-fixing oracle `O` on
`Salt x ((Fin ell -> G) x G) x Fin ell -> G` and any `0`-RO-query adversary `B`, the selective
IND-CPA distinguishing advantage of salted RO IPFE is at most `P / (|Salt| * |F| ^ (ell + 1))`
with no DDH assumption, by resampling unfixed `(a, (mpk, c0))` mask slices via
`Cslib.Crypto.AIROM.toPMF_bind_plantOracle`.

## Main results

* `Cslib.Crypto.AIROM.SaltedInnerProdFE.bfrom_saltedIPFE_zero_le`: unconditional `(P, 0)`-`BF-ROM`
  selective IND-CPA bound `P / (|Salt| * |F| ^ (ell + 1))`.
-/

namespace Cslib.Crypto.AIROM.SaltedInnerProdFE

open Cslib.Probability Cslib.ProbOracleComp

section ZeroQuery

variable {F G Salt State : Type} {ell : ℕ}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]

private def badMaskTriples {P : ℕ}
    (O : BitFixingOracle (SaltedIPFEDomain Salt G ell) G P) :
    Finset (Salt × ((Fin ell → G) × G)) :=
  O.fixed.image fun d => match d with | (a, k, _) => (a, k)

omit [Fintype F] [Module F G] [Fintype Salt] [Nonempty Salt] in
private theorem bind_eval_preLoop_plant_indep
    (x0 x1 : Fin ell → F) (a : Salt) (mpk : Fin ell → G) (keyOf : (Fin ell → F) → F)
    (c0 : G) (encOf0 encOf1 : (Fin ell → G) → SaltedIPFECiphertext G ell)
    (shift : (Fin ell → G) ≃ (Fin ell → G))
    (hshift : ∀ f, encOf1 f = encOf0 (shift f))
    {B : SaltedIPFEOnline F G Salt State ell} (hB : ∀ c, (B c).IsQueryBounded 0)
    (H : SaltedIPFEDomain Salt G ell → G) :
    ∀ (rem : ℕ) (lastKey : Option F) (st : State),
      (uniformOracle (Fin ell) G).bind (fun f =>
        ProbComp.eval ((saltedIPFEPreLoop x0 x1 a mpk keyOf c0 encOf0 B rem lastKey st).run
          fun x => pure (plantOracle a (mpk, c0) H f x))) =
      (uniformOracle (Fin ell) G).bind (fun f =>
        ProbComp.eval ((saltedIPFEPreLoop x0 x1 a mpk keyOf c0 encOf1 B rem lastKey st).run
          fun x => pure (plantOracle a (mpk, c0) H f x)))
  | rem, lastKey, st => by
    unfold saltedIPFEPreLoop
    simp_rw [run_bind, ProbComp.eval_bind,
      ProbOracleComp.eval_run_eq_of_isQueryBounded_zero (hB _) _ H]
    rw [PMF.bind_comm, PMF.bind_comm (uniformOracle (Fin ell) G)]
    refine congrArg (PMF.bind _) (funext fun act => ?_)
    cases act with
    | keyQuery y st' =>
      cases rem with
      | zero => rfl
      | succ rem' =>
        by_cases h : dotProduct y x0 = dotProduct y x1 <;> simp only [h, ↓reduceIte]
        exact bind_eval_preLoop_plant_indep x0 x1 a mpk keyOf c0 encOf0 encOf1 shift hshift hB H
          rem' (some (keyOf y)) st'
    | challenge st' =>
      simp only [run_bind, ProbOracleComp.run_pi_query, pure_bind, plantOracle, and_self,
        ↓reduceIte, hshift]
      conv_lhs =>
        rw [uniformOracle, ← Probability.PMF.uniformOfFintype_map_equiv shift, PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun f =>
        ProbOracleComp.eval_run_eq_of_isQueryBounded_zero
          (by simpa only [mul_zero] using
            isQueryBounded_saltedIPFEPostLoop x0 x1 a mpk keyOf (encOf0 (shift f)) hB rem none st')
          _ _)
    | _ => rfl

omit [Fintype F] [Nonempty Salt] in
private theorem bind_body_eq_of_unfixed {P q : ℕ}
    (g : G) (O : BitFixingOracle (SaltedIPFEDomain Salt G ell) G P)
    (a : Salt) (s : Fin ell → F) (r : F)
    (hfree : (a, (saltedIPFEMpkGen g s, r • g)) ∉ badMaskTriples O)
    {B : SaltedIPFEOnline F G Salt State ell} (hB : ∀ c, (B c).IsQueryBounded 0) :
    O.toPMF.bind (fun H =>
        ProbComp.eval ((saltedIPFEBody g q false a s r B).run fun x => pure (H x))) =
      O.toPMF.bind (fun H =>
        ProbComp.eval ((saltedIPFEBody g q true a s r B).run fun x => pure (H x))) := by
  let mpk := saltedIPFEMpkGen g s
  let c0 := r • g
  have hnotmem : ∀ i : Fin ell, (a, (mpk, c0), i) ∉ O.fixed :=
    fun i hmem => hfree (Finset.mem_image.mpr ⟨_, hmem, rfl⟩)
  conv_lhs => rw [← toPMF_bind_plantOracle O a (mpk, c0) hnotmem]
  conv_rhs => rw [← toPMF_bind_plantOracle O a (mpk, c0) hnotmem]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, saltedIPFEBody, run_bind,
    ProbComp.eval_bind]
  refine congrArg (PMF.bind O.toPMF) (funext fun H => ?_)
  simp_rw [ProbOracleComp.eval_run_eq_of_isQueryBounded_zero (hB _) _ H]
  rw [PMF.bind_comm, PMF.bind_comm (uniformOracle (Fin ell) G)]
  refine congrArg (PMF.bind _) (funext fun act => ?_)
  cases act with
  | commit x0 x1 st =>
    refine bind_eval_preLoop_plant_indep x0 x1 a mpk (saltedIPFEKeyGen s) c0 _ _
      (Equiv.addLeft fun i => (x1 i - x0 i) • g) (fun f => ?_) hB H q none st
    exact congrArg (SaltedIPFECiphertext.mk c0) (funext fun i => by
      simp only [Bool.false_eq_true, ↓reduceIte, Equiv.coe_addLeft, Pi.add_apply, sub_smul]
      abel)
  | _ => rfl

omit [DecidableEq F] [Fintype G] [Nonempty Salt] in
private theorem card_bad_param_le {P : ℕ} {g : G} (hg : g ≠ 0)
    (O : BitFixingOracle (SaltedIPFEDomain Salt G ell) G P) :
    (Finset.univ.filter fun (p : Salt × (Fin ell → F) × F) =>
      match p with
      | (a, s, r) => (a, (saltedIPFEMpkGen g s, r • g)) ∈ badMaskTriples O).card ≤ P := by
  refine (Finset.card_le_card_of_injOn
    (fun (p : Salt × (Fin ell → F) × F) =>
      match p with | (a, s, r) => (a, (saltedIPFEMpkGen g s, r • g)))
    (fun _ hp => (Finset.mem_filter.mp hp).2) ?_).trans (Finset.card_image_le.trans O.card_le)
  rintro ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h
  rcases Prod.mk.inj h with ⟨rfl, hsr⟩
  rcases Prod.mk.inj hsr with ⟨hs, hr⟩
  exact Prod.ext rfl (Prod.ext (funext fun i => smul_left_injective F hg (congrFun hs i))
    (smul_left_injective F hg hr))

private theorem bfromGame_saltedIPFEExp_eq_bind_params {P q : ℕ}
    (g : G) (O : BitFixingOracle (SaltedIPFEDomain Salt G ell) G P)
    (B : SaltedIPFEOnline F G Salt State ell) (side : Bool) :
    bfromGame O (saltedIPFEExp g q side) B =
      (PMF.uniformOfFintype (Salt × (Fin ell → F) × F)).bind fun (a, s, r) =>
        O.toPMF.bind fun H =>
          ProbComp.eval ((saltedIPFEBody g q side a s r B).run fun x => pure (H x)) := by
  unfold bfromGame evalAgainstOracle saltedIPFEExp
  simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [bind_comm_triple, ← Cslib.Probability.PMF.uniformOfFintype_prod Salt ((Fin ell → F) × F)]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def,
    ← Cslib.Probability.PMF.uniformOfFintype_prod (Fin ell → F) F]

/-- **Unconditional `(P, 0)`-`BF-ROM` Selective IND-CPA Bound.** Against any `P`-bit-fixing
oracle `O` and any `0`-RO-query adversary `B`, the selective IND-CPA advantage of salted RO IPFE is
at most `P / (|Salt| * |F| ^ (ell + 1))` with no DDH assumption. Valid for all `P`, `q`, `ell`, `g`,
and `|Salt| >= 1`. -/
public theorem bfrom_saltedIPFE_zero_le {P q : ℕ}
    (g : G)
    (O : BitFixingOracle (SaltedIPFEDomain Salt G ell) G P)
    (B : SaltedIPFEOnline F G Salt State ell)
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.advantage (bfromGame O (saltedIPFEExp g q false) B)
      (bfromGame O (saltedIPFEExp g q true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card F : ℝ) ^ (ell + 1)) := by
  by_cases hg : g = 0
  · subst hg
    rw [show saltedIPFEExp (F := F) (Salt := Salt) (State := State) (ell := ell) (0 : G) q false =
        saltedIPFEExp (0 : G) q true from
      funext fun _ => by simp [saltedIPFEExp, saltedIPFEBody, saltedIPFEMpkGen],
      Game.coe_advantage, sub_self, abs_zero]
    positivity
  let Params := Salt × (Fin ell → F) × F
  let bad : Finset Params := Finset.univ.filter fun (a, s, r) =>
    (a, (saltedIPFEMpkGen g s, r • g)) ∈ badMaskTriples O
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    bfromGame_saltedIPFEExp_eq_bind_params g O B false,
    bfromGame_saltedIPFEExp_eq_bind_params g O B true,
    Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal]
  simp_rw [Probability.PMF.uniformOfFintype_apply_toReal]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card Params : ℝ)⁻¹), ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun p : Params => if p ∈ bad then (1 : ℝ) else 0) ?_))
      (by positivity)).trans ?_
  · rintro ⟨a, s, r⟩ _
    by_cases hp : (a, s, r) ∈ bad
    · rw [ite_eq_left hp]
      simpa only [Game.coe_advantage, Game.coe_succProbability] using
        NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)
    · rw [ite_eq_right hp,
        bind_body_eq_of_unfixed g O a s r (by simpa [bad] using hp) hB, sub_self, abs_zero]
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← div_eq_inv_mul, show (Fintype.card Params : ℝ) =
        (Fintype.card Salt : ℝ) * (Fintype.card F : ℝ) ^ (ell + 1) by
      simp only [Params, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_succ]
      push_cast
      ring]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_bad_param_le hg O)) (by positivity)

end ZeroQuery

end Cslib.Crypto.AIROM.SaltedInnerProdFE
