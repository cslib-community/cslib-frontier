/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedInnerProdFE.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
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
open scoped NNReal ENNReal Probability

section ZeroQuery

variable {F G Salt State : Type} {ell : ℕ}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]

private def badMaskTriples {P : ℕ}
    (O : BitFixingOracle (SaltedIPFEDomain Salt G ell) G P) :
    Finset (Salt × ((Fin ell → G) × G)) :=
  O.fixed.image fun d => match d with | (a, k, _) => (a, k)

private theorem run_eq_of_isQueryBounded_eq_zero {D R α : Type} {n : ℕ}
    {p : ProbOracleComp (fun _ : D => R) α} (hp : p.IsQueryBounded n) (hn : n = 0)
    (H1 H2 : D → R) :
    p.run (fun x => pure (H1 x)) = p.run (fun x => pure (H2 x)) := by
  induction hp with
  | pure a _ => rfl
  | liftBind q cont m _ ih =>
    cases q with
    | inl d =>
      simp only [Sum.elim_inl] at *
      have hm : m = 0 := by omega
      change (ProbOracleComp.run (OracleComp.query (Sum.inl d) >>= cont) _) =
        (ProbOracleComp.run (OracleComp.query (Sum.inl d) >>= cont) _)
      rw [run_bind, run_bind]
      exact congrArg (_ >>= ·) (funext fun x => ih x hm)
    | inr d =>
      simp only [Sum.elim_inr] at *
      omega

private theorem run_eq_of_isQueryBounded_zero {D R α : Type}
    {p : ProbOracleComp (fun _ : D => R) α} (hp : p.IsQueryBounded 0)
    (H1 H2 : D → R) :
    p.run (fun x => pure (H1 x)) = p.run (fun x => pure (H2 x)) :=
  run_eq_of_isQueryBounded_eq_zero hp rfl H1 H2

omit [Fintype F] [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] in
private theorem eval_postLoop_eq_of_zero
    (x0 x1 : Fin ell → F) (a : Salt) (mpk : Fin ell → G) (keyOf : (Fin ell → F) → F)
    (ct : SaltedIPFECiphertext G ell) {B : SaltedIPFEOnline F G Salt State ell}
    (hB : ∀ c, (B c).IsQueryBounded 0) (H1 H2 : SaltedIPFEDomain Salt G ell → G)
    (rem : ℕ) (lastKey : Option F) (st : State) :
    ProbComp.eval ((saltedIPFEPostLoop x0 x1 a mpk keyOf ct B rem lastKey st).run
      fun x => pure (H1 x)) =
    ProbComp.eval ((saltedIPFEPostLoop x0 x1 a mpk keyOf ct B rem lastKey st).run
      fun x => pure (H2 x)) := by
  have hq : (saltedIPFEPostLoop x0 x1 a mpk keyOf ct B rem lastKey st).IsQueryBounded 0 := by
    simpa only [mul_zero] using isQueryBounded_saltedIPFEPostLoop x0 x1 a mpk keyOf ct hB rem
      lastKey st
  exact congrArg ProbComp.eval (run_eq_of_isQueryBounded_zero hq H1 H2)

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
    have hstep (encOf : (Fin ell → G) → SaltedIPFECiphertext G ell) (f : Fin ell → G) :
        ProbComp.eval ((saltedIPFEPreLoop x0 x1 a mpk keyOf c0 encOf B rem lastKey st).run
          fun x => pure (plantOracle a (mpk, c0) H f x)) =
        (ProbComp.eval ((B ⟨a, some mpk, none, lastKey, some st⟩).run
          fun x => pure (H x))).bind fun act =>
          match act with
          | .guess b => PMF.pure b
          | .commit _ _ _ => PMF.pure false
          | .keyQuery y st' =>
            match rem with
            | 0 => PMF.pure false
            | rem' + 1 =>
              if innerProd y x0 = innerProd y x1 then
                ProbComp.eval ((saltedIPFEPreLoop x0 x1 a mpk keyOf c0 encOf B rem'
                  (some (keyOf y)) st').run fun x => pure (plantOracle a (mpk, c0) H f x))
              else PMF.pure false
          | .challenge st' =>
            ProbComp.eval ((saltedIPFEPostLoop x0 x1 a mpk keyOf (encOf f) B rem none st').run
              fun x => pure (H x)) := by
      unfold saltedIPFEPreLoop
      rw [run_bind, ProbComp.eval_bind, run_eq_of_isQueryBounded_zero (hB _) _ H]
      refine congrArg (PMF.bind _) (funext fun act => ?_)
      cases act with
      | guess b => rfl
      | commit _ _ _ => rfl
      | keyQuery y st' =>
        cases rem with
        | zero => rfl
        | succ rem' =>
          by_cases h : innerProd y x0 = innerProd y x1
          · simp only [h, ↓reduceIte]
            exact congrArg ProbComp.eval (by rw [saltedIPFEPreLoop])
          · simp only [h, ↓reduceIte]
            rfl
      | challenge st' =>
        rw [run_bind, ProbOracleComp.run_pi_query, pure_bind]
        have hpad : (fun i : Fin ell => plantOracle a (mpk, c0) H f (a, (mpk, c0), i)) = f :=
          funext fun i => by simp [plantOracle]
        rw [hpad]
        exact eval_postLoop_eq_of_zero x0 x1 a mpk keyOf (encOf f) hB _ H rem none st'
    simp_rw [hstep encOf0, hstep encOf1]
    rw [PMF.bind_comm, PMF.bind_comm (uniformOracle (Fin ell) G)]
    refine congrArg (PMF.bind _) (funext fun act => ?_)
    cases act with
    | guess _ => rfl
    | commit _ _ _ => rfl
    | keyQuery y st' =>
      cases rem with
      | zero => rfl
      | succ rem' =>
        by_cases h : innerProd y x0 = innerProd y x1
        · simp only [h, ↓reduceIte]
          exact bind_eval_preLoop_plant_indep x0 x1 a mpk keyOf c0 encOf0 encOf1 shift hshift hB H
            rem' (some (keyOf y)) st'
        · simp only [h, ↓reduceIte]
    | challenge st' =>
      simp_rw [hshift]
      conv_lhs =>
        rw [uniformOracle, ← Probability.PMF.uniformOfFintype_map_equiv shift, PMF.bind_map]
      rfl

omit [Fintype F] [Nonempty Salt] in
private theorem bind_body_eq_of_unfixed {P q : ℕ}
    (g : G) (O : BitFixingOracle (SaltedIPFEDomain Salt G ell) G P)
    (a : Salt) (s : Fin ell → F) (r : F)
    (hfree : ∀ i : Fin ell, (a, (saltedIPFEMpkGen g s, r • g), i) ∉ O.fixed)
    {B : SaltedIPFEOnline F G Salt State ell} (hB : ∀ c, (B c).IsQueryBounded 0) :
    O.toPMF.bind (fun H =>
        ProbComp.eval ((saltedIPFEBody g q false a s r B).run fun x => pure (H x))) =
      O.toPMF.bind (fun H =>
        ProbComp.eval ((saltedIPFEBody g q true a s r B).run fun x => pure (H x))) := by
  let mpk := saltedIPFEMpkGen g s
  let c0 := r • g
  conv_lhs => rw [← toPMF_bind_plantOracle O a (mpk, c0) hfree]
  conv_rhs => rw [← toPMF_bind_plantOracle O a (mpk, c0) hfree]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind O.toPMF) (funext fun H => ?_)
  have hexpand (side : Bool) (f : Fin ell → G) :
      ProbComp.eval ((saltedIPFEBody g q side a s r B).run
        fun x => pure (plantOracle a (mpk, c0) H f x)) =
      (ProbComp.eval ((B ⟨a, none, none, none, none⟩).run fun x => pure (H x))).bind fun act =>
        match act with
        | .commit x0 x1 st =>
          let x := if side then x1 else x0
          ProbComp.eval ((saltedIPFEPreLoop x0 x1 a mpk (saltedIPFEKeyGen s) c0
            (fun pad => ⟨c0, fun i => r • mpk i + x i • g + pad i⟩) B q none st).run
            fun x => pure (plantOracle a (mpk, c0) H f x))
        | .guess b => PMF.pure b
        | .keyQuery _ _ => PMF.pure false
        | .challenge _ => PMF.pure false := by
    unfold saltedIPFEBody
    rw [run_bind, ProbComp.eval_bind, run_eq_of_isQueryBounded_zero (hB _) _ H]
    exact congrArg (PMF.bind _) (funext fun act => by cases act <;> rfl)
  simp_rw [hexpand false, hexpand true]
  rw [PMF.bind_comm, PMF.bind_comm (uniformOracle (Fin ell) G)]
  refine congrArg (PMF.bind _) (funext fun act => ?_)
  cases act with
  | guess _ => rfl
  | keyQuery _ _ => rfl
  | challenge _ => rfl
  | commit x0 x1 st =>
    let shift : (Fin ell → G) ≃ (Fin ell → G) := Equiv.addLeft (fun i => (x1 i - x0 i) • g)
    have hshift (f : Fin ell → G) :
        (⟨c0, fun i => r • mpk i + x1 i • g + f i⟩ : SaltedIPFECiphertext G ell) =
        ⟨c0, fun i => r • mpk i + x0 i • g + shift f i⟩ := by
      congr 1
      funext i
      dsimp only [shift, Equiv.coe_addLeft]
      rw [Pi.add_apply, sub_smul]
      abel
    exact bind_eval_preLoop_plant_indep x0 x1 a mpk (saltedIPFEKeyGen s) c0 _ _ shift hshift hB H
      q none st

omit [DecidableEq F] [Fintype G] [Nonempty Salt] in
private theorem card_bad_param_le {P : ℕ}
    {g : G} (hg : Function.Bijective fun k : F => k • g)
    (O : BitFixingOracle (SaltedIPFEDomain Salt G ell) G P) :
    (Finset.univ.filter fun p : Salt × (Fin ell → F) × F =>
      (p.1, (saltedIPFEMpkGen g p.2.1, p.2.2 • g)) ∈ badMaskTriples O).card ≤ P := by
  have hinj : Function.Injective fun p : Salt × (Fin ell → F) × F =>
      (p.1, (saltedIPFEMpkGen g p.2.1, p.2.2 • g)) := by
    rintro ⟨a1, s1, r1⟩ ⟨a2, s2, r2⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, hs, hr⟩
    refine Prod.ext rfl (Prod.ext ?_ (hg.1 hr))
    exact funext fun i => hg.1 (congrFun hs i)
  calc _ ≤ (badMaskTriples O).card :=
        Finset.card_le_card_of_injOn
          (fun p => (p.1, (saltedIPFEMpkGen g p.2.1, p.2.2 • g)))
          (fun _ hp => (Finset.mem_filter.mp hp).2)
          (fun _ _ _ _ h => hinj h)
    _ ≤ (O.fixed).card := Finset.card_image_le
    _ ≤ P := O.card_le

/-- **Unconditional `(P, 0)`-`BF-ROM` Selective IND-CPA Bound.** Against any `P`-bit-fixing
oracle `O` and any `0`-RO-query adversary `B`, the selective IND-CPA advantage of salted RO IPFE is
at most `P / (|Salt| * |F| ^ (ell + 1))` with no DDH assumption. Valid for all `P`, `q`, `ell`,
and `|Salt| >= 1`. -/
public theorem bfrom_saltedIPFE_zero_le {P q : ℕ}
    {g : G} (hg : Function.Bijective fun k : F => k • g)
    (O : BitFixingOracle (SaltedIPFEDomain Salt G ell) G P)
    (B : SaltedIPFEOnline F G Salt State ell)
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.advantage (bfromGame O (saltedIPFEExp g q false) B)
      (bfromGame O (saltedIPFEExp g q true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card F : ℝ) ^ (ell + 1)) := by
  let Params := Salt × (Fin ell → F) × F
  let bad : Finset Params := Finset.univ.filter fun p =>
    (p.1, (saltedIPFEMpkGen g p.2.1, p.2.2 • g)) ∈ badMaskTriples O
  let bodyLaw (side : Bool) (p : Params) : PMF Bool :=
    O.toPMF.bind fun H =>
      ProbComp.eval ((saltedIPFEBody g q side p.1 p.2.1 p.2.2 B).run fun x => pure (H x))
  have hgame (side : Bool) :
      bfromGame O (saltedIPFEExp g q side) B =
        (PMF.uniformOfFintype Params).bind (bodyLaw side) := by
    unfold bfromGame evalAgainstOracle saltedIPFEExp
    have hsplit : (PMF.uniformOfFintype Params).bind (bodyLaw side) =
        O.toPMF.bind fun H =>
          (PMF.uniformOfFintype Salt).bind fun a =>
            (PMF.uniformOfFintype (Fin ell → F)).bind fun s =>
              (PMF.uniformOfFintype F).bind fun r =>
                ProbComp.eval ((saltedIPFEBody g q side a s r B).run fun x => pure (H x)) := by
      calc (PMF.uniformOfFintype Params).bind (bodyLaw side)
          = (PMF.uniformOfFintype Salt).bind fun a =>
              (PMF.uniformOfFintype (Fin ell → F)).bind fun s =>
                (PMF.uniformOfFintype F).bind fun r =>
                  O.toPMF.bind fun H =>
                    ProbComp.eval ((saltedIPFEBody g q side a s r B).run fun x => pure (H x)) := by
            ext b
            simp only [Params, bodyLaw, PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type,
              Probability.PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
            simp_rw [ENNReal.mul_inv (Or.inl (by positivity : (Fintype.card Salt : ℝ≥0∞) ≠ 0))
                (Or.inl (by simp)),
              ENNReal.mul_inv (Or.inl (by positivity : (Fintype.card (Fin ell → F) : ℝ≥0∞) ≠ 0))
                (Or.inl (by simp)),
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
            ring
        _ = O.toPMF.bind fun H =>
              (PMF.uniformOfFintype Salt).bind fun a =>
                (PMF.uniformOfFintype (Fin ell → F)).bind fun s =>
                  (PMF.uniformOfFintype F).bind fun r =>
                    ProbComp.eval ((saltedIPFEBody g q side a s r B).run fun x => pure (H x)) := by
            have h1 : ∀ (a : Salt) (s : Fin ell → F),
                (PMF.uniformOfFintype F).bind (fun r =>
                  O.toPMF.bind fun H =>
                    ProbComp.eval ((saltedIPFEBody g q side a s r B).run fun x => pure (H x))) =
                O.toPMF.bind fun H =>
                  (PMF.uniformOfFintype F).bind fun r =>
                    ProbComp.eval ((saltedIPFEBody g q side a s r B).run fun x => pure (H x)) :=
              fun _ _ => PMF.bind_comm _ _ _
            have h2 : ∀ (a : Salt),
                (PMF.uniformOfFintype (Fin ell → F)).bind (fun s =>
                  O.toPMF.bind fun H =>
                    (PMF.uniformOfFintype F).bind fun r =>
                      ProbComp.eval ((saltedIPFEBody g q side a s r B).run fun x => pure (H x))) =
                O.toPMF.bind fun H =>
                  (PMF.uniformOfFintype (Fin ell → F)).bind fun s =>
                    (PMF.uniformOfFintype F).bind fun r =>
                      ProbComp.eval ((saltedIPFEBody g q side a s r B).run fun x => pure (H x)) :=
              fun _ => PMF.bind_comm _ _ _
            simp_rw [h1, h2]
            exact PMF.bind_comm _ _ _
    rw [hsplit]
    refine congrArg (PMF.bind O.toPMF) (funext fun H => ?_)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  have hterm (p : Params) :
      |((bodyLaw false p) true).toReal - ((bodyLaw true p) true).toReal| ≤
        if p ∈ bad then (1 : ℝ) else 0 := by
    by_cases hp : p ∈ bad
    · rw [ite_eq_left hp]
      have h1 : ((bodyLaw false p) true).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ true)
      have h2 : ((bodyLaw true p) true).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ true)
      exact abs_sub_le_iff.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := (bodyLaw true p) true)],
        by linarith [ENNReal.toReal_nonneg (a := (bodyLaw false p) true)]⟩
    · rw [ite_eq_right hp]
      have hnot : (p.1, (saltedIPFEMpkGen g p.2.1, p.2.2 • g)) ∉ badMaskTriples O := by
        simpa [bad] using hp
      have hfree : ∀ i : Fin ell, (p.1, (saltedIPFEMpkGen g p.2.1, p.2.2 • g), i) ∉ O.fixed :=
        fun i hmem => hnot (Finset.mem_image.mpr ⟨_, hmem, rfl⟩)
      simp [bodyLaw, bind_body_eq_of_unfixed g O p.1 p.2.1 p.2.2 hfree hB]
  have hcard : (Fintype.card Params : ℝ) =
      (Fintype.card Salt : ℝ) * (Fintype.card F : ℝ) ^ (ell + 1) := by
    simp only [Params, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_succ]
    push_cast
    ring
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    hgame false, hgame true]
  simp only [Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal,
    ← Finset.mul_sum, ← mul_sub, abs_mul, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ (Fintype.card Params : ℝ)⁻¹), ← Finset.sum_sub_distrib]
  calc (Fintype.card Params : ℝ)⁻¹ *
        |∑ p : Params, (((bodyLaw false p) true).toReal - ((bodyLaw true p) true).toReal)|
      ≤ (Fintype.card Params : ℝ)⁻¹ * ∑ p : Params, if p ∈ bad then (1 : ℝ) else 0 :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun p _ => hterm p)) (by positivity)
    _ = (bad.card : ℝ) / (Fintype.card Params : ℝ) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
          div_eq_inv_mul]
    _ ≤ (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card F : ℝ) ^ (ell + 1)) := by
        rw [hcard]
        exact div_le_div_of_nonneg_right (by exact_mod_cast card_bad_param_le hg O) (by positivity)

end ZeroQuery

end Cslib.Crypto.AIROM.SaltedInnerProdFE
