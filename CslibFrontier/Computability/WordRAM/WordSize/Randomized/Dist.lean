/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.Randomized.Single
import CslibFrontier.Computability.WordRAM.Randomized.Rename
import CslibFrontier.Computability.WordRAM.Resizable.RandomizedRename
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-bias distributional lifting for fixed-memory `Code`

Parameterized multi-limb distributional simulation (`MultiDistSys`, `multiDist_sim_core`), shared
shrinking-branch wrapper (`bidir_multi_branch_lift`), and top-level zero-bias expected-time
lifting theorems (`compileCodeRand_execRCodeDist`, `compileCodeRand_execCodeDistBounded`,
`compileCodeRand_execCodeDist`).

## Main results

* `Cslib.WordRAM.WordSize.compileCodeRand_execRCodeDist`,
  `Cslib.WordRAM.WordSize.compileCodeRand_execCodeDistBounded`,
  `Cslib.WordRAM.WordSize.compileCodeRand_execCodeDist`.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_congr one_lt_radix)
open Cslib.WordRAM.Resizable
open scoped ENNReal

/-! ## Section 4: Fixed-memory distributional and flat-program lifting -/

private structure MultiDistSys (r C a base S w₁ w₂ : ℕ) (allowUntil : Bool) where
  State : Type
  toData : State → Data (multiRegs r (3 * oversampleCap C a))
  inv : State → Prop
  Judge : Code .exact (multiRegs r (3 * oversampleCap C a)) → State → PMF State → ℝ≥0∞ → Prop
  of_exec : ∀ {c x y T}, inv x → ExecBounded w₂ (base + packedWords S w₁ w₂) c (toData x) y T →
    ∃ x', inv x' ∧ toData x' = y ∧ Judge c x (PMF.pure x') T
  of_rand : ∀ {d s src x}, inv x →
    MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (toData x) →
    ∃ μ, Judge (multiRandCode C a d s) x μ (multiRandExpectedSteps C a) ∧
      (∀ z ∈ μ.support, inv z ∧ (toData z).mem = (toData x).mem ∧
        ∃ k : Fin (src.regs s + 1),
          MultiRel r (3 * oversampleCap C a) base S w₁ w₂ (src.set d k.val) (toData z)) ∧
      μ.map (fun z => decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ src.mem (toData z)) =
        (ProbComp.unifFin (src.regs s)).eval.map fun k => src.set d k.val
  mono : ∀ {c x μ T T'}, Judge c x μ T → T ≤ T' → Judge c x μ T'
  seq : ∀ {c₁ c₂ x} {μ₁ : PMF State} {μ₂ : State → PMF State} {T₁ : ℝ≥0∞} {T₂ : State → ℝ≥0∞},
    Judge c₁ x μ₁ T₁ → (∀ y ∈ μ₁.support, Judge c₂ y (μ₂ y) (T₂ y)) →
    Judge (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + ∑' y, μ₁ y * T₂ y)
  branch_pos : ∀ {cd pos neg x μ T}, cd.Holds (toData x) → Judge pos x μ T →
    Judge (.branch cd pos neg) x μ (T + 1)
  branch_neg : ∀ {cd pos neg x μ T}, ¬cd.Holds (toData x) → Judge neg x μ T →
    Judge (.branch cd pos neg) x μ (T + 2)
  loop_exit : ∀ {cd body x}, inv x → ¬cd.Holds (toData x) →
    Judge (.loop cd body) x (PMF.pure x) 2
  loop_iter : ∀ {cd body x} {μ₁ : PMF State} {μ₂ : State → PMF State} {T₁ : ℝ≥0∞}
    {T₂ : State → ℝ≥0∞}, cd.Holds (toData x) → Judge body x μ₁ T₁ →
    (∀ y ∈ μ₁.support, Judge (.loop cd body) y (μ₂ y) (T₂ y)) →
    Judge (.loop cd body) x (μ₁.bind μ₂) (T₁ + 2 + ∑' y, μ₁ y * T₂ y)
  loopUntil_exit : allowUntil = true → ∀ {cd body x}, inv x → cd.Holds (toData x) →
    Judge (.loopUntil cd body) x (PMF.pure x) 1
  loopUntil_iter : allowUntil = true → ∀ {cd body x} {μ₁ : PMF State} {μ₂ : State → PMF State}
    {T₁ : ℝ≥0∞} {T₂ : State → ℝ≥0∞}, ¬cd.Holds (toData x) → Judge body x μ₁ T₁ →
    (∀ y ∈ μ₁.support, Judge (.loopUntil cd body) y (μ₂ y) (T₂ y)) →
    Judge (.loopUntil cd body) x (μ₁.bind μ₂) (T₁ + 2 + ∑' y, μ₁ y * T₂ y)

private theorem multiDist_branch {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    {allowU : Bool} (sys : MultiDistSys r C a base S w₁ w₂ allowU) (hw₂ : 2 ≤ w₂)
    (takePos : Bool) (cond : Cond r) (pos neg : Code (wordBasis isExact) r) {tailMem : ℕ → ℕ}
    {x : Data r} {mb : ProbComp (Data r × ℕ)}
    (hc : if takePos then cond.Holds x else ¬cond.Holds x) (tgt : sys.State) (hi : sys.inv tgt)
    (hr : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x (sys.toData tgt))
    (ih : ∀ yc, sys.inv yc → MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x (sys.toData yc) →
      ∃ μ, sys.Judge (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
            (if takePos then pos else neg)) yc μ
          ((randMultiStepFactor C a maxBits : ℝ≥0∞) * ProbComp.expect mb fun z => (z.2 : ℝ≥0∞)) ∧
        (∀ z ∈ μ.support, sys.inv z ∧
          MultiRel r (3 * oversampleCap C a) base S w₁ w₂
            (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem (sys.toData z))
            (sys.toData z) ∧
          ∀ j < base, (sys.toData z).mem j = (sys.toData yc).mem j) ∧
        μ.map (fun u => decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem
          (sys.toData u)) = (Prod.fst <$> mb).eval) :
    let D := 3 * oversampleCap C a
    let step : ℕ := if takePos then 1 else 2
    ∃ μ, sys.Judge (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
          (.branch cond pos neg)) tgt μ
        ((randMultiStepFactor C a maxBits : ℝ≥0∞) *
          ProbComp.expect ((fun z => (z.1, z.2 + step)) <$> mb) fun z => (z.2 : ℝ≥0∞)) ∧
      (∀ z ∈ μ.support, sys.inv z ∧
        MultiRel r D base S w₁ w₂ (decodeMultiData r D base S w₁ w₂ tailMem (sys.toData z))
          (sys.toData z) ∧ ∀ j < base, (sys.toData z).mem j = (sys.toData tgt).mem j) ∧
      μ.map (fun u => decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)) =
        (Prod.fst <$> ((fun z => (z.1, z.2 + step)) <$> mb)).eval := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hFcond : sC + 2 ≤ F := randMultiStepFactor_ge_cond C a maxBits
  obtain ⟨yc0, hyc0, hryc, hmyc, hone, hcond⟩ :=
    compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hr
  obtain ⟨yc, hyci, hycd, hjc⟩ := sys.of_exec hi hyc0
  obtain ⟨μ, hμ, hsup, hmap⟩ := ih yc hyci (hycd ▸ hryc)
  let step : ℕ := if takePos then 1 else 2
  have hbr : sys.Judge (.branch (.eq (multiCondReg r D) (multiOneReg r D))
      (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) pos)
      (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) neg)) yc μ
      ((F : ℝ≥0∞) * ProbComp.expect mb (fun z => (z.2 : ℝ≥0∞)) + step) := by
    cases takePos with
    | true =>
      simp only [↓reduceIte, step, Nat.cast_one] at hc hμ ⊢
      exact sys.branch_pos (cd := .eq (multiCondReg r D) (multiOneReg r D))
        (by
          change (sys.toData yc).regs _ = _
          rw [hycd, hone, hcond.mpr hc]) hμ
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, step, Nat.cast_ofNat] at hc hμ ⊢
      exact sys.branch_neg (cd := .eq (multiCondReg r D) (multiOneReg r D))
        (by
          change (sys.toData yc).regs _ ≠ _
          rw [hycd, hone]
          exact mt hcond.mp hc) hμ
  have hj := sys.seq (μ₂ := fun _ => μ)
    (T₂ := fun _ => (F : ℝ≥0∞) * ProbComp.expect mb (fun z => (z.2 : ℝ≥0∞)) + step) hjc
    fun z hz => by
      supp_cases hz
      exact hbr
  refine ⟨(PMF.pure yc).bind fun _ => μ, ?_, fun z hz => ?_, by simpa [Functor.map_map] using hmap⟩
  · rw [compileCodeMultiWithRand_branch]
    refine sys.mono hj ?_
    have hsle : (sC : ℝ≥0∞) + step ≤ (F : ℝ≥0∞) * step := by
      have : 1 ≤ step ∧ step ≤ 2 := by cases takePos <;> decide
      exact_mod_cast (show sC + step ≤ F * step by nlinarith)
    rw [Cslib.Probability.PMF.tsum_pure_mul, ProbComp.expect_map,
      show (fun z : Data r × ℕ => (((z.1, z.2 + step).2 : ℕ) : ℝ≥0∞)) = fun z => (z.2 : ℝ≥0∞) + step
        from funext fun z => Nat.cast_add z.2 step,
      ProbComp.expect_add, ProbComp.expect_const, mul_add]
    exact (show (sC : ℝ≥0∞) + ((F : ℝ≥0∞) * ProbComp.expect mb (fun z => (z.2 : ℝ≥0∞)) + step) =
      (F : ℝ≥0∞) * ProbComp.expect mb (fun z => (z.2 : ℝ≥0∞)) + ((sC : ℝ≥0∞) + step) by
        ac_rfl).trans_le
      ((add_le_add le_rfl hsle).trans_eq (mul_add _ _ _).symm)
  · simp only [PMF.pure_bind] at hz
    exact ⟨(hsup z hz).1, (hsup z hz).2.1, fun j hj =>
        (hsup z hz).2.2 j hj |>.trans (hycd ▸ congrFun hmyc j)⟩

private theorem multiDist_loopPre {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    {allowU : Bool} (sys : MultiDistSys r C a base S w₁ w₂ allowU) (hw₂ : 2 ≤ w₂)
    (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r) {tailMem : ℕ → ℕ}
    {x : Data r} {m : ProbComp (Data r × ℕ)} (hmin : ∀ z ∈ m.support, 1 ≤ z.2)
    (hin : ∀ yc, sys.inv yc → MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x (sys.toData yc) →
      MultiLoopSynced r (3 * oversampleCap C a) cond x (sys.toData yc) →
      ∃ μ, sys.Judge (multiLoopCode C a isU cond body) yc μ
          (ProbComp.expect m fun z => ((randMultiStepFactor C a maxBits * z.2 -
            (6 * (3 * oversampleCap C a) + 5) : ℕ) : ℝ≥0∞)) ∧
        (∀ z ∈ μ.support, sys.inv z ∧ MultiRel r (3 * oversampleCap C a) base S w₁ w₂
          (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem (sys.toData z))
          (sys.toData z) ∧ ∀ j < base, (sys.toData z).mem j = (sys.toData yc).mem j) ∧
        μ.map (fun u => decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem
          (sys.toData u)) = (Prod.fst <$> m).eval)
    (tgt : sys.State) (hi : sys.inv tgt)
    (hr : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x (sys.toData tgt)) :
    let D := 3 * oversampleCap C a
    ∃ μ, sys.Judge (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
          (if isU then .loopUntil cond body else .loop cond body)) tgt μ
        ((randMultiStepFactor C a maxBits : ℝ≥0∞) * ProbComp.expect m fun z => (z.2 : ℝ≥0∞)) ∧
      (∀ z ∈ μ.support, sys.inv z ∧ MultiRel r D base S w₁ w₂
        (decodeMultiData r D base S w₁ w₂ tailMem (sys.toData z)) (sys.toData z) ∧
        ∀ j < base, (sys.toData z).mem j = (sys.toData tgt).mem j) ∧
      μ.map (fun u => decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)) =
        (Prod.fst <$> m).eval := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  obtain ⟨yc0, hyc0, hryc, hmyc, hone, hcond⟩ :=
    compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hr
  obtain ⟨yc, hyci, hycd, hjc⟩ := sys.of_exec hi hyc0
  obtain ⟨μ, hμ, hsup, hmap⟩ := hin yc hyci (hycd ▸ hryc) (hycd ▸ ⟨hone, hcond⟩)
  have hcode : compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
      (if isU then .loopUntil cond body else .loop cond body) =
      .seq (compileCondMulti r D cond) (multiLoopCode C a isU cond body) := by
    cases isU <;> simp [compileCodeMultiWithRand_loop, compileCodeMultiWithRand_loopUntil,
      multiLoopCode, D]
  rw [hcode]
  refine ⟨(PMF.pure yc).bind fun _ => μ, sys.mono (sys.seq
    (T₂ := fun _ => ProbComp.expect m fun z => ((F * z.2 - sC : ℕ) : ℝ≥0∞)) hjc
    fun z hz => by
      supp_cases hz
      exact hμ) ?_, fun z hz => by
      simp only [PMF.pure_bind] at hz
      exact ⟨(hsup z hz).1, (hsup z hz).2.1, fun j hj =>
          (hsup z hz).2.2 j hj |>.trans (hycd ▸ congrFun hmyc j)⟩,
    by simpa using hmap⟩
  rw [Cslib.Probability.PMF.tsum_pure_mul, ← ProbComp.expect_const _ (sC : ℝ≥0∞),
    ← ProbComp.expect_add]
  simp only [ProbComp.expect]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun z => ?_
  by_cases hz : z ∈ m.support
  · rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    have hfg := randMultiStepFactor_ge_cond C a maxBits
    have hm : F * 1 ≤ F * z.2 := Nat.mul_le_mul_left F (hmin z hz)
    exact_mod_cast (show sC + (F * z.2 - sC) ≤ F * z.2 by omega)
  · simp [(PMF.apply_eq_zero_iff _ _).mpr (ProbComp.support_eval _ ▸ hz)]

private theorem multiDist_bodyCond {isExact : Bool} {C a r base S w₁ w₂ : ℕ} {allowU : Bool}
    (sys : MultiDistSys r C a base S w₁ w₂ allowU) (hw₂ : 2 ≤ w₂) (cond : Cond r)
    {tailMem : ℕ → ℕ} {body : Code (wordBasis isExact) r} {x : Data r} {m₁ : ProbComp (Data r × ℕ)}
    {T₁ : ℝ≥0∞} (h₁ : ExecRandBounded w₁ S body x m₁) (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    {tgt : sys.State} {μb : PMF sys.State}
    (hμb : sys.Judge (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) body)
      tgt μb T₁)
    (hsb : ∀ z ∈ μb.support, sys.inv z ∧ MultiRel r (3 * oversampleCap C a) base S w₁ w₂
      (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem (sys.toData z))
        (sys.toData z) ∧
      ∀ j < base, (sys.toData z).mem j = (sys.toData tgt).mem j)
    (hmb : μb.map (fun u => decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem
      (sys.toData u)) = (Prod.fst <$> m₁).eval) :
    let D := 3 * oversampleCap C a
    let dec u := decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)
    ∃ μbc, sys.Judge (.seq (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
          body) (compileCondMulti r D cond)) tgt μbc (T₁ + (6 * D + 5 : ℕ)) ∧
      (∀ u ∈ μbc.support, sys.inv u ∧ MultiRel r D base S w₁ w₂ (dec u) (sys.toData u) ∧
        MultiLoopSynced r D cond (dec u) (sys.toData u) ∧
        ∀ j < base, (sys.toData u).mem j = (sys.toData tgt).mem j) ∧
      μbc.map dec = (Prod.fst <$> m₁).eval := by
  classical
  let D := 3 * oversampleCap C a
  set dec : sys.State → Data r := fun u => decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)
  let stepC (u : sys.State) : PMF sys.State :=
    if hp : sys.inv u ∧ MultiRel r D base S w₁ w₂ (dec u) (sys.toData u) then
      let hc0 := compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hp.2
      PMF.pure (sys.of_exec hp.1 hc0.choose_spec.1).choose
    else PMF.pure u
  have tail_dec {u} (hu : u ∈ μb.support) (k : ℕ) (hk : S ≤ k) : (dec u).mem k = tailMem k := by
    have hdm : dec u ∈ (Prod.fst <$> m₁).eval.support := by
      rw [← hmb, PMF.support_map]
      exact ⟨u, hu, rfl⟩
    rw [ProbComp.eval_map, PMF.support_map, Set.mem_image, ProbComp.support_eval] at hdm
    obtain ⟨z₁, hz₁, hz₁eq⟩ := hdm
    exact hz₁eq ▸ (execRandBounded_mem_tail h₁ z₁ hz₁ k hk).trans (htail k hk)
  have hsc_eq {u} (hex : sys.inv u ∧ MultiRel r D base S w₁ w₂ (dec u) (sys.toData u)) :
      stepC u = PMF.pure (sys.of_exec hex.1 (compileCondMulti_execBounded
        (L := base + packedWords S w₁ w₂) (by omega) cond hex.2).choose_spec.1).choose :=
    dite_eq_left hex
  have hsc_sp u (hu : u ∈ μb.support) :
      let hc0 := (compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond
          (hsb u hu).2.1).choose_spec
      let u' := (sys.of_exec (hsb u hu).1 hc0.1).choose
      (sys.inv u ∧ MultiRel r D base S w₁ w₂ (dec u) (sys.toData u)) ∧
      sys.Judge (compileCondMulti r D cond) u (stepC u) (6 * D + 5 : ℕ) ∧
      sys.inv u' ∧ MultiRel r D base S w₁ w₂ (dec u) (sys.toData u') ∧
      MultiLoopSynced r D cond (dec u) (sys.toData u') ∧
      ∀ j < base, (sys.toData u').mem j = (sys.toData tgt).mem j := by
    have hex : sys.inv u ∧ MultiRel r D base S w₁ w₂ (dec u) (sys.toData u) :=
        ⟨(hsb u hu).1, (hsb u hu).2.1⟩
    have hc0 := (compileCondMulti_execBounded (L := base + packedWords S w₁ w₂)
        (by omega) cond hex.2).choose_spec
    have hox := (sys.of_exec hex.1 hc0.1).choose_spec
    exact ⟨hex, hsc_eq hex ▸ hox.2.2, hox.1, hox.2.1.symm ▸ hc0.2.1,
      hox.2.1.symm ▸ ⟨hc0.2.2.2.1, hc0.2.2.2.2⟩,
      fun j hj => hox.2.1.symm ▸ (congrFun hc0.2.2.1 j).trans ((hsb u hu).2.2 j hj)⟩
  refine ⟨μb.bind stepC, sys.mono (sys.seq hμb (T₂ := fun _ => (6 * D + 5 : ℕ)) fun u hu =>
      (hsc_sp u hu).2.1)
    (by rw [ENNReal.tsum_mul_right, μb.tsum_coe, one_mul]), fun u hu => ?_, ?_⟩
  · simp only [PMF.support_bind, Set.mem_iUnion, exists_prop] at hu
    obtain ⟨v, hv, huv⟩ := hu
    obtain ⟨hex, -, hi', hr', hs', hm'⟩ := hsc_sp v hv
    rw [hsc_eq hex] at huv
    simp only [PMF.support_pure, Set.mem_singleton_iff] at huv
    have hdeq : dec u = dec v := by
      rw [huv]
      exact decodeMulti_eq hr' (tail_dec hv)
    rw [← huv] at hi' hr' hs' hm'
    rw [← hdeq] at hr' hs'
    exact ⟨hi', hr', hs', hm'⟩
  · rw [← hmb, PMF.map_bind]
    exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun u hu => by
      obtain ⟨hex, -, -, hrc, -⟩ := hsc_sp u hu
      dsimp only [Function.comp_def]
      rw [hsc_eq hex, PMF.pure_map]
      exact congrArg PMF.pure (decodeMulti_eq hrc (tail_dec hu))

private theorem multiDist_loopIter {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    {allowU : Bool} (sys : MultiDistSys r C a base S w₁ w₂ allowU) (hw₂ : 2 ≤ w₂)
    (isU : Bool) (haU : isU = true → allowU = true) (cond : Cond r)
      (body : Code (wordBasis isExact) r)
    {tailMem : ℕ → ℕ} {x : Data r} {m₁ : ProbComp (Data r × ℕ)}
    {m₂ : Data r → ProbComp (Data r × ℕ)} (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    (hc : if isU then ¬cond.Holds x else cond.Holds x) (h₁ : ExecRandBounded w₁ S body x m₁)
    (tgt : sys.State) (_ : sys.inv tgt)
    (_ : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x (sys.toData tgt))
    (hsy : MultiLoopSynced r (3 * oversampleCap C a) cond x (sys.toData tgt))
    (ihb : ∃ μb, sys.Judge (compileCodeMultiWithRand isExact (oversampleCap C a)
      (multiRandCode C a) body)
        tgt μb ((randMultiStepFactor C a maxBits : ℝ≥0∞) * ProbComp.expect m₁ fun z =>
          (z.2 : ℝ≥0∞)) ∧
      (∀ z ∈ μb.support, sys.inv z ∧ MultiRel r (3 * oversampleCap C a) base S w₁ w₂
        (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem (sys.toData z))
          (sys.toData z) ∧
        ∀ j < base, (sys.toData z).mem j = (sys.toData tgt).mem j) ∧
      μb.map (fun u => decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem
        (sys.toData u)) =
        (Prod.fst <$> m₁).eval)
    (ihl : ∀ z₁ ∈ m₁.support, ∀ u, sys.inv u →
      MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z₁.1 (sys.toData u) →
      MultiLoopSynced r (3 * oversampleCap C a) cond z₁.1 (sys.toData u) →
      ∃ μ₂, sys.Judge (multiLoopCode C a isU cond body) u μ₂
          (ProbComp.expect (m₂ z₁.1) fun z => ((randMultiStepFactor C a maxBits * z.2 -
            (6 * (3 * oversampleCap C a) + 5) : ℕ) : ℝ≥0∞)) ∧
        (∀ z ∈ μ₂.support, sys.inv z ∧ MultiRel r (3 * oversampleCap C a) base S w₁ w₂
          (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem (sys.toData z))
            (sys.toData z) ∧
          ∀ j < base, (sys.toData z).mem j = (sys.toData u).mem j) ∧
        μ₂.map (fun w => decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem
          (sys.toData w)) =
          (Prod.fst <$> m₂ z₁.1).eval) :
    let D := 3 * oversampleCap C a
    let mL := m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2 + 2)
    ∃ μ, sys.Judge (multiLoopCode C a isU cond body) tgt μ
        (ProbComp.expect mL fun z => ((randMultiStepFactor C a maxBits *
          z.2 - (6 * D + 5) : ℕ) : ℝ≥0∞)) ∧
      (∀ z ∈ μ.support, sys.inv z ∧ MultiRel r D base S w₁ w₂
        (decodeMultiData r D base S w₁ w₂ tailMem (sys.toData z)) (sys.toData z) ∧
        ∀ j < base, (sys.toData z).mem j = (sys.toData tgt).mem j) ∧
      μ.map (fun u => decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)) =
        (Prod.fst <$> mL).eval := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  set dec : sys.State → Data r := fun u => decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)
  obtain ⟨μb, hμb, hsb, hmb⟩ := ihb
  obtain ⟨μbc, hμbc, hbc_sup, hbc_map⟩ := multiDist_bodyCond sys hw₂ cond h₁ htail hμb hsb hmb
  obtain ⟨pick, hpick⟩ := traceSim_bind_pick dec
    (fun z u => z ∈ m₁.support ∧ sys.inv u ∧ MultiRel r D base S w₁ w₂ z.1 (sys.toData u) ∧
      MultiLoopSynced r D cond z.1 (sys.toData u))
    (fun s u p => sys.Judge (multiLoopCode C a isU cond body) u p
        (ProbComp.expect (m₂ s) fun z => ((F * z.2 - sC : ℕ) : ℝ≥0∞)) ∧
      (∀ z ∈ p.support, sys.inv z ∧ MultiRel r D base S w₁ w₂ (dec z) (sys.toData z) ∧
        ∀ j < base, (sys.toData z).mem j = (sys.toData u).mem j) ∧
      p.map dec = (Prod.fst <$> m₂ s).eval)
    (fun z u hzu => (decodeMulti_eq hzu.2.2.1 fun k hk =>
      (execRandBounded_mem_tail h₁ _ hzu.1 k hk).trans (htail k hk)).symm)
    (fun z u hzu => ihl z hzu.1 u hzu.2.1 hzu.2.2.1 hzu.2.2.2)
    PMF.pure
  have hp_sp u (hu : u ∈ μbc.support) :
      sys.Judge (multiLoopCode C a isU cond body) u (pick u)
        (ProbComp.expect (m₂ (dec u)) fun z => ((F * z.2 - sC : ℕ) : ℝ≥0∞)) ∧
      (∀ z ∈ (pick u).support, sys.inv z ∧ MultiRel r D base S w₁ w₂ (dec z) (sys.toData z) ∧
        ∀ j < base, (sys.toData z).mem j = (sys.toData tgt).mem j) ∧
      (pick u).map dec = (Prod.fst <$> m₂ (dec u)).eval := by
    obtain ⟨hi', hr', hs', hm'⟩ := hbc_sup u hu
    have hdm : dec u ∈ (Prod.fst <$> m₁).eval.support := by
      rw [← hbc_map, PMF.support_map]
      exact ⟨u, hu, rfl⟩
    rw [ProbComp.eval_map, PMF.support_map, Set.mem_image, ProbComp.support_eval] at hdm
    obtain ⟨z₁, hz₁, hz₁eq⟩ := hdm
    have hsp := hpick z₁ u ⟨hz₁, hi', hz₁eq ▸ hr', hz₁eq ▸ hs'⟩
    exact ⟨hz₁eq ▸ hsp.1,
      fun z hz => ⟨(hsp.2.1 z hz).1, (hsp.2.1 z hz).2.1,
        fun j hj => ((hsp.2.1 z hz).2.2 j hj).trans (hm' j hj)⟩,
      hz₁eq ▸ hsp.2.2⟩
  have hcost : ((F : ℝ≥0∞) * ProbComp.expect m₁ (fun z => (z.2 : ℝ≥0∞)) + sC) + 2 +
      ∑' u, μbc u * ProbComp.expect (m₂ (dec u)) (fun z => ((F * z.2 - sC : ℕ) : ℝ≥0∞)) ≤
      ProbComp.expect (m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2 + 2))
        fun z => ((F * z.2 - sC : ℕ) : ℝ≥0∞) := by
    rw [← Cslib.Probability.PMF.tsum_map_mul μbc dec
        (fun s => ProbComp.expect (m₂ s) fun z => ((F * z.2 - sC : ℕ) : ℝ≥0∞)),
      hbc_map, ProbComp.expect_bind]
    simp_rw [ProbComp.expect_bind, ProbComp.expect_pure]
    simp only [ProbComp.expect]
    rw [← ENNReal.tsum_mul_left, add_assoc (∑' i : Data r × ℕ, _),
      ← ProbComp.expect_const m₁ ((sC : ℝ≥0∞) + 2)]
    simp only [ProbComp.expect]
    rw [← tsum_add, ProbComp.eval_map, Cslib.Probability.PMF.tsum_map_mul m₁.eval Prod.fst,
      ← tsum_add]
    refine tsum_le_tsum fun z₁ => ?_
    rw [mul_left_comm (F : ℝ≥0∞), ← mul_add, ← mul_add,
      ← ProbComp.expect_const (m₂ z₁.1) ((F : ℝ≥0∞) * (z₁.2 : ℝ≥0∞) + ((sC : ℝ≥0∞) + 2))]
    simp only [ProbComp.expect, ← tsum_add]
    refine mul_le_mul_right (tsum_le_tsum fun z₂ => by
      rw [← mul_add]
      have hfg := randMultiStepFactor_ge_cond C a maxBits
      have hmul : F * (z₁.2 + z₂.2 + 2) = F * z₁.2 + F * 2 + F * z₂.2 := by ring
      exact mul_le_mul_right (by exact_mod_cast (show F * z₁.2 + (sC + 2) + (F * z₂.2 - sC) ≤
        F * (z₁.2 + z₂.2 + 2) - sC by
          dsimp only [F, sC] at hmul ⊢
          omega)) _) _
  have hmap : (μbc.bind pick).map dec = (Prod.fst <$>
      (m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2 + 2))).eval := by
    rw [PMF.map_bind, Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun u hu =>
      (hp_sp u hu).2.2]
    have hb := congrArg (fun ν => ν.bind fun s => (Prod.fst <$> m₂ s).eval) hbc_map
    rw [PMF.bind_map] at hb
    simpa [ProbComp.eval_map, ProbComp.eval_bind, PMF.map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def] using hb
  refine ⟨μbc.bind pick, sys.mono ?_ hcost, fun z hz => by
      supp_cases hz with ⟨u, hu, hzu⟩
      exact (hp_sp u hu).2.1 z hzu, hmap⟩
  cases isU with
  | false =>
    exact sys.loop_iter
      (by
        change (sys.toData tgt).regs _ = _
        exact (hsy.2.mpr hc).trans hsy.1.symm)
      hμbc (fun u hu => (hp_sp u hu).1)
  | true =>
    exact sys.loopUntil_iter (haU rfl)
      (by
        change (sys.toData tgt).regs _ ≠ _
        exact fun he => mt hsy.2.mp hc (he.trans hsy.1))
      hμbc (fun u hu => (hp_sp u hu).1)

private theorem multiDist_seq {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ} {allowU : Bool}
    (sys : MultiDistSys r C a base S w₁ w₂ allowU) {tailMem : ℕ → ℕ}
    {c₁ c₂ : Code (wordBasis isExact) r} {x : Data r} {m₁ : ProbComp (Data r × ℕ)}
    {m₂ : Data r → ProbComp (Data r × ℕ)} (h₁ : ExecRandBounded w₁ S c₁ x m₁)
    (htail : ∀ k, S ≤ k → x.mem k = tailMem k) (tgt : sys.State) {μ₁ : PMF sys.State}
    (hμ₁ : sys.Judge (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c₁)
      tgt μ₁ ((randMultiStepFactor C a maxBits : ℝ≥0∞) * ProbComp.expect m₁ fun z => (z.2 : ℝ≥0∞)))
    (hs₁ : ∀ z ∈ μ₁.support, sys.inv z ∧ MultiRel r (3 * oversampleCap C a) base S w₁ w₂
      (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem (sys.toData z))
        (sys.toData z) ∧
      ∀ j < base, (sys.toData z).mem j = (sys.toData tgt).mem j)
    (hm₁ : μ₁.map (fun u => decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem
      (sys.toData u)) =
      (Prod.fst <$> m₁).eval)
    (ih₂ : ∀ z₁ ∈ m₁.support, ∀ u, sys.inv u →
      MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z₁.1 (sys.toData u) →
      ∃ μ₂, sys.Judge (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c₂)
        u μ₂
          ((randMultiStepFactor C a maxBits : ℝ≥0∞) * ProbComp.expect (m₂ z₁.1) fun z =>
            (z.2 : ℝ≥0∞)) ∧
        (∀ z ∈ μ₂.support, sys.inv z ∧ MultiRel r (3 * oversampleCap C a) base S w₁ w₂
          (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem (sys.toData z))
            (sys.toData z) ∧
          ∀ j < base, (sys.toData z).mem j = (sys.toData u).mem j) ∧
        μ₂.map (fun w => decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem
          (sys.toData w)) =
          (Prod.fst <$> m₂ z₁.1).eval) :
    let D := 3 * oversampleCap C a
    let m := m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2)
    ∃ μ, sys.Judge (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
      (.seq c₁ c₂))
        tgt μ ((randMultiStepFactor C a maxBits : ℝ≥0∞) * ProbComp.expect m fun z => (z.2 : ℝ≥0∞)) ∧
      (∀ z ∈ μ.support, sys.inv z ∧ MultiRel r D base S w₁ w₂
        (decodeMultiData r D base S w₁ w₂ tailMem (sys.toData z)) (sys.toData z) ∧
        ∀ j < base, (sys.toData z).mem j = (sys.toData tgt).mem j) ∧
      μ.map (fun u => decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)) =
        (Prod.fst <$> m).eval := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set dec : sys.State → Data r := fun u => decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)
  obtain ⟨pick, hpick⟩ := traceSim_bind_pick dec
    (fun z u => z ∈ m₁.support ∧ sys.inv u ∧ MultiRel r D base S w₁ w₂ z.1 (sys.toData u))
    (fun s u p => sys.Judge
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c₂) u p
        ((F : ℝ≥0∞) * ProbComp.expect (m₂ s) fun z => (z.2 : ℝ≥0∞)) ∧
      (∀ z ∈ p.support, sys.inv z ∧ MultiRel r D base S w₁ w₂ (dec z) (sys.toData z) ∧
        ∀ j < base, (sys.toData z).mem j = (sys.toData u).mem j) ∧
      p.map dec = (Prod.fst <$> m₂ s).eval)
    (fun z u hzu => (decodeMulti_eq hzu.2.2 fun j hj =>
      (execRandBounded_mem_tail h₁ _ hzu.1 j hj).trans (htail j hj)).symm)
    (fun z u hzu => ih₂ z hzu.1 u hzu.2.1 hzu.2.2)
    PMF.pure
  have hsp u (hu : u ∈ μ₁.support) :
      sys.Judge (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c₂) u
        (pick u)
        ((F : ℝ≥0∞) * ProbComp.expect (m₂ (dec u)) fun z => (z.2 : ℝ≥0∞)) ∧
      (∀ z ∈ (pick u).support, sys.inv z ∧ MultiRel r D base S w₁ w₂ (dec z) (sys.toData z) ∧
        ∀ j < base, (sys.toData z).mem j = (sys.toData u).mem j) ∧
      (pick u).map dec = (Prod.fst <$> m₂ (dec u)).eval := by
    have hdm : dec u ∈ (Prod.fst <$> m₁).eval.support := by
      rw [← hm₁, PMF.support_map]
      exact ⟨u, hu, rfl⟩
    rw [ProbComp.eval_map, PMF.support_map, Set.mem_image, ProbComp.support_eval] at hdm
    obtain ⟨z₁, hz₁, hz₁eq⟩ := hdm
    have hs := hpick z₁ u ⟨hz₁, (hs₁ u hu).1, hz₁eq ▸ (hs₁ u hu).2.1⟩
    exact ⟨hz₁eq ▸ hs.1, hs.2.1, hz₁eq ▸ hs.2.2⟩
  have hseq := sys.seq hμ₁ (T₂ := fun u => (F : ℝ≥0∞) * ProbComp.expect (m₂ (dec u)) fun z =>
      (z.2 : ℝ≥0∞))
    fun u hu => (hsp u hu).1
  rw [← compileCodeMultiWithRand_seq] at hseq
  refine ⟨μ₁.bind pick, sys.mono hseq ?_, fun z hz => by
    supp_cases hz with ⟨u, hu, hzu⟩
    exact ⟨((hsp u hu).2.1 z hzu).1, ((hsp u hu).2.1 z hzu).2.1,
      fun j hj => ((hsp u hu).2.1 z hzu).2.2 j hj |>.trans ((hs₁ u hu).2.2 j hj)⟩, by
    rw [PMF.map_bind, Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun u hu => (hsp u hu).2.2,
      show (μ₁.bind fun u => (Prod.fst <$> m₂ (dec u)).eval) =
        (μ₁.map dec).bind (fun d => (Prod.fst <$> m₂ d).eval) from
          (PMF.bind_map μ₁ dec (fun d => (Prod.fst <$> m₂ d).eval)).symm, hm₁]
    simp [ProbComp.eval_map, ProbComp.eval_bind, PMF.map]⟩
  simp only [ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_add, ProbComp.expect_add,
    ProbComp.expect_const, mul_add]
  refine add_le_add le_rfl (by
    rw [show (∑' u, μ₁ u * ((F : ℝ≥0∞) * ProbComp.expect (m₂ (dec u)) fun z => (z.2 : ℝ≥0∞))) =
        (F : ℝ≥0∞) * ∑' u, μ₁ u * ProbComp.expect (m₂ (dec u)) fun z => (z.2 : ℝ≥0∞) by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun _ => by ac_rfl,
      ← Cslib.Probability.PMF.tsum_map_mul μ₁ dec
        (fun s => ProbComp.expect (m₂ s) fun z => (z.2 : ℝ≥0∞)),
      hm₁, ProbComp.eval_map, Cslib.Probability.PMF.tsum_map_mul]
    exact le_rfl)

private theorem multiDist_loopExit {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    {allowU : Bool} (sys : MultiDistSys r C a base S w₁ w₂ allowU)
    (isU : Bool) (hU : isU = true → allowU = true)
    (cond : Cond r) (body : Code (wordBasis isExact) r) {tailMem : ℕ → ℕ} {x : Data r}
    (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    (hc : if isU then cond.Holds x else ¬cond.Holds x) (tgt : sys.State) (hi : sys.inv tgt)
    (hr : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x (sys.toData tgt))
    (hsy : MultiLoopSynced r (3 * oversampleCap C a) cond x (sys.toData tgt)) :
    let D := 3 * oversampleCap C a
    let F := randMultiStepFactor C a maxBits
    let sC := 6 * D + 5
    let dec u := decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)
    let k : ℕ := if isU then 1 else 2
    ∃ μ, sys.Judge (multiLoopCode C a isU cond body) tgt μ
        (ProbComp.expect (pure (x, k)) fun z => ((F * z.2 - sC : ℕ) : ℝ≥0∞)) ∧
      (∀ z ∈ μ.support, sys.inv z ∧ MultiRel r D base S w₁ w₂ (dec z) (sys.toData z) ∧
        ∀ j < base, (sys.toData z).mem j = (sys.toData tgt).mem j) ∧
      μ.map dec = PMF.pure x := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hFcond : sC + 2 ≤ F := randMultiStepFactor_ge_cond C a maxBits
  refine ⟨PMF.pure tgt, ?_, fun z hz => by
      supp_cases hz
      refine ⟨hi, ?_, fun _ _ => rfl⟩
      dsimp only
      rwa [decodeMulti_eq hr htail],
    by simp [decodeMulti_eq hr htail]⟩
  cases isU with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    exact sys.mono (sys.loop_exit hi fun he => by
        change (sys.toData tgt).regs _ = (sys.toData tgt).regs _ at he
        exact mt hsy.2.mp hc (he.trans hsy.1))
      (by
        simp only [ProbComp.expect_pure]
        exact_mod_cast (show 2 ≤ F * 2 - sC by omega))
  | true =>
    simp only [↓reduceIte] at hc ⊢
    exact sys.mono (sys.loopUntil_exit (hU rfl) hi (by
        change (sys.toData tgt).regs _ = (sys.toData tgt).regs _
        exact (hsy.2.mpr hc).trans hsy.1.symm))
      (by
        simp only [ProbComp.expect_pure]
        exact_mod_cast (show 1 ≤ F * 1 - sC by omega))

private theorem multiDist_rand {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    {allowU : Bool} (sys : MultiDistSys r C a base S w₁ w₂ allowU)
    (d s : Fin r) {tailMem : ℕ → ℕ} {x : Data r}
    (htail : ∀ k, S ≤ k → x.mem k = tailMem k) {tgt : sys.State} (hi : sys.inv tgt)
    (hr : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x (sys.toData tgt)) :
    let D := 3 * oversampleCap C a
    let m : ProbComp (Data r × ℕ) :=
      ProbComp.unifFin (x.regs s) >>= fun k => pure (x.set d k.val, 1)
    let dec u := decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)
    ∃ μ, sys.Judge (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
        (.rand d s)) tgt μ
        ((randMultiStepFactor C a maxBits : ℝ≥0∞) * ProbComp.expect m fun z => (z.2 : ℝ≥0∞)) ∧
      (∀ z ∈ μ.support, sys.inv z ∧ MultiRel r D base S w₁ w₂ (dec z) (sys.toData z) ∧
        ∀ j < base, (sys.toData z).mem j = (sys.toData tgt).mem j) ∧
      μ.map dec = (Prod.fst <$> m).eval := by
  let D := 3 * oversampleCap C a
  have hFrand : multiRandExpectedSteps C a ≤ randMultiStepFactor C a maxBits := le_max_right _ _
  obtain ⟨μ, hμ, hsup, hmap⟩ := sys.of_rand hi hr
  refine ⟨μ, ?_, fun z hz => ?_, ?_⟩
  · rw [compileCodeMultiWithRand_rand]
    refine sys.mono hμ ?_
    simp only [ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_one, ProbComp.expect_const,
      mul_one]
    exact Nat.cast_le.mpr hFrand
  · obtain ⟨hzi, hzm, k, hrelk⟩ := hsup z hz
    refine ⟨hzi, ?_, fun j _ => congrFun hzm j⟩
    dsimp only
    rwa [decodeMulti_eq hrelk htail]
  · rw [Cslib.Probability.PMF.map_congr_on_support _ _
      (fun z => decodeMultiData r D base S w₁ w₂ x.mem (sys.toData z)) fun z hz => by
        obtain ⟨-, -, k, hrelk⟩ := hsup z hz
        exact (decodeMulti_eq hrelk htail).trans (decodeMulti_eq hrelk fun _ _ => rfl).symm, hmap]
    simp [ProbComp.eval_map, PMF.map]

private theorem multiDist_sim_core {isExact : Bool} {r C a base S w₁ w₂ maxBits : ℕ}
    {allowU : Bool} (sys : MultiDistSys r C a base S w₁ w₂ allowU)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {tailMem : ℕ → ℕ} {c : Code (wordBasis isExact) r} (hbits : maxConstBits c ≤ maxBits)
    (hallow : allowU = false → IsLoopUntilFree c) {src : Data r} {m : ProbComp (Data r × ℕ)}
    (htail : ∀ k, S ≤ k → src.mem k = tailMem k) (h : ExecRandBounded w₁ S c src m) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let F := randMultiStepFactor C a maxBits
    let dec (u : sys.State) : Data r := decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)
    let ok (baseMem : ℕ → ℕ) (u : sys.State) : Prop :=
      sys.inv u ∧ MultiRel r D base S w₁ w₂ (dec u) (sys.toData u) ∧
        ∀ j < base, (sys.toData u).mem j = baseMem j
    (∀ tgt, sys.inv tgt → MultiRel r D base S w₁ w₂ src (sys.toData tgt) →
      ∃ μ, sys.Judge (compileCodeMultiWithRand isExact cap (multiRandCode C a) c) tgt μ
          ((F : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) ∧
        (∀ z ∈ μ.support, ok (sys.toData tgt).mem z) ∧ μ.map dec = (Prod.fst <$> m).eval) ∧
    (∀ isU cond body, c = (if isU then .loopUntil cond body else .loop cond body) →
      ∀ tgt, sys.inv tgt → MultiRel r D base S w₁ w₂ src (sys.toData tgt) →
        MultiLoopSynced r D cond src (sys.toData tgt) →
        ∃ μ, sys.Judge (multiLoopCode C a isU cond body) tgt μ
            (ProbComp.expect m (fun z => ((F * z.2 - (6 * D + 5) : ℕ) : ℝ≥0∞))) ∧
          (∀ z ∈ μ.support, ok (sys.toData tgt).mem z) ∧ μ.map dec = (Prod.fst <$> m).eval) := by
  classical
  let cap := oversampleCap C a
  let D := 3 * cap
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  set dec : sys.State → Data r := fun u => decodeMultiData r D base S w₁ w₂ tailMem (sys.toData u)
  have hFcond : sC + 2 ≤ F := randMultiStepFactor_ge_cond C a maxBits
  have hFop : multiStepFactor cap maxBits ≤ F := le_max_left _ _
  induction h with
  | @skip x =>
    refine ⟨fun tgt hi hr => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    obtain ⟨t', hi', hd', hj⟩ := sys.of_exec hi (⟨0, le_rfl, .skip⟩ : ExecBounded w₂ _ .skip _ _ 0)
    exact ⟨PMF.pure t',
      sys.mono (by
        rw [compileCodeMultiWithRand_skip]
        exact hj) (by simp),
      fun z hz => by
        supp_cases hz
        exact ⟨hi', by simpa [dec, hd', decodeMulti_eq hr htail] using hr,
          fun _ _ => congrFun (congrArg Data.mem hd') _⟩, by simp [hd', decodeMulti_eq hr htail]⟩
  | @op o _ y hb ho =>
    refine ⟨fun tgt hi hr => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    obtain ⟨yt, hyt, hry, hmy⟩ := compileOpMulti_execBounded hw₂ (cap_mul_le hC) hfit hbits hr hb ho
    obtain ⟨t', hi', hd', hj⟩ := sys.of_exec hi hyt
    have hst : ∀ k, S ≤ k → y.mem k = tailMem k := fun k hk =>
      (execRandBounded_mem_tail (.op hb ho) (y, 1) rfl k hk).trans (htail k hk)
    exact ⟨PMF.pure t', by
      rw [compileCodeMultiWithRand_op]
      exact sys.mono hj (by
        simpa only [ProbComp.expect_pure, Nat.cast_one, mul_one] using Nat.cast_le.mpr hFop),
      fun z hz => by
        supp_cases hz
        exact ⟨hi', by simpa [dec, hd', decodeMulti_eq hry hst] using hry, fun j hj =>
            hd' ▸ hmy j hj⟩,
      by simp [hd', decodeMulti_eq hry hst]⟩
  | @rand d s x _ =>
    exact ⟨fun tgt hi hr => multiDist_rand sys d s htail hi hr,
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @seq _ _ _ _ _ h₁ _ ih₁ ih₂ =>
    refine ⟨fun tgt hi hr => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    obtain ⟨μ₁, hμ₁, hs₁, hm₁⟩ :=
      (ih₁ (le_trans (le_max_left _ _) hbits) (fun hf => (hallow hf).1) htail).1 tgt hi hr
    exact multiDist_seq sys h₁ htail tgt hμ₁ hs₁ hm₁ fun z₁ hz₁ =>
      (ih₂ z₁ hz₁ (le_trans (le_max_right _ _) hbits) (fun hf => (hallow hf).2)
        fun j hj => (execRandBounded_mem_tail h₁ _ hz₁ j hj).trans (htail j hj)).1
  | @branch_pos cond pos neg _ _ hc _ ih =>
    exact ⟨fun tgt hi hr => multiDist_branch sys hw₂ true cond pos neg hc tgt hi hr
      (ih (le_trans (le_max_left _ _) hbits) (fun hf => (hallow hf).1) htail).1,
      fun u _ _ heq => by cases u <;> cases heq⟩
  | @branch_neg cond pos neg _ _ hc _ ih =>
    exact ⟨fun tgt hi hr => multiDist_branch sys hw₂ false cond pos neg hc tgt hi hr
      (ih (le_trans (le_max_right _ _) hbits) (fun hf => (hallow hf).2) htail).1,
      fun u _ _ heq => by cases u <;> cases heq⟩
  | @loop_exit cond body x hc =>
    have hin := multiDist_loopExit (maxBits := maxBits) sys false (by simp) cond body htail hc
    exact ⟨multiDist_loopPre sys hw₂ false cond body (fun _ hz => by
      simp_all) hin, fun u _ _ heq => by
      cases u <;> cases heq
      exact hin⟩
  | @loopUntil_exit cond body x hc =>
    have haU : allowU = true := Bool.eq_true_of_not_eq_false hallow
    have hin := multiDist_loopExit (maxBits := maxBits) sys true (fun _ => haU) cond body htail hc
    exact ⟨multiDist_loopPre sys hw₂ true cond body (fun _ hz => by
      simp_all) hin, fun u _ _ heq => by
      cases u <;> cases heq
      exact hin⟩
  | @loop_iter cond body _ m₁ m₂ hc h₁ _ ih₁ ih₂ =>
    have hin tgt hi hr hsy :=
      multiDist_loopIter sys hw₂ false (by simp) cond body htail hc h₁ tgt hi hr hsy
        ((ih₁ hbits hallow htail).1 tgt hi hr) fun z₁ hz₁ =>
          (ih₂ z₁ hz₁ hbits hallow fun k hk =>
            (execRandBounded_mem_tail h₁ _ hz₁ k hk).trans (htail k hk)).2 false cond body rfl
    exact ⟨multiDist_loopPre sys hw₂ false cond body (fun _ hz => by
      supp_cases hz with ⟨_, _, _, _, rfl⟩
      omega) hin, fun u _ _ heq => by
      cases u <;> cases heq
      exact hin⟩
  | @loopUntil_iter cond body _ m₁ m₂ hc h₁ _ ih₁ ih₂ =>
    have haU : allowU = true := Bool.eq_true_of_not_eq_false hallow
    have hin tgt hi hr hsy :=
      multiDist_loopIter sys hw₂ true (fun _ => haU) cond body htail hc h₁ tgt hi hr hsy
        ((ih₁ hbits (fun hf => (hallow hf).elim) htail).1 tgt hi hr) fun z₁ hz₁ =>
          (ih₂ z₁ hz₁ hbits hallow fun k hk =>
            (execRandBounded_mem_tail h₁ _ hz₁ k hk).trans (htail k hk)).2 true cond body rfl
    exact ⟨multiDist_loopPre sys hw₂ true cond body (fun _ hz => by
      supp_cases hz with ⟨_, _, _, _, rfl⟩
      omega) hin, fun u _ _ heq => by
      cases u <;> cases heq
      exact hin⟩

private def codeDistBoundedSys (r C a base S w₁ w₂ : ℕ) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) :
    MultiDistSys r C a base S w₁ w₂ false where
  State := Data (multiRegs r (3 * oversampleCap C a))
  toData := id
  inv _ := True
  Judge := ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
  of_exec _ h := ⟨_, trivial, rfl, .of_execBounded h⟩
  of_rand _ hr :=
    let ⟨μ, hμ, hs, hm⟩ := multiRandCode_execCodeDistBounded
      (L := base + packedWords S w₁ w₂) hw₂ hC _ _ hr
    ⟨μ, hμ, fun z hz => ⟨trivial, hs z hz⟩, hm⟩
  mono := ExecCodeDistBounded.mono
  seq := ExecCodeDistBounded.seq
  branch_pos := ExecCodeDistBounded.branch_pos
  branch_neg := ExecCodeDistBounded.branch_neg
  loop_exit _ := ExecCodeDistBounded.loop_exit
  loop_iter := ExecCodeDistBounded.loop_iter
  loopUntil_exit h := by cases h
  loopUntil_iter h := by cases h

private def rCodeDistSys (r C a base S w₁ w₂ : ℕ) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) :
    MultiDistSys r C a base S w₁ w₂ true where
  State := RData (multiRegs r (3 * oversampleCap C a))
  toData := RData.toData
  inv x := x.frontier = base + packedWords S w₁ w₂
  Judge c x μ T := ExecRCodeDist w₂ (RCode.ofCode c) x μ T (base + packedWords S w₁ w₂)
  of_exec hfr h := by
    refine ⟨⟨_, _, base + packedWords S w₁ w₂⟩, rfl, rfl, ?_⟩
    have hd := ExecRCodeDist.of_demonicExec (RDemonicExec.of_execBounded hfr.le hfr.ge h)
    rwa [hfr] at hd
  of_rand hfr hr :=
    let ⟨μ, hμ, hs, hm⟩ := multiRandCode_execRCodeDist hw₂ hC _ _ hfr.le hr
    ⟨μ, hμ, fun z hz => ⟨(hs z hz).1.trans hfr, (hs z hz).2⟩, hm⟩
  mono := ExecRCodeDist.mono
  seq := ExecRCodeDist.seq
  branch_pos := ExecRCodeDist.branch_pos
  branch_neg := ExecRCodeDist.branch_neg
  loop_exit := fun {cd body x} hfr hnc => ExecRCodeDist.loop_exit hfr.le hnc
  loop_iter := ExecRCodeDist.loop_iter
  loopUntil_exit := fun _ {cd body x} hfr hc => ExecRCodeDist.loopUntil_exit hfr.le hc
  loopUntil_iter _ := ExecRCodeDist.loopUntil_iter

private theorem bidir_multi_branch_lift {isExact : Bool} {C a r base S w₁ w₂ : ℕ} {allowU : Bool}
    (sys : MultiDistSys r C a base S w₁ w₂ allowU) {Big : Type*}
    (toBigData : Big → Data (randBidirRegs r C a))
    (bigJudge : Code .exact (randBidirRegs r C a) → Big → PMF Big → ℝ≥0∞ → Prop)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hle : ¬w₁ ≤ w₂) {c : Code (wordBasis isExact) r} (hlf : allowU = false → IsLoopUntilFree c)
    {src : Data r} {tgt : Data (randBidirRegs r C a)} {m : ProbComp (Data r × ℕ)}
    (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m) (init : Big) (t1State : sys.State)
    (ht1_inv : sys.inv t1State)
    (ht1_data : sys.toData t1State =
      (tgt.set (Fin.castAdd r (multiScratch r (3 * oversampleCap C a) ⟨0, Nat.succ_pos _⟩))
        w₂).comap (Fin.castAdd r))
    (ext : sys.State → Big)
    (hext_data : ∀ u, toBigData (ext u) =
      (sys.toData u).extend (Fin.castAdd r)
        (tgt.set (Fin.castAdd r (multiScratch r (3 * oversampleCap C a) ⟨0, Nat.succ_pos _⟩)) w₂))
    (hwrap : ∀ {μm T},
      let D := 3 * oversampleCap C a
      let wSlot := Fin.castAdd r (multiScratch r D ⟨0, Nat.succ_pos _⟩)
      let t₁ := tgt.set wSlot w₂
      ExecBoundedExact (B := .exact) w₂ (base + packedWords S w₁ w₂) (.op (.exactWidth wSlot))
        tgt t₁ 1 →
      t₁.regs wSlot < t₁.regs (Fin.castAdd r (multiWidthReg r D)) →
      sys.Judge (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c)
        t1State μm T →
      bigJudge (compileCodeRand isExact C a c) init (μm.map ext) (T + 2)) :
    let D := 3 * oversampleCap C a
    ∃ μ, bigJudge (compileCodeRand isExact C a c) init μ
        (randMultiStepFactor C a (maxConstBits c) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + 2) ∧
      (∀ z ∈ μ.support, (∃ u, ext u = z ∧ sys.inv u) ∧ (toBigData z).Bounded w₂ ∧
        (∀ addr < base, (toBigData z).mem addr = tgt.mem addr) ∧
        MultiRel r D base S w₁ w₂
          (decodeMultiData r D base S w₁ w₂ src.mem ((toBigData z).comap (Fin.castAdd r)))
          ((toBigData z).comap (Fin.castAdd r))) ∧
      μ.map (fun z => decodeMultiData r D base S w₁ w₂ src.mem
        ((toBigData z).comap (Fin.castAdd r))) = (Prod.fst <$> m).eval := by
  set D := 3 * oversampleCap C a
  set L := base + packedWords S w₁ w₂
  set wSlot := Fin.castAdd r (multiScratch r D ⟨0, Nat.succ_pos _⟩)
  set t₁ := tgt.set wSlot w₂
  obtain ⟨h1e, ht₁b, hrel₁, hwSlot, hw₁eq, -⟩ := bidir_exactWidth_step (L := L) htb hrel
  have hrel₁' : MultiRel r D base S w₁ w₂ src (sys.toData t1State) := ht1_data ▸ hrel₁
  obtain ⟨μm, hμm, hsm, hmm⟩ :=
    (multiDist_sim_core sys hw₂ hC hfit le_rfl hlf (fun _ _ => rfl) h).1 t1State ht1_inv hrel₁'
  have hinj := Fin.castAdd_injective (multiRegs r D) r
  have hlt : t₁.regs wSlot < t₁.regs (Fin.castAdd r (multiWidthReg r D)) := by
    rw [hwSlot, hw₁eq]
    omega
  refine ⟨μm.map ext, hwrap h1e hlt hμm, fun z hz => ?_, ?_⟩
  · supp_cases hz with ⟨u, hu, rfl⟩
    obtain ⟨hinv, hur, hum⟩ := hsm u hu
    have hcm : (toBigData (ext u)).comap (Fin.castAdd r) = sys.toData u := by
      rw [hext_data u, Data.comap_extend hinj]
    refine ⟨⟨u, rfl, hinv⟩, hext_data u ▸ Data.Bounded.extend hinj hur.tgt_bounded ht₁b,
      fun addr haddr => ?_, hcm.symm ▸ hur⟩
    have hm1 : (toBigData (ext u)).mem addr = (sys.toData u).mem addr := by
      rw [hext_data u]
      rfl
    have hm2 : (sys.toData t1State).mem addr = tgt.mem addr := by
      rw [ht1_data]
      rfl
    exact hm1.trans ((hum addr haddr).trans hm2)
  · rw [← hmm, PMF.map_comp]
    exact Cslib.Probability.PMF.map_congr_on_support _ _ _ fun u _ => by
      dsimp only [Function.comp_apply]
      rw [hext_data u, Data.comap_extend hinj]

/-- Full-`Code` (including `Code.loopUntil`) zero-bias distributional lifting into `ExecRCodeDist`
on `RCode.ofCode (compileCodeRand isExact C a c)` at constant packed frontier
`base + packedWords S w₁ w₂` (requiring only `base + packedWords S w₁ w₂ ≤ 2 ^ w₂`). -/
theorem compileCodeRand_execRCodeDist {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {m : ProbComp (Data r × ℕ)} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m) :
    let D := 3 * oversampleCap C a
    let L := base + packedWords S w₁ w₂
    let T_tgt : ℝ≥0∞ := if w₁ ≤ w₂ then
        singleStepFactor * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + randBidirOverhead r C a
      else randMultiStepFactor C a (maxConstBits c) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + 2
    ∃ μ, ExecRCodeDist w₂ (RCode.ofCode (compileCodeRand isExact C a c))
        ⟨tgt.regs, tgt.mem, L⟩ μ T_tgt L ∧
      (∀ z ∈ μ.support, z.frontier = L ∧ z.toData.Bounded w₂ ∧
        (∀ addr < base, z.mem addr = tgt.mem addr) ∧
        MultiRel r D base S w₁ w₂
          (decodeMultiData r D base S w₁ w₂ src.mem (z.toData.comap (Fin.castAdd r)))
          (z.toData.comap (Fin.castAdd r))) ∧
      μ.map (fun z => decodeMultiData r D base S w₁ w₂ src.mem (z.toData.comap (Fin.castAdd r))) =
        (Prod.fst <$> m).eval := by
  set D := 3 * oversampleCap C a
  set L := base + packedWords S w₁ w₂
  by_cases hle : w₁ ≤ w₂
  · simp only [hle, ↓reduceIte]
    obtain ⟨m', hm', htr, hd, hexp⟩ := single_bidir_execRandBounded hw₂ hle hC hfit htb hrel h
    refine ⟨_, (ExecRCodeDist.of_execRandBounded
        (x := ⟨tgt.regs, tgt.mem, L⟩) le_rfl le_rfl hm').mono
      hexp, fun z hz => ?_, by
        rw [← hd, ProbComp.eval_map, PMF.map_comp, PMF.map_comp]
        congr 1⟩
    supp_cases hz with ⟨z', hz', rfl⟩
    obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support (ProbComp.support_eval _ ▸ hz')
    obtain ⟨u, _, _, hzb, hur, hut, hum, -⟩ := htr z' q' hq'
    have hdk := decodeMulti_eq hur hut
    exact ⟨rfl, hzb, hum, hdk.symm ▸ hur⟩
  · simp only [hle, ↓reduceIte]
    set wSlot := Fin.castAdd r (multiScratch r D ⟨0, Nat.succ_pos _⟩)
    set t₁ : RData (randBidirRegs r C a) := ⟨(tgt.set wSlot w₂).regs, tgt.mem, L⟩
    have hinj := Fin.castAdd_injective (multiRegs r D) r
    obtain ⟨μ, hμ, hsup, hmap⟩ := bidir_multi_branch_lift
      (rCodeDistSys r C a base S w₁ w₂ hw₂ hC) RData.toData
      (fun c' x ν T => ExecRCodeDist w₂ (RCode.ofCode c') x ν T L)
      hw₂ hC hfit hle (fun h => by cases h) htb hrel h ⟨tgt.regs, tgt.mem, L⟩
      (t₁.comap (Fin.castAdd r)) rfl rfl (fun u => u.extend (Fin.castAdd r) t₁)
      (fun _ => rfl) fun h1e hlt hμm => by
        have h1 : ExecRCodeDist (B := .exact) w₂ (.op (.exactWidth wSlot)) ⟨tgt.regs, tgt.mem, L⟩
            (PMF.pure t₁) 1 L := by
          simpa only [Nat.cast_one, RCode.ofCode, Data.set_mem, t₁, wSlot, D] using
            ExecRCodeDist.of_demonicExec
              (RDemonicExec.of_execBounded (x := ⟨tgt.regs, tgt.mem, L⟩) (L_peak := L)
                le_rfl le_rfl ⟨1, le_rfl, h1e⟩)
        have hren : ExecRCodeDist w₂ (RCode.ofCode
            ((compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c).rename
              (Fin.castAdd r))) t₁ ( _ ) _ L :=
          rCode_ofCode_rename (Fin.castAdd r) _ ▸ ExecRCodeDist.rename hinj hμm
        rw [compileCodeRand_def, compileCodeWithRand_def]
        refine (h1.seq_pure (.branch_pos
          (cond := Cond.lt wSlot (Fin.castAdd r (multiWidthReg r D))) hlt hren)).mono
          (le_of_eq ?_)
        rw [← one_add_one_eq_two]
        ac_rfl
    exact ⟨μ, hμ, fun z hz =>
      let ⟨⟨u, hzu, huf⟩, hzb, hum, hur⟩ := hsup z hz
      ⟨hzu ▸ huf, hzb, hum, hur⟩, hmap⟩

/-- Tight frontier-bounded compositional `ExecCodeDistBounded` lifting for `compileCodeRand` at
address limit `L = base + packedWords S w₁ w₂`, preserving memory outside `[base, L)`. Supports
full `Code` (including `Code.loopUntil`) in the growing regime `w₁ ≤ w₂` and requires
`IsLoopUntilFree c` only in the shrinking regime `w₂ < w₁` (since `ExecCodeDistBounded` has no
`loopUntil` iteration constructor; shrinking-regime `loopUntil` lifting is tracked on `#13297`). -/
theorem compileCodeRand_execCodeDistBounded {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} (hlf : w₂ < w₁ → IsLoopUntilFree c) {src : Data r}
    {tgt : Data (randBidirRegs r C a)} {m : ProbComp (Data r × ℕ)} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m) :
    let D := 3 * oversampleCap C a
    let L := base + packedWords S w₁ w₂
    let T_tgt : ℝ≥0∞ := if w₁ ≤ w₂ then
        singleStepFactor * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + randBidirOverhead r C a
      else randMultiStepFactor C a (maxConstBits c) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + 2
    ∃ μ, ExecCodeDistBounded w₂ L (compileCodeRand isExact C a c) tgt μ T_tgt ∧
      (∀ z ∈ μ.support, z.Bounded w₂ ∧
        (∀ addr < base, z.mem addr = tgt.mem addr) ∧
        (∀ addr, L ≤ addr → z.mem addr = tgt.mem addr) ∧
        MultiRel r D base S w₁ w₂
          (decodeMultiData r D base S w₁ w₂ src.mem (z.comap (Fin.castAdd r)))
          (z.comap (Fin.castAdd r))) ∧
      μ.map (fun z => decodeMultiData r D base S w₁ w₂ src.mem (z.comap (Fin.castAdd r))) =
        (Prod.fst <$> m).eval := by
  set D := 3 * oversampleCap C a
  set L := base + packedWords S w₁ w₂
  by_cases hle : w₁ ≤ w₂
  · simp only [hle, ↓reduceIte]
    obtain ⟨m', hm', htr, hd, hexp⟩ := single_bidir_execRandBounded hw₂ hle hC hfit htb hrel h
    have hcd := (ExecCodeDistBounded.of_execRandBounded hm').mono hexp
    refine ⟨_, hcd, fun z hz => ?_, hd⟩
    have hhi := hcd.mem_eq_of_ge z hz
    rw [ProbComp.eval_map, PMF.support_map, Set.mem_image, ProbComp.support_eval] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support hz'
    obtain ⟨_, _, _, hzb, hur, hut, hum, -⟩ := htr z' q' hq'
    exact ⟨hzb, hum, hhi, by rwa [decodeMulti_eq hur hut]⟩
  · simp only [hle, ↓reduceIte]
    set wSlot := Fin.castAdd r (multiScratch r D ⟨0, Nat.succ_pos _⟩)
    set t₁ := tgt.set wSlot w₂
    have hinj := Fin.castAdd_injective (multiRegs r D) r
    obtain ⟨μ, hcd, hsup, hmap⟩ := bidir_multi_branch_lift
      (codeDistBoundedSys r C a base S w₁ w₂ hw₂ hC) id (ExecCodeDistBounded w₂ L)
      hw₂ hC hfit hle (fun _ => hlf (Nat.lt_of_not_ge hle)) htb hrel h tgt
      (t₁.comap (Fin.castAdd r)) trivial rfl (fun u => u.extend (Fin.castAdd r) t₁)
      (fun _ => rfl) fun h1e hlt hμm => by
        have h1 : ExecCodeDistBounded (B := .exact) w₂ L (.op (.exactWidth wSlot)) tgt
            (PMF.pure t₁) 1 := by
          simpa only [Nat.cast_one] using ExecCodeDistBounded.of_execBoundedExact h1e
        rw [compileCodeRand_def, compileCodeWithRand_def]
        refine (h1.seq_pure (.branch_pos
          (cond := Cond.lt wSlot (Fin.castAdd r (multiWidthReg r D))) hlt
          (hμm.rename hinj))).mono (le_of_eq ?_)
        rw [← one_add_one_eq_two]
        ac_rfl
    exact ⟨μ, hcd, fun z hz =>
      let ⟨_, hzb, hum, hur⟩ := hsup z hz
      ⟨hzb, hum, hcd.mem_eq_of_ge z hz, hur⟩, hmap⟩

/-- Compositional `ExecCodeDist` lifting for `IsLoopUntilFree` structured programs (`ExecCodeDist`
has no `loopUntil` iteration constructor; see `compileCodeRand_execRCodeDist` and
`compileCodeRand_program` for full `Code`). -/
theorem compileCodeRand_execCodeDist {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} (hlf : IsLoopUntilFree c) {src : Data r}
    {tgt : Data (randBidirRegs r C a)} {m : ProbComp (Data r × ℕ)} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m) :
    let D := 3 * oversampleCap C a
    let T_tgt : ℝ≥0∞ := if w₁ ≤ w₂ then
        singleStepFactor * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + randBidirOverhead r C a
      else randMultiStepFactor C a (maxConstBits c) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + 2
    ∃ μ, ExecCodeDist w₂ (compileCodeRand isExact C a c) tgt μ T_tgt ∧
      (∀ z ∈ μ.support, z.Bounded w₂ ∧ (∀ addr < base, z.mem addr = tgt.mem addr) ∧
        MultiRel r D base S w₁ w₂
          (decodeMultiData r D base S w₁ w₂ src.mem (z.comap (Fin.castAdd r)))
          (z.comap (Fin.castAdd r))) ∧
      μ.map (fun z => decodeMultiData r D base S w₁ w₂ src.mem (z.comap (Fin.castAdd r))) =
        (Prod.fst <$> m).eval :=
  let ⟨μ, hcd, hs, hm⟩ := compileCodeRand_execCodeDistBounded hw₂ hC hfit (fun _ => hlf) htb hrel h
  ⟨μ, hcd.toExecCodeDist, fun z hz =>
    let ⟨h1, h2, _, h3⟩ := hs z hz
    ⟨h1, h2, h3⟩, hm⟩


end Cslib.WordRAM.WordSize
