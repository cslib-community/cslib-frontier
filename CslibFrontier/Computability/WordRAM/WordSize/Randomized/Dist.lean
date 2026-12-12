/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.Randomized.Single
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith

/-!
# Zero-bias distributional lifting for fixed-memory `Code`

Multi-limb compositional `ExecCodeDistBounded` simulation (`multiDist_sim_core`, covering full
`Code` including `Code.loopUntil` and unbounded `ExecCodeDistBounded.loop_geometric` retry loops)
and top-level zero-bias expected-time lifting theorems (`compileCodeRand_execRCodeDist`,
`compileCodeRand_execCodeDistBounded`, `compileCodeRand_execCodeDist`).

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

/-! ## Section 4: Fixed-memory distributional lifting -/

private theorem expect_bind_steps {r : ℕ} (m₁ : ProbComp (Data r × ℕ))
    (m₂ : Data r → ProbComp (Data r × ℕ)) (d : ℕ) :
    ProbComp.expect (do
        let z₁ ← m₁
        let z₂ ← m₂ z₁.1
        pure (z₂.1, z₁.2 + z₂.2 + d)) (fun z => (z.2 : ℝ≥0∞)) =
      ProbComp.expect m₁ (fun z => (z.2 : ℝ≥0∞)) + d +
        ∑' y, (Prod.fst <$> m₁).eval y * ProbComp.expect (m₂ y) (fun z => (z.2 : ℝ≥0∞)) := by
  simp only [ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_add]
  have hinner (z₁ : Data r × ℕ) :
      ProbComp.expect (m₂ z₁.1) (fun z₂ => (z₁.2 : ℝ≥0∞) + (z₂.2 : ℝ≥0∞) + d) =
        ((z₁.2 : ℝ≥0∞) + d) + ProbComp.expect (m₂ z₁.1) (fun z₂ => (z₂.2 : ℝ≥0∞)) := by
    rw [show (fun z₂ : Data r × ℕ => (z₁.2 : ℝ≥0∞) + (z₂.2 : ℝ≥0∞) + d) =
        fun z₂ => ((z₁.2 : ℝ≥0∞) + d) + (z₂.2 : ℝ≥0∞) from funext fun _ => by ac_rfl,
      ProbComp.expect_add, ProbComp.expect_const]
  simp_rw [hinner]
  rw [ProbComp.expect_add, ProbComp.expect_add, ProbComp.expect_const,
    ← ProbComp.expect_map Prod.fst m₁ (fun y => ProbComp.expect (m₂ y) fun z₂ => (z₂.2 : ℝ≥0∞))]
  rfl

private theorem execCodeDistBounded_elim {B : Basis} {r w L : ℕ}
    {P : Code B r → Data r → PMF (Data r) → ℝ≥0∞ → Prop}
    (h_congr : ∀ {c x μ μ' T T'}, P c x μ T → μ = μ' → T ≤ T' → P c x μ' T')
    (h_skip : ∀ {x : Data r}, P .skip x (PMF.pure x) 0)
    (h_op : ∀ {o : Op B r} {x y : Data r}, o.BoundedAccess L x → o.eval w x = some y →
      P (.op o) x (PMF.pure y) 1)
    (h_rand : ∀ {dst src : Fin r} {x : Data r}, Fits w (x.regs src) →
      P (.rand dst src) x ((ProbComp.unifFin (x.regs src)).eval.map fun k => x.set dst k.val) 1)
    (h_seq : ∀ {c₁ c₂ : Code B r} {x : Data r} {μ₁ : PMF (Data r)}
      {μ₂ : Data r → PMF (Data r)} {T₁ : ℝ≥0∞} {T₂ : Data r → ℝ≥0∞},
      ExecCodeDistBounded w L c₁ x μ₁ T₁ → P c₁ x μ₁ T₁ →
      (∀ y ∈ μ₁.support, P c₂ y (μ₂ y) (T₂ y)) →
      P (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + ∑' y, μ₁ y * T₂ y))
    (h_branch_pos : ∀ {cond : Cond r} {pos neg : Code B r} {x : Data r}
      {μ : PMF (Data r)} {T : ℝ≥0∞},
      cond.Holds x → P pos x μ T → P (.branch cond pos neg) x μ (T + 1))
    (h_branch_neg : ∀ {cond : Cond r} {pos neg : Code B r} {x : Data r}
      {μ : PMF (Data r)} {T : ℝ≥0∞},
      ¬cond.Holds x → P neg x μ T → P (.branch cond pos neg) x μ (T + 2))
    (h_loop_exit : ∀ {cond : Cond r} {body : Code B r} {x : Data r},
      ¬cond.Holds x → P (.loop cond body) x (PMF.pure x) 2)
    (h_loopUntil_exit : ∀ {cond : Cond r} {body : Code B r} {x : Data r},
      cond.Holds x → P (.loopUntil cond body) x (PMF.pure x) 1)
    (h_loop_iter : ∀ {cond : Cond r} {body : Code B r} {x : Data r} {μb : PMF (Data r)}
      {μl : Data r → PMF (Data r)} {Tb : ℝ≥0∞} {Tl : Data r → ℝ≥0∞},
      cond.Holds x → ExecCodeDistBounded w L body x μb Tb → P body x μb Tb →
      (∀ y ∈ μb.support, P (.loop cond body) y (μl y) (Tl y)) →
      P (.loop cond body) x (μb.bind μl) (Tb + 2 + ∑' y, μb y * Tl y))
    (h_loopUntil_iter : ∀ {cond : Cond r} {body : Code B r} {x : Data r} {μb : PMF (Data r)}
      {μl : Data r → PMF (Data r)} {Tb : ℝ≥0∞} {Tl : Data r → ℝ≥0∞},
      ¬cond.Holds x → ExecCodeDistBounded w L body x μb Tb → P body x μb Tb →
      (∀ y ∈ μb.support, P (.loopUntil cond body) y (μl y) (Tl y)) →
      P (.loopUntil cond body) x (μb.bind μl) (Tb + 2 + ∑' y, μb y * Tl y))
    (h_loop_geom : ∀ {cond : Cond r} {body : Code B r}
      (I Q : Data r → Prop) {μ_body : Data r → PMF (Data r)} {T_body : Data r → ℝ≥0∞}
      {B_body p_exit : ℝ≥0∞} {x : Data r},
      0 < p_exit → p_exit ≠ ⊤ →
      (∀ z, I z → cond.Holds z → ExecCodeDistBounded w L body z (μ_body z) (T_body z)) →
      (∀ z, I z → cond.Holds z → P body z (μ_body z) (T_body z)) →
      (∀ z, I z → cond.Holds z → T_body z ≤ B_body) →
      (∀ z, I z → cond.Holds z →
        ∀ y ∈ (μ_body z).support, Probability.PMF.LoopStateInv cond.Holds I Q y) →
      (∀ z, I z → cond.Holds z → p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y}) →
      Probability.PMF.LoopStateInv cond.Holds I Q x →
      P (.loop cond body) x (Probability.PMF.loopExit cond.Holds μ_body x)
        ((B_body + 2) / p_exit + 2))
    {c : Code B r} {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞}
    (h : ExecCodeDistBounded w L c x μ T) : P c x μ T := by
  have eval_bind (m₁ : ProbComp (Data r × ℕ)) (m₂ : Data r → ProbComp (Data r × ℕ))
      (f : ℕ → ℕ → ℕ) :
      (Prod.fst <$> (do
          let z₁ ← m₁
          let z₂ ← m₂ z₁.1
          pure (z₂.1, f z₁.2 z₂.2))).eval =
        (Prod.fst <$> m₁).eval.bind (fun y => (Prod.fst <$> m₂ y).eval) := by
    simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  have mem_fst {m : ProbComp (Data r × ℕ)} {y : Data r} (hy : y ∈ (Prod.fst <$> m).eval.support) :
      ∃ z ∈ m.support, z.1 = y := by
    simpa only [ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.support_eval] using hy
  induction h with
  | @of_execRand c x m hm =>
    induction hm with
    | skip => simpa [ProbComp.expect_pure] using h_skip
    | op hb ho => simpa [ProbComp.expect_pure] using h_op hb ho
    | @rand dst src x hfit =>
      exact h_congr (h_rand (dst := dst) hfit)
        (by
          ext z
          simp [ProbComp.eval_map, PMF.map_apply])
        (by simp [ProbComp.expect_map, ProbComp.expect_const])
    | @seq c₁ c₂ x m₁ m₂ h₁ _ ih₁ ih₂ =>
      exact h_congr (h_seq (.of_execRandBounded h₁) ih₁ fun _ hy =>
          let ⟨z, hz, hzy⟩ := mem_fst hy
          hzy ▸ ih₂ z hz)
        (eval_bind m₁ m₂ (· + ·)).symm (by simpa using (expect_bind_steps m₁ m₂ 0).ge)
    | @branch_pos cond pos neg x m hc _ ih =>
      exact h_congr (h_branch_pos (neg := neg) hc ih) (by simp [Functor.map_map])
        (by simp [ProbComp.expect_map, ProbComp.expect_add, ProbComp.expect_const])
    | @branch_neg cond pos neg x m hc _ ih =>
      exact h_congr (h_branch_neg (pos := pos) hc ih) (by simp [Functor.map_map])
        (by simp [ProbComp.expect_map, ProbComp.expect_add, ProbComp.expect_const])
    | @loop_exit cond body x hc => simpa [ProbComp.expect_pure] using h_loop_exit (body := body) hc
    | @loopUntil_exit cond body x hc =>
      simpa [ProbComp.expect_pure] using h_loopUntil_exit (body := body) hc
    | @loop_iter cond body x mb ml hc hb _ ihb ihl =>
      exact h_congr (h_loop_iter hc (.of_execRandBounded hb) ihb fun _ hy =>
          let ⟨z, hz, hzy⟩ := mem_fst hy
          hzy ▸ ihl z hz)
        (eval_bind mb ml (fun a b => a + b + 2)).symm
        (by simpa using (expect_bind_steps mb ml 2).ge)
    | @loopUntil_iter cond body x mb ml hc hb _ ihb ihl =>
      exact h_congr (h_loopUntil_iter hc (.of_execRandBounded hb) ihb fun _ hy =>
          let ⟨z, hz, hzy⟩ := mem_fst hy
          hzy ▸ ihl z hz)
        (eval_bind mb ml (fun a b => a + b + 2)).symm
        (by simpa using (expect_bind_steps mb ml 2).ge)
  | mono _ hle ih => exact h_congr ih rfl hle
  | seq h₁ _ ih₁ ih₂ => exact h_seq h₁ ih₁ ih₂
  | branch_pos hc _ ih => exact h_branch_pos hc ih
  | branch_neg hc _ ih => exact h_branch_neg hc ih
  | loop_iter hc hb _ ihb ihl => exact h_loop_iter hc hb ihb ihl
  | loopUntil_iter hc hb _ ihb ihl => exact h_loopUntil_iter hc hb ihb ihl
  | loop_geometric I Q hp_pos hp_top hb hB hinv hp_exit hx ihb =>
    exact h_loop_geom I Q hp_pos hp_top hb ihb hB hinv hp_exit hx

private theorem multiDist_branch {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    (hw₂ : 2 ≤ w₂) (takePos : Bool) (cond : Cond r) (pos neg : Code (wordBasis isExact) r)
    {tailMem : ℕ → ℕ} {x : Data r} {μb : PMF (Data r)} {Tb : ℝ≥0∞}
    (hc : if takePos then cond.Holds x else ¬cond.Holds x)
    (tgt : Data (multiRegs r (3 * oversampleCap C a)))
    (hr : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x tgt)
    (ih : ∀ yc, MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x yc →
      ∃ μ, ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
          (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
            (if takePos then pos else neg)) yc μ
          ((randMultiStepFactor C a maxBits : ℝ≥0∞) * Tb) ∧
        (∀ z ∈ μ.support,
          MultiRel r (3 * oversampleCap C a) base S w₁ w₂
            (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem z) z ∧
          ∀ j < base, z.mem j = yc.mem j) ∧
        μ.map (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem) = μb) :
    let D := 3 * oversampleCap C a
    let step : ℝ≥0∞ := if takePos then 1 else 2
    ∃ μ, ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
          (.branch cond pos neg)) tgt μ
        ((randMultiStepFactor C a maxBits : ℝ≥0∞) * (Tb + step)) ∧
      (∀ z ∈ μ.support,
        MultiRel r D base S w₁ w₂ (decodeMultiData r D base S w₁ w₂ tailMem z) z ∧
        ∀ j < base, z.mem j = tgt.mem j) ∧
      μ.map (decodeMultiData r D base S w₁ w₂ tailMem) = μb := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hFcond : sC + 2 ≤ F := randMultiStepFactor_ge_cond C a maxBits
  obtain ⟨yc, hyc, hryc, hmyc, hone, hcond⟩ :=
    compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hr
  obtain ⟨μ, hμ, hsup, hmap⟩ := ih yc hryc
  let step : ℕ := if takePos then 1 else 2
  have hbr : ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
      (.branch (.eq (multiCondReg r D) (multiOneReg r D))
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) pos)
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) neg)) yc μ
      ((F : ℝ≥0∞) * Tb + step) := by
    cases takePos with
    | true =>
      simp only [↓reduceIte, step, Nat.cast_one] at hc hμ ⊢
      exact ExecCodeDistBounded.branch_pos (cond := .eq (multiCondReg r D) (multiOneReg r D))
        (by
          change yc.regs _ = _
          rw [hone, hcond.mpr hc]) hμ
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, step, Nat.cast_ofNat] at hc hμ ⊢
      exact ExecCodeDistBounded.branch_neg (cond := .eq (multiCondReg r D) (multiOneReg r D))
        (by
          change yc.regs _ ≠ _
          rw [hone]
          exact mt hcond.mp hc) hμ
  refine ⟨μ, ?_, fun z hz => ⟨(hsup z hz).1,
      fun j hj => (hsup z hz).2 j hj |>.trans (congrFun hmyc j)⟩, hmap⟩
  rw [compileCodeMultiWithRand_branch]
  refine ((ExecCodeDistBounded.of_execBounded hyc).seq_pure hbr).mono ?_
  have hsle : (sC : ℝ≥0∞) + step ≤ (F : ℝ≥0∞) * step := by
    have : 1 ≤ step ∧ step ≤ 2 := by cases takePos <;> decide
    exact_mod_cast (show sC + step ≤ F * step by nlinarith)
  have hstep_cast : (step : ℝ≥0∞) = if takePos then 1 else 2 := by cases takePos <;> simp [step]
  rw [← hstep_cast, mul_add (F : ℝ≥0∞)]
  exact (show (sC : ℝ≥0∞) + ((F : ℝ≥0∞) * Tb + step) = (F : ℝ≥0∞) * Tb + ((sC : ℝ≥0∞) + step) by
    ac_rfl).trans_le (add_le_add le_rfl hsle)

private theorem multiDist_loopPre {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    (hw₂ : 2 ≤ w₂) (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r)
    {tailMem : ℕ → ℕ} {x : Data r} {μ₀ : PMF (Data r)} {T₀ : ℝ≥0∞}
    (hge : ((6 * (3 * oversampleCap C a) + 5 : ℕ) : ℝ≥0∞) ≤
      (randMultiStepFactor C a maxBits : ℝ≥0∞) * T₀)
    (hin : ∀ yc, MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x yc →
      MultiLoopSynced r (3 * oversampleCap C a) cond x yc →
      ∃ μ, ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
          (multiLoopCode C a isU cond body) yc μ
          ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₀ - (6 * (3 * oversampleCap C a) + 5 : ℕ)) ∧
        (∀ z ∈ μ.support, MultiRel r (3 * oversampleCap C a) base S w₁ w₂
          (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem z) z ∧
          ∀ j < base, z.mem j = yc.mem j) ∧
        μ.map (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem) = μ₀)
    (tgt : Data (multiRegs r (3 * oversampleCap C a)))
    (hr : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x tgt) :
    let D := 3 * oversampleCap C a
    ∃ μ, ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
          (if isU then .loopUntil cond body else .loop cond body)) tgt μ
        ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₀) ∧
      (∀ z ∈ μ.support, MultiRel r D base S w₁ w₂
        (decodeMultiData r D base S w₁ w₂ tailMem z) z ∧ ∀ j < base, z.mem j = tgt.mem j) ∧
      μ.map (decodeMultiData r D base S w₁ w₂ tailMem) = μ₀ := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  obtain ⟨yc, hyc, hryc, hmyc, hone, hcond⟩ :=
    compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hr
  obtain ⟨μ, hμ, hsup, hmap⟩ := hin yc hryc ⟨hone, hcond⟩
  have hcode : compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
      (if isU then .loopUntil cond body else .loop cond body) =
      .seq (compileCondMulti r D cond) (multiLoopCode C a isU cond body) := by
    cases isU <;> simp [compileCodeMultiWithRand_loop, compileCodeMultiWithRand_loopUntil,
      multiLoopCode, D]
  rw [hcode]
  refine ⟨μ, ((ExecCodeDistBounded.of_execBounded hyc).seq_pure hμ).mono
      (le_of_eq (add_tsub_cancel_of_le hge)),
    fun z hz => ⟨(hsup z hz).1, fun j hj => (hsup z hz).2 j hj |>.trans (congrFun hmyc j)⟩, hmap⟩

private theorem multiDist_bodyCond {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (cond : Cond r) {tailMem : ℕ → ℕ} {body : Code (wordBasis isExact) r}
    {x : Data r} {μ₁ : PMF (Data r)} {Tb T₁ : ℝ≥0∞}
    (h₁ : ExecCodeDistBounded w₁ S body x μ₁ Tb) (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    {tgt : Data (multiRegs r (3 * oversampleCap C a))}
    {μb : PMF (Data (multiRegs r (3 * oversampleCap C a)))}
    (hμb : ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
      (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) body) tgt μb T₁)
    (hsb : ∀ z ∈ μb.support, MultiRel r (3 * oversampleCap C a) base S w₁ w₂
      (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem z) z ∧
      ∀ j < base, z.mem j = tgt.mem j)
    (hmb : μb.map (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem) = μ₁) :
    let D := 3 * oversampleCap C a
    let dec := decodeMultiData r D base S w₁ w₂ tailMem
    ∃ μbc, ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
        (.seq (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) body)
          (compileCondMulti r D cond)) tgt μbc (T₁ + (6 * D + 5 : ℕ)) ∧
      (∀ u ∈ μbc.support, MultiRel r D base S w₁ w₂ (dec u) u ∧
        MultiLoopSynced r D cond (dec u) u ∧ ∀ j < base, u.mem j = tgt.mem j) ∧
      μbc.map dec = μ₁ := by
  classical
  let D := 3 * oversampleCap C a
  set dec := decodeMultiData r D base S w₁ w₂ tailMem
  let stepC (u : Data (multiRegs r D)) : Data (multiRegs r D) :=
    if hr : MultiRel r D base S w₁ w₂ (dec u) u then
      (compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hr).choose
    else u
  have tail_dec {u} (hu : u ∈ μb.support) (k : ℕ) (hk : S ≤ k) : (dec u).mem k = tailMem k :=
    (h₁.mem_eq_of_ge (dec u) (hmb ▸ (PMF.mem_support_map_iff ..).mpr ⟨u, hu, rfl⟩) k hk).trans
      (htail k hk)
  have hsc_sp {u} (hu : u ∈ μb.support) :
      ExecBounded w₂ (base + packedWords S w₁ w₂) (compileCondMulti r D cond) u (stepC u)
          (6 * D + 5) ∧
        MultiRel r D base S w₁ w₂ (dec u) (stepC u) ∧
        (stepC u).mem = u.mem ∧ MultiLoopSynced r D cond (dec u) (stepC u) := by
    have hsp := (compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond
      (hsb u hu).1).choose_spec
    have heq : stepC u = (compileCondMulti_execBounded (L := base + packedWords S w₁ w₂)
        (by omega) cond (hsb u hu).1).choose := dite_eq_left (hsb u hu).1
    exact ⟨heq ▸ hsp.1, heq ▸ hsp.2.1, heq ▸ hsp.2.2.1, heq ▸ ⟨hsp.2.2.2.1, hsp.2.2.2.2⟩⟩
  refine ⟨μb.map stepC, hμb.seq_const (μ₂ := fun u => PMF.pure (stepC u))
      (T₂ := fun _ => (6 * D + 5 : ℕ))
      (fun u hu => ExecCodeDistBounded.of_execBounded (hsc_sp hu).1) (fun _ _ => le_rfl),
    fun u hu => ?_, ?_⟩
  · supp_cases hu with ⟨v, hv, rfl⟩
    obtain ⟨-, hr', hm', hs'⟩ := hsc_sp hv
    have hdeq : decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem (stepC v) = dec v :=
      decodeMulti_eq hr' (tail_dec hv)
    exact ⟨hdeq.symm ▸ hr', hdeq.symm ▸ hs',
      fun j hj => (congrFun hm' j).trans ((hsb v hv).2 j hj)⟩
  · rw [PMF.map_comp, ← hmb]
    exact Cslib.Probability.PMF.map_congr_on_support _ _ _ fun u hu =>
      decodeMulti_eq (hsc_sp hu).2.1 (tail_dec hu)

private theorem multiDist_loopIter {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    (hw₂ : 2 ≤ w₂) (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r)
    {tailMem : ℕ → ℕ} {x : Data r} {μ₁ : PMF (Data r)} {μ₂ : Data r → PMF (Data r)}
    {T₁ : ℝ≥0∞} {T₂ : Data r → ℝ≥0∞}
    (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    (hc : if isU then ¬cond.Holds x else cond.Holds x)
    (h₁ : ExecCodeDistBounded w₁ S body x μ₁ T₁)
    (tgt : Data (multiRegs r (3 * oversampleCap C a)))
    (hsy : MultiLoopSynced r (3 * oversampleCap C a) cond x tgt)
    (ihb : ∃ μb, ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) body) tgt μb
        ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₁) ∧
      (∀ z ∈ μb.support, MultiRel r (3 * oversampleCap C a) base S w₁ w₂
        (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem z) z ∧
        ∀ j < base, z.mem j = tgt.mem j) ∧
      μb.map (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem) = μ₁)
    (ihl : ∀ y ∈ μ₁.support, (∀ k, S ≤ k → y.mem k = tailMem k) →
      ∀ u, MultiRel r (3 * oversampleCap C a) base S w₁ w₂ y u →
      MultiLoopSynced r (3 * oversampleCap C a) cond y u →
      ∃ μ₂', ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
          (multiLoopCode C a isU cond body) u μ₂'
          ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₂ y -
            (6 * (3 * oversampleCap C a) + 5 : ℕ)) ∧
        (∀ z ∈ μ₂'.support, MultiRel r (3 * oversampleCap C a) base S w₁ w₂
          (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem z) z ∧
          ∀ j < base, z.mem j = u.mem j) ∧
        μ₂'.map (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem) = μ₂ y) :
    let D := 3 * oversampleCap C a
    let F := randMultiStepFactor C a maxBits
    let dec := decodeMultiData r D base S w₁ w₂ tailMem
    ∃ μ, ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
        (multiLoopCode C a isU cond body) tgt μ
        ((F : ℝ≥0∞) * (T₁ + 2 + ∑' y, μ₁ y * T₂ y) - (6 * D + 5 : ℕ)) ∧
      (∀ z ∈ μ.support, MultiRel r D base S w₁ w₂ (dec z) z ∧ ∀ j < base, z.mem j = tgt.mem j) ∧
      μ.map dec = μ₁.bind μ₂ := by
  classical
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  set dec := decodeMultiData r D base S w₁ w₂ tailMem
  obtain ⟨μb, hμb, hsb, hmb⟩ := ihb
  obtain ⟨μbc, hμbc, hbc_sup, hbc_map⟩ := multiDist_bodyCond hw₂ cond h₁ htail hμb hsb hmb
  let P (u : Data (multiRegs r D)) : Prop :=
    dec u ∈ μ₁.support ∧ MultiRel r D base S w₁ w₂ (dec u) u ∧
      MultiLoopSynced r D cond (dec u) u
  have htail_y {y} (hy : y ∈ μ₁.support) (k : ℕ) (hk : S ≤ k) : y.mem k = tailMem k :=
    (h₁.mem_eq_of_ge y hy k hk).trans (htail k hk)
  let pick (u : Data (multiRegs r D)) : PMF (Data (multiRegs r D)) :=
    if hu : P u then (ihl (dec u) hu.1 (htail_y hu.1) u hu.2.1 hu.2.2).choose else PMF.pure u
  have hp_sp {u} (hu : u ∈ μbc.support) :
      ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂) (multiLoopCode C a isU cond body) u
          (pick u) ((F : ℝ≥0∞) * T₂ (dec u) - sC) ∧
        (∀ z ∈ (pick u).support, MultiRel r D base S w₁ w₂ (dec z) z ∧
          ∀ j < base, z.mem j = tgt.mem j) ∧
        (pick u).map dec = μ₂ (dec u) := by
    obtain ⟨hr', hs', hm'⟩ := hbc_sup u hu
    have hpu : P u := ⟨hbc_map ▸ (PMF.mem_support_map_iff ..).mpr ⟨u, hu, rfl⟩, hr', hs'⟩
    have hsp := (ihl (dec u) hpu.1 (htail_y hpu.1) u hpu.2.1 hpu.2.2).choose_spec
    have heq : pick u = (ihl (dec u) hpu.1 (htail_y hpu.1) u hpu.2.1 hpu.2.2).choose :=
      dite_eq_left hpu
    exact ⟨heq ▸ hsp.1, fun z hz =>
      ⟨(hsp.2.1 z (heq ▸ hz)).1, fun j hj => (hsp.2.1 z (heq ▸ hz)).2 j hj |>.trans (hm' j hj)⟩,
      heq ▸ hsp.2.2⟩
  have hcost : ((F : ℝ≥0∞) * T₁ + sC) + 2 + ∑' u, μbc u * ((F : ℝ≥0∞) * T₂ (dec u) - sC) ≤
      (F : ℝ≥0∞) * (T₁ + 2 + ∑' y, μ₁ y * T₂ y) - sC := by
    refine ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top sC) ?_
    have hfg := randMultiStepFactor_ge_cond C a maxBits
    have hsum : (∑' u, μbc u * ((F : ℝ≥0∞) * T₂ (dec u) - sC)) ≤
        (F : ℝ≥0∞) * ∑' y, μ₁ y * T₂ y := by
      rw [← hbc_map, Cslib.Probability.PMF.tsum_map_mul, ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun u => (mul_le_mul_right tsub_le_self _).trans_eq (mul_left_comm _ _ _)
    rw [mul_add (F : ℝ≥0∞), mul_add (F : ℝ≥0∞)]
    calc ((F : ℝ≥0∞) * T₁ + sC) + 2 + (∑' u, μbc u * ((F : ℝ≥0∞) * T₂ (dec u) - sC)) + sC
        ≤ (F : ℝ≥0∞) * T₁ + ((sC : ℝ≥0∞) + 2 + sC) + (F : ℝ≥0∞) * ∑' y, μ₁ y * T₂ y := by
          rw [add_right_comm _ _ (sC : ℝ≥0∞), add_assoc ((F : ℝ≥0∞) * T₁),
            add_assoc ((F : ℝ≥0∞) * T₁)]
          exact add_le_add le_rfl hsum
      _ ≤ (F : ℝ≥0∞) * T₁ + (F : ℝ≥0∞) * 2 + (F : ℝ≥0∞) * ∑' y, μ₁ y * T₂ y :=
          add_le_add (add_le_add le_rfl (by exact_mod_cast (by omega : sC + 2 + sC ≤ F * 2))) le_rfl
  refine ⟨μbc.bind pick, ?_, fun z hz => by
      supp_cases hz with ⟨u, hu, hzu⟩
      exact (hp_sp hu).2.1 z hzu, by
      rw [PMF.map_bind,
        Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun u hu => (hp_sp hu).2.2, ← hbc_map]
      exact (PMF.bind_map ..).symm⟩
  cases isU with
  | false =>
    exact (ExecCodeDistBounded.loop_iter
      (by
        change tgt.regs _ = _
        exact (hsy.2.mpr hc).trans hsy.1.symm)
      hμbc (fun u hu => (hp_sp hu).1)).mono hcost
  | true =>
    exact (ExecCodeDistBounded.loopUntil_iter
      (by
        change tgt.regs _ ≠ _
        exact fun he => mt hsy.2.mp hc (he.trans hsy.1))
      hμbc (fun u hu => (hp_sp hu).1)).mono hcost

private theorem multiDist_loopGeometric {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    (hw₂ : 2 ≤ w₂) (cond : Cond r) (body : Code (wordBasis isExact) r)
    {tailMem : ℕ → ℕ} {I Q : Data r → Prop} {μ_body : Data r → PMF (Data r)}
    {T_body : Data r → ℝ≥0∞} {B_body p_exit : ℝ≥0∞} {x : Data r}
    (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    (hb : ∀ z, I z → cond.Holds z → ExecCodeDistBounded w₁ S body z (μ_body z) (T_body z))
    (hB : ∀ z, I z → cond.Holds z → T_body z ≤ B_body)
    (hinv : ∀ z, I z → cond.Holds z →
      ∀ y ∈ (μ_body z).support, Probability.PMF.LoopStateInv cond.Holds I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z → p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y})
    (hx : Probability.PMF.LoopStateInv cond.Holds I Q x)
    (ihb : ∀ z, I z → cond.Holds z → (∀ k, S ≤ k → z.mem k = tailMem k) →
      ∀ u, MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z u →
        ∃ μ', ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
            (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) body) u μ'
            ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T_body z) ∧
          (∀ v ∈ μ'.support, MultiRel r (3 * oversampleCap C a) base S w₁ w₂
            (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem v) v ∧
            ∀ j < base, v.mem j = u.mem j) ∧
          μ'.map (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem) = μ_body z)
    (tgt : Data (multiRegs r (3 * oversampleCap C a)))
    (hr : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x tgt)
    (hsy : MultiLoopSynced r (3 * oversampleCap C a) cond x tgt) :
    let D := 3 * oversampleCap C a
    let F := randMultiStepFactor C a maxBits
    let dec := decodeMultiData r D base S w₁ w₂ tailMem
    ∃ μ, ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
        (multiLoopCode C a false cond body) tgt μ
        ((F : ℝ≥0∞) * ((B_body + 2) / p_exit + 2) - (6 * D + 5 : ℕ)) ∧
      (∀ z ∈ μ.support, MultiRel r D base S w₁ w₂ (dec z) z ∧ ∀ j < base, z.mem j = tgt.mem j) ∧
      μ.map dec = Probability.PMF.loopExit cond.Holds μ_body x := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  set L := base + packedWords S w₁ w₂
  set dec := decodeMultiData r D base S w₁ w₂ tailMem
  let guard : Cond (multiRegs r D) := .eq (multiCondReg r D) (multiOneReg r D)
  let Ok (u : Data (multiRegs r D)) : Prop :=
    MultiRel r D base S w₁ w₂ (dec u) u ∧ MultiLoopSynced r D cond (dec u) u ∧
      ∀ j < base, u.mem j = tgt.mem j
  have hdec_tgt : dec tgt = x := decodeMulti_eq hr htail
  obtain ⟨μ, hμ, hsup, hmap⟩ := ExecCodeDist.loop_geometric_of_proj
    (leaf' := ExecRandBounded w₂ L) (cond := cond) (cond' := guard)
    (body' := .seq (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) body)
      (compileCondMulti r D cond)) dec Ok
    (fun hu => ⟨fun he => hu.2.1.2.mp (he.trans hu.2.1.1),
      fun hc => (hu.2.1.2.mpr hc).trans hu.2.1.1.symm⟩)
    (T_body' := fun z => (F : ℝ≥0∞) * T_body z + sC) (B_body' := (F : ℝ≥0∞) * B_body + sC)
    hp_pos hp_top
    (fun u hu hIu hcu => by
      have htu : ∀ k, S ≤ k → (dec u).mem k = tailMem k := fun k hk => by
        simp [dec, decodeMultiData, Nat.not_lt.mpr hk]
      obtain ⟨μb, hμb, hsb, hmb⟩ := ihb (dec u) hIu hcu htu u hu.1
      obtain ⟨μbc, hμbc, hsp, hm⟩ :=
        multiDist_bodyCond hw₂ cond (hb (dec u) hIu hcu) htu hμb hsb hmb
      exact ⟨μbc, hμbc, fun v hv =>
        ⟨(hsp v hv).1, (hsp v hv).2.1, fun j hj => (hsp v hv).2.2 j hj |>.trans (hu.2.2 j hj)⟩,
        hm⟩)
    (fun z hIz hcz => add_le_add (mul_le_mul_right (hB z hIz hcz) _) le_rfl) hinv hp_exit
    ⟨hdec_tgt.symm ▸ hr, hdec_tgt.symm ▸ hsy, fun _ _ => rfl⟩ (hdec_tgt.symm ▸ hx)
  refine ⟨μ, hμ.mono ?_, fun z hz => ⟨(hsup z hz).1, (hsup z hz).2.2⟩, by rwa [hdec_tgt] at hmap⟩
  refine ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top sC) ?_
  have hF2 : (sC : ℝ≥0∞) + 2 ≤ (F : ℝ≥0∞) * 2 := by
    have := randMultiStepFactor_ge_cond C a maxBits
    exact_mod_cast (by omega : sC + 2 ≤ F * 2)
  rw [mul_add (F : ℝ≥0∞), ← mul_div_assoc (F : ℝ≥0∞), mul_add (F : ℝ≥0∞)]
  calc ((F : ℝ≥0∞) * B_body + sC + 2) / p_exit + 2 + sC
      = ((F : ℝ≥0∞) * B_body + (sC + 2)) / p_exit + (sC + 2) := by ac_rfl
    _ ≤ ((F : ℝ≥0∞) * B_body + F * 2) / p_exit + F * 2 :=
        add_le_add (ENNReal.div_le_div_right (add_le_add le_rfl hF2) _) hF2

private theorem multiDist_seq {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    {tailMem : ℕ → ℕ} {c₁ c₂ : Code (wordBasis isExact) r} {x : Data r}
    {μ₁ : PMF (Data r)} {μ₂ : Data r → PMF (Data r)} {T₁ : ℝ≥0∞} {T₂ : Data r → ℝ≥0∞}
    (h₁ : ExecCodeDistBounded w₁ S c₁ x μ₁ T₁) (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    (tgt : Data (multiRegs r (3 * oversampleCap C a)))
    {μ₁' : PMF (Data (multiRegs r (3 * oversampleCap C a)))}
    (hμ₁ : ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
      (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c₁) tgt μ₁'
      ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₁))
    (hs₁ : ∀ z ∈ μ₁'.support, MultiRel r (3 * oversampleCap C a) base S w₁ w₂
      (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem z) z ∧
      ∀ j < base, z.mem j = tgt.mem j)
    (hm₁ : μ₁'.map (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem) = μ₁)
    (ih₂ : ∀ y ∈ μ₁.support, (∀ k, S ≤ k → y.mem k = tailMem k) →
      ∀ u, MultiRel r (3 * oversampleCap C a) base S w₁ w₂ y u →
      ∃ μ₂', ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c₂) u μ₂'
        ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₂ y) ∧
        (∀ z ∈ μ₂'.support, MultiRel r (3 * oversampleCap C a) base S w₁ w₂
          (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem z) z ∧
          ∀ j < base, z.mem j = u.mem j) ∧
        μ₂'.map (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem) = μ₂ y) :
    let D := 3 * oversampleCap C a
    let dec := decodeMultiData r D base S w₁ w₂ tailMem
    ∃ μ, ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) (.seq c₁ c₂))
        tgt μ ((randMultiStepFactor C a maxBits : ℝ≥0∞) * (T₁ + ∑' y, μ₁ y * T₂ y)) ∧
      (∀ z ∈ μ.support, MultiRel r D base S w₁ w₂ (dec z) z ∧ ∀ j < base, z.mem j = tgt.mem j) ∧
      μ.map dec = μ₁.bind μ₂ := by
  classical
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set dec := decodeMultiData r D base S w₁ w₂ tailMem
  let P (u : Data (multiRegs r D)) : Prop :=
    dec u ∈ μ₁.support ∧ MultiRel r D base S w₁ w₂ (dec u) u
  have htail_y {y} (hy : y ∈ μ₁.support) (k : ℕ) (hk : S ≤ k) : y.mem k = tailMem k :=
    (h₁.mem_eq_of_ge y hy k hk).trans (htail k hk)
  let pick (u : Data (multiRegs r D)) : PMF (Data (multiRegs r D)) :=
    if hu : P u then (ih₂ (dec u) hu.1 (htail_y hu.1) u hu.2).choose else PMF.pure u
  have hsp {u} (hu : u ∈ μ₁'.support) :
      ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c₂) u (pick u)
        ((F : ℝ≥0∞) * T₂ (dec u)) ∧
      (∀ z ∈ (pick u).support, MultiRel r D base S w₁ w₂ (dec z) z ∧
        ∀ j < base, z.mem j = u.mem j) ∧
      (pick u).map dec = μ₂ (dec u) := by
    have hpu : P u := ⟨hm₁ ▸ (PMF.mem_support_map_iff ..).mpr ⟨u, hu, rfl⟩, (hs₁ u hu).1⟩
    simpa only [pick, hpu, ↓reduceDIte] using
      (ih₂ (dec u) hpu.1 (htail_y hpu.1) u hpu.2).choose_spec
  refine ⟨μ₁'.bind pick, ?_, fun z hz => by
      supp_cases hz with ⟨u, hu, hzu⟩
      exact ⟨((hsp hu).2.1 z hzu).1,
        fun j hj => ((hsp hu).2.1 z hzu).2 j hj |>.trans ((hs₁ u hu).2 j hj)⟩, by
      rw [PMF.map_bind, Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun u hu => (hsp hu).2.2,
        ← hm₁]
      exact (PMF.bind_map ..).symm⟩
  rw [compileCodeMultiWithRand_seq]
  refine (hμ₁.seq fun u hu => (hsp hu).1).mono (le_of_eq ?_)
  rw [mul_add (F : ℝ≥0∞), ← hm₁, Cslib.Probability.PMF.tsum_map_mul, ← ENNReal.tsum_mul_left]
  exact congrArg _ (tsum_congr fun _ => by ac_rfl)

private theorem multiDist_loopExit {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r) {tailMem : ℕ → ℕ}
    {x : Data r} (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    (hc : if isU then cond.Holds x else ¬cond.Holds x)
    (tgt : Data (multiRegs r (3 * oversampleCap C a)))
    (hr : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x tgt)
    (hsy : MultiLoopSynced r (3 * oversampleCap C a) cond x tgt) :
    let D := 3 * oversampleCap C a
    let F := randMultiStepFactor C a maxBits
    let dec := decodeMultiData r D base S w₁ w₂ tailMem
    let k : ℝ≥0∞ := if isU then 1 else 2
    ∃ μ, ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
        (multiLoopCode C a isU cond body) tgt μ ((F : ℝ≥0∞) * k - (6 * D + 5 : ℕ)) ∧
      (∀ z ∈ μ.support, MultiRel r D base S w₁ w₂ (dec z) z ∧ ∀ j < base, z.mem j = tgt.mem j) ∧
      μ.map dec = PMF.pure x := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hFcond : sC + 2 ≤ F := randMultiStepFactor_ge_cond C a maxBits
  refine ⟨PMF.pure tgt, ?_, fun z hz => by
      supp_cases hz
      exact ⟨by rwa [decodeMulti_eq hr htail], fun _ _ => rfl⟩,
    by simp [decodeMulti_eq hr htail]⟩
  cases isU with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    exact (ExecCodeDistBounded.loop_exit fun he => by
        change tgt.regs _ = tgt.regs _ at he
        exact mt hsy.2.mp hc (he.trans hsy.1)).mono
      (ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top sC) (by
        exact_mod_cast (show 2 + sC ≤ F * 2 by omega)))
  | true =>
    simp only [↓reduceIte] at hc ⊢
    exact (ExecCodeDistBounded.loopUntil_exit (by
        change tgt.regs _ = tgt.regs _
        exact (hsy.2.mpr hc).trans hsy.1.symm)).mono
      (ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top sC) (by
        rw [mul_one]
        exact_mod_cast (show 1 + sC ≤ F by omega)))

private theorem multiDist_sim_core {isExact : Bool} {r C a base S w₁ w₂ maxBits : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {tailMem : ℕ → ℕ} {c : Code (wordBasis isExact) r} (hbits : maxConstBits c ≤ maxBits)
    {src : Data r} {μ_src : PMF (Data r)} {T_src : ℝ≥0∞}
    (htail : ∀ k, S ≤ k → src.mem k = tailMem k)
    (h : ExecCodeDistBounded w₁ S c src μ_src T_src) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let F := randMultiStepFactor C a maxBits
    let dec := decodeMultiData r D base S w₁ w₂ tailMem
    let ok (baseMem : ℕ → ℕ) (u : Data (multiRegs r D)) : Prop :=
      MultiRel r D base S w₁ w₂ (dec u) u ∧ ∀ j < base, u.mem j = baseMem j
    (∀ tgt, MultiRel r D base S w₁ w₂ src tgt →
      ∃ μ, ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
          (compileCodeMultiWithRand isExact cap (multiRandCode C a) c) tgt μ ((F : ℝ≥0∞) * T_src) ∧
        (∀ z ∈ μ.support, ok tgt.mem z) ∧ μ.map dec = μ_src) ∧
    (∀ isU cond body, c = (if isU then .loopUntil cond body else .loop cond body) →
      ∀ tgt, MultiRel r D base S w₁ w₂ src tgt → MultiLoopSynced r D cond src tgt →
        ∃ μ, ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
            (multiLoopCode C a isU cond body) tgt μ ((F : ℝ≥0∞) * T_src - (6 * D + 5 : ℕ)) ∧
          (∀ z ∈ μ.support, ok tgt.mem z) ∧ μ.map dec = μ_src) := by
  let cap := oversampleCap C a
  let D := 3 * cap
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  set dec := decodeMultiData r D base S w₁ w₂ tailMem
  have hFcond : sC + 2 ≤ F := randMultiStepFactor_ge_cond C a maxBits
  have hFop : multiStepFactor cap maxBits ≤ F := le_max_left _ _
  have hFrand : multiRandExpectedSteps C a ≤ F := le_max_right _ _
  let P : Code (wordBasis isExact) r → Data r → PMF (Data r) → ℝ≥0∞ → Prop :=
    fun c src μ_src T_src =>
      maxConstBits c ≤ maxBits → (∀ k, S ≤ k → src.mem k = tailMem k) →
        (∀ tgt, MultiRel r D base S w₁ w₂ src tgt →
          ∃ μ, ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
              (compileCodeMultiWithRand isExact cap (multiRandCode C a) c) tgt μ
              ((F : ℝ≥0∞) * T_src) ∧
            (∀ z ∈ μ.support, MultiRel r D base S w₁ w₂ (dec z) z ∧
              ∀ j < base, z.mem j = tgt.mem j) ∧ μ.map dec = μ_src) ∧
        (∀ isU cond body, c = (if isU then .loopUntil cond body else .loop cond body) →
          ∀ tgt, MultiRel r D base S w₁ w₂ src tgt → MultiLoopSynced r D cond src tgt →
            ∃ μ, ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
                (multiLoopCode C a isU cond body) tgt μ ((F : ℝ≥0∞) * T_src - (6 * D + 5 : ℕ)) ∧
              (∀ z ∈ μ.support, MultiRel r D base S w₁ w₂ (dec z) z ∧
                ∀ j < base, z.mem j = tgt.mem j) ∧ μ.map dec = μ_src)
  suffices P c src μ_src T_src from this hbits htail
  refine execCodeDistBounded_elim (P := P) (h := h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro c x μ μ' T T' ih hμ hT hbits htail
    subst hμ
    obtain ⟨ih1, ih2⟩ := ih hbits htail
    exact ⟨fun tgt hr =>
        let ⟨ν, hν, hs, hm⟩ := ih1 tgt hr
        ⟨ν, hν.mono (mul_le_mul_right hT _), hs, hm⟩,
      fun isU cond body hc tgt hr hsy =>
        let ⟨ν, hν, hs, hm⟩ := ih2 isU cond body hc tgt hr hsy
        ⟨ν, hν.mono (tsub_le_tsub_right (mul_le_mul_right hT _) _), hs, hm⟩⟩
  · intro x _ htail
    refine ⟨fun tgt hr => ⟨PMF.pure tgt, by
        rw [compileCodeMultiWithRand_skip]
        exact (ExecCodeDistBounded.of_execBounded ⟨0, le_rfl, .skip⟩).mono (by simp),
      fun z hz => by
        supp_cases hz
        exact ⟨by simpa [dec, decodeMulti_eq hr htail] using hr, fun _ _ => rfl⟩,
      by simp [dec, decodeMulti_eq hr htail]⟩, fun u _ _ hc => by cases u <;> cases hc⟩
  · intro o x y hb ho hbits htail
    refine ⟨fun tgt hr => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    obtain ⟨yt, hyt, hry, hmy⟩ := compileOpMulti_execBounded hw₂ (cap_mul_le hC) hfit hbits hr hb ho
    have hst : ∀ k, S ≤ k → y.mem k = tailMem k := fun k hk =>
      ((ExecCodeDistBounded.of_execRandBounded (.op hb ho)).mem_eq_of_ge y (by simp) k hk).trans
        (htail k hk)
    exact ⟨PMF.pure yt, by
        rw [compileCodeMultiWithRand_op]
        exact (ExecCodeDistBounded.of_execBounded hyt).mono
          (by simpa only [mul_one] using Nat.cast_le.mpr hFop),
      fun z hz => by
        supp_cases hz
        exact ⟨by simpa [dec, D, cap, decodeMulti_eq hry hst] using hry, hmy⟩,
      by simp [dec, D, cap, decodeMulti_eq hry hst]⟩
  · intro d s x _ _ htail
    refine ⟨fun tgt hr => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    obtain ⟨μ, hμ, hsup, hmap⟩ := multiRandCode_execCodeDistBounded
      (L := base + packedWords S w₁ w₂) hw₂ hC d s hr
    refine ⟨μ, by
        rw [compileCodeMultiWithRand_rand]
        exact hμ.mono (by simpa only [mul_one] using Nat.cast_le.mpr hFrand),
      fun z hz => by
        obtain ⟨hzm, k, hrelk⟩ := hsup z hz
        exact ⟨by
          change MultiRel r (3 * oversampleCap C a) base S w₁ w₂
            (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ tailMem z) z
          rwa [decodeMulti_eq hrelk htail], fun j _ => congrFun hzm j⟩, ?_⟩
    rw [Cslib.Probability.PMF.map_congr_on_support _ _
        (decodeMultiData r D base S w₁ w₂ x.mem) fun z hz => by
      obtain ⟨-, k, hrelk⟩ := hsup z hz
      exact (decodeMulti_eq hrelk htail).trans (decodeMulti_eq hrelk fun _ _ => rfl).symm, hmap]
  · intro c₁ c₂ x μ₁ μ₂ T₁ T₂ h₁ ih₁ ih₂ hbits htail
    refine ⟨fun tgt hr => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    obtain ⟨μ₁', hμ₁', hs₁, hm₁⟩ := (ih₁ (le_trans (le_max_left _ _) hbits) htail).1 tgt hr
    exact multiDist_seq h₁ htail tgt hμ₁' hs₁ hm₁ fun y hy hty =>
      (ih₂ y hy (le_trans (le_max_right _ _) hbits) hty).1
  · intro cond pos neg x μ T hc ih hbits htail
    exact ⟨fun tgt hr => multiDist_branch hw₂ true cond pos neg hc tgt hr
        (ih (le_trans (le_max_left _ _) hbits) htail).1,
      fun u _ _ heq => by cases u <;> cases heq⟩
  · intro cond pos neg x μ T hc ih hbits htail
    exact ⟨fun tgt hr => multiDist_branch hw₂ false cond pos neg hc tgt hr
        (ih (le_trans (le_max_right _ _) hbits) htail).1,
      fun u _ _ heq => by cases u <;> cases heq⟩
  · intro cond body x hc _ htail
    have hin := multiDist_loopExit (maxBits := maxBits) (C := C) (a := a) (base := base)
      (S := S) (w₁ := w₁) (w₂ := w₂) false cond body htail hc
    exact ⟨multiDist_loopPre hw₂ false cond body (by exact_mod_cast (show sC ≤ F * 2 by omega)) hin,
      fun u _ _ heq => by
        cases u <;> cases heq
        exact hin⟩
  · intro cond body x hc _ htail
    have hin := multiDist_loopExit (maxBits := maxBits) (C := C) (a := a) (base := base)
      (S := S) (w₁ := w₁) (w₂ := w₂) true cond body htail hc
    exact ⟨multiDist_loopPre hw₂ true cond body (by
        rw [mul_one]
        exact_mod_cast (show sC ≤ F by omega)) hin,
      fun u _ _ heq => by
        cases u <;> cases heq
        exact hin⟩
  · intro cond body x μb μl Tb Tl hc hb ihb ihl hbits htail
    have hge : (sC : ℝ≥0∞) ≤ (F : ℝ≥0∞) * (Tb + 2 + ∑' y, μb y * Tl y) := by
      rw [mul_add, mul_add]
      exact (show (sC : ℝ≥0∞) ≤ (F : ℝ≥0∞) * 2 by exact_mod_cast (by omega)).trans
        (le_add_self.trans le_self_add)
    have hin tgt hr hsy := multiDist_loopIter hw₂ false cond body htail hc hb tgt hsy
      ((ihb hbits htail).1 tgt hr) fun y hy hty => (ihl y hy hbits hty).2 false cond body rfl
    exact ⟨multiDist_loopPre hw₂ false cond body hge hin, fun u _ _ heq => by
      cases u <;> cases heq
      exact hin⟩
  · intro cond body x μb μl Tb Tl hc hb ihb ihl hbits htail
    have hge : (sC : ℝ≥0∞) ≤ (F : ℝ≥0∞) * (Tb + 2 + ∑' y, μb y * Tl y) := by
      rw [mul_add, mul_add]
      exact (show (sC : ℝ≥0∞) ≤ (F : ℝ≥0∞) * 2 by exact_mod_cast (by omega)).trans
        (le_add_self.trans le_self_add)
    have hin tgt hr hsy := multiDist_loopIter hw₂ true cond body htail hc hb tgt hsy
      ((ihb hbits htail).1 tgt hr) fun y hy hty => (ihl y hy hbits hty).2 true cond body rfl
    exact ⟨multiDist_loopPre hw₂ true cond body hge hin, fun u _ _ heq => by
      cases u <;> cases heq
      exact hin⟩
  · intro cond body I Q μ_body T_body B_body p_exit x hp_pos hp_top hb ihb hB hinv hp_exit hx
      hbits htail
    have hge : (sC : ℝ≥0∞) ≤ (F : ℝ≥0∞) * ((B_body + 2) / p_exit + 2) := by
      rw [mul_add]
      exact (show (sC : ℝ≥0∞) ≤ (F : ℝ≥0∞) * 2 by exact_mod_cast (by omega)).trans le_add_self
    have hin tgt hr hsy := multiDist_loopGeometric hw₂ cond body hp_pos hp_top htail hb hB hinv
      hp_exit hx (fun z hIz hcz htz => (ihb z hIz hcz hbits htz).1) tgt hr hsy
    exact ⟨multiDist_loopPre hw₂ false cond body hge hin, fun u _ _ heq => by
      cases u <;> cases heq
      exact hin⟩

private theorem compileCodeRand_execCodeDistBounded_core {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {μ_src : PMF (Data r)} {T_src : ℝ≥0∞} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecCodeDistBounded w₁ S c src μ_src T_src) :
    let D := 3 * oversampleCap C a
    let L := base + packedWords S w₁ w₂
    let T_tgt : ℝ≥0∞ := if w₁ ≤ w₂ then
        singleStepFactor * T_src + randBidirOverhead r C a
      else randMultiStepFactor C a (maxConstBits c) * T_src + 2
    ∃ μ, ExecCodeDistBounded w₂ L (compileCodeRand isExact C a c) tgt μ T_tgt ∧
      (∀ z ∈ μ.support, z.Bounded w₂ ∧
        (∀ addr < base, z.mem addr = tgt.mem addr) ∧
        (∀ addr, L ≤ addr → z.mem addr = tgt.mem addr) ∧
        MultiRel r D base S w₁ w₂
          (decodeMultiData r D base S w₁ w₂ src.mem (z.comap (Fin.castAdd r)))
          (z.comap (Fin.castAdd r))) ∧
      μ.map (fun z => decodeMultiData r D base S w₁ w₂ src.mem (z.comap (Fin.castAdd r))) =
        μ_src := by
  set D := 3 * oversampleCap C a
  set L := base + packedWords S w₁ w₂
  by_cases hle : w₁ ≤ w₂
  · simp only [hle, ↓reduceIte]
    exact single_bidir_execCodeDistBounded hw₂ hle hC hfit htb hrel h
  · simp only [hle, ↓reduceIte]
    set wSlot := Fin.castAdd r (multiScratch r D ⟨0, Nat.succ_pos _⟩)
    set t₁ := tgt.set wSlot w₂
    have hinj := Fin.castAdd_injective (multiRegs r D) r
    obtain ⟨h1e, ht₁b, hrel₁, hwSlot, hw₁eq, -⟩ := bidir_exactWidth_step (L := L) htb hrel
    obtain ⟨μm, hμm, hsm, hmm⟩ :=
      (multiDist_sim_core hw₂ hC hfit le_rfl (fun _ _ => rfl) h).1 (t₁.comap (Fin.castAdd r)) hrel₁
    have h1 : ExecCodeDistBounded (B := .exact) w₂ L (.op (.exactWidth wSlot)) tgt
        (PMF.pure t₁) 1 := by
      simpa only [Nat.cast_one] using ExecCodeDistBounded.of_execBoundedExact h1e
    have hlt : t₁.regs wSlot < t₁.regs (Fin.castAdd r (multiWidthReg r D)) := by
      rw [hwSlot, hw₁eq]
      omega
    have hcd : ExecCodeDistBounded w₂ L (compileCodeRand isExact C a c) tgt
        (μm.map fun u => u.extend (Fin.castAdd r) t₁)
        (randMultiStepFactor C a (maxConstBits c) * T_src + 2) := by
      rw [compileCodeRand_def, compileCodeWithRand_def]
      refine (h1.seq_pure (.branch_pos
        (cond := Cond.lt wSlot (Fin.castAdd r (multiWidthReg r D))) hlt
        (hμm.rename hinj))).mono (le_of_eq ?_)
      rw [← one_add_one_eq_two]
      ac_rfl
    refine ⟨_, hcd, fun z hz => ?_, ?_⟩
    · have hhi := hcd.mem_eq_of_ge z hz
      supp_cases hz with ⟨u, hu, rfl⟩
      obtain ⟨hur, hum⟩ := hsm u hu
      exact ⟨Data.Bounded.extend hinj hur.tgt_bounded ht₁b, hum, hhi, by
        simpa only [Data.comap_extend hinj] using hur⟩
    · rw [← hmm, PMF.map_comp]
      exact Cslib.Probability.PMF.map_congr_on_support _ _ _ fun u _ => by
        dsimp only [Function.comp_apply]
        rw [Data.comap_extend hinj]

/-- Full-`Code` (including `Code.loopUntil` and unbounded `ExecCodeDistBounded.loop_geometric`)
zero-bias distributional lifting into `ExecRCodeDist` on
`RCode.ofCode (compileCodeRand isExact C a c)` at constant packed frontier
`base + packedWords S w₁ w₂` (requiring only `base + packedWords S w₁ w₂ ≤ 2 ^ w₂`). -/
theorem compileCodeRand_execRCodeDist {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {μ_src : PMF (Data r)} {T_src : ℝ≥0∞} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecCodeDistBounded w₁ S c src μ_src T_src) :
    let D := 3 * oversampleCap C a
    let L := base + packedWords S w₁ w₂
    let T_tgt : ℝ≥0∞ := if w₁ ≤ w₂ then
        singleStepFactor * T_src + randBidirOverhead r C a
      else randMultiStepFactor C a (maxConstBits c) * T_src + 2
    ∃ μ, ExecRCodeDist w₂ (RCode.ofCode (compileCodeRand isExact C a c))
        ⟨tgt.regs, tgt.mem, L⟩ μ T_tgt L ∧
      (∀ z ∈ μ.support, z.frontier = L ∧ z.toData.Bounded w₂ ∧
        (∀ addr < base, z.mem addr = tgt.mem addr) ∧
        MultiRel r D base S w₁ w₂
          (decodeMultiData r D base S w₁ w₂ src.mem (z.toData.comap (Fin.castAdd r)))
          (z.toData.comap (Fin.castAdd r))) ∧
      μ.map (fun z => decodeMultiData r D base S w₁ w₂ src.mem (z.toData.comap (Fin.castAdd r))) =
        μ_src := by
  obtain ⟨μ, hcd, hs, hm⟩ := compileCodeRand_execCodeDistBounded_core hw₂ hC hfit htb hrel h
  refine ⟨μ.map fun y => ⟨y.regs, y.mem, base + packedWords S w₁ w₂⟩,
    ExecRCodeDist.of_execCodeDistBounded (x := ⟨tgt.regs, tgt.mem, base + packedWords S w₁ w₂⟩)
      le_rfl le_rfl hcd, fun z hz => ?_, by
      rw [PMF.map_comp]
      exact hm⟩
  supp_cases hz with ⟨y, hy, rfl⟩
  obtain ⟨hyb, hlo, -, hyr⟩ := hs y hy
  exact ⟨rfl, hyb, hlo, hyr⟩

/-- Tight frontier-bounded compositional `ExecCodeDistBounded` lifting for `compileCodeRand` at
address limit `L = base + packedWords S w₁ w₂`, preserving memory outside `[base, L)`.
Temporarily retains its legacy `ExecRandBounded` signature for fixed-memory data-structure wrapper
compatibility until `DataStructure/WordRAM/WordSizeRand.lean` migrates to `ExecCodeDistBounded`
(`#13297`). -/
theorem compileCodeRand_execCodeDistBounded {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} (_hlf : w₂ < w₁ → IsLoopUntilFree c) {src : Data r}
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
        (Prod.fst <$> m).eval :=
  compileCodeRand_execCodeDistBounded_core hw₂ hC hfit htb hrel (.of_execRandBounded h)

/-- Full-`Code` (including `Code.loopUntil` and unbounded `ExecCodeDistBounded.loop_geometric`)
compositional `ExecCodeDist` lifting for `compileCodeRand` across both growing (`w₁ ≤ w₂`) and
shrinking (`w₂ < w₁ ≤ C * w₂`) regimes. -/
theorem compileCodeRand_execCodeDist {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {μ_src : PMF (Data r)} {T_src : ℝ≥0∞} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecCodeDistBounded w₁ S c src μ_src T_src) :
    let D := 3 * oversampleCap C a
    let T_tgt : ℝ≥0∞ := if w₁ ≤ w₂ then
        singleStepFactor * T_src + randBidirOverhead r C a
      else randMultiStepFactor C a (maxConstBits c) * T_src + 2
    ∃ μ, ExecCodeDist w₂ (compileCodeRand isExact C a c) tgt μ T_tgt ∧
      (∀ z ∈ μ.support, z.Bounded w₂ ∧ (∀ addr < base, z.mem addr = tgt.mem addr) ∧
        MultiRel r D base S w₁ w₂
          (decodeMultiData r D base S w₁ w₂ src.mem (z.comap (Fin.castAdd r)))
          (z.comap (Fin.castAdd r))) ∧
      μ.map (fun z => decodeMultiData r D base S w₁ w₂ src.mem (z.comap (Fin.castAdd r))) =
        μ_src :=
  let ⟨μ, hcd, hs, hm⟩ := compileCodeRand_execCodeDistBounded_core hw₂ hC hfit htb hrel h
  ⟨μ, hcd.toExecCodeDist, fun z hz =>
    let ⟨h1, h2, _, h3⟩ := hs z hz
    ⟨h1, h2, h3⟩, hm⟩

end Cslib.WordRAM.WordSize
