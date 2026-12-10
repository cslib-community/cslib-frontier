/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.RegisterReduce
public import CslibFrontier.Computability.WordRAM.Resizable.Randomized
public import CslibFrontier.Computability.WordRAM.FourRussians.Expand
public import CslibFrontier.Computability.WordRAM.Resizable.Rename
import CslibFrontier.Foundations.Analysis.ENNRealTsum
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.SuppCases

/-!
# Constant-Factor Register-Count Reduction for the Resizable Word RAM

Compiles any structured Resizable Word RAM program `c : RCode B r` over any basis `B : Basis` of
maximum arity at most `2` simulating `exactAdditive` (`add` and exact non-underflowing `sub`) down
to `3` physical registers (`Fin 3`), reusing the unified split-point layout (`embMem`, `r0`, `r1`,
`rBase`, `dilation = 14`) from `Cslib.WordRAM.RegisterReduce` and the memory-insertion resize lemmas
(`memInsert_clear_top`, `demonicGrow_memInsert`, `RCode.IsShrinkFree`) from
`Cslib.WordRAM.FourRussians.Expand`.

Every virtual state `x : RData r` with `base ≤ x.frontier` is represented at hardware frontier
`x.frontier + slots` with virtual registers parked in `[base + off, base + off + r)`, caller prefix
`[0, base)` untouched, and active addresses `a ≥ base` shifted to `a + slots`. Single-word `.grow`
expands to `8` instructions and `.shrink` remains `1` instruction, preserving `dilation = 14` on
both static code size and execution (demonic worst-case and randomized expected) instruction counts.

Because `RDemonicExec` / `ExecRCodeDist` do not record a lower bound `base` on intermediate
frontiers, `RDemonicExecAbove w base L_peak` and `ExecRCodeDistAbove w base` strengthen only the
`.shrink` precondition from `1 ≤ x.frontier` to `base < x.frontier`. Two automatic zero-overhead
bridges recover them from plain `RDemonicExec` / `ExecRCodeDist`:
* `of_base_zero` (unconditional whenever `base = 0`), and
* `of_isShrinkFree` (unconditional for any `RCode.IsShrinkFree c` starting at `base ≤ x.frontier`).

## Main definitions

* `Cslib.WordRAM.Resizable.RegisterReduce.embRWith`, `embR`, `embRCond`, `decodeR`: split-point
  state embedding and left inverse shifting `frontier ↦ frontier + slots`.
* `Cslib.WordRAM.Resizable.RegisterReduce.compileGrow`, `compileRCode`: `r → 3` structured Resizable
  Word RAM compiler (reusing `compileOp`, `loadReg`, `storeReg`, `loadCond`, `clearScratch`).
* `Cslib.WordRAM.Resizable.RegisterReduce.RDemonicExecAbove`, `ExecRCodeDistAbove`: demonic and
  distributional execution certificates guaranteeing intermediate frontiers stay `≥ base`.

## Main results

* `Cslib.WordRAM.Resizable.RegisterReduce.execRCodeDist_rename`: injective register renaming for
  `ExecRCodeDist`.
* `Cslib.WordRAM.Resizable.RegisterReduce.compileRCode_size_le`,
  `compileRCode_not_readsWidth`: static size bound (`≤ dilation * c.size`) and `¬ReadsWidth`.
* `Cslib.WordRAM.Resizable.RegisterReduce.compileRCode_rDemonicExecAbove`,
  `compileRCode_rDemonicExec_base_zero`: deterministic demonic lifting shifting resting and peak
  frontiers by `+ slots` with step factor `dilation = 14`.
* `Cslib.WordRAM.Resizable.RegisterReduce.compileRCode_execRCodeDistAbove`,
  `compileRCode_execRCodeDist_base_zero`, `compileRCode_toExecRProgramDist_base_zero`:
  distributional lifting (including unbounded `loop_geometric`) and flat `RProgram` compilation.
-/

@[expose] public section

open scoped ENNReal

namespace Cslib.WordRAM.Resizable.RegisterReduce

open Cslib.WordRAM Cslib.WordRAM.Resizable Cslib.WordRAM.RegisterReduce
open Cslib.WordRAM.FourRussians

/-! ## §1. Split-point embedding on `RData` -/

/-- Resizable split-point embedding placing `v0`, `v1`, `base` in registers `0`, `1`, `2`, parking
virtual registers in `[base + off, base + off + r)`, shifting addresses `a ≥ base` by `slots`, and
raising `frontier` to `x.frontier + slots`. -/
def embRWith {r : ℕ} (base off slots door v0 v1 : ℕ) (x : RData r) : RData 3 where
  regs := (embWith base off slots door v0 v1 x.toData).regs
  mem := embMem base off slots door x.toData
  frontier := x.frontier + slots

/-- Canonical boundary embedding with scratch registers `r0 = r1 = 0`. -/
def embR {r : ℕ} (base off slots door : ℕ) (x : RData r) : RData 3 :=
  embRWith base off slots door 0 0 x

/-- Embedding holding the two operands of `t : Cond r` in scratch registers `r0` and `r1`. -/
def embRCond {r : ℕ} (base off slots door : ℕ) (t : Cond r) (x : RData r) : RData 3 :=
  embRWith base off slots door (x.regs (condRegs t).1) (x.regs (condRegs t).2) x

/-- Left inverse decoding a virtual `RData r` from the split-point layout (`frontier - slots`). -/
def decodeR {r : ℕ} (base off slots : ℕ) (z : RData 3) : RData r where
  regs := (decode (r := r) base off slots z.toData).regs
  mem := (decode (r := r) base off slots z.toData).mem
  frontier := z.frontier - slots

@[simp] theorem embRWith_toData {r : ℕ} (base off slots door v0 v1 : ℕ) (x : RData r) :
    (embRWith base off slots door v0 v1 x).toData = embWith base off slots door v0 v1 x.toData :=
  rfl

@[simp] theorem embR_toData {r : ℕ} (base off slots door : ℕ) (x : RData r) :
    (embR base off slots door x).toData = emb base off slots door x.toData := rfl

@[simp] theorem embRCond_toData {r : ℕ} (base off slots door : ℕ) (t : Cond r) (x : RData r) :
    (embRCond base off slots door t x).toData = embCond base off slots door t x.toData := rfl

@[simp] theorem embRWith_frontier {r : ℕ} (base off slots door v0 v1 : ℕ) (x : RData r) :
    (embRWith base off slots door v0 v1 x).frontier = x.frontier + slots := rfl

@[simp] theorem embR_frontier {r : ℕ} (base off slots door : ℕ) (x : RData r) :
    (embR base off slots door x).frontier = x.frontier + slots := rfl

@[simp] theorem embRCond_frontier {r : ℕ} (base off slots door : ℕ) (t : Cond r) (x : RData r) :
    (embRCond base off slots door t x).frontier = x.frontier + slots := rfl

theorem decodeR_embRWith {r : ℕ} {base off slots door v0 v1 : ℕ} (hoff : off + r ≤ slots)
    (x : RData r) : decodeR base off slots (embRWith base off slots door v0 v1 x) = x := by
  have hd := decode_embWith (base := base) (off := off) (slots := slots) (door := door)
    (v0 := v0) (v1 := v1) hoff x.toData
  exact RData.ext (congrArg Data.regs hd) (congrArg Data.mem hd) (Nat.add_sub_cancel _ _)

theorem decodeR_embR {r : ℕ} {base off slots door : ℕ} (hoff : off + r ≤ slots) (x : RData r) :
    decodeR base off slots (embR base off slots door x) = x :=
  decodeR_embRWith hoff x

theorem embRWith_injective {r : ℕ} {base off slots door v0 v1 : ℕ} (hoff : off + r ≤ slots) :
    Function.Injective (embRWith (r := r) base off slots door v0 v1) := fun x y h => by
  have := congrArg (decodeR (r := r) base off slots) h
  rwa [decodeR_embRWith hoff, decodeR_embRWith hoff] at this

theorem embR_injective {r : ℕ} {base off slots door : ℕ} (hoff : off + r ≤ slots) :
    Function.Injective (embR (r := r) base off slots door) :=
  embRWith_injective hoff

theorem embRCond_injective {r : ℕ} {base off slots door : ℕ} (hoff : off + r ≤ slots)
    (t : Cond r) : Function.Injective (embRCond (r := r) base off slots door t) := fun x y h => by
  have := congrArg (decodeR (r := r) base off slots) h
  dsimp only [embRCond] at this
  rwa [decodeR_embRWith hoff, decodeR_embRWith hoff] at this

theorem condOp_holdsR {r : ℕ} (base off slots door : ℕ) (t : Cond r) (x : RData r) :
    (condOp t).Holds (embRCond base off slots door t x).toData ↔ t.Holds x.toData := by
  cases t <;> rfl

theorem embR_bounded {r w base off slots door : ℕ} {x : RData r}
    (hbase : base ≤ x.frontier) (hdoor : Fits w door) (hfr : Fits w (x.frontier + slots))
    (hx : x.Bounded w) : (embR base off slots door x).Bounded w := by
  refine ⟨emb_bounded (hfr.of_le (by omega)) hdoor hx.1, hfr, fun a ha => ?_⟩
  simp only [embR, embRWith, embMem, memInsert] at ha ⊢
  have h1 : ¬a < base := by omega
  have h2 : ¬a < base + slots := by omega
  simp only [h1, h2, ↓reduceIte]
  exact hx.zero_above (by omega)

/-! ## §2. Shared `loopExitRPMF` transport and `ExecRCodeDist.rename` -/

private theorem pmf_map_apply_inj {α β : Type} (p : PMF α) {f : α → β} (hf : f.Injective)
    (a : α) : (p.map f) (f a) = p a := by
  rw [PMF.map_apply, tsum_eq_single a fun x hx => ite_eq_right fun h => absurd (hf h.symm) hx]
  simp only [↓reduceIte]

private theorem pmf_bind_congr_supp {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff ..).mpr ha)]

private theorem loopIterRPMF_map {r r' : ℕ} {c₁ : Cond r} {c₂ : Cond r'}
    (f : RData r → RData r') (hc : ∀ z, c₂.Holds (f z).toData ↔ c₁.Holds z.toData)
    (μ₁ : RData r → PMF (RData r)) (μ₂ : RData r' → PMF (RData r'))
    (hμ : ∀ z, μ₂ (f z) = (μ₁ z).map f) (k : ℕ) (x : RData r) :
    loopIterRPMF c₂ μ₂ k (f x) = (loopIterRPMF c₁ μ₁ k x).map f := by
  induction k generalizing x with
  | zero => simp [loopIterRPMF, PMF.pure_map]
  | succ k ih =>
    by_cases h : c₁.Holds x.toData
    · simp only [loopIterRPMF_succ, loopStepRPMF_of_holds h,
        loopStepRPMF_of_holds ((hc x).mpr h), hμ x, PMF.map_bind, PMF.bind_map]
      exact pmf_bind_congr_supp _ _ _ fun y _ => ih y
    · simp only [loopIterRPMF_succ, loopStepRPMF_of_not_holds h,
        loopStepRPMF_of_not_holds (mt (hc x).mp h), PMF.pure_bind, ih x]

private theorem loopIterRPMF_support_inv' {r : ℕ} {c : Cond r} {Inv I Q : RData r → Prop}
    {μ : RData r → PMF (RData r)}
    (hinv : ∀ z, I z → c.Holds z.toData → ∀ y ∈ (μ z).support, RLoopStateInv c I Q y)
    (hI : ∀ z, I z → c.Holds z.toData → Inv z → ∀ y ∈ (μ z).support, Inv y)
    (k : ℕ) {x : RData r} (hx : RLoopStateInv c I Q x) (hix : Inv x) :
    ∀ y ∈ (loopIterRPMF c μ k x).support, Inv y := by
  induction k generalizing x with
  | zero => intro y hy; rw [loopIterRPMF_zero, PMF.mem_support_pure_iff] at hy; exact hy ▸ hix
  | succ k ih =>
    intro y hy
    rw [loopIterRPMF_succ] at hy
    by_cases h : c.Holds x.toData
    · rw [loopStepRPMF_of_holds h] at hy
      obtain ⟨z, hz, hzy⟩ := (PMF.mem_support_bind_iff ..).mp hy
      have hIx : I x := hx.elim And.right fun hn => absurd h hn.1
      exact ih (hinv x hIx h z hz) (hI x hIx h hix z hz) y hzy
    · rw [loopStepRPMF_of_not_holds h, PMF.pure_bind] at hy
      exact ih hx hix y hy

private theorem loopExitRPMF_map_inv {r r' : ℕ} {c₁ : Cond r} {c₂ : Cond r'}
    (f : RData r → RData r') (hf : Function.Injective f) (Inv : RData r → Prop)
    (hc : ∀ z, c₂.Holds (f z).toData ↔ c₁.Holds z.toData)
    {I Q : RData r → Prop} {μ₁ : RData r → PMF (RData r)} {μ₂ : RData r' → PMF (RData r')}
    {p_exit : ℝ≥0∞} {x : RData r} (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (hμ : ∀ z, μ₂ (f z) = (μ₁ z).map f)
    (hinv : ∀ z, I z → c₁.Holds z.toData → ∀ y ∈ (μ₁ z).support, RLoopStateInv c₁ I Q y)
    (hInv : ∀ z, I z → c₁.Holds z.toData → Inv z → ∀ y ∈ (μ₁ z).support, Inv y)
    (hp : ∀ z, I z → c₁.Holds z.toData →
      p_exit ≤ (μ₁ z).toOuterMeasure {y : RData r | ¬c₁.Holds y.toData})
    (hx : RLoopStateInv c₁ I Q x) (hix : Inv x) :
    let I' : RData r' → Prop := fun z' => ∃ z, z' = f z ∧ I z ∧ Inv z
    let Q' : RData r' → Prop := fun z' => ∃ z, z' = f z ∧ Q z ∧ Inv z
    (∀ z', I' z' → c₂.Holds z'.toData → ∀ y' ∈ (μ₂ z').support, RLoopStateInv c₂ I' Q' y') ∧
    (∀ z', I' z' → c₂.Holds z'.toData →
      p_exit ≤ (μ₂ z').toOuterMeasure {y' : RData r' | ¬c₂.Holds y'.toData}) ∧
    RLoopStateInv c₂ I' Q' (f x) ∧
    loopExitRPMF c₂ μ₂ (f x) = (loopExitRPMF c₁ μ₁ x).map f ∧
    ∀ y ∈ (loopExitRPMF c₁ μ₁ x).support, Inv y := by
  intro I' Q'
  have hinv' : ∀ z', I' z' → c₂.Holds z'.toData →
      ∀ y' ∈ (μ₂ z').support, RLoopStateInv c₂ I' Q' y' := by
    rintro _ ⟨z, rfl, hIz, hinvz⟩ hcz y' hy'
    rw [hμ z] at hy'
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy'
    have hcz₁ := (hc z).mp hcz
    have hiy := hInv z hIz hcz₁ hinvz y hy
    exact (hinv z hIz hcz₁ y hy).elim
      (fun ⟨h1, h2⟩ => Or.inl ⟨(hc y).mpr h1, y, rfl, h2, hiy⟩)
      (fun ⟨h1, h2⟩ => Or.inr ⟨mt (hc y).mp h1, y, rfl, h2, hiy⟩)
  have hp' : ∀ z', I' z' → c₂.Holds z'.toData →
      p_exit ≤ (μ₂ z').toOuterMeasure {y' : RData r' | ¬c₂.Holds y'.toData} := by
    rintro _ ⟨z, rfl, hIz, _⟩ hcz
    rw [hμ z, PMF.toOuterMeasure_apply]
    refine (hp z hIz ((hc z).mp hcz)).trans_eq ?_
    rw [PMF.toOuterMeasure_apply]
    have hpre : f ⁻¹' {y' : RData r' | ¬c₂.Holds y'.toData} =
        {y : RData r | ¬c₁.Holds y.toData} := by ext y; exact not_congr (hc y)
    symm
    refine tsum_eq_tsum_of_ne_zero_bij (fun a => f a.val)
      (fun _ _ h => Subtype.ext (hf h)) (fun b hb => ?_) (fun a => ?_)
    · simp only [Function.mem_support, Set.indicator_apply_ne_zero] at hb
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp ((PMF.mem_support_iff ..).mpr hb.2)
      exact ⟨⟨y, by simp [Function.mem_support, show ¬c₁.Holds y.toData by simpa [hc y] using hb.1,
        (PMF.mem_support_iff ..).mp hy]⟩, rfl⟩
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hc a.val, pmf_map_apply_inj _ hf]
  have hx' : RLoopStateInv c₂ I' Q' (f x) :=
    hx.elim (fun ⟨h1, h2⟩ => Or.inl ⟨(hc x).mpr h1, x, rfl, h2, hix⟩)
      (fun ⟨h1, h2⟩ => Or.inr ⟨mt (hc x).mp h1, x, rfl, h2, hix⟩)
  refine ⟨hinv', hp', hx', ?_, fun y hy => ?_⟩
  · ext y'
    rw [loopExitRPMF_apply_of_hasSum (hasSum_loopExitRDensity hp_pos hp_top hinv' hp' hx')]
    by_cases hmem : ∃ y, f y = y'
    · obtain ⟨y, rfl⟩ := hmem
      rw [pmf_map_apply_inj _ hf,
        loopExitRPMF_apply_of_hasSum (hasSum_loopExitRDensity hp_pos hp_top hinv hp hx)]
      refine iSup_congr fun k => ?_
      rw [loopIterRPMF_map f hc μ₁ μ₂ hμ k x, Set.indicator_apply, Set.indicator_apply]
      simp only [Set.mem_ofPred_eq, hc y, pmf_map_apply_inj _ hf]
    · have hz : ∀ p : PMF (RData r), (p.map f) y' = 0 := fun p =>
        (PMF.apply_eq_zero_iff ..).mpr fun h => by
          obtain ⟨y, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp h
          exact hmem ⟨y, rfl⟩
      rw [hz, ← nonpos_iff_eq_zero, iSup_le_iff]
      intro k
      rw [loopIterRPMF_map f hc μ₁ μ₂ hμ k x, Set.indicator_apply]
      split_ifs <;> simp [hz]
  · obtain ⟨_, k, hk⟩ := mem_support_loopExitRPMF hp_pos hp_top hinv hp hx hy
    exact loopIterRPMF_support_inv' hinv hInv k hx hix y hk

/-- Lift `ExecRCodeDist` along any injective register embedding `f : Fin r → Fin r'`, preserving all
unmapped registers outside `Set.range f`. -/
theorem execRCodeDist_rename {B : Basis} {r r' w L_peak : ℕ} {f : Fin r → Fin r'}
    (hf : f.Injective) {c : RCode B r} {x : RData r'} {μ : PMF (RData r)} {T : ℝ≥0∞}
    (h : ExecRCodeDist w c (x.comap f) μ T L_peak) :
    ExecRCodeDist w (c.rename f) x (μ.map fun y => y.extend f x) T L_peak := by
  classical
  let emb (x₀ : RData r') (y : RData r) : RData r' := y.extend f x₀
  have hemb_inj (x₀ : RData r') : Function.Injective (emb x₀) := fun y₁ y₂ heq => by
    simpa only [emb, RData.comap_extend hf] using congrArg (RData.comap f) heq
  generalize hx0 : x.comap f = xc at h
  induction h generalizing x with subst hx0
  | of_demonicExec hd =>
    simpa only [PMF.pure_map] using ExecRCodeDist.of_demonicExec (hd.rename_eq hf)
  | @rand L_p dst src _ hL hfit =>
    refine (ExecRCodeDist.rand (dst := f dst) (src := f src) hL hfit).congr_dist ?_ le_rfl
    simp only [PMF.map_comp, Function.comp_def, RData.extend_set hf, RData.extend_comap hf]; rfl
  | mono _ hT ih => exact (ih rfl).mono hT
  | mono_peak hL _ ih => exact (ih rfl).mono_peak hL
  | @seq L_p c₁ c₂ _ μ₁ μ₂ T₁ T₂ _ _ ih₁ ih₂ =>
    let μ₂' := Function.extend (emb x) (fun y => (μ₂ y).map (emb x)) PMF.pure
    let T₂' := Function.extend (emb x) T₂ (fun _ => 0)
    have hstep : ∀ z ∈ (μ₁.map (emb x)).support,
        ExecRCodeDist w (c₂.rename f) z (μ₂' z) (T₂' z) L_p := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      rw [show μ₂' (emb x y) = (μ₂ y).map (emb x) from (hemb_inj x).extend_apply ..,
        show T₂' (emb x y) = T₂ y from (hemb_inj x).extend_apply ..]
      simpa only [emb, RData.extend_extend hf] using ih₂ y hy (RData.comap_extend hf y x)
    refine ((ih₁ rfl).seq hstep).congr_dist ?_ ?_
    · rw [PMF.bind_map, PMF.map_bind]
      exact pmf_bind_congr_supp _ _ _ fun y _ => by
        dsimp only [Function.comp_def, μ₂']; exact (hemb_inj x).extend_apply ..
    · rw [Cslib.Probability.PMF.tsum_map_mul]
      exact add_le_add le_rfl (le_of_eq (Cslib.Probability.PMF.tsum_mul_congr_support _ fun y _ =>
        (hemb_inj x).extend_apply ..))
  | branch_pos hc _ ih => exact (ih rfl).branch_pos ((Cond.holds_rename _ _).mpr hc)
  | branch_neg hc _ ih => exact (ih rfl).branch_neg (mt (Cond.holds_rename _ _).mp hc)
  | @loop_iter L_p cond body _ μ₁ μ₂ T₁ T₂ hc _ _ ih₁ ih₂ =>
    let μ₂' := Function.extend (emb x) (fun y => (μ₂ y).map (emb x)) PMF.pure
    let T₂' := Function.extend (emb x) T₂ (fun _ => 0)
    have hstep : ∀ z ∈ (μ₁.map (emb x)).support,
        ExecRCodeDist w ((RCode.loop cond body).rename f) z (μ₂' z) (T₂' z) L_p := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      rw [show μ₂' (emb x y) = (μ₂ y).map (emb x) from (hemb_inj x).extend_apply ..,
        show T₂' (emb x y) = T₂ y from (hemb_inj x).extend_apply ..]
      simpa only [emb, RData.extend_extend hf] using ih₂ y hy (RData.comap_extend hf y x)
    refine ((ih₁ rfl).loop_iter ((Cond.holds_rename _ _).mpr hc) hstep).congr_dist ?_ ?_
    · rw [PMF.bind_map, PMF.map_bind]
      exact pmf_bind_congr_supp _ _ _ fun y _ => by
        dsimp only [Function.comp_def, μ₂']; exact (hemb_inj x).extend_apply ..
    · rw [Cslib.Probability.PMF.tsum_map_mul]
      exact add_le_add le_rfl (le_of_eq (Cslib.Probability.PMF.tsum_mul_congr_support _ fun y _ =>
        (hemb_inj x).extend_apply ..))
  | @loopUntil_iter L_p cond body _ μ₁ μ₂ T₁ T₂ hc _ _ ih₁ ih₂ =>
    let μ₂' := Function.extend (emb x) (fun y => (μ₂ y).map (emb x)) PMF.pure
    let T₂' := Function.extend (emb x) T₂ (fun _ => 0)
    have hstep : ∀ z ∈ (μ₁.map (emb x)).support,
        ExecRCodeDist w ((RCode.loopUntil cond body).rename f) z (μ₂' z) (T₂' z) L_p := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      rw [show μ₂' (emb x y) = (μ₂ y).map (emb x) from (hemb_inj x).extend_apply ..,
        show T₂' (emb x y) = T₂ y from (hemb_inj x).extend_apply ..]
      simpa only [emb, RData.extend_extend hf] using ih₂ y hy (RData.comap_extend hf y x)
    refine ((ih₁ rfl).loopUntil_iter (mt (Cond.holds_rename _ _).mp hc) hstep).congr_dist ?_ ?_
    · rw [PMF.bind_map, PMF.map_bind]
      exact pmf_bind_congr_supp _ _ _ fun y _ => by
        dsimp only [Function.comp_def, μ₂']; exact (hemb_inj x).extend_apply ..
    · rw [Cslib.Probability.PMF.tsum_map_mul]
      exact add_le_add le_rfl (le_of_eq (Cslib.Probability.PMF.tsum_mul_congr_support _ fun y _ =>
        (hemb_inj x).extend_apply ..))
  | @loop_geometric L_p cond body I Q μ_body T_body B_body p_exit _ hp_pos hp_top
      _ hB hinv hp_exit hfr hx ih_body =>
    let μ' := Function.extend (emb x) (fun y => (μ_body y).map (emb x)) PMF.pure
    let T' := Function.extend (emb x) T_body (fun _ => 0)
    have hc_iff : ∀ z, (cond.rename f).Holds (emb x z).toData ↔ cond.Holds z.toData := fun z => by
      have hcm : (emb x z).toData.comap f = z.toData :=
        congrArg RData.toData (RData.comap_extend hf z x)
      simpa only [hcm] using Cond.holds_rename (f := f) cond (emb x z).toData
    have hμ_eq : ∀ z, μ' (emb x z) = (μ_body z).map (emb x) := fun z =>
      (hemb_inj x).extend_apply ..
    obtain ⟨hinv', hp', hx', heq, _⟩ := loopExitRPMF_map_inv (emb x) (hemb_inj x) (fun _ => True)
      hc_iff hp_pos hp_top hμ_eq hinv (fun _ _ _ _ _ _ => trivial) hp_exit hx trivial
    have hbody' : ∀ z', (∃ z, z' = emb x z ∧ I z ∧ True) → (cond.rename f).Holds z'.toData →
        ExecRCodeDist w (body.rename f) z' (μ' z') (T' z') L_p := by
      rintro _ ⟨z, rfl, hIz, _⟩ hcz
      rw [hμ_eq z, show T' (emb x z) = T_body z from (hemb_inj x).extend_apply ..]
      simpa only [emb, RData.extend_extend hf] using
        ih_body z hIz ((hc_iff z).mp hcz) (RData.comap_extend hf z x)
    have hB' : ∀ z', (∃ z, z' = emb x z ∧ I z ∧ True) → (cond.rename f).Holds z'.toData →
        T' z' ≤ B_body := by
      rintro _ ⟨z, rfl, hIz, _⟩ hcz
      rw [show T' (emb x z) = T_body z from (hemb_inj x).extend_apply ..]
      exact hB z hIz ((hc_iff z).mp hcz)
    have hfr' : ∀ z', ¬(cond.rename f).Holds z'.toData → (∃ z, z' = emb x z ∧ Q z ∧ True) →
        z'.frontier ≤ L_p := by
      rintro _ hcz ⟨z, rfl, hQz, _⟩
      exact hfr z (mt (hc_iff z).mpr hcz) hQz
    have hloop := ExecRCodeDist.loop_geometric _ _ hp_pos hp_top hbody' hB' hinv' hp' hfr' hx'
    dsimp only [emb] at hloop heq
    rw [RData.extend_comap hf] at hloop heq
    exact heq ▸ hloop

/-! ## §3. Structured `r → 3` compiler for `RCode` -/

/-- Compile `.grow dst` into `8` instructions on `Fin 3`, translating the returned physical frontier
`x.frontier + slots` back down by `slots` before storing it in virtual register `dst`. -/
def compileGrow {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B) (off slots : ℕ)
    (dst : Fin r) : RCode B 3 :=
  .seq (.grow r0)
    (.seq (.op (.const r1 slots))
      (.seq (.op (subOp φ r0 r0 r1))
        (.seq (RCode.ofCode (storeReg φ off dst r0 r1))
          (RCode.ofCode clearScratch))))

/-- Inner loop wrapper used by `compileRCode` for `.loop` and `.loopUntil`. -/
def compileLoopBody {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B) (off : ℕ)
    (t : Cond r) (body' : RCode B 3) : RCode B 3 :=
  .seq (RCode.ofCode clearScratch) (.seq body' (RCode.ofCode (loadCond φ off t)))

/-- Compile structured `RCode B r` into `RCode B 3` storing virtual registers in
`[base + off, base + off + r)` and shifting addresses `a ≥ base` and `frontier` by `slots`. -/
def compileRCode {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B)
    (off slots : ℕ) : RCode B r → RCode B 3
  | .skip => .skip
  | .op o => RCode.ofCode (compileOp φ false off slots o)
  | .grow dst => compileGrow φ off slots dst
  | .shrink => .shrink
  | .rand dst src => RCode.ofCode (compileRand φ off dst src)
  | .seq c₁ c₂ => .seq (compileRCode φ off slots c₁) (compileRCode φ off slots c₂)
  | .branch t pos neg =>
    .seq (RCode.ofCode (loadCond φ off t))
      (.branch (condOp t)
        (.seq (RCode.ofCode clearScratch) (compileRCode φ off slots pos))
        (.seq (RCode.ofCode clearScratch) (compileRCode φ off slots neg)))
  | .loop t body =>
    .seq (RCode.ofCode (loadCond φ off t))
      (.seq (.loop (condOp t) (compileLoopBody φ off t (compileRCode φ off slots body)))
        (RCode.ofCode clearScratch))
  | .loopUntil t body =>
    .seq (RCode.ofCode (loadCond φ off t))
      (.seq (.loopUntil (condOp t)
        (compileLoopBody φ off t (compileRCode φ off slots body)))
        (RCode.ofCode clearScratch))

private theorem rsize_loadAluArgs {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B) (off : ℕ) :
    ∀ (k : ℕ) (args : Fin k → Fin r), (RCode.ofCode (loadAluArgs φ off k args)).size ≤ 6
  | 0, _ | 1, _ | 2, _ | _ + 3, _ => by
    simp [loadAluArgs, loadReg, addOp, RCode.ofCode, RCode.size]

private theorem rsize_compileOp {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B)
    (off slots : ℕ) (o : Op B r) :
    (RCode.ofCode (compileOp φ false off slots o)).size ≤ dilation := by
  cases o with
  | alu f d args =>
    have hc := rsize_loadAluArgs φ off (B.Arity f) args
    simp only [compileOp, compileAlu, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      RCode.ofCode, RCode.size, storeReg, clearScratch, addOp, dilation]
    omega
  | const | copy | load | store =>
    simp [compileOp, loadReg, storeReg, translateAddr, clearScratch, addOp, RCode.ofCode,
      RCode.size, dilation]

/-- Static compiled size of `compileRCode` is at most `dilation = 14` times `c.size`. -/
theorem compileRCode_size_le {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B)
    (off slots : ℕ) (c : RCode B r) :
    (compileRCode φ off slots c).size ≤ dilation * c.size := by
  induction c with
  | skip | shrink => simp [compileRCode, RCode.size]
  | op o => simpa [compileRCode, RCode.size] using rsize_compileOp φ off slots o
  | grow | rand =>
    simp [compileRCode, compileGrow, compileRand, loadReg, storeReg, clearScratch, addOp, subOp,
      RCode.ofCode, RCode.size, dilation]
  | seq _ _ ih₁ ih₂ => simp only [compileRCode, RCode.size, dilation] at ih₁ ih₂ ⊢; omega
  | branch _ _ _ ihp ihn =>
    simp only [compileRCode, loadCond, loadReg, clearScratch, addOp, RCode.ofCode, RCode.size,
      dilation] at ihp ihn ⊢
    omega
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [compileRCode, compileLoopBody, loadCond, loadReg, clearScratch, addOp, RCode.ofCode,
      RCode.size, dilation] at ih ⊢
    omega

/-- `compileRCode` introduces no width-reading instructions. -/
theorem compileRCode_not_readsWidth {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B)
    (off slots : ℕ) {c : RCode B r} (h : ¬c.ReadsWidth) :
    ¬(compileRCode φ off slots c).ReadsWidth := by
  have hlc : ∀ t : Cond r, ¬(RCode.ofCode (loadCond φ off t)).ReadsWidth := fun t => by
    rw [RCode.readsWidth_ofCode]
    have hcp := compileCode_not_readsWidth φ (subWidth := false) off slots
      (c := .branch t .skip .skip) (by
      simp [Code.ReadsWidth])
    exact fun hl => hcp (Or.inl hl)
  have hcs : ¬(RCode.ofCode (clearScratch (B := B))).ReadsWidth := by
    simp [RCode.ofCode, RCode.ReadsWidth, clearScratch, Op.ReadsWidth]
  induction c with
  | skip | shrink => exact id
  | op o =>
    rw [compileRCode, RCode.readsWidth_ofCode]
    exact compileCode_not_readsWidth φ off slots (c := .op o) h
  | rand dst src =>
    rw [compileRCode, RCode.readsWidth_ofCode]
    exact compileCode_not_readsWidth φ (subWidth := false) off slots (c := .rand dst src) id
  | grow dst =>
    have hst : ¬(RCode.ofCode (storeReg φ off dst r0 r1)).ReadsWidth := by
      rw [RCode.readsWidth_ofCode]
      have hcp := compileCode_not_readsWidth φ (subWidth := false) off slots
        (c := .op (.const dst 0)) id
      exact fun hs => hcp (Or.inr (Or.inl hs))
    have hsub : ¬(Op.ReadsWidth (subOp φ r0 r0 r1)) := subOp_not_readsWidth φ r0 r0 r1
    rintro (h1 | h2 | h3 | h4 | h5)
    exacts [h1, h2, hsub h3, hst h4, hcs h5]
  | seq _ _ ih₁ ih₂ =>
    rintro (h1 | h2)
    · exact ih₁ (fun hc => h (Or.inl hc)) h1
    · exact ih₂ (fun hc => h (Or.inr hc)) h2
  | branch t _ _ ihp ihn =>
    rintro (h1 | (h2 | h3))
    · exact hlc t h1
    · exact h2.elim hcs (ihp fun hc => h (Or.inl hc))
    · exact h3.elim hcs (ihn fun hc => h (Or.inr hc))
  | loop t _ ih | loopUntil t _ ih =>
    rintro (h1 | (h2 | h3))
    · exact hlc t h1
    · rcases h2 with h2a | (h2b | h2c)
      · exact hcs h2a
      · exact ih h h2b
      · exact hlc t h2c
    · exact hcs h3

/-! ## §4. Lower-bounded execution judgments (`RDemonicExecAbove`, `ExecRCodeDistAbove`) -/

/-- Big-step demonic execution identical to `RDemonicExec w L_peak`, except `.shrink` requires
`base < x.frontier` so the active hardware frontier never drops into the caller prefix `[0, base)`.
Use `of_base_zero` when `base = 0` or `of_isShrinkFree` when `c` contains no `.shrink`. -/
inductive RDemonicExecAbove {B : Basis} {r : ℕ} (w base L_peak : ℕ) :
    RCode B r → RData r → ℕ → (RData r → Prop) → Prop where
  | skip {x P} : x.frontier ≤ L_peak → P x → RDemonicExecAbove w base L_peak .skip x 0 P
  | op {o x y P} : x.frontier ≤ L_peak → evalResizable w o x = some y → P y →
      RDemonicExecAbove w base L_peak (.op o) x 1 P
  | grow {dst x P} : x.frontier + 1 ≤ L_peak → Fits w (x.frontier + 1) →
      (∀ mem', DemonicGrow w x.frontier 1 x.mem mem' →
        P ⟨Function.update x.regs dst x.frontier, mem', x.frontier + 1⟩) →
      RDemonicExecAbove w base L_peak (.grow dst) x 1 P
  | shrink {x P} : x.frontier ≤ L_peak → base < x.frontier →
      P ⟨x.regs, clear x.mem (x.frontier - 1) 1, x.frontier - 1⟩ →
      RDemonicExecAbove w base L_peak .shrink x 1 P
  | rand {dst src x P} : x.frontier ≤ L_peak → Fits w (x.regs src) →
      (∀ v ≤ x.regs src, P (x.set dst v)) →
      RDemonicExecAbove w base L_peak (.rand dst src) x 1 P
  | seq {c₁ c₂ x T₁ T₂ Q P} :
      RDemonicExecAbove w base L_peak c₁ x T₁ Q →
      (∀ y, Q y → RDemonicExecAbove w base L_peak c₂ y T₂ P) →
      RDemonicExecAbove w base L_peak (.seq c₁ c₂) x (T₁ + T₂) P
  | branch_pos {c pos neg x T P} :
      c.Holds x.toData → RDemonicExecAbove w base L_peak pos x T P →
      RDemonicExecAbove w base L_peak (.branch c pos neg) x (T + 1) P
  | branch_neg {c pos neg x T P} :
      ¬c.Holds x.toData → RDemonicExecAbove w base L_peak neg x T P →
      RDemonicExecAbove w base L_peak (.branch c pos neg) x (T + 2) P
  | loop_exit {c body x P} :
      x.frontier ≤ L_peak → ¬c.Holds x.toData → P x →
      RDemonicExecAbove w base L_peak (.loop c body) x 2 P
  | loop_iter {c body x T₁ T₂ Q P} :
      c.Holds x.toData → RDemonicExecAbove w base L_peak body x T₁ Q →
      (∀ y, Q y → RDemonicExecAbove w base L_peak (.loop c body) y T₂ P) →
      RDemonicExecAbove w base L_peak (.loop c body) x (T₁ + 2 + T₂) P
  | loopUntil_exit {c body x P} :
      x.frontier ≤ L_peak → c.Holds x.toData → P x →
      RDemonicExecAbove w base L_peak (.loopUntil c body) x 1 P
  | loopUntil_iter {c body x T₁ T₂ Q P} :
      ¬c.Holds x.toData → RDemonicExecAbove w base L_peak body x T₁ Q →
      (∀ y, Q y → RDemonicExecAbove w base L_peak (.loopUntil c body) y T₂ P) →
      RDemonicExecAbove w base L_peak (.loopUntil c body) x (T₁ + 2 + T₂) P
  | mono {c x T₁ T₂ P Q} :
      RDemonicExecAbove w base L_peak c x T₁ P → T₁ ≤ T₂ → (∀ y, P y → Q y) →
      RDemonicExecAbove w base L_peak c x T₂ Q

namespace RDemonicExecAbove

/-- Forget the intermediate lower bound `base`. -/
theorem toRDemonicExec {B : Basis} {r w base L_peak T : ℕ} {c : RCode B r} {x : RData r}
    {P : RData r → Prop} (h : RDemonicExecAbove w base L_peak c x T P) :
    RDemonicExec w L_peak c x T P := by
  induction h with
  | skip hL hp => exact .skip hL hp
  | op hL he hp => exact .op hL he hp
  | grow hL hf hp => exact .grow hL hf hp
  | shrink hL hb hp => exact .shrink hL (by omega) hp
  | rand hL hf hp => exact .rand hL hf hp
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_exit hL hc hp => exact .loop_exit hL hc hp
  | loop_iter hc _ _ ih₁ ih₂ => exact .loop_iter hc ih₁ ih₂
  | loopUntil_exit hL hc hp => exact .loopUntil_exit hL hc hp
  | loopUntil_iter hc _ _ ih₁ ih₂ => exact .loopUntil_iter hc ih₁ ih₂
  | mono _ hT hPQ ih => exact .mono ih hT hPQ

/-- Every `RDemonicExec` automatically satisfies `RDemonicExecAbove` at `base = 0`. -/
theorem of_base_zero {B : Basis} {r w L_peak T : ℕ} {c : RCode B r} {x : RData r}
    {P : RData r → Prop} (h : RDemonicExec w L_peak c x T P) :
    RDemonicExecAbove w 0 L_peak c x T P := by
  induction h with
  | skip hL hp => exact .skip hL hp
  | op hL he hp => exact .op hL he hp
  | grow hL hf hp => exact .grow hL hf hp
  | shrink hL hk hp => exact .shrink hL (by omega) hp
  | rand hL hf hp => exact .rand hL hf hp
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_exit hL hc hp => exact .loop_exit hL hc hp
  | loop_iter hc _ _ ih₁ ih₂ => exact .loop_iter hc ih₁ ih₂
  | loopUntil_exit hL hc hp => exact .loopUntil_exit hL hc hp
  | loopUntil_iter hc _ _ ih₁ ih₂ => exact .loopUntil_iter hc ih₁ ih₂
  | mono _ hT hPQ ih => exact .mono ih hT hPQ

/-- Any shrink-free execution automatically satisfies `RDemonicExecAbove` for every `base`. -/
theorem of_isShrinkFree {B : Basis} {r w base L_peak T : ℕ} {c : RCode B r}
    (hsf : RCode.IsShrinkFree c) {x : RData r} {P : RData r → Prop}
    (h : RDemonicExec w L_peak c x T P) : RDemonicExecAbove w base L_peak c x T P := by
  induction h with
  | skip hL hp => exact .skip hL hp
  | op hL he hp => exact .op hL he hp
  | grow hL hf hp => exact .grow hL hf hp
  | shrink => cases hsf
  | rand hL hf hp => exact .rand hL hf hp
  | seq _ _ ih₁ ih₂ => exact .seq (ih₁ hsf.1) fun y hy => ih₂ y hy hsf.2
  | branch_pos hc _ ih => exact .branch_pos hc (ih hsf.1)
  | branch_neg hc _ ih => exact .branch_neg hc (ih hsf.2)
  | loop_exit hL hc hp => exact .loop_exit hL hc hp
  | loop_iter hc _ _ ih₁ ih₂ => exact .loop_iter hc (ih₁ hsf) fun y hy => ih₂ y hy hsf
  | loopUntil_exit hL hc hp => exact .loopUntil_exit hL hc hp
  | loopUntil_iter hc _ _ ih₁ ih₂ => exact .loopUntil_iter hc (ih₁ hsf) fun y hy => ih₂ y hy hsf
  | mono _ hT hPQ ih => exact .mono (ih hsf) hT hPQ

/-- Enlarge the peak frontier bound `L₁ ≤ L₂`. -/
theorem mono_peak {B : Basis} {r w base L₁ L₂ T : ℕ} {c : RCode B r} {x : RData r}
    {P : RData r → Prop} (hL : L₁ ≤ L₂) (h : RDemonicExecAbove w base L₁ c x T P) :
    RDemonicExecAbove w base L₂ c x T P := by
  induction h with
  | skip hf hp => exact .skip (hf.trans hL) hp
  | op hf he hp => exact .op (hf.trans hL) he hp
  | grow hf hfit hp => exact .grow (hf.trans hL) hfit hp
  | shrink hf hb hp => exact .shrink (hf.trans hL) hb hp
  | rand hf hfit hp => exact .rand (hf.trans hL) hfit hp
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_exit hf hc hp => exact .loop_exit (hf.trans hL) hc hp
  | loop_iter hc _ _ ih₁ ih₂ => exact .loop_iter hc ih₁ ih₂
  | loopUntil_exit hf hc hp => exact .loopUntil_exit (hf.trans hL) hc hp
  | loopUntil_iter hc _ _ ih₁ ih₂ => exact .loopUntil_iter hc ih₁ ih₂
  | mono _ hT hPQ ih => exact .mono ih hT hPQ

end RDemonicExecAbove

/-- Compositional distributional execution identical to `ExecRCodeDist`, with deterministic leaves
given by `RDemonicExecAbove w base L_peak`. -/
inductive ExecRCodeDistAbove {B : Basis} {r : ℕ} (w base : ℕ) :
    RCode B r → RData r → PMF (RData r) → ℝ≥0∞ → ℕ → Prop where
  | of_demonicExecAbove {L_peak n c x y} :
      RDemonicExecAbove w base L_peak c x n (· = y) →
      ExecRCodeDistAbove w base c x (PMF.pure y) n L_peak
  | rand {L_peak dst src x} : x.frontier ≤ L_peak → Fits w (x.regs src) →
      ExecRCodeDistAbove w base (.rand dst src) x
        ((ProbComp.unifFin (x.regs src)).eval.map fun k => x.set dst k.val) 1 L_peak
  | mono {L_peak c x μ T T'} :
      ExecRCodeDistAbove w base c x μ T L_peak → T ≤ T' →
      ExecRCodeDistAbove w base c x μ T' L_peak
  | mono_peak {L₁ L₂ c x μ T} :
      L₁ ≤ L₂ → ExecRCodeDistAbove w base c x μ T L₁ → ExecRCodeDistAbove w base c x μ T L₂
  | seq {L_peak : ℕ} {c₁ c₂ : RCode B r} {x : RData r} {μ₁ : PMF (RData r)}
      {μ₂ : RData r → PMF (RData r)} {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞} :
      ExecRCodeDistAbove w base c₁ x μ₁ T₁ L_peak →
      (∀ y ∈ μ₁.support, ExecRCodeDistAbove w base c₂ y (μ₂ y) (T₂ y) L_peak) →
      ExecRCodeDistAbove w base (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + ∑' y, μ₁ y * T₂ y) L_peak
  | branch_pos {L_peak cond pos neg x μ T} :
      cond.Holds x.toData → ExecRCodeDistAbove w base pos x μ T L_peak →
      ExecRCodeDistAbove w base (.branch cond pos neg) x μ (T + 1) L_peak
  | branch_neg {L_peak cond pos neg x μ T} :
      ¬cond.Holds x.toData → ExecRCodeDistAbove w base neg x μ T L_peak →
      ExecRCodeDistAbove w base (.branch cond pos neg) x μ (T + 2) L_peak
  | loop_iter {L_peak : ℕ} {cond : Cond r} {body : RCode B r} {x : RData r} {μ₁ : PMF (RData r)}
      {μ₂ : RData r → PMF (RData r)} {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞} :
      cond.Holds x.toData → ExecRCodeDistAbove w base body x μ₁ T₁ L_peak →
      (∀ y ∈ μ₁.support, ExecRCodeDistAbove w base (.loop cond body) y (μ₂ y) (T₂ y) L_peak) →
      ExecRCodeDistAbove w base (.loop cond body) x (μ₁.bind μ₂)
        (T₁ + 2 + ∑' y, μ₁ y * T₂ y) L_peak
  | loopUntil_iter {L_peak : ℕ} {cond : Cond r} {body : RCode B r} {x : RData r}
      {μ₁ : PMF (RData r)} {μ₂ : RData r → PMF (RData r)} {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞} :
      ¬cond.Holds x.toData → ExecRCodeDistAbove w base body x μ₁ T₁ L_peak →
      (∀ y ∈ μ₁.support, ExecRCodeDistAbove w base (.loopUntil cond body) y (μ₂ y) (T₂ y) L_peak) →
      ExecRCodeDistAbove w base (.loopUntil cond body) x (μ₁.bind μ₂)
        (T₁ + 2 + ∑' y, μ₁ y * T₂ y) L_peak
  | loop_geometric {L_peak : ℕ} {cond : Cond r} {body : RCode B r} (I Q : RData r → Prop)
      {μ_body : RData r → PMF (RData r)} {T_body : RData r → ℝ≥0∞} {B_body p_exit : ℝ≥0∞}
      {x : RData r} :
      0 < p_exit → p_exit ≠ ⊤ →
      (∀ z, I z → cond.Holds z.toData →
        ExecRCodeDistAbove w base body z (μ_body z) (T_body z) L_peak) →
      (∀ z, I z → cond.Holds z.toData → T_body z ≤ B_body) →
      (∀ z, I z → cond.Holds z.toData → ∀ y ∈ (μ_body z).support, RLoopStateInv cond I Q y) →
      (∀ z, I z → cond.Holds z.toData →
        p_exit ≤ (μ_body z).toOuterMeasure {y : RData r | ¬cond.Holds y.toData}) →
      (∀ z, ¬cond.Holds z.toData → Q z → z.frontier ≤ L_peak) →
      RLoopStateInv cond I Q x →
      ExecRCodeDistAbove w base (.loop cond body) x (loopExitRPMF cond μ_body x)
        ((B_body + 2) / p_exit + 2) L_peak

namespace ExecRCodeDistAbove

/-- Forget the intermediate lower bound `base`. -/
theorem toExecRCodeDist {B : Basis} {r w base L_peak : ℕ} {c : RCode B r} {x : RData r}
    {μ : PMF (RData r)} {T : ℝ≥0∞} (h : ExecRCodeDistAbove w base c x μ T L_peak) :
    ExecRCodeDist w c x μ T L_peak := by
  induction h with
  | of_demonicExecAbove hd => exact .of_demonicExec hd.toRDemonicExec
  | rand hL hf => exact .rand hL hf
  | mono _ hT ih => exact ih.mono hT
  | mono_peak hL _ ih => exact ih.mono_peak hL
  | seq _ _ ih₁ ih₂ => exact ih₁.seq ih₂
  | branch_pos hc _ ih => exact ih.branch_pos hc
  | branch_neg hc _ ih => exact ih.branch_neg hc
  | loop_iter hc _ _ ih₁ ih₂ => exact ih₁.loop_iter hc ih₂
  | loopUntil_iter hc _ _ ih₁ ih₂ => exact ih₁.loopUntil_iter hc ih₂
  | loop_geometric I Q hp hpt _ hB hinv hpx hfr hx ih =>
    exact .loop_geometric I Q hp hpt ih hB hinv hpx hfr hx

/-- Every `ExecRCodeDist` automatically satisfies `ExecRCodeDistAbove` at `base = 0`. -/
theorem of_base_zero {B : Basis} {r w L_peak : ℕ} {c : RCode B r} {x : RData r}
    {μ : PMF (RData r)} {T : ℝ≥0∞} (h : ExecRCodeDist w c x μ T L_peak) :
    ExecRCodeDistAbove w 0 c x μ T L_peak := by
  induction h with
  | of_demonicExec hd => exact .of_demonicExecAbove (RDemonicExecAbove.of_base_zero hd)
  | rand hL hf => exact .rand hL hf
  | mono _ hT ih => exact ih.mono hT
  | mono_peak hL _ ih => exact ih.mono_peak hL
  | seq _ _ ih₁ ih₂ => exact ih₁.seq ih₂
  | branch_pos hc _ ih => exact ih.branch_pos hc
  | branch_neg hc _ ih => exact ih.branch_neg hc
  | loop_iter hc _ _ ih₁ ih₂ => exact ih₁.loop_iter hc ih₂
  | loopUntil_iter hc _ _ ih₁ ih₂ => exact ih₁.loopUntil_iter hc ih₂
  | loop_geometric I Q hp hpt _ hB hinv hpx hfr hx ih =>
    exact .loop_geometric I Q hp hpt ih hB hinv hpx hfr hx

/-- Any shrink-free `ExecRCodeDist` automatically satisfies `ExecRCodeDistAbove` for every `base`.
-/
theorem of_isShrinkFree {B : Basis} {r w base L_peak : ℕ} {c : RCode B r}
    (hsf : RCode.IsShrinkFree c) {x : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞}
    (h : ExecRCodeDist w c x μ T L_peak) : ExecRCodeDistAbove w base c x μ T L_peak := by
  induction h with
  | of_demonicExec hd => exact .of_demonicExecAbove (RDemonicExecAbove.of_isShrinkFree hsf hd)
  | rand hL hf => exact .rand hL hf
  | mono _ hT ih => exact (ih hsf).mono hT
  | mono_peak hL _ ih => exact (ih hsf).mono_peak hL
  | seq _ _ ih₁ ih₂ => exact (ih₁ hsf.1).seq fun y hy => ih₂ y hy hsf.2
  | branch_pos hc _ ih => exact (ih hsf.1).branch_pos hc
  | branch_neg hc _ ih => exact (ih hsf.2).branch_neg hc
  | loop_iter hc _ _ ih₁ ih₂ => exact (ih₁ hsf).loop_iter hc fun y hy => ih₂ y hy hsf
  | loopUntil_iter hc _ _ ih₁ ih₂ => exact (ih₁ hsf).loopUntil_iter hc fun y hy => ih₂ y hy hsf
  | loop_geometric I Q hp hpt _ hB hinv hpx hfr hx ih =>
    exact .loop_geometric I Q hp hpt (fun z hI hc => ih z hI hc hsf) hB hinv hpx hfr hx

end ExecRCodeDistAbove

/-! ## §5. Primitive lifting helpers -/

private theorem op_of_evalResizable {B : Basis} {r w : ℕ} {o : Op B r} {x y : RData r}
    (he : evalResizable w o x = some y) :
    o.BoundedAccess x.frontier x.toData ∧ o.eval w x.toData = some y.toData ∧
      y.frontier = x.frontier := by
  cases o with
  | const d v =>
    dsimp only [evalResizable, RData.put] at he
    split_ifs at he with hf
    cases he
    exact ⟨trivial, by simp [Op.eval, Data.put_of_fits hf], rfl⟩
  | copy d s => cases he; exact ⟨trivial, rfl, rfl⟩
  | alu f d args =>
    simp only [evalResizable, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨v, hv, hput⟩ := he
    dsimp only [RData.put] at hput
    split_ifs at hput with hf
    cases hput
    exact ⟨trivial, by simp [Op.eval, hv, Data.put_of_fits hf], rfl⟩
  | load d a =>
    dsimp only [evalResizable] at he
    split_ifs at he with hlt
    cases he
    exact ⟨hlt, rfl, rfl⟩
  | store a s =>
    dsimp only [evalResizable] at he
    split_ifs at he with hlt
    cases he
    exact ⟨hlt, rfl, rfl⟩

private theorem layout_at {r w base off slots L_peak fr : ℕ}
    (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    (hbase : base ≤ fr) (hfr : fr ≤ L_peak) :
    FitsLayout r w base off slots fr :=
  FitsLayout.of_bound hoff (hfit.of_le (by omega)) (Nat.le_of_lt (hfit.of_le (by omega)))

private theorem targetBound_eq {base slots fr : ℕ} (hbase : base ≤ fr) :
    targetBound base slots fr = fr + slots := by
  simp only [targetBound, shiftAddr_ge hbase]; omega

private theorem lift_eb {B : Basis} {r w L_peak base off slots door v0 v1 v0' v1' n : ℕ}
    {c : Code B 3} {x y : RData r} (hbase : base ≤ x.frontier) (hL : x.frontier ≤ L_peak)
    (hyf : y.frontier = x.frontier)
    (h : ExecBoundedExact w (targetBound base slots x.frontier) c
      (embWith base off slots door v0 v1 x.toData)
      (embWith base off slots door v0' v1' y.toData) n) :
    RDemonicExec w (L_peak + slots) (RCode.ofCode c)
      (embRWith base off slots door v0 v1 x) n (· = embRWith base off slots door v0' v1' y) := by
  have h1 := RDemonicExec.of_execBoundedExact (x := embRWith base off slots door v0 v1 x)
    (L_peak := L_peak + slots) (by simp only [embRWith_frontier]; omega)
    (by rw [embRWith_frontier, targetBound_eq hbase]) h
  exact h1.mono le_rfl fun _ hz => hz.trans (RData.ext rfl rfl (by simp only [embRWith_frontier,
    hyf]))

private theorem compileGrow_exec {B : Basis} {r w L_peak base off slots door : ℕ}
    (φ : exactAdditive.Simulates B) (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    (dst : Fin r) {x : RData r} (hbase : base ≤ x.frontier) (hL : x.frontier + 1 ≤ L_peak)
    {P : RData r → Prop}
    (hp : ∀ mem', DemonicGrow w x.frontier 1 x.mem mem' →
      P ⟨Function.update x.regs dst x.frontier, mem', x.frontier + 1⟩) :
    RDemonicExec w (L_peak + slots) (compileGrow φ off slots dst)
      (embR base off slots door x) dilation
      (fun z => ∃ y, P y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧
        z = embR base off slots door y) := by
  have hfg : Fits w (x.frontier + slots + 1) := hfit.of_le (by omega)
  refine (RDemonicExec.grow_seq (by simp only [embR_frontier]; omega) hfg
    fun mem'' hdem'' => ?_).mono (by decide : 1 + (1 + (1 + (3 + 2))) ≤ dilation) fun _ h => h
  have hdem_sh : DemonicGrow w (shiftAddr base slots x.frontier) 1
      (embMem base off slots door x.toData) mem'' := by
    rw [shiftAddr_ge hbase]
    exact hdem''
  obtain ⟨mem', hdem', hmem_eq⟩ := demonicGrow_memInsert hbase hdem_sh
  let xg : RData r := ⟨x.regs, mem', x.frontier + 1⟩
  have hz1 : (⟨Function.update (embR base off slots door x).regs r0 (x.frontier + slots),
      mem'', (embR base off slots door x).frontier + 1⟩ : RData 3) =
      embRWith base off slots door (x.frontier + slots) 0 xg := by
    refine RData.ext (funext fun i => ?_) hmem_eq.symm
      (by simp only [embR_frontier, embRWith_frontier, xg]; omega)
    fin_cases i <;> rfl
  change RDemonicExec _ _ _ ⟨Function.update (embR base off slots door x).regs r0
    (x.frontier + slots), mem'', (embR base off slots door x).frontier + 1⟩ _ _
  rw [hz1]
  have hlay := layout_at (r := r) hoff hfit (by simp only [xg]; omega : base ≤ xg.frontier)
    (by simp only [xg]; omega : xg.frontier ≤ L_peak)
  let z2 := embRWith base off slots door (x.frontier + slots) slots xg
  let z3 := embRWith base off slots door x.frontier slots xg
  have h2 : RDemonicExec (B := B) w (L_peak + slots) (.op (.const r1 slots))
      (embRWith base off slots door (x.frontier + slots) 0 xg) 1 (· = z2) :=
    .op (by simp [xg]; omega) (by
      rw [evalResizable, RData.put_of_fits (hfit.of_le (by omega))]
      congr 1; refine RData.ext (funext fun i => ?_) rfl rfl; fin_cases i <;> rfl) rfl
  have h3 : RDemonicExec (B := B) w (L_peak + slots) (.op (subOp φ r0 r0 r1)) z2 1 (· = z3) := by
    have hev := eval_subOp (w := w) φ r0 r0 r1 z2.toData (by simp [z2, embRWith, embWith])
      (by simpa [z2, embRWith, embWith, r0, r1] using hfit.of_le (by omega : x.frontier ≤ _))
    refine .op (by simp [z2, xg]; omega) ?_ rfl
    rw [evalResizable_of_boundedAccess (L := 0) (by simp [Op.BoundedAccess, subOp])
      (Nat.zero_le _) hev]
    congr 1
    refine RData.ext (funext fun i => ?_) rfl rfl
    fin_cases i <;> simp [z2, z3, embRWith, embWith, Data.set, r0]
  have h4 := lift_eb (L_peak := L_peak) (y := xg.set dst x.frontier)
    (by simp only [xg]; omega : base ≤ xg.frontier) (by simp only [xg]; omega) rfl
    (storeReg_r0_execBoundedExact φ hlay xg.toData dst (door := door) (v0 := x.frontier)
      (v1 := slots))
  have h5 := lift_eb (L_peak := L_peak) (x := xg.set dst x.frontier) (y := xg.set dst x.frontier)
    (by simp only [xg, RData.set_frontier]; omega)
    (by simp only [xg, RData.set_frontier]; omega) rfl
    (clearScratch_execBoundedExact (B := B) (w' := w) (L' := targetBound base slots xg.frontier)
      (xg.set dst x.frontier).toData (base := base) (off := off) (slots := slots) (door := door)
      (v0 := x.frontier) (v1 := base + off + dst.val))
  exact (h2.seq_eq (h3.seq_eq (h4.seq_eq h5))).mono le_rfl fun _ hz =>
    ⟨xg.set dst x.frontier, hp mem' hdem', by simp [xg]; omega, hL, hz⟩

private theorem compileShrink_exec {B : Basis} {r w L_peak base off slots door : ℕ}
    {x : RData r} (hL : x.frontier ≤ L_peak) (hgt : base < x.frontier) {P : RData r → Prop}
    (hp : P ⟨x.regs, clear x.mem (x.frontier - 1) 1, x.frontier - 1⟩) :
    RDemonicExec (B := B) w (L_peak + slots) .shrink (embR base off slots door x) dilation
      (fun z => ∃ y, P y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧
        z = embR base off slots door y) := by
  let ys : RData r := ⟨x.regs, clear x.mem (x.frontier - 1) 1, x.frontier - 1⟩
  refine (RDemonicExec.shrink (by simp only [embR_frontier]; omega)
    (by simp only [embR_frontier]; omega) ?_).mono (by decide) fun _ h => h
  refine ⟨ys, hp, by simp only [ys]; omega, by simp only [ys]; omega,
    RData.ext rfl ?_ (by simp only [ys, embR_frontier]; omega)⟩
  have hc := memInsert_clear_top (base := base) (len := slots) (fr := x.frontier)
    (slotMem base off door x.regs) x.mem hgt
  rw [shiftAddr_ge hgt.le] at hc
  exact hc

private theorem mul_geom_bound_le {B_body p_exit : ℝ≥0∞} :
    ((dilation : ℝ≥0∞) * B_body + 8 + 2) / p_exit + 2 + 8 ≤
      (dilation : ℝ≥0∞) * ((B_body + 2) / p_exit + 2) := by
  rw [add_assoc _ 2 8, mul_add, ← mul_div_assoc (dilation : ℝ≥0∞), mul_add]
  refine add_le_add (ENNReal.div_le_div_right ?_ p_exit) (by norm_num [dilation])
  rw [add_assoc]
  exact add_le_add le_rfl (by norm_num [dilation])

/-! ## §6. Demonic and distributional lifting theorems -/

private theorem compileRCode_demonic_full {B : Basis} {r w base L_peak off slots door : ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    {c : RCode B r} {x : RData r} {T : ℕ} {P : RData r → Prop}
    (h : RDemonicExecAbove w base L_peak c x T P) (hbase : base ≤ x.frontier) :
    let post : RData 3 → Prop := fun z =>
      ∃ y, P y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧ z = embR base off slots door y
    RDemonicExec w (L_peak + slots) (compileRCode φ off slots c)
      (embR base off slots door x) (dilation * T) post ∧
    (∀ t body, c = .loop t body → ∃ T', T' + 8 ≤ dilation * T ∧
      RDemonicExec w (L_peak + slots)
        (.loop (condOp t) (compileLoopBody φ off t (compileRCode φ off slots body)))
        (embRCond base off slots door t x) T'
        (fun z => ∃ y, P y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧
          z = embRCond base off slots door t y)) ∧
    (∀ t body, c = .loopUntil t body → ∃ T', T' + 8 ≤ dilation * T ∧
      RDemonicExec w (L_peak + slots)
        (.loopUntil (condOp t) (compileLoopBody φ off t (compileRCode φ off slots body)))
        (embRCond base off slots door t x) T'
        (fun z => ∃ y, P y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧
          z = embRCond base off slots door t y)) := by
  have wrapLoop {t : Cond r} {loopC : RCode B 3} {x₀ : RData r} {T' T₀ : ℕ} {Q : RData r → Prop}
      (hb₀ : base ≤ x₀.frontier) (hL₀ : x₀.frontier ≤ L_peak) (hT : T' + 8 ≤ dilation * T₀)
      (hl : RDemonicExec w (L_peak + slots) loopC (embRCond base off slots door t x₀) T'
        (fun z => ∃ y, Q y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧
          z = embRCond base off slots door t y)) :
      RDemonicExec w (L_peak + slots)
        (.seq (RCode.ofCode (loadCond φ off t)) (.seq loopC (RCode.ofCode clearScratch)))
        (embR base off slots door x₀) (dilation * T₀)
        (fun z => ∃ y, Q y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧
          z = embR base off slots door y) := by
    have hld := lift_eb (L_peak := L_peak) hb₀ hL₀ rfl
      (loadCond_execBoundedExact φ (layout_at hoff hfit hb₀ hL₀) t x₀.toData (door := door))
    exact (hld.seq_eq (hl.seq fun z ⟨y, hyQ, hby, hLy, hz⟩ => by
      subst hz
      exact (lift_eb (L_peak := L_peak) hby hLy rfl (clearScratch_execBoundedExact (B := B)
        (w' := w) (L' := targetBound base slots y.frontier) y.toData (base := base) (off := off)
        (slots := slots) (door := door) (v0 := y.regs (condRegs t).1)
        (v1 := y.regs (condRegs t).2))).mono le_rfl fun _ hze => ⟨y, hyQ, hby, hLy, hze⟩)).mono
      (by omega) fun _ h => h
  induction h with
  | skip hL hp =>
    exact ⟨.skip (by simp only [embR_frontier]; omega) ⟨_, hp, hbase, hL, rfl⟩,
      (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  | @op o x y P hL he hp =>
    obtain ⟨hb, hoe, hyf⟩ := op_of_evalResizable he
    obtain ⟨n, hn, heb⟩ := compileOp_execBoundedExact φ (hArity := hArity) (subWidth := false)
      (fun h => by cases h) (layout_at hoff hfit hbase hL) (door := door) hb hoe
    exact ⟨(lift_eb (L_peak := L_peak) hbase hL hyf heb).mono (by omega) fun _ hz =>
      ⟨y, hp, by omega, by omega, hz⟩, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  | grow hL hf hp =>
    exact ⟨compileGrow_exec φ hoff hfit _ hbase hL hp, (fun _ _ h => by cases h),
      (fun _ _ h => by cases h)⟩
  | shrink hL hgt hp =>
    exact ⟨compileShrink_exec hL hgt hp, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  | @rand dst src x P hL hf hp =>
    have hlay := layout_at hoff hfit hbase hL
    have h1 := lift_eb (L_peak := L_peak) hbase hL rfl
      (loadReg_r0_execBoundedExact φ hlay x.toData src (door := door) (v0 := 0) (v1 := 0))
    have h2 : RDemonicExec (B := B) w (L_peak + slots) (.rand r0 r0)
        (embRWith base off slots door (x.regs src) 0 x) 1
        (fun z => ∃ v ≤ x.regs src, z = embRWith base off slots door v 0 x) :=
      .rand (by simp only [embRWith_frontier]; omega) hf fun v hv =>
        ⟨v, hv, RData.ext (funext fun i => by fin_cases i <;> rfl) rfl rfl⟩
    have h3 : ∀ z, (∃ v ≤ x.regs src, z = embRWith base off slots door v 0 x) →
        RDemonicExec w (L_peak + slots)
          (.seq (RCode.ofCode (storeReg φ off dst r0 r1)) (RCode.ofCode clearScratch)) z 5
          (fun u => ∃ y, P y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧
            u = embR base off slots door y) := by
      rintro _ ⟨v, hv, rfl⟩
      have hs := lift_eb (L_peak := L_peak) (y := x.set dst v) hbase hL rfl
        (storeReg_r0_execBoundedExact φ hlay x.toData dst (door := door) (v0 := v) (v1 := 0))
      have hc := lift_eb (L_peak := L_peak) (x := x.set dst v) (y := x.set dst v) hbase hL rfl
        (clearScratch_execBoundedExact (B := B) (w' := w) (L' := targetBound base slots x.frontier)
          (x.set dst v).toData (base := base) (off := off) (slots := slots) (door := door)
          (v0 := v) (v1 := base + off + dst.val))
      exact (hs.seq_eq hc).mono le_rfl fun _ hu => ⟨x.set dst v, hp v hv, hbase, hL, hu⟩
    exact ⟨(h1.seq_eq (h2.seq h3)).mono (by simp [dilation]) fun _ h => h,
      (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  | seq _ _ ih₁ ih₂ =>
    exact ⟨((ih₁ hbase).1.seq fun z ⟨y, hyQ, hby, _, hz⟩ => by
      subst hz; exact (ih₂ y hyQ hby).1).mono
      (by simp only [Nat.mul_add]; omega) fun _ h => h, (fun _ _ h => by cases h),
      (fun _ _ h => by cases h)⟩
  | @branch_pos t pos neg x T P hc hb ih =>
    have hL := hb.toRDemonicExec.frontier_le
    have hld := lift_eb (L_peak := L_peak) hbase hL rfl
      (loadCond_execBoundedExact φ (layout_at hoff hfit hbase hL) t x.toData (door := door))
    have hcs := lift_eb (L_peak := L_peak) hbase hL rfl
      (clearScratch_execBoundedExact (B := B) (w' := w) (L' := targetBound base slots x.frontier)
        x.toData (base := base) (off := off) (slots := slots) (door := door)
        (v0 := x.regs (condRegs t).1) (v1 := x.regs (condRegs t).2))
    exact ⟨(hld.seq_eq (RDemonicExec.branch_pos ((condOp_holdsR base off slots door t x).mpr hc)
      (hcs.seq_eq (ih hbase).1))).mono (by simp [dilation]; omega) fun _ h => h,
      (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  | @branch_neg t pos neg x T P hc hb ih =>
    have hL := hb.toRDemonicExec.frontier_le
    have hld := lift_eb (L_peak := L_peak) hbase hL rfl
      (loadCond_execBoundedExact φ (layout_at hoff hfit hbase hL) t x.toData (door := door))
    have hcs := lift_eb (L_peak := L_peak) hbase hL rfl
      (clearScratch_execBoundedExact (B := B) (w' := w) (L' := targetBound base slots x.frontier)
        x.toData (base := base) (off := off) (slots := slots) (door := door)
        (v0 := x.regs (condRegs t).1) (v1 := x.regs (condRegs t).2))
    exact ⟨(hld.seq_eq (RDemonicExec.branch_neg (mt (condOp_holdsR base off slots door t x).mp hc)
      (hcs.seq_eq (ih hbase).1))).mono (by simp [dilation]; omega) fun _ h => h,
      (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  | @loop_exit t body x P hL hc hp =>
    have hin : RDemonicExec w (L_peak + slots)
        (.loop (condOp t) (compileLoopBody φ off t (compileRCode φ off slots body)))
        (embRCond base off slots door t x) 2
        (fun z => ∃ y, P y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧
          z = embRCond base off slots door t y) :=
      RDemonicExec.loop_exit (by simp only [embRCond_frontier]; omega)
        (mt (condOp_holdsR base off slots door t x).mp hc) ⟨x, hp, hbase, hL, rfl⟩
    refine ⟨wrapLoop hbase hL (by decide) hin, ?_, (fun _ _ h => by cases h)⟩
    rintro t' body' heq; cases heq
    exact ⟨2, by decide, hin⟩
  | @loop_iter t body x T₁ T₂ Q P hc hb _ ihb ihl =>
    have hL := hb.toRDemonicExec.frontier_le
    have hcs := lift_eb (L_peak := L_peak) hbase hL rfl
      (clearScratch_execBoundedExact (B := B) (w' := w) (L' := targetBound base slots x.frontier)
        x.toData (base := base) (off := off) (slots := slots) (door := door)
        (v0 := x.regs (condRegs t).1) (v1 := x.regs (condRegs t).2))
    have hbody := hcs.seq_eq ((ihb hbase).1.seq fun z ⟨y, hyQ, hby, hLy, hz⟩ => by
      subst hz
      exact (lift_eb (L_peak := L_peak) hby hLy rfl (loadCond_execBoundedExact φ
        (layout_at hoff hfit hby hLy) t y.toData (door := door))).mono le_rfl
        fun _ hze => (⟨y, hyQ, hby, hLy, hze⟩ : ∃ y, Q y ∧ base ≤ y.frontier ∧
          y.frontier ≤ L_peak ∧ _ = embRCond base off slots door t y))
    have hin := RDemonicExec.loop_iter (T₂ := dilation * T₂ - 8)
      ((condOp_holdsR base off slots door t x).mpr hc) hbody fun z ⟨y, hyQ, hby, _, hz⟩ => by
        subst hz
        obtain ⟨T', hT', hl'⟩ := (ihl y hyQ hby).2.1 t body rfl
        exact hl'.mono (by omega) fun _ h => h
    have hbd : (2 + (dilation * T₁ + 6)) + 2 + (dilation * T₂ - 8) + 8 ≤
        dilation * (T₁ + 2 + T₂) := by simp [dilation]; omega
    refine ⟨wrapLoop hbase hL hbd hin, ?_, (fun _ _ h => by cases h)⟩
    rintro t' body' heq; cases heq
    exact ⟨_, hbd, hin⟩
  | @loopUntil_exit t body x P hL hc hp =>
    have hin : RDemonicExec w (L_peak + slots)
        (.loopUntil (condOp t) (compileLoopBody φ off t (compileRCode φ off slots body)))
        (embRCond base off slots door t x) 1
        (fun z => ∃ y, P y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧
          z = embRCond base off slots door t y) :=
      RDemonicExec.loopUntil_exit (by simp only [embRCond_frontier]; omega)
        ((condOp_holdsR base off slots door t x).mpr hc) ⟨x, hp, hbase, hL, rfl⟩
    refine ⟨wrapLoop hbase hL (by decide) hin, (fun _ _ h => by cases h), ?_⟩
    rintro t' body' heq; cases heq
    exact ⟨1, by decide, hin⟩
  | @loopUntil_iter t body x T₁ T₂ Q P hc hb _ ihb ihl =>
    have hL := hb.toRDemonicExec.frontier_le
    have hcs := lift_eb (L_peak := L_peak) hbase hL rfl
      (clearScratch_execBoundedExact (B := B) (w' := w) (L' := targetBound base slots x.frontier)
        x.toData (base := base) (off := off) (slots := slots) (door := door)
        (v0 := x.regs (condRegs t).1) (v1 := x.regs (condRegs t).2))
    have hbody := hcs.seq_eq ((ihb hbase).1.seq fun z ⟨y, hyQ, hby, hLy, hz⟩ => by
      subst hz
      exact (lift_eb (L_peak := L_peak) hby hLy rfl (loadCond_execBoundedExact φ
        (layout_at hoff hfit hby hLy) t y.toData (door := door))).mono le_rfl
        fun _ hze => (⟨y, hyQ, hby, hLy, hze⟩ : ∃ y, Q y ∧ base ≤ y.frontier ∧
          y.frontier ≤ L_peak ∧ _ = embRCond base off slots door t y))
    have hin := RDemonicExec.loopUntil_iter (T₂ := dilation * T₂ - 8)
      (mt (condOp_holdsR base off slots door t x).mp hc) hbody fun z ⟨y, hyQ, hby, _, hz⟩ => by
        subst hz
        obtain ⟨T', hT', hl'⟩ := (ihl y hyQ hby).2.2 t body rfl
        exact hl'.mono (by omega) fun _ h => h
    have hbd : (2 + (dilation * T₁ + 6)) + 2 + (dilation * T₂ - 8) + 8 ≤
        dilation * (T₁ + 2 + T₂) := by simp [dilation]; omega
    refine ⟨wrapLoop hbase hL hbd hin, (fun _ _ h => by cases h), ?_⟩
    rintro t' body' heq; cases heq
    exact ⟨_, hbd, hin⟩
  | @mono c x T₁ T₂ P Q _ hT hPQ ih =>
    obtain ⟨ho, hl, hlu⟩ := ih hbase
    have hlift : ∀ {g : RData r → RData 3} {z},
        (∃ y, P y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧ z = g y) →
        (∃ y, Q y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧ z = g y) :=
      fun ⟨y, hp, hb, hL, hz⟩ => ⟨y, hPQ y hp, hb, hL, hz⟩
    exact ⟨ho.mono (Nat.mul_le_mul_left _ hT) fun _ => hlift,
      fun t b heq => let ⟨T', hT', hd⟩ := hl t b heq
        ⟨T', hT'.trans (Nat.mul_le_mul_left _ hT), hd.mono le_rfl fun _ => hlift⟩,
      fun t b heq => let ⟨T', hT', hd⟩ := hlu t b heq
        ⟨T', hT'.trans (Nat.mul_le_mul_left _ hT), hd.mono le_rfl fun _ => hlift⟩⟩

/-- Lift a lower-bounded demonic execution `RDemonicExecAbove w base L_peak` to the `3`-register
compiled `RCode B 3`, scaling steps by `dilation = 14` and shifting resting and peak frontiers by
`+ slots`. -/
theorem compileRCode_rDemonicExecAbove {B : Basis} {r w base L_peak off slots door T : ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    {c : RCode B r} {x : RData r} {P : RData r → Prop}
    (h : RDemonicExecAbove w base L_peak c x T P) (hbase : base ≤ x.frontier) :
    RDemonicExec w (L_peak + slots) (compileRCode φ off slots c)
      (embR base off slots door x) (dilation * T)
      (fun z => ∃ y, P y ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak ∧
        z = embR base off slots door y) :=
  (compileRCode_demonic_full φ hArity hoff hfit h hbase).1

/-- Zero-overhead specialization of `compileRCode_rDemonicExecAbove` at `base = 0` for plain
`RDemonicExec`. -/
theorem compileRCode_rDemonicExec_base_zero {B : Basis} {r w L_peak off slots door T : ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    {c : RCode B r} {x : RData r} {P : RData r → Prop}
    (h : RDemonicExec w L_peak c x T P) :
    RDemonicExec w (L_peak + slots) (compileRCode φ off slots c)
      (embR 0 off slots door x) (dilation * T)
      (fun z => ∃ y, P y ∧ y.frontier ≤ L_peak ∧ z = embR 0 off slots door y) :=
  (compileRCode_rDemonicExecAbove φ hArity hoff hfit (.of_base_zero h) (Nat.zero_le _)).mono
    le_rfl fun _ ⟨y, hp, _, hL, hz⟩ => ⟨y, hp, hL, hz⟩

private theorem compileRCode_dist_full {B : Basis} {r w base L_peak off slots door : ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots)) :
    ∀ {L_p} (_hLp : L_p ≤ L_peak) {c : RCode B r} {x : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞},
      ExecRCodeDistAbove w base c x μ T L_p → base ≤ x.frontier →
      (ExecRCodeDist w (compileRCode φ off slots c) (embR base off slots door x)
        (μ.map (embR base off slots door)) ((dilation : ℝ≥0∞) * T) (L_peak + slots) ∧
        ∀ y ∈ μ.support, base ≤ y.frontier ∧ y.frontier ≤ L_p) ∧
      (∀ t body, c = .loop t body → ∃ T' : ℝ≥0∞, T' + 8 ≤ (dilation : ℝ≥0∞) * T ∧
        ExecRCodeDist w
          (.loop (condOp t) (compileLoopBody φ off t (compileRCode φ off slots body)))
          (embRCond base off slots door t x) (μ.map (embRCond base off slots door t)) T'
          (L_peak + slots)) ∧
      (∀ t body, c = .loopUntil t body → ∃ T' : ℝ≥0∞, T' + 8 ≤ (dilation : ℝ≥0∞) * T ∧
        ExecRCodeDist w
          (.loopUntil (condOp t) (compileLoopBody φ off t (compileRCode φ off slots body)))
          (embRCond base off slots door t x) (μ.map (embRCond base off slots door t)) T'
          (L_peak + slots)) := by
  classical
  let eR : RData r → RData 3 := embR base off slots door
  have heR_inj : Function.Injective eR := embR_injective hoff
  have wrapLoopD {t : Cond r} {loopC : RCode B 3} {x₀ : RData r} {μ₀ : PMF (RData r)}
      {L_p : ℕ} {T' T₀ : ℝ≥0∞} (hLp : L_p ≤ L_peak) (hb₀ : base ≤ x₀.frontier)
      (hL₀ : x₀.frontier ≤ L_p) (hT : T' + 8 ≤ (dilation : ℝ≥0∞) * T₀)
      (hsup : ∀ y ∈ μ₀.support, base ≤ y.frontier ∧ y.frontier ≤ L_p)
      (hl : ExecRCodeDist w loopC (embRCond base off slots door t x₀)
        (μ₀.map (embRCond base off slots door t)) T' (L_peak + slots)) :
      ExecRCodeDist w
        (.seq (RCode.ofCode (loadCond φ off t)) (.seq loopC (RCode.ofCode clearScratch)))
        (eR x₀) (μ₀.map eR) ((dilation : ℝ≥0∞) * T₀) (L_peak + slots) := by
    let eC := embRCond (r := r) base off slots door t
    have heC_inj : Function.Injective eC := embRCond_injective hoff t
    have hld := ExecRCodeDist.of_demonicExec (lift_eb (L_peak := L_peak) hb₀ (hL₀.trans hLp) rfl
      (loadCond_execBoundedExact φ (layout_at hoff hfit hb₀ (hL₀.trans hLp)) t x₀.toData
        (door := door)))
    let μcl := Function.extend eC (fun y => PMF.pure (eR y)) PMF.pure
    have hcl : ∀ z ∈ (μ₀.map eC).support,
        ExecRCodeDist (B := B) w (RCode.ofCode clearScratch) z (μcl z) (2 : ℝ≥0∞)
          (L_peak + slots) := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      obtain ⟨hby, hLy⟩ := hsup y hy
      rw [show μcl (eC y) = PMF.pure (eR y) from heC_inj.extend_apply ..]
      exact (ExecRCodeDist.of_demonicExec
        (lift_eb (L_peak := L_peak) hby (hLy.trans hLp) rfl
          (clearScratch_execBoundedExact (B := B) (w' := w)
            (L' := targetBound base slots y.frontier) y.toData (base := base) (off := off)
            (slots := slots) (door := door) (v0 := y.regs (condRegs t).1)
            (v1 := y.regs (condRegs t).2)))).congr_dist rfl (by norm_num)
    refine (hld.seq_pure (hl.seq_const hcl (fun _ _ => le_rfl))).congr_dist ?_ ?_
    · rw [PMF.bind_map, ← PMF.bind_pure_comp]
      exact pmf_bind_congr_supp _ _ _ fun y _ => by
        dsimp only [Function.comp_def, μcl]; exact heC_inj.extend_apply ..
    · refine le_trans ?_ hT
      have : (6 : ℝ≥0∞) + (T' + 2) = T' + 8 := by ring
      rw [Nat.cast_ofNat, this]
  intro L_p hLp c x μ T h hbase
  induction h with
  | @of_demonicExecAbove L_p n c x y hd =>
    obtain ⟨ho, hl, hlu⟩ := compileRCode_demonic_full φ hArity hoff hfit (door := door)
      (hd.mono_peak hLp) hbase
    obtain ⟨_, ⟨y', hy', hby', _, _⟩, _⟩ := ho.exists_post_frontier_le
    subst hy'
    have hLy' := (ExecRCodeDist.of_demonicExec hd.toRDemonicExec).post_frontier_le y' (by simp)
    refine ⟨⟨(ExecRCodeDist.of_demonicExec (ho.mono le_rfl fun _ ⟨_, heq, _, _, hz⟩ =>
        heq ▸ hz)).congr_dist (by simp [PMF.pure_map]) (by simp),
      fun z hz => by rw [PMF.mem_support_pure_iff] at hz; exact hz ▸ ⟨hby', hLy'⟩⟩, ?_, ?_⟩
    · intro t b heq
      obtain ⟨T', hT', hdl⟩ := hl t b heq
      exact ⟨T', by exact_mod_cast hT',
        (ExecRCodeDist.of_demonicExec (hdl.mono le_rfl fun _ ⟨_, he, _, _, hz⟩ =>
          he ▸ hz)).congr_dist (by simp [PMF.pure_map]) le_rfl⟩
    · intro t b heq
      obtain ⟨T', hT', hdl⟩ := hlu t b heq
      exact ⟨T', by exact_mod_cast hT',
        (ExecRCodeDist.of_demonicExec (hdl.mono le_rfl fun _ ⟨_, he, _, _, hz⟩ =>
          he ▸ hz)).congr_dist (by simp [PMF.pure_map]) le_rfl⟩
  | @rand L_p dst src x hL hf =>
    have hlay := layout_at hoff hfit hbase (hL.trans hLp)
    have h1 := ExecRCodeDist.of_demonicExec (lift_eb (L_peak := L_peak) hbase (hL.trans hLp) rfl
      (loadReg_r0_execBoundedExact φ hlay x.toData src (door := door) (v0 := 0) (v1 := 0)))
    have h2 := ExecRCodeDist.rand (B := B) (w := w) (L_peak := L_peak + slots) (dst := r0)
      (src := r0) (x := embRWith base off slots door (x.regs src) 0 x)
      (by simp only [embRWith_frontier]; omega) hf
    let step (v : ℕ) := embRWith base off slots door v 0 x
    have hstep_inj : Function.Injective step := fun v₁ v₂ heq => by
      have := congrArg (fun d : RData 3 => d.regs r0) heq
      simpa [step, embRWith, embWith, r0] using this
    let μ3 := Function.extend step (fun v => PMF.pure (eR (x.set dst v))) PMF.pure
    have h3 : ∀ z ∈ (((ProbComp.unifFin (x.regs src)).eval.map fun k =>
        (embRWith base off slots door (x.regs src) 0 x).set r0 k.val)).support,
        ExecRCodeDist w
          (.seq (RCode.ofCode (storeReg φ off dst r0 r1)) (RCode.ofCode clearScratch))
          z (μ3 z) (5 : ℝ≥0∞) (L_peak + slots) := by
      intro z hz
      obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      have hzk : (embRWith base off slots door (x.regs src) 0 x).set r0 k.val = step k.val :=
        RData.ext (funext fun i => by fin_cases i <;> rfl) rfl rfl
      rw [hzk, show μ3 (step k.val) = PMF.pure (eR (x.set dst k.val)) from
        hstep_inj.extend_apply ..]
      have hs := lift_eb (L_peak := L_peak) (y := x.set dst k.val) hbase (hL.trans hLp) rfl
        (storeReg_r0_execBoundedExact φ hlay x.toData dst (door := door) (v0 := k.val) (v1 := 0))
      have hc := lift_eb (L_peak := L_peak) (x := x.set dst k.val) (y := x.set dst k.val)
        hbase (hL.trans hLp) rfl
        (clearScratch_execBoundedExact (B := B) (w' := w) (L' := targetBound base slots x.frontier)
          (x.set dst k.val).toData (base := base) (off := off) (slots := slots) (door := door)
          (v0 := k.val) (v1 := base + off + dst.val))
      exact (ExecRCodeDist.of_demonicExec (hs.seq_eq hc)).congr_dist rfl (by norm_num)
    refine ⟨⟨(h1.seq_pure (h2.seq_const h3 (fun _ _ => le_rfl))).congr_dist ?_
        (by norm_num [dilation]), fun y hy => by
          obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy; exact ⟨hbase, hL⟩⟩,
      (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    rw [PMF.bind_map, ← PMF.bind_pure_comp, PMF.bind_map]
    refine pmf_bind_congr_supp _ _ _ fun k _ => ?_
    have hzk : (embRWith base off slots door (x.regs src) 0 x).set r0 k.val = step k.val :=
      RData.ext (funext fun i => by fin_cases i <;> rfl) rfl rfl
    simpa [hzk, Function.comp_def] using hstep_inj.extend_apply
      (fun v => PMF.pure (eR (x.set dst v))) PMF.pure k.val
  | mono _ hT ih =>
    obtain ⟨⟨ho, hs⟩, hl, hlu⟩ := ih hLp hbase
    have hm := mul_le_mul_right hT (dilation : ℝ≥0∞)
    exact ⟨⟨ho.mono hm, hs⟩,
      fun t b heq => let ⟨T', hT', hd⟩ := hl t b heq; ⟨T', hT'.trans hm, hd⟩,
      fun t b heq => let ⟨T', hT', hd⟩ := hlu t b heq; ⟨T', hT'.trans hm, hd⟩⟩
  | mono_peak hL _ ih =>
    obtain ⟨⟨ho, hs⟩, hl, hlu⟩ := ih (hL.trans hLp) hbase
    exact ⟨⟨ho, fun y hy => ⟨(hs y hy).1, (hs y hy).2.trans hL⟩⟩, hl, hlu⟩
  | @seq L_p c₁ c₂ x μ₁ μ₂ T₁ T₂ _ _ ih₁ ih₂ =>
    obtain ⟨hc₁, hs₁⟩ := (ih₁ hLp hbase).1
    let μ₂' := Function.extend eR (fun y => (μ₂ y).map eR) PMF.pure
    let T₂' := Function.extend eR (fun y => (dilation : ℝ≥0∞) * T₂ y) (fun _ => 0)
    have hstep : ∀ z ∈ (μ₁.map eR).support,
        ExecRCodeDist w (compileRCode φ off slots c₂) z (μ₂' z) (T₂' z) (L_peak + slots) :=
      fun z hz => by
        obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
        rw [show μ₂' (eR y) = (μ₂ y).map eR from heR_inj.extend_apply ..,
          show T₂' (eR y) = (dilation : ℝ≥0∞) * T₂ y from heR_inj.extend_apply ..]
        exact (ih₂ y hy hLp (hs₁ y hy).1).1.1
    refine ⟨⟨(hc₁.seq hstep).congr_dist ?_ ?_, fun z hz => by
      obtain ⟨y, hy, hyz⟩ := (PMF.mem_support_bind_iff ..).mp hz
      exact (ih₂ y hy hLp (hs₁ y hy).1).1.2 z hyz⟩,
      (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    · rw [PMF.bind_map, PMF.map_bind]
      exact pmf_bind_congr_supp _ _ _ fun y _ => by
        dsimp only [Function.comp_def, μ₂']; exact heR_inj.extend_apply ..
    · rw [Cslib.Probability.PMF.tsum_map_mul, mul_add]
      refine add_le_add le_rfl (le_of_eq ?_)
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun y => by
        rw [show T₂' (embR base off slots door y) = (dilation : ℝ≥0∞) * T₂ y from
          heR_inj.extend_apply ..]; ac_rfl
  | @branch_pos L_p t pos neg x μ T hc hb ih =>
    have hL := hb.toExecRCodeDist.frontier_le
    have hld := ExecRCodeDist.of_demonicExec (lift_eb (L_peak := L_peak) hbase (hL.trans hLp) rfl
      (loadCond_execBoundedExact φ (layout_at hoff hfit hbase (hL.trans hLp)) t x.toData
        (door := door)))
    have hcs := ExecRCodeDist.of_demonicExec (lift_eb (L_peak := L_peak) hbase (hL.trans hLp) rfl
      (clearScratch_execBoundedExact (B := B) (w' := w) (L' := targetBound base slots x.frontier)
        x.toData (base := base) (off := off) (slots := slots) (door := door)
        (v0 := x.regs (condRegs t).1) (v1 := x.regs (condRegs t).2)))
    obtain ⟨ho, hs⟩ := (ih hLp hbase).1
    refine ⟨⟨(hld.seq_pure ((hcs.seq_pure ho).branch_pos
        ((condOp_holdsR base off slots door t x).mpr hc))).mono ?_, hs⟩,
      (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    rw [mul_add, mul_one, Nat.cast_ofNat, Nat.cast_ofNat]
    have : (6 : ℝ≥0∞) + (2 + (dilation : ℝ≥0∞) * T + 1) = (dilation : ℝ≥0∞) * T + 9 := by ring
    rw [this]; exact add_le_add le_rfl (by norm_num [dilation])
  | @branch_neg L_p t pos neg x μ T hc hb ih =>
    have hL := hb.toExecRCodeDist.frontier_le
    have hld := ExecRCodeDist.of_demonicExec (lift_eb (L_peak := L_peak) hbase (hL.trans hLp) rfl
      (loadCond_execBoundedExact φ (layout_at hoff hfit hbase (hL.trans hLp)) t x.toData
        (door := door)))
    have hcs := ExecRCodeDist.of_demonicExec (lift_eb (L_peak := L_peak) hbase (hL.trans hLp) rfl
      (clearScratch_execBoundedExact (B := B) (w' := w) (L' := targetBound base slots x.frontier)
        x.toData (base := base) (off := off) (slots := slots) (door := door)
        (v0 := x.regs (condRegs t).1) (v1 := x.regs (condRegs t).2)))
    obtain ⟨ho, hs⟩ := (ih hLp hbase).1
    refine ⟨⟨(hld.seq_pure ((hcs.seq_pure ho).branch_neg
        (mt (condOp_holdsR base off slots door t x).mp hc))).mono ?_, hs⟩,
      (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    rw [mul_add, Nat.cast_ofNat, Nat.cast_ofNat]
    have : (6 : ℝ≥0∞) + (2 + (dilation : ℝ≥0∞) * T + 2) = (dilation : ℝ≥0∞) * T + 10 := by ring
    rw [this]; exact add_le_add le_rfl (by norm_num [dilation])
  | @loop_iter L_p t body x μ₁ μ₂ T₁ T₂ hc hb _ ihb ihl =>
    let eC := embRCond (r := r) base off slots door t
    have heC_inj : Function.Injective eC := embRCond_injective hoff t
    have hL := hb.toExecRCodeDist.frontier_le
    obtain ⟨hcb, hs₁⟩ := (ihb hLp hbase).1
    have hcs := ExecRCodeDist.of_demonicExec (lift_eb (L_peak := L_peak) hbase (hL.trans hLp) rfl
      (clearScratch_execBoundedExact (B := B) (w' := w) (L' := targetBound base slots x.frontier)
        x.toData (base := base) (off := off) (slots := slots) (door := door)
        (v0 := x.regs (condRegs t).1) (v1 := x.regs (condRegs t).2)))
    let μld := Function.extend eR (fun y => PMF.pure (eC y)) PMF.pure
    have hld_step : ∀ z ∈ (μ₁.map eR).support,
        ExecRCodeDist w (RCode.ofCode (loadCond φ off t)) z (μld z) (6 : ℝ≥0∞) (L_peak + slots) :=
      fun z hz => by
        obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
        obtain ⟨hby, hLy⟩ := hs₁ y hy
        rw [show μld (eR y) = PMF.pure (eC y) from heR_inj.extend_apply ..]
        exact (ExecRCodeDist.of_demonicExec
          (lift_eb (L_peak := L_peak) hby (hLy.trans hLp) rfl
            (loadCond_execBoundedExact φ (layout_at hoff hfit hby (hLy.trans hLp)) t y.toData
              (door := door)))).congr_dist rfl (by norm_num)
    have hbody : ExecRCodeDist w (compileLoopBody φ off t (compileRCode φ off slots body))
        (eC x) (μ₁.map eC) (2 + ((dilation : ℝ≥0∞) * T₁ + 6)) (L_peak + slots) :=
      (hcs.seq_pure (hcb.seq_const hld_step (fun _ _ => le_rfl))).congr_dist (by
        rw [PMF.bind_map, ← PMF.bind_pure_comp]
        exact pmf_bind_congr_supp _ _ _ fun y _ => by
          dsimp only [Function.comp_def, μld]; exact heR_inj.extend_apply ..) le_rfl
    let T2fun (y : RData r) : ℝ≥0∞ :=
      if hy : y ∈ μ₁.support then ((ihl y hy hLp (hs₁ y hy).1).2.1 t body rfl).choose else 0
    let μ₂' := Function.extend eC (fun y => (μ₂ y).map eC) PMF.pure
    let T₂' := Function.extend eC T2fun (fun _ => 0)
    have hstep : ∀ z ∈ (μ₁.map eC).support,
        ExecRCodeDist w
          (.loop (condOp t) (compileLoopBody φ off t (compileRCode φ off slots body)))
          z (μ₂' z) (T₂' z) (L_peak + slots) := fun z hz => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      rw [show μ₂' (eC y) = (μ₂ y).map eC from heC_inj.extend_apply ..,
        show T₂' (eC y) = T2fun y from heC_inj.extend_apply ..]
      simp only [T2fun, hy, ↓reduceDIte]
      exact ((ihl y hy hLp (hs₁ y hy).1).2.1 t body rfl).choose_spec.2
    have hbd : (2 + ((dilation : ℝ≥0∞) * T₁ + 6) + 2 + ∑' y, μ₁ y * T2fun y) + 8 ≤
        (dilation : ℝ≥0∞) * (T₁ + 2 + ∑' y, μ₁ y * T₂ y) := by
      have h8 : (∑' y, μ₁ y * (T2fun y + 8)) = (∑' y, μ₁ y * T2fun y) + 8 := by
        simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, μ₁.tsum_coe, one_mul]
      have hle_sum : ∑' y, μ₁ y * (T2fun y + 8) ≤ ∑' y, μ₁ y * ((dilation : ℝ≥0∞) * T₂ y) :=
        tsum_le_tsum fun y => by
          by_cases hy : y ∈ μ₁.support
          · exact mul_le_mul_right (by simp only [T2fun, hy, ↓reduceDIte]; exact ((ihl y hy hLp
              (hs₁ y hy).1).2.1 t body rfl).choose_spec.1) _
          · simp [(PMF.apply_eq_zero_iff ..).mpr hy]
      rw [mul_add, mul_add, ← ENNReal.tsum_mul_left]
      calc (2 + ((dilation : ℝ≥0∞) * T₁ + 6) + 2 + ∑' y, μ₁ y * T2fun y) + 8
          = (dilation : ℝ≥0∞) * T₁ + 10 + ((∑' y, μ₁ y * T2fun y) + 8) := by ring
        _ = (dilation : ℝ≥0∞) * T₁ + 10 + ∑' y, μ₁ y * (T2fun y + 8) := by rw [h8]
        _ ≤ (dilation : ℝ≥0∞) * T₁ + (dilation : ℝ≥0∞) * 2 +
            ∑' y, (dilation : ℝ≥0∞) * (μ₁ y * T₂ y) :=
          add_le_add (add_le_add le_rfl (by norm_num [dilation])) (by
            refine hle_sum.trans_eq (tsum_congr fun y => by ac_rfl))
    have hin : ExecRCodeDist w
        (.loop (condOp t) (compileLoopBody φ off t (compileRCode φ off slots body)))
        (eC x) ((μ₁.bind μ₂).map eC)
        (2 + ((dilation : ℝ≥0∞) * T₁ + 6) + 2 + ∑' y, μ₁ y * T2fun y) (L_peak + slots) :=
      (hbody.loop_iter ((condOp_holdsR base off slots door t x).mpr hc) hstep).congr_dist (by
        rw [PMF.bind_map, PMF.map_bind]
        exact pmf_bind_congr_supp _ _ _ fun y _ => by
          dsimp only [Function.comp_def, μ₂']; exact heC_inj.extend_apply ..) (by
        rw [Cslib.Probability.PMF.tsum_map_mul]
        exact add_le_add le_rfl (le_of_eq (Cslib.Probability.PMF.tsum_mul_congr_support _
          fun y _ => heC_inj.extend_apply ..)))
    have hsup : ∀ z ∈ (μ₁.bind μ₂).support, base ≤ z.frontier ∧ z.frontier ≤ L_p := fun z hz => by
      obtain ⟨y, hy, hyz⟩ := (PMF.mem_support_bind_iff ..).mp hz
      exact (ihl y hy hLp (hs₁ y hy).1).1.2 z hyz
    refine ⟨⟨wrapLoopD hLp hbase hL hbd hsup hin, hsup⟩, ?_, (fun _ _ h => by cases h)⟩
    rintro t' body' heq; cases heq
    exact ⟨_, hbd, hin⟩
  | @loopUntil_iter L_p t body x μ₁ μ₂ T₁ T₂ hc hb _ ihb ihl =>
    let eC := embRCond (r := r) base off slots door t
    have heC_inj : Function.Injective eC := embRCond_injective hoff t
    have hL := hb.toExecRCodeDist.frontier_le
    obtain ⟨hcb, hs₁⟩ := (ihb hLp hbase).1
    have hcs := ExecRCodeDist.of_demonicExec (lift_eb (L_peak := L_peak) hbase (hL.trans hLp) rfl
      (clearScratch_execBoundedExact (B := B) (w' := w) (L' := targetBound base slots x.frontier)
        x.toData (base := base) (off := off) (slots := slots) (door := door)
        (v0 := x.regs (condRegs t).1) (v1 := x.regs (condRegs t).2)))
    let μld := Function.extend eR (fun y => PMF.pure (eC y)) PMF.pure
    have hld_step : ∀ z ∈ (μ₁.map eR).support,
        ExecRCodeDist w (RCode.ofCode (loadCond φ off t)) z (μld z) (6 : ℝ≥0∞) (L_peak + slots) :=
      fun z hz => by
        obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
        obtain ⟨hby, hLy⟩ := hs₁ y hy
        rw [show μld (eR y) = PMF.pure (eC y) from heR_inj.extend_apply ..]
        exact (ExecRCodeDist.of_demonicExec
          (lift_eb (L_peak := L_peak) hby (hLy.trans hLp) rfl
            (loadCond_execBoundedExact φ (layout_at hoff hfit hby (hLy.trans hLp)) t y.toData
              (door := door)))).congr_dist rfl (by norm_num)
    have hbody : ExecRCodeDist w (compileLoopBody φ off t (compileRCode φ off slots body))
        (eC x) (μ₁.map eC) (2 + ((dilation : ℝ≥0∞) * T₁ + 6)) (L_peak + slots) :=
      (hcs.seq_pure (hcb.seq_const hld_step (fun _ _ => le_rfl))).congr_dist (by
        rw [PMF.bind_map, ← PMF.bind_pure_comp]
        exact pmf_bind_congr_supp _ _ _ fun y _ => by
          dsimp only [Function.comp_def, μld]; exact heR_inj.extend_apply ..) le_rfl
    let T2fun (y : RData r) : ℝ≥0∞ :=
      if hy : y ∈ μ₁.support then ((ihl y hy hLp (hs₁ y hy).1).2.2 t body rfl).choose else 0
    let μ₂' := Function.extend eC (fun y => (μ₂ y).map eC) PMF.pure
    let T₂' := Function.extend eC T2fun (fun _ => 0)
    have hstep : ∀ z ∈ (μ₁.map eC).support,
        ExecRCodeDist w
          (.loopUntil (condOp t) (compileLoopBody φ off t (compileRCode φ off slots body)))
          z (μ₂' z) (T₂' z) (L_peak + slots) := fun z hz => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      rw [show μ₂' (eC y) = (μ₂ y).map eC from heC_inj.extend_apply ..,
        show T₂' (eC y) = T2fun y from heC_inj.extend_apply ..]
      simp only [T2fun, hy, ↓reduceDIte]
      exact ((ihl y hy hLp (hs₁ y hy).1).2.2 t body rfl).choose_spec.2
    have hbd : (2 + ((dilation : ℝ≥0∞) * T₁ + 6) + 2 + ∑' y, μ₁ y * T2fun y) + 8 ≤
        (dilation : ℝ≥0∞) * (T₁ + 2 + ∑' y, μ₁ y * T₂ y) := by
      have h8 : (∑' y, μ₁ y * (T2fun y + 8)) = (∑' y, μ₁ y * T2fun y) + 8 := by
        simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, μ₁.tsum_coe, one_mul]
      have hle_sum : ∑' y, μ₁ y * (T2fun y + 8) ≤ ∑' y, μ₁ y * ((dilation : ℝ≥0∞) * T₂ y) :=
        tsum_le_tsum fun y => by
          by_cases hy : y ∈ μ₁.support
          · exact mul_le_mul_right (by simp only [T2fun, hy, ↓reduceDIte]; exact ((ihl y hy hLp
              (hs₁ y hy).1).2.2 t body rfl).choose_spec.1) _
          · simp [(PMF.apply_eq_zero_iff ..).mpr hy]
      rw [mul_add, mul_add, ← ENNReal.tsum_mul_left]
      calc (2 + ((dilation : ℝ≥0∞) * T₁ + 6) + 2 + ∑' y, μ₁ y * T2fun y) + 8
          = (dilation : ℝ≥0∞) * T₁ + 10 + ((∑' y, μ₁ y * T2fun y) + 8) := by ring
        _ = (dilation : ℝ≥0∞) * T₁ + 10 + ∑' y, μ₁ y * (T2fun y + 8) := by rw [h8]
        _ ≤ (dilation : ℝ≥0∞) * T₁ + (dilation : ℝ≥0∞) * 2 +
            ∑' y, (dilation : ℝ≥0∞) * (μ₁ y * T₂ y) :=
          add_le_add (add_le_add le_rfl (by norm_num [dilation])) (by
            refine hle_sum.trans_eq (tsum_congr fun y => by ac_rfl))
    have hin : ExecRCodeDist w
        (.loopUntil (condOp t) (compileLoopBody φ off t (compileRCode φ off slots body)))
        (eC x) ((μ₁.bind μ₂).map eC)
        (2 + ((dilation : ℝ≥0∞) * T₁ + 6) + 2 + ∑' y, μ₁ y * T2fun y) (L_peak + slots) :=
      (hbody.loopUntil_iter (mt (condOp_holdsR base off slots door t x).mp hc) hstep).congr_dist
        (by
          rw [PMF.bind_map, PMF.map_bind]
          exact pmf_bind_congr_supp _ _ _ fun y _ => by
            dsimp only [Function.comp_def, μ₂']
            exact heC_inj.extend_apply ..)
        (by
          rw [Cslib.Probability.PMF.tsum_map_mul]
          exact add_le_add le_rfl (le_of_eq (Cslib.Probability.PMF.tsum_mul_congr_support _
            fun y _ => heC_inj.extend_apply ..)))
    have hsup : ∀ z ∈ (μ₁.bind μ₂).support, base ≤ z.frontier ∧ z.frontier ≤ L_p := fun z hz => by
      obtain ⟨y, hy, hyz⟩ := (PMF.mem_support_bind_iff ..).mp hz
      exact (ihl y hy hLp (hs₁ y hy).1).1.2 z hyz
    refine ⟨⟨wrapLoopD hLp hbase hL hbd hsup hin, hsup⟩, (fun _ _ h => by cases h), ?_⟩
    rintro t' body' heq; cases heq
    exact ⟨_, hbd, hin⟩
  | @loop_geometric L_p t body I Q μ_body T_body B_body p_exit x hp_pos hp_top
      hb hB hinv hp_exit hfr hx ih_body =>
    let eC := embRCond (r := r) base off slots door t
    have heC_inj : Function.Injective eC := embRCond_injective hoff t
    let Inv (z : RData r) : Prop := base ≤ z.frontier ∧ z.frontier ≤ L_p
    have hxL : x.frontier ≤ L_p :=
      hx.elim (fun ⟨hc, hI⟩ => (hb x hI hc).toExecRCodeDist.frontier_le)
        (fun ⟨hc, hQ⟩ => hfr x hc hQ)
    let μ' := Function.extend eC (fun z => (μ_body z).map eC) PMF.pure
    let T' := Function.extend eC (fun z => (dilation : ℝ≥0∞) * T_body z + 8) (fun _ => 0)
    have hInv : ∀ z, I z → t.Holds z.toData → Inv z → ∀ y ∈ (μ_body z).support, Inv y :=
      fun z hI hc hiz => (ih_body z hI hc hLp hiz.1).1.2
    obtain ⟨hinv', hp', hx', heq, hsup⟩ := loopExitRPMF_map_inv eC heC_inj Inv
      (condOp_holdsR base off slots door t) hp_pos hp_top
      (fun z => heC_inj.extend_apply ..) hinv hInv hp_exit hx ⟨hbase, hxL⟩
    have hbody' : ∀ z', (∃ z, z' = eC z ∧ I z ∧ Inv z) → (condOp t).Holds z'.toData →
        ExecRCodeDist w (compileLoopBody φ off t (compileRCode φ off slots body))
          z' (μ' z') (T' z') (L_peak + slots) := by
      rintro _ ⟨z, rfl, hIz, hbz, hLz⟩ hcz
      have hcz₁ := (condOp_holdsR base off slots door t z).mp hcz
      obtain ⟨hcb, hsb⟩ := (ih_body z hIz hcz₁ hLp hbz).1
      rw [show μ' (eC z) = (μ_body z).map eC from heC_inj.extend_apply ..,
        show T' (eC z) = (dilation : ℝ≥0∞) * T_body z + 8 from heC_inj.extend_apply ..]
      have hcs := ExecRCodeDist.of_demonicExec (lift_eb (L_peak := L_peak) hbz (hLz.trans hLp) rfl
        (clearScratch_execBoundedExact (B := B) (w' := w) (L' := targetBound base slots z.frontier)
          z.toData (base := base) (off := off) (slots := slots) (door := door)
          (v0 := z.regs (condRegs t).1) (v1 := z.regs (condRegs t).2)))
      let μld := Function.extend eR (fun y => PMF.pure (eC y)) PMF.pure
      have hld_step : ∀ u ∈ ((μ_body z).map eR).support,
          ExecRCodeDist w (RCode.ofCode (loadCond φ off t)) u (μld u) (6 : ℝ≥0∞)
            (L_peak + slots) := fun u hu => by
        obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
        obtain ⟨hby, hLy⟩ := hsb y hy
        rw [show μld (eR y) = PMF.pure (eC y) from heR_inj.extend_apply ..]
        exact (ExecRCodeDist.of_demonicExec
          (lift_eb (L_peak := L_peak) hby (hLy.trans hLp) rfl
            (loadCond_execBoundedExact φ (layout_at hoff hfit hby (hLy.trans hLp)) t y.toData
              (door := door)))).congr_dist rfl (by norm_num)
      exact (hcs.seq_pure (hcb.seq_const hld_step (fun _ _ => le_rfl))).congr_dist (by
        rw [PMF.bind_map, ← PMF.bind_pure_comp]
        exact pmf_bind_congr_supp _ _ _ fun y _ => by
          dsimp only [Function.comp_def, μld]; exact heR_inj.extend_apply ..)
        (le_of_eq (by rw [Nat.cast_ofNat]; ring))
    have hB' : ∀ z', (∃ z, z' = eC z ∧ I z ∧ Inv z) → (condOp t).Holds z'.toData →
        T' z' ≤ (dilation : ℝ≥0∞) * B_body + 8 := by
      rintro _ ⟨z, rfl, hIz, _⟩ hcz
      rw [show T' (eC z) = (dilation : ℝ≥0∞) * T_body z + 8 from heC_inj.extend_apply ..]
      exact add_le_add (mul_le_mul_right (hB z hIz ((condOp_holdsR base off slots door t z).mp hcz))
        _) le_rfl
    have hfr' : ∀ z', ¬(condOp t).Holds z'.toData → (∃ z, z' = eC z ∧ Q z ∧ Inv z) →
        z'.frontier ≤ L_peak + slots := by
      rintro _ _ ⟨z, rfl, _, _, hLz⟩
      simp only [eC, embRCond_frontier]; omega
    have hin := heq ▸ ExecRCodeDist.loop_geometric _ _ hp_pos hp_top hbody' hB' hinv' hp' hfr' hx'
    refine ⟨⟨wrapLoopD hLp hbase hxL mul_geom_bound_le hsup hin, hsup⟩, ?_,
      (fun _ _ h => by cases h)⟩
    rintro t' body' heq; cases heq
    exact ⟨_, mul_geom_bound_le, hin⟩

/-- Lift a lower-bounded distributional execution `ExecRCodeDistAbove w base` to `compileRCode`,
preserving the exact output distribution (under `embR`), scaling expected steps by `dilation = 14`,
and shifting resting and peak frontiers by `+ slots`. -/
theorem compileRCode_execRCodeDistAbove {B : Basis} {r w base L_peak off slots door : ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    {c : RCode B r} {x : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞}
    (h : ExecRCodeDistAbove w base c x μ T L_peak) (hbase : base ≤ x.frontier) :
    ExecRCodeDist w (compileRCode φ off slots c) (embR base off slots door x)
      (μ.map (embR base off slots door)) ((dilation : ℝ≥0∞) * T) (L_peak + slots) ∧
      ∀ y ∈ μ.support, base ≤ y.frontier ∧ y.frontier ≤ L_peak :=
  (compileRCode_dist_full φ hArity hoff hfit le_rfl h hbase).1

/-- Zero-overhead specialization of `compileRCode_execRCodeDistAbove` at `base = 0` for plain
`ExecRCodeDist`. -/
theorem compileRCode_execRCodeDist_base_zero {B : Basis} {r w L_peak off slots door : ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    {c : RCode B r} {x : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞}
    (h : ExecRCodeDist w c x μ T L_peak) :
    ExecRCodeDist w (compileRCode φ off slots c) (embR 0 off slots door x)
      (μ.map (embR 0 off slots door)) ((dilation : ℝ≥0∞) * T) (L_peak + slots) :=
  (compileRCode_execRCodeDistAbove φ hArity hoff hfit (.of_base_zero h) (Nat.zero_le _)).1

/-- Flat compiled `RProgram` corollary at `base = 0` via `ExecRCodeDist.toExecRProgramDist`. -/
theorem compileRCode_toExecRProgramDist_base_zero {B : Basis} {r w L_peak off slots door : ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hoff : off + r ≤ slots) (hfit : Fits w (L_peak + slots))
    {c : RCode B r} (out : Fin 3) {x : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞}
    (h : ExecRCodeDist w c x μ T L_peak) :
    ExecRProgramDist w ((compileRCode φ off slots c).program out) out
      (embR 0 off slots door x) (μ.map (embR 0 off slots door))
      ((dilation : ℝ≥0∞) * T + 1) (L_peak + slots) :=
  (compileRCode_execRCodeDist_base_zero φ hArity hoff hfit h).toExecRProgramDist out

end Cslib.WordRAM.Resizable.RegisterReduce
