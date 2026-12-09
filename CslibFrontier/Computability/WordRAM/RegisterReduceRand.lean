/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.RegisterReduce
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
import CslibFrontier.Foundations.Relation.RelatesWithinSteps
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases

/-!
# Randomized lifting for the word-RAM three-register reduction

Companion randomized correctness layer for `CslibFrontier.Computability.WordRAM.RegisterReduce`.

Because clearing scratch registers `r0` and `r1` at every compiled instruction boundary makes `emb`
a deterministic injection `Data r → Data 3`, the unchanged compiler from `RegisterReduce` satisfies:
* `Cslib.WordRAM.RegisterReduce.compileCode_execRandBounded`: finite structured randomized runs
  preserve the literal `ProbComp` output-state tree (zero extra `Instr.rand` draws), target address
  frontier `targetBound base slots L`, and expected step count scaled by at most `dilation = 14`.
* `Cslib.WordRAM.RegisterReduce.ExecCodeDistBounded` and
  `Cslib.WordRAM.RegisterReduce.compileCode_execCodeDistBounded`: access-bounded compositional
  distributional lifting (including unbounded `loop_geometric`, non-vacuous for any `L ≤ 2 ^ w`),
  carrying the explicit target frontier `targetBound base slots L` (`= L + slots` when `base ≤ L`
  via `targetBound_eq_add_of_le`), plus unbounded projections `compileCode_execCodeDist` and
  `compileCode_execCodeDist_succ_width`. Kept in this module rather than `Randomized.Expected`
  because `ExecRandBounded` lives in `Resizable.Randomized`.
* `Cslib.WordRAM.RegisterReduce.reduceProgram_iSup_halted_eq`,
  `Cslib.WordRAM.RegisterReduce.reduceProgram_almostSurelyHalts`,
  `Cslib.WordRAM.RegisterReduce.reduceProgram_expectedTime_le`, and no-headroom corollaries
  `reduceProgram_expectedTime_le_of_bitSpace` / `reduceProgram_expectedTime_le_succ_width`: flat
  randomized halting-event probability equality and `expectedTime ≤ 14 * T + 6` (scoped to source
  headroom, time, fault-freeness, and decoded halting-event preservation under `evalRand`).

The private loop-transport helpers `loopIterPMF_emb` and `loopExitPMF_emb` are kept local to this
module.
-/

public section

namespace Cslib.WordRAM.RegisterReduce

open Cslib.WordRAM
open Cslib.WordRAM.FourRussians
open Cslib.WordRAM.Resizable
open Cslib.Probability
open scoped ENNReal

section CompileRand

variable {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B)

/-! ## §1. Structured randomized execution lifting -/

private theorem execRand_seq_pure {w' L' n₁ : ℕ} {c₁ c₂ : Code B 3} {x y : Data 3}
    {m₂ : ProbComp (Data 3 × ℕ)} (h₁ : ExecBoundedExact w' L' c₁ x y n₁)
    (h₂ : ExecRandBounded w' L' c₂ y m₂) :
    ExecRandBounded w' L' (.seq c₁ c₂) x ((fun p => (p.1, n₁ + p.2)) <$> m₂) := by
  have h := Cslib.Program.ExecRand.seq (m₂ := fun _ => m₂)
    (ExecRandBounded.of_execBoundedExact h₁) fun z hz => by
      cases OracleComp.eq_of_mem_supportWith_pure hz
      exact h₂
  simpa [map_eq_bind_pure_comp, bind_assoc] using h

private theorem execRand_support_fst {α β : Type} {m : ProbComp (α × ℕ)} {m' : ProbComp (β × ℕ)}
    {f : α → β} (hf : Prod.fst <$> m' = (f ∘ Prod.fst) <$> m) {z : β × ℕ} (hz : z ∈ m'.support) :
    ∃ u ∈ m.support, z.1 = f u.1 := by
  have hz' : z.1 ∈ (Prod.fst <$> m').support :=
    OracleComp.mem_supportWith_map_iff.mpr ⟨z, hz, rfl⟩
  rw [hf, OracleComp.mem_supportWith_map_iff] at hz'
  obtain ⟨u, hu, heq⟩ := hz'
  exact ⟨u, hu, heq.symm⟩

private theorem execRand_post_det {w' L' base off slots k : ℕ} {A B' : Data r → Data 3}
    (hA : ∀ x, decode base off slots (A x) = x) {c₁ c₂ : Code B 3} {x' : Data 3}
    {m : ProbComp (Data r × ℕ)} {m' : ProbComp (Data 3 × ℕ)}
    (h₁ : ExecRandBounded w' L' c₁ x' m') (hf : Prod.fst <$> m' = (A ∘ Prod.fst) <$> m)
    (h₂ : ∀ y, ExecBoundedExact w' L' c₂ (A y) (B' y) k) :
    ∃ m'', ExecRandBounded w' L' (.seq c₁ c₂) x' m'' ∧
      Prod.fst <$> m'' = (B' ∘ Prod.fst) <$> m ∧
      ProbComp.expect m'' (fun z => (z.2 : ℝ≥0∞)) =
        ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) + k := by
  have hseq := Cslib.Program.ExecRand.seq (m₂ := fun z => pure (B' (decode base off slots z), k))
    h₁ fun z hz => by
      obtain ⟨u, _, hu⟩ := execRand_support_fst hf hz
      rw [hu, hA]
      exact ExecRandBounded.of_execBoundedExact (h₂ u.1)
  refine ⟨_, hseq, ?_, ?_⟩
  · have h1 : Prod.fst <$> (do
        let a ← m'
        let b ← pure (B' (decode base off slots a.1), k)
        pure (b.1, a.2 + b.2)) = (B' ∘ decode base off slots) <$> (Prod.fst <$> m') := by
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    rw [h1, hf]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, hA]
  · simp only [pure_bind, ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_add,
      ProbComp.expect_add, ProbComp.expect_const]

private theorem execRand_bind_lift {w' L' base off slots extra : ℕ} {A B' : Data r → Data 3}
    (hA : ∀ x, decode base off slots (A x) = x) {c₂ : Code B 3}
    {m₁ : ProbComp (Data r × ℕ)} {m₁' : ProbComp (Data 3 × ℕ)}
    {m₂ : Data r → ProbComp (Data r × ℕ)}
    (hf₁ : Prod.fst <$> m₁' = (A ∘ Prod.fst) <$> m₁)
    (ih₂ : ∀ z ∈ m₁.support, ∃ m₂', ExecRandBounded w' L' c₂ (A z.1) m₂' ∧
      Prod.fst <$> m₂' = (B' ∘ Prod.fst) <$> m₂ z.1 ∧
      ProbComp.expect m₂' (fun p => (p.2 : ℝ≥0∞)) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect (m₂ z.1) (fun p => (p.2 : ℝ≥0∞))) :
    ∃ f₂ : Data 3 → ProbComp (Data 3 × ℕ),
      (∀ z ∈ m₁'.support, ExecRandBounded w' L' c₂ z.1 (f₂ z.1)) ∧
      Prod.fst <$> (do let a ← m₁'; let b ← f₂ a.1; pure (b.1, a.2 + b.2 + extra)) =
        (B' ∘ Prod.fst) <$> (do let a ← m₁; let b ← m₂ a.1; pure (b.1, a.2 + b.2 + extra)) ∧
      ProbComp.expect (do let a ← m₁'; let b ← f₂ a.1; pure (b.1, a.2 + b.2 + extra))
          (fun p => (p.2 : ℝ≥0∞)) ≤
        ProbComp.expect m₁' (fun p => (p.2 : ℝ≥0∞)) + extra +
          (dilation : ℝ≥0∞) * ProbComp.expect m₁
            (fun a => ProbComp.expect (m₂ a.1) (fun p => (p.2 : ℝ≥0∞))) := by
  classical
  let f₂ (z : Data 3) : ProbComp (Data 3 × ℕ) :=
    if hm : ∃ n0, (decode base off slots z, n0) ∈ m₁.support then
      (ih₂ _ hm.choose_spec).choose
    else pure (z, 0)
  have hspec (u : Data r × ℕ) (hu : u ∈ m₁.support) :
      ExecRandBounded w' L' c₂ (A u.1) (f₂ (A u.1)) ∧
      Prod.fst <$> f₂ (A u.1) = (B' ∘ Prod.fst) <$> m₂ u.1 ∧
      ProbComp.expect (f₂ (A u.1)) (fun p => (p.2 : ℝ≥0∞)) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect (m₂ u.1) (fun p => (p.2 : ℝ≥0∞)) := by
    have hm : ∃ n0, (decode base off slots (A u.1), n0) ∈ m₁.support := ⟨u.2, by rwa [hA]⟩
    simp only [f₂, hm, ↓reduceDIte]
    simpa only [hA] using (ih₂ _ hm.choose_spec).choose_spec
  refine ⟨f₂, fun z hz => ?_, ?_, ?_⟩
  · obtain ⟨u, hu, heq⟩ := execRand_support_fst hf₁ hz
    exact heq ▸ (hspec u hu).1
  · have hl : Prod.fst <$> (do let a ← m₁'; let b ← f₂ a.1; pure (b.1, a.2 + b.2 + extra)) =
        (Prod.fst <$> m₁') >>= fun z => Prod.fst <$> f₂ z := by
      simp [map_eq_bind_pure_comp, bind_assoc]
    rw [hl, hf₁]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    exact OracleComp.bind_congr_on_support fun u hu => by
      have h := (hspec u hu).2.1
      simp only [map_eq_bind_pure_comp, Function.comp_def] at h ⊢
      exact h
  · simp only [ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_add, ProbComp.expect_add,
      ProbComp.expect_const]
    have hex : ProbComp.expect m₁' (fun a => ProbComp.expect (f₂ a.1) (fun p => (p.2 : ℝ≥0∞))) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect m₁
          (fun a => ProbComp.expect (m₂ a.1) (fun p => (p.2 : ℝ≥0∞))) := by
      rw [(ProbComp.expect_map (m := m₁') Prod.fst
        (fun z => ProbComp.expect (f₂ z) (fun p => (p.2 : ℝ≥0∞)))).symm,
        hf₁, ProbComp.expect_map, ← ProbComp.expect_mul_left]
      exact ProbComp.expect_mono_on_support fun u hu => (hspec u hu).2.2
    calc _ = ProbComp.expect m₁' (fun p => (p.2 : ℝ≥0∞)) + extra +
              ProbComp.expect m₁' (fun a => ProbComp.expect (f₂ a.1) (fun p => (p.2 : ℝ≥0∞))) := by
            ring
      _ ≤ _ := add_le_add_right hex _

private theorem execRand_branch_lift {subWidth : Bool} {w base off slots door L cost : ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) (t : Cond r)
    (p' q' arm' : Code B 3) (a : Data r) (m0 : ProbComp (Data r × ℕ))
    (m0' : ProbComp (Data 3 × ℕ)) (hcost : cost = 1 ∨ cost = 2)
    (hm0' : ExecRandBounded (targetWidth subWidth w) (targetBound base slots L) arm'
      (emb base off slots door a) m0')
    (hf0 : Prod.fst <$> m0' = (emb base off slots door ∘ Prod.fst) <$> m0)
    (he0 : ProbComp.expect m0' (fun z => (z.2 : ℝ≥0∞)) ≤
      (dilation : ℝ≥0∞) * ProbComp.expect m0 (fun z => (z.2 : ℝ≥0∞)))
    (hbr : ∀ {m : ProbComp (Data 3 × ℕ)},
      ExecRandBounded (targetWidth subWidth w) (targetBound base slots L)
        (.seq clearScratch arm') (embCond base off slots door t a) m →
      ExecRandBounded (targetWidth subWidth w) (targetBound base slots L)
        (.branch (condOp t) (.seq clearScratch p') (.seq clearScratch q'))
        (embCond base off slots door t a) ((fun p => (p.1, p.2 + cost)) <$> m)) :
    ∃ m', ExecRandBounded (targetWidth subWidth w) (targetBound base slots L)
      (.seq (loadCond φ off t)
        (.branch (condOp t) (.seq clearScratch p') (.seq clearScratch q')))
      (emb base off slots door a) m' ∧
      Prod.fst <$> m' = (emb base off slots door ∘ Prod.fst) <$>
        ((fun p => (p.1, p.2 + cost)) <$> m0) ∧
      ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect ((fun p => (p.1, p.2 + cost)) <$> m0)
          (fun z => (z.2 : ℝ≥0∞)) := by
  refine ⟨_, execRand_seq_pure (loadCond_execBoundedExact φ hlay t a)
    (hbr (execRand_seq_pure (clearScratch_execBoundedExact a) hm0')), ?_, ?_⟩
  · simp only [map_eq_bind_pure_comp, bind_assoc] at hf0 ⊢
    exact hf0
  · simp only [ProbComp.expect_map, Nat.cast_add, ProbComp.expect_add, ProbComp.expect_const]
    have hc : (6 : ℝ≥0∞) + 2 + cost ≤ (dilation : ℝ≥0∞) * cost := by
      rcases hcost with rfl | rfl <;> norm_num [dilation]
    calc _ = ProbComp.expect m0' (fun z => (z.2 : ℝ≥0∞)) + (6 + 2 + cost) := by ring
      _ ≤ (dilation : ℝ≥0∞) * ProbComp.expect m0 (fun z => (z.2 : ℝ≥0∞)) +
          (dilation : ℝ≥0∞) * cost := add_le_add he0 hc
      _ = _ := by ring

private theorem compileRand_execRandBounded {subWidth : Bool} {w base off slots door L : ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) (x : Data r)
    (dst src : Fin r) (hfit : Fits w (x.regs src)) :
    ExecRandBounded (targetWidth subWidth w) (targetBound base slots L)
      (compileRand φ off dst src) (emb base off slots door x)
      ((fun k => (emb base off slots door (x.set dst k.val), 9)) <$>
        ProbComp.unifFin (x.regs src)) := by
  let w' := targetWidth subWidth w
  let L' := targetBound base slots L
  have h2 : ExecRandBounded (B := B) w' L' (.rand r0 r0)
      (embWith base off slots door (x.regs src) 0 x)
      ((fun k => (embWith base off slots door k.val 0 x, 1)) <$>
        ProbComp.unifFin (x.regs src)) := by
    simpa [embWith, ← bind_pure_comp] using
      Cslib.Program.ExecRand.op (I := boundedInstructionSet w' L' B 3)
        (evalRand := evalBoundedRandOp w' L') (o := .inr (r0, r0))
        (x := embWith base off slots door (x.regs src) 0 x)
        (m := (fun k => embWith base off slots door k.val 0 x) <$> ProbComp.unifFin (x.regs src))
        (by
          change (if Fits w' (x.regs src) then some ((fun k => (embWith base off slots door
            (x.regs src) 0 x).set r0 k.val) <$> ProbComp.unifFin (x.regs src)) else none) = _
          rw [ite_eq_left_iff.mpr fun h =>
            absurd (fits_targetWidth (subWidth := subWidth) hfit) h]
          simp only [set_embWith_r0])
  have h23 := Cslib.Program.ExecRand.seq (c₂ := .seq (storeReg φ off dst r0 r1) clearScratch)
    (m₂ := fun z : Data 3 => pure (emb base off slots door (x.set dst (z.regs r0)), 5))
    h2 fun z hz => by
      obtain ⟨k, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
      exact ExecRandBounded.of_execBoundedExact (storeAndClear_exec φ hlay x dst)
  have h123 := execRand_seq_pure (loadReg_r0_execBoundedExact φ hlay x src (v0 := 0) (v1 := 0)) h23
  refine Eq.mp (congrArg _ ?_) h123
  simp [map_eq_bind_pure_comp, bind_assoc, embWith]

private theorem execRand_loopIter {subWidth : Bool} {w base off slots door L : ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {t : Cond r}
    {lc bc : Code B 3} {x : Data r} {mb : ProbComp (Data r × ℕ)} {mb' : ProbComp (Data 3 × ℕ)}
    {ml : Data r → ProbComp (Data r × ℕ)}
    (hbd : ExecRandBounded (targetWidth subWidth w) (targetBound base slots L) bc
      (emb base off slots door x) mb')
    (hfb : Prod.fst <$> mb' = (emb base off slots door ∘ Prod.fst) <$> mb)
    (heb : ProbComp.expect mb' (fun z => (z.2 : ℝ≥0∞)) ≤
      (dilation : ℝ≥0∞) * ProbComp.expect mb (fun z => (z.2 : ℝ≥0∞)))
    (ihl : ∀ z ∈ mb.support, ∃ ml',
      ExecRandBounded (targetWidth subWidth w) (targetBound base slots L) lc
        (embCond base off slots door t z.1) ml' ∧
      Prod.fst <$> ml' = (embCond base off slots door t ∘ Prod.fst) <$> ml z.1 ∧
      ProbComp.expect ml' (fun p => (p.2 : ℝ≥0∞)) + 8 ≤
        (dilation : ℝ≥0∞) * ProbComp.expect (ml z.1) (fun p => (p.2 : ℝ≥0∞)))
    (hmk : ∀ (mB' : ProbComp (Data 3 × ℕ)) (fL : Data 3 → ProbComp (Data 3 × ℕ)),
      ExecRandBounded (targetWidth subWidth w) (targetBound base slots L)
        (compiledLoopBody φ off t bc) (embCond base off slots door t x) mB' →
      (∀ z ∈ mB'.support,
        ExecRandBounded (targetWidth subWidth w) (targetBound base slots L) lc z.1 (fL z.1)) →
      ExecRandBounded (targetWidth subWidth w) (targetBound base slots L) lc
        (embCond base off slots door t x)
        (do let a ← mB'; let b ← fL a.1; pure (b.1, a.2 + b.2 + 2))) :
    ∃ m', ExecRandBounded (targetWidth subWidth w) (targetBound base slots L) lc
      (embCond base off slots door t x) m' ∧
      Prod.fst <$> m' = (embCond base off slots door t ∘ Prod.fst) <$>
        (do let a ← mb; let b ← ml a.1; pure (b.1, a.2 + b.2 + 2)) ∧
      ProbComp.expect m' (fun p => (p.2 : ℝ≥0∞)) + 8 ≤
        (dilation : ℝ≥0∞) * ProbComp.expect
          (do let a ← mb; let b ← ml a.1; pure (b.1, a.2 + b.2 + 2))
          (fun p => (p.2 : ℝ≥0∞)) := by
  obtain ⟨m2, hm2, hf2, hx2⟩ := execRand_post_det (decode_emb hlay.off_add_le) hbd hfb
    (fun y => loadCond_execBoundedExact φ hlay t y)
  have hB := execRand_seq_pure (clearScratch_execBoundedExact (B := B)
    (w' := targetWidth subWidth w) (L' := targetBound base slots L) (base := base) (off := off)
    (slots := slots) (door := door) (v0 := x.regs (condRegs t).1) (v1 := x.regs (condRegs t).2) x)
    hm2
  have hfB : Prod.fst <$> ((fun p => (p.1, 2 + p.2)) <$> m2) =
      (embCond base off slots door t ∘ Prod.fst) <$> mb := by
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def] at hf2 ⊢
    exact hf2
  obtain ⟨fL, hfs, hff, hfx⟩ := execRand_bind_lift (extra := 2) (A := embCond base off slots door t)
    (fun y => decode_embWith hlay.off_add_le y) hfB
    (fun z hz => let ⟨ml', h1, h2, h3⟩ := ihl z hz; ⟨ml', h1, h2, le_trans le_self_add h3⟩)
  refine ⟨_, hmk _ fL hB hfs, hff, ?_⟩
  simp only [ProbComp.expect_map, Nat.cast_add, Nat.cast_ofNat,
    ProbComp.expect_bind, ProbComp.expect_pure, ProbComp.expect_add, ProbComp.expect_const,
    hx2] at hfx ⊢
  calc _ ≤ ProbComp.expect mb' (fun z => (z.2 : ℝ≥0∞)) +
            (dilation : ℝ≥0∞) * ProbComp.expect mb
              (fun a => ProbComp.expect (ml a.1) (fun p => (p.2 : ℝ≥0∞))) + 18 := by
          have := add_le_add hfx (le_refl (8 : ℝ≥0∞))
          convert this using 1
          ring
    _ ≤ (dilation : ℝ≥0∞) * ProbComp.expect mb (fun z => (z.2 : ℝ≥0∞)) +
        (dilation : ℝ≥0∞) * ProbComp.expect mb
          (fun a => ProbComp.expect (ml a.1) (fun p => (p.2 : ℝ≥0∞))) +
        (dilation : ℝ≥0∞) * 2 := by
          gcongr
          norm_num [dilation]
    _ = _ := by ring

private theorem compileCode_execRandBounded_full (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {subWidth : Bool} {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {c : Code B r} {x : Data r} {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w L c x m) :
    let w' := targetWidth subWidth w
    let L' := targetBound base slots L
    let E := emb (r := r) base off slots door
    let EC (t : Cond r) := embCond (r := r) base off slots door t
    let lb (t : Cond r) (b : Code B r) :=
      compiledLoopBody φ off t (compileCode φ subWidth off slots b)
    (∃ m', ExecRandBounded w' L' (compileCode φ subWidth off slots c) (E x) m' ∧
      Prod.fst <$> m' = (E ∘ Prod.fst) <$> m ∧
      ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) ∧
    (∀ t b, c = .loop t b →
      ∃ m', ExecRandBounded w' L' (.loop (condOp t) (lb t b)) (EC t x) m' ∧
        Prod.fst <$> m' = (EC t ∘ Prod.fst) <$> m ∧
        ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) + 8 ≤
          (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) ∧
    (∀ t b, c = .loopUntil t b →
      ∃ m', ExecRandBounded w' L' (.loopUntil (condOp t) (lb t b)) (EC t x) m' ∧
        Prod.fst <$> m' = (EC t ∘ Prod.fst) <$> m ∧
        ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) + 8 ≤
          (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) := by
  let w' := targetWidth subWidth w
  let L' := targetBound base slots L
  let E := emb (r := r) base off slots door
  let EC (t : Cond r) := embCond (r := r) base off slots door t
  have wrapLoop {t : Cond r} {lc : Code B 3} {x : Data r} {m : ProbComp (Data r × ℕ)}
      {m' : ProbComp (Data 3 × ℕ)} (he : ExecRandBounded w' L' lc (EC t x) m')
      (hf : Prod.fst <$> m' = (EC t ∘ Prod.fst) <$> m)
      (hx : ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) + 8 ≤
        (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) :
      ∃ m'', ExecRandBounded w' L' (.seq (loadCond φ off t) (.seq lc clearScratch)) (E x) m'' ∧
        Prod.fst <$> m'' = (E ∘ Prod.fst) <$> m ∧
        ProbComp.expect m'' (fun z => (z.2 : ℝ≥0∞)) ≤
          (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) := by
    obtain ⟨m2, hm2, hf2, hx2⟩ := execRand_post_det (A := EC t)
      (fun y => decode_embWith hlay.off_add_le y) he hf (fun y => clearScratch_execBoundedExact y)
    refine ⟨_, execRand_seq_pure (loadCond_execBoundedExact φ hlay t x) hm2,
      by simp only [map_eq_bind_pure_comp, bind_assoc] at hf2 ⊢; exact hf2, ?_⟩
    simp only [ProbComp.expect_map, Nat.cast_add, ProbComp.expect_add, ProbComp.expect_const, hx2]
    exact le_trans (le_of_eq (by push_cast; ring)) hx
  induction h with
  | skip => exact ⟨⟨pure (E _, 0), .skip, by simp [E], by simp⟩, by simp, by simp⟩
  | op hb he =>
    obtain ⟨n', hn', he'⟩ := compileOp_execBoundedExact φ hArity hw hlay (door := door) hb he
    exact ⟨⟨pure (E _, n'), .of_execBoundedExact he', by simp [E],
      by simpa using Nat.cast_le (α := ℝ≥0∞).mpr hn'⟩, by simp, by simp⟩
  | @rand dst src a hfit =>
    exact ⟨⟨_, compileRand_execRandBounded φ hlay a dst src hfit,
      by simp [map_eq_bind_pure_comp, bind_assoc],
      by simp [ProbComp.expect_map, ProbComp.expect_const]; norm_num [dilation]⟩, by simp, by simp⟩
  | seq _ _ ih1 ih2 =>
    obtain ⟨m1', hm1', hf1, he1⟩ := ih1.1
    obtain ⟨f2, hfs, hff, hfx⟩ := execRand_bind_lift (extra := 0) (decode_emb hlay.off_add_le) hf1
      (fun z hz => (ih2 z hz).1)
    refine ⟨⟨_, .seq hm1' hfs, by simpa using hff, ?_⟩, by simp, by simp⟩
    simp only [Nat.cast_zero, add_zero, ProbComp.expect_bind, ProbComp.expect_pure,
      Nat.cast_add, ProbComp.expect_add, ProbComp.expect_const, mul_add] at hfx ⊢
    exact hfx.trans (add_le_add he1 le_rfl)
  | @branch_pos t p q a m0 ht _ ih =>
    obtain ⟨m0', hm0', hf0, he0⟩ := ih.1
    exact ⟨execRand_branch_lift φ hlay t (compileCode φ subWidth off slots p)
      (compileCode φ subWidth off slots q) _ a m0 m0' (Or.inl rfl) hm0' hf0 he0
      (Cslib.Program.ExecRand.branch_pos ((condOp_holds base off slots door t a).mpr ht)),
      by simp, by simp⟩
  | @branch_neg t p q a m0 ht _ ih =>
    obtain ⟨m0', hm0', hf0, he0⟩ := ih.1
    exact ⟨execRand_branch_lift φ hlay t (compileCode φ subWidth off slots p)
      (compileCode φ subWidth off slots q) _ a m0 m0' (Or.inr rfl) hm0' hf0 he0
      (Cslib.Program.ExecRand.branch_neg (mt (condOp_holds base off slots door t a).mp ht)),
      by simp, by simp⟩
  | @loop_exit t b a ht =>
    have hi : ExecRandBounded w' L'
        (.loop (condOp t) (compiledLoopBody φ off t
          (compileCode φ subWidth off slots b))) (EC t a) (pure (EC t a, 2)) :=
      .loop_exit (mt (condOp_holds base off slots door t a).mp ht)
    have hx : ProbComp.expect (pure (EC t a, (2 : ℕ))) (fun z => (z.2 : ℝ≥0∞)) + 8 ≤
        (dilation : ℝ≥0∞) * ProbComp.expect (pure (a, (2 : ℕ))) (fun z => (z.2 : ℝ≥0∞)) := by
      simp [dilation]
      norm_num
    exact ⟨wrapLoop hi (by simp) hx,
      fun _ _ hc => by cases hc; exact ⟨_, hi, by simp [EC], hx⟩, by simp⟩
  | @loop_iter t b a _ _ ht _ _ ihb ihl =>
    obtain ⟨mb', hmb', hfb, heb⟩ := ihb.1
    obtain ⟨m', hm', hf', he'⟩ := execRand_loopIter φ hlay hmb' hfb heb
      (fun z hz => (ihl z hz).2.1 t b rfl)
      (fun _ _ => Cslib.Program.ExecRand.loop_iter ((condOp_holds base off slots door t a).mpr ht))
    exact ⟨wrapLoop hm' hf' he', fun _ _ hc => by cases hc; exact ⟨m', hm', hf', he'⟩, by simp⟩
  | @loopUntil_exit t b a ht =>
    have hi : ExecRandBounded w' L'
        (.loopUntil (condOp t) (compiledLoopBody φ off t
          (compileCode φ subWidth off slots b))) (EC t a) (pure (EC t a, 1)) :=
      .loopUntil_exit ((condOp_holds base off slots door t a).mpr ht)
    have hx : ProbComp.expect (pure (EC t a, (1 : ℕ))) (fun z => (z.2 : ℝ≥0∞)) + 8 ≤
        (dilation : ℝ≥0∞) * ProbComp.expect (pure (a, (1 : ℕ))) (fun z => (z.2 : ℝ≥0∞)) := by
      simp [dilation]
      norm_num
    exact ⟨wrapLoop hi (by simp) hx, by simp,
      fun _ _ hc => by cases hc; exact ⟨_, hi, by simp [EC], hx⟩⟩
  | @loopUntil_iter t b a _ _ ht _ _ ihb ihl =>
    obtain ⟨mb', hmb', hfb, heb⟩ := ihb.1
    obtain ⟨m', hm', hf', he'⟩ := execRand_loopIter φ hlay hmb' hfb heb
      (fun z hz => (ihl z hz).2.2 t b rfl)
      (fun _ _ => Cslib.Program.ExecRand.loopUntil_iter
        (mt (condOp_holds base off slots door t a).mp ht))
    exact ⟨wrapLoop hm' hf' he', by simp, fun _ _ hc => by cases hc; exact ⟨m', hm', hf', he'⟩⟩

/-- Lift a finite structured randomized execution `ExecRandBounded` to `Code B 3`. The compiled
oracle computation preserves the exact output-state computation tree (`Prod.fst <$> m' =
(emb ∘ Prod.fst) <$> m`, issuing identical random draws with zero overhead in randomness), stays
within target address bound `targetBound base slots L`, and scales expected execution time by at
most `dilation = 14`. -/
theorem compileCode_execRandBounded (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {c : Code B r} {x : Data r} {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w L c x m) :
    ∃ m', ExecRandBounded (targetWidth subWidth w) (targetBound base slots L)
      (compileCode φ subWidth off slots c) (emb base off slots door x) m' ∧
      Prod.fst <$> m' = (emb base off slots door ∘ Prod.fst) <$> m ∧
      ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) :=
  (compileCode_execRandBounded_full φ hArity hw hlay h).1

private theorem execRandBounded_of_inv {w L : ℕ} (Inv : Data r → Prop)
    (hOp : ∀ (o : Op B r) x y, Inv x → o.eval w x = some y → o.BoundedAccess L x ∧ Inv y)
    (hRand : ∀ x (dst src : Fin r) v, Inv x → v ≤ x.regs src → Inv (x.set dst v))
    {c : Code B r} {x : Data r} {m : ProbComp (Data r × ℕ)} (hx : Inv x) (h : ExecRand w c x m) :
    ExecRandBounded w L c x m ∧ ∀ z ∈ m.support, Inv z.1 := by
  induction h with
  | skip => exact ⟨Cslib.Program.ExecRand.skip, fun _ hz => by supp_cases hz; exact hx⟩
  | @op op a y hy =>
    obtain ⟨hb, hyi⟩ := hOp op a y hx hy
    exact ⟨.op hb hy, fun _ hz => by supp_cases hz; exact hyi⟩
  | @rand dst src a hfit =>
    refine ⟨.rand hfit, fun z hz => ?_⟩
    obtain ⟨k, _, hk⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
    cases OracleComp.eq_of_mem_supportWith_pure hk
    exact hRand a dst src k.val hx (Nat.lt_succ_iff.mp k.isLt)
  | seq _ _ ih1 ih2 =>
    obtain ⟨h1, hi1⟩ := ih1 hx
    refine ⟨Cslib.Program.ExecRand.seq h1 fun z hz => (ih2 z hz (hi1 z hz)).1, fun z hz => ?_⟩
    obtain ⟨a, ha, hz'⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
    obtain ⟨b, hb, hz''⟩ := OracleComp.mem_supportWith_bind_iff.mp hz'
    cases OracleComp.eq_of_mem_supportWith_pure hz''
    exact (ih2 a ha (hi1 a ha)).2 b hb
  | branch_pos ht _ ih =>
    obtain ⟨h1, hi1⟩ := ih hx
    exact ⟨Cslib.Program.ExecRand.branch_pos ht h1, fun z hz => by
      obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
      exact hi1 u hu⟩
  | branch_neg ht _ ih =>
    obtain ⟨h1, hi1⟩ := ih hx
    exact ⟨Cslib.Program.ExecRand.branch_neg ht h1, fun z hz => by
      obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
      exact hi1 u hu⟩
  | loop_exit ht =>
    exact ⟨Cslib.Program.ExecRand.loop_exit ht, fun _ hz => by supp_cases hz; exact hx⟩
  | loop_iter ht _ _ ih1 ih2 =>
    obtain ⟨h1, hi1⟩ := ih1 hx
    refine ⟨Cslib.Program.ExecRand.loop_iter ht h1 fun z hz => (ih2 z hz (hi1 z hz)).1,
      fun z hz => ?_⟩
    obtain ⟨a, ha, hz'⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
    obtain ⟨b, hb, hz''⟩ := OracleComp.mem_supportWith_bind_iff.mp hz'
    cases OracleComp.eq_of_mem_supportWith_pure hz''
    exact (ih2 a ha (hi1 a ha)).2 b hb
  | loopUntil_exit ht =>
    exact ⟨Cslib.Program.ExecRand.loopUntil_exit ht, fun _ hz => by supp_cases hz; exact hx⟩
  | loopUntil_iter ht _ _ ih1 ih2 =>
    obtain ⟨h1, hi1⟩ := ih1 hx
    refine ⟨Cslib.Program.ExecRand.loopUntil_iter ht h1 fun z hz => (ih2 z hz (hi1 z hz)).1,
      fun z hz => ?_⟩
    obtain ⟨a, ha, hz'⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
    obtain ⟨b, hb, hz''⟩ := OracleComp.mem_supportWith_bind_iff.mp hz'
    cases OracleComp.eq_of_mem_supportWith_pure hz''
    exact (ih2 a ha (hi1 a ha)).2 b hb

/-- `ExecCodeDistBounded w L c x μ T`: access-bounded analogue of `ExecCodeDist` requiring every
load and store inside its base `ExecRandBounded w L` leaves to address memory strictly below `L`.
Kept here rather than in `Randomized.Expected` because `ExecRandBounded` is defined in
`Resizable.Randomized`, avoiding a new dependency edge from `Randomized.Expected` into `Resizable`.
-/
inductive ExecCodeDistBounded {B : Basis} {r : ℕ} (w L : ℕ) :
    Code B r → Data r → PMF (Data r) → ℝ≥0∞ → Prop where
  | of_execRandBounded {c : Code B r} {x : Data r} {m : ProbComp (Data r × ℕ)} :
      ExecRandBounded w L c x m →
      ExecCodeDistBounded w L c x (Prod.fst <$> m).eval (ProbComp.expect m fun z => (z.2 : ℝ≥0∞))
  | mono {c : Code B r} {x : Data r} {μ : PMF (Data r)} {T T' : ℝ≥0∞} :
      ExecCodeDistBounded w L c x μ T → T ≤ T' → ExecCodeDistBounded w L c x μ T'
  | seq {c₁ c₂ : Code B r} {x : Data r} {μ₁ : PMF (Data r)}
      {μ₂ : Data r → PMF (Data r)} {T₁ : ℝ≥0∞} {T₂ : Data r → ℝ≥0∞} :
      ExecCodeDistBounded w L c₁ x μ₁ T₁ →
      (∀ y ∈ μ₁.support, ExecCodeDistBounded w L c₂ y (μ₂ y) (T₂ y)) →
      ExecCodeDistBounded w L (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + ∑' y, μ₁ y * T₂ y)
  | branch_pos {cond : Cond r} {pos neg : Code B r} {x : Data r}
      {μ : PMF (Data r)} {T : ℝ≥0∞} :
      cond.Holds x → ExecCodeDistBounded w L pos x μ T →
      ExecCodeDistBounded w L (.branch cond pos neg) x μ (T + 1)
  | branch_neg {cond : Cond r} {pos neg : Code B r} {x : Data r}
      {μ : PMF (Data r)} {T : ℝ≥0∞} :
      ¬cond.Holds x → ExecCodeDistBounded w L neg x μ T →
      ExecCodeDistBounded w L (.branch cond pos neg) x μ (T + 2)
  | loop_iter {cond : Cond r} {body : Code B r} {x : Data r} {μb : PMF (Data r)}
      {μl : Data r → PMF (Data r)} {Tb : ℝ≥0∞} {Tl : Data r → ℝ≥0∞} :
      cond.Holds x →
      ExecCodeDistBounded w L body x μb Tb →
      (∀ y ∈ μb.support, ExecCodeDistBounded w L (.loop cond body) y (μl y) (Tl y)) →
      ExecCodeDistBounded w L (.loop cond body) x (μb.bind μl) (Tb + 2 + ∑' y, μb y * Tl y)
  | loop_geometric {cond : Cond r} {body : Code B r}
      (I Q : Data r → Prop) {μ_body : Data r → PMF (Data r)} {T_body : Data r → ℝ≥0∞}
      {B_body p_exit : ℝ≥0∞} {x : Data r} :
      0 < p_exit → p_exit ≠ ⊤ →
      (∀ z, I z → cond.Holds z → ExecCodeDistBounded w L body z (μ_body z) (T_body z)) →
      (∀ z, I z → cond.Holds z → T_body z ≤ B_body) →
      (∀ z, I z → cond.Holds z →
        ∀ y ∈ (μ_body z).support, LoopStateInv cond I Q y) →
      (∀ z, I z → cond.Holds z →
        p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y}) →
      LoopStateInv cond I Q x →
      ExecCodeDistBounded w L (.loop cond body) x (loopExitPMF cond μ_body x)
        ((B_body + 2) / p_exit + 2)

/-- Rewrite the output distribution and weaken the expected-time bound of `ExecCodeDistBounded`. -/
theorem ExecCodeDistBounded.congr_dist {B : Basis} {r w L : ℕ} {c : Code B r} {x : Data r}
    {μ μ' : PMF (Data r)} {T T' : ℝ≥0∞} (h : ExecCodeDistBounded w L c x μ T)
    (hμ : μ = μ') (hT : T ≤ T') : ExecCodeDistBounded w L c x μ' T' :=
  hμ ▸ h.mono hT

/-- Forget the address bound of an `ExecCodeDistBounded` derivation. -/
theorem ExecCodeDistBounded.toExecCodeDist {B : Basis} {r w L : ℕ} {c : Code B r} {x : Data r}
    {μ : PMF (Data r)} {T : ℝ≥0∞} (h : ExecCodeDistBounded w L c x μ T) :
    ExecCodeDist w c x μ T := by
  induction h with
  | of_execRandBounded hm => exact .of_execRand hm.toExecRand
  | mono _ hle ih => exact .mono ih hle
  | seq _ _ ih1 ih2 => exact .seq ih1 ih2
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_iter hc _ _ ih1 ih2 => exact .loop_iter hc ih1 ih2
  | loop_geometric I Q hp hpt _ hB hinv hpx hx ih =>
    exact .loop_geometric I Q hp hpt ih hB hinv hpx hx

/-- Lift an `ExecBoundedExact` deterministic derivation into `ExecCodeDistBounded`. -/
theorem ExecCodeDistBounded.of_execBoundedExact {B : Basis} {r w L : ℕ} {c : Code B r}
    {x y : Data r} {n : ℕ} (h : ExecBoundedExact w L c x y n) :
    ExecCodeDistBounded w L c x (PMF.pure y) (n : ℝ≥0∞) := by
  simpa [ProbComp.expect_pure, map_pure, ProbComp.eval_pure] using
    ExecCodeDistBounded.of_execRandBounded (ExecRandBounded.of_execBoundedExact h)

private theorem distBounded_seq_pure {w' L' : ℕ} {c₁ c₂ : Code B 3} {x y : Data 3}
    {μ₂ : PMF (Data 3)} {T₁ T₂ : ℝ≥0∞}
    (h₁ : ExecCodeDistBounded w' L' c₁ x (PMF.pure y) T₁)
    (h₂ : ExecCodeDistBounded w' L' c₂ y μ₂ T₂) :
    ExecCodeDistBounded w' L' (.seq c₁ c₂) x μ₂ (T₁ + T₂) :=
  (h₁.seq fun _ hz => (PMF.mem_support_pure_iff _ _).mp hz ▸ h₂).congr_dist
    (PMF.pure_bind _ _) (by rw [PMF.tsum_pure_mul])

private theorem distBounded_post_det {w' L' base off slots k : ℕ} {A B' : Data r → Data 3}
    (hA : ∀ x, decode base off slots (A x) = x) {c₁ c₂ : Code B 3} {x' : Data 3}
    {μ : PMF (Data r)} {T : ℝ≥0∞} (h₁ : ExecCodeDistBounded w' L' c₁ x' (μ.map A) T)
    (h₂ : ∀ y, ExecBoundedExact w' L' c₂ (A y) (B' y) k) :
    ExecCodeDistBounded w' L' (.seq c₁ c₂) x' (μ.map B') (T + k) :=
  (h₁.seq (μ₂ := fun z => PMF.pure (B' (decode base off slots z))) (T₂ := fun _ => k)
    fun z hz => by
      obtain ⟨y, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      rw [hA]
      exact .of_execBoundedExact (h₂ y)).congr_dist
    (by
      rw [PMF.bind_map]
      exact PMF.bind_congr_on_support _ _ _ fun y _ => by simp [hA])
    (by simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, le_refl])

private theorem distBounded_loopBody {subWidth : Bool} {w base off slots door L : ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) (t : Cond r) (bc : Code B 3)
    {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞}
    (hb : ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L) bc
      (emb base off slots door x) (μ.map (emb base off slots door)) ((dilation : ℝ≥0∞) * T)) :
    ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L)
      (compiledLoopBody φ off t bc)
      (embCond base off slots door t x) (μ.map (embCond base off slots door t))
      ((dilation : ℝ≥0∞) * T + 8) :=
  (distBounded_seq_pure (.of_execBoundedExact (clearScratch_execBoundedExact x))
    (distBounded_post_det (decode_emb hlay.off_add_le) hb
      (fun y => loadCond_execBoundedExact φ hlay t y))).congr_dist rfl (by ring_nf; rfl)

private theorem distBounded_extend {A : Data r → Data 3} (hA : Function.Injective A)
    (μ₁ : PMF (Data r)) (μ₂ : Data r → PMF (Data r)) (T₂ : Data r → ℝ≥0∞) :
    let μ₂' := Function.extend A (fun y => (μ₂ y).map A) PMF.pure
    let T₂' := Function.extend A (fun y => (dilation : ℝ≥0∞) * T₂ y) (fun _ => 0)
    (μ₁.map A).bind μ₂' = (μ₁.bind μ₂).map A ∧
      ∑' z, (μ₁.map A) z * T₂' z = (dilation : ℝ≥0∞) * ∑' y, μ₁ y * T₂ y := by
  classical
  refine ⟨?_, ?_⟩
  · rw [PMF.map_bind, PMF.bind_map]
    exact PMF.bind_congr_on_support _ _ _ fun y _ => by simp [hA.extend_apply]
  · rw [← ENNReal.tsum_mul_left, PMF.tsum_map_mul]
    exact tsum_congr fun y => by simp only [hA.extend_apply]; ring

private theorem loopIterPMF_emb {t : Cond r} {E' : Data r → Data 3}
    (hcond : ∀ z, (condOp t).Holds (E' z) ↔ t.Holds z) (μ : Data r → PMF (Data r))
    (μ' : Data 3 → PMF (Data 3)) (hμ : ∀ z, μ' (E' z) = (μ z).map E') (k : ℕ) (x : Data r) :
    loopIterPMF (condOp t) μ' k (E' x) = (loopIterPMF t μ k x).map E' := by
  induction k generalizing x with
  | zero => simp [loopIterPMF_zero, PMF.pure_map]
  | succ k ih =>
    by_cases hc : t.Holds x
    · rw [loopIterPMF_succ, loopIterPMF_succ, loopStepPMF_of_holds ((hcond x).mpr hc),
        loopStepPMF_of_holds hc, hμ x, PMF.bind_map, PMF.map_bind]
      exact PMF.bind_congr_on_support _ _ _ fun y _ => ih y
    · rw [loopIterPMF_succ, loopIterPMF_succ, loopStepPMF_of_not_holds (mt (hcond x).mp hc),
        loopStepPMF_of_not_holds hc, PMF.pure_bind, PMF.pure_bind]
      exact ih x

private theorem loopExitPMF_emb {t : Cond r} {I Q : Data r → Prop} {I' Q' : Data 3 → Prop}
    {E' : Data r → Data 3} (hinj : Function.Injective E')
    (hcond : ∀ z, (condOp t).Holds (E' z) ↔ t.Holds z) {μ : Data r → PMF (Data r)}
    {μ' : Data 3 → PMF (Data 3)} (hμ : ∀ z, μ' (E' z) = (μ z).map E') {p_exit : ℝ≥0∞}
    (hp : 0 < p_exit) (hpt : p_exit ≠ ⊤) {a : Data r}
    (hinv : ∀ z, I z → t.Holds z → ∀ y ∈ (μ z).support, LoopStateInv t I Q y)
    (hpx : ∀ z, I z → t.Holds z → p_exit ≤ (μ z).toOuterMeasure {y | ¬t.Holds y})
    (ha : LoopStateInv t I Q a)
    (hinv' : ∀ z, I' z → (condOp t).Holds z →
      ∀ y ∈ (μ' z).support, LoopStateInv (condOp t) I' Q' y)
    (hpx' : ∀ z, I' z → (condOp t).Holds z →
      p_exit ≤ (μ' z).toOuterMeasure {y | ¬(condOp t).Holds y})
    (ha' : LoopStateInv (condOp t) I' Q' (E' a)) :
    loopExitPMF (condOp t) μ' (E' a) = (loopExitPMF t μ a).map E' := by
  ext z
  rw [loopExitPMF_apply_of_hasSum (hasSum_loopExitDensity hp hpt hinv' hpx' ha') z]
  by_cases hz : ∃ y, E' y = z
  · obtain ⟨y, rfl⟩ := hz
    rw [PMF.map_apply_of_injective _ hinj,
      loopExitPMF_apply_of_hasSum (hasSum_loopExitDensity hp hpt hinv hpx ha) y]
    refine iSup_congr fun k => ?_
    rw [loopIterPMF_emb hcond μ μ' hμ k a, Set.indicator_apply, Set.indicator_apply]
    simp only [Set.mem_ofPred_eq, hcond y, PMF.map_apply_of_injective _ hinj]
  · have hzero (p : PMF (Data r)) : p.map E' z = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr fun h => by
        obtain ⟨y, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp h
        exact hz ⟨y, rfl⟩
    rw [hzero, ENNReal.iSup_eq_zero]
    intro k
    rw [loopIterPMF_emb hcond μ μ' hμ k a, Set.indicator_apply]
    split_ifs <;> simp [hzero]

private theorem distBounded_geom_lift {subWidth : Bool} {w base off slots door L : ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) (t : Cond r) (bc : Code B 3)
    {I Q : Data r → Prop} {μ_body : Data r → PMF (Data r)} {T_body : Data r → ℝ≥0∞}
    {B_body p_exit : ℝ≥0∞} {a : Data r} (hp : 0 < p_exit) (hpt : p_exit ≠ ⊤)
    (ihb : ∀ z, I z → t.Holds z →
      ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L) bc
        (emb base off slots door z) ((μ_body z).map (emb base off slots door))
        ((dilation : ℝ≥0∞) * T_body z))
    (hB : ∀ z, I z → t.Holds z → T_body z ≤ B_body)
    (hinv : ∀ z, I z → t.Holds z → ∀ y ∈ (μ_body z).support, LoopStateInv t I Q y)
    (hpx : ∀ z, I z → t.Holds z → p_exit ≤ (μ_body z).toOuterMeasure {y | ¬t.Holds y})
    (ha : LoopStateInv t I Q a) :
    ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L)
      (.loop (condOp t) (compiledLoopBody φ off t bc))
      (embCond base off slots door t a)
      ((loopExitPMF t μ_body a).map (embCond base off slots door t))
      (((dilation : ℝ≥0∞) * B_body + 8 + 2) / p_exit + 2) := by
  classical
  let EC := embCond (r := r) base off slots door t
  have hinj : Function.Injective EC := embWith_injective hlay.off_add_le _ _
  have hc_iff := condOp_holds base off slots door t
  let I' (z : Data 3) := ∃ y, EC y = z ∧ I y
  let Q' (z : Data 3) := ∃ y, EC y = z ∧ Q y
  let μ' := Function.extend EC (fun y => (μ_body y).map EC) PMF.pure
  let T' := Function.extend EC (fun y => (dilation : ℝ≥0∞) * T_body y + 8) (fun _ => 0)
  have liftInv {y : Data r} (hy : LoopStateInv t I Q y) : LoopStateInv (condOp t) I' Q' (EC y) :=
    hy.elim (fun ⟨h1, h2⟩ => Or.inl ⟨(hc_iff y).mpr h1, y, rfl, h2⟩)
      (fun ⟨h1, h2⟩ => Or.inr ⟨mt (hc_iff y).mp h1, y, rfl, h2⟩)
  have hinv' : ∀ z, I' z → (condOp t).Holds z →
      ∀ u ∈ (μ' z).support, LoopStateInv (condOp t) I' Q' u := by
    rintro _ ⟨y, rfl, hyI⟩ hc u hu
    simp only [μ', hinj.extend_apply, PMF.mem_support_map_iff] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    exact liftInv (hinv y hyI ((hc_iff y).mp hc) v hv)
  have hpx' : ∀ z, I' z → (condOp t).Holds z →
      p_exit ≤ (μ' z).toOuterMeasure {u | ¬(condOp t).Holds u} := by
    rintro _ ⟨y, rfl, hyI⟩ hc
    dsimp only [μ']
    rw [hinj.extend_apply, PMF.toOuterMeasure_map_apply]
    have hset : EC ⁻¹' {u | ¬(condOp t).Holds u} = {y | ¬t.Holds y} :=
      Set.ext fun x => not_congr (hc_iff x)
    exact hset ▸ hpx y hyI ((hc_iff y).mp hc)
  refine (ExecCodeDistBounded.loop_geometric I' Q' (T_body := T') hp hpt
    (fun _ ⟨y, hy, hyI⟩ hc => by
      subst hy
      dsimp only [μ', T']
      rw [hinj.extend_apply, hinj.extend_apply]
      exact distBounded_loopBody φ hlay t bc (ihb y hyI ((hc_iff y).mp hc)))
    (fun _ ⟨y, hy, hyI⟩ hc => by
      subst hy
      dsimp only [T']
      rw [hinj.extend_apply]
      gcongr
      exact hB y hyI ((hc_iff y).mp hc))
    hinv' hpx' (liftInv ha)).congr_dist ?_ le_rfl
  exact loopExitPMF_emb hinj hc_iff (fun z => hinj.extend_apply _ _ z) hp hpt hinv hpx ha
    hinv' hpx' (liftInv ha)

private theorem distBounded_branch_lift {subWidth : Bool} {w base off slots door L : ℕ}
    {cost : ℝ≥0∞} (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) (t : Cond r)
    (p' q' arm' : Code B 3) (a : Data r) (μ0 : PMF (Data r)) (T0 : ℝ≥0∞)
    (hcost : 6 + 2 + cost ≤ (dilation : ℝ≥0∞) * cost)
    (hd : ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L) arm'
      (emb base off slots door a) (μ0.map (emb base off slots door)) ((dilation : ℝ≥0∞) * T0))
    (hbr : ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L)
        (.seq clearScratch arm') (embCond base off slots door t a)
        (μ0.map (emb base off slots door)) (2 + (dilation : ℝ≥0∞) * T0) →
      ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L)
        (.branch (condOp t) (.seq clearScratch p') (.seq clearScratch q'))
        (embCond base off slots door t a) (μ0.map (emb base off slots door))
        (2 + (dilation : ℝ≥0∞) * T0 + cost)) :
    ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L)
      (.seq (loadCond φ off t)
        (.branch (condOp t) (.seq clearScratch p') (.seq clearScratch q')))
      (emb base off slots door a) (μ0.map (emb base off slots door))
      ((dilation : ℝ≥0∞) * (T0 + cost)) :=
  (distBounded_seq_pure (.of_execBoundedExact (loadCond_execBoundedExact φ hlay t a))
    (hbr (distBounded_seq_pure (.of_execBoundedExact (clearScratch_execBoundedExact a))
      hd))).congr_dist rfl (by
    calc _ = (dilation : ℝ≥0∞) * T0 + (6 + 2 + cost) := by ring
      _ ≤ (dilation : ℝ≥0∞) * T0 + (dilation : ℝ≥0∞) * cost := add_le_add_right hcost _
      _ = _ := by ring)

/-- Lift an access-bounded compositional distributional execution `ExecCodeDistBounded` (including
unbounded geometric loops, non-vacuously at any `L ≤ 2 ^ w`) to `Code B 3`, preserving the target
address frontier `targetBound base slots L` with expected-time dilation at most `dilation = 14`. -/
theorem compileCode_execCodeDistBounded (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {c : Code B r} {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞}
    (h : ExecCodeDistBounded w L c x μ T) :
    ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L)
      (compileCode φ subWidth off slots c)
      (emb base off slots door x) (μ.map (emb base off slots door)) ((dilation : ℝ≥0∞) * T) := by
  classical
  let w' := targetWidth subWidth w
  let L' := targetBound base slots L
  let E := emb (r := r) base off slots door
  let EC (t : Cond r) := embCond (r := r) base off slots door t
  let wrapLoopD {t : Cond r} {lc : Code B 3} {x : Data r} {μ : PMF (Data r)} {T T' : ℝ≥0∞}
      (he : ExecCodeDistBounded w' L' lc (EC t x) (μ.map (EC t)) T')
      (hle : T' + 8 ≤ (dilation : ℝ≥0∞) * T) :
      ExecCodeDistBounded w' L' (.seq (loadCond φ off t) (.seq lc clearScratch)) (E x) (μ.map E)
        ((dilation : ℝ≥0∞) * T) :=
    (distBounded_seq_pure (.of_execBoundedExact (loadCond_execBoundedExact φ hlay t x))
      (distBounded_post_det (A := EC t) (fun y => decode_embWith hlay.off_add_le y) he
        (fun y => clearScratch_execBoundedExact y))).congr_dist rfl
      (le_trans (le_of_eq (by push_cast; ring)) hle)
  suffices H : ∀ {c : Code B r} {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞},
      ExecCodeDistBounded w L c x μ T →
      ExecCodeDistBounded w' L' (compileCode φ subWidth off slots c) (E x) (μ.map E)
        ((dilation : ℝ≥0∞) * T) ∧
      ∀ t b, c = .loop t b → ∃ T', T' + 8 ≤ (dilation : ℝ≥0∞) * T ∧
        ExecCodeDistBounded w' L'
          (.loop (condOp t) (compiledLoopBody φ off t
            (compileCode φ subWidth off slots b))) (EC t x) (μ.map (EC t)) T' from (H h).1
  intro c x μ T h
  induction h with
  | @of_execRandBounded _ _ m hmb =>
    obtain ⟨⟨m', hm', hfst, hexp⟩, hmloop, _⟩ :=
      compileCode_execRandBounded_full φ hArity hw hlay (door := door) hmb
    have mapEq {A : Data r → Data 3} {q : ProbComp (Data 3 × ℕ)}
        (hf : Prod.fst <$> q = (A ∘ Prod.fst) <$> m) :
        (Prod.fst <$> q).eval = (Prod.fst <$> m).eval.map A := by
      rw [hf, ← ProbComp.eval_map]
      simp [map_eq_bind_pure_comp, bind_assoc]
    refine ⟨(ExecCodeDistBounded.of_execRandBounded hm').congr_dist (mapEq hfst) hexp,
      fun t b hc => let ⟨ml', hml', hfl, hel⟩ := hmloop t b hc
        ⟨_, hel, (mapEq hfl) ▸ .of_execRandBounded hml'⟩⟩
  | mono _ hle ih =>
    exact ⟨ih.1.mono (mul_le_mul_right hle _), fun t b hc =>
      let ⟨T', hT', hd'⟩ := ih.2 t b hc
      ⟨T', hT'.trans (mul_le_mul_right hle _), hd'⟩⟩
  | @seq _ _ _ μ₁ μ₂ _ T₂ _ _ ih1 ih2 =>
    have hE := emb_injective (r := r) (base := base) (off := off) (slots := slots) (door := door)
      hlay.off_add_le
    let T₂' := Function.extend E (fun y => (dilation : ℝ≥0∞) * T₂ y) (fun _ => 0)
    obtain ⟨hm, ht⟩ := distBounded_extend hE μ₁ μ₂ T₂
    refine ⟨(ih1.1.seq (T₂ := T₂') fun z hz => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      dsimp only [T₂', E]
      rw [hE.extend_apply, hE.extend_apply]
      exact (ih2 y hy).1).congr_dist hm
        (by rw [ht, mul_add]), by simp⟩
  | @branch_pos t p q a μ0 T0 ht _ ih =>
    exact ⟨distBounded_branch_lift φ hlay t (compileCode φ subWidth off slots p)
      (compileCode φ subWidth off slots q) _ a μ0 T0 (by norm_num [dilation]) ih.1
      (.branch_pos ((condOp_holds base off slots door t a).mpr ht)), by simp⟩
  | @branch_neg t p q a μ0 T0 ht _ ih =>
    exact ⟨distBounded_branch_lift φ hlay t (compileCode φ subWidth off slots p)
      (compileCode φ subWidth off slots q) _ a μ0 T0 (by norm_num [dilation]) ih.1
      (.branch_neg (mt (condOp_holds base off slots door t a).mp ht)), by simp⟩
  | @loop_iter t b a μb μl Tb Tl ht _ _ ihb ihl =>
    have hEC : Function.Injective (EC t) := embWith_injective hlay.off_add_le _ _
    let Tl' := Function.extend (EC t) (fun y => (dilation : ℝ≥0∞) * Tl y) (fun _ => 0)
    obtain ⟨hm, ht_sum⟩ := distBounded_extend hEC μb μl Tl
    have hinner := (ExecCodeDistBounded.loop_iter (Tl := Tl')
      ((condOp_holds base off slots door t a).mpr ht)
      (distBounded_loopBody φ hlay t _ ihb.1) fun z hz => by
        obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
        obtain ⟨Ty, hTy, hdy⟩ := (ihl y hy).2 t b rfl
        dsimp only [Tl', EC]
        rw [hEC.extend_apply, hEC.extend_apply]
        exact hdy.mono (le_trans le_self_add hTy)).congr_dist hm le_rfl
    have hbd : (dilation : ℝ≥0∞) * Tb + 8 + 2 +
        ∑' z, (PMF.map (EC t) μb) z * Tl' z + 8 ≤
        (dilation : ℝ≥0∞) * (Tb + 2 + ∑' y, μb y * Tl y) := by
      dsimp only [Tl']
      rw [ht_sum]
      calc _ = (dilation : ℝ≥0∞) * (Tb + ∑' y, μb y * Tl y) + 18 := by ring
        _ ≤ (dilation : ℝ≥0∞) * (Tb + ∑' y, μb y * Tl y) + (dilation : ℝ≥0∞) * 2 := by
            gcongr
            norm_num [dilation]
        _ = _ := by ring
    exact ⟨wrapLoopD hinner hbd, fun _ _ hc => by cases hc; exact ⟨_, hbd, hinner⟩⟩
  | @loop_geometric t b _ _ _ _ B_body p_exit _ hp hpt _ hB hinv hpx ha ihb =>
    have hinner := distBounded_geom_lift φ hlay t (compileCode φ subWidth off slots b) hp hpt
      (fun z hzI hc => (ihb z hzI hc).1) hB hinv hpx ha
    have hbd : ((dilation : ℝ≥0∞) * B_body + 8 + 2) / p_exit + 2 + 8 ≤
        (dilation : ℝ≥0∞) * ((B_body + 2) / p_exit + 2) := by
      rw [mul_add, ← mul_div_assoc, mul_add, add_assoc _ 8 2, add_assoc _ 2 8]
      gcongr <;> norm_num [dilation]
    exact ⟨wrapLoopD hinner hbd, fun _ _ hc => by cases hc; exact ⟨_, hbd, hinner⟩⟩

private theorem loopIterPMF_support_inv {t : Cond r} {I Q Inv : Data r → Prop}
    {μ : Data r → PMF (Data r)}
    (hinv : ∀ z, I z → t.Holds z → ∀ y ∈ (μ z).support, LoopStateInv t I Q y)
    (hI : ∀ z, I z → t.Holds z → Inv z → ∀ y ∈ (μ z).support, Inv y) :
    ∀ n z, LoopStateInv t I Q z → Inv z → ∀ u ∈ (loopIterPMF t μ n z).support, Inv u
  | 0, _, _, hiz, _, hu => by
    rw [loopIterPMF_zero, PMF.mem_support_pure_iff] at hu
    exact hu ▸ hiz
  | n + 1, z, hsz, hiz, u, hu => by
    rw [loopIterPMF_succ] at hu
    rcases hsz with ⟨hcz, hzI⟩ | ⟨hcz, hzQ⟩
    · rw [loopStepPMF_of_holds hcz, PMF.mem_support_bind_iff] at hu
      obtain ⟨v, hv, hvu⟩ := hu
      exact loopIterPMF_support_inv hinv hI n v (hinv z hzI hcz v hv) (hI z hzI hcz hiz v hv) u hvu
    · rw [loopStepPMF_of_not_holds hcz, PMF.pure_bind] at hu
      exact loopIterPMF_support_inv hinv hI n z (Or.inr ⟨hcz, hzQ⟩) hiz u hu

/-- Convert an `ExecCodeDist` derivation preserved by an invariant `Inv` enforcing `BoundedAccess L`
into `ExecCodeDistBounded w L` (useful unconditionally at `L = 2 ^ w` with `Inv := Data.Bounded w`).
-/
theorem execCodeDistBounded_of_inv {w L : ℕ} (Inv : Data r → Prop)
    (hOp : ∀ (o : Op B r) x y, Inv x → o.eval w x = some y → o.BoundedAccess L x ∧ Inv y)
    (hRand : ∀ x (dst src : Fin r) v, Inv x → v ≤ x.regs src → Inv (x.set dst v))
    {c : Code B r} {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞} (hx : Inv x)
    (h : ExecCodeDist w c x μ T) :
    ExecCodeDistBounded w L c x μ T ∧ ∀ y ∈ μ.support, Inv y := by
  induction h with
  | of_execRand hm =>
    obtain ⟨hmb, hi⟩ := execRandBounded_of_inv Inv hOp hRand hx hm
    exact ⟨.of_execRandBounded hmb, fun y hy => by
      rw [ProbComp.support_eval] at hy
      supp_cases hy
      exact hi _ ‹_›⟩
  | mono _ hle ih => exact let ⟨hb, hi⟩ := ih hx; ⟨.mono hb hle, hi⟩
  | seq _ _ ih1 ih2 =>
    obtain ⟨h1, hi1⟩ := ih1 hx
    refine ⟨.seq h1 fun y hy => (ih2 y hy (hi1 y hy)).1, fun z hz => ?_⟩
    obtain ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff ..).mp hz
    exact (ih2 y hy (hi1 y hy)).2 z hzy
  | branch_pos hc _ ih => exact let ⟨hb, hi⟩ := ih hx; ⟨.branch_pos hc hb, hi⟩
  | branch_neg hc _ ih => exact let ⟨hb, hi⟩ := ih hx; ⟨.branch_neg hc hb, hi⟩
  | loop_iter hc _ _ ih1 ih2 =>
    obtain ⟨h1, hi1⟩ := ih1 hx
    refine ⟨.loop_iter hc h1 fun y hy => (ih2 y hy (hi1 y hy)).1, fun z hz => ?_⟩
    obtain ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff ..).mp hz
    exact (ih2 y hy (hi1 y hy)).2 z hzy
  | @loop_geometric t _ I Q _ _ _ _ a hp hpt _ hB hinv hpx ha ihb =>
    have liftS {z} (hs : LoopStateInv t I Q z) (hi : Inv z) :
        LoopStateInv t (fun u => I u ∧ Inv u) (fun u => Q u ∧ Inv u) z :=
      hs.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1, h2, hi⟩) (fun ⟨h1, h2⟩ => Or.inr ⟨h1, h2, hi⟩)
    refine ⟨.loop_geometric (fun u => I u ∧ Inv u) (fun u => Q u ∧ Inv u) hp hpt
      (fun z ⟨hzI, hzInv⟩ hc => (ihb z hzI hc hzInv).1) (fun z ⟨hzI, _⟩ => hB z hzI)
      (fun z ⟨hzI, hzInv⟩ hc y hy => liftS (hinv z hzI hc y hy) ((ihb z hzI hc hzInv).2 y hy))
      (fun z ⟨hzI, _⟩ => hpx z hzI) (liftS ha hx), fun y hy => ?_⟩
    obtain ⟨k, hk⟩ := (mem_support_loopExitPMF hp hpt hinv hpx ha hy).2
    exact loopIterPMF_support_inv hinv (fun z hzI hc hzInv => (ihb z hzI hc hzInv).2) k a ha hx y hk

/-- Lift a compositional distributional execution `ExecCodeDist` preserved by `Inv` to `Code B 3`
with expected-time dilation at most `dilation = 14`. For same-width bounds with `L < 2 ^ w` or to
retain the target frontier `targetBound base slots L`, use `compileCode_execCodeDistBounded`. -/
theorem compileCode_execCodeDist (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) (Inv : Data r → Prop)
    (hOp : ∀ (o : Op B r) x y, Inv x → o.eval w x = some y → o.BoundedAccess L x ∧ Inv y)
    (hRand : ∀ x (dst src : Fin r) v, Inv x → v ≤ x.regs src → Inv (x.set dst v))
    {c : Code B r} {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞} (hx : Inv x)
    (h : ExecCodeDist w c x μ T) :
    ExecCodeDist (targetWidth subWidth w) (compileCode φ subWidth off slots c)
      (emb base off slots door x) (μ.map (emb base off slots door)) ((dilation : ℝ≥0∞) * T) ∧
      ∀ y ∈ μ.support, Inv y :=
  let ⟨hb, hi⟩ := execCodeDistBounded_of_inv Inv hOp hRand hx h
  ⟨(compileCode_execCodeDistBounded φ hArity hw hlay hb).toExecCodeDist, hi⟩

/-- Unconditional distributional structured lifting at word width `w + 1`, assuming
`WidthSuccSpec B w` and `x.Bounded w`. -/
theorem compileCode_execCodeDist_succ_width (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w base off slots door : ℕ} (hw : WidthSuccSpec B w)
    (hoff : off + r ≤ slots) (hbase : base ≤ 2 ^ w) (hslots : slots < 2 ^ w)
    {c : Code B r} {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞} (hx : x.Bounded w)
    (h : ExecCodeDist w c x μ T) :
    ExecCodeDist (w + 1) (compileCode φ true off slots c)
      (emb base off slots door x) (μ.map (emb base off slots door)) ((dilation : ℝ≥0∞) * T) :=
  (compileCode_execCodeDist φ hArity (subWidth := true) (fun _ => hw)
    (FitsLayout.of_succWidth hoff hbase hslots) (fun d => d.Bounded w)
    (fun o d y hd ho => ⟨by
      cases o with
      | const | copy | alu => trivial
      | load _ a | store a _ => exact hd.1 a,
      Next.bounded (w := w) (p := [.op o]) (s := ⟨0, d⟩) (t := ⟨1, y⟩)
        (by simp [Next, step, ho]) hd⟩)
    (fun d dst src v hd hv => hd.set ((hd.1 src).of_le hv)) hx h).1


/-! ## §2. Randomized flat-program lifting -/

/-- Every reachable running configuration from `s` never faults under `stepRand` and keeps all
`op` memory accesses strictly below `L`. -/
@[expose] def RandAccessBounded (w L : ℕ) (p : Program B r) (s : State r) : Prop :=
  ∀ t u, RandCfg.running u ∈ (evalRand w p t s).support →
    RandCfg.faulted ∉ (stepRand w p (.running u)).eval.support ∧
      ∀ o, p[u.pc]? = some (.op o) → o.BoundedAccess L u.data

/-- Predicate lifting a halting event `A : ℕ × Data r → Prop` across `decode base off slots`. -/
@[expose] def liftHaltedEvent (base off slots : ℕ) (A : ℕ × Data r → Prop) : Set (RandCfg 3) :=
  {cfg | ∃ v d, cfg = .halted v d ∧ A (v, decode base off slots d)}

/-- Source halting event corresponding to `A : ℕ × Data r → Prop`. -/
@[expose] def haltedEvent (A : ℕ × Data r → Prop) : Set (RandCfg r) :=
  {cfg | ∃ v d, cfg = .halted v d ∧ A (v, d)}

private theorem runs_prefix_of_le {w' k d : ℕ} {prog : Program B 3} {a b : State 3}
    (h : Runs w' prog a b d) (hk : k ≤ d) : ∃ mid, Runs w' prog a mid k :=
  let ⟨mid, h1, _⟩ := Relation.RelatesInSteps.add_iff.mp (Nat.add_sub_cancel' hk ▸ h)
  ⟨mid, h1⟩

private theorem rand_step_sim (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L basePC : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {p : Program B r}
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p))
    {u : State r} (hnf : RandCfg.faulted ∉ (stepRand w p (.running u)).eval.support)
    (hb : ∀ o, p[u.pc]? = some (.op o) → o.BoundedAccess L u.data) :
    let w' := targetWidth subWidth w
    let offs := programOffset φ subWidth off slots basePC p
    ∃ d, 1 ≤ d ∧ d ≤ dilation ∧
      (∀ T < d, ∀ cfg ∈ (evalRand w' prog T ⟨offs u.pc, emb base off slots door u.data⟩).support,
        ∃ z, cfg = .running z) ∧
      (runRand w' prog d (.running ⟨offs u.pc, emb base off slots door u.data⟩)).eval =
        (stepRand w p (.running u)).eval.map fun
          | .running z => .running ⟨offs z.pc, emb base off slots door z.data⟩
          | .halted v d0 => .halted v (embWith base off slots door v 0 d0)
          | .faulted => .faulted := by
  let w' := targetWidth subWidth w
  let offs := programOffset φ subWidth off slots basePC p
  let s' : State 3 := ⟨offs u.pc, emb base off slots door u.data⟩
  have hmid_of_runs {d : ℕ} {z : State 3} (hr : Runs w' prog s' z d) {T : ℕ} (hT : T ≤ d) :
      ∀ cfg ∈ (evalRand w' prog T s').support, ∃ q, cfg = .running q := by
    obtain ⟨mid, hm⟩ := runs_prefix_of_le hr hT
    intro cfg hc
    rw [evalRand, runRand_eq_pure_running_of_runs hm, ProbComp.eval_pure] at hc
    exact ⟨mid, (PMF.mem_support_pure_iff _ _).mp hc⟩
  have hdet {t : State r} (hst : Next w p u t)
      (hsr : stepRand w p (.running u) = pure (.running t)) :
      ∃ d, 1 ≤ d ∧ d ≤ dilation ∧
        (∀ T < d, ∀ cfg ∈ (evalRand w' prog T s').support, ∃ z, cfg = .running z) ∧
        (runRand w' prog d (.running s')).eval =
          (stepRand w p (.running u)).eval.map fun
            | .running z => .running ⟨offs z.pc, emb base off slots door z.data⟩
            | .halted v d0 => .halted v (embWith base off slots door v 0 d0)
            | .faulted => .faulted := by
    obtain ⟨d, hd1, hd2, hr⟩ := next_step_sim φ hArity hw hlay (door := door) hprog hst hb
    refine ⟨d, hd1, hd2, fun T hT => hmid_of_runs hr hT.le, ?_⟩
    rw [runRand_eq_pure_running_of_runs hr, hsr, ProbComp.eval_pure, ProbComp.eval_pure,
      PMF.pure_map]
  rcases hpc : p[u.pc]? with _ | instr
  · exact absurd (by simp [stepRand_none hpc]) hnf
  cases instr with
  | op o =>
    rcases ho : o.eval w u.data with _ | y
    · exact absurd (by simp [stepRand_op_fault hpc ho]) hnf
    exact hdet (by simp [Next, step, hpc, ho]) (stepRand_op hpc ho)
  | jump target => exact hdet (by simp [Next, step, hpc]) (stepRand_jump hpc)
  | branch cond target => exact hdet (by simp [Next, step, hpc]) (stepRand_branch hpc)
  | halt i =>
    have hc := contains_emitHalt φ subWidth off slots basePC p hprog hpc
    have hld := (loadReg_r0_execBoundedExact φ hlay u.data i (door := door) (v0 := 0)
      (v1 := 0)).toExec.runs hc.append_left
    have htail := hc.append_right
    rw [size_loadReg] at hld
    rw [Code.length_assemble, size_loadReg] at htail
    refine ⟨4, by decide, by decide, fun T hT => hmid_of_runs hld (by omega), ?_⟩
    rw [show (4 : ℕ) = 3 + 1 from rfl, runRand_add, show emb base off slots door u.data =
      embWith base off slots door 0 0 u.data from rfl, runRand_eq_pure_running_of_runs hld,
      pure_bind, runRand_succ, stepRand_halt htail.head, pure_bind, runRand_zero, stepRand_halt hpc]
    simp [embWith]
  | rand dst src =>
    by_cases hfit : Fits w (u.data.regs src)
    · obtain ⟨hc, hsucc⟩ := contains_emitRand φ subWidth off slots basePC p hprog hpc
      have h1 := (loadReg_r0_execBoundedExact φ hlay u.data src (door := door) (v0 := 0)
        (v1 := 0)).toExec.runs hc.append_left
      have hrest := hc.append_right
      rw [size_loadReg] at h1
      rw [Cslib.Program.Code.length_assemble,
        show Cslib.Program.Code.size (loadReg φ off src r0) = 3 from rfl] at hrest
      have hmid_eq (k : ℕ) := ((storeAndClear_exec φ hlay u.data dst (door := door) (v := k)
        (v1' := 0)).toExec.runs
          (by simpa [Code.assemble, compileRand] using hrest.cons_tail))
      refine ⟨9, by decide, by decide, fun T hT cfg hcfg => ?_, ?_⟩
      · by_cases hT3 : T ≤ 3
        · exact hmid_of_runs h1 hT3 cfg hcfg
        · rw [show T = 3 + 1 + (T - 4) by omega, evalRand, runRand_add, runRand_add,
            show emb base off slots door u.data = embWith base off slots door 0 0 u.data from rfl,
            runRand_eq_pure_running_of_runs h1, pure_bind, runRand_succ,
            stepRand_rand_of_fits hrest.head (by simpa [embWith] using fits_targetWidth hfit),
            ProbComp.eval_bind] at hcfg
          simp only [runRand_zero, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hcfg
          rcases hcfg with ⟨_, ⟨_, ⟨k, _, rfl⟩, rfl⟩, hcf⟩
          rw [set_embWith_r0] at hcf
          obtain ⟨z, hz⟩ := runs_prefix_of_le (k := T - 4) (hmid_eq k.val) (by omega)
          rw [runRand_eq_pure_running_of_runs hz, ProbComp.eval_pure,
            PMF.mem_support_pure_iff] at hcf
          exact ⟨z, hcf⟩
      · rw [show (9 : ℕ) = 3 + 1 + 5 from rfl, runRand_add, runRand_add,
          show emb base off slots door u.data = embWith base off slots door 0 0 u.data from rfl,
          runRand_eq_pure_running_of_runs h1, pure_bind, runRand_succ,
          stepRand_rand_of_fits hrest.head (by simpa [embWith] using fits_targetWidth hfit),
          stepRand_rand_of_fits hpc hfit]
        simp only [bind_assoc, pure_bind, runRand_zero, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.map_bind, PMF.pure_map]
        refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
        have hk := hmid_eq k.val
        have hpc9 : offs u.pc + 3 + 1 + ((storeReg φ off dst r0 r1).seq clearScratch).size =
            offs (u.pc + 1) := by
          dsimp only [offs]
          rw [hsucc]
          simp [storeReg, clearScratch, Code.size, Cslib.Program.Code.size]
        rw [hpc9] at hk
        rw [set_embWith_r0, runRand_eq_pure_running_of_runs hk, ProbComp.eval_pure]
    · exact absurd (by simp [stepRand_rand_of_not_fits hpc hfit]) hnf

private theorem evalRand_haltedEvent_mono {k : ℕ} (w' : ℕ) (prog : Program B k) (s : State k)
    (E : Set (RandCfg k)) (hE : ∀ cfg ∈ E, ∃ v d, cfg = .halted v d) :
    Monotone fun T => (evalRand w' prog T s).toOuterMeasure E := by
  intro a b hab
  rw [show b = a + (b - a) by omega]
  simp only [PMF.toOuterMeasure_apply, evalRand, runRand_add, ProbComp.eval_bind]
  refine tsum_le_tsum fun cfg => ?_
  by_cases hc : cfg ∈ E
  · obtain ⟨v, d, rfl⟩ := hE cfg hc
    simp only [Set.indicator_of_mem hc, PMF.bind_apply]
    refine le_trans ?_ (le_tsum (f := fun c => (runRand w' prog a (.running s)).eval c *
      (runRand w' prog (b - a) c).eval (.halted v d)) (.halted v d))
    simp [runRand_halted]
  · simp [Set.indicator_of_notMem hc]

private theorem randAccessBounded_step {w L : ℕ} {p : Program B r} {s u : State r}
    (hb : RandAccessBounded w L p s)
    (hu : RandCfg.running u ∈ (stepRand w p (.running s)).eval.support) :
    RandAccessBounded w L p u := fun t z hz => hb (t + 1) z (by
  simp only [evalRand, runRand_succ, ProbComp.eval_bind, PMF.mem_support_bind_iff]
  exact ⟨.running u, hu, hz⟩)

private theorem evalRand_unfold_src {w : ℕ} (p : Program B r) (s : State r) (t : ℕ) :
    evalRand w p (t + 1) s = (stepRand w p (.running s)).eval.bind fun
      | .running z => evalRand w p t z
      | .halted v d0 => PMF.pure (.halted v d0)
      | .faulted => PMF.pure .faulted := by
  rw [evalRand, runRand_succ, ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun cfg _ => ?_
  cases cfg <;> simp [evalRand, runRand_halted, runRand_faulted]

private theorem evalRand_unfold_tgt {w w' base off slots door d rem : ℕ} {p : Program B r}
    {prog : Program B 3} {offs : ℕ → ℕ} {s : State r}
    (hstep : (runRand w' prog d (.running ⟨offs s.pc, emb base off slots door s.data⟩)).eval =
      (stepRand w p (.running s)).eval.map fun
        | .running z => .running ⟨offs z.pc, emb base off slots door z.data⟩
        | .halted v d0 => .halted v (embWith base off slots door v 0 d0)
        | .faulted => .faulted) :
    evalRand w' prog (d + rem) ⟨offs s.pc, emb base off slots door s.data⟩ =
      (stepRand w p (.running s)).eval.bind fun
        | .running z => evalRand w' prog rem ⟨offs z.pc, emb base off slots door z.data⟩
        | .halted v d0 => PMF.pure (.halted v (embWith base off slots door v 0 d0))
        | .faulted => PMF.pure .faulted := by
  rw [evalRand, runRand_add, ProbComp.eval_bind, hstep, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun cfg _ => ?_
  cases cfg with
  | running => rfl
  | halted | faulted => simp [runRand_halted, runRand_faulted]

private theorem pure_halted_outerMeasure_eq {base off slots door v : ℕ} (hoff : off + r ≤ slots)
    (d0 : Data r) (A : ℕ × Data r → Prop) :
    (PMF.pure (RandCfg.halted v (embWith base off slots door v 0 d0))).toOuterMeasure
        (liftHaltedEvent base off slots A) =
      (PMF.pure (RandCfg.halted v d0)).toOuterMeasure (haltedEvent A) := by
  by_cases hA : A (v, d0) <;>
    simp [hA, PMF.toOuterMeasure_pure_apply, liftHaltedEvent, haltedEvent, decode_embWith hoff]

private theorem compileProgramAt_rand_upper (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L basePC : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {p : Program B r}
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p)) :
    ∀ t s, RandAccessBounded w L p s →
      let s' : State 3 := ⟨programOffset φ subWidth off slots basePC p s.pc,
        emb base off slots door s.data⟩
      RandCfg.faulted ∉ (evalRand (targetWidth subWidth w) prog t s').support ∧
        ∀ A, (evalRand (targetWidth subWidth w) prog t s').toOuterMeasure
            (liftHaltedEvent base off slots A) ≤
          (evalRand w p t s).toOuterMeasure (haltedEvent A) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro s hs
    have hs0 := hs 0 s (by simp [evalRand])
    obtain ⟨d, hd1, _, hmid, hstep⟩ :=
      rand_step_sim φ hArity hw hlay (door := door) hprog hs0.1 hs0.2
    by_cases hlt : t < d
    · refine ⟨(fun hf => by obtain ⟨_, h⟩ := hmid t hlt _ hf; cases h), fun A => ?_⟩
      rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff.mpr]
      · exact bot_le
      · intro cfg
        by_cases hc : cfg ∈ (evalRand (targetWidth subWidth w) prog t
            ⟨programOffset φ subWidth off slots basePC p s.pc,
              emb base off slots door s.data⟩).support
        · obtain ⟨_, rfl⟩ := hmid t hlt cfg hc
          simp [liftHaltedEvent]
        · simp [not_not.mp ((PMF.mem_support_iff _ _).not.mp hc)]
    · have hge : d ≤ t := Nat.le_of_not_lt hlt
      have heval := Nat.add_sub_cancel' hge ▸ evalRand_unfold_tgt (rem := t - d) hstep
      have hsrc := Nat.sub_add_cancel (by omega : 1 ≤ t) ▸ evalRand_unfold_src (w := w) p s (t - 1)
      refine ⟨?_, fun A => ?_⟩
      · rw [heval, PMF.mem_support_bind_iff]
        rintro ⟨cfg, hcfg, hf'⟩
        cases cfg with
        | running z => exact (ih (t - d) (by omega) z (randAccessBounded_step hs hcfg)).1 hf'
        | halted => simp at hf'
        | faulted => exact hs0.1 hcfg
      · rw [heval, hsrc, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
        refine tsum_le_tsum fun cfg => ?_
        by_cases hcfg : cfg ∈ (stepRand w p (.running s)).eval.support
        · cases cfg with
          | running z =>
            gcongr
            exact ((ih (t - d) (by omega) z (randAccessBounded_step hs hcfg)).2 A).trans
              (evalRand_haltedEvent_mono w p z (haltedEvent A)
                (fun _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩) (by omega))
          | halted v d0 => rw [pure_halted_outerMeasure_eq hlay.off_add_le d0 A]
          | faulted => exact absurd hcfg hs0.1
        · rw [not_not.mp ((PMF.mem_support_iff _ _).not.mp hcfg), zero_mul, zero_mul]

private theorem compileProgramAt_rand_lower (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L basePC : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {p : Program B r}
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p)) :
    ∀ t s A, RandAccessBounded w L p s →
      (evalRand w p t s).toOuterMeasure (haltedEvent A) ≤
        (evalRand (targetWidth subWidth w) prog (dilation * t)
          ⟨programOffset φ subWidth off slots basePC p s.pc,
            emb base off slots door s.data⟩).toOuterMeasure (liftHaltedEvent base off slots A) := by
  intro t
  induction t with
  | zero => intro s A _; simp [evalRand, PMF.toOuterMeasure_pure_apply, haltedEvent]
  | succ t ih =>
    intro s A hs
    have hs0 := hs 0 s (by simp [evalRand])
    obtain ⟨d, _, hd2, _, hstep⟩ := rand_step_sim φ hArity hw hlay (door := door) hprog hs0.1 hs0.2
    refine le_trans ?_ (evalRand_haltedEvent_mono (targetWidth subWidth w) prog _
      (liftHaltedEvent base off slots A) (fun _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩)
      (a := d + dilation * t) (by simp only [dilation] at hd2 ⊢; omega))
    dsimp only
    rw [evalRand_unfold_src, evalRand_unfold_tgt (rem := dilation * t) hstep,
      PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    refine tsum_le_tsum fun cfg => ?_
    by_cases hcfg : cfg ∈ (stepRand w p (.running s)).eval.support
    · cases cfg with
      | running z => gcongr; exact ih z A (randAccessBounded_step hs hcfg)
      | halted v d0 => rw [pure_halted_outerMeasure_eq hlay.off_add_le d0 A]
      | faulted => exact absurd hcfg hs0.1
    · rw [not_not.mp ((PMF.mem_support_iff _ _).not.mp hcfg), zero_mul, zero_mul]

private theorem evalRand_reduceProgram_shift {subWidth : Bool} {w L : ℕ} {input : List ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    (p : Program B r) (t : ℕ) :
    evalRand (targetWidth subWidth w) (reduceProgram φ subWidth p) (initBaseSteps + t)
        (.init input) =
      evalRand (targetWidth subWidth w) (reduceProgram φ subWidth p) t
        ⟨initBaseSteps, emb (r := r) (input.length + 1) 0 r 0 (.init input)⟩ := by
  simp only [evalRand, runRand_add,
    runRand_eq_pure_running_of_runs
      (reduceProgram_init_runs φ subWidth (hlay.base_add_fits.of_le (Nat.le_add_right _ _)) p),
    pure_bind]

private theorem reduceProgram_faultFree (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {p : Program B r} (hb : RandAccessBounded w L p (.init input)) :
    RandFaultFree (targetWidth subWidth w) (reduceProgram φ subWidth p) (.init input) := by
  intro T
  rw [← ProbComp.support_eval]
  by_cases hT : T < initBaseSteps
  · obtain ⟨_, hm⟩ := runs_prefix_of_le
      (reduceProgram_init_runs φ subWidth (hlay.base_add_fits.of_le (Nat.le_add_right _ _)) p) hT.le
    rw [runRand_eq_pure_running_of_runs hm, ProbComp.eval_pure]
    simp
  · rw [show T = initBaseSteps + (T - initBaseSteps) by omega]
    change RandCfg.faulted ∉ (evalRand _ _ _ _).support
    rw [evalRand_reduceProgram_shift φ hlay p]
    have h1 := (compileProgramAt_rand_upper φ hArity hw hlay (door := 0)
      (reduceProgram_contains φ subWidth p) (T - initBaseSteps) (.init input) hb).1
    simpa [State.init, programOffset_zero] using h1

/-- Exact halting-event probability preservation for randomized flat `reduceProgram`. -/
theorem reduceProgram_iSup_halted_eq (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {p : Program B r} (hb : RandAccessBounded w L p (.init input)) (A : ℕ × Data r → Prop) :
    (⨆ T : ℕ, (evalRand (targetWidth subWidth w) (reduceProgram φ subWidth p) T
        (.init input)).toOuterMeasure (liftHaltedEvent (input.length + 1) 0 r A)) =
      (⨆ T : ℕ, (evalRand w p T (.init input)).toOuterMeasure (haltedEvent A)) := by
  have hprog := reduceProgram_contains φ subWidth p
  have hmono := evalRand_haltedEvent_mono (targetWidth subWidth w) (reduceProgram φ subWidth p)
    (.init input) (liftHaltedEvent (input.length + 1) 0 r A) (fun _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩)
  apply le_antisymm
  · refine iSup_le fun T => (hmono (Nat.le_add_left T initBaseSteps)).trans ?_
    dsimp only
    rw [evalRand_reduceProgram_shift φ hlay p T]
    have h1 := (compileProgramAt_rand_upper φ hArity hw hlay (door := 0) hprog T
      (.init input) hb).2 A
    rw [State.init, show programOffset φ subWidth 0 r initBaseSteps p 0 = initBaseSteps by
      simp [programOffset_zero]] at h1
    exact h1.trans (le_iSup (fun n => (evalRand w p n (.init input)).toOuterMeasure
      (haltedEvent A)) T)
  · refine iSup_le fun T => ?_
    have h2 := compileProgramAt_rand_lower φ hArity hw hlay (door := 0) hprog T (.init input) A hb
    rw [State.init, show programOffset φ subWidth 0 r initBaseSteps p 0 = initBaseSteps by
      simp [programOffset_zero]] at h2
    refine h2.trans ?_
    rw [← evalRand_reduceProgram_shift φ hlay p (dilation * T)]
    exact le_iSup (fun n => (evalRand (targetWidth subWidth w) (reduceProgram φ subWidth p) n
      (.init input)).toOuterMeasure (liftHaltedEvent (input.length + 1) 0 r A))
      (initBaseSteps + dilation * T)

/-- Fault-freeness and almost-sure halting preservation for randomized flat `reduceProgram`. -/
theorem reduceProgram_almostSurelyHalts (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {p : Program B r} (hb : RandAccessBounded w L p (.init input))
    (hash : AlmostSurelyHalts w p (.init input)) :
    AlmostSurelyHalts (targetWidth subWidth w) (reduceProgram φ subWidth p) (.init input) := by
  refine ⟨reduceProgram_faultFree φ hArity hw hlay hb, ?_⟩
  have h1 : RandCfg.haltedSet 3 =
      liftHaltedEvent (r := r) (input.length + 1) 0 r (fun _ => True) := by
    ext cfg
    simp [RandCfg.haltedSet, liftHaltedEvent]
  have h2 : RandCfg.haltedSet r = haltedEvent (fun _ => True) := by
    ext cfg
    simp [RandCfg.haltedSet, haltedEvent]
  rw [h1, reduceProgram_iSup_halted_eq φ hArity hw hlay hb, ← h2]
  exact hash.2

private theorem randFaultFree_of_accessBounded {w L : ℕ} {p : Program B r} {s : State r}
    (hb : RandAccessBounded w L p s) : RandFaultFree w p s := by
  intro t
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    rw [← ProbComp.support_eval, runRand_succ, ProbComp.eval_bind, PMF.mem_support_bind_iff]
    rintro ⟨cfg, hcfg, hf'⟩
    cases cfg with
    | running u => exact ih (randAccessBounded_step hb hcfg) (ProbComp.support_eval _ ▸ hf')
    | halted => simp [runRand_halted] at hf'
    | faulted => exact (hb 0 s (by simp [evalRand])).1 hcfg

private theorem tsum_nat_le_mul_add {f g : ℕ → ℝ≥0∞} {d c : ℕ} (hd : 0 < d)
    (hf1 : ∀ i < c, f i ≤ 1) (hfg : ∀ t (j : Fin d), f (c + (d * t + j.val)) ≤ g t) :
    ∑' t, f t ≤ (d : ℝ≥0∞) * ∑' t, g t + c := by
  rw [← CompleteLattice.summable.sum_add_tsum_nat_add' (k := c) (f := f), add_comm]
  refine add_le_add ?_ ?_
  · let e : ℕ × Fin d ≃ ℕ :=
      { toFun := fun p => d * p.1 + p.2.val
        invFun := fun n => (n / d, ⟨n % d, Nat.mod_lt _ hd⟩)
        left_inv := fun ⟨q, r⟩ => Prod.ext (by simp [Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt])
          (Fin.ext (by simp [Nat.mod_eq_of_lt r.isLt]))
        right_inv := fun n => Nat.div_add_mod n d }
    rw [← e.tsum_eq, tsum_prod', ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun t => ?_
    rw [tsum_fintype]
    calc ∑ j : Fin d, f (d * t + j.val + c)
        ≤ ∑ _j : Fin d, g t := Finset.sum_le_sum fun j _ => by simpa [Nat.add_comm] using hfg t j
      _ = (d : ℝ≥0∞) * g t := by simp [Finset.card_univ]
  · calc ∑ i ∈ Finset.range c, f i
        ≤ ∑ _i ∈ Finset.range c, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun i hi => hf1 i (Finset.mem_range.mp hi)
      _ = c := by simp

/-- Expected-time dilation `expectedTime ≤ 14 * T + 6` for randomized flat `reduceProgram`
(certifies expected time and fault-freeness given source access bound `hb` and layout `hlay`). -/
theorem reduceProgram_expectedTime_le (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {p : Program B r} (hb : RandAccessBounded w L p (.init input)) :
    expectedTime (targetWidth subWidth w) (reduceProgram φ subWidth p) (.init input) ≤
      (dilation : ℝ≥0∞) * expectedTime w p (.init input) + initBaseSteps := by
  let w' := targetWidth subWidth w
  let p' := reduceProgram φ subWidth p
  have hff' := reduceProgram_faultFree φ hArity hw hlay hb
  have hff := randFaultFree_of_accessBounded hb
  have hrun_le (t : ℕ) (j : Fin dilation) :
      (evalRand w' p' (initBaseSteps + (dilation * t + j.val)) (.init input)).toOuterMeasure
          (RandCfg.runningSet 3) ≤
        (evalRand w p t (.init input)).toOuterMeasure (RandCfg.runningSet r) := by
    have hsum1 := hff'.running_add_halted_eq_one (initBaseSteps + (dilation * t + j.val))
    have hsum2 := hff.running_add_halted_eq_one t
    have h2 := compileProgramAt_rand_lower φ hArity hw hlay (door := 0)
      (reduceProgram_contains φ subWidth p) t (.init input) (fun _ => True) hb
    rw [State.init, show programOffset φ subWidth 0 r initBaseSteps p 0 = initBaseSteps by
      simp [programOffset_zero]] at h2
    have hhal : (evalRand w p t (.init input)).toOuterMeasure (RandCfg.haltedSet r) ≤
        (evalRand w' p' (initBaseSteps + (dilation * t + j.val)) (.init input)).toOuterMeasure
          (RandCfg.haltedSet 3) := by
      rw [show RandCfg.haltedSet r = haltedEvent (fun _ => True) by ext; simp [RandCfg.haltedSet,
        haltedEvent], show RandCfg.haltedSet 3 = liftHaltedEvent (r := r) (input.length + 1) 0 r
        (fun _ => True) by ext; simp [RandCfg.haltedSet, liftHaltedEvent],
        evalRand_reduceProgram_shift φ hlay p]
      exact h2.trans (evalRand_haltedEvent_mono w' p' _
        (liftHaltedEvent (r := r) (input.length + 1) 0 r fun _ => True)
        (fun _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩) (Nat.le_add_right _ _))
    have hle1 : (evalRand w p t (.init input)).toOuterMeasure (RandCfg.haltedSet r) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (hsum2 ▸ le_add_self) ENNReal.one_lt_top)
    exact ENNReal.le_of_add_le_add_right hle1
      ((add_le_add_right hhal _).trans_eq (hsum1.trans hsum2.symm))
  exact tsum_nat_le_mul_add (d := dilation) (c := initBaseSteps) (by decide)
    (fun i _ => (evalRand w' p' i (.init input)).toOuterMeasure_apply _ ▸
      (tsum_le_tsum fun cfg => Set.indicator_le_self _ _ cfg).trans_eq
        (evalRand w' p' i (.init input)).tsum_coe)
    hrun_le

private theorem randAccessBounded_of_faultFree {w : ℕ} {p : Program B r} {input : List ℕ}
    (hfit : InputFits w input) (hff : RandFaultFree w p (.init input)) :
    RandAccessBounded w (2 ^ w) p (.init input) := by
  intro t u hu
  refine ⟨fun hf => hff (t + 1) ?_, fun o hop => ?_⟩
  · rw [← ProbComp.support_eval, runRand_add, ProbComp.eval_bind, PMF.mem_support_bind_iff]
    exact ⟨.running u, hu, by simpa [runRand_succ] using hf⟩
  · have hub : (RandCfg.running u).Bounded w :=
      runRand_bounded_init hfit (ProbComp.support_eval _ ▸ hu)
    cases o with
    | const | copy | alu => trivial
    | load _ addr | store addr _ => exact hub.1 addr

/-- No-headroom randomized flat-program expected-time corollary under contiguous `S`-word memory
(`S * w ≤ 2 ^ w`), `2 ≤ w`, and `2 * r < 2 ^ w` (certifies source headroom and expected time). -/
theorem reduceProgram_expectedTime_le_of_bitSpace (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w S : ℕ} {input : List ℕ} (hin : input.length + 1 ≤ S)
    (hSw : S * w ≤ 2 ^ w) (hw2 : 2 ≤ w) (hrw : 2 * r < 2 ^ w)
    {p : Program B r} (hb : RandAccessBounded w S p (.init input)) :
    expectedTime w (reduceProgram φ false p) (.init input) ≤
      (dilation : ℝ≥0∞) * expectedTime w p (.init input) + initBaseSteps :=
  reduceProgram_expectedTime_le φ hArity (subWidth := false) (fun hc => by cases hc)
    (FitsLayout.of_bitSpace (Nat.zero_add r).le hin hSw hw2 hrw) hb

/-- No-headroom randomized flat-program expected-time corollary at word width `w + 1`, assuming
`WidthSuccSpec B w`, `InputFits w input`, `RandFaultFree w p (.init input)`, and `r < 2 ^ w`. -/
theorem reduceProgram_expectedTime_le_succ_width (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w : ℕ} (hw : WidthSuccSpec B w) (hrw : r < 2 ^ w)
    {input : List ℕ} (hfit : InputFits w input) {p : Program B r}
    (hff : RandFaultFree w p (.init input)) :
    expectedTime (w + 1) (reduceProgram φ true p) (.init input) ≤
      (dilation : ℝ≥0∞) * expectedTime w p (.init input) + initBaseSteps :=
  reduceProgram_expectedTime_le φ hArity (subWidth := true) (fun _ => hw)
    (FitsLayout.of_succWidth (Nat.zero_add r).le hfit.1 hrw)
    (randAccessBounded_of_faultFree hfit hff)

end CompileRand

end Cslib.WordRAM.RegisterReduce

end
