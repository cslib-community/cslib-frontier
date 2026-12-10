/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.WordSize.Randomized
public import CslibFrontier.DataStructure.WordRAM.WordSize
public import CslibFrontier.DataStructure.WordRAM.Randomized.StateTransition
public import CslibFrontier.DataStructure.WordRAM.Randomized.ObliviousSequence
public import CslibFrontier.DataStructure.WordRAM.RegisterReduceRand

import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.SuppCases

/-!
# Bidirectional Word-Size Adjustment for Randomized Fixed-Memory Data Structures

This file lifts the zero-bias bidirectional randomized Word-RAM compiler `compileCodeRand` in
`CslibFrontier.Computability.WordRAM.WordSize.Randomized` (`wordBasis isExact` → `Basis.exact`,
valid for `2 ≤ w₂`, `w₁ ≤ C * w₂`, and arbitrary oversampling exponent `a : ℕ`, with arbitrary
non-dyadic `Code.rand` ranges) to fixed-memory randomized Word-RAM data-structure certificates and
composes the result with `Cslib.DataStructure.WordRAM.RegisterReduce`:

1. **Discrete PMF fiber pullback (`pmfPullback`):** Couples a target physical distribution with a
   source latent-coupled distribution sharing the same pushforward law on decoded machine states
   (also reused by the resizable randomized flat-program simulation).
2. **Tight access-bounded randomized bridge (`compileCodeRand_execCodeDistBounded`,
   `wrapRandBidirBody_execCodeDistBounded`):** Combines `compileCodeRand_execCodeDist` and
   `compileCodeRand_execRCodeDist` for `IsLoopUntilFree` finite-depth `ExecRandBounded` derivations
   to obtain `ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)` directly (no dyadic-range
   restriction), certifying both exact memory framing `[base, base + packedWords S w₁ w₂)` and the
   access bound needed to chain register-count reduction.
3. **Fixed-memory `Randomized.StateTransitionImpl` (`adjustRandSubroutineCode`,
   `adjustRandStateTransition`):** Preserves `Seed`, `seedLaw`, `seedSlack`, and `singleState`
   verbatim at tight packed capacity `packedWords (cert.space + srcBase) w₁ w₂` (definitionally
   `packedWords cert.space w₁ w₂` when `srcBase = 0`), for `IsLoopUntilFree` setup and body routines
   whose leaf distributions are witnessed by `ExecRandBounded w₁ (cert.space + srcBase)`.
   Single-word lane arguments and decoded outputs fit in `min w₁ w₂` bits; expected step dilation
   `randStepFactor C a w₁ w₂ (maxConstBits P.code)`.
4. **Fixed-memory `Randomized.ObliviousSequenceImpl` (`ExecStepsRandBounded`,
   `adjustObliviousSequence`):** Instantiates `Randomized.ExecStepsBy` at finite-depth
   `ExecRandBounded` witnesses and lifts multi-operation derivations while preserving `S.Contract`
   verbatim at capacity `packedWords (cert.space + srcBase) w₁ w₂`.
5. **Combined word-size and register-count reduction (`adjustAndReduceRandStateTransition`,
   `adjustAndReduceObliviousSequence`):** Chains `RegisterReduce.reduceRandStateTransition` and
   `RegisterReduce.reduceObliviousSequence` onto any source-indexed `SubroutineLayout`, collapsing
   persistent register state to the single register `L.pBase` at capacity
   `packedWords (cert.space + srcBase) w₁ w₂ + (randBidirRegs r_ds C a + 1)`.

Scope note: `compileCodeRand_execCodeDist` applies to `IsLoopUntilFree` code with finite-depth
`ExecRandBounded` source witnesses rather than arbitrary `Code.loopUntil` or unbounded
`ExecCodeDist.loop_geometric` source derivations.

## Main definitions

* `Cslib.DataStructure.WordRAM.WordSize.pmfPullback`: discrete fiber-product coupling along equal
  pushforwards.
* `Cslib.DataStructure.WordRAM.WordSize.HasExecRandBounded`, `ExecStepsRandBounded`: finite-depth
  `ExecRandBounded`-witnessed step predicate and `ExecStepsBy` instance.
* `Cslib.DataStructure.WordRAM.WordSize.adjustRandSubroutineCode`, `adjustRandStateTransition`,
  `adjustObliviousSequence`: bidirectional word-size wrappers for randomized fixed-memory
  `StateTransitionImpl` and `ObliviousSequenceImpl`.
* `Cslib.DataStructure.WordRAM.WordSize.adjustAndReduceRandStateTransition`,
  `adjustAndReduceObliviousSequence`: combined word-size and register-count reduction corollaries.

## Main results

* `Cslib.DataStructure.WordRAM.WordSize.compileCodeRand_execCodeDistBounded`,
  `Cslib.DataStructure.WordRAM.WordSize.wrapRandBidirBody_execCodeDistBounded`: tight
  `ExecCodeDistBounded` lifting for `IsLoopUntilFree` code with arbitrary non-dyadic `Code.rand`.
-/

public section

namespace Cslib.DataStructure.WordRAM.WordSize

open Cslib.WordRAM Cslib.WordRAM.WordSize Cslib.WordRAM.Resizable Cslib.WordRAM.RegisterReduce
open Cslib.DataStructure Cslib.DataStructure.WordRAM
open Cslib.DataStructure.SeedCoupled (CoupledState LatentState StepOutcome SeqOutcome)
open Cslib.DataStructure.WordRAM.Randomized (ExecSteps ExecStepsBy)
open Cslib.DataStructure.WordRAM.RegisterReduce (InitParamsCompat SubroutineLayout
  base_ne_frontier_of_clear_nodup reduceRandStateTransition reduceObliviousSequence
  ExecStepsBounded)
open scoped ENNReal

universe u v z

/-! ## §1. Discrete PMF fiber pullback -/

open scoped Classical in
private noncomputable def fiberKernel {α : Type u} {β : Type v} (μ₁ : PMF α) (f : α → β)
    (b : β) : PMF α :=
  if hb : (μ₁.map f) b = 0 then μ₁
  else ⟨fun a => if f a = b then μ₁ a / (μ₁.map f) b else 0,
    CompleteLattice.summable.hasSum_iff.mpr <| by
      have htop : (μ₁.map f) b ≠ ⊤ := PMF.apply_ne_top _ b
      have hdiv : ∀ a, (if f a = b then μ₁ a / (μ₁.map f) b else 0) =
          (if f a = b then μ₁ a else 0) * ((μ₁.map f) b)⁻¹ := fun a => by
        split_ifs
        · exact div_eq_mul_inv _ _
        · simp
      rw [tsum_congr hdiv, ENNReal.tsum_mul_right, ← div_eq_mul_inv]
      have hnum : (∑' a, if f a = b then μ₁ a else 0) = (μ₁.map f) b := by
        simp only [PMF.map_apply, eq_comm]
      rw [hnum, ENNReal.div_self hb htop]⟩

/-- Couple discrete `μ₁ : PMF α` and `μ₂ : PMF γ` on matching fibers `f a = g c` whenever
`μ₂.map g = μ₁.map f`. -/
noncomputable def pmfPullback {α : Type u} {β : Type v} {γ : Type z} (μ₁ : PMF α) (μ₂ : PMF γ)
    (f : α → β) (g : γ → β) (_ : μ₂.map g = μ₁.map f) : PMF (α × γ) :=
  μ₂.bind fun c => (fiberKernel μ₁ f (g c)).map fun a => (a, c)

/-- The first marginal of `pmfPullback` is `μ₁`. -/
theorem pmfPullback_map_fst {α : Type u} {β : Type v} {γ : Type z} (μ₁ : PMF α) (μ₂ : PMF γ)
    (f : α → β) (g : γ → β) (h : μ₂.map g = μ₁.map f) :
    (pmfPullback μ₁ μ₂ f g h).map Prod.fst = μ₁ := by
  classical
  ext a
  simp only [pmfPullback, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_apply,
    show (fun x : α => x) = id from rfl, PMF.map_id]
  have hterm : ∀ c, μ₂ c * fiberKernel μ₁ f (g c) a =
      (μ₁ a / (μ₁.map f) (f a)) * if f a = g c then μ₂ c else 0 := fun c => by
    by_cases hμ : (μ₁.map f) (g c) = 0
    · have h2 : μ₂ c = 0 := by
        have h0 := h ▸ hμ
        rw [PMF.map_apply] at h0
        simpa using tsum_eq_zero_iff.mp h0 c
      simp [h2]
    · simp only [fiberKernel, hμ, ↓reduceDIte]
      change μ₂ c * (if f a = g c then μ₁ a / (μ₁.map f) (g c) else 0) = _
      split_ifs with hfg
      · rw [hfg]
        ring
      · simp
  calc (∑' c, μ₂ c * fiberKernel μ₁ f (g c) a)
      = ∑' c, (μ₁ a / (μ₁.map f) (f a)) * if f a = g c then μ₂ c else 0 := tsum_congr hterm
    _ = (μ₁ a / (μ₁.map f) (f a)) * ∑' c, if f a = g c then μ₂ c else 0 := ENNReal.tsum_mul_left
    _ = (μ₁ a / (μ₁.map f) (f a)) * (μ₁.map f) (f a) := by rw [← h, PMF.map_apply]
    _ = μ₁ a := by
      by_cases ha : μ₁ a = 0
      · simp [ha]
      · have hpos : (μ₁.map f) (f a) ≠ 0 := by
          rw [← PMF.mem_support_iff, PMF.mem_support_map_iff]
          exact ⟨a, (PMF.mem_support_iff _ _).mpr ha, rfl⟩
        exact ENNReal.div_mul_cancel hpos (PMF.apply_ne_top _ _)

/-- The second marginal of `pmfPullback` is `μ₂`. -/
theorem pmfPullback_map_snd {α : Type u} {β : Type v} {γ : Type z} (μ₁ : PMF α) (μ₂ : PMF γ)
    (f : α → β) (g : γ → β) (h : μ₂.map g = μ₁.map f) :
    (pmfPullback μ₁ μ₂ f g h).map Prod.snd = μ₂ := by
  simp only [pmfPullback, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hconst : ∀ c : γ, (fiberKernel μ₁ f (g c)).map (Function.const α c) = PMF.pure c :=
    fun c => by ext x; simp
  exact (congrArg (PMF.bind μ₂) (funext hconst)).trans (PMF.bind_pure μ₂)

/-- Every pair in the support of `pmfPullback` lies in `μ₁.support × μ₂.support` with
`f p.1 = g p.2`. -/
theorem pmfPullback_support {α : Type u} {β : Type v} {γ : Type z} {μ₁ : PMF α} {μ₂ : PMF γ}
    {f : α → β} {g : γ → β} (h : μ₂.map g = μ₁.map f) {p : α × γ}
    (hp : p ∈ (pmfPullback μ₁ μ₂ f g h).support) :
    p.1 ∈ μ₁.support ∧ p.2 ∈ μ₂.support ∧ f p.1 = g p.2 := by
  classical
  supp_cases hp [pmfPullback] with ⟨c, hc, ha⟩
  rcases ha with ⟨a, ha, rfl⟩
  have hgb : (μ₁.map f) (g c) ≠ 0 := by
    rw [← h, ← PMF.mem_support_iff, PMF.mem_support_map_iff]
    exact ⟨c, hc, rfl⟩
  rw [PMF.mem_support_iff] at ha
  simp only [fiberKernel, hgb, ↓reduceDIte] at ha
  change (if f a = g c then μ₁ a / (μ₁.map f) (g c) else 0) ≠ 0 at ha
  split_ifs at ha with hfg
  · exact ⟨(PMF.mem_support_iff _ _).mpr fun h0 => ha (by simp [h0]), hc, hfg⟩
  · exact absurd rfl ha

/-- Congruence of `PMF.map` for functions agreeing on `μ.support`. -/
theorem pmfMap_congr_on {α : Type u} {β : Type v} (μ : PMF α) {f g : α → β}
    (h : ∀ a ∈ μ.support, f a = g a) : μ.map f = μ.map g := by
  ext b
  simp only [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff] at ha
    push Not at ha
    simp [ha]

/-! ## §2. Tight `ExecCodeDistBounded` bridge for `compileCodeRand` -/

private inductive CanReach {B : Basis} {r : ℕ} (w L : ℕ) : Code B r → Data r → Data r → Prop
  | skip {x} : CanReach w L .skip x x
  | op {o x y} : o.BoundedAccess L x → o.eval w x = some y → CanReach w L (.op o) x y
  | rand {d s x} (k : Fin (x.regs s + 1)) :
      Fits w (x.regs s) → CanReach w L (.rand d s) x (x.set d k.val)
  | seq {c₁ c₂ x y z} : CanReach w L c₁ x y → CanReach w L c₂ y z → CanReach w L (.seq c₁ c₂) x z
  | branch_pos {t p q x y} : t.Holds x → CanReach w L p x y → CanReach w L (.branch t p q) x y
  | branch_neg {t p q x y} : ¬t.Holds x → CanReach w L q x y → CanReach w L (.branch t p q) x y
  | loop_exit {t b x} : ¬t.Holds x → CanReach w L (.loop t b) x x
  | loop_iter {t b x y z} :
      t.Holds x → CanReach w L b x y → CanReach w L (.loop t b) y z → CanReach w L (.loop t b) x z
  | loopUntil_exit {t b x} : t.Holds x → CanReach w L (.loopUntil t b) x x
  | loopUntil_iter {t b x y z} : ¬t.Holds x → CanReach w L b x y →
      CanReach w L (.loopUntil t b) y z → CanReach w L (.loopUntil t b) x z

private inductive CanFault {B : Basis} {r : ℕ} (w L : ℕ) : Code B r → Data r → Prop
  | op_eval {o x} : o.eval w x = none → CanFault w L (.op o) x
  | op_bound {o x} : ¬o.BoundedAccess L x → CanFault w L (.op o) x
  | rand {d s x} : ¬Fits w (x.regs s) → CanFault w L (.rand d s) x
  | seq_left {c₁ c₂ x} : CanFault w L c₁ x → CanFault w L (.seq c₁ c₂) x
  | seq_right {c₁ c₂ x y} : CanReach w L c₁ x y → CanFault w L c₂ y → CanFault w L (.seq c₁ c₂) x
  | branch_pos {t p q x} : t.Holds x → CanFault w L p x → CanFault w L (.branch t p q) x
  | branch_neg {t p q x} : ¬t.Holds x → CanFault w L q x → CanFault w L (.branch t p q) x
  | loop_body {t b x} : t.Holds x → CanFault w L b x → CanFault w L (.loop t b) x
  | loop_rest {t b x y} :
      t.Holds x → CanReach w L b x y → CanFault w L (.loop t b) y → CanFault w L (.loop t b) x
  | loopUntil_body {t b x} : ¬t.Holds x → CanFault w L b x → CanFault w L (.loopUntil t b) x
  | loopUntil_rest {t b x y} : ¬t.Holds x → CanReach w L b x y →
      CanFault w L (.loopUntil t b) y → CanFault w L (.loopUntil t b) x

private theorem evalResizable_spec {B : Basis} {r w : ℕ} {o : Op B r} {x y : RData r}
    (h : evalResizable w o x = some y) :
    o.BoundedAccess x.frontier x.toData ∧ o.eval w x.toData = some y.toData ∧
      y.frontier = x.frontier := by
  cases o with
  | const d v =>
    simp only [evalResizable, RData.put, Op.BoundedAccess, Op.eval, Data.put] at h ⊢
    split_ifs at h ⊢
    cases h
    exact ⟨trivial, rfl, rfl⟩
  | copy d s =>
    simp only [evalResizable, Op.BoundedAccess, Op.eval] at h ⊢
    cases h
    exact ⟨trivial, rfl, rfl⟩
  | alu f d args =>
    simp only [evalResizable, Bind.bind, Option.bind] at h
    cases hi : B.interp w f (x.regs ∘ args) with
    | none => simp [hi] at h
    | some v =>
      simp only [hi, RData.put] at h
      split_ifs at h with hf
      cases h
      exact ⟨trivial, by simp [Op.eval, hi, Data.put, hf], rfl⟩
  | load d a =>
    simp only [evalResizable] at h
    split_ifs at h with hlt
    cases h
    exact ⟨hlt, rfl, rfl⟩
  | store a s =>
    simp only [evalResizable] at h
    split_ifs at h with hlt
    cases h
    exact ⟨hlt, by simp [Op.eval, RData.toData, RData.write, Data.write], rfl⟩

private theorem not_canFault_of_demonicExec {B : Basis} {r w L_peak n : ℕ} {cr : RCode B r}
    {xr : RData r} {Q : RData r → Prop} (hd : RDemonicExec w L_peak cr xr n Q) :
    ∀ {c : Code B r}, cr = RCode.ofCode c →
      ¬CanFault w xr.frontier c xr.toData ∧
      ∀ y, CanReach w xr.frontier c xr.toData y → Q ⟨y.regs, y.mem, xr.frontier⟩ := by
  induction hd with
  | skip _ hp =>
    rintro (_ | ⟨_ | _⟩ | _ | _ | _ | _) hc <;> cases hc
    exact ⟨(fun hf => nomatch hf), fun y hr => by
      cases hr
      exact hp⟩
  | op _ hev hp =>
    rintro (_ | ⟨o | _⟩ | _ | _ | _ | _) hc <;> cases hc
    obtain ⟨hb, he, hfr⟩ := evalResizable_spec hev
    refine ⟨fun hf => by cases hf <;> simp_all, fun y hr => ?_⟩
    cases hr
    rename_i h
    rw [he, Option.some.injEq] at h
    rw [← h, ← hfr]
    exact hp
  | grow | shrink =>
    rintro (_ | ⟨_ | _⟩ | _ | _ | _ | _) hc <;> cases hc
  | rand _ hfit hp =>
    rintro (_ | ⟨_ | p⟩ | _ | _ | _ | _) hc <;> cases hc
    exact ⟨fun hf => by
      cases hf
      exact ‹¬Fits w _› hfit,
      fun y hr => by
        cases hr
        rename_i k _
        exact hp k.val (Nat.lt_succ_iff.mp k.isLt)⟩
  | seq _ _ ih₁ ih₂ =>
    rintro (_ | ⟨_ | _⟩ | ⟨c₁, c₂⟩ | _ | _ | _) hc <;> cases hc
    obtain ⟨hnf₁, hr₁⟩ := ih₁ rfl
    refine ⟨fun hf => ?_, fun y hr => ?_⟩
    · cases hf with
      | seq_left h => exact hnf₁ h
      | seq_right h₁ h₂ => exact (ih₂ _ (hr₁ _ h₁) rfl).1 h₂
    · cases hr with
      | seq h₁ h₂ => exact (ih₂ _ (hr₁ _ h₁) rfl).2 y h₂
  | branch_pos ht _ ih | branch_neg ht _ ih =>
    rintro (_ | ⟨_ | _⟩ | _ | ⟨cond, pos, neg⟩ | _ | _) hc <;> cases hc
    obtain ⟨hnf, hr⟩ := ih rfl
    exact ⟨fun hf => by cases hf <;> tauto, fun y h => by cases h <;> tauto⟩
  | loop_exit _ ht hp | loopUntil_exit _ ht hp =>
    rintro (_ | ⟨_ | _⟩ | _ | _ | ⟨cond, body⟩ | ⟨cond, body⟩) hc <;> cases hc
    exact ⟨fun hf => by cases hf <;> contradiction, fun y hr => by cases hr <;> tauto⟩
  | loop_iter ht _ _ ihb ihl =>
    rintro (_ | ⟨_ | _⟩ | _ | _ | ⟨cond, body⟩ | _) hc <;> cases hc
    obtain ⟨hnf, hr⟩ := ihb rfl
    refine ⟨fun hf => ?_, fun y h => ?_⟩
    · cases hf with
      | loop_body _ h => exact hnf h
      | loop_rest _ h₁ h₂ => exact (ihl _ (hr _ h₁) rfl).1 h₂
    · cases h with
      | loop_exit hnt => exact absurd ht hnt
      | loop_iter _ h₁ h₂ => exact (ihl _ (hr _ h₁) rfl).2 y h₂
  | loopUntil_iter ht _ _ ihb ihl =>
    rintro (_ | ⟨_ | _⟩ | _ | _ | _ | ⟨cond, body⟩) hc <;> cases hc
    obtain ⟨hnf, hr⟩ := ihb rfl
    refine ⟨fun hf => ?_, fun y h => ?_⟩
    · cases hf with
      | loopUntil_body _ h => exact hnf h
      | loopUntil_rest _ h₁ h₂ => exact (ihl _ (hr _ h₁) rfl).1 h₂
    · cases h with
      | loopUntil_exit h => exact absurd h ht
      | loopUntil_iter _ h₁ h₂ => exact (ihl _ (hr _ h₁) rfl).2 y h₂
  | mono _ _ hPQ ih =>
    intro c hc
    obtain ⟨hnf, hr⟩ := ih hc
    exact ⟨hnf, fun y hy => hPQ _ (hr y hy)⟩

private theorem not_canFault_loop_geom {B : Basis} {r w : ℕ} {cond : Cond r} {body : Code B r}
    {I Q : RData r → Prop} {μ_body : RData r → PMF (RData r)} {p_exit : ℝ≥0∞}
    (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (hinv : ∀ z, I z → cond.Holds z.toData → ∀ y ∈ (μ_body z).support, RLoopStateInv cond I Q y)
    (hpx : ∀ z, I z → cond.Holds z.toData →
      p_exit ≤ (μ_body z).toOuterMeasure {y : RData r | ¬cond.Holds y.toData})
    (ihb : ∀ z, I z → cond.Holds z.toData → ¬CanFault w z.frontier body z.toData ∧
      ∀ y, CanReach w z.frontier body z.toData y → ⟨y.regs, y.mem, z.frontier⟩ ∈ (μ_body z).support)
    {xr : RData r} (hxr : RLoopStateInv cond I Q xr) :
    ¬CanFault w xr.frontier (.loop cond body) xr.toData ∧
      ∀ y, CanReach w xr.frontier (.loop cond body) xr.toData y →
        ⟨y.regs, y.mem, xr.frontier⟩ ∈ (loopExitRPMF cond μ_body xr).support := by
  refine ⟨fun hf => ?_, fun y hr => ?_⟩
  · have go : ∀ {c' x'}, CanFault w xr.frontier c' x' → ∀ z : RData r,
        z.toData = x' → z.frontier = xr.frontier → c' = .loop cond body →
        RLoopStateInv cond I Q z → False := by
      intro c' x' hcf
      induction hcf with
      | loop_body ht hb =>
        intro z hx hfr heq hzi
        cases heq
        rcases z with ⟨zr, zm, zf⟩
        cases hx
        cases hfr
        exact hzi.elim (fun ⟨_, hI⟩ => (ihb _ hI ht).1 hb) fun ⟨hnt, _⟩ => hnt ht
      | loop_rest ht hrb _ ihr =>
        intro z hx hfr heq hzi
        cases heq
        rcases z with ⟨zr, zm, zf⟩
        cases hx
        cases hfr
        have hI := hzi.elim And.right fun ⟨hnt, _⟩ => absurd ht hnt
        exact ihr ⟨_, _, xr.frontier⟩ rfl rfl rfl (hinv _ hI ht _ ((ihb _ hI ht).2 _ hrb))
      | _ => intro _ _ _ heq; cases heq
    exact go hf xr rfl rfl rfl hxr
  · have go : ∀ {c' x' y'}, CanReach w xr.frontier c' x' y' → ∀ z : RData r,
        z.toData = x' → z.frontier = xr.frontier → c' = .loop cond body →
        RLoopStateInv cond I Q z →
        ⟨y'.regs, y'.mem, xr.frontier⟩ ∈ (loopExitRPMF cond μ_body z).support := by
      intro c' x' y' hcr
      induction hcr with
      | loop_exit hnt =>
        intro z hx hfr heq _
        cases heq
        rcases z with ⟨zr, zm, zf⟩
        cases hx
        cases hfr
        rw [loopExitRPMF_of_not_holds hnt, PMF.mem_support_pure_iff]
        rfl
      | loop_iter ht hrb _ _ ihr =>
        intro z hx hfr heq hzi
        cases heq
        rcases z with ⟨zr, zm, zf⟩
        cases hx
        cases hfr
        have hI := hzi.elim And.right fun ⟨hnt, _⟩ => absurd ht hnt
        have hmem := (ihb _ hI ht).2 _ hrb
        rw [loopExitRPMF_of_holds hp_pos hp_top hinv hpx hI ht, PMF.mem_support_bind_iff]
        exact ⟨_, hmem, ihr _ rfl rfl rfl (hinv _ hI ht _ hmem)⟩
      | _ => intro _ _ _ heq; cases heq
    exact go hr xr rfl rfl rfl hxr

private theorem not_canFault_of_execRCodeDist {B : Basis} {r w L_peak : ℕ} {cr : RCode B r}
    {xr : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞} (h : ExecRCodeDist w cr xr μ T L_peak) :
    ∀ {c : Code B r}, cr = RCode.ofCode c →
      ¬CanFault w xr.frontier c xr.toData ∧
      ∀ y, CanReach w xr.frontier c xr.toData y → ⟨y.regs, y.mem, xr.frontier⟩ ∈ μ.support := by
  induction h with
  | of_demonicExec hd =>
    intro c hc
    obtain ⟨hnf, hr⟩ := not_canFault_of_demonicExec hd hc
    exact ⟨hnf, fun y hy => by rw [PMF.mem_support_pure_iff]; exact hr y hy⟩
  | rand _ hfit =>
    intro c hc
    cases c with
    | op g =>
      cases g with
      | inl o => cases hc
      | inr p =>
        cases hc
        refine ⟨fun hf => by cases hf; exact ‹¬Fits w _› hfit, fun y hr => ?_⟩
        cases hr with
        | rand k _ =>
          rw [PMF.mem_support_map_iff]
          exact ⟨⟨k.val, k.isLt⟩, by
            rw [ProbComp.eval_unifFin, PMF.mem_support_iff]
            simp [Cslib.Probability.PMF.uniformOfFintype, Cslib.Probability.PMF.uniformOfFinset],
            rfl⟩
    | _ => simp [RCode.ofCode] at hc
  | mono _ _ ih | mono_peak _ _ ih => exact fun hc => ih hc
  | seq _ _ ih₁ ih₂ =>
    intro c hc
    cases c with
    | seq c₁ c₂ =>
      cases hc
      obtain ⟨hnf₁, hr₁⟩ := ih₁ rfl
      refine ⟨fun hf => ?_, fun y hr => ?_⟩
      · cases hf with
        | seq_left h => exact hnf₁ h
        | seq_right h₁ h₂ => exact (ih₂ _ (hr₁ _ h₁) rfl).1 h₂
      · cases hr with
        | seq h₁ h₂ =>
          exact (PMF.mem_support_bind_iff ..).mpr ⟨_, hr₁ _ h₁, (ih₂ _ (hr₁ _ h₁) rfl).2 y h₂⟩
    | op g => cases g <;> simp [RCode.ofCode] at hc
    | _ => simp [RCode.ofCode] at hc
  | branch_pos ht _ ih | branch_neg ht _ ih =>
    intro c hc
    cases c with
    | branch cond pos neg =>
      cases hc
      obtain ⟨hnf, hr⟩ := ih rfl
      exact ⟨fun hf => by cases hf <;> tauto, fun y h => by cases h <;> tauto⟩
    | op g => cases g <;> simp [RCode.ofCode] at hc
    | _ => simp [RCode.ofCode] at hc
  | loop_iter ht _ _ ihb ihl =>
    intro c hc
    cases c with
    | loop cond body =>
      cases hc
      obtain ⟨hnf, hr⟩ := ihb rfl
      refine ⟨fun hf => ?_, fun y h => ?_⟩
      · cases hf with
        | loop_body _ h => exact hnf h
        | loop_rest _ h₁ h₂ => exact (ihl _ (hr _ h₁) rfl).1 h₂
      · cases h with
        | loop_exit hnt => exact absurd ht hnt
        | loop_iter _ h₁ h₂ =>
          exact (PMF.mem_support_bind_iff ..).mpr ⟨_, hr _ h₁, (ihl _ (hr _ h₁) rfl).2 y h₂⟩
    | op g => cases g <;> simp [RCode.ofCode] at hc
    | _ => simp [RCode.ofCode] at hc
  | loopUntil_iter ht _ _ ihb ihl =>
    intro c hc
    cases c with
    | loopUntil cond body =>
      cases hc
      obtain ⟨hnf, hr⟩ := ihb rfl
      refine ⟨fun hf => ?_, fun y h => ?_⟩
      · cases hf with
        | loopUntil_body _ h => exact hnf h
        | loopUntil_rest _ h₁ h₂ => exact (ihl _ (hr _ h₁) rfl).1 h₂
      · cases h with
        | loopUntil_exit h => exact absurd h ht
        | loopUntil_iter _ h₁ h₂ =>
          exact (PMF.mem_support_bind_iff ..).mpr ⟨_, hr _ h₁, (ihl _ (hr _ h₁) rfl).2 y h₂⟩
    | op g => cases g <;> simp [RCode.ofCode] at hc
    | _ => simp [RCode.ofCode] at hc
  | loop_geometric _ _ hp_pos hp_top _ _ hinv hpx _ hxr ihb =>
    intro c hc
    cases c with
    | loop cond body =>
      cases hc
      exact not_canFault_loop_geom hp_pos hp_top hinv hpx (fun z hI ht => ihb z hI ht rfl) hxr
    | op g => cases g <;> simp [RCode.ofCode] at hc
    | _ => simp [RCode.ofCode] at hc

private inductive LoopStar {B : Basis} {r : ℕ} (w L : ℕ) (cond : Cond r) (body : Code B r)
    (x : Data r) : Data r → Prop
  | refl : LoopStar w L cond body x x
  | step {y z} : LoopStar w L cond body x y → cond.Holds y → CanReach w L body y z →
      LoopStar w L cond body x z

private theorem loopStar_to_canReach {B : Basis} {r w L : ℕ} {cond : Cond r} {body : Code B r}
    {x y z : Data r} (hs : LoopStar w L cond body x y) (hz : CanReach w L (.loop cond body) y z) :
    CanReach w L (.loop cond body) x z := by
  induction hs with
  | refl => exact hz
  | step _ ht hb ih => exact ih (.loop_iter ht hb hz)

private theorem execRandBounded_of_not_canFault {B : Basis} {r w L : ℕ} {c : Code B r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (hm : ExecRand w c x m) (hnf : ¬CanFault w L c x) :
    ExecRandBounded w L c x m ∧ ∀ z ∈ m.support, CanReach w L c x z.1 := by
  induction hm with
  | skip => exact ⟨Cslib.Program.ExecRand.skip, fun z hz => by supp_cases hz; exact .skip⟩
  | op hev =>
    have hb : _ := Classical.byContradiction fun hnb => hnf (.op_bound hnb)
    exact ⟨.op hb hev, fun z hz => by supp_cases hz; exact .op hb hev⟩
  | rand hfit =>
    exact ⟨.rand hfit, fun z hz => by supp_cases hz with ⟨k, rfl⟩; exact .rand k hfit⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h1, hr1⟩ := ih₁ fun hf => hnf (.seq_left hf)
    have h2 := fun z hz => ih₂ z hz fun hf => hnf (.seq_right (hr1 z hz) hf)
    exact ⟨Cslib.Program.ExecRand.seq h1 fun z hz => (h2 z hz).1, fun w hw => by
      supp_cases hw with ⟨a, ha, b, hb, rfl⟩
      exact .seq (hr1 a ha) ((h2 a ha).2 b hb)⟩
  | branch_pos ht _ ih =>
    obtain ⟨h1, hr1⟩ := ih fun hf => hnf (.branch_pos ht hf)
    exact ⟨Cslib.Program.ExecRand.branch_pos ht h1, fun w hw => by
      supp_cases hw with ⟨a, ha, rfl⟩; exact .branch_pos ht (hr1 a ha)⟩
  | branch_neg ht _ ih =>
    obtain ⟨h1, hr1⟩ := ih fun hf => hnf (.branch_neg ht hf)
    exact ⟨Cslib.Program.ExecRand.branch_neg ht h1, fun w hw => by
      supp_cases hw with ⟨a, ha, rfl⟩; exact .branch_neg ht (hr1 a ha)⟩
  | loop_exit ht =>
    exact ⟨Cslib.Program.ExecRand.loop_exit ht, fun z hz => by supp_cases hz; exact .loop_exit ht⟩
  | loop_iter ht _ _ ihb ihl =>
    obtain ⟨h1, hr1⟩ := ihb fun hf => hnf (.loop_body ht hf)
    have h2 := fun z hz => ihl z hz fun hf => hnf (.loop_rest ht (hr1 z hz) hf)
    exact ⟨Cslib.Program.ExecRand.loop_iter ht h1 fun z hz => (h2 z hz).1, fun w hw => by
      supp_cases hw with ⟨a, ha, b, hb, rfl⟩
      exact .loop_iter ht (hr1 a ha) ((h2 a ha).2 b hb)⟩
  | loopUntil_exit ht =>
    exact ⟨Cslib.Program.ExecRand.loopUntil_exit ht,
      fun z hz => by supp_cases hz; exact .loopUntil_exit ht⟩
  | loopUntil_iter ht _ _ ihb ihl =>
    obtain ⟨h1, hr1⟩ := ihb fun hf => hnf (.loopUntil_body ht hf)
    have h2 := fun z hz => ihl z hz fun hf => hnf (.loopUntil_rest ht (hr1 z hz) hf)
    exact ⟨Cslib.Program.ExecRand.loopUntil_iter ht h1 fun z hz => (h2 z hz).1, fun w hw => by
      supp_cases hw with ⟨a, ha, b, hb, rfl⟩
      exact .loopUntil_iter ht (hr1 a ha) ((h2 a ha).2 b hb)⟩

private theorem execCodeDistBounded_of_not_canFault {B : Basis} {r w L : ℕ} {c : Code B r}
    {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞} (h : ExecCodeDist w c x μ T)
    (hnf : ¬CanFault w L c x) :
    ExecCodeDistBounded w L c x μ T ∧ ∀ y ∈ μ.support, CanReach w L c x y := by
  induction h with
  | of_execRand hm =>
    obtain ⟨hmb, hr⟩ := execRandBounded_of_not_canFault hm hnf
    exact ⟨.of_execRandBounded hmb, fun y hy => by
      rw [ProbComp.support_eval] at hy
      supp_cases hy with ⟨z, hz, rfl⟩
      exact hr z hz⟩
  | mono _ hle ih => exact let ⟨hb, hr⟩ := ih hnf; ⟨.mono hb hle, hr⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h1, hr1⟩ := ih₁ fun hf => hnf (.seq_left hf)
    have h2 := fun y hy => ih₂ y hy fun hf => hnf (.seq_right (hr1 y hy) hf)
    exact ⟨.seq h1 fun y hy => (h2 y hy).1, fun z hz => by
      obtain ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff ..).mp hz
      exact .seq (hr1 y hy) ((h2 y hy).2 z hzy)⟩
  | branch_pos ht _ ih =>
    obtain ⟨h1, hr1⟩ := ih fun hf => hnf (.branch_pos ht hf)
    exact ⟨.branch_pos ht h1, fun y hy => .branch_pos ht (hr1 y hy)⟩
  | branch_neg ht _ ih =>
    obtain ⟨h1, hr1⟩ := ih fun hf => hnf (.branch_neg ht hf)
    exact ⟨.branch_neg ht h1, fun y hy => .branch_neg ht (hr1 y hy)⟩
  | loop_iter ht _ _ ihb ihl =>
    obtain ⟨h1, hr1⟩ := ihb fun hf => hnf (.loop_body ht hf)
    have h2 := fun y hy => ihl y hy fun hf => hnf (.loop_rest ht (hr1 y hy) hf)
    exact ⟨.loop_iter ht h1 fun y hy => (h2 y hy).1, fun z hz => by
      obtain ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff ..).mp hz
      exact .loop_iter ht (hr1 y hy) ((h2 y hy).2 z hzy)⟩
  | @loop_geometric cond body I Q μ_body _ _ p_exit x₀ hp_pos hp_top _ hB hinv hpx hx₀ ihb =>
    let I' z := I z ∧ ¬CanFault w L (.loop cond body) z ∧ LoopStar w L cond body x₀ z
    let Q' z := Q z ∧ LoopStar w L cond body x₀ z
    have hinv' : ∀ z, I' z → cond.Holds z →
        ∀ y ∈ (μ_body z).support, LoopStateInv cond I' Q' y := by
      intro z ⟨hI, hnfz, hst⟩ ht y hy
      have hrb := (ihb z hI ht fun hf => hnfz (.loop_body ht hf)).2 y hy
      exact (hinv z hI ht y hy).elim
        (fun ⟨hcy, hIy⟩ => Or.inl ⟨hcy, hIy, fun hf => hnfz (.loop_rest ht hrb hf),
          .step hst ht hrb⟩)
        (fun ⟨hcy, hQy⟩ => Or.inr ⟨hcy, hQy, .step hst ht hrb⟩)
    have hx₀' : LoopStateInv cond I' Q' x₀ := hx₀.elim
      (fun ⟨hc, hI⟩ => Or.inl ⟨hc, hI, hnf, .refl⟩) (fun ⟨hc, hQ⟩ => Or.inr ⟨hc, hQ, .refl⟩)
    refine ⟨.loop_geometric I' Q' hp_pos hp_top
      (fun z ⟨hI, hnfz, _⟩ ht => (ihb z hI ht fun hf => hnfz (.loop_body ht hf)).1)
      (fun z ⟨hI, _, _⟩ ht => hB z hI ht) hinv' (fun z ⟨hI, _, _⟩ ht => hpx z hI ht) hx₀',
      fun y hy => ?_⟩
    obtain ⟨⟨hny, _, hst⟩, _⟩ := mem_support_loopExitPMF hp_pos hp_top hinv'
      (fun z ⟨hI, _, _⟩ ht => hpx z hI ht) hx₀' hy
    exact loopStar_to_canReach hst (.loop_exit hny)

private theorem canReach_mem_eq_of_ge {B : Basis} {r w L : ℕ} {c : Code B r} {x y : Data r}
    (hr : CanReach w L c x y) {a : ℕ} (ha : L ≤ a) : y.mem a = x.mem a := by
  induction hr with
  | skip | rand | loop_exit | loopUntil_exit => rfl
  | @op o x _ hb hev =>
    cases o <;> simp only [Op.BoundedAccess, Op.eval, Data.put, Bind.bind, Option.bind] at hb hev
    · split_ifs at hev; cases hev; rfl
    · cases hev; rfl
    · rename_i f d args
      cases hi : B.interp w f (x.regs ∘ args) with
      | none => rw [hi] at hev; cases hev
      | some v =>
        rw [hi] at hev
        dsimp only at hev
        split_ifs at hev
        cases hev
        rfl
    · cases hev
      rfl
    · rename_i addr val
      cases hev
      simp [Data.write, show a ≠ x.regs addr by omega]
  | seq _ _ ih₁ ih₂ | loop_iter _ _ _ ih₁ ih₂ | loopUntil_iter _ _ _ ih₁ ih₂ =>
    exact ih₂.trans ih₁
  | branch_pos _ _ ih | branch_neg _ _ ih => exact ih

/-- Per-source-step expected instruction dilation of `compileCodeRand isExact C a c`. -/
abbrev randStepFactor (C a w₁ w₂ maxBits : ℕ) : ℕ :=
  if w₁ ≤ w₂ then singleStepFactor else randMultiStepFactor C a maxBits

/-- Per-call runtime-dispatch and bidirectional conversion overhead of `compileCodeRand`. -/
abbrev randBodyOverhead (r C a w₁ w₂ : ℕ) : ℕ :=
  if w₁ ≤ w₂ then randBidirOverhead r C a else 2

/-- Total randomized setup overhead outside `compileCodeRand isExact C a P.initSetup`. -/
abbrev randSetupOverhead (r C a k_init w₁ w₂ srcBase space : ℕ) : ℕ :=
  initPrefixSteps r (3 * oversampleCap C a) k_init w₁ srcBase space +
    randBodyOverhead r C a w₁ w₂ + setFrontierSteps (packedWords (space + srcBase) w₁ w₂)

/-- Upgrade `compileCodeRand_execCodeDist` to tight `ExecCodeDistBounded w₂ (base + packedWords S
w₁ w₂)` using `compileCodeRand_execRCodeDist`, preserving `mem` at all addresses `≥ base +
packedWords S w₁ w₂`. -/
theorem compileCodeRand_execCodeDistBounded {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} (hlf : IsLoopUntilFree c) {src : Data r}
    {tgt : Data (randBidirRegs r C a)} {m : ProbComp (Data r × ℕ)} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m) :
    let D := 3 * oversampleCap C a
    let L := base + packedWords S w₁ w₂
    let T_tgt : ℝ≥0∞ := (randStepFactor C a w₁ w₂ (maxConstBits c) : ℝ≥0∞) *
        ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + (randBodyOverhead r C a w₁ w₂ : ℝ≥0∞)
    ∃ μ, ExecCodeDistBounded w₂ L (compileCodeRand isExact C a c) tgt μ T_tgt ∧
      (∀ z ∈ μ.support, z.Bounded w₂ ∧
        Modifies (Block.mk base (packedWords S w₁ w₂)).footprint tgt.mem z.mem ∧
        MultiRel r D base S w₁ w₂
          (decodeMultiData r D base S w₁ w₂ src.mem (z.comap (Fin.castAdd r)))
          (z.comap (Fin.castAdd r))) ∧
      μ.map (fun z => decodeMultiData r D base S w₁ w₂ src.mem (z.comap (Fin.castAdd r))) =
        (Prod.fst <$> m).eval := by
  obtain ⟨μ, hcd, hsupp, hmap⟩ := compileCodeRand_execCodeDist hw₂ hC hfit hlf htb hrel h
  obtain ⟨_, hrcd, _, _⟩ := compileCodeRand_execRCodeDist hw₂ hC hfit htb hrel h
  have hnf := (not_canFault_of_execRCodeDist hrcd rfl).1
  obtain ⟨hcdb, hreach⟩ := execCodeDistBounded_of_not_canFault hcd hnf
  refine ⟨μ, hcdb.mono (le_of_eq (by
      dsimp only [randStepFactor, randBodyOverhead]
      split_ifs <;> simp)),
    fun z hz => ?_, hmap⟩
  obtain ⟨hzb, hlo, hrel'⟩ := hsupp z hz
  exact ⟨hzb, modifies_packed hlo fun _ ha => canReach_mem_eq_of_ge (hreach z hz) ha, hrel'⟩

/-- Pack `inRegs`, run `compileCodeRand isExact C a c`, and unpack `outRegs` into caller lanes. -/
def wrapRandBidirBody (isExact : Bool) (C a : ℕ) {r : ℕ} (inRegs outRegs : List (Fin r))
    (c : Code (wordBasis isExact) r) : Code .exact (randBidirRegs r C a) :=
  .seq (packSelectedRegs r (3 * oversampleCap C a) inRegs)
    (.seq (compileCodeRand isExact C a c) (unpackSelectedRegs r (3 * oversampleCap C a) outRegs))

private theorem execWithin_regOnly_toDist {r w₂ L T : ℕ} {c : Code .exact r} {x y : Data r}
    (hreg : IsRegOnlyCode c) (h : ExecWithin w₂ c x y T) :
    ExecCodeDistBounded w₂ L c x (PMF.pure y) (T : ℝ≥0∞) := by
  obtain ⟨n, hn, hex⟩ := ExecBounded.of_execWithin_regOnly (L := L) hreg h
  exact (ExecCodeDistBounded.of_execBoundedExact hex).mono (Nat.cast_le.mpr hn)

/-- Finite-depth `ExecRandBounded` execution predicate matching expected step budget `T`. -/
@[expose] def HasExecRandBounded {B : Basis} {r : ℕ} (w S : ℕ) (c : Code B r) (x : Data r)
    (μ : PMF (Data r)) (T : ℝ≥0∞) : Prop :=
  ∃ m, ExecRandBounded w S c x m ∧ (Prod.fst <$> m).eval = μ ∧
    ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) ≤ T

/-- Lift a `HasExecRandBounded` execution through `wrapRandBidirBody` under tight
`ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)`. -/
theorem wrapRandBidirBody_execCodeDistBounded {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (inRegs outRegs : List (Fin r)) {c : Code (wordBasis isExact) r} (hlf : IsLoopUntilFree c)
    {src : Data r} {tgt : Data (randBidirRegs r C a)} {μ_src : PMF (Data r)} {T_src : ℝ≥0∞}
    (htb : tgt.Bounded w₂) (htail : ∀ k, S ≤ k → src.mem k = 0)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (hfit_in : ∀ i ∈ inRegs, Fits w₁ (tgt.regs (lane r (3 * oversampleCap C a) i)))
    (h : HasExecRandBounded w₁ S c (updateFromLanes r (3 * oversampleCap C a) inRegs tgt.regs src)
      μ_src T_src) :
    let D := 3 * oversampleCap C a
    let L := base + packedWords S w₁ w₂
    let T_tgt : ℝ≥0∞ := (randStepFactor C a w₁ w₂ (maxConstBits c) : ℝ≥0∞) * T_src +
      ((randBodyOverhead r C a w₁ w₂ + ioOverhead D inRegs.length outRegs.length : ℕ) : ℝ≥0∞)
    ∃ μ, ExecCodeDistBounded w₂ L (wrapRandBidirBody isExact C a inRegs outRegs c) tgt μ T_tgt ∧
      (∀ z ∈ μ.support, z.Bounded w₂ ∧
        Modifies (Block.mk base (packedWords S w₁ w₂)).footprint tgt.mem z.mem ∧
        MultiRel r D base S w₁ w₂ (fixedDecode r D base S w₁ w₂ z) (z.comap (Fin.castAdd r)) ∧
        ∀ i ∈ outRegs, z.regs (lane r D i) =
          min ((fixedDecode r D base S w₁ w₂ z).regs i) (2 ^ w₂ - 1)) ∧
      μ.map (fixedDecode r D base S w₁ w₂) = μ_src := by
  classical
  set D := 3 * oversampleCap C a
  set L := base + packedWords S w₁ w₂
  obtain ⟨m, hm, hm_eval, hm_exp⟩ := h
  have hcap := two_pow_le_radix_pow (width_le_three_mul_half hw₂ (cap_mul_le (a := a) hC))
  obtain ⟨u, hu, hub, hum, _, hru⟩ := packSelectedRegs_exec hw₂ hcap inRegs htb hrel hfit_in
  obtain ⟨μ_mid, hmid, hsupp_mid, hmap_mid⟩ :=
    compileCodeRand_execCodeDistBounded hw₂ hC hfit hlf hub hru hm
  have hzero : (updateFromLanes r D inRegs tgt.regs src).mem =
      fun k => if k < S then src.mem k else 0 :=
    funext fun k => by split_ifs with hk; exacts [rfl, htail k (Nat.not_lt.mp hk)]
  have hdec_eq : ∀ v : Data (randBidirRegs r C a),
      decodeMultiData r D base S w₁ w₂ (updateFromLanes r D inRegs tgt.regs src).mem
        (v.comap (Fin.castAdd r)) = fixedDecode r D base S w₁ w₂ v := fun v => by
    ext k
    · rfl
    · dsimp [decodeMultiData, fixedDecode, updateFromLanes]
      split_ifs with hk
      · rfl
      · exact htail k (Nat.not_lt.mp hk)
  let unpackFn (v : Data (randBidirRegs r C a)) : Data (randBidirRegs r C a) :=
    if hv : v.Bounded w₂ ∧ MultiRel r D base S w₁ w₂ (fixedDecode r D base S w₁ w₂ v)
        (v.comap (Fin.castAdd r)) then
      (unpackSelectedRegs_exec hw₂ outRegs hv.1 hv.2).choose
    else v
  have hunp : ∀ v ∈ μ_mid.support, ExecCodeDistBounded w₂ L (unpackSelectedRegs r D outRegs) v
      (PMF.pure (unpackFn v)) (unpackSteps D outRegs.length : ℝ≥0∞) ∧
      (unpackFn v).Bounded w₂ ∧ (unpackFn v).mem = v.mem ∧
      MultiRel r D base S w₁ w₂ (fixedDecode r D base S w₁ w₂ v)
        ((unpackFn v).comap (Fin.castAdd r)) ∧
      ∀ i ∈ outRegs, (unpackFn v).regs (lane r D i) =
        min ((fixedDecode r D base S w₁ w₂ v).regs i) (2 ^ w₂ - 1) := fun v hv => by
    obtain ⟨hvb, _, hvr⟩ := hsupp_mid v hv
    rw [hdec_eq v] at hvr
    have hc : v.Bounded w₂ ∧ MultiRel r D base S w₁ w₂ (fixedDecode r D base S w₁ w₂ v)
        (v.comap (Fin.castAdd r)) := ⟨hvb, hvr⟩
    obtain ⟨hy, hyb, hym, hry, hyout, _⟩ :=
      (unpackSelectedRegs_exec hw₂ outRegs hc.1 hc.2).choose_spec
    have huf : unpackFn v = (unpackSelectedRegs_exec hw₂ outRegs hc.1 hc.2).choose := by
      dsimp only [unpackFn]
      split_ifs
      rfl
    rw [huf]
    exact ⟨execWithin_regOnly_toDist (unpackSelectedRegs_isRegOnlyCode r D outRegs) hy,
      hyb, hym, hry, hyout⟩
  have h1 := execWithin_regOnly_toDist (L := L) (packSelectedRegs_isRegOnlyCode r D inRegs) hu
  have h23 := hmid.seq (fun v hv => (hunp v hv).1)
  have hcost : (packSteps D inRegs.length : ℝ≥0∞) +
      (((randStepFactor C a w₁ w₂ (maxConstBits c) : ℝ≥0∞) *
          ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + (randBodyOverhead r C a w₁ w₂ : ℝ≥0∞)) +
        ∑' v, μ_mid v * (unpackSteps D outRegs.length : ℝ≥0∞)) ≤
      (randStepFactor C a w₁ w₂ (maxConstBits c) : ℝ≥0∞) * T_src +
        ((randBodyOverhead r C a w₁ w₂ +
          ioOverhead D inRegs.length outRegs.length : ℕ) : ℝ≥0∞) := by
    rw [ENNReal.tsum_mul_right, μ_mid.tsum_coe, one_mul]
    simp only [ioOverhead, Nat.cast_add]
    have hmul := mul_le_mul_right hm_exp (randStepFactor C a w₁ w₂ (maxConstBits c) : ℝ≥0∞)
    calc _ = (randStepFactor C a w₁ w₂ (maxConstBits c) : ℝ≥0∞) *
              ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) +
            ((randBodyOverhead r C a w₁ w₂ : ℝ≥0∞) +
              ((packSteps D inRegs.length : ℝ≥0∞) + (unpackSteps D outRegs.length : ℝ≥0∞))) := by
          ac_rfl
      _ ≤ _ := add_le_add_left hmul _
  refine ⟨μ_mid.map unpackFn, (h1.seq_pure h23).congr_dist rfl hcost, fun z hz => ?_, ?_⟩
  · supp_cases hz with ⟨v, hv, rfl⟩
    obtain ⟨_, hmod_v, _⟩ := hsupp_mid v hv
    obtain ⟨_, hyb, hym, hry, hyout⟩ := hunp v hv
    have hf_eq : fixedDecode r D base S w₁ w₂ (unpackFn v) = fixedDecode r D base S w₁ w₂ v :=
      fixedDecode_eq hry fun k hk => by simp [fixedDecode, show ¬k < S by omega]
    exact ⟨hyb, fun k hk => (congrFun hym k).trans ((hmod_v k hk).trans (congrFun hum k)),
      hf_eq ▸ hry, fun i hi => hf_eq ▸ hyout i hi⟩
  · rw [PMF.map_comp, pmfMap_congr_on μ_mid
        (g := fun v => decodeMultiData r D base S w₁ w₂
          (updateFromLanes r D inRegs tgt.regs src).mem (v.comap (Fin.castAdd r)))
        fun v hv => by
      dsimp only [Function.comp_apply]
      rw [fixedDecode_eq (hunp v hv).2.2.2.1
        (fun k hk => by simp [fixedDecode, show ¬k < S by omega]),
        ← hdec_eq v]]
    exact hmap_mid.trans hm_eval

/-! ## §3. Fixed-memory randomized `StateTransitionImpl` and `ObliviousSequenceImpl` -/

/-- Build the compiled `initSetup` body for a fixed-memory randomized adjusted subroutine. -/
def randInitSetup (isExact : Bool) (C a w₁ w₂ srcBase space : ℕ) {r_ds k_init : ℕ}
    (baseReg frontierReg : Fin r_ds) (initParams : Fin k_init → Fin r_ds)
    (initSetup : Code (wordBasis isExact) r_ds) : Code .exact (randBidirRegs r_ds C a) :=
  let D := 3 * oversampleCap C a
  .seq (fixedInitPrefix r_ds D k_init w₁ srcBase space baseReg frontierReg initParams)
    (.seq (compileCodeRand isExact C a initSetup)
      (setFrontierFromBase r_ds D (packedWords (space + srcBase) w₁ w₂)))

/-- Compile a randomized fixed-memory `SubroutineCode (wordBasis isExact) r_ds k_init` onto
`randBidirRegs r_ds C a` registers over `Basis.exact`, packing `[0, space + srcBase)` tightly into
`packedWords (space + srcBase) w₁ w₂` words and initializing `w₁` once inside `initSetup`. -/
@[expose] def adjustRandSubroutineCode (isExact : Bool) (C a w₁ w₂ srcBase space : ℕ)
    {r_ds k_init : ℕ} (P : SubroutineCode (wordBasis isExact) r_ds k_init)
    (inRegs outRegs : List (Fin r_ds)) : SubroutineCode .exact (randBidirRegs r_ds C a) k_init where
  allocSpan := fixedAllocSpan r_ds (3 * oversampleCap C a) (packedWords (space + srcBase) w₁ w₂)
  initSetup := randInitSetup isExact C a w₁ w₂ srcBase space P.baseReg P.frontierReg P.initParams
    P.initSetup
  code := wrapRandBidirBody isExact C a inRegs outRegs P.code
  frontierReg := subFrontierReg r_ds (3 * oversampleCap C a)
  baseReg := subBaseReg r_ds (3 * oversampleCap C a)
  initParams j := lane r_ds (3 * oversampleCap C a) (P.initParams j)
  curReg := subCurReg r_ds (3 * oversampleCap C a)
  zeroReg := subZeroReg r_ds (3 * oversampleCap C a)
  oneReg := subOneReg r_ds (3 * oversampleCap C a)
  incCur := addOp exactAdditiveSimExact (subCurReg r_ds (3 * oversampleCap C a))
    (subCurReg r_ds (3 * oversampleCap C a)) (subOneReg r_ds (3 * oversampleCap C a))
  input := laneInput r_ds (3 * oversampleCap C a) P.input
  output := lane r_ds (3 * oversampleCap C a) P.output

private theorem randSub_setup_exec_gen {isExact : Bool}
    {C a r_ds k_init base srcBase space w₁ w₂ : ℕ} {α : Type z} {params : Fin k_init → ℕ}
    {setupTime : ℝ≥0∞} (P : SubroutineCode (wordBasis isExact) r_ds k_init)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁)
    (hS_fit_w₁ : Fits w₁ (space + srcBase))
    (hfit_end : Fits w₂ (base + packedWords (space + srcBase) w₁ w₂))
    (hbf : P.baseReg ≠ P.frontierReg) (hparams_w₁ : ∀ j, Fits w₁ (params j))
    (hcompat : InitParamsCompat P srcBase space params) (hlf_init : IsLoopUntilFree P.initSetup)
    (getData : α → Data r_ds) (Propν : PMF α → Prop)
    (hsetup_rb : ∀ {x₁ : Data r_ds},
      x₁.Bounded w₁ → x₁.regs P.baseReg = srcBase → x₁.regs P.frontierReg = srcBase + space →
      (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ k ∈ (Block.mk srcBase space).footprint, x₁.mem k = 0) →
      ∃ ν₀ : PMF α, HasExecRandBounded w₁ (space + srcBase) P.initSetup x₁ (ν₀.map getData)
          setupTime ∧ Propν ν₀ ∧
        ∀ u ∈ ν₀.support, Modifies (Block.mk srcBase space).footprint x₁.mem (getData u).mem)
    {x₂ : Data (randBidirRegs r_ds C a)} (hx₂ : x₂.Bounded w₂)
    (hb₂ : x₂.regs (subBaseReg r_ds (3 * oversampleCap C a)) = base)
    (hpar₂ : ∀ j, x₂.regs (lane r_ds (3 * oversampleCap C a) (P.initParams j)) = params j)
    (hz₂ : ∀ k ∈ (Block.mk base (packedWords (space + srcBase) w₁ w₂)).footprint, x₂.mem k = 0) :
    let D := 3 * oversampleCap C a
    let S := space + srcBase
    let P' := adjustRandSubroutineCode isExact C a w₁ w₂ srcBase space P inRegs outRegs
    ∃ π : PMF (α × Data (randBidirRegs r_ds C a)),
      ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂) P'.initSetup x₂ (π.map Prod.snd)
        ((randStepFactor C a w₁ w₂ (maxConstBits P.initSetup) : ℝ≥0∞) * setupTime +
          (randSetupOverhead r_ds C a k_init w₁ w₂ srcBase space : ℝ≥0∞)) ∧
      π.map Prod.fst ∈ {ν | Propν ν} ∧
      ∀ p ∈ π.support, p.2.Bounded w₂ ∧
        p.2.regs (subFrontierReg r_ds D) = base + packedWords S w₁ w₂ ∧
        MultiRel r_ds D base S w₁ w₂ (getData p.1) (p.2.comap (Fin.castAdd r_ds)) ∧
        fixedDecode r_ds D base S w₁ w₂ p.2 = getData p.1 ∧
        Modifies (Block.mk base (packedWords S w₁ w₂)).footprint x₂.mem p.2.mem := by
  classical
  set D := 3 * oversampleCap C a
  set S := space + srcBase
  set L := base + packedWords S w₁ w₂
  have hcap := two_pow_le_radix_pow (width_le_three_mul_half hw₂ (cap_mul_le (a := a) hC))
  obtain ⟨u, xV, hpre, hub, hum, hru, hxVb, hxVb_r, hxVf_r, hxVp_r, hxVm⟩ :=
    fixedInitPrefix_exec P hw₂ hcap hw₁_fit hS_fit_w₁ hfit_end hbf hparams_w₁ hcompat hx₂ hb₂
      hpar₂ hz₂
  have hxVz : ∀ k ∈ (Block.mk srcBase space).footprint, xV.mem k = 0 := fun _ _ => congrFun hxVm _
  obtain ⟨ν₀, ⟨m, hm, hm_eval, hm_exp⟩, hprop, hsupp₀⟩ :=
    hsetup_rb hxVb hxVb_r hxVf_r hxVp_r hxVz
  obtain ⟨μ_mid, hmid, hsupp_mid, hmap_mid⟩ :=
    compileCodeRand_execCodeDistBounded hw₂ hC hfit_end.le hlf_init hub hru hm
  let sufFn (v : Data (randBidirRegs r_ds C a)) : Data (randBidirRegs r_ds C a) :=
    if hv : v.Bounded w₂ ∧ MultiRel r_ds D base S w₁ w₂ (fixedDecode r_ds D base S w₁ w₂ v)
        (v.comap (Fin.castAdd r_ds)) then
      (setFrontierFromBase_exec hfit_end hv.1 hv.2).choose
    else v
  have hsuf : ∀ v ∈ μ_mid.support, ExecCodeDistBounded w₂ L
      (setFrontierFromBase r_ds D (packedWords S w₁ w₂)) v (PMF.pure (sufFn v))
      (setFrontierSteps (packedWords S w₁ w₂) : ℝ≥0∞) ∧
      (sufFn v).Bounded w₂ ∧ (sufFn v).mem = v.mem ∧
      (sufFn v).regs (subFrontierReg r_ds D) = L ∧
      MultiRel r_ds D base S w₁ w₂ (fixedDecode r_ds D base S w₁ w₂ v)
        ((sufFn v).comap (Fin.castAdd r_ds)) := fun v hv => by
    obtain ⟨hvb, _, hvr⟩ := hsupp_mid v hv
    have hc : v.Bounded w₂ ∧ MultiRel r_ds D base S w₁ w₂ (fixedDecode r_ds D base S w₁ w₂ v)
        (v.comap (Fin.castAdd r_ds)) :=
      ⟨hvb, by simpa [fixedDecode, decodeMultiData, hxVm] using hvr⟩
    obtain ⟨hy, hyb, hym, hfr, hry⟩ := (setFrontierFromBase_exec hfit_end hc.1 hc.2).choose_spec
    have hsf : sufFn v = (setFrontierFromBase_exec hfit_end hc.1 hc.2).choose := by
      dsimp only [sufFn]
      split_ifs
      rfl
    rw [hsf]
    exact ⟨execWithin_regOnly_toDist (setFrontierFromBase_isRegOnlyCode r_ds D _) hy,
      hyb, hym, hfr, hry⟩
  have h1 := execWithin_regOnly_toDist (L := L)
    (fixedInitPrefix_isRegOnlyCode r_ds D k_init w₁ srcBase space P.baseReg P.frontierReg
      P.initParams) hpre
  have h23 := hmid.seq (fun v hv => (hsuf v hv).1)
  have hcost : (initPrefixSteps r_ds D k_init w₁ srcBase space : ℝ≥0∞) +
      (((randStepFactor C a w₁ w₂ (maxConstBits P.initSetup) : ℝ≥0∞) *
          ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + (randBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞)) +
        ∑' v, μ_mid v * (setFrontierSteps (packedWords S w₁ w₂) : ℝ≥0∞)) ≤
      (randStepFactor C a w₁ w₂ (maxConstBits P.initSetup) : ℝ≥0∞) * setupTime +
        (randSetupOverhead r_ds C a k_init w₁ w₂ srcBase space : ℝ≥0∞) := by
    rw [ENNReal.tsum_mul_right, μ_mid.tsum_coe, one_mul]
    have hmul := mul_le_mul_right hm_exp
      (randStepFactor C a w₁ w₂ (maxConstBits P.initSetup) : ℝ≥0∞)
    have hrw : (randSetupOverhead r_ds C a k_init w₁ w₂ srcBase space : ℝ≥0∞) =
        (initPrefixSteps r_ds D k_init w₁ srcBase space : ℝ≥0∞) +
        (randBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞) +
        (setFrontierSteps (packedWords S w₁ w₂) : ℝ≥0∞) := by
      simp only [randSetupOverhead, Nat.cast_add, D, S]
    rw [hrw]
    calc _ = (randStepFactor C a w₁ w₂ (maxConstBits P.initSetup) : ℝ≥0∞) *
              ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) +
            ((initPrefixSteps r_ds D k_init w₁ srcBase space : ℝ≥0∞) +
              (randBodyOverhead r_ds C a w₁ w₂ : ℝ≥0∞) +
              (setFrontierSteps (packedWords S w₁ w₂) : ℝ≥0∞)) := by ac_rfl
      _ ≤ _ := add_le_add_left hmul _
  have hmap_eq : (μ_mid.map sufFn).map (fixedDecode r_ds D base S w₁ w₂) = ν₀.map getData := by
    rw [PMF.map_comp, pmfMap_congr_on μ_mid (g := fixedDecode r_ds D base S w₁ w₂) fun v hv => by
      dsimp only [Function.comp_apply]
      exact fixedDecode_eq (hsuf v hv).2.2.2.2 fun k hk => by
        simp [fixedDecode, show ¬k < S by omega]]
    refine (congrArg (fun g => μ_mid.map g) ?_).trans (hmap_mid.trans hm_eval)
    funext v
    ext i
    · rfl
    · simp [fixedDecode, decodeMultiData, hxVm]
  let π := pmfPullback ν₀ (μ_mid.map sufFn) getData (fixedDecode r_ds D base S w₁ w₂) hmap_eq
  refine ⟨π, (h1.seq_pure h23).congr_dist (pmfPullback_map_snd _ _ _ _ hmap_eq).symm hcost,
    by simpa [π, pmfPullback_map_fst] using hprop, fun p hp => ?_⟩
  obtain ⟨_, hp2, hfg⟩ := pmfPullback_support hmap_eq hp
  supp_cases hp2 with ⟨v, hv, hv_eq⟩
  obtain ⟨_, hmod_v, _⟩ := hsupp_mid v hv
  obtain ⟨_, hyb, hym, hfr, hry⟩ := hsuf v hv
  have hf_eq : fixedDecode r_ds D base S w₁ w₂ (sufFn v) = fixedDecode r_ds D base S w₁ w₂ v :=
    fixedDecode_eq hry fun k hk => by simp [fixedDecode, show ¬k < S by omega]
  rw [← hv_eq] at hfg ⊢
  exact ⟨hyb, hfr, (hf_eq.symm.trans hfg.symm) ▸ hry, hfg.symm,
    fun k hk => (congrFun hym k).trans ((hmod_v k hk).trans (congrFun hum k))⟩

/-- Bounded-access setup simulation for `adjustRandStateTransition`. -/
theorem randSub_setup_execBounded {isExact : Bool}
    {C a r_ds k_init base srcBase w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Randomized.StateTransitionImpl P D w₁ srcBase params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁)
    (hS_fit_w₁ : Fits w₁ (cert.space + srcBase))
    (hfit_end : Fits w₂ (base + packedWords (cert.space + srcBase) w₁ w₂))
    (hparams_w₁ : ∀ j, Fits w₁ (params j)) (hcompat : InitParamsCompat P srcBase cert.space params)
    (hlf_init : IsLoopUntilFree P.initSetup)
    (hsetup_rb : ∀ {x₁ : Data r_ds},
      x₁.Bounded w₁ → x₁.regs P.baseReg = srcBase → x₁.regs P.frontierReg = srcBase + cert.space →
      (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ k ∈ (Block.mk srcBase cert.space).footprint, x₁.mem k = 0) →
      ∃ ν₀ : PMF (cert.Seed × Data r_ds),
        HasExecRandBounded w₁ (cert.space + srcBase) P.initSetup x₁ (ν₀.map Prod.snd)
          cert.setupTime ∧
        (∀ θ, (ν₀.map Prod.fst) θ ≤ cert.seedSlack * cert.seedLaw θ) ∧
        ∀ p ∈ ν₀.support, p.2.regs P.frontierReg = srcBase + cert.space ∧ cert.rep p.1 s₀ p.2 ∧
          cert.potential p.1 p.2 ≤ cert.initPotential ∧
          Modifies (Block.mk srcBase cert.space).footprint x₁.mem p.2.mem)
    {x₂ : Data (randBidirRegs r_ds C a)} (hx₂ : x₂.Bounded w₂)
    (hb₂ : x₂.regs (subBaseReg r_ds (3 * oversampleCap C a)) = base)
    (hpar₂ : ∀ j, x₂.regs (lane r_ds (3 * oversampleCap C a) (P.initParams j)) = params j)
    (hz₂ : ∀ k ∈ (Block.mk base (packedWords (cert.space + srcBase) w₁ w₂)).footprint,
      x₂.mem k = 0) :
    let d := 3 * oversampleCap C a
    let S := cert.space + srcBase
    let F := randStepFactor C a w₁ w₂ (maxConstBits P.code)
    let P' := adjustRandSubroutineCode isExact C a w₁ w₂ srcBase cert.space P inRegs outRegs
    ∃ ν₀' : PMF (cert.Seed × Data (randBidirRegs r_ds C a)),
      ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂) P'.initSetup x₂ (ν₀'.map Prod.snd)
        ((randStepFactor C a w₁ w₂ (maxConstBits P.initSetup) : ℝ≥0∞) * cert.setupTime +
          (randSetupOverhead r_ds C a k_init w₁ w₂ srcBase cert.space : ℝ≥0∞)) ∧
      (∀ θ, (ν₀'.map Prod.fst) θ ≤ cert.seedSlack * cert.seedLaw θ) ∧
      ∀ p ∈ ν₀'.support, p.2.regs (subFrontierReg r_ds d) = base + packedWords S w₁ w₂ ∧
        fixedRep r_ds d base S w₁ w₂ (cert.rep p.1) s₀ p.2 ∧
        F * cert.potential p.1 (fixedDecode r_ds d base S w₁ w₂ p.2) ≤ F * cert.initPotential ∧
        Modifies (Block.mk base (packedWords S w₁ w₂)).footprint x₂.mem p.2.mem := by
  obtain ⟨π, hex, ⟨hseed, hrep_all⟩, hsupp⟩ := randSub_setup_exec_gen P inRegs outRegs hw₂ hC
    hw₁_fit hS_fit_w₁ hfit_end (base_ne_frontier_of_clear_nodup cert.clear_nodup) hparams_w₁ hcompat
    hlf_init Prod.snd
    (fun ν => (∀ θ, (ν.map Prod.fst) θ ≤ cert.seedSlack * cert.seedLaw θ) ∧
      ∀ p ∈ ν.support, cert.rep p.1 s₀ p.2 ∧ cert.potential p.1 p.2 ≤ cert.initPotential)
    (fun hx hb hf hp hz => let ⟨ν, hrb, hs, hq⟩ := hsetup_rb hx hb hf hp hz
      ⟨ν, hrb, ⟨hs, fun p h => ⟨(hq p h).2.1, (hq p h).2.2.1⟩⟩, fun p h => (hq p h).2.2.2⟩)
    hx₂ hb₂ hpar₂ hz₂
  refine ⟨π.map fun p => (p.1.1, p.2), by simpa only [PMF.map_comp, Function.comp_def] using hex,
    fun θ => by simpa only [PMF.map_comp, Function.comp_def] using hseed θ, fun q hq => ?_⟩
  supp_cases hq with ⟨⟨⟨θ, y⟩, z⟩, hp, rfl⟩
  obtain ⟨hzb, hfr, hrel, hdec, hmod⟩ := hsupp _ hp
  obtain ⟨hr, hpot⟩ := hrep_all (θ, y) ((PMF.mem_support_map_iff ..).mpr ⟨_, hp, rfl⟩)
  exact ⟨hfr, ⟨hzb, hdec.symm ▸ hrel, hdec.symm ▸ hr⟩, hdec.symm ▸ Nat.mul_le_mul_left _ hpot, hmod⟩

private theorem pullbackFixedBody {isExact : Bool} {α β : Type*} {C a r base S w₁ w₂ : ℕ}
    {c : Code (wordBasis isExact) r} (inRegs outRegs : List (Fin r))
    (proj : α → Data r) (mk : α → Data (randBidirRegs r C a) → β) (dec : β → α)
    (getData : β → Data (randBidirRegs r C a))
    (hdec : ∀ q z, proj q = fixedDecode r (3 * oversampleCap C a) base S w₁ w₂ z → dec (mk q z) = q)
    (hdata : ∀ q z, getData (mk q z) = z)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hlf : IsLoopUntilFree c) {z₀ : Data (randBidirRegs r C a)} (hz₀ : z₀.Bounded w₂)
    (hrel₀ : MultiRel r (3 * oversampleCap C a) base S w₁ w₂
      (fixedDecode r (3 * oversampleCap C a) base S w₁ w₂ z₀) (z₀.comap (Fin.castAdd r)))
    (hfit_in : ∀ i ∈ inRegs, Fits w₁ (z₀.regs (lane r (3 * oversampleCap C a) i)))
    {μ_s : PMF α} {T : ℝ≥0∞}
    (hex : HasExecRandBounded w₁ S c
      (updateFromLanes r (3 * oversampleCap C a) inRegs z₀.regs
        (fixedDecode r (3 * oversampleCap C a) base S w₁ w₂ z₀))
      (μ_s.map proj) T) :
    let d := 3 * oversampleCap C a
    ∃ μ' : PMF β,
      μ'.map dec = μ_s ∧
      ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂)
        (wrapRandBidirBody isExact C a inRegs outRegs c) z₀ (μ'.map getData)
        ((randStepFactor C a w₁ w₂ (maxConstBits c) : ℝ≥0∞) * T +
          ((randBodyOverhead r C a w₁ w₂ + ioOverhead d inRegs.length outRegs.length : ℕ) :
            ℝ≥0∞)) ∧
      ∀ b ∈ μ'.support, ∃ q ∈ μ_s.support,
        dec b = q ∧ proj q = fixedDecode r d base S w₁ w₂ (getData b) ∧ (getData b).Bounded w₂ ∧
        Modifies (Block.mk base (packedWords S w₁ w₂)).footprint z₀.mem (getData b).mem ∧
        MultiRel r d base S w₁ w₂ (fixedDecode r d base S w₁ w₂ (getData b))
          ((getData b).comap (Fin.castAdd r)) ∧
        ∀ i ∈ outRegs, (getData b).regs (lane r d i) = min ((proj q).regs i) (2 ^ w₂ - 1) := by
  let d := 3 * oversampleCap C a
  obtain ⟨μz, hcd, hsz, hmz⟩ := wrapRandBidirBody_execCodeDistBounded hw₂ hC hfit inRegs outRegs hlf
    hz₀ (fun k hk => by simp [fixedDecode, show ¬k < S by omega]) hrel₀ hfit_in hex
  let pb := pmfPullback μ_s μz proj (fixedDecode r d base S w₁ w₂) hmz
  refine ⟨pb.map fun p => mk p.1 p.2, ?_, hcd.congr_dist (by
      simpa [PMF.map_comp, Function.comp_def, hdata] using (pmfPullback_map_snd μ_s μz proj
        (fixedDecode r d base S w₁ w₂) hmz).symm) le_rfl, fun b hb => ?_⟩
  · rw [PMF.map_comp, ← pmfPullback_map_fst μ_s μz proj (fixedDecode r d base S w₁ w₂) hmz]
    exact pmfMap_congr_on pb fun p hp => hdec p.1 p.2 (pmfPullback_support hmz hp).2.2
  · obtain ⟨⟨q, z⟩, hp, rfl⟩ := (PMF.mem_support_map_iff ..).mp hb
    obtain ⟨hqm, hzm, hfg⟩ := pmfPullback_support hmz hp
    obtain ⟨hzb, hmod, hrel, hout⟩ := hsz z hzm
    rw [hdata]
    exact ⟨q, hqm, hdec q z hfg, hfg, hzb, hmod, hrel, fun i hi => by simpa [← hfg] using hout i hi⟩

/-- Bounded-access step simulation for `adjustRandStateTransition`. -/
theorem randSub_step_execBounded {isExact : Bool} {C a r_ds k_init base srcBase w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Randomized.StateTransitionImpl P D w₁ srcBase params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit_end : base + packedWords (cert.space + srcBase) w₁ w₂ ≤ 2 ^ w₂)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hlf_code : IsLoopUntilFree P.code)
    (hstep_rb : ∀ (o : D.Op) (ν : PMF (CoupledState cert.Seed D.State (Data r_ds))),
      (cert.singleState → ∃ s, ∀ t ∈ ν.support, t.state = s) →
      (∀ θ, (ν.map CoupledState.seed) θ ≤ cert.seedSlack * cert.seedLaw θ) →
      (∀ t ∈ ν.support, D.valid t.state o ∧ cert.rep t.seed t.state t.data ∧
        cert.argMatch o t.data.regs) →
      ∃ (μ_step : CoupledState cert.Seed D.State (Data r_ds) →
          PMF (CoupledState cert.Seed D.State (Data r_ds)))
        (T_step : CoupledState cert.Seed D.State (Data r_ds) → ℝ≥0∞),
        (∀ t ∈ ν.support,
          HasExecRandBounded w₁ (cert.space + srcBase) P.code t.data
            ((μ_step t).map CoupledState.data) (T_step t) ∧
          ∀ q ∈ (μ_step t).support, ∃ res : D.Result o, D.step t.state o q.state res ∧
            cert.decode o q.data.regs = some res ∧ cert.rep q.seed q.state q.data ∧
            (∀ i ∈ outRegs, Fits w₂ (q.data.regs i)) ∧
            Modifies (Block.mk srcBase cert.space).footprint t.data.mem q.data.mem) ∧
        (∀ θ', ((ν.bind μ_step).map CoupledState.seed) θ' ≤ cert.seedSlack * cert.seedLaw θ') ∧
        (cert.singleState → ∃ s', ∀ q ∈ (ν.bind μ_step).support, q.state = s') ∧
        (∑' t, ν t * (T_step t + ∑' q, μ_step t q * (cert.potential q.seed q.data : ℝ≥0∞))) ≤
          ∑' t, ν t * ((cert.charge t.state o : ℝ≥0∞) + (cert.potential t.seed t.data : ℝ≥0∞)))
    (o : D.Op) (ν' : PMF (CoupledState cert.Seed D.State (Data (randBidirRegs r_ds C a))))
    (hsingle' : cert.singleState → ∃ s, ∀ t ∈ ν'.support, t.state = s)
    (hseed' : ∀ θ, (ν'.map CoupledState.seed) θ ≤ cert.seedSlack * cert.seedLaw θ)
    (hsupp' : ∀ t ∈ ν'.support, D.valid t.state o ∧
      fixedRep r_ds (3 * oversampleCap C a) base (cert.space + srcBase) w₁ w₂ (cert.rep t.seed)
        t.state t.data ∧
      laneArgMatch r_ds (3 * oversampleCap C a) w₁ P.input cert.encode cert.argMatch o
        t.data.regs) :
    let d := 3 * oversampleCap C a
    let S := cert.space + srcBase
    let F := randStepFactor C a w₁ w₂ (maxConstBits P.code)
    let ov := randBodyOverhead r_ds C a w₁ w₂ + ioOverhead d inRegs.length outRegs.length
    let P' := adjustRandSubroutineCode isExact C a w₁ w₂ srcBase cert.space P inRegs outRegs
    ∃ (μ' : CoupledState cert.Seed D.State (Data (randBidirRegs r_ds C a)) →
        PMF (CoupledState cert.Seed D.State (Data (randBidirRegs r_ds C a))))
      (T' : CoupledState cert.Seed D.State (Data (randBidirRegs r_ds C a)) → ℝ≥0∞),
      (∀ t ∈ ν'.support,
        ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂) P'.code t.data
          ((μ' t).map CoupledState.data) (T' t) ∧
        ∀ q ∈ (μ' t).support, ∃ res : D.Result o, D.step t.state o q.state res ∧
          laneDecode r_ds d outRegs cert.decode o q.data.regs = some res ∧
          fixedRep r_ds d base S w₁ w₂ (cert.rep q.seed) q.state q.data ∧
          Modifies (Block.mk base (packedWords S w₁ w₂)).footprint t.data.mem q.data.mem) ∧
      (∀ θ', ((ν'.bind μ').map CoupledState.seed) θ' ≤ cert.seedSlack * cert.seedLaw θ') ∧
      (cert.singleState → ∃ s', ∀ q ∈ (ν'.bind μ').support, q.state = s') ∧
      (∑' t, ν' t * (T' t + ∑' q, μ' t q *
          ((F * cert.potential q.seed (fixedDecode r_ds d base S w₁ w₂ q.data) : ℕ) : ℝ≥0∞))) ≤
        ∑' t, ν' t * (((F * cert.charge t.state o + ov : ℕ) : ℝ≥0∞) +
          ((F * cert.potential t.seed (fixedDecode r_ds d base S w₁ w₂ t.data) : ℕ) : ℝ≥0∞)) := by
  classical
  set d := 3 * oversampleCap C a
  set S := cert.space + srcBase
  set F := randStepFactor C a w₁ w₂ (maxConstBits P.code)
  set ov := randBodyOverhead r_ds C a w₁ w₂ + ioOverhead d inRegs.length outRegs.length
  let lower (t' : CoupledState cert.Seed D.State (Data (randBidirRegs r_ds C a))) :
      CoupledState cert.Seed D.State (Data r_ds) :=
    ⟨t'.seed, t'.state, updateFromLanes r_ds d inRegs t'.data.regs
      (fixedDecode r_ds d base S w₁ w₂ t'.data)⟩
  let ν := ν'.map lower
  have hlow : ∀ t' ∈ ν'.support, cert.rep t'.seed t'.state (lower t').data ∧
      cert.potential t'.seed (lower t').data =
        cert.potential t'.seed (fixedDecode r_ds d base S w₁ w₂ t'.data) ∧
      ∀ i ∈ inRegs, Fits w₁ (t'.data.regs (lane r_ds d i)) := by
    intro t' ht'
    obtain ⟨hv, hr, harg⟩ := hsupp' t' ht'
    have hfi := laneArgMatch_fits harg (cert.arguments_fit o hv) hin_only
    have hreg : ∀ i, P.input i = false →
        (lower t').data.regs i = (fixedDecode r_ds d base S w₁ w₂ t'.data).regs i := fun i hi =>
      updateFromLanes_of_not_mem fun hm => by simpa [hi] using hin_only i hm
    have hbdd : (lower t').data.Bounded w₁ := ⟨fun i =>
      if hi : i ∈ inRegs then by simpa [lower, updateFromLanes, hi] using hfi i hi
      else by simpa [lower, updateFromLanes, hi] using (cert.bounded hr.2.2).1 i,
      (cert.bounded hr.2.2).2⟩
    exact ⟨cert.rep_supported hreg (fun _ _ => rfl) hbdd hr.2.2,
      cert.potential_supported hreg (fun _ _ => rfl) hr.2.2, hfi⟩
  obtain ⟨μ_step, T_step, hstep, hseed, hsingle, hamort⟩ := hstep_rb o ν
    (fun hs => by
      obtain ⟨s, h⟩ := hsingle' hs
      exact ⟨s, fun _ ht => by
        supp_cases ht [ν]
        exact h _ ‹_›⟩)
    (fun θ => by simpa [ν, PMF.map_comp, Function.comp_def] using hseed' θ)
    (fun _ ht => by
      supp_cases ht [ν] with ⟨t', ht', rfl⟩
      exact ⟨(hsupp' t' ht').1, (hlow t' ht').1, laneArgMatch_update (hsupp' t' ht').2.2 hin_cov _⟩)
  let decCS (q : CoupledState cert.Seed D.State (Data (randBidirRegs r_ds C a))) :
      CoupledState cert.Seed D.State (Data r_ds) :=
    ⟨q.seed, q.state, fixedDecode r_ds d base S w₁ w₂ q.data⟩
  let build (t' : CoupledState cert.Seed D.State (Data (randBidirRegs r_ds C a)))
      (ht' : t' ∈ ν'.support) :=
    pullbackFixedBody inRegs outRegs CoupledState.data (fun q z => ⟨q.seed, q.state, z⟩)
      decCS CoupledState.data (fun ⟨_, _, _⟩ _ h => by simpa [decCS] using h.symm) (fun _ _ => rfl)
      hw₂ hC hfit_end hlf_code (hsupp' t' ht').2.1.1 (hsupp' t' ht').2.1.2.1 (hlow t' ht').2.2
      (hstep (lower t') ((PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩)).1
  let μ' (t' : CoupledState cert.Seed D.State (Data (randBidirRegs r_ds C a))) :=
    if ht' : t' ∈ ν'.support then (build t' ht').choose else PMF.pure t'
  let T' (t' : CoupledState cert.Seed D.State (Data (randBidirRegs r_ds C a))) : ℝ≥0∞ :=
    (F : ℝ≥0∞) * T_step (lower t') + (ov : ℝ≥0∞)
  have hμ_low : ∀ t' ∈ ν'.support, (μ' t').map decCS = μ_step (lower t') := fun t' ht' => by
    simp only [μ', ht', ↓reduceDIte]
    exact (build t' ht').choose_spec.1
  refine ⟨μ', T', fun t' ht' => ?_, fun θ' => ?_, fun hs => ?_, ?_⟩
  · obtain ⟨_, hcd, hsupp_q⟩ := (build t' ht').choose_spec
    have hhq := (hstep (lower t') ((PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩)).2
    refine ⟨hcd.congr_dist (by simp only [μ', ht', ↓reduceDIte]) le_rfl, fun q' hq' => ?_⟩
    simp only [μ', ht', ↓reduceDIte] at hq'
    obtain ⟨q, hqm, hdeq, hfg, hzb, hmod_z, hrel_z, hout_z⟩ := hsupp_q q' hq'
    obtain ⟨res, hst, hdec, hrep_q, hfit_q, _⟩ := hhq q hqm
    exact ⟨res, congrArg CoupledState.state hdeq.symm ▸ hst,
      (laneDecode_eq hout_cov hout_z hfit_q).trans hdec,
      ⟨hzb, hrel_z, congrArg CoupledState.seed hdeq.symm ▸
        congrArg CoupledState.state hdeq.symm ▸ hfg ▸ hrep_q⟩, hmod_z⟩
  · have heq : (ν'.bind μ').map CoupledState.seed = (ν.bind μ_step).map CoupledState.seed := by
      rw [PMF.bind_map, PMF.map_bind, PMF.map_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support ν' _ _ fun t' ht' => by
        dsimp only [Function.comp_apply]
        rw [← hμ_low t' ht', PMF.map_comp]
        rfl
    exact heq ▸ hseed θ'
  · obtain ⟨s', hs'⟩ := hsingle hs
    exact ⟨s', fun q' hq' => by
      supp_cases hq' with ⟨t', ht', hqt'⟩
      exact hs' (decCS q') <| (PMF.mem_support_bind_iff ..).mpr
        ⟨lower t', (PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩,
          hμ_low t' ht' ▸ (PMF.mem_support_map_iff ..).mpr ⟨q', hqt', rfl⟩⟩⟩
  · have hstep_eq := Cslib.Probability.PMF.tsum_mul_congr_support ν' fun t' ht' =>
      let h1 : (∑' q', μ' t' q' *
          ((F * cert.potential q'.seed (fixedDecode r_ds d base S w₁ w₂ q'.data) : ℕ) : ℝ≥0∞)) =
          (F : ℝ≥0∞) * ∑' q, μ_step (lower t') q * (cert.potential q.seed q.data : ℝ≥0∞) := by
        rw [← hμ_low t' ht', Cslib.Probability.PMF.tsum_map_mul]
        simpa [Nat.cast_mul, decCS] using Cslib.Probability.PMF.tsum_mul_affine (μ' t')
          (fun q' => (cert.potential q'.seed (fixedDecode r_ds d base S w₁ w₂ q'.data) : ℝ≥0∞))
          (F : ℝ≥0∞) 0
      (congrArg (T' t' + ·) h1).trans (add_right_comm ((F : ℝ≥0∞) * T_step (lower t')) _ _ |>.trans
        (congrArg (· + (ov : ℝ≥0∞)) (mul_add ..).symm))
    rw [hstep_eq, Cslib.Probability.PMF.tsum_mul_affine ν' _ (F : ℝ≥0∞) (ov : ℝ≥0∞),
      ← Cslib.Probability.PMF.tsum_map_mul (p := ν') (g := lower)
        (k := fun t => T_step t + ∑' q, μ_step t q * (cert.potential q.seed q.data : ℝ≥0∞))]
    refine (add_le_add_left (mul_le_mul_right hamort (F : ℝ≥0∞)) (ov : ℝ≥0∞)).trans_eq ?_
    rw [Cslib.Probability.PMF.tsum_map_mul (p := ν') (g := lower),
      ← Cslib.Probability.PMF.tsum_mul_affine]
    exact Cslib.Probability.PMF.tsum_mul_congr_support ν' fun t' ht' => by
      simp only [ov, d, lower, (hlow t' ht').2.1, Nat.cast_add, Nat.cast_mul]
      ring

/-- Lift a fixed-memory `Randomized.StateTransitionImpl` bidirectionally from `w₁` to `w₂`
(`2 ≤ w₂`, `w₁ ≤ C * w₂`, arbitrary oversampling exponent `a : ℕ`) over `Basis.exact` at tight
packed capacity `packedWords (cert.space + srcBase) w₁ w₂`, preserving `Seed`, `seedLaw`,
`seedSlack`, and `singleState` verbatim. Use `.toStandard` to lift to `Basis.standard`. -/
@[expose] noncomputable def adjustRandStateTransition {isExact : Bool}
    {C a r_ds k_init base srcBase w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Randomized.StateTransitionImpl P D w₁ srcBase params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁)
    (hS_fit_w₁ : Fits w₁ (cert.space + srcBase))
    (hfit_end : Fits w₂ (base + packedWords (cert.space + srcBase) w₁ w₂))
    (hparams_w₁ : ∀ j, Fits w₁ (params j)) (hcompat : InitParamsCompat P srcBase cert.space params)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : ∀ {s} (o), D.valid s o → ∀ i, P.input i = true → Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hlf_init : IsLoopUntilFree P.initSetup) (hlf_code : IsLoopUntilFree P.code)
    (hsetup_rb : ∀ {x₁ : Data r_ds},
      x₁.Bounded w₁ → x₁.regs P.baseReg = srcBase → x₁.regs P.frontierReg = srcBase + cert.space →
      (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ k ∈ (Block.mk srcBase cert.space).footprint, x₁.mem k = 0) →
      ∃ ν₀ : PMF (cert.Seed × Data r_ds),
        HasExecRandBounded w₁ (cert.space + srcBase) P.initSetup x₁ (ν₀.map Prod.snd)
          cert.setupTime ∧
        (∀ θ, (ν₀.map Prod.fst) θ ≤ cert.seedSlack * cert.seedLaw θ) ∧
        ∀ p ∈ ν₀.support, p.2.regs P.frontierReg = srcBase + cert.space ∧ cert.rep p.1 s₀ p.2 ∧
          cert.potential p.1 p.2 ≤ cert.initPotential ∧
          Modifies (Block.mk srcBase cert.space).footprint x₁.mem p.2.mem)
    (hstep_rb : ∀ (o : D.Op) (ν : PMF (CoupledState cert.Seed D.State (Data r_ds))),
      (cert.singleState → ∃ s, ∀ t ∈ ν.support, t.state = s) →
      (∀ θ, (ν.map CoupledState.seed) θ ≤ cert.seedSlack * cert.seedLaw θ) →
      (∀ t ∈ ν.support, D.valid t.state o ∧ cert.rep t.seed t.state t.data ∧
        cert.argMatch o t.data.regs) →
      ∃ (μ_step : CoupledState cert.Seed D.State (Data r_ds) →
          PMF (CoupledState cert.Seed D.State (Data r_ds)))
        (T_step : CoupledState cert.Seed D.State (Data r_ds) → ℝ≥0∞),
        (∀ t ∈ ν.support,
          HasExecRandBounded w₁ (cert.space + srcBase) P.code t.data
            ((μ_step t).map CoupledState.data) (T_step t) ∧
          ∀ q ∈ (μ_step t).support, ∃ res : D.Result o, D.step t.state o q.state res ∧
            cert.decode o q.data.regs = some res ∧ cert.rep q.seed q.state q.data ∧
            (∀ i ∈ outRegs, Fits w₂ (q.data.regs i)) ∧
            Modifies (Block.mk srcBase cert.space).footprint t.data.mem q.data.mem) ∧
        (∀ θ', ((ν.bind μ_step).map CoupledState.seed) θ' ≤ cert.seedSlack * cert.seedLaw θ') ∧
        (cert.singleState → ∃ s', ∀ q ∈ (ν.bind μ_step).support, q.state = s') ∧
        (∑' t, ν t * (T_step t + ∑' q, μ_step t q * (cert.potential q.seed q.data : ℝ≥0∞))) ≤
          ∑' t, ν t * ((cert.charge t.state o : ℝ≥0∞) + (cert.potential t.seed t.data : ℝ≥0∞))) :
    Randomized.StateTransitionImpl
      (adjustRandSubroutineCode isExact C a w₁ w₂ srcBase cert.space P inRegs outRegs)
      D w₂ base params s₀ where
  Seed := cert.Seed
  seedLaw := cert.seedLaw
  seedSlack := cert.seedSlack
  seedSlack_ne_top := cert.seedSlack_ne_top
  space := packedWords (cert.space + srcBase) w₁ w₂
  spanTime := spanSteps (packedWords (cert.space + srcBase) w₁ w₂)
  setupTime := (randStepFactor C a w₁ w₂ (maxConstBits P.initSetup) : ℝ≥0∞) * cert.setupTime +
    (randSetupOverhead r_ds C a k_init w₁ w₂ srcBase cert.space : ℝ≥0∞)
  initPotential := randStepFactor C a w₁ w₂ (maxConstBits P.code) * cert.initPotential
  charge s o := randStepFactor C a w₁ w₂ (maxConstBits P.code) * cert.charge s o +
    (randBodyOverhead r_ds C a w₁ w₂ + ioOverhead (3 * oversampleCap C a) inRegs.length
      outRegs.length)
  rep θ := fixedRep r_ds (3 * oversampleCap C a) base (cert.space + srcBase) w₁ w₂ (cert.rep θ)
  potential θ z := randStepFactor C a w₁ w₂ (maxConstBits P.code) *
    cert.potential θ (fixedDecode r_ds (3 * oversampleCap C a) base (cert.space + srcBase) w₁ w₂ z)
  encode := laneEncode r_ds (3 * oversampleCap C a) cert.encode
  argMatch := laneArgMatch r_ds (3 * oversampleCap C a) w₁ P.input cert.encode cert.argMatch
  decode := laneDecode r_ds (3 * oversampleCap C a) outRegs cert.decode
  singleState := cert.singleState
  bounded hr := hr.1
  arguments_fit o hv _ hq := laneEncode_fit (hin_fit_w₂ o hv) hq
  encode_matches := laneEncode_matches cert.encode_matches
  rep_supported := fixedRep_supported (by omega)
  potential_supported {θ s _ _} hreg hmem _ := fixedPotential_supported (by omega) _ hreg hmem s
  clear_nodup := subClear_nodup r_ds (3 * oversampleCap C a)
  params_not_clear := subParams_not_clear P.initParams
  incCur_eval := subIncCur_eval
  span_exec _ hfr hpar := fixedAllocSpan_exec P.initParams hfit_end hfr hpar
  setup_exec hx₂ hb₂ _ hpar₂ hz₂ :=
    let ⟨ν₀', hex, hseed, hsupp⟩ := randSub_setup_execBounded cert inRegs outRegs hw₂ hC hw₁_fit
      hS_fit_w₁ hfit_end hparams_w₁ hcompat hlf_init hsetup_rb hx₂ hb₂ hpar₂ hz₂
    ⟨ν₀', hex.toExecCodeDist, hseed, hsupp⟩
  step_exec o ν' hsingle hseed hsupp :=
    let ⟨μ', T', hstep, hseed', hsingle', hamort⟩ := randSub_step_execBounded cert inRegs outRegs
      hw₂ hC hfit_end.le hin_cov hin_only hout_cov hlf_code hstep_rb o ν' hsingle hseed hsupp
    ⟨μ', T', fun t ht => ⟨(hstep t ht).1.toExecCodeDist, (hstep t ht).2⟩, hseed', hsingle',
      hamort⟩

/-- Compose `adjustRandStateTransition` with `RegisterReduce.reduceRandStateTransition` on a
source-indexed `SubroutineLayout r_ds k_init r_phys`, collapsing persistent register state to
`L.pBase` at capacity `packedWords (cert.space + srcBase) w₁ w₂ + (randBidirRegs r_ds C a + 1)`. -/
noncomputable abbrev adjustAndReduceRandStateTransition {isExact : Bool}
    {C a r_ds k_init r_phys base srcBase w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : Randomized.StateTransitionImpl P D w₁ srcBase params s₀)
    (L : SubroutineLayout r_ds k_init r_phys) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hw₁_fit : Fits w₂ w₁) (hS_fit_w₁ : Fits w₁ (cert.space + srcBase))
    (hfit_total : Fits w₂ (base + (packedWords (cert.space + srcBase) w₁ w₂ +
      (randBidirRegs r_ds C a + 1))))
    (hparams_w₁ : ∀ j, Fits w₁ (params j))
    (hpar_base : ∀ j, L.initPhys j = L.pBase → params j = base)
    (hcompat : InitParamsCompat P srcBase cert.space params)
    (hin_cov : ∀ i, P.input i = true → ∃ p ∈ L.inPairs, p.2 = i)
    (hin_only : ∀ p ∈ L.inPairs, P.input p.2 = true)
    (hin_fit_w₂ : ∀ {s} (o), D.valid s o → ∀ i, P.input i = true → Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ p ∈ L.outPairs, r₁ p.1 = r₂ p.1) →
      cert.decode o r₁ = cert.decode o r₂)
    (hlf_init : IsLoopUntilFree P.initSetup) (hlf_code : IsLoopUntilFree P.code)
    (hsetup_rb : ∀ {x₁ : Data r_ds},
      x₁.Bounded w₁ → x₁.regs P.baseReg = srcBase → x₁.regs P.frontierReg = srcBase + cert.space →
      (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ k ∈ (Block.mk srcBase cert.space).footprint, x₁.mem k = 0) →
      ∃ ν₀ : PMF (cert.Seed × Data r_ds),
        HasExecRandBounded w₁ (cert.space + srcBase) P.initSetup x₁ (ν₀.map Prod.snd)
          cert.setupTime ∧
        (∀ θ, (ν₀.map Prod.fst) θ ≤ cert.seedSlack * cert.seedLaw θ) ∧
        ∀ p ∈ ν₀.support, p.2.regs P.frontierReg = srcBase + cert.space ∧ cert.rep p.1 s₀ p.2 ∧
          cert.potential p.1 p.2 ≤ cert.initPotential ∧
          Modifies (Block.mk srcBase cert.space).footprint x₁.mem p.2.mem)
    (hstep_rb : ∀ (o : D.Op) (ν : PMF (CoupledState cert.Seed D.State (Data r_ds))),
      (cert.singleState → ∃ s, ∀ t ∈ ν.support, t.state = s) →
      (∀ θ, (ν.map CoupledState.seed) θ ≤ cert.seedSlack * cert.seedLaw θ) →
      (∀ t ∈ ν.support, D.valid t.state o ∧ cert.rep t.seed t.state t.data ∧
        cert.argMatch o t.data.regs) →
      ∃ (μ_step : CoupledState cert.Seed D.State (Data r_ds) →
          PMF (CoupledState cert.Seed D.State (Data r_ds)))
        (T_step : CoupledState cert.Seed D.State (Data r_ds) → ℝ≥0∞),
        (∀ t ∈ ν.support,
          HasExecRandBounded w₁ (cert.space + srcBase) P.code t.data
            ((μ_step t).map CoupledState.data) (T_step t) ∧
          ∀ q ∈ (μ_step t).support, ∃ res : D.Result o, D.step t.state o q.state res ∧
            cert.decode o q.data.regs = some res ∧ cert.rep q.seed q.state q.data ∧
            (∀ p ∈ L.outPairs, Fits w₂ (q.data.regs p.1)) ∧
            Modifies (Block.mk srcBase cert.space).footprint t.data.mem q.data.mem) ∧
        (∀ θ', ((ν.bind μ_step).map CoupledState.seed) θ' ≤ cert.seedSlack * cert.seedLaw θ') ∧
        (cert.singleState → ∃ s', ∀ q ∈ (ν.bind μ_step).support, q.state = s') ∧
        (∑' t, ν t * (T_step t + ∑' q, μ_step t q * (cert.potential q.seed q.data : ℝ≥0∞))) ≤
          ∑' t, ν t * ((cert.charge t.state o : ℝ≥0∞) + (cert.potential t.seed t.data : ℝ≥0∞))) :=
  let d := 3 * oversampleCap C a
  let inRegs := L.inPairs.map Prod.snd
  let outRegs := L.outPairs.map Prod.fst
  let packed := packedWords (cert.space + srcBase) w₁ w₂
  let hfit_end : Fits w₂ (base + packed) := hfit_total.of_le (by omega)
  let hin_cov' : ∀ i, P.input i = true → i ∈ inRegs := fun i hi =>
    let ⟨p, hp, hpe⟩ := hin_cov i hi; hpe ▸ List.mem_map_of_mem hp
  let hin_only' : ∀ i ∈ inRegs, P.input i = true := fun _ hi =>
    let ⟨p, hp, hpe⟩ := List.mem_map.mp hi; hpe ▸ hin_only p hp
  let hout_cov' : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂ := fun o _ _ h =>
    hout_cov o _ _ fun p hp => h p.1 (List.mem_map_of_mem hp)
  let hstep_rb' : ∀ (o : D.Op) (ν : PMF (CoupledState cert.Seed D.State (Data r_ds))), _ :=
    fun o ν hs hse hsu =>
      let ⟨μs, Ts, hst, hse', hs', ham⟩ := hstep_rb o ν hs hse hsu
      ⟨μs, Ts, fun t ht => ⟨(hst t ht).1, fun q hq =>
        let ⟨res, h1, h2, h3, h4, h5⟩ := (hst t ht).2 q hq
        ⟨res, h1, h2, h3, fun _ hi => let ⟨p, hp, hpe⟩ := List.mem_map.mp hi; hpe ▸ h4 p hp, h5⟩⟩,
        hse', hs', ham⟩
  reduceRandStateTransition exactAdditiveSimExact arity_le_two_exact
    (adjustRandStateTransition cert inRegs outRegs hw₂ hC hw₁_fit hS_fit_w₁ hfit_end hparams_w₁
      hcompat hin_cov' hin_only' hin_fit_w₂ hout_cov' hlf_init hlf_code hsetup_rb hstep_rb')
    (liftSubroutineLayout d L) (fixedAllocSpanPhys (liftSubroutineLayout d L) packed)
    (fun o rv hrv =>
      have hi_eq : ∀ i, P.input i = true → rv (lane r_ds d i) = cert.encode o i := fun i hi =>
        let ⟨p, hp, hpe⟩ := hin_cov i hi
        hpe ▸ (hrv (p.1, lane r_ds d p.2) (List.mem_map_of_mem hp)).trans
          (by simp [adjustRandStateTransition, adjustRandSubroutineCode, laneEncode_lane, d])
      ⟨fun r' hr' => (show r' = fun i => if P.input i then cert.encode o i else r' i from
          funext fun i => by
            match hi : P.input i with
            | false => simp
            | true =>
              simp only [↓reduceIte]
              exact (hr' i hi).trans (hi_eq i hi)) ▸
          cert.encode_matches o r',
        fun i hi => Or.inr (hi_eq i hi)⟩)
    (fun _ hp => let ⟨q, hq, hqe⟩ := List.mem_map.mp hp
      by simpa [← hqe, adjustRandSubroutineCode, laneInput_lane, d] using hin_only q hq)
    (fun o _ _ h => hout_cov o _ _ fun p hp => by
      have hm : p.1 ∈ outRegs := List.mem_map_of_mem hp
      simpa [hm] using h (lane r_ds d p.1, p.2) (List.mem_map_of_mem hp))
    (subInitParamsCompat hcompat rfl rfl rfl)
    (FitsLayout.of_bound (base := base) (by omega) (hfit_total.of_le (by omega))
      (by rw [fits_iff] at hfit_total; omega))
    hfit_total
    (fun _ hfr hpar => fixedAllocSpanPhys_exec (liftSubroutineLayout d L) hfit_end hpar_base
      hfr hpar)
    (fun hx₂ hb₂ _ hpar₂ hz₂ => randSub_setup_execBounded cert inRegs outRegs hw₂ hC hw₁_fit
      hS_fit_w₁ hfit_end hparams_w₁ hcompat hlf_init hsetup_rb hx₂ hb₂ hpar₂ hz₂)
    (fun o ν' hs hse hsu => randSub_step_execBounded cert inRegs outRegs hw₂ hC hfit_end.le
      hin_cov' hin_only' hout_cov' hlf_code hstep_rb' o ν' hs hse hsu)

/-! ## §4. Fixed-memory `Randomized.ObliviousSequenceImpl` -/

/-- Multi-operation execution relation instantiating `Randomized.ExecStepsBy` with finite-depth
`HasExecRandBounded w S`. -/
abbrev ExecStepsRandBounded {B : Basis} {r_ds k_init : ℕ}
    (P : SubroutineCode B r_ds k_init) (S_spec : DataStructure.ObliviousSequenceSpec.{u, v})
    (Latent : Type z) (w S_mem srcBase space : ℕ) (encode : S_spec.Op → Fin r_ds → ℕ)
    (decode : (o : S_spec.Op) → (Fin r_ds → ℕ) → Option (S_spec.Result o)) :
    List S_spec.Op → PMF (SeqOutcome Latent S_spec.Result (Data r_ds)) →
      PMF (SeqOutcome Latent S_spec.Result (Data r_ds)) → ℝ≥0∞ → Prop :=
  ExecStepsBy (HasExecRandBounded w S_mem) P S_spec Latent w srcBase space encode decode

private theorem lift_execStepsRand {isExact : Bool}
    {C a r_ds k_init base srcBase space w₁ w₂ : ℕ}
    {S_spec : DataStructure.ObliviousSequenceSpec.{u, v}} {Latent : Type z}
    (P : SubroutineCode (wordBasis isExact) r_ds k_init) (inRegs outRegs : List (Fin r_ds))
    (encode : S_spec.Op → Fin r_ds → ℕ)
    (decode : (o : S_spec.Op) → (Fin r_ds → ℕ) → Option (S_spec.Result o))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit_end : base + packedWords (space + srcBase) w₁ w₂ ≤ 2 ^ w₂)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      decode o r₁ = decode o r₂)
    (hlf_code : IsLoopUntilFree P.code)
    (hin_fit_w₂ : ∀ o, ∀ i, P.input i = true → Fits w₂ (encode o i))
    (hout_fit_w₂ : ∀ o (regs : Fin r_ds → ℕ) res, decode o regs = some res →
      ∀ i ∈ outRegs, Fits w₂ (regs i))
    {ops : List S_spec.Op} {ν ν_final : PMF (SeqOutcome Latent S_spec.Result (Data r_ds))}
    {T_ops : ℝ≥0∞}
    (hex : ExecStepsRandBounded P S_spec Latent w₁ (space + srcBase) srcBase space encode decode
      ops ν ν_final T_ops)
    {ν' : PMF (SeqOutcome Latent S_spec.Result (Data (randBidirRegs r_ds C a)))}
    (hmap : ν'.map (fun t' => (⟨t'.latent,
        fixedDecode r_ds (3 * oversampleCap C a) base (space + srcBase) w₁ w₂ t'.data,
        t'.transcript⟩ : SeqOutcome Latent S_spec.Result (Data r_ds))) = ν)
    (hsupp' : ∀ t' ∈ ν'.support, t'.data.Bounded w₂ ∧
      MultiRel r_ds (3 * oversampleCap C a) base (space + srcBase) w₁ w₂
        (fixedDecode r_ds (3 * oversampleCap C a) base (space + srcBase) w₁ w₂ t'.data)
        (t'.data.comap (Fin.castAdd r_ds))) :
    let d := 3 * oversampleCap C a
    let ov := randBodyOverhead r_ds C a w₁ w₂ + ioOverhead d inRegs.length outRegs.length
    let P' := adjustRandSubroutineCode isExact C a w₁ w₂ srcBase space P inRegs outRegs
    ∃ (ν_final' : PMF (SeqOutcome Latent S_spec.Result (Data (randBidirRegs r_ds C a))))
      (T_ops' : ℝ≥0∞),
      ExecStepsBounded P' S_spec Latent w₂ (base + packedWords (space + srcBase) w₁ w₂) base
        (packedWords (space + srcBase) w₁ w₂) (laneEncode r_ds d encode)
        (laneDecode r_ds d outRegs decode) ops ν' ν_final' T_ops' ∧
      ν_final'.map SeqOutcome.transcript = ν_final.map SeqOutcome.transcript ∧
      T_ops' = (randStepFactor C a w₁ w₂ (maxConstBits P.code) : ℝ≥0∞) * T_ops +
        ((ops.length * ov : ℕ) : ℝ≥0∞) := by
  classical
  set d := 3 * oversampleCap C a
  set S := space + srcBase
  set F := randStepFactor C a w₁ w₂ (maxConstBits P.code)
  set ov := randBodyOverhead r_ds C a w₁ w₂ + ioOverhead d inRegs.length outRegs.length
  set P' := adjustRandSubroutineCode isExact C a w₁ w₂ srcBase space P inRegs outRegs
  let lowerS (t' : SeqOutcome Latent S_spec.Result (Data (randBidirRegs r_ds C a))) :
      SeqOutcome Latent S_spec.Result (Data r_ds) :=
    ⟨t'.latent, fixedDecode r_ds d base S w₁ w₂ t'.data, t'.transcript⟩
  induction hex generalizing ν' with
  | nil _ => exact ⟨ν', 0, .nil ν', by rw [← hmap, PMF.map_comp]; rfl, by simp⟩
  | @cons o rest ν_cur ν_end μ_step T_step T_rest hstep _ ih =>
    have hprep_eq : ∀ t' : SeqOutcome Latent S_spec.Result (Data (randBidirRegs r_ds C a)),
        updateFromLanes r_ds d inRegs (P'.prepare (laneEncode r_ds d encode) o t'.data).regs
          (fixedDecode r_ds d base S w₁ w₂ t'.data) =
          P.prepare encode o (fixedDecode r_ds d base S w₁ w₂ t'.data) := fun t' => by
      rw [updateFromLanes_eq_prepare hin_cov hin_only]
      ext j
      · cases hj : P.input j <;>
          simp [P', SubroutineCode.prepare, adjustRandSubroutineCode, laneInput_lane,
            laneEncode_lane, d, hj]
      · rfl
    have hprep_rel : ∀ t' ∈ ν'.support,
        (P'.prepare (laneEncode r_ds d encode) o t'.data).Bounded w₂ ∧
        MultiRel r_ds d base S w₁ w₂ (fixedDecode r_ds d base S w₁ w₂ t'.data)
          ((P'.prepare (laneEncode r_ds d encode) o t'.data).comap (Fin.castAdd r_ds)) :=
      fun t' ht' =>
      have hpb := P'.prepare_bounded (laneEncode r_ds d encode) (hsupp' t' ht').1
        fun _ hq => laneEncode_fit (hin_fit_w₂ o) hq
      ⟨hpb, multiRel_frame_low (hsupp' t' ht').2 (hpb.comap _)
        (fun j _ => P'.prepare_regs_of_not_input _ (laneInput_castAdd r_ds d P.input j) o t'.data)
        rfl⟩
    let decSt (q : StepOutcome Latent (S_spec.Result o) (Data (randBidirRegs r_ds C a))) :
        StepOutcome Latent (S_spec.Result o) (Data r_ds) :=
      ⟨q.latent, fixedDecode r_ds d base S w₁ w₂ q.data, q.result⟩
    have hprep_dec : ∀ t' ∈ ν'.support,
        fixedDecode r_ds d base S w₁ w₂ (P'.prepare (laneEncode r_ds d encode) o t'.data) =
          fixedDecode r_ds d base S w₁ w₂ t'.data := fun t' ht' =>
      fixedDecode_eq (hprep_rel t' ht').2 fun k hk => by simp [fixedDecode, show ¬k < S by omega]
    let build (t' : SeqOutcome Latent S_spec.Result (Data (randBidirRegs r_ds C a)))
        (ht' : t' ∈ ν'.support) :=
      have hts := hstep (lowerS t') (hmap ▸ (PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩)
      pullbackFixedBody inRegs outRegs StepOutcome.data (fun q z => ⟨q.latent, z, q.result⟩)
        decSt StepOutcome.data (fun ⟨_, _, _⟩ _ h => by simpa [decSt] using h.symm) (fun _ _ => rfl)
        hw₂ hC hfit_end hlf_code (hprep_rel t' ht').1 (hprep_dec t' ht' ▸ (hprep_rel t' ht').2)
        (fun i hi => by
          simpa [P', SubroutineCode.prepare, adjustRandSubroutineCode, laneInput_lane,
            laneEncode_lane, d, hin_only i hi] using hts.2.1 i (hin_only i hi))
        (by rw [hprep_dec t' ht', hprep_eq t']; exact hts.2.2.2.1)
    let μ' t' := if ht' : t' ∈ ν'.support then (build t' ht').choose
      else PMF.pure ⟨t'.latent, t'.data, ((μ_step (lowerS t')).support_nonempty.choose).result⟩
    let T' t' : ℝ≥0∞ := (F : ℝ≥0∞) * T_step (lowerS t') + (ov : ℝ≥0∞)
    have hstep' : ∀ t' ∈ ν'.support, t'.data.Bounded w₂ ∧
        (∀ i, P'.input i = true → Fits w₂ (laneEncode r_ds d encode o i)) ∧
        (P'.prepare (laneEncode r_ds d encode) o t'.data).Bounded w₂ ∧
        ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂) P'.code
          (P'.prepare (laneEncode r_ds d encode) o t'.data)
          ((μ' t').map StepOutcome.data) (T' t') ∧
        ∀ q' ∈ (μ' t').support, q'.data.Bounded w₂ ∧
          laneDecode r_ds d outRegs decode o q'.data.regs = some q'.result ∧
          Modifies (Block.mk base (packedWords S w₁ w₂)).footprint t'.data.mem q'.data.mem ∧
          MultiRel r_ds d base S w₁ w₂ (fixedDecode r_ds d base S w₁ w₂ q'.data)
            (q'.data.comap (Fin.castAdd r_ds)) := fun t' ht' => by
      obtain ⟨_, hcd, hsq⟩ := (build t' ht').choose_spec
      have hhq :=
        (hstep (lowerS t') (hmap ▸ (PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩)).2.2.2.2
      refine ⟨(hsupp' t' ht').1, fun _ hq => laneEncode_fit (hin_fit_w₂ o) hq, (hprep_rel t' ht').1,
        hcd.congr_dist (by simp only [μ', ht', ↓reduceDIte]) le_rfl, fun q' hq' => ?_⟩
      simp only [μ', ht', ↓reduceDIte] at hq'
      obtain ⟨q, hqm, hdeq, _, hzb, hmod, hrel, hout⟩ := hsq q' hq'
      obtain ⟨_, hdec, _⟩ := hhq q hqm
      exact ⟨hzb, (laneDecode_eq hout_cov hout (hout_fit_w₂ o _ _ hdec)).trans
        ((congrArg StepOutcome.result hdeq.symm) ▸ hdec), hmod, hrel⟩
    have hmap_next : (ν'.bind fun t' => (μ' t').map (t'.appendStep o)).map lowerS =
        ν_cur.bind fun t => (μ_step t).map (t.appendStep o) := by
      rw [← hmap, PMF.bind_map]
      simp only [PMF.map_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support ν' _ _ fun t' ht' => ?_
      have h1 : (μ' t').map decSt = μ_step (lowerS t') := by
        simpa only [μ', ht', ↓reduceDIte] using (build t' ht').choose_spec.1
      dsimp only [Function.comp_apply]
      rw [← h1, PMF.map_comp, PMF.map_comp]
      rfl
    obtain ⟨ν_final', T_rest', hrest, htr, hcost⟩ := ih hmap_next fun u hu => by
      supp_cases hu with ⟨t', ht', ⟨q', hq', rfl⟩⟩
      exact ⟨((hstep' t' ht').2.2.2.2 q' hq').1, ((hstep' t' ht').2.2.2.2 q' hq').2.2.2⟩
    refine ⟨ν_final', (∑' t', ν' t' * T' t') + T_rest',
      .cons (fun t' ht' => let ⟨a, b, c, d, e⟩ := hstep' t' ht'
        ⟨a, b, c, d, fun q hq => let ⟨x, y, z, _⟩ := e q hq; ⟨x, y, z⟩⟩) hrest, htr, ?_⟩
    rw [show ∑' t', ν' t' * T' t' = (F : ℝ≥0∞) * (∑' t, ν_cur t * T_step t) + (ov : ℝ≥0∞) by
      simpa only [← hmap, Cslib.Probability.PMF.tsum_map_mul, Function.comp_apply, T'] using
        Cslib.Probability.PMF.tsum_mul_affine ν' (T_step ∘ lowerS) (F : ℝ≥0∞) (ov : ℝ≥0∞), hcost]
    dsimp only [ov, d]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_mul]
    ring

/-- Bounded-access setup simulation for `adjustObliviousSequence`. -/
theorem oblivSub_setup_execBounded {isExact : Bool}
    {C a r_ds k_init base srcBase w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init}
    {S_spec : DataStructure.ObliviousSequenceSpec.{u, v}} {params : Fin k_init → ℕ}
    (cert : Randomized.ObliviousSequenceImpl.{u, v, z} P S_spec w₁ srcBase params)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁)
    (hS_fit_w₁ : Fits w₁ (cert.space + srcBase))
    (hfit_end : Fits w₂ (base + packedWords (cert.space + srcBase) w₁ w₂))
    (hparams_w₁ : ∀ j, Fits w₁ (params j)) (hcompat : InitParamsCompat P srcBase cert.space params)
    (hlf_init : IsLoopUntilFree P.initSetup)
    (hsetup_rb : ∀ {x₁ : Data r_ds},
      x₁.Bounded w₁ → x₁.regs P.baseReg = srcBase → x₁.regs P.frontierReg = srcBase + cert.space →
      (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ k ∈ (Block.mk srcBase cert.space).footprint, x₁.mem k = 0) →
      ∃ ν₀ : PMF (LatentState cert.Latent (Data r_ds)),
        HasExecRandBounded w₁ (cert.space + srcBase) P.initSetup x₁ (ν₀.map LatentState.data)
          cert.setupTime ∧ cert.initInv ν₀ ∧
        ∀ t ∈ ν₀.support, Modifies (Block.mk srcBase cert.space).footprint x₁.mem t.data.mem)
    {x₂ : Data (randBidirRegs r_ds C a)} (hx₂ : x₂.Bounded w₂)
    (hb₂ : x₂.regs (subBaseReg r_ds (3 * oversampleCap C a)) = base)
    (hpar₂ : ∀ j, x₂.regs (lane r_ds (3 * oversampleCap C a) (P.initParams j)) = params j)
    (hz₂ : ∀ k ∈ (Block.mk base (packedWords (cert.space + srcBase) w₁ w₂)).footprint,
      x₂.mem k = 0) :
    let d := 3 * oversampleCap C a
    let S := cert.space + srcBase
    let P' := adjustRandSubroutineCode isExact C a w₁ w₂ srcBase cert.space P inRegs outRegs
    ∃ ν₀' : PMF (LatentState cert.Latent (Data (randBidirRegs r_ds C a))),
      ExecCodeDistBounded w₂ (base + packedWords S w₁ w₂) P'.initSetup x₂
        (ν₀'.map LatentState.data)
        ((randStepFactor C a w₁ w₂ (maxConstBits P.initSetup) : ℝ≥0∞) * cert.setupTime +
          (randSetupOverhead r_ds C a k_init w₁ w₂ srcBase cert.space : ℝ≥0∞)) ∧
      ((∀ t' ∈ ν₀'.support, t'.data.Bounded w₂ ∧
          MultiRel r_ds d base S w₁ w₂ (fixedDecode r_ds d base S w₁ w₂ t'.data)
            (t'.data.comap (Fin.castAdd r_ds))) ∧
        cert.initInv (ν₀'.map fun t' => ⟨t'.latent, fixedDecode r_ds d base S w₁ w₂ t'.data⟩)) ∧
      ∀ t' ∈ ν₀'.support, t'.data.Bounded w₂ ∧
        t'.data.regs (subFrontierReg r_ds d) = base + packedWords S w₁ w₂ ∧
        Modifies (Block.mk base (packedWords S w₁ w₂)).footprint x₂.mem t'.data.mem := by
  obtain ⟨π, hex, hinv, hsupp⟩ := randSub_setup_exec_gen P inRegs outRegs hw₂ hC hw₁_fit hS_fit_w₁
    hfit_end (base_ne_frontier_of_clear_nodup cert.clear_nodup) hparams_w₁ hcompat hlf_init
    LatentState.data cert.initInv hsetup_rb hx₂ hb₂ hpar₂ hz₂
  refine ⟨π.map fun p => ⟨p.1.latent, p.2⟩,
    by simpa only [PMF.map_comp, Function.comp_def] using hex,
    ⟨fun t' ht' => by
      supp_cases ht' with ⟨p, hp, rfl⟩
      obtain ⟨hzb, _, hrel, hdec, _⟩ := hsupp p hp
      exact ⟨hzb, hdec.symm ▸ hrel⟩, by
      rw [PMF.map_comp, pmfMap_congr_on π (g := Prod.fst) fun p hp => by
        rcases p with ⟨⟨pl, pd⟩, pz⟩
        simpa using (hsupp _ hp).2.2.2.1]
      exact hinv⟩,
    fun t' ht' => by
      supp_cases ht' with ⟨p, hp, rfl⟩
      obtain ⟨hzb, hfr, _, _, hmod⟩ := hsupp p hp
      exact ⟨hzb, hfr, hmod⟩⟩

/-- Bounded-access sequence simulation for `adjustObliviousSequence`. -/
theorem oblivSub_steps_execBounded {isExact : Bool}
    {C a r_ds k_init base srcBase w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init}
    {S_spec : DataStructure.ObliviousSequenceSpec.{u, v}} {params : Fin k_init → ℕ}
    (cert : Randomized.ObliviousSequenceImpl.{u, v, z} P S_spec w₁ srcBase params)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit_end : base + packedWords (cert.space + srcBase) w₁ w₂ ≤ 2 ^ w₂)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : ∀ o, ∀ i, P.input i = true → Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_fit_w₂ : ∀ o (regs : Fin r_ds → ℕ) res, cert.decode o regs = some res →
      ∀ i ∈ outRegs, Fits w₂ (regs i))
    (hlf_code : IsLoopUntilFree P.code)
    (hsteps_rb : ∀ (ops : List S_spec.Op) (ν₀ : PMF (LatentState cert.Latent (Data r_ds))),
      S_spec.ValidOpSeq ops → cert.initInv ν₀ →
      ∃ (ν_final : PMF (SeqOutcome cert.Latent S_spec.Result (Data r_ds))) (T_ops : ℝ≥0∞),
        ExecStepsRandBounded P S_spec cert.Latent w₁ (cert.space + srcBase) srcBase cert.space
          cert.encode cert.decode ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
        S_spec.Contract ops (ν_final.map SeqOutcome.transcript) ∧
        T_ops ≤ (cert.initPotential : ℝ≥0∞) + ((ops.map cert.charge).sum : ℝ≥0∞))
    (ops : List S_spec.Op)
    (ν₀' : PMF (LatentState cert.Latent (Data (randBidirRegs r_ds C a))))
    (hv : S_spec.ValidOpSeq ops)
    (hinv' : (∀ t' ∈ ν₀'.support, t'.data.Bounded w₂ ∧
        MultiRel r_ds (3 * oversampleCap C a) base (cert.space + srcBase) w₁ w₂
          (fixedDecode r_ds (3 * oversampleCap C a) base (cert.space + srcBase) w₁ w₂ t'.data)
          (t'.data.comap (Fin.castAdd r_ds))) ∧
      cert.initInv (ν₀'.map fun t' => ⟨t'.latent,
        fixedDecode r_ds (3 * oversampleCap C a) base (cert.space + srcBase) w₁ w₂ t'.data⟩)) :
    let d := 3 * oversampleCap C a
    let F := randStepFactor C a w₁ w₂ (maxConstBits P.code)
    let ov := randBodyOverhead r_ds C a w₁ w₂ + ioOverhead d inRegs.length outRegs.length
    let P' := adjustRandSubroutineCode isExact C a w₁ w₂ srcBase cert.space P inRegs outRegs
    ∃ (ν_final' : PMF (SeqOutcome cert.Latent S_spec.Result (Data (randBidirRegs r_ds C a))))
      (T_ops' : ℝ≥0∞),
      ExecStepsBounded P' S_spec cert.Latent w₂ (base + packedWords (cert.space + srcBase) w₁ w₂)
        base (packedWords (cert.space + srcBase) w₁ w₂) (laneEncode r_ds d cert.encode)
        (laneDecode r_ds d outRegs cert.decode) ops (ν₀'.map SeqOutcome.ofLatentState)
        ν_final' T_ops' ∧
      S_spec.Contract ops (ν_final'.map SeqOutcome.transcript) ∧
      T_ops' ≤ ((F * cert.initPotential : ℕ) : ℝ≥0∞) +
        ((ops.map fun o => F * cert.charge o + ov).sum : ℝ≥0∞) := by
  obtain ⟨ν_final, T_ops, hex, hcontract, hcost⟩ := hsteps_rb ops _ hv hinv'.2
  obtain ⟨ν_final', T_ops', hex', htr, hT⟩ := lift_execStepsRand P inRegs outRegs cert.encode
    cert.decode hw₂ hC hfit_end hin_cov hin_only hout_cov hlf_code hin_fit_w₂ hout_fit_w₂ hex
    (ν' := ν₀'.map SeqOutcome.ofLatentState)
    (by simp [PMF.map_comp, Function.comp_def, SeqOutcome.ofLatentState])
    (fun _ ht' => by supp_cases ht'; exact hinv'.1 _ ‹_›)
  have hsum : (ops.map fun o => randStepFactor C a w₁ w₂ (maxConstBits P.code) * cert.charge o +
      (randBodyOverhead r_ds C a w₁ w₂ + ioOverhead (3 * oversampleCap C a) inRegs.length
        outRegs.length)).sum =
      randStepFactor C a w₁ w₂ (maxConstBits P.code) * (ops.map cert.charge).sum +
        ops.length * (randBodyOverhead r_ds C a w₁ w₂ +
          ioOverhead (3 * oversampleCap C a) inRegs.length outRegs.length) := by
    rw [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate, smul_eq_mul]
  refine ⟨ν_final', T_ops', hex', htr ▸ hcontract, ?_⟩
  rw [hT, hsum]
  simp only [Nat.cast_add, Nat.cast_mul]
  exact (add_le_add_left (mul_le_mul_right hcost _) _).trans_eq (by rw [mul_add, add_assoc])

/-- Lift a fixed-memory `Randomized.ObliviousSequenceImpl` bidirectionally from `w₁` to `w₂`
(`2 ≤ w₂`, `w₁ ≤ C * w₂`) over `Basis.exact`, preserving `S_spec.Contract` verbatim at tight packed
capacity `packedWords (cert.space + srcBase) w₁ w₂`. Use `.toStandard` for `Basis.standard`. -/
@[expose] noncomputable def adjustObliviousSequence {isExact : Bool}
    {C a r_ds k_init base srcBase w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init}
    {S_spec : DataStructure.ObliviousSequenceSpec.{u, v}} {params : Fin k_init → ℕ}
    (cert : Randomized.ObliviousSequenceImpl.{u, v, z} P S_spec w₁ srcBase params)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁)
    (hS_fit_w₁ : Fits w₁ (cert.space + srcBase))
    (hfit_end : Fits w₂ (base + packedWords (cert.space + srcBase) w₁ w₂))
    (hparams_w₁ : ∀ j, Fits w₁ (params j)) (hcompat : InitParamsCompat P srcBase cert.space params)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : ∀ o, ∀ i, P.input i = true → Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_fit_w₂ : ∀ o (regs : Fin r_ds → ℕ) res, cert.decode o regs = some res →
      ∀ i ∈ outRegs, Fits w₂ (regs i))
    (hlf_init : IsLoopUntilFree P.initSetup) (hlf_code : IsLoopUntilFree P.code)
    (hsetup_rb : ∀ {x₁ : Data r_ds},
      x₁.Bounded w₁ → x₁.regs P.baseReg = srcBase → x₁.regs P.frontierReg = srcBase + cert.space →
      (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ k ∈ (Block.mk srcBase cert.space).footprint, x₁.mem k = 0) →
      ∃ ν₀ : PMF (LatentState cert.Latent (Data r_ds)),
        HasExecRandBounded w₁ (cert.space + srcBase) P.initSetup x₁ (ν₀.map LatentState.data)
          cert.setupTime ∧ cert.initInv ν₀ ∧
        ∀ t ∈ ν₀.support, Modifies (Block.mk srcBase cert.space).footprint x₁.mem t.data.mem)
    (hsteps_rb : ∀ (ops : List S_spec.Op) (ν₀ : PMF (LatentState cert.Latent (Data r_ds))),
      S_spec.ValidOpSeq ops → cert.initInv ν₀ →
      ∃ (ν_final : PMF (SeqOutcome cert.Latent S_spec.Result (Data r_ds))) (T_ops : ℝ≥0∞),
        ExecStepsRandBounded P S_spec cert.Latent w₁ (cert.space + srcBase) srcBase cert.space
          cert.encode cert.decode ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
        S_spec.Contract ops (ν_final.map SeqOutcome.transcript) ∧
        T_ops ≤ (cert.initPotential : ℝ≥0∞) + ((ops.map cert.charge).sum : ℝ≥0∞)) :
    Randomized.ObliviousSequenceImpl.{u, v, z}
      (adjustRandSubroutineCode isExact C a w₁ w₂ srcBase cert.space P inRegs outRegs)
      S_spec w₂ base params where
  Latent := cert.Latent
  space := packedWords (cert.space + srcBase) w₁ w₂
  spanTime := spanSteps (packedWords (cert.space + srcBase) w₁ w₂)
  setupTime := (randStepFactor C a w₁ w₂ (maxConstBits P.initSetup) : ℝ≥0∞) * cert.setupTime +
    (randSetupOverhead r_ds C a k_init w₁ w₂ srcBase cert.space : ℝ≥0∞)
  initPotential := randStepFactor C a w₁ w₂ (maxConstBits P.code) * cert.initPotential
  charge o := randStepFactor C a w₁ w₂ (maxConstBits P.code) * cert.charge o +
    (randBodyOverhead r_ds C a w₁ w₂ + ioOverhead (3 * oversampleCap C a) inRegs.length
      outRegs.length)
  initInv ν₀' :=
    (∀ t' ∈ ν₀'.support, t'.data.Bounded w₂ ∧
      MultiRel r_ds (3 * oversampleCap C a) base (cert.space + srcBase) w₁ w₂
        (fixedDecode r_ds (3 * oversampleCap C a) base (cert.space + srcBase) w₁ w₂ t'.data)
        (t'.data.comap (Fin.castAdd r_ds))) ∧
    cert.initInv (ν₀'.map fun t' => ⟨t'.latent,
      fixedDecode r_ds (3 * oversampleCap C a) base (cert.space + srcBase) w₁ w₂ t'.data⟩)
  encode := laneEncode r_ds (3 * oversampleCap C a) cert.encode
  decode := laneDecode r_ds (3 * oversampleCap C a) outRegs cert.decode
  bounded hinv t' ht' := (hinv.1 t' ht').1
  clear_nodup := subClear_nodup r_ds (3 * oversampleCap C a)
  params_not_clear := subParams_not_clear P.initParams
  incCur_eval := subIncCur_eval
  span_exec _ hfr hpar := fixedAllocSpan_exec P.initParams hfit_end hfr hpar
  setup_exec hx₂ hb₂ _ hpar₂ hz₂ :=
    let ⟨ν₀', hex, hinv, hsupp⟩ := oblivSub_setup_execBounded cert inRegs outRegs hw₂ hC hw₁_fit
      hS_fit_w₁ hfit_end hparams_w₁ hcompat hlf_init hsetup_rb hx₂ hb₂ hpar₂ hz₂
    ⟨ν₀', hex.toExecCodeDist, hinv, hsupp⟩
  steps_exec ops ν₀' hv hinv' :=
    let ⟨νf, T, hex, hc, ht⟩ := oblivSub_steps_execBounded cert inRegs outRegs hw₂ hC hfit_end.le
      hin_cov hin_only hin_fit_w₂ hout_cov hout_fit_w₂ hlf_code hsteps_rb ops ν₀' hv hinv'
    ⟨νf, T, hex.mono_step (fun h => h.toExecCodeDist), hc, ht⟩

/-- Compose `adjustObliviousSequence` with `RegisterReduce.reduceObliviousSequence` on a
source-indexed `SubroutineLayout r_ds k_init r_phys`, preserving `S_spec.Contract` verbatim with a
single persistent register `L.pBase`. -/
noncomputable abbrev adjustAndReduceObliviousSequence {isExact : Bool}
    {C a r_ds k_init r_phys base srcBase w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init}
    {S_spec : DataStructure.ObliviousSequenceSpec.{u, v}} {params : Fin k_init → ℕ}
    (cert : Randomized.ObliviousSequenceImpl.{u, v, z} P S_spec w₁ srcBase params)
    (L : SubroutineLayout r_ds k_init r_phys) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hw₁_fit : Fits w₂ w₁) (hS_fit_w₁ : Fits w₁ (cert.space + srcBase))
    (hfit_total : Fits w₂ (base + (packedWords (cert.space + srcBase) w₁ w₂ +
      (randBidirRegs r_ds C a + 1))))
    (hparams_w₁ : ∀ j, Fits w₁ (params j))
    (hpar_base : ∀ j, L.initPhys j = L.pBase → params j = base)
    (hcompat : InitParamsCompat P srcBase cert.space params)
    (hin_cov : ∀ i, P.input i = true → ∃ p ∈ L.inPairs, p.2 = i)
    (hin_only : ∀ p ∈ L.inPairs, P.input p.2 = true)
    (hin_fit_w₂ : ∀ o, ∀ i, P.input i = true → Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ p ∈ L.outPairs, r₁ p.1 = r₂ p.1) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_fit_w₂ : ∀ o (regs : Fin r_ds → ℕ) res, cert.decode o regs = some res →
      ∀ p ∈ L.outPairs, Fits w₂ (regs p.1))
    (hlf_init : IsLoopUntilFree P.initSetup) (hlf_code : IsLoopUntilFree P.code)
    (hsetup_rb : ∀ {x₁ : Data r_ds},
      x₁.Bounded w₁ → x₁.regs P.baseReg = srcBase → x₁.regs P.frontierReg = srcBase + cert.space →
      (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ k ∈ (Block.mk srcBase cert.space).footprint, x₁.mem k = 0) →
      ∃ ν₀ : PMF (LatentState cert.Latent (Data r_ds)),
        HasExecRandBounded w₁ (cert.space + srcBase) P.initSetup x₁ (ν₀.map LatentState.data)
          cert.setupTime ∧ cert.initInv ν₀ ∧
        ∀ t ∈ ν₀.support, Modifies (Block.mk srcBase cert.space).footprint x₁.mem t.data.mem)
    (hsteps_rb : ∀ (ops : List S_spec.Op) (ν₀ : PMF (LatentState cert.Latent (Data r_ds))),
      S_spec.ValidOpSeq ops → cert.initInv ν₀ →
      ∃ (ν_final : PMF (SeqOutcome cert.Latent S_spec.Result (Data r_ds))) (T_ops : ℝ≥0∞),
        ExecStepsRandBounded P S_spec cert.Latent w₁ (cert.space + srcBase) srcBase cert.space
          cert.encode cert.decode ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
        S_spec.Contract ops (ν_final.map SeqOutcome.transcript) ∧
        T_ops ≤ (cert.initPotential : ℝ≥0∞) + ((ops.map cert.charge).sum : ℝ≥0∞)) :=
  let d := 3 * oversampleCap C a
  let inRegs := L.inPairs.map Prod.snd
  let outRegs := L.outPairs.map Prod.fst
  let packed := packedWords (cert.space + srcBase) w₁ w₂
  let hfit_end : Fits w₂ (base + packed) := hfit_total.of_le (by omega)
  let hin_cov' : ∀ i, P.input i = true → i ∈ inRegs := fun i hi =>
    let ⟨p, hp, hpe⟩ := hin_cov i hi; hpe ▸ List.mem_map_of_mem hp
  let hin_only' : ∀ i ∈ inRegs, P.input i = true := fun _ hi =>
    let ⟨p, hp, hpe⟩ := List.mem_map.mp hi; hpe ▸ hin_only p hp
  let hout_cov' : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂ := fun o _ _ h =>
    hout_cov o _ _ fun p hp => h p.1 (List.mem_map_of_mem hp)
  let hout_fit' : ∀ o (regs : Fin r_ds → ℕ) res, cert.decode o regs = some res →
      ∀ i ∈ outRegs, Fits w₂ (regs i) := fun o regs res hd _ hi =>
    let ⟨p, hp, hpe⟩ := List.mem_map.mp hi; hpe ▸ hout_fit_w₂ o regs res hd p hp
  reduceObliviousSequence exactAdditiveSimExact arity_le_two_exact
    (adjustObliviousSequence cert inRegs outRegs hw₂ hC hw₁_fit hS_fit_w₁ hfit_end hparams_w₁
      hcompat hin_cov' hin_only' hin_fit_w₂ hout_cov' hout_fit' hlf_init hlf_code hsetup_rb
      hsteps_rb)
    (liftSubroutineLayout d L) (fixedAllocSpanPhys (liftSubroutineLayout d L) packed)
    (fun q hq => by
      dsimp only [adjustRandSubroutineCode, laneInput] at hq
      split_ifs at hq with h
      · obtain ⟨p, hp, hpe⟩ := hin_cov _ hq
        have hpe' := congrArg Fin.val hpe
        exact ⟨(p.1, lane r_ds d p.2), List.mem_map_of_mem hp,
          Fin.ext (by dsimp [lane, d] at hpe' ⊢; omega)⟩)
    (fun _ hp => let ⟨q, hq, hqe⟩ := List.mem_map.mp hp
      by simpa [← hqe, adjustRandSubroutineCode, laneInput_lane, d] using hin_only q hq)
    (fun o _ _ h => hout_cov o _ _ fun p hp => by
      have hm : p.1 ∈ outRegs := List.mem_map_of_mem hp
      simpa [hm] using h (lane r_ds d p.1, p.2) (List.mem_map_of_mem hp))
    (subInitParamsCompat hcompat rfl rfl rfl)
    (FitsLayout.of_bound (base := base) (by omega) (hfit_total.of_le (by omega))
      (by rw [fits_iff] at hfit_total; omega))
    hfit_total
    (fun _ hfr hpar => fixedAllocSpanPhys_exec (liftSubroutineLayout d L) hfit_end hpar_base
      hfr hpar)
    (fun hx₂ hb₂ _ hpar₂ hz₂ => oblivSub_setup_execBounded cert inRegs outRegs hw₂ hC hw₁_fit
      hS_fit_w₁ hfit_end hparams_w₁ hcompat hlf_init hsetup_rb hx₂ hb₂ hpar₂ hz₂)
    (fun ops ν₀' hv hinv' => oblivSub_steps_execBounded cert inRegs outRegs hw₂ hC hfit_end.le
      hin_cov' hin_only' hin_fit_w₂ hout_cov' hout_fit' hlf_code hsteps_rb ops ν₀' hv hinv')

end Cslib.DataStructure.WordRAM.WordSize

end
