/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.CodeDist
import CslibFrontier.Probability.PMF.Expect

/-!
# Injective port embeddings for address-space word RAMs

This module lifts address-space word-RAM instructions (`Op`, `Atom`) and structured programs
(`Code`) along an arbitrary port map `f : ι₁ → ι₂` backed by pointwise capability inclusion
`hle : ∀ i, σ₁ i ≤ σ₂ (f i)`.

When `f` is injective, overlaying `x.addressSpaces` onto an arbitrary host store `base` via
`Function.extend f x.addressSpaces base` (`Data.embedPort f base x`) preserves every port outside
`Set.range f`, matches `Op.eval` exactly, and transports both `CodeExecPeak` and `CodeExecDist`
with zero step overhead and peak-frontier bound `embedPeak f base peak₁`.

All definitions and theorems are universe-polymorphic over `ι₁ : Type u` and `ι₂ : Type v`, and
this module stays independent of `CslibFrontier.DataStructure` and
`CslibFrontier.Computability.WordRAM.Resizable`. This module is original infrastructure for
tracking issue #13293, serving
`CslibFrontier/DataStructure/Dictionary/WordRAM/ResizableSuccinct/Migration.lean`. Deterministic
(`CodeExecPeak.mapPort`) and distributional (`CodeExecDist.mapPort`) transport remain together in
one small module until a deterministic-only consumer arises, because the sole consumer
`ResizableSuccinct` requires `CodeExecDist.mapPort`.

## Main definitions

* `Cslib.WordRAM.AddressSpace.Data.embedPort`, `Cslib.WordRAM.AddressSpace.embedPeak`: overlay a
  machine state (using `Function.extend f x.addressSpaces base`) or peak-frontier vector onto a
  host `AddressSpaceStore` along `f`.
* `Cslib.WordRAM.AddressSpace.Op.mapPort`, `Cslib.WordRAM.AddressSpace.Atom.mapPort`,
  `Cslib.WordRAM.AddressSpace.Code.mapPort`: reindex ports along `f`, transporting write, grow,
  and shrink permissions via `hle`.

## Main results

* `Cslib.WordRAM.AddressSpace.Code.readsWidth_mapPort`: port reindexing preserves CPU-register-width
  reads exactly.
* `Cslib.WordRAM.AddressSpace.Op.eval_mapPort`: exact data-instruction evaluation commutation on
  embedded states for injective `f`.
* `Cslib.WordRAM.AddressSpace.CodeExecPeak.mapPort`: zero-overhead transport of demonic structured
  execution preserving every host port outside `Set.range f`.
* `Cslib.WordRAM.AddressSpace.CodeExecDist.mapPort`: zero-overhead transport of distributional
  structured execution (including `loop_geometric`) preserving every host port outside
  `Set.range f`.
-/

public section

open scoped ENNReal
open Cslib.Probability.PMF (LoopStateInv loopExit loopExit_map tsum_map_mul)

namespace Cslib.WordRAM.AddressSpace

universe u v

variable {ι₁ : Type u} {ι₂ : Type v} {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂}
variable {B : Basis} {r : ℕ}

/-! ## State and peak overlays -/

/-- Overlay `x.addressSpaces` onto host store `base` along `f`, keeping `x.regs` unchanged. -/
@[expose] noncomputable def Data.embedPort (f : ι₁ → ι₂) (base : AddressSpaceStore ι₂)
    (x : Data ι₁ r) : Data ι₂ r :=
  ⟨x.regs, Function.extend f x.addressSpaces base⟩

/-- Combine source peak bounds `peak₁` on `Set.range f` with the frontiers of `base` elsewhere. -/
@[expose] noncomputable def embedPeak (f : ι₁ → ι₂) (base : AddressSpaceStore ι₂)
    (peak₁ : ι₁ → ℕ) : ι₂ → ℕ :=
  Function.extend f peak₁ (fun j => (base j).frontier)

/-- `Data.embedPort f base` is injective whenever `f` is injective. -/
theorem Data.embedPort_injective {f : ι₁ → ι₂} (hf : f.Injective) (base : AddressSpaceStore ι₂) :
    (Data.embedPort (r := r) f base).Injective := by
  intro x y h
  refine Data.ext (congrArg (Data.regs (ι := ι₂)) h) (funext fun i => ?_)
  simpa only [Data.embedPort, hf.extend_apply] using
    congrFun (congrArg (Data.addressSpaces (ι := ι₂)) h) (f i)

/-- Reading an embedded peak vector at `f i` yields `peak₁ i` when `f` is injective. -/
@[simp] theorem embedPeak_apply_self {f : ι₁ → ι₂} (hf : f.Injective)
    (base : AddressSpaceStore ι₂) (peak₁ : ι₁ → ℕ) (i : ι₁) :
    embedPeak f base peak₁ (f i) = peak₁ i :=
  hf.extend_apply peak₁ (fun j => (base j).frontier) i

/-- Reading an embedded peak vector outside `Set.range f` recovers `(base j).frontier`. -/
theorem embedPeak_apply_not_mem (f : ι₁ → ι₂) (base : AddressSpaceStore ι₂)
    (peak₁ : ι₁ → ℕ) {j : ι₂} (hj : j ∉ Set.range f) :
    embedPeak f base peak₁ j = (base j).frontier :=
  Function.extend_apply' peak₁ (fun j => (base j).frontier) j hj

private theorem embedPeak_frontier (f : ι₁ → ι₂) (base : AddressSpaceStore ι₂)
    (store₁ : AddressSpaceStore ι₁) :
    (fun j => (Function.extend f store₁ base j).frontier) =
      embedPeak f base (fun i => (store₁ i).frontier) :=
  funext fun _ => Function.apply_extend AddressSpace.frontier ..

private theorem embedPeak_max (f : ι₁ → ι₂) (base : AddressSpaceStore ι₂)
    (p₁ p₂ : ι₁ → ℕ) :
    (fun j => max (embedPeak f base p₁ j) (embedPeak f base p₂ j)) =
      embedPeak f base (fun i => max (p₁ i) (p₂ i)) := by
  funext j
  simp only [embedPeak, Function.extend]
  split_ifs <;> simp only [max_self]

private theorem embedPeak_mono (f : ι₁ → ι₂) (base : AddressSpaceStore ι₂)
    {p₁ p₂ : ι₁ → ℕ} (hp : ∀ i, p₁ i ≤ p₂ i) (j : ι₂) :
    embedPeak f base p₁ j ≤ embedPeak f base p₂ j := by
  simp only [embedPeak, Function.extend]
  split_ifs with h
  · exact hp h.choose
  · exact le_rfl

private theorem extend_frontier_le (f : ι₁ → ι₂) (base : AddressSpaceStore ι₂)
    {store₁ : AddressSpaceStore ι₁} {peakBound : ι₁ → ℕ}
    (hfr : ∀ i, (store₁ i).frontier ≤ peakBound i) (j : ι₂) :
    (Function.extend f store₁ base j).frontier ≤ embedPeak f base peakBound j :=
  (congrFun (embedPeak_frontier f base store₁) j).trans_le (embedPeak_mono f base hfr j)

/-! ## Syntax translations -/

/-- Reindex the address space ports referenced by a data instruction along `f`. -/
@[expose] def Op.mapPort (f : ι₁ → ι₂) (hle : ∀ i, σ₁ i ≤ σ₂ (f i)) :
    Op σ₁ B r → Op σ₂ B r
  | .const d v => .const d v
  | .copy d s => .copy d s
  | .alu fn d args => .alu fn d args
  | .load d t a => .load d (f t) a
  | .store t ht a s =>
    let ⟨hwrite, _, _⟩ := hle t
    .store (f t) (hwrite ht) a s
  | .shrink t ht =>
    let ⟨_, _, hshrink⟩ := hle t
    .shrink (f t) (hshrink ht)
  | .addressSpaceLen d t => .addressSpaceLen d (f t)
  | .addressSpaceWidth d t => .addressSpaceWidth d (f t)

/-- Reindex the address space ports referenced by a primitive structured atom along `f`. -/
@[expose] def Atom.mapPort (f : ι₁ → ι₂) (hle : ∀ i, σ₁ i ≤ σ₂ (f i)) :
    Atom σ₁ B r → Atom σ₂ B r
  | .op o => .op (o.mapPort f hle)
  | .grow d t ht =>
    let ⟨_, hgrow, _⟩ := hle t
    .grow d (f t) (hgrow ht)
  | .rand dst src => .rand dst src

/-- Reindex the address space ports referenced by a structured program along `f`. -/
@[expose] def Code.mapPort (f : ι₁ → ι₂) (hle : ∀ i, σ₁ i ≤ σ₂ (f i))
    (c : Code σ₁ B r) : Code σ₂ B r :=
  c.map (Atom.mapPort f hle) id

/-- Port reindexing preserves whether a structured program reads the CPU register width. -/
@[simp] theorem Code.readsWidth_mapPort (f : ι₁ → ι₂) (hle : ∀ i, σ₁ i ≤ σ₂ (f i))
    (c : Code σ₁ B r) : (c.mapPort f hle).ReadsWidth ↔ c.ReadsWidth := by
  have hatom (a : Atom σ₁ B r) : (a.mapPort f hle).ReadsWidth ↔ a.ReadsWidth := by
    cases a with
    | op o => cases o <;> simp [Atom.mapPort, Op.mapPort, Atom.ReadsWidth, Op.ReadsWidth]
    | grow | rand => rfl
  induction c <;>
    simp_all [Code.mapPort, Cslib.Program.Code.map, Code.ReadsWidth, or_and_right, exists_or]

/-! ## Execution transport -/

private theorem put_embedPort (f : ι₁ → ι₂) (base : AddressSpaceStore ι₂)
    (w : ℕ) (x : Data ι₁ r) (d : Fin r) (val : ℕ) :
    (x.embedPort f base).put w d val = (x.put w d val).map (Data.embedPort f base) := by
  unfold Data.put
  split_ifs <;> rfl

/-- Evaluating a port-reindexed data instruction on an embedded state commutes with `embedPort`. -/
theorem Op.eval_mapPort [DecidableEq ι₁] [DecidableEq ι₂]
    (f : ι₁ → ι₂) (hf : f.Injective) (hle : ∀ i, σ₁ i ≤ σ₂ (f i))
    (base : AddressSpaceStore ι₂) (w : ℕ) (o : Op σ₁ B r) (x : Data ι₁ r) :
    (o.mapPort f hle).eval w (x.embedPort f base) =
      (o.eval w x).map (Data.embedPort f base) := by
  cases o with
  | const d val => exact put_embedPort f base w x d val
  | copy d s => rfl
  | alu fn d args =>
    simp only [Op.mapPort, Op.eval, Data.embedPort]
    cases B.interp w fn (x.regs ∘ args) with
    | none => rfl
    | some val => exact put_embedPort f base w x d val
  | load d t a =>
    simp only [Op.mapPort, Op.eval, Data.embedPort, hf.extend_apply]
    cases (x.addressSpaces t).read? (x.regs a) with
    | none => rfl
    | some val => exact put_embedPort f base w x d val
  | store t _ _ _ | shrink t _ =>
    simp only [Op.mapPort, Op.eval, Data.embedPort, hf.extend_apply, Option.map_map]
    exact congrArg (Option.map · _)
      (funext fun bank => congrArg (Data.mk x.regs) (hf.extend_update _ _ t bank).symm)
  | addressSpaceLen d t =>
    simpa only [Op.mapPort, Op.eval, Data.embedPort, hf.extend_apply] using
      put_embedPort f base w x d (x.addressSpaces t).frontier
  | addressSpaceWidth d t =>
    simpa only [Op.mapPort, Op.eval, Data.embedPort, hf.extend_apply] using
      put_embedPort f base w x d (x.addressSpaces t).width

/-- Lift a `CodeExecPeak` derivation along an injective port embedding `f`, keeping every port
outside `Set.range f` fixed at `base` with exact step bound `bound`. -/
theorem CodeExecPeak.mapPort [DecidableEq ι₁] [DecidableEq ι₂]
    (f : ι₁ → ι₂) (hf : f.Injective) (hle : ∀ i, σ₁ i ≤ σ₂ (f i))
    (base : AddressSpaceStore ι₂) {w bound : ℕ} {c : Code σ₁ B r} {x : Data ι₁ r}
    {post : Data ι₁ r → (ι₁ → ℕ) → Prop} (h : CodeExecPeak w c x post bound) :
    CodeExecPeak w (c.mapPort f hle) (x.embedPort f base)
      (fun y peak => ∃ y₁ peak₁, post y₁ peak₁ ∧
        y = y₁.embedPort f base ∧ peak = embedPeak f base peak₁) bound := by
  have join {c₂ : Code σ₁ B r} {n₂ : ℕ} {mid post' : Data ι₁ r → (ι₁ → ℕ) → Prop}
      (ih₂ : ∀ y₁ peak₁, mid y₁ peak₁ →
        CodeExecPeak w (c₂.mapPort f hle) (y₁.embedPort f base)
          (fun z peak₂ => ∃ z₁ p₂, post' z₁ (fun i => max (peak₁ i) (p₂ i)) ∧
            z = z₁.embedPort f base ∧ peak₂ = embedPeak f base p₂) n₂) :
      ∀ y peak₁, (∃ y₁ p₁, mid y₁ p₁ ∧ y = y₁.embedPort f base ∧ peak₁ = embedPeak f base p₁) →
        CodeExecPeak w (c₂.mapPort f hle) y
          (fun z peak₂ => ∃ z₁ p, post' z₁ p ∧
            z = z₁.embedPort f base ∧
            (fun j => max (peak₁ j) (peak₂ j)) = embedPeak f base p) n₂ := by
    rintro _ _ ⟨y₁, p₁, hy₁, rfl, rfl⟩
    exact (ih₂ y₁ p₁ hy₁).mono
      (fun _ _ ⟨z₁, p₂, hz, hz_eq, hp₂⟩ =>
        ⟨z₁, _, hz, hz_eq, hp₂ ▸ embedPeak_max f base p₁ p₂⟩) le_rfl
  induction h with
  | skip hp => exact .skip ⟨_, _, hp, rfl, embedPeak_frontier f base _⟩
  | @op o _ _ _ heval hp =>
    have heval' := (Op.eval_mapPort f hf hle base w o _).trans (congrArg (Option.map _) heval)
    exact .op heval' ⟨_, _, hp, rfl, embedPeak_frontier f base _⟩
  | @grow d t ht x₁ _ hfit hp =>
    have hfit' : Fits w (((x₁.embedPort f base).addressSpaces (f t)).frontier + 1) := by
      simpa only [Data.embedPort, hf.extend_apply] using hfit
    refine .grow hfit' fun val bank hpush => ?_
    simp only [Data.embedPort, hf.extend_apply] at hpush
    refine ⟨(x₁.setAddressSpace t bank).set d (x₁.addressSpaces t).frontier, _,
      hp val bank hpush, ?_, ?_⟩
    · simp only [Data.embedPort, Data.set, Data.setAddressSpace, hf.extend_apply, hf.extend_update]
    · simp only [Data.embedPort, Data.set, Data.setAddressSpace, ← hf.extend_update,
        embedPeak_frontier f base]
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ (join ih₂)
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_exit hc hp => exact .loop_exit hc ⟨_, _, hp, rfl, embedPeak_frontier f base _⟩
  | loop_iter hc _ _ ihb ihl => exact .loop_iter hc ihb (join ihl)
  | loopUntil_exit hc hp => exact .loopUntil_exit hc ⟨_, _, hp, rfl, embedPeak_frontier f base _⟩
  | loopUntil_iter hc _ _ ihb ihl => exact .loopUntil_iter hc ihb (join ihl)
  | mono _ hpost hb ih =>
    exact ih.mono (fun _ _ ⟨y₁, p₁, hp, hy, hpk⟩ => ⟨y₁, p₁, hpost y₁ p₁ hp, hy, hpk⟩) hb

private theorem bind_embedPort [DecidableEq ι₂] {w : ℕ} {c : Code σ₂ B r}
    {x : Data ι₂ r} {peakBound : ι₂ → ℕ} {prefixTime : ℝ≥0∞}
    {emb : Data ι₁ r → Data ι₂ r} (hemb : emb.Injective)
    {μ₁ : PMF (Data ι₁ r)} {μ₂ : Data ι₁ r → PMF (Data ι₁ r)} {T₂ : Data ι₁ r → ℝ≥0∞}
    (mk : ∀ (T₂' : Data ι₂ r → ℝ≥0∞) (μ₂' : Data ι₂ r → PMF (Data ι₂ r)),
      (∀ z ∈ (μ₁.map emb).support, ∃ u ∈ μ₁.support, z = emb u ∧ T₂' z = T₂ u ∧
        μ₂' z = (μ₂ u).map emb) →
      CodeExecDist w c x peakBound (prefixTime + ∑' z, (μ₁.map emb) z * T₂' z)
        ((μ₁.map emb).bind μ₂')) :
    CodeExecDist w c x peakBound (prefixTime + ∑' u, μ₁ u * T₂ u) ((μ₁.bind μ₂).map emb) := by
  let T₂' := Function.extend emb T₂ 0
  let μ₂' := Function.extend emb (fun u => (μ₂ u).map emb) (fun _ => PMF.pure x)
  refine (mk T₂' μ₂' fun z hz => ?_).congr_dist ?_ ?_
  · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact ⟨u, hu, rfl, hemb.extend_apply .., hemb.extend_apply ..⟩
  · rw [PMF.bind_map, PMF.map_bind]
    exact congrArg (μ₁.bind ·) (funext fun u =>
      hemb.extend_apply (fun v => (μ₂ v).map emb) (fun _ => PMF.pure x) u)
  · rw [tsum_map_mul]
    simp only [T₂', hemb.extend_apply, le_rfl]

private theorem loop_geometric_mapPort [DecidableEq ι₂]
    (f : ι₁ → ι₂) (hf : f.Injective) (hle : ∀ i, σ₁ i ≤ σ₂ (f i))
    (base : AddressSpaceStore ι₂) {w : ℕ} {cond : Cond r} {body : Code σ₁ B r}
    {peakBound : ι₁ → ℕ} {I : Data ι₁ r → Prop}
    {μ_body : Data ι₁ r → PMF (Data ι₁ r)} {T_body : Data ι₁ r → ℝ≥0∞}
    {B_body p_exit : ℝ≥0∞} {x : Data ι₁ r}
    (hp_pos : 0 < p_exit)
    (ih_body : ∀ z, I z → cond.Holds ⟨z.regs, fun _ => 0⟩ →
      CodeExecDist w (body.mapPort f hle) (z.embedPort f base) (embedPeak f base peakBound)
        (T_body z) ((μ_body z).map (Data.embedPort f base)))
    (hB : ∀ z, I z → cond.Holds ⟨z.regs, fun _ => 0⟩ → T_body z ≤ B_body)
    (hinv : ∀ z, I z → cond.Holds ⟨z.regs, fun _ => 0⟩ →
      ∀ y ∈ (μ_body z).support,
        LoopStateInv (fun u : Data ι₁ r => cond.Holds ⟨u.regs, fun _ => 0⟩) I (fun _ => True) y)
    (hp_exit : ∀ z, I z → cond.Holds ⟨z.regs, fun _ => 0⟩ →
      p_exit ≤ (μ_body z).toOuterMeasure {y : Data ι₁ r | ¬cond.Holds ⟨y.regs, fun _ => 0⟩})
    (hfr : ¬cond.Holds ⟨x.regs, fun _ => 0⟩ → ∀ i, (x.addressSpaces i).frontier ≤ peakBound i)
    (hx : LoopStateInv (fun u : Data ι₁ r => cond.Holds ⟨u.regs, fun _ => 0⟩) I (fun _ => True) x) :
    CodeExecDist w (.loop cond (body.mapPort f hle)) (x.embedPort f base)
      (embedPeak f base peakBound) ((B_body + 2) / p_exit + 2)
      ((loopExit (fun u : Data ι₁ r => cond.Holds ⟨u.regs, fun _ => 0⟩) μ_body x).map
        (Data.embedPort f base)) := by
  let emb : Data ι₁ r → Data ι₂ r := Data.embedPort f base
  have hemb : emb.Injective := Data.embedPort_injective hf base
  let g₁ (u : Data ι₁ r) := cond.Holds ⟨u.regs, fun _ => 0⟩
  let g₂ (z : Data ι₂ r) := cond.Holds ⟨z.regs, fun _ => 0⟩
  let I' (z : Data ι₂ r) := ∃ u, I u ∧ z = emb u
  let T' := Function.extend emb T_body 0
  let μ' := Function.extend emb (fun u => (μ_body u).map emb) (fun _ => PMF.pure (emb x))
  have lift {u} (hu : LoopStateInv g₁ I (fun _ => True) u) :
      LoopStateInv g₂ I' (fun _ => True) (emb u) :=
    hu.imp (fun ⟨hc, hI⟩ => ⟨hc, u, hI, rfl⟩) id
  have hinv' : ∀ z, I' z → g₂ z → ∀ y ∈ (μ' z).support,
      LoopStateInv g₂ I' (fun _ => True) y := by
    rintro _ ⟨u, hIu, rfl⟩ hcu y hy
    simp only [μ', hemb.extend_apply] at hy
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact lift (hinv u hIu hcu v hv)
  have hpe' : ∀ z, I' z → g₂ z → p_exit ≤ (μ' z).toOuterMeasure {y | ¬g₂ y} := by
    rintro _ ⟨u, hIu, rfl⟩ hcu
    simpa only [μ', hemb.extend_apply, PMF.toOuterMeasure_map_apply] using
      show p_exit ≤ (μ_body u).toOuterMeasure (emb ⁻¹' {y | ¬g₂ y}) from hp_exit u hIu hcu
  refine (CodeExecDist.loop_geometric I' (T_body := T') hp_pos ?_ ?_ hinv' hpe'
    (fun hcx => extend_frontier_le f base (hfr hcx)) (lift hx)).congr_dist
    (loopExit_map (fun _ => Iff.rfl) (fun u _ => hemb.extend_apply _ _ u) x) le_rfl
  · rintro _ ⟨u, hIu, rfl⟩ hcu
    simpa only [T', μ', hemb.extend_apply] using ih_body u hIu hcu
  · rintro _ ⟨u, hIu, rfl⟩ hcu
    simpa only [T', hemb.extend_apply] using hB u hIu hcu

/-- Lift a `CodeExecDist` derivation along an injective port embedding `f`, keeping every port
outside `Set.range f` fixed at `base` with identical peak mapping and expected step bound `T`. -/
theorem CodeExecDist.mapPort [DecidableEq ι₁] [DecidableEq ι₂]
    (f : ι₁ → ι₂) (hf : f.Injective) (hle : ∀ i, σ₁ i ≤ σ₂ (f i))
    (base : AddressSpaceStore ι₂) {w : ℕ} {c : Code σ₁ B r} {x : Data ι₁ r}
    {peakBound : ι₁ → ℕ} {T : ℝ≥0∞} {μ : PMF (Data ι₁ r)}
    (h : CodeExecDist w c x peakBound T μ) :
    CodeExecDist w (c.mapPort f hle) (x.embedPort f base)
      (embedPeak f base peakBound) T (μ.map (Data.embedPort f base)) := by
  have hemb := Data.embedPort_injective (r := r) hf base
  induction h with
  | of_codeExecPeak hd =>
    simpa only [PMF.pure_map] using CodeExecDist.of_codeExecPeak
      ((hd.mapPort f hf hle base).mono (fun _ _ ⟨_, _, ⟨hz, hpk⟩, hy, hpk'⟩ =>
        ⟨hy.trans (congrArg _ hz), fun j => hpk' ▸ embedPeak_mono f base hpk j⟩) le_rfl)
  | @rand dst src x₁ pk hfr hfit =>
    exact (CodeExecDist.rand (ι := ι₂) (σ := σ₂) (B := B)
      (dst := dst) (src := src) (x := x₁.embedPort f base) (peakBound := embedPeak f base pk)
      (extend_frontier_le f base hfr) hfit).congr_dist
      (PMF.map_comp (fun k : Fin (x₁.regs src + 1) => x₁.set dst k.val) _
        (Data.embedPort f base)).symm le_rfl
  | mono _ hT ih => exact ih.mono hT
  | seq _ _ ih₁ ih₂ =>
    exact bind_embedPort hemb fun T₂' μ₂' hm => ih₁.seq fun z hz => by
      obtain ⟨u, hu, rfl, hT, hμ⟩ := hm z hz
      exact hT ▸ hμ ▸ ih₂ u hu
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_iter hc _ _ ihb ihr =>
    exact bind_embedPort hemb fun T₂' μ₂' hm => .loop_iter hc ihb fun z hz => by
      obtain ⟨u, hu, rfl, hT, hμ⟩ := hm z hz
      exact hT ▸ hμ ▸ ihr u hu
  | loopUntil_iter hc _ _ ihb ihr =>
    exact bind_embedPort hemb fun T₂' μ₂' hm => .loopUntil_iter hc ihb fun z hz => by
      obtain ⟨u, hu, rfl, hT, hμ⟩ := hm z hz
      exact hT ▸ hμ ▸ ihr u hu
  | loop_geometric _ hp_pos _ hB hinv hp_exit hfr hx ih_body =>
    exact loop_geometric_mapPort f hf hle base hp_pos ih_body hB hinv hp_exit hfr hx

end Cslib.WordRAM.AddressSpace

end
