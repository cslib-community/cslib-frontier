/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.Randomized.MultiRand
public import CslibFrontier.Computability.WordRAM.WordSize.Standalone
import CslibFrontier.Computability.WordRAM.Resizable.RandomizedRename
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith

/-!
# Multi-limb distributional resizable lifting (`rMulti_execRCodeDist`)

Shrinking-path (`w₂ < w₁ ≤ C * w₂`) direct `ExecRCodeDist` lifting for scratch-clearing compiled
resizable `RCode` programs, including `of_demonicExec` (with `.grow` and `.shrink`), `.rand` via
`rMultiRand`, `.loopUntil`, and unbounded `.loop_geometric`.

## Main definitions

* `Cslib.WordRAM.WordSize.rRandMultiStepFactor`: per-step shrinking-path expected dilation bound.
* `Cslib.WordRAM.WordSize.rMultiRand`: multi-limb uniform sampler followed by scratch clearing.

## Main results

* `Cslib.WordRAM.WordSize.execRCodeDist_post_bounded`,
  `Cslib.WordRAM.WordSize.execRCodeDist_lift_bind_on`,
  `Cslib.WordRAM.WordSize.execRCodeDist_loop_geometric_on`,
  `Cslib.WordRAM.WordSize.rMulti_execRCodeDist`.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Resizable
open scoped ENNReal

/-- Per-source-step expected instruction dilation on the resizable multi-limb path, accounting for
trailing scratch and flag clearing (`7 * (3 * oversampleCap C a) + 16` steps). -/
@[expose] def rRandMultiStepFactor (C a maxBits : ℕ) : ℕ :=
  randMultiStepFactor C a maxBits + (7 * (3 * oversampleCap C a) + 16)

/-- Multi-limb resizable uniform sampler embedding `multiRandCode C a d s` and zeroing all flag and
working scratch registers afterward. -/
@[expose] def rMultiRand {r : ℕ} (C a : ℕ) (d s : Fin r) :
    RCode .exact (rMultiRegs r (3 * oversampleCap C a)) :=
  .seq ((RCode.ofCode (multiRandCode C a d s)).rename (Fin.castAdd 1))
    (clearRMultiAll r (3 * oversampleCap C a))

private theorem rDemonicExec_post_bounded {B : Basis} {r w L_peak T : ℕ} {c : RCode B r}
    {x : RData r} {P : RData r → Prop} (hx : x.Bounded w) (h : RDemonicExec w L_peak c x T P) :
    RDemonicExec w L_peak c x T fun y => P y ∧ y.Bounded w := by
  induction h with
  | skip hL hp => exact .skip hL ⟨hp, hx⟩
  | op hL he hp => exact .op hL he ⟨hp, hx.evalResizable he⟩
  | @grow dst x _ hL hfit hp =>
    exact .grow hL hfit fun m hm =>
      let hbm : RData.Bounded w ⟨x.regs, m, x.frontier + 1⟩ :=
        ⟨⟨hx.regs_fits, fun a => by
            by_cases ha : a < x.frontier
            · change Fits w (m a); rw [hm.1 a ha]; exact hx.mem_fits a
            · by_cases hb : a < x.frontier + 1
              · exact hm.2.1 a (by omega) hb
              · change Fits w (m a); rw [hm.2.2 a (by omega)]; exact fits_zero w⟩,
          hfit, hm.2.2⟩
      ⟨hp m hm, hbm.set (hfit.of_le (Nat.le_succ _))⟩
  | shrink hL hpos hp => exact .shrink hL hpos ⟨hp, hx.shrink hpos⟩
  | seq _ _ ih₁ ih₂ => exact (ih₁ hx).seq fun _ ⟨hq, hb⟩ => ih₂ _ hq hb
  | branch_pos hc _ ih => exact .branch_pos hc (ih hx)
  | branch_neg hc _ ih => exact .branch_neg hc (ih hx)
  | loop_exit hL hc hp => exact .loop_exit hL hc ⟨hp, hx⟩
  | loopUntil_exit hL hc hp => exact .loopUntil_exit hL hc ⟨hp, hx⟩
  | loop_iter hc _ _ ihb ihl => exact .loop_iter hc (ihb hx) fun _ ⟨hq, hb⟩ => ihl _ hq hb
  | loopUntil_iter hc _ _ ihb ihl => exact .loopUntil_iter hc (ihb hx) fun _ ⟨hq, hb⟩ => ihl _ hq hb
  | mono _ hT hPQ ih => exact (ih hx).mono hT fun _ ⟨hq, hb⟩ => ⟨hPQ _ hq, hb⟩

/-- Every state in the post-distribution support of `ExecRCodeDist` inherits `w`-bit boundedness. -/
theorem execRCodeDist_post_bounded {B : Basis} {r w L_peak : ℕ} {c : RCode B r} {x : RData r}
    {μ : PMF (RData r)} {T : ℝ≥0∞} (hx : x.Bounded w) (h : ExecRCodeDist w c x μ T L_peak) :
    ∀ y ∈ μ.support, y.Bounded w := by
  induction h with
  | of_demonicExec hd =>
    obtain ⟨_, ⟨rfl, hb⟩, _⟩ := (rDemonicExec_post_bounded hx hd).exists_post_frontier_le
    intro y hy
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hy
    exact hb
  | rand _ hfit =>
    intro y hy
    supp_cases hy with ⟨k, _, rfl⟩
    exact hx.set (hfit.of_le (Nat.le_of_lt_succ k.isLt))
  | mono _ _ ih | mono_peak _ _ ih | branch_pos _ _ ih | branch_neg _ _ ih => exact ih hx
  | seq _ _ ih₁ ih₂ | loop_iter _ _ _ ih₁ ih₂ | loopUntil_iter _ _ _ ih₁ ih₂ =>
    intro y hy
    obtain ⟨u, hu, huy⟩ := (PMF.mem_support_bind_iff ..).mp hy
    exact ih₂ u hu (ih₁ hx u hu) y huy
  | @loop_geometric _ cond _ I Q _ _ _ _ _ hp_pos _ _ _ hinv hp_exit _ hx_inv ih_body =>
    have hinv' : ∀ z, (I z ∧ z.Bounded w) → cond.Holds z.toData → ∀ y ∈ _,
        Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) (fun u => I u ∧ u.Bounded w)
          (fun u => Q u ∧ u.Bounded w) y := fun z ⟨hI, hbz⟩ hc y hy =>
      (hinv z hI hc y hy).elim (fun ⟨h1, h2⟩ => .inl ⟨h1, h2, ih_body z hI hc hbz y hy⟩)
        (fun ⟨h1, h2⟩ => .inr ⟨h1, h2, ih_body z hI hc hbz y hy⟩)
    have hx' : Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData)
        (fun u => I u ∧ u.Bounded w) (fun u => Q u ∧ u.Bounded w) _ :=
      hx_inv.elim (fun ⟨h1, h2⟩ => .inl ⟨h1, h2, hx⟩) (fun ⟨h1, h2⟩ => .inr ⟨h1, h2, hx⟩)
    exact fun y hy => (Probability.PMF.mem_support_loopExit hp_pos hinv'
      (fun z h => hp_exit z h.1) hx' hy).1.2.2

private noncomputable def pmfAttach {α : Type*} (μ : PMF α) : PMF μ.support :=
  ⟨fun y => μ y.val,
    (hasSum_subtype_iff_of_support_subset (f := μ) (s := μ.support) fun _ hx => hx).mpr μ.property⟩

private theorem pmfAttach_map_val {α : Type*} (μ : PMF α) : (pmfAttach μ).map Subtype.val = μ := by
  classical
  ext a
  rw [PMF.map_apply]
  by_cases ha : a ∈ μ.support
  · rw [tsum_eq_single ⟨a, ha⟩ fun b hb => ite_eq_right fun h => hb (Subtype.ext h.symm)]
    rw [ite_eq_left rfl]
    rfl
  · rw [tsum_eq_zero_iff.mpr fun b => ite_eq_right fun h => ha (by rw [h]; exact b.property),
      (PMF.apply_eq_zero_iff μ a).mpr ha]

/-- Restrict `ExecRCodeDist.lift_bind` to an embedding injective on `μ₁.support`. -/
theorem execRCodeDist_lift_bind_on {B : Basis} {α β : Type} {r' w L : ℕ}
    {e : α → RData r'} {e₂ : β → RData r'} {c : RCode B r'} {μ₁ : PMF α}
    {μ₂ : α → PMF β} {T₂ : α → ℝ≥0∞} (he : Set.InjOn e μ₁.support)
    (hstep : ∀ y ∈ μ₁.support, ExecRCodeDist w c (e y) ((μ₂ y).map e₂) (T₂ y) L) :
    ∃ (μ₂' : RData r' → PMF (RData r')) (T₂' : RData r' → ℝ≥0∞),
      (∀ z ∈ (μ₁.map e).support, ExecRCodeDist w c z (μ₂' z) (T₂' z) L) ∧
      (μ₁.map e).bind μ₂' = (μ₁.bind μ₂).map e₂ ∧
      (∑' z, (μ₁.map e) z * T₂' z) = ∑' y, μ₁ y * T₂ y := by
  have heSub : Function.Injective (fun y : μ₁.support => e y.val) :=
    fun a b hab => Subtype.ext (he a.property b.property hab)
  obtain ⟨μ₂', T₂', hs, hb, ht⟩ := ExecRCodeDist.lift_bind (μ₁ := pmfAttach μ₁)
    (μ₂ := fun y : μ₁.support => μ₂ y.val) (T₂ := fun y : μ₁.support => T₂ y.val)
    heSub e₂ fun y _ => hstep y.val y.property
  have hmap : (pmfAttach μ₁).map (fun y : μ₁.support => e y.val) = μ₁.map e :=
    (PMF.map_comp ..).symm.trans (congrArg (PMF.map e) (pmfAttach_map_val μ₁))
  have hbind : (pmfAttach μ₁).bind (fun y : μ₁.support => μ₂ y.val) = μ₁.bind μ₂ :=
    (PMF.bind_map ..).symm.trans (congrArg (fun ν => ν.bind μ₂) (pmfAttach_map_val μ₁))
  have htsum : (∑' y : μ₁.support, (pmfAttach μ₁) y * T₂ y.val) = ∑' y, μ₁ y * T₂ y :=
    tsum_subtype_eq_of_support_subset (f := fun y => μ₁ y * T₂ y) (s := μ₁.support) fun y hy =>
      by_contra fun h0 => hy (by simp [(PMF.apply_eq_zero_iff μ₁ y).mpr h0])
  exact ⟨μ₂', T₂', hmap ▸ hs, hmap ▸ hbind ▸ hb, hmap ▸ htsum ▸ ht⟩

/-- Lift `ExecRCodeDist.loop_geometric` along an embedding `e` injective on `Inv`. -/
theorem execRCodeDist_loop_geometric_on {B : Basis} {r r' w L_p : ℕ}
    {c₁ : Cond r} {c₂ : Cond r'} {body' : RCode B r'}
    (e : RData r → RData r') (Inv I Q : RData r → Prop) (he : Set.InjOn e {z | Inv z})
    (hc : ∀ z, Inv z → (c₂.Holds (e z).toData ↔ c₁.Holds z.toData))
    {μ₁ : RData r → PMF (RData r)} {T_body' : RData r → ℝ≥0∞} {B_body' p_exit : ℝ≥0∞}
    {x : RData r} (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (hbody : ∀ z, I z → c₁.Holds z.toData → Inv z →
      ExecRCodeDist w body' (e z) ((μ₁ z).map e) (T_body' z) L_p)
    (hB : ∀ z, I z → c₁.Holds z.toData → Inv z → T_body' z ≤ B_body')
    (hinv : ∀ z, I z → c₁.Holds z.toData →
      ∀ y ∈ (μ₁ z).support, Probability.PMF.LoopStateInv (fun u => c₁.Holds u.toData) I Q y)
    (hInv : ∀ z, I z → c₁.Holds z.toData → Inv z → ∀ y ∈ (μ₁ z).support, Inv y)
    (hp : ∀ z, I z → c₁.Holds z.toData →
      p_exit ≤ (μ₁ z).toOuterMeasure {y : RData r | ¬c₁.Holds y.toData})
    (hfr : ∀ z, ¬c₁.Holds z.toData → Q z → Inv z → (e z).frontier ≤ L_p)
    (hx : Probability.PMF.LoopStateInv (fun u => c₁.Holds u.toData) I Q x) (hix : Inv x) :
    ExecRCodeDist w (.loop c₂ body') (e x)
      ((Probability.PMF.loopExit (fun u => c₁.Holds u.toData) μ₁ x).map e)
      ((B_body' + 2) / p_exit + 2) L_p := by
  classical
  let g₁ (u : RData r) := c₁.Holds u.toData
  let g₂ (u : RData r') := c₂.Holds u.toData
  let I₁ (z : RData r) := I z ∧ Inv z
  let Q₁ (z : RData r) := Q z ∧ Inv z
  let S := {z : RData r // Probability.PMF.LoopStateInv g₁ I₁ Q₁ z}
  have hSinv (u : S) : Inv u.val := u.property.elim (fun h => h.2.2) fun h => h.2.2
  have hinv₁ {z} (hI : I₁ z) (hcz : g₁ z) {y} (hy : y ∈ (μ₁ z).support) :
      Probability.PMF.LoopStateInv g₁ I₁ Q₁ y :=
    (hinv z hI.1 hcz y hy).elim (fun ⟨h1, h2⟩ => .inl ⟨h1, h2, hInv z hI.1 hcz hI.2 y hy⟩)
      (fun ⟨h1, h2⟩ => .inr ⟨h1, h2, hInv z hI.1 hcz hI.2 y hy⟩)
  let eS (u : S) : RData r' := e u.val
  have heS : Function.Injective eS := fun a b h => Subtype.ext (he (hSinv a) (hSinv b) h)
  let μS (u : S) : PMF S :=
    if h : g₁ u.val then
      (pmfAttach (μ₁ u.val)).map fun y =>
        ⟨y.val, hinv₁ (u.property.resolve_right fun hq => hq.1 h).2 h y.property⟩
    else PMF.pure u
  let μ' := Function.extend eS (fun u => (μ₁ u.val).map e) PMF.pure
  let T' := Function.extend eS (fun u => T_body' u.val) fun _ => 0
  let I' (z' : RData r') := ∃ z, z' = e z ∧ I₁ z
  let Q' (z' : RData r') := ∃ z, z' = e z ∧ Q₁ z
  let hxS : S := ⟨x, hx.elim (fun ⟨h1, h2⟩ => .inl ⟨h1, h2, hix⟩)
    fun ⟨h1, h2⟩ => .inr ⟨h1, h2, hix⟩⟩
  have hmap₁ : Probability.PMF.loopExit g₁ μ₁ hxS.val =
      (Probability.PMF.loopExit (fun u : S => g₁ u.val) μS hxS).map Subtype.val :=
    Probability.PMF.loopExit_map (g := Subtype.val) (fun _ => Iff.rfl) (fun u hu => by
      dsimp only [μS]
      rw [dite_eq_left hu, PMF.map_comp]
      exact (pmfAttach_map_val (μ₁ u.val)).symm) hxS
  have hmap₂ : Probability.PMF.loopExit g₂ μ' (eS hxS) =
      (Probability.PMF.loopExit (fun u : S => g₁ u.val) μS hxS).map eS :=
    Probability.PMF.loopExit_map (g := eS) (fun u => hc u.val (hSinv u)) (fun u hu => by
      dsimp only [μ', μS]
      rw [dite_eq_left hu, heS.extend_apply, PMF.map_comp]
      change (μ₁ u.val).map e = (pmfAttach (μ₁ u.val)).map (e ∘ Subtype.val)
      rw [← PMF.map_comp, pmfAttach_map_val]) hxS
  have heq : Probability.PMF.loopExit g₂ μ' (e x) = (Probability.PMF.loopExit g₁ μ₁ x).map e := by
    change Probability.PMF.loopExit g₂ μ' (eS hxS) = (Probability.PMF.loopExit g₁ μ₁ hxS.val).map e
    rw [hmap₂, hmap₁, PMF.map_comp]
    rfl
  rw [← heq]
  exact ExecRCodeDist.loop_geometric (μ_body := μ') (T_body := T') I' Q' hp_pos hp_top
    (fun _ ⟨z, hz, hI₁⟩ hcz => by
      subst hz
      have hg : g₁ z := (hc z hI₁.2).mp hcz
      let u : S := ⟨z, .inl ⟨hg, hI₁⟩⟩
      rw [show μ' (e z) = (μ₁ z).map e from heS.extend_apply _ _ u,
        show T' (e z) = T_body' z from heS.extend_apply _ _ u]
      exact hbody z hI₁.1 hg hI₁.2)
    (fun _ ⟨z, hz, hI₁⟩ hcz => by
      subst hz
      have hg : g₁ z := (hc z hI₁.2).mp hcz
      let u : S := ⟨z, .inl ⟨hg, hI₁⟩⟩
      rw [show T' (e z) = T_body' z from heS.extend_apply _ _ u]
      exact hB z hI₁.1 hg hI₁.2)
    (fun _ ⟨z, hz, hI₁⟩ hcz y' hy' => by
      subst hz
      have hg : g₁ z := (hc z hI₁.2).mp hcz
      let u : S := ⟨z, .inl ⟨hg, hI₁⟩⟩
      rw [show μ' (e z) = (μ₁ z).map e from heS.extend_apply _ _ u] at hy'
      supp_cases hy' with ⟨y, hy, rfl⟩
      exact (hinv₁ hI₁ hg hy).elim (fun ⟨h1, h2⟩ => .inl ⟨(hc y h2.2).mpr h1, y, rfl, h2⟩)
        fun ⟨h1, h2⟩ => .inr ⟨mt (hc y h2.2).mp h1, y, rfl, h2⟩)
    (fun _ ⟨z, hz, hI₁⟩ hcz => by
      subst hz
      have hg : g₁ z := (hc z hI₁.2).mp hcz
      let u : S := ⟨z, .inl ⟨hg, hI₁⟩⟩
      rw [show μ' (e z) = (μ₁ z).map e from heS.extend_apply _ _ u,
        PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
      refine (hp z hI₁.1 hg).trans_eq (by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_congr fun y => ?_
        by_cases hy : y ∈ (μ₁ z).support
        · simp [Set.indicator, hc y (hInv z hI₁.1 hg hI₁.2 y hy)]
        · simp [Set.indicator, (PMF.apply_eq_zero_iff (μ₁ z) y).mpr hy]))
    (fun _ hcz ⟨z, hz, hQ₁⟩ => by
      subst hz
      exact hfr z (mt (hc z hQ₁.2).mpr hcz) hQ₁.1 hQ₁.2)
    (hxS.property.elim (fun ⟨h1, h2⟩ => .inl ⟨(hc x hix).mpr h1, x, rfl, h2⟩)
      fun ⟨h1, h2⟩ => .inr ⟨mt (hc x hix).mp h1, x, rfl, h2⟩)

private theorem rMultiEncode_rel {r cap base w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ cap * w₂)
    (hbase : Fits w₂ base) (hw₁ : Fits w₂ w₁) {bgMem : ℕ → ℕ} (hbg : ∀ a < base, Fits w₂ (bgMem a))
    {src : RData r} (hsrc : src.Bounded w₁)
    (hfr : Fits w₂ (base + packedWords src.frontier w₁ w₂)) :
    RMultiRel r (3 * cap) base w₁ w₂ src (rMultiEncode r (3 * cap) base w₁ w₂ bgMem src) :=
  rBidirEncode_comap_multi r cap base w₁ w₂ bgMem src ▸
    (rBidirEncode_spec hw₂ hC hbase hw₁ hbg hsrc hfr).2.1

private theorem rMultiEncode_workZero (r d base w₁ w₂ cVal oVal : ℕ) (bgMem : ℕ → ℕ)
    (src : RData r) : RMultiWorkZero r d (rMultiEncodeWith r d base w₁ w₂ bgMem cVal oVal src) := by
  intro k
  dsimp [rMultiEncodeWith, multiScratch]
  have hk := k.isLt
  dsimp only [multiScratchCount] at hk
  simp [show ¬r * d + 4 + k.val < r * d by omega, show r * d + 4 + k.val ≠ r * d by omega,
    show r * d + 4 + k.val ≠ r * d + 1 by omega, show r * d + 4 + k.val ≠ r * d + 2 by omega,
    show r * d + 4 + k.val ≠ r * d + 3 by omega, Nat.ne_of_lt k.isLt]

private theorem rMultiEncode_scratchZero (r d base w₁ w₂ : ℕ) (bgMem : ℕ → ℕ) (src : RData r) :
    RMultiScratchZero r d (rMultiEncode r d base w₁ w₂ bgMem src) :=
  ⟨by simp [rMultiEncodeWith, multiCondReg], by simp [rMultiEncodeWith, multiOneReg],
    rMultiEncode_workZero r d base w₁ w₂ 0 0 bgMem src⟩

private theorem rMultiEncodeSynced_rel {r cap base w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ cap * w₂)
    (hbase : Fits w₂ base) (hw₁ : Fits w₂ w₁) {bgMem : ℕ → ℕ} (hbg : ∀ a < base, Fits w₂ (bgMem a))
    (cond : Cond r) {src : RData r} (hsrc : src.Bounded w₁)
    (hfr : Fits w₂ (base + packedWords src.frontier w₁ w₂)) :
    let e := rMultiEncodeSynced r (3 * cap) base w₁ w₂ bgMem cond src
    RMultiRel r (3 * cap) base w₁ w₂ src e ∧
      e.regs (Fin.castAdd 1 (multiOneReg r (3 * cap))) = 1 ∧
      e.regs (Fin.castAdd 1 (multiCondReg r (3 * cap))) = (if cond.Holds src.toData then 1 else 0) ∧
      RMultiWorkZero r (3 * cap) e := by
  have hr := rMultiEncode_rel hw₂ hC hbase hw₁ hbg hsrc hfr
  have h1 : Fits w₂ 1 := fits_one (by omega)
  have hbd : (rMultiEncodeSynced r (3 * cap) base w₁ w₂ bgMem cond src).Bounded w₂ :=
    ⟨⟨fun j => by
        have hj := hr.tgt_bounded.regs_fits j
        dsimp [rMultiEncode, rMultiEncodeSynced, rMultiEncodeWith] at hj ⊢
        split_ifs at hj ⊢
        all_goals first | exact hj | exact h1,
      hr.tgt_bounded.mem_fits⟩, hfr, fun a ha => hr.tgt_bounded.zero_above ha⟩
  refine ⟨⟨hsrc, hbd, multiRel_frame_ge hr.data_rel (hbd.1.comap _) (fun j hj => by
      dsimp [Data.comap, rMultiEncodeSynced, rMultiEncode, rMultiEncodeWith]
      split_ifs <;> first | rfl | omega) rfl, rfl, by
        simp [rMultiEncodeSynced, rMultiEncodeWith, rMultiSizeReg, multiRegs, multiScratchCount,
          show ¬r * (3 * cap) + 4 + (7 * (3 * cap) + 14) < r * (3 * cap) by omega,
          show r * (3 * cap) + 4 + (7 * (3 * cap) + 14) ≠ r * (3 * cap) by omega,
          show r * (3 * cap) + 4 + (7 * (3 * cap) + 14) ≠ r * (3 * cap) + 1 by omega,
          show r * (3 * cap) + 4 + (7 * (3 * cap) + 14) ≠ r * (3 * cap) + 2 by omega,
          show r * (3 * cap) + 4 + (7 * (3 * cap) + 14) ≠ r * (3 * cap) + 3 by omega]⟩,
    by simp [rMultiEncodeSynced, rMultiEncodeWith, multiOneReg],
    by simp [rMultiEncodeSynced, rMultiEncodeWith, multiCondReg],
    rMultiEncode_workZero r (3 * cap) base w₁ w₂ _ 1 bgMem src⟩

private theorem rMulti_flag_synced (r d base w₁ w₂ : ℕ) (bgMem : ℕ → ℕ) (cond : Cond r)
    (src : RData r) :
    (rMultiFlag r d).Holds (rMultiEncodeSynced r d base w₁ w₂ bgMem cond src).toData ↔
      cond.Holds src.toData := by
  simp only [Cond.Holds, RData.toData_regs, rMultiEncodeSynced, rMultiEncodeWith,
    multiCondReg, multiOneReg, Fin.val_castAdd]
  split_ifs <;> first | omega | simp_all

private theorem rMulti_clearFlags_dist {r cap base w₁ w₂ Lp : ℕ} (hw₂ : 2 ≤ w₂)
    (hC : w₁ ≤ cap * w₂) (hbase : Fits w₂ base) (hw₁ : Fits w₂ w₁) {bgMem : ℕ → ℕ}
    (hbg : ∀ a < base, Fits w₂ (bgMem a)) (cond : Cond r) {src : RData r} (hsrc : src.Bounded w₁)
    (hLp : base + packedWords src.frontier w₁ w₂ ≤ Lp) (hfit : Fits w₂ Lp) :
    ExecRCodeDist w₂ (clearRMultiFlags r (3 * cap))
      (rMultiEncodeSynced r (3 * cap) base w₁ w₂ bgMem cond src)
      (PMF.pure (rMultiEncode r (3 * cap) base w₁ w₂ bgMem src)) 2 Lp := by
  have hsy := rMultiEncodeSynced_rel hw₂ hC hbase hw₁ hbg cond hsrc (hfit.of_le hLp)
  obtain ⟨y, hy, hry, hym, _, _, hys⟩ := clearRMultiFlags_exec hLp hsy.1
  have hpre : ∀ a < base, y.mem a = bgMem a := fun a ha => by
    rw [congrFun hym a]
    exact (packedRMem_spec (by omega) hsrc hbg).2.2.1 a ha
  have heq := rMultiRel_eq_encodeWith hw₂ hry (hys hsy.2.2.2).2.2 (hys hsy.2.2.2).1
    (hys hsy.2.2.2).2.1 hpre
  exact .of_demonicExec (hy.mono le_rfl fun _ hz => hz.trans heq)

private theorem rMulti_condClean_dist {r cap base S_out w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    (hC : w₁ ≤ cap * w₂) (hbase : Fits w₂ base) (hw₁ : Fits w₂ w₁) {bgMem : ℕ → ℕ}
    (hbg : ∀ a < base, Fits w₂ (bgMem a)) (cond : Cond r) {src : RData r} (hsrc : src.Bounded w₁)
    (hL : src.frontier ≤ S_out) (hfitO : Fits w₂ (base + packedWords S_out w₁ w₂)) :
    let d := 3 * cap
    ExecRCodeDist w₂ (rMultiCondClean r d cond) (rMultiEncode r d base w₁ w₂ bgMem src)
      (PMF.pure (rMultiEncodeSynced r d base w₁ w₂ bgMem cond src)) ((13 * d + 22 : ℕ) : ℝ≥0∞)
      (base + packedWords S_out w₁ w₂) := by
  have hfp : base + packedWords src.frontier w₁ w₂ ≤ base + packedWords S_out w₁ w₂ :=
    Nat.add_le_add_left (packedWords_mono hL le_rfl) base
  have hr := rMultiEncode_rel hw₂ hC hbase hw₁ hbg hsrc (hfitO.of_le hfp)
  exact .of_demonicExec ((rMultiCondClean_exec hw₂ cond hL hr).mono le_rfl
    fun v ⟨hrv, hmv, hv1, hvc, hvw⟩ => rMultiRel_eq_encodeWith hw₂ hrv hvw hvc hv1 fun a ha => by
      rw [congrFun hmv a]
      exact (packedRMem_spec (by omega) hsrc hbg).2.2.1 a ha)

private theorem rMultiRand_execRCodeDist {r C a base S_out w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    (hC : w₁ ≤ C * w₂) (hbase : Fits w₂ base) (hw₁ : Fits w₂ w₁) {bgMem : ℕ → ℕ}
    (hbg : ∀ a < base, Fits w₂ (bgMem a)) (d s : Fin r) {src : RData r} (hsrc : src.Bounded w₁)
    (hL : src.frontier ≤ S_out) (hfitS : Fits w₁ (src.regs s))
    (hfitO : Fits w₂ (base + packedWords S_out w₁ w₂)) :
    let D := 3 * oversampleCap C a
    let enc := rMultiEncode r D base w₁ w₂ bgMem
    ExecRCodeDist w₂ (rMultiRand C a d s) (enc src)
      (((ProbComp.unifFin (src.regs s)).eval.map fun k => src.set d k.val).map enc)
      ((multiRandExpectedSteps C a + (7 * D + 16) : ℕ) : ℝ≥0∞)
      (base + packedWords S_out w₁ w₂) := by
  let D := 3 * oversampleCap C a
  let enc := rMultiEncode r D base w₁ w₂ bgMem
  have hfp : (enc src).frontier ≤ base + packedWords S_out w₁ w₂ :=
    Nat.add_le_add_left (packedWords_mono hL le_rfl) base
  have hr := rMultiEncode_rel hw₂ (cap_mul_le (a := a) hC) hbase hw₁ hbg hsrc (hfitO.of_le hfp)
  obtain ⟨μ, hμ, hsup, hlaw⟩ := multiRandCode_execRCodeDist (C := C) (a := a) hw₂ hC d s hfp
    (src := src.toData) (x := (enc src).comap (Fin.castAdd 1)) hr.data_rel
  have hlift : ExecRCodeDist w₂ ((RCode.ofCode (multiRandCode C a d s)).rename (Fin.castAdd 1))
      (enc src) (μ.map fun u => u.extend (Fin.castAdd 1) (enc src))
      (multiRandExpectedSteps C a) (base + packedWords S_out w₁ w₂) :=
    ExecRCodeDist.rename (Fin.castAdd_injective _ _) hμ
  let dec (v : RData (rMultiRegs r D)) : RData r :=
    let dm :=
      decodeMultiData r D base src.frontier w₁ w₂ (fun _ => 0) (v.toData.comap (Fin.castAdd 1))
    ⟨dm.regs, dm.mem, src.frontier⟩
  have hclr (v : RData (rMultiRegs r D))
      (hv : v ∈ (μ.map fun u => u.extend (Fin.castAdd 1) (enc src)).support) :
      ExecRCodeDist w₂ (clearRMultiAll r D) v (PMF.pure (enc (dec v))) ((7 * D + 16 : ℕ) : ℝ≥0∞)
        (base + packedWords S_out w₁ w₂) := by
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
    obtain ⟨hufr, hum, k, hkm⟩ := hsup u hu
    have hsbk : (src.set d k.val).Bounded w₁ :=
      hsrc.set (hfitS.of_le (Nat.le_of_lt_succ k.isLt))
    have hvb : (u.extend (Fin.castAdd 1) (enc src)).Bounded w₂ :=
      ⟨⟨fun j => by
          by_cases hj : ∃ k, Fin.castAdd 1 k = j
          · obtain ⟨k, rfl⟩ := hj
            change Fits w₂ ((u.extend (Fin.castAdd 1) (enc src)).regs _)
            rw [RData.extend_regs_apply (Fin.castAdd_injective _ _)]
            exact hkm.tgt_bounded.1 k
          · change Fits w₂ ((u.extend (Fin.castAdd 1) (enc src)).regs j)
            rw [RData.extend_regs_of_forall_ne _ _ _ fun k hk => hj ⟨k, hk⟩]
            exact hr.tgt_bounded.regs_fits j,
        fun a => by change Fits w₂ (u.mem a); rw [congrFun hum a]; exact hr.tgt_bounded.mem_fits a⟩,
        hufr.symm ▸ hr.tgt_bounded.frontier_fits,
        fun a ha => (congrFun hum a).trans (hr.tgt_bounded.zero_above (hufr ▸ ha))⟩
    have hrv : RMultiRel r D base w₁ w₂ (src.set d k.val) (u.extend (Fin.castAdd 1) (enc src)) :=
      ⟨hsbk, hvb, by rwa [RData.toData_extend, Data.comap_extend (Fin.castAdd_injective _ _)], hufr,
        by
          rw [RData.extend_regs_of_forall_ne _ _ _ fun j hj => by
            have hv := congrArg Fin.val hj; dsimp [rMultiSizeReg] at hv; omega]
          exact hr.size_eq⟩
    have hdec : dec (u.extend (Fin.castAdd 1) (enc src)) = src.set d k.val := by
      have hdm := decodeMulti_eq (tailMem := fun _ => 0) hkm fun a ha => hsrc.zero_above ha
      exact RData.ext
        (by simpa [dec, Data.comap_extend (Fin.castAdd_injective _ _)] using congrArg Data.regs hdm)
        (by simpa [dec, Data.comap_extend (Fin.castAdd_injective _ _)] using congrArg Data.mem hdm)
        rfl
    obtain ⟨y, hy, hry, hsy, hym⟩ := clearRMultiAll_exec (hufr.trans_le hfp) hrv
    have heq := rMultiRel_eq_encodeWith (bgMem := bgMem) hw₂ hry hsy.2.2 hsy.1 hsy.2.1
      fun a ha => by
        rw [congrFun hym a, RData.extend_mem, congrFun hum a]
        exact (packedRMem_spec (by omega) hsrc hbg).2.2.1 a ha
    exact .of_demonicExec (hy.mono le_rfl fun _ hz => hz.trans (hdec.symm ▸ heq))
  refine (hlift.seq hclr).congr_dist ?_ (le_of_eq (by
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    exact_mod_cast (by dsimp [multiRandExpectedSteps, D])))
  rw [PMF.bind_map]
  change PMF.map (enc ∘ fun u => dec (u.extend (Fin.castAdd 1) (enc src))) μ = _
  rw [← PMF.map_comp]
  have hlaw' : (μ.map fun u => dec (u.extend (Fin.castAdd 1) (enc src))) =
      (ProbComp.unifFin (src.regs s)).eval.map fun k => src.set d k.val := by
    have h1 : (fun u : RData (multiRegs r D) => dec (u.extend (Fin.castAdd 1) (enc src))) =
        (fun dm : Data r => RData.mk dm.regs dm.mem src.frontier) ∘
          fun u => decodeMultiData r D base src.frontier w₁ w₂ src.toData.mem u.toData := by
      funext u
      simp only [dec, Function.comp_def, RData.toData_extend,
        Data.comap_extend (Fin.castAdd_injective _ _), decodeMultiData]
      exact RData.ext rfl (funext fun a => by
        dsimp only
        split_ifs with ha
        · exact rfl
        · exact (hsrc.zero_above (by omega)).symm) rfl
    rw [h1, ← PMF.map_comp, hlaw, PMF.map_comp]
    rfl
  exact congrArg (PMF.map enc) hlaw'

/-- Compiled multi-limb inner loop (without leading `rMultiCondClean` or trailing
`clearRMultiFlags`). -/
@[expose] def rMultiLoopCode {isExact : Bool} {r : ℕ} (C a : ℕ) (isUntil : Bool) (cond : Cond r)
    (body : RCode (wordBasis isExact) r) : RCode .exact (rMultiRegs r (3 * oversampleCap C a)) :=
  let D := 3 * oversampleCap C a
  let step := RCode.seq (clearRMultiFlags r D)
    (.seq (compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body)
      (rMultiCondClean r D cond))
  if isUntil then .loopUntil (rMultiFlag r D) step else .loop (rMultiFlag r D) step

private theorem rMulti_of_demonic {isExact : Bool} {C a r base S_out w₁ w₂ maxBits k : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hbase : Fits w₂ base) (hw₁ : Fits w₂ w₁)
    {bgMem : ℕ → ℕ} (hbg : ∀ j < base, Fits w₂ (bgMem j)) {c : RCode (wordBasis isExact) r}
    (hbits : rMaxConstBits c ≤ maxBits) {src y : RData r} (hsrc : src.Bounded w₁)
    (hfitO : Fits w₂ (base + packedWords S_out w₁ w₂))
    (hd : RDemonicExec w₁ S_out c src k (· = y)) :
    let D := 3 * oversampleCap C a
    let Lp := base + packedWords S_out w₁ w₂
    let F := rRandMultiStepFactor C a maxBits
    ExecRCodeDist w₂ (compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) c)
      (rMultiEncode r D base w₁ w₂ bgMem src) (PMF.pure (rMultiEncode r D base w₁ w₂ bgMem y))
      ((F : ℝ≥0∞) * k) Lp ∧
    ∀ isU cond body, c = (if isU then .loopUntil cond body else .loop cond body) →
      ExecRCodeDist w₂ (rMultiLoopCode C a isU cond body)
        (rMultiEncodeSynced r D base w₁ w₂ bgMem cond src)
        (PMF.pure (rMultiEncodeSynced r D base w₁ w₂ bgMem cond y))
        ((F : ℝ≥0∞) * k - (13 * D + 24 : ℕ)) Lp := by
  let cap := oversampleCap C a
  let D := 3 * cap
  set F := rRandMultiStepFactor C a maxBits
  have hKF : rMultiStepFactor cap (rMaxConstBits c) ≤ F := by
    have : multiStepFactor cap (rMaxConstBits c) ≤ multiStepFactor cap maxBits := by
      dsimp only [multiStepFactor]
      nlinarith
    dsimp only [F, rRandMultiStepFactor, rMultiStepFactor, randMultiStepFactor, cap] at this ⊢
    omega
  have hfp : base + packedWords src.frontier w₁ w₂ ≤ base + packedWords S_out w₁ w₂ :=
    Nat.add_le_add_left (packedWords_mono hd.frontier_le le_rfl) base
  have hpre := (packedRMem_spec (by omega) hsrc hbg).2.2.1
  refine ⟨(ExecRCodeDist.of_demonicExec ((compileRCodeMultiWithRand_exec (rMultiRand C a) hw₂
      (cap_mul_le hC) hfitO
      (rMultiEncode_rel hw₂ (cap_mul_le hC) hbase hw₁ hbg hsrc (hfitO.of_le hfp)) hd).mono
      (Nat.mul_le_mul_right k hKF) fun z ⟨_, rfl, hrz, hsz, hzm⟩ =>
        let hs := hsz (rMultiEncode_scratchZero ..)
        rMultiRel_eq_encodeWith hw₂ hrz hs.2.2 hs.1 hs.2.1 fun j hj =>
          (hzm j hj).trans (hpre j hj))).mono (by rw [Nat.cast_mul]),
    fun isU cond body heq => ?_⟩
  subst heq
  have hsy := rMultiEncodeSynced_rel hw₂ (cap_mul_le (a := a) hC) hbase hw₁ hbg cond hsrc
    (hfitO.of_le hfp)
  obtain ⟨m, hm, hd'⟩ := compileRCodeMultiWithRand_exec_loop (rMultiRand C a) hw₂ (cap_mul_le hC)
    hfitO isU cond body hsy.1 hsy.2.1 hsy.2.2.1 hsy.2.2.2 hd
  have hKFb : rMultiStepFactor cap (rMaxConstBits body) ≤ F := by cases isU <;> exact hKF
  have hm' : (m : ℝ≥0∞) ≤ (F : ℝ≥0∞) * (k : ℝ≥0∞) - (13 * D + 24 : ℕ) :=
    ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top _)
      (by exact_mod_cast hm.trans (Nat.mul_le_mul_right k hKFb))
  exact (ExecRCodeDist.of_demonicExec (hd'.mono le_rfl fun z ⟨_, rfl, hrz, hz1, hzc, hzw, hzm⟩ =>
    rMultiRel_eq_encodeWith hw₂ hrz hzw hzc hz1 fun j hj => (hzm j hj).trans (hpre j hj))).mono hm'

private theorem rMulti_loopPre {isExact : Bool} {C a r base S_out w₁ w₂ maxBits : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hbase : Fits w₂ base) (hw₁ : Fits w₂ w₁)
    {bgMem : ℕ → ℕ} (hbg : ∀ j < base, Fits w₂ (bgMem j)) (isU : Bool) (cond : Cond r)
    (body : RCode (wordBasis isExact) r) {src : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞}
    (hsrc : src.Bounded w₁) (hL : src.frontier ≤ S_out)
    (hge : (13 * (3 * oversampleCap C a) + 24 : ℕ) ≤
      (rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T)
    (hpost : ∀ y ∈ μ.support, y.Bounded w₁ ∧ y.frontier ≤ S_out)
    (hfitO : Fits w₂ (base + packedWords S_out w₁ w₂))
    (hin : ExecRCodeDist w₂ (rMultiLoopCode C a isU cond body)
      (rMultiEncodeSynced r (3 * oversampleCap C a) base w₁ w₂ bgMem cond src)
      (μ.map (rMultiEncodeSynced r (3 * oversampleCap C a) base w₁ w₂ bgMem cond))
      ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T - (13 * (3 * oversampleCap C a) + 24 : ℕ))
      (base + packedWords S_out w₁ w₂)) :
    let D := 3 * oversampleCap C a
    let enc := rMultiEncode r D base w₁ w₂ bgMem
    ExecRCodeDist w₂
      (compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
        (if isU then .loopUntil cond body else .loop cond body))
      (enc src) (μ.map enc) ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T)
      (base + packedWords S_out w₁ w₂) := by
  let cap := oversampleCap C a
  let D := 3 * cap
  set sC : ℕ := 13 * D + 24
  have hcode : compileRCodeMultiWithRand isExact cap (rMultiRand C a)
      (if isU then .loopUntil cond body else .loop cond body) =
      .seq (rMultiCondClean r D cond)
        (.seq (rMultiLoopCode C a isU cond body) (clearRMultiFlags r D)) := by
    cases isU <;> simp [rMultiLoopCode, D, cap]
  rw [hcode]
  obtain ⟨μ₂', T₂', hs, hb, ht⟩ := execRCodeDist_lift_bind_on
    (rMultiEncodeWith_injOn r D base w₁ w₂ hw₂ (width_le_three_mul_half hw₂ (cap_mul_le hC))
      bgMem hbg _ _ |>.mono fun y hy => (hpost y hy).1)
    (e₂ := rMultiEncode r D base w₁ w₂ bgMem) (μ₂ := PMF.pure) (T₂ := fun _ => 2)
    fun y hy => by
      simpa only [PMF.map, PMF.pure_bind, Function.comp_apply] using
        rMulti_clearFlags_dist hw₂ (cap_mul_le (a := a) hC)
        hbase hw₁ hbg cond (hpost y hy).1
        (Nat.add_le_add_left (packedWords_mono (hpost y hy).2 le_rfl) base) hfitO
  have htail := (hin.seq hs).congr_dist (by rw [hb, PMF.bind_pure]) (by
    rw [ht, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul])
  refine ((rMulti_condClean_dist hw₂ (cap_mul_le (a := a) hC) hbase hw₁ hbg cond hsrc hL
    hfitO).seq_pure htail).mono ?_
  have hsum : ((13 * D + 22 : ℕ) : ℝ≥0∞) + 2 = (sC : ℕ) := by
    exact_mod_cast (by omega : 13 * D + 22 + 2 = sC)
  have hge' : (sC : ℝ≥0∞) ≤ (rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T := hge
  refine le_of_eq ?_
  calc ((13 * D + 22 : ℕ) : ℝ≥0∞) + ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T - sC + 2)
      = (rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T - sC + ((13 * D + 22 : ℕ) + 2) := by ac_rfl
    _ = (rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T := by rw [hsum, tsub_add_cancel_of_le hge']

private theorem rMulti_bodyCond {isExact : Bool} {C a r base S_out w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hbase : Fits w₂ base) (hw₁ : Fits w₂ w₁)
    {bgMem : ℕ → ℕ} (hbg : ∀ j < base, Fits w₂ (bgMem j)) (cond : Cond r)
    (body : RCode (wordBasis isExact) r) {src : RData r} {μ₁ : PMF (RData r)} {T₁ : ℝ≥0∞}
    (hsrc : src.Bounded w₁) (hL : src.frontier ≤ S_out)
    (hpost : ∀ y ∈ μ₁.support, y.Bounded w₁ ∧ y.frontier ≤ S_out)
    (hfitO : Fits w₂ (base + packedWords S_out w₁ w₂))
    (hb : ExecRCodeDist w₂
      (compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body)
      (rMultiEncode r (3 * oversampleCap C a) base w₁ w₂ bgMem src)
      (μ₁.map (rMultiEncode r (3 * oversampleCap C a) base w₁ w₂ bgMem)) T₁
      (base + packedWords S_out w₁ w₂)) :
    let D := 3 * oversampleCap C a
    let encS := rMultiEncodeSynced r D base w₁ w₂ bgMem cond
    ExecRCodeDist w₂ (.seq (clearRMultiFlags r D)
        (.seq (compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body)
          (rMultiCondClean r D cond)))
      (encS src) (μ₁.map encS) (T₁ + (13 * D + 24 : ℕ)) (base + packedWords S_out w₁ w₂) := by
  let cap := oversampleCap C a
  let D := 3 * cap
  obtain ⟨μ₂', T₂', hs, hbd, ht⟩ := execRCodeDist_lift_bind_on
    (rMultiEncodeWith_injOn r D base w₁ w₂ hw₂ (width_le_three_mul_half hw₂ (cap_mul_le hC))
      bgMem hbg _ _ |>.mono fun y hy => (hpost y hy).1)
    (e₂ := rMultiEncodeSynced r D base w₁ w₂ bgMem cond) (μ₂ := PMF.pure)
    (T₂ := fun _ => ((13 * D + 22 : ℕ) : ℝ≥0∞))
    fun y hy => by
      simpa only [PMF.map, PMF.pure_bind, Function.comp_apply] using
        rMulti_condClean_dist hw₂ (cap_mul_le (a := a) hC)
        hbase hw₁ hbg cond (hpost y hy).1 (hpost y hy).2 hfitO
  have hcf := rMulti_clearFlags_dist hw₂ (cap_mul_le (a := a) hC) hbase hw₁ hbg cond hsrc
    (Nat.add_le_add_left (packedWords_mono hL le_rfl) base) hfitO
  have hmid := (hb.seq hs).congr_dist (by rw [hbd, PMF.bind_pure]) (by
    rw [ht, ENNReal.tsum_mul_right, μ₁.tsum_coe, one_mul])
  refine (hcf.seq_pure hmid).mono ?_
  rw [show (2 : ℝ≥0∞) + (T₁ + (13 * D + 22 : ℕ)) = T₁ + (2 + (13 * D + 22 : ℕ)) by ac_rfl]
  exact add_le_add le_rfl (by exact_mod_cast (by omega : 2 + (13 * D + 22) ≤ 13 * D + 24))

private theorem rMulti_F_ge_sC (C a maxBits : ℕ) :
    (13 * (3 * oversampleCap C a) + 26 : ℕ) ≤ rRandMultiStepFactor C a maxBits := by
  dsimp only [rRandMultiStepFactor, randMultiStepFactor, multiStepFactor,
    Cslib.WordRAM.Multiword.Exact.divModSteps]
  omega

private theorem rMulti_loopIter {isExact : Bool} {C a r base S_out w₁ w₂ maxBits : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hbase : Fits w₂ base) (hw₁ : Fits w₂ w₁)
    {bgMem : ℕ → ℕ} (hbg : ∀ j < base, Fits w₂ (bgMem j)) (isU : Bool) (cond : Cond r)
    (body : RCode (wordBasis isExact) r) {src : RData r} {μ₁ : PMF (RData r)}
    {μ₂ : RData r → PMF (RData r)} {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞}
    (hsrc : src.Bounded w₁) (hL : src.frontier ≤ S_out)
    (hpb : ∀ y ∈ μ₁.support, y.Bounded w₁ ∧ y.frontier ≤ S_out)
    (hpost : ∀ z ∈ (μ₁.bind μ₂).support, z.Bounded w₁ ∧ z.frontier ≤ S_out)
    (hfitO : Fits w₂ (base + packedWords S_out w₁ w₂))
    (hc : if isU then ¬cond.Holds src.toData else cond.Holds src.toData)
    (hb' : ExecRCodeDist w₂
      (compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body)
      (rMultiEncode r (3 * oversampleCap C a) base w₁ w₂ bgMem src)
      (μ₁.map (rMultiEncode r (3 * oversampleCap C a) base w₁ w₂ bgMem))
      ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T₁) (base + packedWords S_out w₁ w₂))
    (hl' : ∀ y ∈ μ₁.support, ExecRCodeDist w₂ (rMultiLoopCode C a isU cond body)
      (rMultiEncodeSynced r (3 * oversampleCap C a) base w₁ w₂ bgMem cond y)
      ((μ₂ y).map (rMultiEncodeSynced r (3 * oversampleCap C a) base w₁ w₂ bgMem cond))
      ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T₂ y - (13 * (3 * oversampleCap C a) + 24 : ℕ))
      (base + packedWords S_out w₁ w₂)) :
    let D := 3 * oversampleCap C a
    let enc := rMultiEncode r D base w₁ w₂ bgMem
    let T := T₁ + 2 + ∑' y, μ₁ y * T₂ y
    ExecRCodeDist w₂ (compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
        (if isU then .loopUntil cond body else .loop cond body))
      (enc src) ((μ₁.bind μ₂).map enc) ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T)
      (base + packedWords S_out w₁ w₂) ∧
    ∀ isU' cond' body',
      (if isU then RCode.loopUntil cond body else RCode.loop cond body) =
        (if isU' then RCode.loopUntil cond' body' else RCode.loop cond' body') →
      ExecRCodeDist w₂ (rMultiLoopCode C a isU' cond' body')
        (rMultiEncodeSynced r D base w₁ w₂ bgMem cond' src)
        ((μ₁.bind μ₂).map (rMultiEncodeSynced r D base w₁ w₂ bgMem cond'))
        ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T - (13 * D + 24 : ℕ))
        (base + packedWords S_out w₁ w₂) := by
  let D := 3 * oversampleCap C a
  set F := rRandMultiStepFactor C a maxBits
  set sC : ℕ := 13 * D + 24
  have hFcond : (sC : ℝ≥0∞) + 2 ≤ F := by exact_mod_cast rMulti_F_ge_sC C a maxBits
  have hF2 : (sC : ℝ≥0∞) + 2 ≤ (F : ℝ≥0∞) * 2 :=
    hFcond.trans (le_mul_of_one_le_right zero_le one_le_two)
  have hcap' := width_le_three_mul_half hw₂ (cap_mul_le (a := a) hC)
  have hstep := rMulti_bodyCond hw₂ hC hbase hw₁ hbg cond body hsrc hL hpb hfitO hb'
  obtain ⟨μ₂', T₂', hs, hbd, ht⟩ := execRCodeDist_lift_bind_on
    ((rMultiEncodeWith_injOn r D base w₁ w₂ hw₂ hcap' bgMem hbg _ _).mono fun y hy => (hpb y hy).1)
    hl'
  have hraw : ExecRCodeDist w₂ (rMultiLoopCode C a isU cond body)
      (rMultiEncodeSynced r D base w₁ w₂ bgMem cond src)
      ((μ₁.map (rMultiEncodeSynced r D base w₁ w₂ bgMem cond)).bind μ₂')
      ((F : ℝ≥0∞) * T₁ + sC + 2 + ∑' z,
        (μ₁.map (rMultiEncodeSynced r D base w₁ w₂ bgMem cond)) z * T₂' z)
      (base + packedWords S_out w₁ w₂) := by
    cases isU
    · exact ExecRCodeDist.loop_iter ((rMulti_flag_synced ..).mpr hc) hstep hs
    · exact ExecRCodeDist.loopUntil_iter (mt (rMulti_flag_synced ..).mp hc) hstep hs
  have hin : ExecRCodeDist w₂ (rMultiLoopCode C a isU cond body)
      (rMultiEncodeSynced r D base w₁ w₂ bgMem cond src)
      ((μ₁.bind μ₂).map (rMultiEncodeSynced r D base w₁ w₂ bgMem cond))
      ((F : ℝ≥0∞) * (T₁ + 2 + ∑' y, μ₁ y * T₂ y) - sC) (base + packedWords S_out w₁ w₂) :=
    hraw.congr_dist hbd (ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top sC) (by
      rw [ht, mul_add, mul_add, ← ENNReal.tsum_mul_left]
      have hts : (∑' y, μ₁ y * ((F : ℝ≥0∞) * T₂ y - sC)) ≤ ∑' y, μ₁ y * (F * T₂ y) :=
        tsum_le_tsum fun y => mul_le_mul_right tsub_le_self _
      calc (F : ℝ≥0∞) * T₁ + sC + 2 + ∑' y, μ₁ y * (F * T₂ y - sC) + sC
          = F * T₁ + ((sC + 2) + sC) + ∑' y, μ₁ y * (F * T₂ y - sC) := by ac_rfl
        _ ≤ F * T₁ + (F + F) + ∑' y, (F : ℝ≥0∞) * (μ₁ y * T₂ y) :=
            add_le_add (add_le_add le_rfl (add_le_add hFcond (le_self_add.trans hFcond)))
              (hts.trans_eq (tsum_congr fun _ => mul_left_comm ..))
        _ = F * T₁ + F * 2 + ∑' y, F * (μ₁ y * T₂ y) := by rw [mul_two]))
  have hge : (sC : ℝ≥0∞) ≤ F * (T₁ + 2 + ∑' y, μ₁ y * T₂ y) :=
    (le_self_add.trans hF2).trans (mul_le_mul_right (le_add_right le_add_self) _)
  exact ⟨rMulti_loopPre hw₂ hC hbase hw₁ hbg isU cond body hsrc hL hge hpost hfitO hin,
    fun u _ _ heq => by cases isU <;> cases u <;> cases heq <;> exact hin⟩

private theorem rMulti_loopGeo {isExact : Bool} {C a r base L_pk S_out w₁ w₂ maxBits : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hbase : Fits w₂ base) (hw₁ : Fits w₂ w₁)
    {bgMem : ℕ → ℕ} (hbg : ∀ j < base, Fits w₂ (bgMem j)) (cond : Cond r)
    (body : RCode (wordBasis isExact) r) {I Q : RData r → Prop} {μ_body : RData r → PMF (RData r)}
    {T_body : RData r → ℝ≥0∞} {B_body p_exit : ℝ≥0∞} {x₁ : RData r}
    (hsrc : x₁.Bounded w₁) (hSo : L_pk ≤ S_out)
    (hfitO : Fits w₂ (base + packedWords S_out w₁ w₂))
    (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (hb : ∀ z, I z → cond.Holds z.toData → ExecRCodeDist w₁ body z (μ_body z) (T_body z) L_pk)
    (hB : ∀ z, I z → cond.Holds z.toData → T_body z ≤ B_body)
    (hinv : ∀ z, I z → cond.Holds z.toData →
      ∀ y ∈ (μ_body z).support, Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z.toData →
      p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y.toData})
    (hfr : ∀ z, ¬cond.Holds z.toData → Q z → z.frontier ≤ L_pk)
    (hx : Probability.PMF.LoopStateInv (fun u => cond.Holds u.toData) I Q x₁)
    (hb' : ∀ z, I z → cond.Holds z.toData → z.Bounded w₁ →
      ExecRCodeDist w₂ (compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body)
        (rMultiEncode r (3 * oversampleCap C a) base w₁ w₂ bgMem z)
        ((μ_body z).map (rMultiEncode r (3 * oversampleCap C a) base w₁ w₂ bgMem))
        ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T_body z) (base + packedWords S_out w₁ w₂)) :
    let D := 3 * oversampleCap C a
    let enc := rMultiEncode r D base w₁ w₂ bgMem
    let μ := Probability.PMF.loopExit (fun u => cond.Holds u.toData) μ_body x₁
    let T := (B_body + 2) / p_exit + 2
    ExecRCodeDist w₂ (compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
        (.loop cond body)) (enc x₁) (μ.map enc) ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T)
      (base + packedWords S_out w₁ w₂) ∧
    ∀ isU cond' body', RCode.loop cond body =
        (if isU then .loopUntil cond' body' else .loop cond' body') →
      ExecRCodeDist w₂ (rMultiLoopCode C a isU cond' body')
        (rMultiEncodeSynced r D base w₁ w₂ bgMem cond' x₁)
        (μ.map (rMultiEncodeSynced r D base w₁ w₂ bgMem cond'))
        ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T - (13 * D + 24 : ℕ))
        (base + packedWords S_out w₁ w₂) := by
  let D := 3 * oversampleCap C a
  set F := rRandMultiStepFactor C a maxBits
  set sC : ℕ := 13 * D + 24
  have hF2 : (sC : ℝ≥0∞) + 2 ≤ (F : ℝ≥0∞) * 2 :=
    (show (sC : ℝ≥0∞) + 2 ≤ F by exact_mod_cast rMulti_F_ge_sC C a maxBits).trans
      (le_mul_of_one_le_right zero_le one_le_two)
  have hcap' := width_le_three_mul_half hw₂ (cap_mul_le (a := a) hC)
  have hfr0 := hx.elim (fun ⟨hc, hI⟩ => (hb _ hI hc).frontier_le) fun ⟨hc, hQ⟩ => hfr _ hc hQ
  have hin : ExecRCodeDist w₂ (rMultiLoopCode C a false cond body)
      (rMultiEncodeSynced r D base w₁ w₂ bgMem cond x₁)
      ((Probability.PMF.loopExit (fun u => cond.Holds u.toData) μ_body x₁).map
        (rMultiEncodeSynced r D base w₁ w₂ bgMem cond))
      ((F : ℝ≥0∞) * ((B_body + 2) / p_exit + 2) - sC) (base + packedWords S_out w₁ w₂) := by
    refine (execRCodeDist_loop_geometric_on (rMultiEncodeSynced r D base w₁ w₂ bgMem cond)
      (fun z => z.Bounded w₁ ∧ z.frontier ≤ L_pk) I Q
      ((rMultiEncodeWith_injOn r D base w₁ w₂ hw₂ hcap' bgMem hbg _ _).mono fun _ h => h.1)
      (fun z _ => rMulti_flag_synced ..) hp_pos hp_top
      (fun z hI hc ⟨hbz, hfz⟩ => rMulti_bodyCond hw₂ hC hbase hw₁ hbg cond body hbz
        (hfz.trans hSo) (fun y hy => ⟨execRCodeDist_post_bounded hbz (hb z hI hc) y hy,
          ((hb z hI hc).post_frontier_le y hy).trans hSo⟩) hfitO (hb' z hI hc hbz))
      (fun z hI hc _ => add_le_add (mul_le_mul_right (hB z hI hc) _) le_rfl)
      hinv (fun z hI hc ⟨hbz, _⟩ y hy => ⟨execRCodeDist_post_bounded hbz (hb z hI hc) y hy,
        (hb z hI hc).post_frontier_le y hy⟩)
      hp_exit (fun _ _ _ ⟨_, hfz⟩ =>
        Nat.add_le_add_left (packedWords_mono (hfz.trans hSo) le_rfl) _)
      hx ⟨hsrc, hfr0⟩).mono ?_
    refine ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top sC) ?_
    rw [mul_add (F : ℝ≥0∞), ← mul_div_assoc (F : ℝ≥0∞), mul_add (F : ℝ≥0∞)]
    calc ((F : ℝ≥0∞) * B_body + sC + 2) / p_exit + 2 + sC
        = ((F : ℝ≥0∞) * B_body + (sC + 2)) / p_exit + (sC + 2) := by ac_rfl
      _ ≤ ((F : ℝ≥0∞) * B_body + F * 2) / p_exit + F * 2 :=
          add_le_add (ENNReal.div_le_div_right (add_le_add le_rfl hF2) _) hF2
  have hge : (sC : ℝ≥0∞) ≤ F * ((B_body + 2) / p_exit + 2) :=
    (le_self_add.trans hF2).trans (mul_le_mul_right le_add_self _)
  exact ⟨rMulti_loopPre hw₂ hC hbase hw₁ hbg false cond body hsrc (hfr0.trans hSo) hge
      (fun y hy => ⟨execRCodeDist_post_bounded hsrc
          (.loop_geometric I Q hp_pos hp_top hb hB hinv hp_exit hfr hx) y hy,
        let ⟨hnc, hQ⟩ := (Probability.PMF.mem_support_loopExit hp_pos hinv hp_exit hx hy).1
        (hfr y hnc hQ).trans hSo⟩) hfitO hin,
    fun u _ _ heq => by cases u <;> cases heq; exact hin⟩

/-- Direct shrinking-path (`w₂ < w₁ ≤ C * w₂`) `ExecRCodeDist` lifting for
`compileRCodeMultiWithRand` with `rMultiRand`, mapping `rMultiEncode src` directly to
`μ.map (rMultiEncode ...)`. -/
theorem rMulti_execRCodeDist {isExact : Bool} {C a r base S_peak w₁ w₂ maxBits : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hbase : Fits w₂ base) (hw₁ : Fits w₂ w₁)
    {bgMem : ℕ → ℕ} (hbg : ∀ j < base, Fits w₂ (bgMem j))
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂)) {c : RCode (wordBasis isExact) r}
    (hbits : rMaxConstBits c ≤ maxBits) {src : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞}
    (hsrc : src.Bounded w₁) (h : ExecRCodeDist w₁ c src μ T S_peak) :
    let D := 3 * oversampleCap C a
    let enc := rMultiEncode r D base w₁ w₂ bgMem
    ExecRCodeDist w₂ (compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) c)
      (enc src) (μ.map enc) ((rRandMultiStepFactor C a maxBits : ℝ≥0∞) * T)
      (base + packedWords S_peak w₁ w₂) := by
  let cap := oversampleCap C a
  let D := 3 * cap
  set F := rRandMultiStepFactor C a maxBits
  set sC : ℕ := 13 * D + 24
  let enc := rMultiEncode r D base w₁ w₂ bgMem
  have hcap' := width_le_three_mul_half hw₂ (cap_mul_le (a := a) hC)
  suffices hgen : ∀ S_out, S_peak ≤ S_out → Fits w₂ (base + packedWords S_out w₁ w₂) →
      ExecRCodeDist w₂ (compileRCodeMultiWithRand isExact cap (rMultiRand C a) c)
        (enc src) (μ.map enc) ((F : ℝ≥0∞) * T) (base + packedWords S_out w₁ w₂) ∧
      ∀ isU cond body, c = (if isU then .loopUntil cond body else .loop cond body) →
        ExecRCodeDist w₂ (rMultiLoopCode C a isU cond body)
          (rMultiEncodeSynced r D base w₁ w₂ bgMem cond src)
          (μ.map (rMultiEncodeSynced r D base w₁ w₂ bgMem cond))
          ((F : ℝ≥0∞) * T - sC) (base + packedWords S_out w₁ w₂) from
    (hgen S_peak le_rfl hfitEnd).1
  clear hfitEnd
  induction h with
  | of_demonicExec hd =>
    exact fun _ hSo hfitO => by
      simpa only [PMF.map, PMF.pure_bind, Function.comp_apply] using
        rMulti_of_demonic (a := a) hw₂ hC hbase hw₁ hbg
        hbits hsrc hfitO (hd.mono_peak hSo)
  | rand hL hfit =>
    refine fun _ hSo hfitO => ⟨?_, fun u _ _ hc => by cases u <;> cases hc⟩
    rw [compileRCodeMultiWithRand_rand, mul_one]
    refine (rMultiRand_execRCodeDist hw₂ hC hbase hw₁ hbg _ _ hsrc (hL.trans hSo) hfit
      hfitO).mono ?_
    exact_mod_cast (by dsimp [F, rRandMultiStepFactor, randMultiStepFactor]; omega)
  | mono _ hT ih =>
    exact fun S_out hSo hfitO =>
      let ⟨h1, h2⟩ := ih hbits hsrc S_out hSo hfitO
      ⟨h1.mono (mul_le_mul_right hT _), fun isU cond body heq =>
        (h2 isU cond body heq).mono (tsub_le_tsub_right (mul_le_mul_right hT _) _)⟩
  | mono_peak hL _ ih => exact fun S_out hSo => ih hbits hsrc S_out (hL.trans hSo)
  | @seq _ _ _ _ μ₁ _ _ T₂ h₁ _ ih₁ ih₂ =>
    simp only [rMaxConstBits, Nat.max_le] at hbits
    refine fun S_out hSo hfitO => ⟨?_, fun u _ _ hc => by cases u <;> cases hc⟩
    rw [compileRCodeMultiWithRand_seq]
    have hb₁ := execRCodeDist_post_bounded hsrc h₁
    obtain ⟨μ₂', T₂', hs, hbd, ht⟩ := execRCodeDist_lift_bind_on
      ((rMultiEncodeWith_injOn r D base w₁ w₂ hw₂ hcap' bgMem hbg _ _).mono fun y hy => hb₁ y hy)
      fun y hy => (ih₂ y hy hbits.2 (hb₁ y hy) S_out hSo hfitO).1
    exact ((ih₁ hbits.1 hsrc S_out hSo hfitO).1.seq hs).congr_dist hbd (by
      rw [ht, mul_add, ← ENNReal.tsum_mul_left]
      exact (congrArg _ (tsum_congr fun _ => mul_left_comm ..)).le)
  | @branch_pos _ cond _ _ _ _ T_b hc hb ih =>
    simp only [rMaxConstBits, Nat.max_le] at hbits
    refine fun S_out hSo hfitO => ⟨?_, fun u _ _ h => by cases u <;> cases h⟩
    rw [compileRCodeMultiWithRand_branch]
    have hfl := hb.frontier_le.trans hSo
    have hcc := rMulti_condClean_dist hw₂ (cap_mul_le (a := a) hC) hbase hw₁ hbg cond hsrc hfl hfitO
    have hcf := rMulti_clearFlags_dist hw₂ (cap_mul_le (a := a) hC) hbase hw₁ hbg cond hsrc
      (Nat.add_le_add_left (packedWords_mono hfl le_rfl) base) hfitO
    refine (hcc.seq_pure (ExecRCodeDist.branch_pos ((rMulti_flag_synced ..).mpr hc)
      (hcf.seq_pure (ih hbits.1 hsrc S_out hSo hfitO).1))).mono ?_
    rw [mul_add, mul_one]
    have hle : ((13 * D + 22 : ℕ) : ℝ≥0∞) + 2 + 1 ≤ F := by
      exact_mod_cast (by have := rMulti_F_ge_sC C a maxBits; dsimp only [D] at ⊢; omega :
        13 * D + 22 + 2 + 1 ≤ F)
    exact (show ((13 * D + 22 : ℕ) : ℝ≥0∞) + (2 + (F : ℝ≥0∞) * T_b + 1) =
        (F : ℝ≥0∞) * T_b + ((13 * D + 22 : ℕ) + 2 + 1) by ac_rfl).trans_le
      ((add_le_add le_rfl hle).trans_eq (by rw [mul_add, mul_one]))
  | @branch_neg _ cond _ _ _ _ T_b hc hb ih =>
    simp only [rMaxConstBits, Nat.max_le] at hbits
    refine fun S_out hSo hfitO => ⟨?_, fun u _ _ h => by cases u <;> cases h⟩
    rw [compileRCodeMultiWithRand_branch]
    have hfl := hb.frontier_le.trans hSo
    have hcc := rMulti_condClean_dist hw₂ (cap_mul_le (a := a) hC) hbase hw₁ hbg cond hsrc hfl hfitO
    have hcf := rMulti_clearFlags_dist hw₂ (cap_mul_le (a := a) hC) hbase hw₁ hbg cond hsrc
      (Nat.add_le_add_left (packedWords_mono hfl le_rfl) base) hfitO
    refine (hcc.seq_pure (ExecRCodeDist.branch_neg (mt (rMulti_flag_synced ..).mp hc)
      (hcf.seq_pure (ih hbits.2 hsrc S_out hSo hfitO).1))).mono ?_
    rw [mul_add]
    have hle : ((13 * D + 22 : ℕ) : ℝ≥0∞) + 2 + 2 ≤ (F : ℝ≥0∞) * 2 := by
      exact_mod_cast (by have := rMulti_F_ge_sC C a maxBits; dsimp only [D] at ⊢; omega :
        13 * D + 22 + 2 + 2 ≤ F * 2)
    exact (show ((13 * D + 22 : ℕ) : ℝ≥0∞) + (2 + (F : ℝ≥0∞) * T_b + 2) =
        (F : ℝ≥0∞) * T_b + ((13 * D + 22 : ℕ) + 2 + 2) by ac_rfl).trans_le
      ((add_le_add le_rfl hle).trans_eq (by rw [mul_add]))
  | @loop_iter _ cond body _ μ₁ μ₂ _ _ hc hb hl ihb ihl =>
    intro S_out hSo hfitO
    have hpb y (hy : y ∈ μ₁.support) : y.Bounded w₁ ∧ y.frontier ≤ S_out :=
      ⟨execRCodeDist_post_bounded hsrc hb y hy, (hl y hy).frontier_le.trans hSo⟩
    exact rMulti_loopIter (a := a) hw₂ hC hbase hw₁ hbg false cond body hsrc
      (hb.frontier_le.trans hSo) hpb
      (fun z hz => let ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff ..).mp hz
        ⟨execRCodeDist_post_bounded (hpb y hy).1 (hl y hy) z hzy,
          ((hl y hy).post_frontier_le z hzy).trans hSo⟩)
      hfitO hc (ihb hbits hsrc S_out hSo hfitO).1
      fun y hy => (ihl y hy hbits (hpb y hy).1 S_out hSo hfitO).2 false cond body rfl
  | @loopUntil_iter _ cond body _ μ₁ μ₂ _ _ hc hb hl ihb ihl =>
    intro S_out hSo hfitO
    have hpb y (hy : y ∈ μ₁.support) : y.Bounded w₁ ∧ y.frontier ≤ S_out :=
      ⟨execRCodeDist_post_bounded hsrc hb y hy, (hl y hy).frontier_le.trans hSo⟩
    exact rMulti_loopIter (a := a) hw₂ hC hbase hw₁ hbg true cond body hsrc
      (hb.frontier_le.trans hSo) hpb
      (fun z hz => let ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff ..).mp hz
        ⟨execRCodeDist_post_bounded (hpb y hy).1 (hl y hy) z hzy,
          ((hl y hy).post_frontier_le z hzy).trans hSo⟩)
      hfitO hc (ihb hbits hsrc S_out hSo hfitO).1
      fun y hy => (ihl y hy hbits (hpb y hy).1 S_out hSo hfitO).2 true cond body rfl
  | @loop_geometric _ cond body _ _ _ _ _ _ _ hp_pos hp_top hb hB hinv hp_exit hfr hx ihb =>
    exact fun S_out hSo hfitO => rMulti_loopGeo (a := a) hw₂ hC hbase hw₁ hbg cond body hsrc
      hSo hfitO hp_pos hp_top hb hB hinv hp_exit hfr hx
      (fun z hI hc hbz => (ihb z hI hc hbits hbz S_out hSo hfitO).1)

end Cslib.WordRAM.WordSize

end
