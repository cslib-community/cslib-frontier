/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.WordRAMCode
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM scaling context, refine memory invariant, and initial saturation (`saturateCode`)

Defines the shared Word-RAM representation invariants (`ScalingCtx`, `RefineMemRep`) and signed-op
frame helpers used across all `refine` and `costScale` Word-RAM proofs, and proves
`saturateCode_spec`: initializing excesses, current-arc cursors, topological order `[0, …, N - 1]`,
and saturating every negative-reduced-cost arc (`saturateNeg`) in `O(N²)` instructions.

## Implementation notes

* `ScalingCtx` packages the uniform numerical envelopes shared by Phase I (`phase1Network inst`)
  and Phase II (`inst.toCostNetwork`), allowing `saturateCode_spec`, `refineCode_spec`, and
  `costScaleCode_spec` to be proved once for both phases.
* `RefineMemRep` mirrors a `RefineState (scaledNetwork M)` across the seven workspace arrays
  `cap`, `scCost`, `flow`, `ex`, `pi`, `cur`, and `ord`.
-/

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.CostNetwork
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow
open Cslib.WordRAM
open Cslib.WordRAM.Signed

attribute [local wram_arith]
  inCostAddr inBalAddr capAddr scCostAddr flowAddr exAddr piAddr curAddr ordAddr outAddr

/-! ### Uniform scaling context and `RefineState` memory invariant -/

/-- Uniform parameter bounds shared by Phase I (`phase1Network inst`) and Phase II
(`inst.toCostNetwork`), allowing a single Word-RAM proof of `refineCode` and `costScaleCode`. -/
structure ScalingCtx (inst : CostFlowInstance) (N : ℕ) (M : CostNetwork (Fin N) ℤ) : Prop where
  /-- Original instance has at least one vertex. -/
  hn_pos : 0 < inst.n
  /-- Active phase network has at least one vertex. -/
  hN_pos : 0 < N
  /-- Active vertex count fits within the `(inst.n + 1)` workspace stride. -/
  hN_le : N ≤ inst.n + 1
  /-- Maximum scaled cost bound in terms of `inst.maxAbsCost`. -/
  hmaxSc_bound : maxScaledCost M ≤ (inst.n + 2) * (inst.maxAbsCost + 1)
  /-- Potential plus scaled-cost envelope fitting within the signed cost word bound. -/
  hpi_bound : ∀ k : ℕ, k ≤ 6 * N * maxScaledCost M →
    k + maxScaledCost M ≤ (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1)
  /-- Arc capacity envelope fitting within the excess word bound. -/
  hcap_bound : ∀ u v : Fin N, M.cap u v ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap
  /-- Vertex excess envelope for any pseudoflow on `scaledNetwork M`. -/
  hex_bound : ∀ (f : Pseudoflow (scaledNetwork M)) (v : Fin N),
    (f.excess v).natAbs ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap

theorem scaledCost_natAbs_le_maxScaledCost {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    (u v : Fin N) : ((scaledNetwork M).cost u v).natAbs ≤ maxScaledCost M :=
  Finset.le_sup (f := fun p : Fin N × Fin N => ((scaledNetwork M).cost p.fst p.snd).natAbs)
    (Finset.mem_univ (u, v))

/-- Full memory representation of a `RefineState (scaledNetwork M)` across workspace arrays. -/
structure RefineMemRep (n N : ℕ) (M : CostNetwork (Fin N) ℤ)
    (f : Pseudoflow (scaledNetwork M)) (π : Fin N → ℤ) (cur : Fin N → ℕ)
    (ord : List (Fin N)) (mem : ℕ → ℕ) : Prop where
  /-- Capacity matrix stored row-major at `capAddr n`. -/
  hcap : ∀ u v : Fin N, mem (capAddr n + (u.val * N + v.val)) = M.cap u v
  /-- Signed-encoded scaled cost matrix stored row-major at `scCostAddr n`. -/
  hcost : ∀ u v : Fin N,
    mem (scCostAddr n + (u.val * N + v.val)) = Signed.encode ((scaledNetwork M).cost u v)
  /-- Pseudoflow matrix stored row-major at `flowAddr n`. -/
  hflow : ∀ u v : Fin N, mem (flowAddr n + (u.val * N + v.val)) = f.toFun u v
  /-- Signed-encoded excess vector stored at `exAddr n`. -/
  hex : ∀ v : Fin N, mem (exAddr n + v.val) = Signed.encode (f.excess v)
  /-- Signed-encoded potential vector stored at `piAddr n`. -/
  hpi : ∀ v : Fin N, mem (piAddr n + v.val) = Signed.encode (π v)
  /-- Current-arc cursor vector stored at `curAddr n`. -/
  hcur : ∀ v : Fin N, mem (curAddr n + v.val) = cur v
  /-- Topological vertex order stored at `ordAddr n`. -/
  hord : ∀ (i : ℕ) (_hi : i < N) (v : Fin N), ord[i]? = some v → mem (ordAddr n + i) = v.val

theorem RefineMemRep.of_agree_lt_pi {n N : ℕ} {M : CostNetwork (Fin N) ℤ}
    {f : Pseudoflow (scaledNetwork M)} {π π' : Fin N → ℤ} {cur cur' : Fin N → ℕ}
    {ord ord' : List (Fin N)} {m m' : ℕ → ℕ}
    (hrep : RefineMemRep n N M f π cur ord m) (hN : N ≤ n + 1)
    (hlt : ∀ a < piAddr n, m' a = m a)
    (hpi' : ∀ z : Fin N, m' (piAddr n + z.val) = Signed.encode (π' z))
    (hcur' : ∀ z : Fin N, m' (curAddr n + z.val) = cur' z)
    (hord' : ∀ i < N, ∀ z : Fin N, ord'[i]? = some z → m' (ordAddr n + i) = z.val) :
    RefineMemRep n N M f π' cur' ord' m' := by
  have hsq : N * N ≤ (n + 1) * (n + 1) := Nat.mul_le_mul hN hN
  refine ⟨fun p q => ?_, fun p q => ?_, fun p q => ?_, fun z => ?_, hpi', hcur', hord'⟩
  · have hlt_pq := List.mul_add_lt_sq p.isLt q.isLt
    rw [hlt _ (by wram_omega)]
    exact hrep.hcap p q
  · have hlt_pq := List.mul_add_lt_sq p.isLt q.isLt
    rw [hlt _ (by wram_omega)]
    exact hrep.hcost p q
  · have hlt_pq := List.mul_add_lt_sq p.isLt q.isLt
    rw [hlt _ (by wram_omega)]
    exact hrep.hflow p q
  · have hz := z.isLt
    rw [hlt _ (by wram_omega)]
    exact hrep.hex z

theorem RefineMemRep.update_cur {n N : ℕ} {M : CostNetwork (Fin N) ℤ}
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ}
    {ord : List (Fin N)} {m : ℕ → ℕ}
    (hrep : RefineMemRep n N M f π cur ord m) (hN : N ≤ n + 1) (u : Fin N) (c' : ℕ) :
    RefineMemRep n N M f π (Function.update cur u c') ord
      (Function.update m (curAddr n + u.val) c') :=
  hrep.of_agree_lt_pi hN
    (fun a ha => by rw [Function.update_of_ne (by unfold curAddr; omega)])
    (fun z => by
      have hz := z.isLt
      rw [Function.update_of_ne (by unfold curAddr; omega)]
      exact hrep.hpi z)
    (fun z => by
      by_cases hzu : z = u
      · subst hzu
        simp
      · update_simp
        exact hrep.hcur z)
    (fun i hi z hget => by
      rw [Function.update_of_ne (by unfold ordAddr; omega)]
      exact hrep.hord i hi z hget)

/-! ### Shared word-fit and signed-arithmetic frame helpers -/

section SharedHelpers

theorem fits_of_le_two_maxScaledCost {inst : CostFlowInstance} {N : ℕ}
    {M : CostNetwork (Fin N) ℤ} {w : ℕ} (hw : Fits w inst.wordBound)
    (hctx : ScalingCtx inst N M) {v : ℕ} (hv : v ≤ 2 * maxScaledCost M + 1) :
    Fits w v := by
  have h1 := hctx.hmaxSc_bound
  have h2 : 2 * ((inst.n + 2) * (inst.maxAbsCost + 1)) + 1 ≤
      2 * (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1) := by
    have h0 : 2 * (inst.n + 2) + 1 ≤ 2 * (12 * inst.n + 14) * (inst.n + 2) := by
      nlinarith only []
    have hmul := Nat.mul_le_mul_right (inst.maxAbsCost + 1) h0
    nlinarith only [hmul]
  exact fits_val_of_cost_bound hw hctx.hn_pos (by omega)

theorem signedOp_ctx_frame {inst : CostFlowInstance} {x₁ y₁ : Data 38}
    (hx₁ : CtxInv inst x₁) (hfr : Signed.Frame x₁ y₁) :
    CtxInv inst y₁ ∧ y₁.mem = x₁.mem ∧ ∀ r : Fin 38, 9 ≤ r.val → y₁.regs r = x₁.regs r :=
  ⟨hx₁.of_delimit hfr, hfr.1, fun r hr => hfr.2 r (Or.inr hr)⟩

private theorem exec_signedOp_with_ctx {inst : CostFlowInstance} {w k : ℕ}
    {op : Code .standard 38} {x₀ x₁ : Data 38} {res : ℤ}
    (hx₁_ctx : CtxInv inst x₁) (hx₁_mem : x₁.mem = x₀.mem)
    (hop : ∃ y₁, ExecWithin w op x₁ y₁ k ∧ y₁.regs Signed.result = Signed.encode res ∧
      Signed.Frame x₁ y₁) :
    ∃ y₁, ExecWithin w op x₁ y₁ k ∧ CtxInv inst y₁ ∧ y₁.mem = x₀.mem ∧
      y₁.regs Signed.result = Signed.encode res ∧
      ∀ r : Fin 38, 9 ≤ r.val → y₁.regs r = x₁.regs r := by
  obtain ⟨y₁, hex, hres, hfr⟩ := hop
  obtain ⟨hyc, hym, hfr'⟩ := signedOp_ctx_frame hx₁_ctx hfr
  exact ⟨y₁, hex, hyc, hym.trans hx₁_mem, hres, hfr'⟩

theorem exec_signedSub_ctx_3set {inst : CostFlowInstance} {w : ℕ}
    (hw : Fits w inst.wordBound) {x : Data 38} (hx : CtxInv inst x)
    {r₁ r₂ r₃ : Fin 38} (hr₁ : r₁.val < 9 ∨ 23 ≤ r₁.val) (hr₂ : r₂.val < 9 ∨ 23 ≤ r₂.val)
    (hr₃ : r₃.val < 9 ∨ 23 ≤ r₃.val) {v₁ v₂ v₃ : ℕ} {a b : ℤ}
    (ha : GenericRAM.Signed.Fits (w - 2) a) (hb : GenericRAM.Signed.Fits (w - 2) b)
    (x₁ : Data 38) (hx₁ : x₁ = ((x.set r₁ v₁).set r₂ v₂).set r₃ v₃)
    (hl : x₁.regs Signed.left = Signed.encode a) (hr : x₁.regs Signed.right = Signed.encode b) :
    ∃ y₁, ExecWithin w Signed.subtract x₁ y₁ 17 ∧ CtxInv inst y₁ ∧ y₁.mem = x.mem ∧
      y₁.regs Signed.result = Signed.encode (a - b) ∧
      ∀ r : Fin 38, 9 ≤ r.val → y₁.regs r = x₁.regs r :=
  exec_signedOp_with_ctx (x₀ := x) (hx₁ ▸ ((hx.set hr₁ _).set hr₂ _).set hr₃ _)
    (by rw [hx₁]; rfl) (exec_signedSub_w hw ha hb x₁ hl hr)

theorem fits_arc_addrs (inst : CostFlowInstance) {N : ℕ} {M : CostNetwork (Fin N) ℤ}
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M) (a b : Fin N) :
    Fits w (a.val * N) ∧ Fits w (a.val * N + b.val) ∧
    Fits w (capAddr inst.n + (a.val * N + b.val)) ∧
    Fits w (scCostAddr inst.n + (a.val * N + b.val)) ∧
    Fits w (flowAddr inst.n + (a.val * N + b.val)) ∧
    Fits w (piAddr inst.n + a.val) ∧ Fits w (piAddr inst.n + b.val) := by
  have hN1 := hctx.hN_le
  have ha := a.isLt
  have hb := b.isLt
  have hidx : a.val * N + b.val ≤ (inst.n + 1) * (inst.n + 1) :=
    (List.mul_add_lt_sq ha hb).le.trans (Nat.mul_le_mul hN1 hN1)
  exact ⟨fits_addr_of_le_sq hw (by omega), fits_addr_of_le_sq hw hidx,
    fits_capAddr_add hw hidx, fits_scCostAddr_add hw hidx, fits_flowAddr_add hw hidx,
    fits_piAddr_add hw (by omega), fits_piAddr_add hw (by omega)⟩

theorem exec_signedSub_pi_mod2 (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) {x₁ : Data 38} (hx₁ : CtxInv inst x₁)
    {v : ℕ} (hv : x₁.regs rV = v) (hf_piv : Fits w (piAddr inst.n + v))
    {r1 pv : ℤ} (hr1_sf : GenericRAM.Signed.Fits (w - 2) r1)
    (hpv_sf : GenericRAM.Signed.Fits (w - 2) pv)
    (hres : x₁.regs Signed.result = Signed.encode r1)
    (hpv_m : x₁.mem (piAddr inst.n + v) = Signed.encode pv) :
    ∃ y, ExecWithin w ram[
        left ← result; rAddr ← basePi + rV; right ← *rAddr;
        ⟪Signed.subtract⟫; rEx ← result % cTwo
      ] x₁ y 21 ∧
      CtxInv inst y ∧ y.mem = x₁.mem ∧
      (∀ r : Fin 38, 9 ≤ r.val → r ≠ rAddr → r ≠ rEx → y.regs r = x₁.regs r) ∧
      y.regs Signed.result = Signed.encode (r1 - pv) ∧
      y.regs rEx = if r1 - pv < 0 then 1 else 0 := by
  wram_exec [hres, hx₁.hbasePi, hv, hpv_m, hf_piv]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨y₂, hy₂_ex, hy₂_ctx, hy₂_mem, hy₂_res, hf₂⟩ := exec_signedSub_ctx_3set hw hx₁
    (by decide) (by decide) (by decide) hr1_sf hpv_sf x₂ hx₂
    (by rw [hx₂]; wram_simp) (by rw [hx₂]; wram_simp)
  have hf_mod : Fits w (if r1 - pv < 0 then 1 else 0) := by
    split_ifs <;> exact fits_addr hw (by omega)
  refine WP.of_execWithin hy₂_ex ?_
  wram_exec [hy₂_res, hy₂_ctx.hcTwo, Signed.encode_mod_two, hf_mod]
  refine ⟨hy₂_ctx.set (by decide) _, hy₂_mem, fun r hr hneA hneE => ?_, by wram_simp [hy₂_res],
    by wram_simp⟩
  rw [Data.set_regs_of_ne hneE, hf₂ r hr, hx₂]
  rw [Data.set_regs_of_ne (reg_ne_of_ge_9 hr (by decide)), Data.set_regs_of_ne hneA,
    Data.set_regs_of_ne (reg_ne_of_ge_9 hr (by decide))]

theorem curAddr_fits_ge (inst : CostFlowInstance) {N : ℕ} {M : CostNetwork (Fin N) ℤ}
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M) (u : Fin N) :
    Fits w (curAddr inst.n + u.val) ∧ capAddr inst.n ≤ curAddr inst.n + u.val := by
  have hN1 := hctx.hN_le
  have hu := u.isLt
  exact ⟨fits_curAddr_add hw (by omega), by wram_omega⟩

theorem signed_fits_of_scaling_cost {inst : CostFlowInstance} {N : ℕ}
    {M : CostNetwork (Fin N) ℤ} {w : ℕ} (hw : Fits w inst.wordBound)
    (hctx : ScalingCtx inst N M) {z : ℤ}
    (hz : z.natAbs ≤ 6 * N * maxScaledCost M + maxScaledCost M) :
    GenericRAM.Signed.Fits (w - 2) z :=
  signed_fits_cost_bound hw hctx.hn_pos (hz.trans (hctx.hpi_bound _ le_rfl))

theorem signed_fits_arc_rc_parts {inst : CostFlowInstance} {N : ℕ}
    {M : CostNetwork (Fin N) ℤ} {w : ℕ} (hw : Fits w inst.wordBound)
    (hctx : ScalingCtx inst N M) {π : Fin N → ℤ}
    (hpi_abs : ∀ z, (π z).natAbs ≤ 6 * N * maxScaledCost M) (a b u v : Fin N) :
    GenericRAM.Signed.Fits (w - 2) ((scaledNetwork M).cost a b) ∧
    GenericRAM.Signed.Fits (w - 2) (π u) ∧
    GenericRAM.Signed.Fits (w - 2) ((scaledNetwork M).cost a b + π u) ∧
    GenericRAM.Signed.Fits (w - 2) (π u - (scaledNetwork M).cost a b) ∧
    GenericRAM.Signed.Fits (w - 2) (π v) := by
  have hc := scaledCost_natAbs_le_maxScaledCost M a b
  have hpu := hpi_abs u
  have hpv := hpi_abs v
  exact ⟨signed_fits_of_scaling_cost hw hctx (hc.trans (by omega)),
    signed_fits_of_scaling_cost hw hctx (hpu.trans (by omega)),
    signed_fits_of_scaling_cost hw hctx ((Int.natAbs_add_le _ _).trans (by omega)),
    signed_fits_of_scaling_cost hw hctx ((Int.natAbs_sub_le _ _).trans (by omega)),
    signed_fits_of_scaling_cost hw hctx (hpv.trans (by omega))⟩

end SharedHelpers

/-! ### Initial saturation (`saturateCode`) -/

section Saturate

variable (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ) {w : ℕ}

private theorem satInitLoop_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ} {x : Data 38}
    (hx : CtxInv inst x) (hrN : x.regs rN = N) (hrTwoN : x.regs rTwoN = 2 * N)
    (hrIdx : x.regs rIdx = 0)
    (hrep : WorkRep inst.n N M ⟨f₀.toFun, f₀.le_cap⟩ x.mem)
    (hpi : ∀ v : Fin N, x.mem (piAddr inst.n + v.val) = Signed.encode (π₀ v)) :
    ∃ y, ExecWithin w (Code.loop (.lt rIdx rN) satInitBody) x y (9 * N + 2) ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = x.regs rEpsEnc ∧
      RefineMemRep inst.n N M (ofFlow f₀) π₀ (fun _ => 0) (List.finRange N) y.mem := by
  have hN1 := hctx.hN_le
  let P (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.regs rN = N ∧ s.regs rTwoN = 2 * N ∧
    s.regs rEps = x.regs rEps ∧ s.regs rEpsEnc = x.regs rEpsEnc ∧
    WorkRep inst.n N M ⟨f₀.toFun, f₀.le_cap⟩ s.mem ∧
    (∀ v : Fin N, s.mem (piAddr inst.n + v.val) = Signed.encode (π₀ v)) ∧
    ∀ i < k, s.mem (exAddr inst.n + i) = 0 ∧ s.mem (curAddr inst.n + i) = 0 ∧
      s.mem (ordAddr inst.n + i) = i
  obtain ⟨y, hy_ex, hyc, hyn, hy2n, hye, hyee, hyrep, hypi, hym⟩ :=
    exec_loop_count_zero w satInitBody rIdx 7 P (fun _ _ ⟨_, hn, _⟩ => hn)
    (fun k s hlt hk ⟨hsc, hsn, hs2n, hse, hsee, hsrep, hspi, hsm⟩ => by
      wram_exec [satInitBody, hk, hsc.hbaseEx, hsc.hbaseCur, hsc.hbaseOrd, hsc.hcZero, hsc.hcOne,
        fits_exAddr_add hw (by omega : k ≤ _), fits_curAddr_add hw (by omega : k ≤ _),
        fits_ordAddr_add hw (by omega : k ≤ _), fits_addr_of_le_2n hw (by omega : k + 1 ≤ _)]
      refine ⟨⟨((((((hsc.set (by decide) _).write_ge
            ((capAddr_le_ex inst.n).trans (Nat.le_add_right _ _)) _).set (by decide) _).write_ge
            ((capAddr_le_cur inst.n).trans (Nat.le_add_right _ _)) _).set (by decide) _).write_ge
            ((capAddr_le_ord inst.n).trans (Nat.le_add_right _ _)) _).set (by decide) _,
        by wram_simp [hsn], by wram_simp [hs2n], by wram_simp [hse], by wram_simp [hsee],
        hsrep.of_agree_lt_ex hN1 fun a ha => by update_simp,
        fun v => by
          have hv := v.isLt
          update_simp
          exact hspi v,
        fun i hi => by
          simpa only [Data.set_mem, Data.write_mem] using
            triple_write_step hlt (fun _ _ ha _ => ex_ne_cur (by omega))
              (fun _ _ ha _ => ex_ne_ord (by omega)) (fun _ _ ha _ => cur_ne_ord (by omega))
              hsm rfl rfl rfl i hi⟩, by wram_simp⟩)
    hrIdx ⟨hx, hrN, hrTwoN, rfl, rfl, hrep, hpi, fun _ h => by omega⟩
  refine ⟨y, hy_ex.mono (by omega), hyc, hyn, hy2n, hye, hyee,
    ⟨hyrep.hcap, hyrep.hcost, hyrep.hflow, fun v => ?_, hypi, fun v => ?_,
      fun i hi v hget => ?_⟩⟩
  · have hex0 : (ofFlow f₀).excess v = 0 := by
      have hbal := f₀.balance_eq v
      change (scaledNetwork M).balance v + (∑ u : Fin N, (f₀ u v : ℤ)) -
        (∑ w : Fin N, (f₀ v w : ℤ)) = 0
      omega
    rw [hex0]
    exact (hym v.val v.isLt).1
  · obtain ⟨_, hcur, _⟩ := hym v.val v.isLt
    exact hcur
  · rw [List.getElem?_eq_getElem (by simp [hi]), List.getElem_finRange, Option.some.injEq] at hget
    obtain ⟨_, _, hord⟩ := hym i hi
    rw [← hget]
    exact hord

/-- Update pseudoflow `f` at a single ordered pair `(u, v)` to `val ≤ M.cap u v`. -/
private def setArcFlow {N : ℕ} {M : CostNetwork (Fin N) ℤ} (f : Pseudoflow M)
    (u v : Fin N) (val : ℕ) (hval : val ≤ M.cap u v) : Pseudoflow M where
  toFun x y := if x = u ∧ y = v then val else f.toFun x y
  le_cap x y := by
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      exact hval
    · exact f.le_cap x y

private theorem setArcFlow_excess {N : ℕ} {M : CostNetwork (Fin N) ℤ} (f : Pseudoflow M)
    (u v : Fin N) (val : ℕ) (hval : val ≤ M.cap u v) (x : Fin N) :
    (setArcFlow f u v val hval).excess x =
      f.excess x + (if x = v then (val : ℤ) - (f.toFun u v : ℤ) else 0) -
        (if x = u then (val : ℤ) - (f.toFun u v : ℤ) else 0) := by
  have hcoe : ∀ a b : Fin N, ((setArcFlow f u v val hval).toFun a b : ℤ) =
      (f.toFun a b : ℤ) + (if a = u ∧ b = v then (val : ℤ) - (f.toFun u v : ℤ) else 0) :=
    fun a b => by
    unfold setArcFlow
    dsimp only
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      omega
    · omega
  unfold Pseudoflow.excess
  simp only [hcoe, Finset.sum_add_distrib, sum_ite_and_fin_left, sum_ite_and_fin_right]
  omega

private theorem satCellCalc_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (hpi_abs : ∀ z, (π z).natAbs ≤ 6 * N * maxScaledCost M)
    (u v : Fin N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrV : x.regs rV = v.val) :
    ∃ y, ExecWithin w satCellCalc x y 44 ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧ y.regs rEps = x.regs rEps ∧
      y.regs rEpsEnc = x.regs rEpsEnc ∧ y.regs rU = u.val ∧ y.regs rV = v.val ∧
      y.regs rIdx = u.val * N + v.val ∧
      y.regs Signed.result = Signed.encode (reducedCost (scaledNetwork M) π u v) ∧
      y.regs rEx = if reducedCost (scaledNetwork M) π u v < 0 then 1 else 0 := by
  obtain ⟨hf1, hf2, -, hf3, -, hf4, hf5⟩ := fits_arc_addrs inst hw hctx u v
  have hmc := hrep.hcost u v
  have hpu := hrep.hpi u
  have hpv := hrep.hpi v
  obtain ⟨hc_sf, hpu_sf, hsum_sf, -, hpv_sf⟩ := signed_fits_arc_rc_parts hw hctx hpi_abs u v u v
  wram_exec [satCellCalc, hrU, hrN, hrV, hx.hbaseScCost, hmc, hx.hbasePi, hpu,
    hf1, hf2, hf3, hf4]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨y₁, hy₁_ex, hy₁_ctx, hy₁_mem, hy₁_res, hf₁⟩ := exec_signedOp_with_ctx
    (x₀ := x)
    (hx₁ ▸ (((((hx.set (by decide) _).set (by decide) _).set (by decide) _).set
      (by decide) _).set (by decide) _).set (by decide) _)
    (by rw [hx₁]; rfl)
    (exec_signedAdd_w hw hc_sf hpu_sf x₁ (by rw [hx₁]; wram_simp) (by rw [hx₁]; wram_simp))
  have hy₁_v : y₁.regs rV = v.val := by
    rw [hf₁ rV (by decide), hx₁]
    wram_simp [hrV]
  obtain ⟨y₂, hy₂_ex, hy₂_ctx, hy₂_mem, hfr₂, hy₂_res, hy₂_exr⟩ :=
    exec_signedSub_pi_mod2 inst hw hy₁_ctx hy₁_v hf5 hsum_sf hpv_sf hy₁_res (hy₁_mem ▸ hpv)
  have hkeep : ∀ r : Fin 38, 9 ≤ r.val → r ≠ rAddr → r ≠ rEx → y₂.regs r = x₁.regs r :=
    fun r hr h1 h2 => (hfr₂ r hr h1 h2).trans (hf₁ r hr)
  refine WP.of_execWithin hy₁_ex (WP.of_execWithin hy₂_ex ⟨by omega, ?_⟩)
  refine ⟨hy₂_ctx, hy₂_mem.trans hy₁_mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hy₂_res, hy₂_exr⟩
  · rw [hkeep rN (by decide) (by decide) (by decide), hx₁]
    wram_simp [hrN]
  · rw [hkeep rTwoN (by decide) (by decide) (by decide), hx₁]
    wram_simp
  · rw [hkeep rEps (by decide) (by decide) (by decide), hx₁]
    wram_simp
  · rw [hkeep rEpsEnc (by decide) (by decide) (by decide), hx₁]
    wram_simp
  · rw [hkeep rU (by decide) (by decide) (by decide), hx₁]
    wram_simp [hrU]
  · rw [hfr₂ rV (by decide) (by decide) (by decide), hy₁_v]
  · rw [hkeep rIdx (by decide) (by decide) (by decide), hx₁]
    wram_simp

/-- Single-vertex signed update of `baseEx[rVtx]` by `±δ` using `op` (`Signed.add`/`subtract`). -/
private theorem exec_exCellSignedOp {k : ℕ}
    {rVtx : Fin 38} {vIdx δ : ℕ} {exv res : ℤ}
    {op : Code .standard 38} {x : Data 38} (hx : CtxInv inst x)
    (hv : x.regs rVtx = vIdx) (hdel : x.regs rDelta = δ)
    (hmem : x.mem (exAddr inst.n + vIdx) = Signed.encode exv)
    (hf_ex : Fits w (exAddr inst.n + vIdx)) (hf_2d : Fits w (δ + δ))
    (hop : ∀ s, s.regs Signed.left = Signed.encode exv →
      s.regs Signed.right = Signed.encode (δ : ℤ) →
      ∃ t, ExecWithin w op s t k ∧ t.regs Signed.result = Signed.encode res ∧ Signed.Frame s t) :
    ∃ y, ExecWithin w (exUpdateCode rVtx op) x y (k + 4) ∧
      CtxInv inst y ∧
      (∀ r : Fin 38, 9 ≤ r.val → r ≠ rAddr → y.regs r = x.regs r) ∧
      y.mem = Function.update x.mem (exAddr inst.n + vIdx) (Signed.encode res) := by
  have h2d_enc : δ + δ = Signed.encode (δ : ℤ) := by
    unfold Signed.encode
    rw [ite_eq_right (by omega : ¬ ((δ : ℤ) < 0)), Int.natAbs_natCast]
    omega
  wram_exec [exUpdateCode, hx.hbaseEx, hv, hmem, hdel, hf_ex, hf_2d]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨y₁, hy₁_ex, hy₁_ctx, hy₁_mem, hy₁_res, hf₁⟩ := exec_signedOp_with_ctx
    (x₀ := x) (hx₁ ▸ ((hx.set (by decide) _).set (by decide) _).set (by decide) _)
    (by rw [hx₁]; rfl)
    (hop x₁ (by rw [hx₁]; wram_simp) (by rw [hx₁]; wram_simp [h2d_enc]))
  have hy₁_addr : y₁.regs rAddr = exAddr inst.n + vIdx := by
    rw [hf₁ rAddr (by decide), hx₁]
    wram_simp
  refine WP.of_execWithin hy₁_ex ?_
  wram_exec [hy₁_addr, hy₁_res]
  refine ⟨hy₁_ctx.write_ge ((capAddr_le_ex inst.n).trans (Nat.le_add_right _ _)) _,
    fun r hr hne => ?_, by rw [Data.write_mem, hy₁_mem]⟩
  have hl : r ≠ Signed.left := reg_ne_of_ge_9 hr (by decide)
  have hrg : r ≠ Signed.right := reg_ne_of_ge_9 hr (by decide)
  rw [Data.write_regs, hf₁ r hr, hx₁, Data.set_regs_of_ne hrg, Data.set_regs_of_ne hl,
    Data.set_regs_of_ne hne]

private theorem satCellExUpdate_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u v : Fin N) (huv : u ≠ v) (val : ℕ) (hval : val ≤ (scaledNetwork M).cap u v)
    (δ : ℕ) (hδ_bound : δ ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap)
    (isNeg : Bool)
    (hdiff : (val : ℤ) - (f.toFun u v : ℤ) = if isNeg then (δ : ℤ) else -(δ : ℤ))
    {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrV : x.regs rV = v.val)
    (hrDel : x.regs rDelta = δ)
    (hcap : ∀ a b : Fin N, x.mem (capAddr inst.n + (a.val * N + b.val)) = M.cap a b)
    (hcost : ∀ a b : Fin N,
      x.mem (scCostAddr inst.n + (a.val * N + b.val)) =
        Signed.encode ((scaledNetwork M).cost a b))
    (hflow : ∀ a b : Fin N,
      x.mem (flowAddr inst.n + (a.val * N + b.val)) = (setArcFlow f u v val hval).toFun a b)
    (hex : ∀ z : Fin N, x.mem (exAddr inst.n + z.val) = Signed.encode (f.excess z))
    (hpi : ∀ z : Fin N, x.mem (piAddr inst.n + z.val) = Signed.encode (π z))
    (hcur : ∀ z : Fin N, x.mem (curAddr inst.n + z.val) = cur z)
    (hord : ∀ (i : ℕ) (_hi : i < N) (z : Fin N), ord[i]? = some z →
      x.mem (ordAddr inst.n + i) = z.val) :
    ∃ y, ExecWithin w (if isNeg then satCellNegEx else satCellPosEx) x y 46 ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = x.regs rEpsEnc ∧
      y.regs rU = u.val ∧ y.regs rV = v.val ∧
      RefineMemRep inst.n N M (setArcFlow f u v val hval) π cur ord y.mem := by
  have hN1 := hctx.hN_le
  have hf_exu : Fits w (exAddr inst.n + u.val) := fits_exAddr_add hw (by have := u.isLt; omega)
  have hf_exv : Fits w (exAddr inst.n + v.val) := fits_exAddr_add hw (by have := v.isLt; omega)
  have hf_2d : Fits w (δ + δ) := fits_val_of_ex_bound hw (by linarith only [hδ_bound])
  have hexu_sf : GenericRAM.Signed.Fits (w - 2) (f.excess u) :=
    signed_fits_ex_bound hw (hctx.hex_bound f u)
  have hexv_sf : GenericRAM.Signed.Fits (w - 2) (f.excess v) :=
    signed_fits_ex_bound hw (hctx.hex_bound f v)
  have hd_sf : GenericRAM.Signed.Fits (w - 2) (δ : ℤ) :=
    signed_fits_ex_bound hw (by simpa using hδ_bound)
  have huv_val : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hexec_pair : ∀ (op1 op2 : Code .standard 38) (k1 k2 : ℕ) (hk : k1 + k2 ≤ 32) (r1 r2 : ℤ)
      (h1 : ∀ s, s.regs Signed.left = Signed.encode (f.excess u) →
        s.regs Signed.right = Signed.encode (δ : ℤ) →
        ∃ t, ExecWithin w op1 s t k1 ∧ t.regs Signed.result = Signed.encode r1 ∧ Signed.Frame s t)
      (h2 : ∀ s, s.regs Signed.left = Signed.encode (f.excess v) →
        s.regs Signed.right = Signed.encode (δ : ℤ) →
        ∃ t, ExecWithin w op2 s t k2 ∧ t.regs Signed.result = Signed.encode r2 ∧ Signed.Frame s t)
      (hr1 : r1 = f.excess u - (if isNeg then (δ : ℤ) else -(δ : ℤ)))
      (hr2 : r2 = f.excess v + (if isNeg then (δ : ℤ) else -(δ : ℤ))),
      ∃ y, ExecWithin w ((exUpdateCode rU op1).seq (exUpdateCode rV op2)) x y 46 ∧
        CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧
        y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = x.regs rEpsEnc ∧
        y.regs rU = u.val ∧ y.regs rV = v.val ∧
        RefineMemRep inst.n N M (setArcFlow f u v val hval) π cur ord y.mem := by
    intro op1 op2 k1 k2 hk r1 r2 h1 h2 hr1 hr2
    obtain ⟨y₁, hy₁_ex, hy₁_ctx, hf₁, hy₁_mem⟩ :=
      exec_exCellSignedOp inst (rVtx := rU) hx hrU hrDel (hex u) hf_exu hf_2d h1
    have hy₁_memv : y₁.mem (exAddr inst.n + v.val) = Signed.encode (f.excess v) := by
      rw [hy₁_mem, Function.update_of_ne (by omega), hex v]
    obtain ⟨y₂, hy₂_ex, hy₂_ctx, hf₂, hy₂_mem⟩ :=
      exec_exCellSignedOp inst (rVtx := rV) hy₁_ctx
        ((hf₁ rV (by decide) (by decide)).trans hrV)
        ((hf₁ rDelta (by decide) (by decide)).trans hrDel) hy₁_memv hf_exv hf_2d h2
    have hreg : ∀ r : Fin 38, 9 ≤ r.val → r ≠ rAddr → y₂.regs r = x.regs r :=
      fun r hr hne => (hf₂ r hr hne).trans (hf₁ r hr hne)
    have hmout : ∀ a, a < exAddr inst.n ∨ piAddr inst.n ≤ a → y₂.mem a = x.mem a := fun a ha => by
      update_simp [hy₂_mem, hy₁_mem, u.isLt, v.isLt]
    have hwrep : WorkRep inst.n N M
        ⟨(setArcFlow f u v val hval).toFun, (setArcFlow f u v val hval).le_cap⟩ y₂.mem :=
      WorkRep.of_agree_lt_ex ⟨hcap, hcost, hflow⟩ hN1 fun a ha => hmout a (Or.inl ha)
    refine ⟨y₂, (hy₁_ex.seq hy₂_ex).mono (by omega), hy₂_ctx,
      (hreg rN (by decide) (by decide)).trans hrN, hreg rTwoN (by decide) (by decide),
      hreg rEps (by decide) (by decide), hreg rEpsEnc (by decide) (by decide),
      (hreg rU (by decide) (by decide)).trans hrU, (hreg rV (by decide) (by decide)).trans hrV,
      ⟨hwrep.hcap, hwrep.hcost, hwrep.hflow, fun z => ?_,
        fun z => by
          rw [hmout _ (Or.inr (by omega))]
          exact hpi z,
        fun z => by
          rw [hmout _ (Or.inr (by wram_omega))]
          exact hcur z,
        fun i hi z hget => by
          rw [hmout _ (Or.inr (by wram_omega))]
          exact hord i hi z hget⟩⟩
    rw [setArcFlow_excess f u v val hval z, hdiff, hy₂_mem]
    by_cases hzv : z = v
    · subst hzv
      simp [Function.update_self, huv.symm, hr2]
    · rw [Function.update_of_ne (fun h => hzv (Fin.ext (by omega))), hy₁_mem]
      by_cases hzu : z = u
      · subst hzu
        simp [Function.update_self, hzv, hr1]
      · rw [Function.update_of_ne (fun h => hzu (Fin.ext (by omega))), hex z]
        simp [hzv, hzu]
  cases isNeg
  · exact hexec_pair Signed.add Signed.subtract 15 17 (by decide) (f.excess u + δ) (f.excess v - δ)
      (exec_signedAdd_w hw hexu_sf hd_sf) (exec_signedSub_w hw hexv_sf hd_sf)
      (by simp [sub_neg_eq_add]) (by simp [sub_eq_add_neg])
  · exact hexec_pair Signed.subtract Signed.add 17 15 (by decide) (f.excess u - δ) (f.excess v + δ)
      (exec_signedSub_w hw hexu_sf hd_sf) (exec_signedAdd_w hw hexv_sf hd_sf) rfl rfl

private def satUpdateArc {N : ℕ} (M : CostNetwork (Fin N) ℤ) (π : Fin N → ℤ)
    (f : Pseudoflow (scaledNetwork M)) (u v : Fin N) : Pseudoflow (scaledNetwork M) :=
  let rc := reducedCost (scaledNetwork M) π u v
  if rc < 0 then setArcFlow f u v ((scaledNetwork M).cap u v) le_rfl
  else if 0 < rc then setArcFlow f u v 0 (Nat.zero_le _)
  else f

private theorem satCellWriteFlow_mem (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u v : Fin N) {m0 m : ℕ → ℕ} (hrep : RefineMemRep inst.n N M f π cur ord m0)
    (val : ℕ) (hval : val ≤ (scaledNetwork M).cap u v)
    (hm : m = Function.update m0 (flowAddr inst.n + (u.val * N + v.val)) val) :
    (∀ a b : Fin N, m (capAddr inst.n + (a.val * N + b.val)) = M.cap a b) ∧
    (∀ a b : Fin N, m (scCostAddr inst.n + (a.val * N + b.val)) =
      Signed.encode ((scaledNetwork M).cost a b)) ∧
    (∀ a b : Fin N, m (flowAddr inst.n + (a.val * N + b.val)) =
      (setArcFlow f u v val hval).toFun a b) ∧
    (∀ z : Fin N, m (exAddr inst.n + z.val) = Signed.encode (f.excess z)) ∧
    (∀ z : Fin N, m (piAddr inst.n + z.val) = Signed.encode (π z)) ∧
    (∀ z : Fin N, m (curAddr inst.n + z.val) = cur z) ∧
    (∀ (i : ℕ) (_hi : i < N) (z : Fin N), ord[i]? = some z → m (ordAddr inst.n + i) = z.val) := by
  subst hm
  have hN1 := hctx.hN_le
  have hlt_uv := List.mul_add_lt_sq u.isLt v.isLt
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hN1 hN1
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun z => ?_, fun z => ?_, fun z => ?_,
    fun i hi z hget => ?_⟩
  · have hlt_ab := List.mul_add_lt_sq a.isLt b.isLt
    rw [Function.update_of_ne (by wram_omega)]
    exact hrep.hcap a b
  · have hlt_ab := List.mul_add_lt_sq a.isLt b.isLt
    rw [Function.update_of_ne (by wram_omega)]
    exact hrep.hcost a b
  · unfold setArcFlow
    dsimp only
    by_cases heq : a = u ∧ b = v
    · rcases heq with ⟨rfl, rfl⟩
      simp
    · have hne : a.val * N + b.val ≠ u.val * N + v.val := fun h => heq (List.fin_mul_add_inj.mp h)
      rw [Function.update_of_ne (by omega), ite_eq_right heq]
      exact hrep.hflow a b
  · rw [Function.update_of_ne (by wram_omega)]
    exact hrep.hex z
  · rw [Function.update_of_ne (by wram_omega)]
    exact hrep.hpi z
  · rw [Function.update_of_ne (by wram_omega)]
    exact hrep.hcur z
  · rw [Function.update_of_ne (by wram_omega)]
    exact hrep.hord i hi z hget

private theorem satCellBranch_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u v : Fin N) (val : ℕ) (hval : val ≤ (scaledNetwork M).cap u v)
    (δ : ℕ) (hδ_bound : δ ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap) (isNeg : Bool)
    (hdiff : (val : ℤ) - (f.toFun u v : ℤ) = if isNeg then (δ : ℤ) else -(δ : ℤ))
    {x₁ x₂ : Data 38} (hrep : RefineMemRep inst.n N M f π cur ord x₁.mem)
    (hx₂_c : CtxInv inst x₂) (hx₂_n : x₂.regs rN = N) (hx₂_2n : x₂.regs rTwoN = x₁.regs rTwoN)
    (hx₂_e : x₂.regs rEps = x₁.regs rEps) (hx₂_ee : x₂.regs rEpsEnc = x₁.regs rEpsEnc)
    (hx₂_u : x₂.regs rU = u.val) (hx₂_v : x₂.regs rV = v.val) (hx₂_del : x₂.regs rDelta = δ)
    (hx₂_mem : x₂.mem = Function.update x₁.mem (flowAddr inst.n + (u.val * N + v.val)) val) :
    ∃ y, ExecWithin w
        (Code.branch (.eq rU rV) (ram[ rDelta ← rDelta ])
          (if isNeg then satCellNegEx else satCellPosEx)) x₂ y 48 ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = x₁.regs rTwoN ∧
      y.regs rEps = x₁.regs rEps ∧ y.regs rEpsEnc = x₁.regs rEpsEnc ∧
      y.regs rU = u.val ∧ y.regs rV = v.val ∧
      RefineMemRep inst.n N M (setArcFlow f u v val hval) π cur ord y.mem := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    satCellWriteFlow_mem inst M hctx u v hrep val hval hx₂_mem
  by_cases huv : u = v
  · subst huv
    refine ⟨x₂.set rDelta (x₂.regs rDelta),
      (ExecWithin.branch_pos (cond := .eq rU rV) (by simp [Cond.holds_eq, hx₂_u, hx₂_v])
        (ExecWithin.copy (d := rDelta) (s := rDelta))).mono (by omega),
      hx₂_c.set (by decide) _, by wram_simp [hx₂_n], by wram_simp [hx₂_2n],
      by wram_simp [hx₂_e], by wram_simp [hx₂_ee], by wram_simp [hx₂_u], by wram_simp [hx₂_v],
      ⟨h1, h2, h3, fun z => ?_, h5, h6, h7⟩⟩
    rw [Data.set_mem, h4 z, setArcFlow_excess]
    simp only [add_sub_cancel_right]
  · obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_u, hy_v, hy_rep⟩ :=
      satCellExUpdate_spec inst M hw hctx u v huv val hval δ hδ_bound isNeg hdiff
        hx₂_c hx₂_n hx₂_u hx₂_v hx₂_del h1 h2 h3 h4 h5 h6 h7
    refine ⟨y, (ExecWithin.branch_neg (cond := .eq rU rV)
        (by
          simp only [Cond.holds_eq, hx₂_u, hx₂_v]
          exact fun h => huv (Fin.ext h)) hy_ex).mono (by omega),
      hy_c, hy_n, hy_2n.trans hx₂_2n, hy_e.trans hx₂_e, hy_ee.trans hx₂_ee, hy_u, hy_v, hy_rep⟩

private theorem satCellNeg_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u v : Fin N) {x₁ : Data 38} (hx₁_c : CtxInv inst x₁)
    (hrep : RefineMemRep inst.n N M f π cur ord x₁.mem)
    (hx₁_n : x₁.regs rN = N) (hx₁_u : x₁.regs rU = u.val)
    (hx₁_v : x₁.regs rV = v.val) (hx₁_idx : x₁.regs rIdx = u.val * N + v.val) :
    ∃ y, ExecWithin w satCellNeg x₁ y 56 ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = x₁.regs rTwoN ∧
      y.regs rEps = x₁.regs rEps ∧ y.regs rEpsEnc = x₁.regs rEpsEnc ∧
      y.regs rU = u.val ∧ y.regs rV = v.val ∧
      RefineMemRep inst.n N M (setArcFlow f u v ((scaledNetwork M).cap u v) le_rfl)
        π cur ord y.mem := by
  obtain ⟨-, -, hf_cap, -, hf_fl, -, -⟩ := fits_arc_addrs inst hw hctx u v
  have hle_cap : f.toFun u v ≤ M.cap u v := f.le_cap u v
  have hcap_bound := hctx.hcap_bound u v
  have hf_sub : Fits w (M.cap u v - f.toFun u v) :=
    fits_val_of_ex_bound hw ((Nat.sub_le _ _).trans (by linarith only [hcap_bound]))
  have hpre : ∃ x₂, ExecWithin w satCellNegPre x₁ x₂ 6 ∧
      CtxInv inst x₂ ∧ x₂.regs rN = N ∧ x₂.regs rTwoN = x₁.regs rTwoN ∧
      x₂.regs rEps = x₁.regs rEps ∧ x₂.regs rEpsEnc = x₁.regs rEpsEnc ∧
      x₂.regs rU = u.val ∧ x₂.regs rV = v.val ∧
      x₂.regs rDelta = M.cap u v - f.toFun u v ∧
      x₂.mem = Function.update x₁.mem (flowAddr inst.n + (u.val * N + v.val)) (M.cap u v) := by
    wram_exec [satCellNegPre, hx₁_c.hbaseCap, hx₁_idx, hrep.hcap u v, hx₁_c.hbaseFlow,
      hrep.hflow u v, hf_cap, hf_fl, hf_sub]
    exact ⟨(((((hx₁_c.set (by decide) _).set (by decide) _).set (by decide) _).set
        (by decide) _).write_ge ((capAddr_le_flow inst.n).trans (Nat.le_add_right _ _)) _).set
        (by decide) _,
      by wram_simp [hx₁_n], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hx₁_u], by wram_simp [hx₁_v], by wram_simp, rfl⟩
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_n, hx₂_2n, hx₂_e, hx₂_ee, hx₂_u, hx₂_v, hx₂_del, hx₂_mem⟩ := hpre
  obtain ⟨y, hy_ex, hy_rest⟩ := satCellBranch_spec inst M hw hctx u v ((scaledNetwork M).cap u v)
    le_rfl (M.cap u v - f.toFun u v) ((Nat.sub_le _ _).trans hcap_bound) true
    (by
      simp only [↓reduceIte, scaledNetwork]
      omega)
    hrep hx₂_c hx₂_n hx₂_2n hx₂_e hx₂_ee hx₂_u hx₂_v hx₂_del hx₂_mem
  exact ⟨y, (hx₂_ex.seq (by simpa only [↓reduceIte] using hy_ex)).mono (by omega), hy_rest⟩

private theorem satCellPos_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u v : Fin N) {x₁ : Data 38} (hx₁_c : CtxInv inst x₁)
    (hrep : RefineMemRep inst.n N M f π cur ord x₁.mem)
    (hx₁_n : x₁.regs rN = N) (hx₁_u : x₁.regs rU = u.val)
    (hx₁_v : x₁.regs rV = v.val) (hx₁_idx : x₁.regs rIdx = u.val * N + v.val) :
    ∃ y, ExecWithin w satCellPos x₁ y 54 ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = x₁.regs rTwoN ∧
      y.regs rEps = x₁.regs rEps ∧ y.regs rEpsEnc = x₁.regs rEpsEnc ∧
      y.regs rU = u.val ∧ y.regs rV = v.val ∧
      RefineMemRep inst.n N M (setArcFlow f u v 0 (Nat.zero_le _)) π cur ord y.mem := by
  obtain ⟨-, -, -, -, hf_fl, -, -⟩ := fits_arc_addrs inst hw hctx u v
  have hpre : ∃ x₂, ExecWithin w satCellPosPre x₁ x₂ 3 ∧
      CtxInv inst x₂ ∧ x₂.regs rN = N ∧ x₂.regs rTwoN = x₁.regs rTwoN ∧
      x₂.regs rEps = x₁.regs rEps ∧ x₂.regs rEpsEnc = x₁.regs rEpsEnc ∧
      x₂.regs rU = u.val ∧ x₂.regs rV = v.val ∧ x₂.regs rDelta = f.toFun u v ∧
      x₂.mem = Function.update x₁.mem (flowAddr inst.n + (u.val * N + v.val)) 0 := by
    wram_exec [satCellPosPre, hx₁_c.hbaseFlow, hx₁_idx, hrep.hflow u v, hx₁_c.hcZero, hf_fl]
    exact ⟨((hx₁_c.set (by decide) _).set (by decide) _).write_ge
        ((capAddr_le_flow inst.n).trans (Nat.le_add_right _ _)) _,
      by wram_simp [hx₁_n], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hx₁_u], by wram_simp [hx₁_v], by wram_simp, rfl⟩
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_n, hx₂_2n, hx₂_e, hx₂_ee, hx₂_u, hx₂_v, hx₂_del, hx₂_mem⟩ := hpre
  obtain ⟨y, hy_ex, hy_rest⟩ := satCellBranch_spec inst M hw hctx u v 0 (Nat.zero_le _)
    (f.toFun u v) ((f.le_cap u v).trans (hctx.hcap_bound u v)) false
    (by
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega)
    hrep hx₂_c hx₂_n hx₂_2n hx₂_e hx₂_ee hx₂_u hx₂_v hx₂_del hx₂_mem
  exact ⟨y, (hx₂_ex.seq (by simpa only [Bool.false_eq_true, ↓reduceIte] using hy_ex)).mono
    (by omega), hy_rest⟩

private theorem satCellCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (hpi_abs : ∀ z, (π z).natAbs ≤ 6 * N * maxScaledCost M)
    (u v : Fin N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrV : x.regs rV = v.val) :
    ∃ y, ExecWithin w satCellCode x y 105 ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = x.regs rEpsEnc ∧
      y.regs rU = u.val ∧ y.regs rV = v.val ∧
      RefineMemRep inst.n N M (satUpdateArc M π f u v) π cur ord y.mem := by
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_mem, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_u, hx₁_v, hx₁_idx,
    hx₁_res, hx₁_exr⟩ := satCellCalc_spec inst M hw hctx hpi_abs u v hx hrep hrN hrU hrV
  set rc := reducedCost (scaledNetwork M) π u v
  have hx₁_rep : RefineMemRep inst.n N M f π cur ord x₁.mem := hx₁_mem.symm ▸ hrep
  by_cases hneg : rc < 0
  · have hex1 : x₁.regs rEx = 1 := by simpa [hneg] using hx₁_exr
    obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_u, hy_v, hy_rep⟩ :=
      satCellNeg_spec inst M hw hctx u v hx₁_c hx₁_rep hx₁_n hx₁_u hx₁_v hx₁_idx
    have hbr := ExecWithin.branch_pos (cond := .eq rEx cOne)
      (neg := Code.branch (.lt cZero Signed.result) satCellPos (ram[ rEx ← rEx ]))
      (by simp [Cond.holds_eq, hex1, hx₁_c.hcOne]) hy_ex
    have hsat_eq : satUpdateArc M π f u v =
        setArcFlow f u v ((scaledNetwork M).cap u v) le_rfl := by
      unfold satUpdateArc
      rw [ite_eq_left hneg]
    rw [hsat_eq]
    exact ⟨y, (hx₁_ex.seq hbr).mono (by omega), hy_c, hy_n, hy_2n.trans hx₁_2n,
      hy_e.trans hx₁_e, hy_ee.trans hx₁_ee, hy_u, hy_v, hy_rep⟩
  · have hex0 : x₁.regs rEx = 0 := by simpa [hneg] using hx₁_exr
    by_cases hpos : 0 < rc
    · have hres_pos : 0 < Signed.encode rc := by
        unfold Signed.encode
        have hne : rc ≠ 0 := by omega
        have hna : 1 ≤ rc.natAbs := Int.natAbs_pos.mpr hne
        rw [ite_eq_right hneg]
        omega
      obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_u, hy_v, hy_rep⟩ :=
        satCellPos_spec inst M hw hctx u v hx₁_c hx₁_rep hx₁_n hx₁_u hx₁_v hx₁_idx
      have hbr2 := ExecWithin.branch_pos (cond := .lt cZero Signed.result)
        (neg := ram[ rEx ← rEx ])
        (by
          simp only [Cond.holds_lt, hx₁_c.hcZero, hx₁_res]
          exact hres_pos) hy_ex
      have hbr1 := ExecWithin.branch_neg (cond := .eq rEx cOne) (pos := satCellNeg)
        (by simp [Cond.holds_eq, hex0, hx₁_c.hcOne]) hbr2
      have hsat_eq : satUpdateArc M π f u v = setArcFlow f u v 0 (Nat.zero_le _) := by
        unfold satUpdateArc
        rw [ite_eq_right hneg, ite_eq_left hpos]
      rw [hsat_eq]
      exact ⟨y, (hx₁_ex.seq hbr1).mono (by omega), hy_c, hy_n, hy_2n.trans hx₁_2n,
        hy_e.trans hx₁_e, hy_ee.trans hx₁_ee, hy_u, hy_v, hy_rep⟩
    · have hrc0 : rc = 0 := by omega
      have hres0 : x₁.regs Signed.result = 0 := by
        rw [hx₁_res, hrc0]
        rfl
      have hbr2 := ExecWithin.branch_neg (w := w) (x := x₁) (cond := .lt cZero Signed.result)
        (pos := satCellPos)
        (by
          simp only [Cond.holds_lt, hx₁_c.hcZero, hres0]
          omega)
        (ExecWithin.copy (d := rEx) (s := rEx))
      have hbr1 := ExecWithin.branch_neg (cond := .eq rEx cOne) (pos := satCellNeg)
        (by simp [Cond.holds_eq, hex0, hx₁_c.hcOne]) hbr2
      have hsat_eq : satUpdateArc M π f u v = f := by
        unfold satUpdateArc
        rw [ite_eq_right hneg, ite_eq_right hpos]
      rw [hsat_eq]
      refine ⟨x₁.set rEx (x₁.regs rEx), (hx₁_ex.seq hbr1).mono (by omega),
        hx₁_c.set (by decide) _, by wram_simp [hx₁_n], by wram_simp [hx₁_2n],
        by wram_simp [hx₁_e], by wram_simp [hx₁_ee], by wram_simp [hx₁_u], by wram_simp [hx₁_v],
        ?_⟩
      rw [Data.set_mem, hx₁_mem]
      exact hrep

/-- Partial saturation pseudoflow: saturated on all pairs `(a, b)` lexicographically before
`(ku, kv)`. -/
private def satPrefix {N : ℕ} (M : CostNetwork (Fin N) ℤ) (π : Fin N → ℤ)
    (f₀ : Pseudoflow (scaledNetwork M)) (ku kv : ℕ) : Pseudoflow (scaledNetwork M) where
  toFun a b :=
    if a.val < ku ∨ (a.val = ku ∧ b.val < kv) then (saturateNeg (scaledNetwork M) f₀ π).toFun a b
    else f₀.toFun a b
  le_cap a b := by
    split_ifs
    · exact (saturateNeg (scaledNetwork M) f₀ π).le_cap a b
    · exact f₀.le_cap a b

private theorem satUpdateArc_satPrefix (π : Fin N → ℤ)
    (f₀ : Pseudoflow (scaledNetwork M)) {ku kv : ℕ} (hku : ku < N) (hkv : kv < N) :
    satUpdateArc M π (satPrefix M π f₀ ku kv) ⟨ku, hku⟩ ⟨kv, hkv⟩ =
      satPrefix M π f₀ ku (kv + 1) := by
  apply pseudoflow_ext
  funext a b
  by_cases heq : a = ⟨ku, hku⟩ ∧ b = ⟨kv, hkv⟩
  · rcases heq with ⟨rfl, rfl⟩
    unfold satUpdateArc
    dsimp only
    split_ifs with h1 h2
    · simp [setArcFlow, satPrefix, saturateNeg, h1]
    · simp [setArcFlow, satPrefix, saturateNeg, h1, h2]
    · simp [satPrefix, saturateNeg, h1, h2]
  · have hne : ¬ (a.val = ku ∧ b.val = kv) := fun ⟨h1, h2⟩ => heq ⟨Fin.ext h1, Fin.ext h2⟩
    have hiff : (a.val < ku ∨ a.val = ku ∧ b.val < kv) ↔
        (a.val < ku ∨ a.val = ku ∧ b.val < kv + 1) := by omega
    unfold satUpdateArc
    dsimp only
    split_ifs with h1 h2
    · simp only [setArcFlow, ite_eq_right heq, satPrefix, hiff]
    · simp only [setArcFlow, ite_eq_right heq, satPrefix, hiff]
    · simp only [satPrefix, hiff]

theorem saturateCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ}
    (hpi_abs : ∀ z, (π₀ z).natAbs ≤ 6 * N * maxScaledCost M)
    {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = N) (hrTwoN : x.regs rTwoN = 2 * N)
    (hrep : WorkRep inst.n N M ⟨f₀.toFun, f₀.le_cap⟩ x.mem)
    (hpi : ∀ v : Fin N, x.mem (piAddr inst.n + v.val) = Signed.encode (π₀ v)) :
    ∃ y, ExecWithin w saturateCode x y (108 * N * N + 16 * N + 8) ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = x.regs rEpsEnc ∧
      RefineMemRep inst.n N M (saturateNeg (scaledNetwork M) (ofFlow f₀) π₀)
        π₀ (fun _ => 0) (List.finRange N) y.mem := by
  have hN1 := hctx.hN_le
  -- Phase 1: initialize `ex := 0`, `cur := 0`, `ord := [0, …, N - 1]`.
  have hidx0 := exec_zero_reg w hx rIdx
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_rep⟩ :=
    satInitLoop_spec inst M hw hctx (x := x.set rIdx 0) (hx.set (by decide) _)
      (by wram_simp [hrN]) (by wram_simp [hrTwoN]) (by simp) hrep hpi
  simp only [Data.set_regs_of_ne (by decide : rEps ≠ rIdx),
    Data.set_regs_of_ne (by decide : rEpsEnc ≠ rIdx)] at hx₁_e hx₁_ee
  -- Phase 2: nested `(u, v)` sweep saturating every arc with negative reduced cost.
  let OuterP (ku : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.regs rN = N ∧ s.regs rTwoN = 2 * N ∧
    s.regs rEps = x.regs rEps ∧ s.regs rEpsEnc = x.regs rEpsEnc ∧
    RefineMemRep inst.n N M (satPrefix M π₀ (ofFlow f₀) ku 0) π₀ (fun _ => 0) (List.finRange N)
      s.mem
  have hu0 := exec_zero_reg w hx₁_c rU
  have hpref0 : satPrefix M π₀ (ofFlow f₀) 0 0 = ofFlow f₀ := by
    apply pseudoflow_ext
    funext a b
    simp [satPrefix]
  have hprefN : satPrefix M π₀ (ofFlow f₀) N 0 = saturateNeg (scaledNetwork M) (ofFlow f₀) π₀ := by
    apply pseudoflow_ext
    funext a b
    simp [satPrefix]
  obtain ⟨y, hy_ex, hyc, hyn, hy2n, hye, hyee, hyrep⟩ :=
    exec_loop_count_zero w satOuterBody rU (108 * N + 4) OuterP (fun _ _ ⟨_, hn, _⟩ => hn)
    (fun ku s hult hku ⟨hsc, hsn, hs2n, hse, hsee, hsrep⟩ => by
      let InnerP (kv : ℕ) (t : Data 38) : Prop :=
        CtxInv inst t ∧ t.regs rN = N ∧ t.regs rTwoN = 2 * N ∧
        t.regs rEps = x.regs rEps ∧ t.regs rEpsEnc = x.regs rEpsEnc ∧ t.regs rU = ku ∧
        RefineMemRep inst.n N M (satPrefix M π₀ (ofFlow f₀) ku kv) π₀ (fun _ => 0) (List.finRange N)
          t.mem
      have hv0 := exec_zero_reg w hsc rV
      obtain ⟨t₁, ht₁_ex, ht₁_c, ht₁_n, ht₁_2n, ht₁_e, ht₁_ee, ht₁_u, ht₁_rep⟩ :=
        exec_loop_count_zero w satRowBody rV 106 InnerP (fun _ _ ⟨_, hn, _⟩ => hn)
        (fun kv t hvlt hkv ⟨htc, htn, ht2n, hte, htee, htu, htrep⟩ => by
          obtain ⟨t₁, ht₁_ex, ht₁_c, ht₁_n, ht₁_2n, ht₁_e, ht₁_ee, ht₁_u, ht₁_v, ht₁_rep⟩ :=
            satCellCode_spec inst M hw hctx hpi_abs ⟨ku, hult⟩ ⟨kv, hvlt⟩ htc htrep htn htu hkv
          rw [satUpdateArc_satPrefix M π₀ (ofFlow f₀) hult hvlt] at ht₁_rep
          have hinc := exec_inc_reg ht₁_c rV ht₁_v (fits_addr_of_le_2n hw (by omega))
          exact ⟨t₁.set rV (kv + 1), (ht₁_ex.seq hinc).mono (by omega),
            ⟨ht₁_c.set (by decide) _, by wram_simp [ht₁_n], by wram_simp [ht₁_2n.trans ht2n],
              by wram_simp [ht₁_e.trans hte], by wram_simp [ht₁_ee.trans htee],
              by wram_simp [ht₁_u], by simpa only [Data.set_mem] using ht₁_rep⟩, by wram_simp⟩)
        (x := s.set rV 0) (by simp)
        ⟨hsc.set (by decide) _, by wram_simp [hsn], by wram_simp [hs2n], by wram_simp [hse],
          by wram_simp [hsee], by wram_simp [hku], by simpa only [Data.set_mem] using hsrep⟩
      have hinc := exec_inc_reg ht₁_c rU ht₁_u (fits_addr_of_le_2n hw (by omega))
      have hpref_eq : satPrefix M π₀ (ofFlow f₀) ku N = satPrefix M π₀ (ofFlow f₀) (ku + 1) 0 := by
        apply pseudoflow_ext
        funext a b
        unfold satPrefix
        dsimp only
        have hb := b.isLt
        split_ifs <;> first | rfl | omega
      rw [hpref_eq] at ht₁_rep
      refine ⟨t₁.set rU (ku + 1), (hv0.seq (ht₁_ex.seq hinc)).mono ?_,
        ⟨ht₁_c.set (by decide) _, by wram_simp [ht₁_n], by wram_simp [ht₁_2n],
          by wram_simp [ht₁_e], by wram_simp [ht₁_ee], by simpa only [Data.set_mem] using ht₁_rep⟩,
        by wram_simp⟩
      ring_nf
      omega)
    (x := x₁.set rU 0) (by simp)
    ⟨hx₁_c.set (by decide) _, by wram_simp [hx₁_n], by wram_simp [hx₁_2n], by wram_simp [hx₁_e],
      by wram_simp [hx₁_ee], by simpa only [Data.set_mem, hpref0] using hx₁_rep⟩
  rw [hprefN] at hyrep
  refine ⟨y, (hidx0.seq (hx₁_ex.seq (hu0.seq hy_ex))).mono ?_,
    hyc, hyn, hy2n, hye, hyee, hyrep⟩
  ring_nf
  omega

end Saturate

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal
