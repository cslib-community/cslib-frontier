/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Arborescence.Internal.EdmondsEntry
import CslibFrontier.Algorithms.WordRAM.Arborescence.Internal.FinEnumBridges
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega

/-!
# Out-arborescence transpose loader and `edmondsOutProg` entry (internal)

Implements matrix transposition (`transposeProg`) and `edmondsOutProg`, reusing `finishArbProg`
on the transposed graph and cost table, with `Realizes .exact` and `O(n³)` specifications.
-/

namespace Cslib.Algorithms.WordRAM.Arborescence.Internal

open Cslib.Algorithms.Lean.Arborescence
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.Signed

attribute [local wram_arith] wsSize curAdjBase curCostBase

private structure TransposeRowArgs where
  n : ℕ
  u : ℕ
  ws : ℕ

private word_enc_structure encTransposeRowArgs : TransposeRowArgs where
  n : wordWords, u : wordWords, ws : wordWords

private instance : WordEncoding TransposeRowArgs := ⟨3, encTransposeRowArgs⟩

private def transposeRowBody (q : TransposeRowArgs × ℕ) : Memory.Prog Unit := do
  let (env, col) := q
  let a ← Memory.read (3 + col * env.n + env.u)
  let c ← Memory.read (3 + env.n * env.n + col * env.n + env.u)
  Memory.write (curAdjBase env.ws env.n + env.u * env.n + col) a
  Memory.write (curCostBase env.ws env.n + env.u * env.n + col) c

private def transposeOuterBody (q : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((n, ws), u) := q
  let _ ← Memory.read 0
  forRangeProg transposeRowBody ⟨n, u, ws⟩ n

private def transposeProg (d : ℕ × ℕ) : Memory.Prog ℕ := do
  forRangeProg transposeOuterBody d d.1
  pure 0

private theorem transposeProg_realizes :
    Realizes .exact transposeProg pairWords wordWords
      (fun w d _ => WsFits w d.2 d.1 ∧ Fits w (3 + 2 * (d.1 * d.1))) (fun _ _ => 0) := by
  have hrowBody : Realizes .exact transposeRowBody WordEncoding.encode WordEncoding.encode
      (fun w (env, col) _ =>
        env.u < env.n ∧ col < env.n ∧ WsFits w env.ws env.n ∧ Fits w (3 + 2 * (env.n * env.n)))
      (fun _ _ => 0) := by
    unfold transposeRowBody
    realize
    all_goals
      obtain ⟨hu, hc, hws, hin⟩ := h
      first
      | exact hin.of_le (by nlinarith)
      | exact hws.of_le (by dsimp only [wsSize, curAdjBase, curCostBase]; nlinarith)
  have hrowLoop := realizes_forRangeProg_stateless hrowBody
    (fun _ _ => by prog_cost [transposeRowBody])
    (pre := fun w (env, cnt) _ =>
      cnt = env.n ∧ env.u < env.n ∧ WsFits w env.ws env.n ∧ Fits w (3 + 2 * (env.n * env.n)))
    fun _ env cnt _ _ ⟨hcnt, hu, hws, hin⟩ =>
      ⟨hws.of_le (by dsimp only [wsSize]; nlinarith), fun _ hc _ => ⟨hu, hcnt ▸ hc, hws, hin⟩⟩
  have houterBody : Realizes .exact transposeOuterBody WordEncoding.encode WordEncoding.encode
      (fun w ((n, ws), u) _ => u < n ∧ WsFits w ws n ∧ Fits w (3 + 2 * (n * n)))
      (fun _ _ => 0) := by
    unfold transposeOuterBody
    realize [hrowLoop]
    all_goals
      rcases h with ⟨hu, hws, hin⟩
      assumption
  have houterLoop := realizes_forRangeProg_stateless houterBody
    (fun _ _ => by prog_cost [transposeOuterBody])
    (pre := fun w ((n, ws), cnt) _ => cnt = n ∧ WsFits w ws n ∧ Fits w (3 + 2 * (n * n)))
    fun _ d cnt _ _ ⟨hcnt, hws, hin⟩ =>
      ⟨hws.of_le (by dsimp only [wsSize]; nlinarith), fun _ hu _ => ⟨hcnt ▸ hu, hws, hin⟩⟩
  unfold transposeProg
  realize [houterLoop]
  all_goals
    rcases h with ⟨hws, hin⟩
    assumption

private theorem fillTransposeRow_framed {w n ws : ℕ} (uFin : Fin n)
    (adj : Fin n → Fin n → Bool) (cost : Fin n → Fin n → ℤ) (s : Memory.State)
    (hws : WsFits w ws n) (hws_lo : 3 + 2 * (n * n) ≤ ws) (hf : ws + wsSize n ≤ s.frontier)
    (hadj_in : ∀ x y : Fin n, s.mem (3 + (x.val * n + y.val)) = if adj x y then 1 else 0)
    (hcost_in : ∀ x y : Fin n, s.mem (3 + n * n + (x.val * n + y.val)) = Signed.encode (cost x y))
    (hfit_c : ∀ x y : Fin n, Fits w (Signed.encode (cost x y))) :
    Memory.FramedTriple w s (forRangeProg transposeRowBody ⟨n, uFin.val, ws⟩ n) (4 * n)
      (Set.Ico (curAdjBase ws n + uFin.val * n) (curAdjBase ws n + uFin.val * n + n) ∪
        Set.Ico (curCostBase ws n + uFin.val * n) (curCostBase ws n + uFin.val * n + n))
      fun () sr' => sr'.frontier = s.frontier ∧
        ∀ col : Fin n,
          sr'.mem (curAdjBase ws n + uFin.val * n + col.val) = (if adj col uFin then 1 else 0) ∧
          sr'.mem (curCostBase ws n + uFin.val * n + col.val) = Signed.encode (cost col uFin) := by
  have h1 : Fits w 1 := hws.of_le (by wram_omega)
  have hu_lt := uFin.isLt
  refine forRangeProg_framed_triple
    (fun col sr => sr.frontier = s.frontier ∧ ∀ c0 : Fin n, c0.val < col →
      sr.mem (curAdjBase ws n + uFin.val * n + c0.val) = (if adj c0 uFin then 1 else 0) ∧
      sr.mem (curCostBase ws n + uFin.val * n + c0.val) = Signed.encode (cost c0 uFin))
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun col hcol sr ⟨hfr_r, hdone_r⟩ hmod => by
      set colFin : Fin n := ⟨col, hcol⟩
      have hlt_cu := List.mul_add_lt_sq colFin.isLt uFin.isLt
      have hlt_uc := List.mul_add_lt_sq uFin.isLt colFin.isLt
      dsimp only [colFin] at hlt_cu hlt_uc
      have ha_cu : sr.mem (3 + col * n + uFin.val) = if adj colFin uFin then 1 else 0 := by
        rw [hmod.2 _ (by omega) (by region_omega), Nat.add_assoc]
        exact hadj_in colFin uFin
      have hc_cu : sr.mem (3 + n * n + col * n + uFin.val) = Signed.encode (cost colFin uFin) := by
        rw [hmod.2 _ (by omega) (by region_omega), Nat.add_assoc]
        exact hcost_in colFin uFin
      have hfit_a : Fits w (sr.mem (3 + col * n + uFin.val)) := by
        rw [ha_cu]; split_ifs <;> first | exact h1 | exact fits_zero w
      have hfit_cv : Fits w (sr.mem (3 + n * n + col * n + uFin.val)) := hc_cu ▸ hfit_c colFin uFin
      unfold transposeRowBody
      framed_triple
      refine ⟨hfr_r, fun c0 hc0 => ?_⟩
      rcases eq_or_ne c0.val col with heq | hne
      · obtain rfl : c0 = colFin := Fin.ext heq
        dsimp only [colFin]
        simp (disch := wram_omega) only [Function.update_self, Function.update_of_ne]
        exact ⟨ha_cu, hc_cu⟩
      · have hlt_c0 := List.mul_add_lt_sq uFin.isLt c0.isLt
        obtain ⟨ha0, hc0'⟩ := hdone_r c0 (by omega)
        refine ⟨?_, ?_⟩ <;> simp (disch := wram_omega) only [Function.update_of_ne, ha0, hc0'])
    fun _ ⟨hfr, hdone⟩ _ => ⟨hfr, fun col => hdone col col.isLt⟩

private theorem transposeProg_framed {w n ws : ℕ}
    (adj : Fin n → Fin n → Bool) (cost : Fin n → Fin n → ℤ) (s₀ : Memory.State)
    (hws : WsFits w ws n) (hws_lo : 3 + 2 * (n * n) ≤ ws) (hf : ws + wsSize n ≤ s₀.frontier)
    (hadj_in : ∀ x y : Fin n, s₀.mem (3 + (x.val * n + y.val)) = if adj x y then 1 else 0)
    (hcost_in : ∀ x y : Fin n, s₀.mem (3 + n * n + (x.val * n + y.val)) = Signed.encode (cost x y))
    (hfit_c : ∀ x y : Fin n, Fits w (Signed.encode (cost x y))) :
    Memory.FramedTriple w s₀ (transposeProg (n, ws)) ((4 * n + 1) * n)
      (Set.Ico (curAdjBase ws n) (curCostBase ws n + n * n))
      fun _ s' => s'.frontier = s₀.frontier ∧
        (∀ u col : Fin n,
          s'.mem (curAdjBase ws n + u.val * n + col.val) = if adj col u then 1 else 0) ∧
        (∀ u col : Fin n,
          s'.mem (curCostBase ws n + u.val * n + col.val) = Signed.encode (cost col u)) := by
  have hloop : Memory.FramedTriple w s₀ (forRangeProg transposeOuterBody (n, ws) n)
      ((4 * n + 1) * n) (Set.Ico (curAdjBase ws n) (curCostBase ws n + n * n))
      fun () s' => s'.frontier = s₀.frontier ∧
        (∀ u col : Fin n,
          s'.mem (curAdjBase ws n + u.val * n + col.val) = if adj col u then 1 else 0) ∧
        (∀ u col : Fin n,
          s'.mem (curCostBase ws n + u.val * n + col.val) = Signed.encode (cost col u)) :=
    forRangeProg_framed_triple
      (fun m s => s.frontier = s₀.frontier ∧ ∀ u col : Fin n, u.val < m →
        s.mem (curAdjBase ws n + u.val * n + col.val) = (if adj col u then 1 else 0) ∧
        s.mem (curCostBase ws n + u.val * n + col.val) = Signed.encode (cost col u))
      ⟨rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
      (fun m hm s ⟨hfr, hdone_o⟩ hmod => by
        have hf_pos : 0 < s.frontier := by dsimp only [wsSize] at hf; nlinarith
        have hrow := fillTransposeRow_framed ⟨m, hm⟩ adj cost s hws hws_lo (hfr ▸ hf)
          (fun x y => by
            have := List.mul_add_lt_sq x.isLt y.isLt
            exact (hmod.2 _ (by omega) (by region_omega)).trans (hadj_in x y))
          (fun x y => by
            have := List.mul_add_lt_sq x.isLt y.isLt
            exact (hmod.2 _ (by omega) (by region_omega)).trans (hcost_in x y))
          hfit_c
        have hm_mul : m * n + n ≤ n * n := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right n (Nat.succ_le_of_lt hm)
        have hrow' := hrow.weaken (S := Set.Ico (curAdjBase ws n) (curCostBase ws n + n * n))
          (Q := fun () t => t.frontier = s₀.frontier ∧ ∀ u col : Fin n, u.val < m + 1 →
            t.mem (curAdjBase ws n + u.val * n + col.val) = (if adj col u then 1 else 0) ∧
            t.mem (curCostBase ws n + u.val * n + col.val) = Signed.encode (cost col u))
          (by region_omega) fun () t ⟨ht_fr, ht_row⟩ hmod_r => ⟨ht_fr.trans hfr, fun u0 c0 hu0 => by
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu0) with hlt | heq
            · have hlt_mul : u0.val * n + c0.val < m * n := by
                have := c0.isLt; have := Nat.mul_le_mul_right n hlt
                nlinarith [Nat.succ_mul u0.val n]
              have hlt_u0 := List.mul_add_lt_sq u0.isLt c0.isLt
              obtain ⟨ha0, hc0⟩ := hdone_o u0 c0 hlt
              exact ⟨(hmod_r.2 _ (by wram_omega) (by region_omega)).trans ha0,
                (hmod_r.2 _ (by wram_omega) (by region_omega)).trans hc0⟩
            · obtain rfl : u0 = ⟨m, hm⟩ := Fin.ext heq
              exact ht_row c0⟩
        unfold transposeOuterBody
        framed_triple)
      fun _ ⟨hfr, hdone⟩ _ => ⟨hfr, fun u col => (hdone u col u.isLt).1,
        fun u col => (hdone u col u.isLt).2⟩
  unfold transposeProg
  framed_triple
  exact clientState_width _ _ _ ▸ hloop.post

/-- Word-RAM entry program solving rooted minimum-cost spanning out-arborescence for `(n, root)`
by transposing the input matrices into the workspace and running `finishArbProg`. -/
public def edmondsOutProg (d : ℕ × ℕ) : Memory.Prog ℕ := do
  let n := Prod.fst d
  let r := Prod.snd d
  let ws ← Memory.allocDirty (wsSize n)
  let outAddr ← Memory.allocDirty (n + 1)
  let _ ← transposeProg (n, ws)
  finishArbProg ⟨n, r, ws, outAddr⟩

/-- Safety precondition for `edmondsOutProg`. -/
public def EdmondsOutProgSafe (w : ℕ) (d : ℕ × ℕ) (s₀ : Memory.State) : Prop :=
  let n := Prod.fst d
  let r := Prod.snd d
  let ws := s₀.frontier
  let outAddr := ws + wsSize n
  let s1 : Memory.State := ⟨s₀.mem, outAddr + (n + 1)⟩
  let s3 := (Memory.spec 0).clientState s1 (transposeProg (n, ws))
  Fits w (outAddr + (n + 1) + 8) ∧ r < n ∧
    Fits w (3 + 2 * (n * n)) ∧
    FinishArbSafe w ⟨n, r, ws, outAddr⟩ s3

public theorem edmondsOutProg_realizes :
    Realizes .exact edmondsOutProg pairWords wordWords EdmondsOutProgSafe (fun _ _ => 0) := by
  unfold edmondsOutProg
  realize [transposeProg_realizes, finishArbProg_realizes]
  all_goals
    obtain ⟨hfit, hr, hin, hfin⟩ := h
    first
    | exact hin
    | exact hfin
    | exact hfit.of_le (by dsimp only [wsSize]; nlinarith)

public theorem edmondsOutProg_spec {w M₀ : ℕ} (I : ArborescenceInput)
    (hM : ∀ u v, (I.cost u v).natAbs ≤ M₀) (hwb : Fits w (wordBound I.n M₀)) :
    let s₀ := Memory.State.init I.encode
    let d := (I.n, I.root.val)
    let outAddr := (Memory.spec 0).clientResult s₀ (edmondsOutProg d)
    let s' := (Memory.spec 0).clientState s₀ (edmondsOutProg d)
    EdmondsOutProgSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (edmondsOutProg d)) ∧
      memoryCost (edmondsOutProg d) s₀ ≤ 43 * I.n ^ 3 + 22 * I.n ^ 2 + 9 * I.n + 3 ∧
      outputList s'.mem outAddr = I.expectedOutParentList ∧
      Fits w (outAddr + I.expectedOutParentList.length) := by
  have h := finishArbEntry_spec I hM hwb
    (fun ws => transposeProg (I.n, ws))
    (fun u col => decide (I.digraph.Adj col u)) (fun u col => I.cost col u)
    I.expectedOutParentList 9 ((4 * I.n + 1) * I.n)
    (fun _ => Fits w (3 + 2 * (I.n * I.n)))
    (fun hws_eq hfit_top hmem_fits => by
      dsimp only
      set s₀ := Memory.State.init I.encode
      let ws := s₀.frontier
      let outAddr := ws + wsSize I.n
      let s1 : Memory.State := ⟨s₀.mem, outAddr + (I.n + 1)⟩
      have hws_fit : WsFits w ws I.n := hfit_top.of_le (by dsimp only [outAddr, ws]; omega)
      have hfit_c : ∀ x y : Fin I.n, Fits w (Signed.encode (I.cost x y)) := fun x y => by
        rw [← init_mem_encode_arb_cost I x y]
        exact hmem_fits _
      obtain ⟨hvh, hmc, _, hfr, hadj', hcost'⟩ := framedTriple_iff_realization.mp <|
        transposeProg_framed I.adj I.cost s1 hws_fit (by dsimp only [ws]; rw [hws_eq])
          (by dsimp only [s1, outAddr, ws]; omega)
          (fun x y => init_mem_encode_arb_adj I x y)
          (fun x y => init_mem_encode_arb_cost I x y)
          hfit_c
      exact ⟨hfit_top.of_le (by
          dsimp only [outAddr, ws, wsSize] at hws_eq ⊢; rw [hws_eq]; nlinarith),
        hvh, hmc, hfr, hadj', hcost'⟩)
    (fun u col => hM col u)
    (by
      have hmap_eq := edmondsOut_fin_map_eq I.digraph I.cost I.root
      unfold ArborescenceInput.expectedOutParentList
      revert hmap_eq
      cases edmondsTableAux I.root I.n (initAdjTable I.n fun u col => decide (I.digraph.Adj col u))
          (initCostTable I.n fun u col => I.cost col u) <;>
        cases edmondsOut I.digraph I.cost I.root <;> simp)
    (by ring)
  unfold edmondsOutProg
  obtain ⟨hfit_top, hSafe, hfin, hvh, hmc, hout, hfitOut⟩ := h
  exact ⟨⟨hfit_top, I.root.isLt, hSafe, hfin⟩, hvh, hmc, hout, hfitOut⟩

end Cslib.Algorithms.WordRAM.Arborescence.Internal
