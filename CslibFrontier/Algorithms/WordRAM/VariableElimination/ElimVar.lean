/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.VariableElimination.BuildEntries
public import CslibFrontier.Algorithms.WordRAM.VariableElimination.OutScope
public import CslibFrontier.Algorithms.WordRAM.VariableElimination.Partition
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Ring

/-!
# Single-Variable Elimination Step (`elimVarProg`)

Composes `partitionLive`, `filterNe`, `buildOutScope`, `buildOutEntries`, and `writeDesc`
to implement one exact-basis step of `eliminateVar`.

## Main definitions

* `Cslib.Algorithms.WordRAM.VariableElimination.HoldsElimState`: heap invariant for `ElimState`.
* `Cslib.Algorithms.WordRAM.VariableElimination.elimVarProg`: single-step elimination program.
-/

public section

namespace Cslib.Algorithms.WordRAM.VariableElimination

open Cslib.Logic.PL Cslib.Logic.PL.CSP
open Cslib.Algorithms.Lean.CSP
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-- Word-RAM representation `(remPtr, remLen, livePtr, liveLen)` of `ElimState`. -/
structure ElimStepState where
  /-- Field `scalar` of `ElimStepState`. -/
  scalar : ℕ
  /-- Field `livePtr` of `ElimStepState`. -/
  livePtr : ℕ
  /-- Field `liveLen` of `ElimStepState`. -/
  liveLen : ℕ
  /-- Field `remPtr` of `ElimStepState`. -/
  remPtr : ℕ
  /-- Field `remLen` of `ElimStepState`. -/
  remLen : ℕ

/-- Faithful five-word encoding of `ElimStepState`. -/
word_enc_structure encElimStepState : ElimStepState where
  scalar : wordWords, livePtr : wordWords, liveLen : wordWords, remPtr : wordWords,
  remLen : wordWords

instance : WordEncoding ElimStepState := ⟨5, encElimStepState⟩

/-- Arguments for running one bucket-elimination step on variable `x`. -/
structure ElimVarArgs where
  /-- Field `dom` of `ElimVarArgs`. -/
  dom : ℕ
  /-- Field `x` of `ElimVarArgs`. -/
  x : ℕ
  /-- Field `scalar` of `ElimVarArgs`. -/
  scalar : ℕ
  /-- Field `livePtr` of `ElimVarArgs`. -/
  livePtr : ℕ
  /-- Field `liveLen` of `ElimVarArgs`. -/
  liveLen : ℕ
  /-- Field `remPtr` of `ElimVarArgs`. -/
  remPtr : ℕ
  /-- Field `remLen` of `ElimVarArgs`. -/
  remLen : ℕ

/-- Faithful seven-word encoding of `ElimVarArgs`. -/
word_enc_structure encElimVarArgs : ElimVarArgs where
  dom : wordWords, x : wordWords, scalar : wordWords, livePtr : wordWords, liveLen : wordWords,
  remPtr : wordWords, remLen : wordWords

instance : WordEncoding ElimVarArgs := ⟨7, encElimVarArgs⟩

/-- Memory invariant matching `ElimStepState` to a pure `ElimState ℕ ℕ`. -/
@[expose] def HoldsElimState (st : ElimStepState) (es : ElimState ℕ ℕ) (s : Memory.State) : Prop :=
  0 < s.frontier ∧
  st.scalar = es.scalar ∧
  st.liveLen = es.live.length ∧
  st.remLen = es.remaining.length ∧
  HoldsFactorList st.livePtr es.live s ∧
  HoldsIn st.remPtr es.remaining s

/-- Execute a single `eliminateVar` bucket contraction on the Word-RAM heap. -/
def elimVarProg (args : ElimVarArgs) : Memory.Prog ElimStepState :=
  memScan ⟨args.x, args.remPtr, args.remLen⟩ >>= fun inRem =>
  if inRem = 0 then
    pure ⟨args.scalar, args.livePtr, args.liveLen, args.remPtr, args.remLen⟩
  else
    filterNe ⟨args.x, args.remPtr, args.remLen⟩ >>= fun remPair =>
    partitionLive ⟨args.x, args.livePtr, args.liveLen⟩ >>= fun part =>
    if part.bucketLen = 0 then
      pure ⟨args.scalar * args.dom, args.livePtr, args.liveLen, remPair.1, remPair.2⟩
    else
      buildOutScope ⟨args.x, part.bucketPtr, part.bucketLen⟩ >>= fun outPair =>
      buildOutEntries
        ⟨args.dom, args.x, outPair.1, outPair.2, part.bucketPtr, part.bucketLen⟩ >>=
        fun entPair =>
      writeDesc ⟨part.newLiveBuf, outPair.1, outPair.2, entPair.1, entPair.2⟩ >>= fun _ =>
      pure ⟨args.scalar, part.newLiveBuf, 1 + part.restLen, remPair.1, remPair.2⟩

/-- Heap frontier growth bound for one `eliminateVar` step. -/
abbrev stepMemDelta (R M SW d W : ℕ) : ℕ :=
  R + 4 + 8 * M + 2 * (M * SW) + (max 1 d) ^ W

/-- Fixed instruction/oracle cost bound for one `eliminateVar` step. -/
abbrev stepFixedCost (R M SW d W : ℕ) : ℕ :=
  12 + 3 * R + M * (8 + SW) + W + 4 * (max 1 d) ^ W

/-- Per-bucket-factor amortized cost bound for one `eliminateVar` step. -/
abbrev stepBucketUnitCost (SW d W : ℕ) : ℕ :=
  3 + SW * (4 + W) + (max 1 d) ^ W * (5 + SW * W)

attribute [local wram_arith] stepFixedCost stepMemDelta

theorem elimVarProg_spec {w : ℕ} {args : ElimVarArgs} {es : ElimState ℕ ℕ}
    {R M SW W B : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hes : HoldsElimState ⟨args.scalar, args.livePtr, args.liveLen, args.remPtr, args.remLen⟩ es s)
    (hM : es.live.length ≤ M) (hR : es.remaining.length ≤ R)
    (hSW : ∀ f ∈ es.live, f.scope.length ≤ SW)
    (hW : (stepStats args.dom args.x es).jointScopeVars ≤ W) (_hW_SW : W ≤ SW)
    (hcapB : max 1 args.dom * stateCap es ≤ B) (hB : Fits w B)
    (_h1 : Fits w 1) (_hpowSW : Fits w ((max 1 args.dom) ^ SW))
    (hfit_fr : Fits w (s.frontier + stepMemDelta R M SW args.dom W)) :
    let res := (Memory.spec 0).clientResult s (elimVarProg args)
    let s' := (Memory.spec 0).clientState s (elimVarProg args)
    let es' := elimVar args.dom args.x es
    let bk := (stepStats args.dom args.x es).bucketFactors
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (elimVarProg args)) ∧
      PreservesBelow s.frontier s s' ∧
      s'.frontier ≤ s.frontier + stepMemDelta R M SW args.dom W ∧
      HoldsElimState res es' s' ∧
      memoryCost (elimVarProg args) s ≤
        stepFixedCost R M SW args.dom W + bk * stepBucketUnitCost SW args.dom W := by
  obtain ⟨hs0, hsc_eq, hlive_len, hrem_len, hlive_h, hrem_h⟩ := hes
  dsimp only at hsc_eq hlive_len hrem_len hlive_h hrem_h ⊢
  -- Each stage's specification is read at the state the previous stages reach and turned into a
  -- framed triple above `s.frontier`; `FramedTriple.seq` composes them along the program.
  suffices hft : Memory.FramedTriple w s (elimVarProg args)
      (stepFixedCost R M SW args.dom W +
        (stepStats args.dom args.x es).bucketFactors * stepBucketUnitCost SW args.dom W)
      (Set.Ici s.frontier) fun res s' =>
        s'.frontier ≤ s.frontier + stepMemDelta R M SW args.dom W ∧
          HoldsElimState res (elimVar args.dom args.x es) s' by
    obtain ⟨hv, hc, hm, hfr, hH⟩ := framedTriple_iff_realization.mp hft
    exact ⟨hv, preservesBelow_of_modifies hm (.refl le_rfl), hfr, hH, hc⟩
  have hms := memScan_framed (w := w) ⟨args.x, args.remPtr, args.remLen⟩ hrem_h.2
    hrem_len.symm (hrem_len ▸ hrem_h.1)
  unfold elimVarProg
  by_cases hx : args.x ∈ es.remaining
  swap
  · rw [show elimVar args.dom args.x es = es by simp [elimVar, hx],
      show (stepStats args.dom args.x es).bucketFactors = 0 by simp [stepStats, hx]]
    framed_triple [ite_eq_right hx]
    wram_omega
  -- Copy the remaining variables other than `x`.
  have hfn := filterNe_spec (w := w) ⟨args.x, args.remPtr, args.remLen⟩ hwf hrem_h hrem_len.symm
    (by fits)
  dsimp only at hfn
  have hwf₁ := wellFormed_clientState hwf hfn.1
  set s₁ := (Memory.spec 0).clientState s (filterNe ⟨args.x, args.remPtr, args.remLen⟩)
  obtain ⟨hfn_val, hfn_fr, hfn_pres, -, hfn_len, hfn_holds⟩ := hfn
  have hft₁ := framedTriple_of_preservesBelow hfn_val hfn_pres
    (filterNe_cost ⟨args.x, args.remPtr, args.remLen⟩ s)
  -- Split the live factors into the bucket of `x` and the rest.
  have hpl := partitionLive_spec (w := w) (args := ⟨args.x, args.livePtr, args.liveLen⟩) hwf₁
    (hlive_h.mono_frontier hfn_pres) hlive_len.symm hSW
    (by fits [stepMemDelta])
  dsimp only at hpl
  have hwf₂ := wellFormed_clientState hwf₁ hpl.1
  set s₂ := (Memory.spec 0).clientState s₁ (partitionLive ⟨args.x, args.livePtr, args.liveLen⟩)
  set part := (Memory.spec 0).clientResult s₁ (partitionLive ⟨args.x, args.livePtr, args.liveLen⟩)
  set bucket := es.live.filter fun f => decide (args.x ∈ f.scope)
  set rest := es.live.filter fun f => decide (args.x ∉ f.scope)
  obtain ⟨hpl_val, hpl_fr, hpl_pres, -, hpl_rBuf, hpl_bLen, hpl_rLen, hpl_bH, -, hpl_rH, hpl_rD,
    hpl_cost⟩ := hpl
  have hft₂ := framedTriple_of_preservesBelow hpl_val
    (hpl_pres.mono_bound (F₁ := s.frontier) (by omega)) hpl_cost
  have hM_mul : args.liveLen * (8 + SW) ≤ M * (8 + SW) := Nat.mul_le_mul_right _ (by omega)
  have hbk_eq : (stepStats args.dom args.x es).bucketFactors = bucket.length := by
    simp only [stepStats, hx, ↓reduceIte]
    split
    · exact (List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp ‹_›)).symm
    · rfl
  rw [hbk_eq]
  by_cases hbk0 : bucket = []
  · have hpres_all : PreservesBelow s.frontier s s₂ := hfn_pres.trans_frontier hpl_pres
    rw [show elimVar args.dom args.x es =
        ⟨es.scalar * args.dom, es.live, es.remaining.filter fun v => decide (v ≠ args.x)⟩ by
      simp only [elimVar, hx, ↓reduceIte, bucket, List.isEmpty_iff.mpr hbk0, Nat.cast_id]]
    have hbl0 : part.bucketLen = 0 := by rw [hpl_bLen, hbk0]; rfl
    framed_triple [ite_eq_left hx]
    · exact ⟨by rw [hpl_fr]; wram_omega, by rw [hpl_fr]; omega,
        by dsimp only; rw [hsc_eq], hlive_len, hfn_len, hlive_h.mono_frontier hpres_all,
        hfn_holds.mono_frontier hpl_pres⟩
    · exact absurd hbl0 ‹_›
    · rw [Nat.max_self]
      wram_omega
  rw [show elimVar args.dom args.x es = ⟨es.scalar, elimBucketTable args.dom args.x bucket :: rest,
      es.remaining.filter fun v => decide (v ≠ args.x)⟩ by
    simp [elimVar, hx, bucket, rest, hbk0]]
  have hj_le : (bucketJointScope bucket).length ≤ W := by
    simpa [stepStats, hx, hbk0, bucket] using hW
  have hb_SW : ∀ f ∈ bucket, f.scope.length ≤ SW :=
    fun f hf => hSW f (List.mem_filter.mp hf).1
  have hbmul_le : part.bucketLen * SW ≤ M * SW :=
    Nat.mul_le_mul_right SW (hpl_bLen ▸ (List.length_filter_le _ _).trans hM)
  -- Materialize the output scope of the bucket.
  have hbos := buildOutScope_spec (w := w) (args := ⟨args.x, part.bucketPtr, part.bucketLen⟩)
    hwf₂ hpl_bH hpl_bLen.symm hb_SW ((List.length_filter_le _ _).trans hj_le)
    (by fits [stepMemDelta])
  dsimp only at hbos
  have hwf₃ := wellFormed_clientState hwf₂ hbos.1
  set s₃ := (Memory.spec 0).clientState s₂ (buildOutScope ⟨args.x, part.bucketPtr, part.bucketLen⟩)
  set outPair :=
    (Memory.spec 0).clientResult s₂ (buildOutScope ⟨args.x, part.bucketPtr, part.bucketLen⟩)
  obtain ⟨hbos_val, hbos_fr, hbos_pres, hbos_lo, hbos_len, hbos_holds, hbos_cost⟩ := hbos
  have hs2_le_s3 := hbos_pres.2.1
  have hft₃ := framedTriple_of_preservesBelow hbos_val
    (hbos_pres.mono_bound (F₁ := s.frontier) (by omega)) hbos_cost
  have hout_succ_le_W : outPair.2 + 1 ≤ W := by
    rw [hbos_len, length_bucketOutScope_add_one hbk0 fun f hf => by
      simpa using (List.mem_filter.mp hf).2]
    exact hj_le
  have hpow_out_le : (max 1 args.dom) ^ outPair.2 ≤ (max 1 args.dom) ^ W :=
    Nat.pow_le_pow_right (le_max_left 1 args.dom) (by omega)
  have hpow_joint_le : (max 1 args.dom) ^ outPair.2 * args.dom ≤ (max 1 args.dom) ^ W :=
    (Nat.mul_le_mul_left _ (le_max_right 1 args.dom)).trans
      (Nat.pow_le_pow_right (le_max_left 1 args.dom) hout_succ_le_W)
  -- Tabulate the summed-out bucket product over the output scope.
  have hboe := buildOutEntries_spec (w := w)
    (args := ⟨args.dom, args.x, outPair.1, outPair.2, part.bucketPtr, part.bucketLen⟩) hwf₃
    (by omega) hbos_holds rfl hbos_len.symm (hpl_bH.mono_frontier hbos_pres) hpl_bLen.symm hb_SW
    (by fits [stepMemDelta])
    ((Nat.mul_le_mul_left _ (bucket_prod_le_stateCap args.x es)).trans hcapB) hB
  dsimp only at hboe
  have hwf₄ := wellFormed_clientState hwf₃ hboe.1
  set s₄ := (Memory.spec 0).clientState s₃
    (buildOutEntries ⟨args.dom, args.x, outPair.1, outPair.2, part.bucketPtr, part.bucketLen⟩)
  set entPair := (Memory.spec 0).clientResult s₃
    (buildOutEntries ⟨args.dom, args.x, outPair.1, outPair.2, part.bucketPtr, part.bucketLen⟩)
  obtain ⟨hboe_val, hboe_pres, hboe_fr, hboe_lo, hboe_len, hboe_holds, hboe_cost⟩ := hboe
  have hs3_le_s4 := hboe_pres.2.1
  have hboe_c : 3 + outPair.2 + (max 1 args.dom) ^ outPair.2 *
      (3 + args.dom * (1 + part.bucketLen * (5 + SW * (outPair.2 + 1)))) ≤
        3 + W + (max 1 args.dom) ^ W * 3 + (max 1 args.dom) ^ W * 1 +
          bucket.length * ((max 1 args.dom) ^ W * (5 + SW * W)) := by
    have h1 : 3 + outPair.2 ≤ 3 + W := by omega
    have h2 : (max 1 args.dom) ^ outPair.2 * 3 ≤ (max 1 args.dom) ^ W * 3 :=
      Nat.mul_le_mul_right 3 hpow_out_le
    have h3 : (max 1 args.dom) ^ outPair.2 * args.dom * 1 ≤ (max 1 args.dom) ^ W * 1 :=
      Nat.mul_le_mul_right 1 hpow_joint_le
    have h4 : bucket.length * ((max 1 args.dom) ^ outPair.2 * args.dom *
        (5 + SW * (outPair.2 + 1))) ≤
        bucket.length * ((max 1 args.dom) ^ W * (5 + SW * W)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hpow_joint_le
        (Nat.add_le_add_left (Nat.mul_le_mul_left SW hout_succ_le_W) 5))
    calc _ = 3 + outPair.2 + (max 1 args.dom) ^ outPair.2 * 3 +
            (max 1 args.dom) ^ outPair.2 * args.dom * 1 +
            bucket.length * ((max 1 args.dom) ^ outPair.2 * args.dom *
              (5 + SW * (outPair.2 + 1))) := by
          rw [hpl_bLen]; ring
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4
  have hft₄ := framedTriple_of_preservesBelow hboe_val
    (hboe_pres.mono_bound (F₁ := s.frontier) (by omega)) (hboe_cost.trans hboe_c)
  -- Write the new factor's descriptor in front of the rest.
  let newTab := elimBucketTable args.dom args.x bucket
  obtain ⟨hwd_val, hs5_fr, -, hwd_pres, hwd_out, hnew_f, -, -⟩ := writeDesc_spec (w := w)
    (F := part.newLiveBuf) (f := newTab)
    ⟨part.newLiveBuf, outPair.1, outPair.2, entPair.1, entPair.2⟩ hwf₄ le_rfl
    (by dsimp only; omega) (Or.inr (by dsimp only; omega)) (Or.inr (by dsimp only; omega))
    hbos_len hboe_len
    (hbos_holds.mono_frontier hboe_pres) hboe_holds
  have hwd := writeDesc_framed (F := s.frontier) _ hwd_val (by dsimp only; omega)
  dsimp only at hs5_fr hwd_pres hwd_out hnew_f
  have hpres_25 : PreservesBelow s₁.frontier s₂
      ((Memory.spec 0).clientState s₄
        (writeDesc ⟨part.newLiveBuf, outPair.1, outPair.2, entPair.1, entPair.2⟩)) :=
    (hbos_pres.mono_bound (by omega)).trans ((hboe_pres.mono_bound (by omega)).trans
      (hwd_pres.mono_bound (by omega)))
  have hrest_s5 := hpl_rH.frame_outside hpl_rD hpres_25 fun a hlo hhi => by
    have hr_le : rest.length ≤ args.liveLen := (List.length_filter_le _ _).trans hlive_len.ge
    rw [hwd_out a (Or.inr hlo), hboe_pres.2.2 a (by omega)]
    exact hbos_pres.2.2 a (by omega)
  have hunit_split : part.bucketLen * (3 + 2 * SW + SW * (2 + W)) +
      bucket.length * ((max 1 args.dom) ^ W * (5 + SW * W)) =
      bucket.length * stepBucketUnitCost SW args.dom W := by
    rw [hpl_bLen]; dsimp only [stepBucketUnitCost]; ring
  have hbl_ne : part.bucketLen ≠ 0 :=
    fun h => hbk0 (List.length_eq_zero_iff.mp (hpl_bLen.symm.trans h))
  framed_triple [ite_eq_left hx, ite_eq_right hbl_ne]
  all_goals try wram_omega
  exact ⟨by wram_omega, by omega, hsc_eq,
    by rw [hpl_rLen, List.length_cons, Nat.add_comm], hfn_len, ⟨hnew_f, hrest_s5⟩,
    hfn_holds.mono_frontier (hpl_pres.trans hpres_25)⟩

private theorem elimVar_stages {w : ℕ} {d : ElimVarArgs} {es : ElimState ℕ ℕ} {R M SW W : ℕ}
    {s : Memory.State} (hmem : Memory.WellFormed w s)
    (hes : HoldsElimState ⟨d.scalar, d.livePtr, d.liveLen, d.remPtr, d.remLen⟩ es s)
    (hM : es.live.length ≤ M) (hR : es.remaining.length ≤ R)
    (hSW : ∀ f ∈ es.live, f.scope.length ≤ SW)
    (hfit : Fits w (s.frontier + stepMemDelta R M SW d.dom W)) :
    let s₁ := (Memory.spec 0).clientState s (filterNe ⟨d.x, d.remPtr, d.remLen⟩)
    let p := (Memory.spec 0).clientResult s₁ (partitionLive ⟨d.x, d.livePtr, d.liveLen⟩)
    let s₂ := (Memory.spec 0).clientState s₁ (partitionLive ⟨d.x, d.livePtr, d.liveLen⟩)
    let b := es.live.filter fun f => decide (d.x ∈ f.scope)
    let o := (Memory.spec 0).clientResult s₂ (buildOutScope ⟨d.x, p.bucketPtr, p.bucketLen⟩)
    let s₃ := (Memory.spec 0).clientState s₂ (buildOutScope ⟨d.x, p.bucketPtr, p.bucketLen⟩)
    s₁.frontier = s.frontier + d.remLen ∧ PreservesBelow s.frontier s s₁ ∧
      s₂.frontier = s₁.frontier + 4 + 8 * d.liveLen ∧ p.newLiveBuf = s₁.frontier + 4 * d.liveLen ∧
      p.bucketLen = b.length ∧ p.restLen = (es.live.filter fun f => decide (d.x ∉ f.scope)).length ∧
      HoldsFactorList p.bucketPtr b s₂ ∧ s₃.frontier ≤ s₂.frontier + 2 * (p.bucketLen * SW) ∧
      PreservesBelow s₂.frontier s₂ s₃ ∧ o.2 = (bucketOutScope d.x b).length ∧
      HoldsIn o.1 (bucketOutScope d.x b) s₃ := by
  obtain ⟨_, _, hlive_len, hrem_len, hlive_h, hrem_h⟩ := hes
  dsimp only at hlive_len hrem_len hlive_h hrem_h
  obtain ⟨hfn_val, hfn_fr, hfn_pres, _, _, _⟩ :=
    filterNe_spec (w := w) ⟨d.x, d.remPtr, d.remLen⟩ hmem hrem_h hrem_len.symm
      (hfit.of_le (by dsimp only [stepMemDelta]; omega))
  dsimp only at hfn_fr
  have hwf₁ := wellFormed_clientState hmem hfn_val
  obtain ⟨hpl_val, hpl_fr, _, _, hpl_rBuf, hpl_bLen, hpl_rLen, hpl_bH, _, _, _, _⟩ :=
    partitionLive_spec (w := w) (args := ⟨d.x, d.livePtr, d.liveLen⟩) hwf₁
      (hlive_h.mono_frontier hfn_pres) hlive_len.symm hSW
      (hfit.of_le (by rw [hfn_fr]; dsimp only [stepMemDelta]; omega))
  dsimp only at hpl_fr hpl_rBuf hpl_bLen hpl_rLen hpl_bH
  have hwf₂ := wellFormed_clientState hwf₁ hpl_val
  let p := (Memory.spec 0).clientResult
    ((Memory.spec 0).clientState s (filterNe ⟨d.x, d.remPtr, d.remLen⟩))
    (partitionLive ⟨d.x, d.livePtr, d.liveLen⟩)
  have hb_le_M : p.bucketLen ≤ M := by
    rw [hpl_bLen]; exact (List.length_filter_le _ _).trans hM
  obtain ⟨_, hbos_fr, hbos_pres, _, hbos_len, hbos_holds, _⟩ :=
    buildOutScope_spec (w := w) (args := ⟨d.x, p.bucketPtr, p.bucketLen⟩)
      hwf₂ hpl_bH hpl_bLen.symm (fun f hf => hSW f (List.mem_filter.mp hf).1) le_rfl
      (hfit.of_le (by
        have := Nat.mul_le_mul_right SW hb_le_M
        dsimp only [stepMemDelta]; rw [hpl_fr, hfn_fr]; omega))
  exact ⟨hfn_fr, hfn_pres, hpl_fr, hpl_rBuf, hpl_bLen, hpl_rLen, hpl_bH,
    hbos_fr, hbos_pres, hbos_len, hbos_holds⟩

theorem elimVarProg_realizes :
    Realizes .exact elimVarProg WordEncoding.encode WordEncoding.encode
      (fun w args s =>
        Fits w 1 ∧
        ∃ es R M SW W B,
          HoldsElimState
            ⟨args.scalar, args.livePtr, args.liveLen, args.remPtr, args.remLen⟩ es s ∧
          es.live.length ≤ M ∧
          es.remaining.length ≤ R ∧
          (∀ f ∈ es.live, f.scope.length ≤ SW) ∧
          (stepStats args.dom args.x es).jointScopeVars ≤ W ∧
          W ≤ SW ∧
          max 1 args.dom * stateCap es ≤ B ∧
          Fits w B ∧
          Fits w ((max 1 args.dom) ^ SW) ∧
          Fits w (s.frontier + stepMemDelta R M SW args.dom W))
      (fun _ _ => 0) := by
  unfold elimVarProg
  realize [memScan_realizes, filterNe_realizes, partitionLive_realizes,
    buildOutScope_realizes, buildOutEntries_realizes, writeDesc_realizes]
  all_goals
    obtain ⟨h1, es, R, M, SW, W, B, hes, hM, hR, hSW, hW, _, hcapB, hB, hpowSW, hfit_fr⟩ := h
    have hll : d.liveLen = es.live.length := hes.2.2.1
    have hrl : d.remLen = es.remaining.length := hes.2.2.2.1
    unfold stepMemDelta at hfit_fr
  · exact h1
  · have hrem : d.remPtr + es.remaining.length ≤ s.frontier := hes.2.2.2.2.2.1
    exact hfit_fr.of_le (by omega)
  · have hrem : d.remPtr + es.remaining.length ≤ s.frontier := hes.2.2.2.2.2.1
    exact hfit_fr.of_le (by omega)
  · rw [memScan_state]
    exact hfit_fr.of_le (by omega)
  · exact h1
  · obtain ⟨hfn_fr, _⟩ := elimVar_stages hmem hes hM hR hSW hfit_fr
    rw [memScan_state, hfn_fr]
    exact hfit_fr.of_le (by omega)
  · obtain ⟨_, hfn_pres, _⟩ := elimVar_stages hmem hes hM hR hSW hfit_fr
    rw [memScan_state]
    exact ⟨es.live, hll.symm, hes.2.2.2.2.1.mono_frontier hfn_pres⟩
  · have hsc : d.scalar = es.scalar := hes.2.1
    have hprod :=
      List.one_le_prod_of_one_le (l := es.live.map capFactor) (by simp [one_le_capFactor])
    unfold stateCap at hcapB
    rw [hsc, Nat.mul_comm]
    exact hB.of_le ((Nat.mul_le_mul (le_max_right 1 d.dom) (le_max_right 1 es.scalar)).trans
      ((Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))).trans hcapB))
  · exact h1
  · obtain ⟨hfn_fr, _, hpl_fr, _, hpl_bLen, _, hpl_bH, _⟩ :=
      elimVar_stages hmem hes hM hR hSW hfit_fr
    let bucket := es.live.filter fun f => decide (d.x ∈ f.scope)
    have hK_le : (bucket.flatMap FactorTable.scope).length ≤ M * SW :=
      (List.length_flatMap_le fun f hf => hSW f (List.mem_filter.mp hf).1).trans
        (Nat.mul_le_mul_right SW ((List.length_filter_le _ _).trans hM))
    rw [memScan_state]
    refine ⟨bucket, hpl_bLen.symm, hpl_bH, ?_⟩
    rw [hpl_fr, hfn_fr]
    exact hfit_fr.of_le (by omega)
  · obtain ⟨_, _, _, _, _, _, _, _, _, hbos_len, hbos_holds⟩ :=
      elimVar_stages hmem hes hM hR hSW hfit_fr
    rw [memScan_state]
    exact hbos_len ▸ hbos_holds.1
  · obtain ⟨hfn_fr, _, hpl_fr, _, hpl_bLen, _, _, hbos_fr, _, hbos_len, _⟩ :=
      elimVar_stages hmem hes hM hR hSW hfit_fr
    rw [memScan_state] at hc ⊢
    let bucket := es.live.filter fun f => decide (d.x ∈ f.scope)
    have hx : d.x ∈ es.remaining := by
      by_contra hnx
      exact absurd ((memScan_result (args := ⟨d.x, d.remPtr, d.remLen⟩) hes.2.2.2.2.2.2
        hrl.symm).trans (ite_eq_right hnx)) ‹_›
    have hbk_ne : bucket.isEmpty = false := Bool.eq_false_iff.mpr fun hb =>
      hc (hpl_bLen.trans (List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp hb)))
    have hj_le : (bucketJointScope bucket).length ≤ W := by
      simpa [stepStats, hx, hbk_ne, bucket] using hW
    have hb_le_M : ((Memory.spec 0).clientResult
        ((Memory.spec 0).clientState s (filterNe ⟨d.x, d.remPtr, d.remLen⟩))
        (partitionLive ⟨d.x, d.livePtr, d.liveLen⟩)).bucketLen ≤ M :=
      hpl_bLen ▸ (List.length_filter_le _ _).trans hM
    rw [hpl_fr, hfn_fr] at hbos_fr
    have hpow := Nat.pow_le_pow_right (le_max_left 1 d.dom)
      (hbos_len.trans_le ((List.length_filter_le _ _).trans hj_le))
    have hmul := Nat.mul_le_mul_right SW hb_le_M
    exact hfit_fr.of_le (by omega)
  · obtain ⟨_, _, _, _, hpl_bLen, _, hpl_bH, _, hbos_pres, _⟩ :=
      elimVar_stages hmem hes hM hR hSW hfit_fr
    rw [memScan_state]
    exact ⟨es.live.filter fun f => decide (d.x ∈ f.scope), B, SW, hpl_bLen.symm,
      hpl_bH.mono_frontier hbos_pres, fun f hf => hSW f (List.mem_filter.mp hf).1, hpowSW,
      (Nat.mul_le_mul_left _ (bucket_prod_le_stateCap d.x es)).trans hcapB, hB⟩
  · obtain ⟨hfn_fr, _, _, hpl_rBuf, _⟩ := elimVar_stages hmem hes hM hR hSW hfit_fr
    rw [memScan_state, hpl_rBuf, hfn_fr]
    exact hfit_fr.of_le (by omega)
  · obtain ⟨_, _, _, _, _, hpl_rLen, _⟩ := elimVar_stages hmem hes hM hR hSW hfit_fr
    rw [memScan_state, hpl_rLen]
    have hle := (List.length_filter_le (fun f => decide (d.x ∉ f.scope)) es.live).trans hM
    exact hfit_fr.of_le (by omega)

end Cslib.Algorithms.WordRAM.VariableElimination
