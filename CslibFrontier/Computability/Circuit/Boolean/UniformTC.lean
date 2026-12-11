/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DLOGTIMEUniformNC.Basic
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC

import CslibFrontier.Computability.Circuit.Boolean.DLOGTIMEUniformNC.LogSpaceCert
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.Runs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith

/-!
# `L`-uniform `AC`, `AC[q]`, and `TC` hierarchies and `L`-uniform `TCⁱ ⊆ NCⁱ⁺¹`

Builds on `LogspaceUniformNC`, `LogspaceUniformAC` (`UniformDepth.lean`), `LogspaceUniformNCAll`
(`UniformNC.lean`), and `LogspaceUniformTC` / `LogspaceUniformACMod`
(`DLOGTIMEUniformNC.Basic`), proving the uniform basis embeddings, depth reductions, hierarchy
equalities, and strict constant-depth separations:
* `LogspaceUniformTC i ⊆ LogspaceUniformNC (i + 1)` and
  `LogspaceUniformACMod q i ⊆ LogspaceUniformNC (i + 1)` via the shared power-of-2 compiler
  (`DLOGTIMEUniformNC.Compiler`) and its deterministic logspace certificate
  (`DLOGTIMEUniformNC.LogSpaceCert`);
* `LogspaceUniformNC i ⊆ LogspaceUniformAC i ⊆ LogspaceUniformTC i` and
  `LogspaceUniformAC i ⊆ LogspaceUniformACMod q i` via a generic logspace operation-map transducer;
* `LogspaceUniformTC 0 ⊆ LogspaceUniformNC 1 ⊆ L`, `LogspaceUniformTCAll = LogspaceUniformNCAll`,
  `LogspaceUniformACModAll q = LogspaceUniformNCAll`, `LogspaceUniformAC 0 ⊊ LogspaceUniformTC 0`,
  and `LogspaceUniformAC 0 ⊊ LogspaceUniformACMod 2 0`.

## References

* [H. Vollmer, *Introduction to Circuit Complexity*, Chapter 4][Vollmer1999]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 6.7][AroraBarak09]
* [A. K. Chandra, L. Stockmeyer, U. Vishkin, *Constant depth reducibility*]
  [ChandraStockmeyerVishkin1984]
* [A. Borodin, *On Relating Time and Space to Size and Depth*][Borodin1977]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Complexity _root_.Turing _root_.Turing.MultiTapeTM
  _root_.Turing.MultiTapeTM.ComputableInSpace

namespace UniformTC

/-! ### Generic logspace operation-map transducer on unary-numbered gate lists -/

/-- State of the logspace query machine mapping unary operation numbers in a framed gate list. -/
private structure MapOpState where
  phase : ℕ
  pos : ℕ
  cnt : ℕ

private enc_structure encMapOpState : MapOpState where
  phase : encNat, pos : encNat, cnt : encNat

/-- Query machine transforming `frame (frame (encUnary k) ++ rest)` into
`frame (frame (encUnary (f k)) ++ rest)` for every gate in a framed gate list. -/
private def mapOpQueryMachine (f : ℕ → ℕ) : QueryMachine MapOpState where
  init := ⟨0, 0, 0⟩
  query s := if s.phase = 1 then s.pos + 4 * s.cnt + 1 else s.pos
  halted s := decide (s.phase = 5)
  finish _ := []
  emit p :=
    let s := p.1
    if s.phase = 2 then
      if 0 < s.cnt then [true, true, true, true] else [true, false]
    else if s.phase = 3 then
      if p.2.getD false then [true] else [false]
    else if s.phase = 4 then
      [p.2.getD false]
    else []
  next p :=
    let s := p.1
    if s.phase = 0 then
      if p.2.isSome then ⟨1, s.pos, 0⟩ else ⟨5, s.pos, 0⟩
    else if s.phase = 1 then
      if p.2.getD false then ⟨1, s.pos, s.cnt + 1⟩ else ⟨2, s.pos + 4 * s.cnt + 2, f s.cnt⟩
    else if s.phase = 2 then
      if 0 < s.cnt then ⟨2, s.pos, s.cnt - 1⟩ else ⟨3, s.pos, 0⟩
    else if s.phase = 3 then
      if p.2.getD false then ⟨4, s.pos + 1, 0⟩ else ⟨0, s.pos + 1, 0⟩
    else if s.phase = 4 then
      ⟨3, s.pos + 1, 0⟩
    else s

private theorem mapOpQM_query_inSpace (f : ℕ → ℕ) :
    ComputableInSpace (mapOpQueryMachine f).query encMapOpState encNat
      fun s => (encMapOpState s).length := by
  space [mapOpQueryMachine]

private theorem mapOpQM_halted_inSpace (f : ℕ → ℕ) :
    ComputableInSpace (mapOpQueryMachine f).halted encMapOpState encBool
      fun s => (encMapOpState s).length := by
  space [mapOpQueryMachine]

private theorem mapOpQM_finish_inSpace (f : ℕ → ℕ) :
    ComputableInSpace (mapOpQueryMachine f).finish encMapOpState encBits
      fun s => (encMapOpState s).length := by
  space [mapOpQueryMachine]

private theorem mapOpQM_emit_inSpace (f : ℕ → ℕ) :
    ComputableInSpace (mapOpQueryMachine f).emit (QueryMachine.encStateRead encMapOpState)
      encBits fun p => (QueryMachine.encStateRead encMapOpState p).length := by
  have hsingle : ComputableInSpace (fun p : MapOpState × Option Bool => [p.2.getD false])
      (QueryMachine.encStateRead encMapOpState) encBits
      fun p => (QueryMachine.encStateRead encMapOpState p).length :=
    (show ComputableInSpace
        (fun p : MapOpState × Option Bool => if p.2.getD false then [true] else [false])
        (QueryMachine.encStateRead encMapOpState) encBits _ by space).of_enc_eq fun p => by
      cases p.2.getD false <;> rfl
  space [mapOpQueryMachine]

private theorem mapOpQM_next_inSpace {f : ℕ → ℕ}
    (hf : ComputableInSpace f encNat encNat fun k => (encNat k).length) :
    ComputableInSpace (mapOpQueryMachine f).next (QueryMachine.encStateRead encMapOpState)
      encMapOpState fun p => (QueryMachine.encStateRead encMapOpState p).length := by
  space [mapOpQueryMachine]

private theorem frame_frame_encUnary_append (k : ℕ) (rest : List Bool) :
    delimit (delimit (encUnary k) ++ rest) =
      (List.replicate k [true, true, true, true]).flatten ++ [true, false] ++ delimit rest := by
  induction k with
  | zero =>
    simp only [encUnary_apply, List.replicate_zero, delimit_nil, delimit_cons,
      List.flatten_nil, List.nil_append, List.cons_append]
  | succ k ih =>
    rw [encUnary_apply, List.replicate_succ, delimit_cons, List.cons_append, List.cons_append,
      delimit_cons, delimit_cons, List.replicate_succ, List.flatten_cons]
    simp only [List.cons_append, List.nil_append]
    simpa only [encUnary_apply] using congrArg (fun l => true :: true :: true :: true :: l) ih

private theorem computableInLogSpace_mapGateList {σ₁ σ₂ : Signature} (φ : σ₁.Hom σ₂)
    {encOp₁ : σ₁.Op ↪ List Bool} {encOp₂ : σ₂.Op ↪ List Bool}
    (toNat₁ : σ₁.Op → ℕ) (f : ℕ → ℕ)
    (henc₁ : ∀ op, encOp₁ op = encUnary (toNat₁ op))
    (henc₂ : ∀ op, encOp₂ (φ op) = encUnary (f (toNat₁ op)))
    (hf_sp : ComputableInSpace f encNat encNat fun k => (encNat k).length)
    (hf_le : ∃ A B, ∀ k, f k ≤ A * k + B) :
    ComputableInLogSpace
      (fun gs : List (σ₁.Op × List ℕ) => gs.map fun g => (φ g.1, g.2))
      (encList (Circuit.encGate encOp₁)) (encList (Circuit.encGate encOp₂)) := by
  classical
  obtain ⟨A, B, hAB⟩ := hf_le
  let M := mapOpQueryMachine f
  let Bound (w : List Bool) (s : MapOpState) : Prop :=
    s.phase ≤ 5 ∧ s.pos ≤ w.length ∧ s.cnt ≤ (A + 1) * w.length + B
  have hrun_all (gs : List (σ₁.Op × List ℕ)) :
      ∃ T, QueryMachine.Runs M (encList (Circuit.encGate encOp₁) gs)
        ⟨0, 0, 0⟩ ⟨5, (encList (Circuit.encGate encOp₁) gs).length, 0⟩ T
        (encList (Circuit.encGate encOp₂) (gs.map fun g => (φ g.1, g.2)))
        (Bound (encList (Circuit.encGate encOp₁) gs)) := by
    let w := encList (Circuit.encGate encOp₁) gs
    have mkB {ph pos cnt : ℕ} (h1 : ph ≤ 5) (h2 : pos ≤ w.length)
        (h3 : cnt ≤ (A + 1) * w.length + B) : Bound w ⟨ph, pos, cnt⟩ := ⟨h1, h2, h3⟩
    have step {s s' out} := QueryMachine.Runs.step_of_emit (M := M) (w := w) (B := Bound w)
      (s := s) (s' := s') (out := out)
    have iter := QueryMachine.Runs.iterate (M := M) (w := w) (B := Bound w)
    have hprefix : ∀ (gs₁ gs₂ : List (σ₁.Op × List ℕ)), gs = gs₁ ++ gs₂ →
        ∃ T, QueryMachine.Runs M w ⟨0, 0, 0⟩ ⟨0, (encList (Circuit.encGate encOp₁) gs₁).length, 0⟩
          T (encList (Circuit.encGate encOp₂) (gs₁.map fun g => (φ g.1, g.2))) (Bound w) := by
      intro gs₁
      induction gs₁ using List.reverseRecOn with
      | nil =>
        intro _ _
        exact ⟨0, QueryMachine.Runs.refl (mkB (by omega) (by omega) (by omega))⟩
      | append_singleton gs₁ g ih =>
        intro gs₂ hsplit
        have hsplit' : gs = gs₁ ++ g :: gs₂ := by
          simpa only [List.append_assoc, List.singleton_append] using hsplit
        obtain ⟨T₁, hT₁⟩ := ih (g :: gs₂) hsplit'
        let pos0 := (encList (Circuit.encGate encOp₁) gs₁).length
        let k := toNat₁ g.1
        let rest := encList encNat g.2
        let gWord := Circuit.encGate encOp₁ g
        have hgWord : gWord = delimit (encUnary k) ++ rest := by
          change delimit (encOp₁ g.1) ++ encList encNat g.2 = _
          rw [henc₁]
        have hw_eq : w = encList (Circuit.encGate encOp₁) gs₁ ++ delimit gWord ++
            encList (Circuit.encGate encOp₁) gs₂ := by
          dsimp only [w]
          rw [hsplit', encList_append, encList_cons, List.append_assoc]
        have hpos_end_le : pos0 + (delimit gWord).length ≤ w.length := by
          dsimp only [pos0]
          rw [hw_eq, List.length_append, List.length_append]
          omega
        have hfg : (delimit gWord).length = 4 * k + 2 + (delimit rest).length := by
          rw [hgWord, frame_frame_encUnary_append, List.length_append, List.length_append,
            List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
          simp only [List.length_cons, List.length_nil]
          omega
        have hfk : f k ≤ (A + 1) * w.length + B := by
          have := hAB k
          nlinarith
        have hgate_bit {u : ℕ} (hu : u < (delimit gWord).length) :
            w[pos0 + u]? = (delimit gWord)[u]? := by
          dsimp only [pos0]
          rw [hw_eq, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hu]
        have hread1 {j : ℕ} (hj : j ≤ k) :
            M.read w ⟨1, pos0, j⟩ = some (decide (j < k)) := by
          change w[pos0 + 4 * j + 1]? = _
          have hlen_g : 2 * j < gWord.length := by
            rw [hgWord, List.length_append, length_delimit, encUnary_apply, List.length_replicate]
            omega
          have hlen_d : 2 * j < (delimit (encUnary k)).length := by
            rw [length_delimit, encUnary_apply, List.length_replicate]
            omega
          rw [Nat.add_assoc, hgate_bit (by omega), show 4 * j + 1 = 2 * (2 * j) + 1 by omega,
            getElem?_delimit_two_mul_add_one hlen_g, hgWord, List.getElem?_append_left hlen_d]
          by_cases hlt : j < k
          · simp only [hlt, decide_true]
            exact getElem?_delimit_two_mul (by simp [encUnary_apply, hlt])
          · have hjk : j = k := by omega
            subst hjk
            simp only [lt_irrefl, decide_false]
            rw [show 2 * k = 2 * (encUnary k).length by simp [encUnary_apply]]
            exact getElem?_delimit_two_mul_length (encUnary k)
        have hpos_lt : pos0 < w.length := by
          have : 1 ≤ (delimit gWord).length := by enc_len
          omega
        have hp0 := step (s := ⟨0, pos0, 0⟩) (s' := ⟨1, pos0, 0⟩) (out := []) rfl
          (by
            change M.next (⟨0, pos0, 0⟩, w[pos0]?) = _
            rw [List.getElem?_eq_getElem hpos_lt]
            simp [M, mapOpQueryMachine])
          (by simp [M, mapOpQueryMachine])
          (mkB (by omega) hpos_lt.le (by omega)) (mkB (by omega) hpos_lt.le (by omega))
        have hp1_loop := (iter (fun j => ⟨1, pos0, j⟩) (fun _ => []) k
          (fun j hj => mkB (by omega) hpos_lt.le (by nlinarith))
          (fun j hj => ⟨rfl, by
              rw [hread1 hj.le]
              simp [M, mapOpQueryMachine, hj],
            by simp [M, mapOpQueryMachine]⟩)).of_emit_eq (out' := []) (by simp)
        have hp1_end := step (s := ⟨1, pos0, k⟩) (s' := ⟨2, pos0 + 4 * k + 2, f k⟩) (out := []) rfl
          (by
            rw [hread1 le_rfl]
            simp [M, mapOpQueryMachine])
          (by simp [M, mapOpQueryMachine])
          (mkB (by omega) hpos_lt.le (by nlinarith)) (mkB (by omega) (by omega) hfk)
        have hp2_loop := iter (fun m => ⟨2, pos0 + 4 * k + 2, f k - m⟩)
          (fun _ => [true, true, true, true]) (f k)
          (fun m _ => mkB (by omega) (by omega) (by omega))
          (fun m hm => ⟨rfl, by simp [M, mapOpQueryMachine, show 0 < f k - m by omega, Nat.sub_sub],
            by simp [M, mapOpQueryMachine, show 0 < f k - m by omega]⟩)
        have hp2_end := step (s := ⟨2, pos0 + 4 * k + 2, f k - f k⟩)
          (s' := ⟨3, pos0 + 4 * k + 2, 0⟩) (out := [true, false]) rfl
          (by simp [M, mapOpQueryMachine]) (by simp [M, mapOpQueryMachine])
          (mkB (by omega) (by omega) (by omega)) (mkB (by omega) (by omega) (by omega))
        have hp34 : ∀ (bs : List Bool) (p0 : ℕ),
            (∀ u < (delimit bs).length, w[p0 + u]? = (delimit bs)[u]?) →
            p0 + (delimit bs).length ≤ w.length →
            ∃ T, QueryMachine.Runs M w ⟨3, p0, 0⟩ ⟨0, p0 + (delimit bs).length, 0⟩ T
              (delimit bs) (Bound w) := by
          intro bs
          induction bs with
          | nil =>
            intro p0 hbits hp0le
            have hr : M.read w ⟨3, p0, 0⟩ = some false := by
              simpa [M, mapOpQueryMachine, QueryMachine.read] using hbits 0 (by simp)
            have hp0_le : p0 + 1 ≤ w.length := by simpa using hp0le
            exact ⟨1, step rfl
              (by
                rw [hr]
                simp [M, mapOpQueryMachine])
              (by
                rw [hr]
                simp [M, mapOpQueryMachine])
              (mkB (by omega) (by omega) (by omega)) (mkB (by omega) (by omega) (by omega))⟩
          | cons b bs ih =>
            intro p0 hbits hp0le
            have hlen_f : (delimit (b :: bs)).length = 2 + (delimit bs).length := by
              simp only [length_delimit, List.length_cons]
              omega
            have hr3 : M.read w ⟨3, p0, 0⟩ = some true := by
              simpa [M, mapOpQueryMachine, QueryMachine.read] using hbits 0 (by omega)
            have hr4 : M.read w ⟨4, p0 + 1, 0⟩ = some b := by
              simpa [M, mapOpQueryMachine, QueryMachine.read] using hbits 1 (by omega)
            have hs3 := step (s := ⟨3, p0, 0⟩) (s' := ⟨4, p0 + 1, 0⟩) (out := [true]) rfl
              (by
                rw [hr3]
                simp [M, mapOpQueryMachine])
              (by
                rw [hr3]
                simp [M, mapOpQueryMachine])
              (mkB (by omega) (by omega) (by omega)) (mkB (by omega) (by omega) (by omega))
            have hs4 := step (s := ⟨4, p0 + 1, 0⟩) (s' := ⟨3, p0 + 2, 0⟩) (out := [b]) rfl
              (by simp [M, mapOpQueryMachine])
              (by
                rw [hr4]
                simp [M, mapOpQueryMachine])
              (mkB (by omega) (by omega) (by omega)) (mkB (by omega) (by omega) (by omega))
            obtain ⟨T', hT'⟩ := ih (p0 + 2) (fun u hu => by
              simpa [Nat.add_assoc, show 2 + u = u + 2 by omega] using hbits (u + 2) (by omega))
              (by omega)
            rw [show p0 + 2 + (delimit bs).length = p0 + (delimit (b :: bs)).length by omega] at hT'
            exact ⟨_, ((hs3.trans hs4).trans hT').of_emit_eq rfl⟩
        obtain ⟨T_34, hT_34⟩ := hp34 rest (pos0 + 4 * k + 2) (fun u hu => by
          have hlen_p : ((List.replicate k [true, true, true, true]).flatten ++
              [true, false]).length = 4 * k + 2 := by
            simp only [List.length_append, List.length_flatten, List.map_replicate,
              List.sum_replicate, smul_eq_mul, List.length_cons, List.length_nil]
            omega
          rw [show pos0 + 4 * k + 2 + u = pos0 + (4 * k + 2 + u) by omega, hgate_bit (by omega),
            hgWord, frame_frame_encUnary_append,
            List.getElem?_append_right (by omega), hlen_p, Nat.add_sub_cancel_left]) (by omega)
        have hpos_next : pos0 + 4 * k + 2 + (delimit rest).length =
            (encList (Circuit.encGate encOp₁) (gs₁ ++ [g])).length := by
          dsimp only [pos0]
          rw [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append]
          change _ = _ + (delimit gWord).length
          omega
        rw [hpos_next] at hT_34
        refine ⟨_, (hT₁.trans (((((hp0.trans hp1_loop).trans hp1_end).trans hp2_loop).trans
          hp2_end).trans hT_34)).of_emit_eq ?_⟩
        rw [List.map_append, List.map_singleton, encList_append, encList_cons, encList_nil,
          List.append_nil]
        congr 1
        simp only [List.nil_append, List.map_const', List.length_range, Circuit.encGate,
          encProd_apply, henc₂]
        rw [frame_frame_encUnary_append, List.append_assoc, List.append_nil]
    obtain ⟨T₁, hT₁⟩ := hprefix gs [] (by simp)
    have hhalt := step (s := ⟨0, w.length, 0⟩) (s' := ⟨5, w.length, 0⟩) (out := []) rfl
      (by
        change M.next (⟨0, w.length, 0⟩, w[w.length]?) = _
        rw [List.getElem?_eq_none le_rfl]
        simp [M, mapOpQueryMachine])
      (by simp [M, mapOpQueryMachine])
      (mkB (by omega) le_rfl (by omega)) (mkB (by omega) le_rfl (by omega))
    exact ⟨T₁ + 1, (hT₁.trans hhalt).of_emit_eq (List.append_nil _)⟩
  let time (gs : List (σ₁.Op × List ℕ)) : ℕ := (hrun_all gs).choose
  have hrun (gs : List (σ₁.Op × List ℕ)) := (hrun_all gs).choose_spec
  let C0 := Nat.size (A + B + 6) + 3
  refine M.computableInLogSpace (mapOpQM_query_inSpace f) (mapOpQM_next_inSpace hf_sp)
    (mapOpQM_emit_inSpace f) (mapOpQM_halted_inSpace f) (mapOpQM_finish_inSpace f) time
    (fun gs => by
      change M.halted (M.runFrom _ ⟨0, 0, 0⟩ (time gs)) = true
      rw [(hrun gs).run_eq]
      rfl)
    (fun gs t ht => (hrun gs).not_halted t ht)
    (fun gs => ((hrun gs).outputFrom_eq rfl).symm)
    ⟨16 * (C0 + 1), fun gs t ht => by
      obtain ⟨hph, hpos, hcnt⟩ := (hrun gs).bound t ht
      let s := M.run (encList (Circuit.encGate encOp₁) gs) t
      let N := (encList (Circuit.encGate encOp₁) gs).length
      have hlen {m : ℕ} (hm : m ≤ (A + B + 6) * (N + 1)) :
          (encNat m).length ≤ C0 * (Nat.log2 N + 1) :=
        length_encNat_le_of_le_mul_pow
          (show m ≤ (A + B + 6) * (N + 1) ^ 1 by simpa only [pow_one] using hm)
      have h1 := hlen (m := s.phase) (by change s.phase ≤ 5 at hph; nlinarith)
      have h2 := hlen (m := s.pos) (by change s.pos ≤ N at hpos; nlinarith)
      have h3 := hlen (m := s.cnt) (by change s.cnt ≤ (A + 1) * N + B at hcnt; nlinarith)
      change (encMapOpState s).length ≤ _
      rw [encMapOpState_apply]
      dsimp only [encMapOpStateFields]
      simp only [length_encProd]
      nlinarith⟩

private theorem computableInLogSpace_mapOpCircuit {σ₁ σ₂ : Signature} (φ : σ₁.Hom σ₂)
    {encOp₁ : σ₁.Op ↪ List Bool} {encOp₂ : σ₂.Op ↪ List Bool}
    (toNat₁ : σ₁.Op → ℕ) (f : ℕ → ℕ)
    (henc₁ : ∀ op, encOp₁ op = encUnary (toNat₁ op))
    (henc₂ : ∀ op, encOp₂ (φ op) = encUnary (f (toNat₁ op)))
    (hf_sp : ComputableInSpace f encNat encNat fun k => (encNat k).length)
    (hf_le : ∃ A B, ∀ k, f k ≤ A * k + B) :
    ComputableInLogSpace
      (fun c : Σ n, Circuit σ₁ n 1 => (⟨c.1, c.2.mapOp φ⟩ : Σ n, Circuit σ₂ n 1))
      (Circuit.encCircuit encOp₁ 1) (Circuit.encCircuit encOp₂ 1) := by
  have hunpack : ComputableInLogSpace
      (fun c : Σ n, Circuit σ₁ n 1 => (c.1, c.2.code))
      (Circuit.encCircuit encOp₁ 1) (encProd encUnary (Circuit.encCode encOp₁)) :=
    ComputableInLogSpace.of_eq fun _ => rfl
  have hn : ComputableInLogSpace (fun c : Σ n, Circuit σ₁ n 1 => c.1)
      (Circuit.encCircuit encOp₁ 1) encUnary :=
    (ComputableInLogSpace.fst encUnary (Circuit.encCode encOp₁)).comp hunpack
  have hcode : ComputableInLogSpace (fun c : Σ n, Circuit σ₁ n 1 => c.2.code)
      (Circuit.encCircuit encOp₁ 1) (Circuit.encCode encOp₁) :=
    (ComputableInLogSpace.snd encUnary (Circuit.encCode encOp₁)).comp hunpack
  have hgs : ComputableInLogSpace (fun c : Σ n, Circuit σ₁ n 1 => c.2.code.1)
      (Circuit.encCircuit encOp₁ 1) (encList (Circuit.encGate encOp₁)) :=
    (ComputableInLogSpace.fst (encList (Circuit.encGate encOp₁)) (encList encNat)).comp hcode
  have houts : ComputableInLogSpace (fun c : Σ n, Circuit σ₁ n 1 => c.2.code.2)
      (Circuit.encCircuit encOp₁ 1) (encList encNat) :=
    (ComputableInLogSpace.snd (encList (Circuit.encGate encOp₁)) (encList encNat)).comp hcode
  have hmapGs := (computableInLogSpace_mapGateList φ toNat₁ f henc₁ henc₂ hf_sp hf_le).comp hgs
  have hpair := ComputableInLogSpace.pair hn (ComputableInLogSpace.pair hmapGs houts)
  refine hpair.congr fun c => ?_
  change encProd encUnary (Circuit.encCode encOp₂) (c.1, (c.2.mapOp φ).code) = _
  rw [Circuit.code_mapOp]
  rfl

private def mapDeMorganToUnb (k : ℕ) : ℕ :=
  if k = 0 then 2 else if k = 1 then 1 else if k = 2 then 0 else if k = 3 then 5 else 6

private def mapUnbToExt (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k % 2 = 1 then 3 * ((k - 1) / 2) + 1 else 3 * ((k - 1) / 2) + 2

private theorem mapDeMorganToUnb_inSpace :
    ComputableInSpace mapDeMorganToUnb encNat encNat fun k => (encNat k).length := by
  space [mapDeMorganToUnb]

private theorem mapUnbToExt_inSpace :
    ComputableInSpace mapUnbToExt encNat encNat fun k => (encNat k).length := by
  space [mapUnbToExt]

private theorem computableInLogSpace_toExtCircuit :
    ComputableInLogSpace
      (fun c : Σ n, Circuit Unbounded.signature n 1 =>
        (⟨c.1, c.2.mapOp Unbounded.toExt⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      (Unbounded.encCircuit 1) (Unbounded.encExtCircuit 1) :=
  computableInLogSpace_mapOpCircuit Unbounded.toExt Unbounded.Op.toNat mapUnbToExt (fun _ => rfl)
    (fun op => by
      rcases op with _ | m | m
      · rfl
      · change encUnary (3 * m + 1) = encUnary (mapUnbToExt (2 * m + 1))
        congr 1
        dsimp only [mapUnbToExt]
        have hne : 2 * m + 1 ≠ 0 := by omega
        have hmod : (2 * m + 1) % 2 = 1 := by omega
        have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
        simp only [hne, hmod, hdiv, ↓reduceIte]
      · change encUnary (3 * m + 2) = encUnary (mapUnbToExt (2 * m + 2))
        congr 1
        dsimp only [mapUnbToExt]
        have hne : 2 * m + 2 ≠ 0 := by omega
        have hmod : (2 * m + 2) % 2 ≠ 1 := by omega
        have hdiv : (2 * m + 2 - 1) / 2 = m := by omega
        simp only [hne, hmod, hdiv, ↓reduceIte])
    mapUnbToExt_inSpace
    ⟨2, 2, fun k => by dsimp only [mapUnbToExt]; split_ifs <;> omega⟩

end UniformTC

/-! ### Union classes `LogspaceUniformTCAll` and `LogspaceUniformACModAll` -/

/-- **`L`-uniform `TC`**: the union `⋃ i, LogspaceUniformTC i`. -/
@[expose] def LogspaceUniformTCAll : Set (Language Bool) :=
  ⋃ i : ℕ, LogspaceUniformTC i

/-- **`L`-uniform `AC[q]`**: the union `⋃ i, LogspaceUniformACMod q i`. -/
@[expose] def LogspaceUniformACModAll (q : ℕ) : Set (Language Bool) :=
  ⋃ i : ℕ, LogspaceUniformACMod q i

/-- Membership characterization for `LogspaceUniformTCAll`. -/
theorem mem_LogspaceUniformTCAll {L : Language Bool} :
    L ∈ LogspaceUniformTCAll ↔ ∃ i, L ∈ LogspaceUniformTC i :=
  Set.mem_iUnion

/-- Membership characterization for `LogspaceUniformACModAll`. -/
theorem mem_LogspaceUniformACModAll {q : ℕ} {L : Language Bool} :
    L ∈ LogspaceUniformACModAll q ↔ ∃ i, L ∈ LogspaceUniformACMod q i :=
  Set.mem_iUnion

/-! ### Main uniform hierarchy inclusions, equalities, and separations -/

/-! #### Uniform basis embeddings -/

/-- **`L`-uniform `NCⁱ ⊆ ACⁱ`**: every `L`-uniform fan-in-2 De Morgan circuit family embeds
uniformly into the unbounded fan-in basis at the same depth. -/
theorem LogspaceUniformNC_subset_LogspaceUniformAC (i : ℕ) :
    LogspaceUniformNC i ⊆ LogspaceUniformAC i := by
  rintro L ⟨C, hgen, c, hC⟩
  have hmap : ComputableInLogSpace
      (fun c : Σ n, Circuit signature n 1 =>
        (⟨c.1, c.2.mapOp Unbounded.deMorganToUnbounded⟩ : Σ n, Circuit Unbounded.signature n 1))
      (encCircuit 1) (Unbounded.encCircuit 1) :=
    UniformTC.computableInLogSpace_mapOpCircuit Unbounded.deMorganToUnbounded Op.toNat
      UniformTC.mapDeMorganToUnb (fun _ => rfl)
      (fun op => by rcases op with (_ | _) | _ | _ | _ <;> rfl)
      UniformTC.mapDeMorganToUnb_inSpace
      ⟨0, 6, fun k => by dsimp only [UniformTC.mapDeMorganToUnb]; split_ifs <;> omega⟩
  refine ⟨fun n => (C n).mapOp Unbounded.deMorganToUnbounded, hmap.comp hgen, c,
    fun n => ⟨?_, ?_⟩⟩
  · intro x
    rw [Circuit.eval_mapOp (I := interpretation)]
    exact (hC n).1 x
  · rw [Circuit.depth_mapOp]
    exact (hC n).2

/-- **`L`-uniform `ACⁱ ⊆ TCⁱ`**: every `L`-uniform unbounded-fan-in circuit family embeds uniformly
into the majority-extended basis at the same depth. -/
theorem LogspaceUniformAC_subset_LogspaceUniformTC (i : ℕ) :
    LogspaceUniformAC i ⊆ LogspaceUniformTC i := by
  rintro L ⟨C, hgen, c, hC⟩
  refine ⟨fun n => (C n).mapOp Unbounded.toExt,
    UniformTC.computableInLogSpace_toExtCircuit.comp hgen, c, fun n => ⟨?_, ?_⟩⟩
  · intro x
    rw [Circuit.eval_mapOp (I := Unbounded.interpretation)]
    exact (hC n).1 x
  · rw [Circuit.depth_mapOp]
    exact (hC n).2

/-- **`L`-uniform `ACⁱ ⊆ ACⁱ[q]`**: every `L`-uniform unbounded-fan-in circuit family embeds
uniformly into the `MOD_q`-extended basis at the same depth. -/
theorem LogspaceUniformAC_subset_LogspaceUniformACMod (q i : ℕ) :
    LogspaceUniformAC i ⊆ LogspaceUniformACMod q i := by
  rintro L ⟨C, hgen, c, hC⟩
  refine ⟨fun n => (C n).mapOp Unbounded.toExt,
    UniformTC.computableInLogSpace_toExtCircuit.comp hgen, c, fun n => ⟨?_, ?_⟩⟩
  · intro x
    rw [Circuit.eval_mapOp (I := Unbounded.interpretation)]
    exact (hC n).1 x
  · rw [Circuit.depth_mapOp]
    exact (hC n).2

/-! #### Main uniform depth reductions: `TCⁱ ⊆ NCⁱ⁺¹` and `ACⁱ[q] ⊆ NCⁱ⁺¹` -/

/-- **`L`-uniform `TCⁱ ⊆ NCⁱ⁺¹`** [Vollmer1999, Chapter 4]
[ChandraStockmeyerVishkin1984]: every `L`-uniform majority circuit family of depth `O((log n)^i)`
compiles in deterministic logarithmic space into an equivalent fan-in-2 De Morgan circuit family
of depth `O((log n)^{i+1})`. -/
theorem LogspaceUniformTC_subset_LogspaceUniformNC_succ (i : ℕ) :
    LogspaceUniformTC i ⊆ LogspaceUniformNC (i + 1) :=
  DLOGTIMEUniformNC.LogspaceUniformDepthClass_ext_subset_LogspaceUniformNC_succ .maj i

/-- **`L`-uniform `TC⁰ ⊆ NC¹`**. -/
theorem LogspaceUniformTC_zero_subset_LogspaceUniformNC_one :
    LogspaceUniformTC 0 ⊆ LogspaceUniformNC 1 :=
  LogspaceUniformTC_subset_LogspaceUniformNC_succ 0

/-- **`L`-uniform `TC⁰ ⊆ L`**: every `L`-uniform constant-depth majority circuit family is decided
in deterministic logarithmic space (via `LogspaceUniformTC 0 ⊆ LogspaceUniformNC 1` and Borodin's
simulation `LogspaceUniformNC_one_subset_L`). -/
theorem LogspaceUniformTC_zero_subset_L : LogspaceUniformTC 0 ⊆ L encBits :=
  LogspaceUniformTC_zero_subset_LogspaceUniformNC_one.trans LogspaceUniformNC_one_subset_L

/-- **`L`-uniform `ACⁱ[q] ⊆ NCⁱ⁺¹`**: every `L`-uniform `MOD_q` circuit family of depth
`O((log n)^i)` compiles in deterministic logarithmic space into an equivalent fan-in-2 De Morgan
circuit family of depth `O((log n)^{i+1})`. (Moduli `q = 0, 1` are degenerate under `modGate q`;
the non-degenerate regime is `q ≥ 2`.) -/
theorem LogspaceUniformACMod_subset_LogspaceUniformNC_succ (q i : ℕ) :
    LogspaceUniformACMod q i ⊆ LogspaceUniformNC (i + 1) :=
  DLOGTIMEUniformNC.LogspaceUniformDepthClass_ext_subset_LogspaceUniformNC_succ (.mod q) i

/-! #### Hierarchy equalities -/

/-- **`L`-uniform `TC = NC`**: the `L`-uniform `TC` and `NC` hierarchies have the same union. -/
theorem LogspaceUniformTCAll_eq_LogspaceUniformNCAll :
    LogspaceUniformTCAll = LogspaceUniformNCAll := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun i => ?_
    exact (LogspaceUniformTC_subset_LogspaceUniformNC_succ i).trans
      (Set.subset_iUnion LogspaceUniformNC (i + 1))
  · refine Set.iUnion_subset fun i => ?_
    exact ((LogspaceUniformNC_subset_LogspaceUniformAC i).trans
      (LogspaceUniformAC_subset_LogspaceUniformTC i)).trans
      (Set.subset_iUnion LogspaceUniformTC i)

/-- **`L`-uniform `AC[q] = NC`**: for every modulus `q`, the `L`-uniform `AC[q]` and `NC`
hierarchies have the same union. -/
theorem LogspaceUniformACModAll_eq_LogspaceUniformNCAll (q : ℕ) :
    LogspaceUniformACModAll q = LogspaceUniformNCAll := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun i => ?_
    exact (LogspaceUniformACMod_subset_LogspaceUniformNC_succ q i).trans
      (Set.subset_iUnion LogspaceUniformNC (i + 1))
  · refine Set.iUnion_subset fun i => ?_
    exact ((LogspaceUniformNC_subset_LogspaceUniformAC i).trans
      (LogspaceUniformAC_subset_LogspaceUniformACMod q i)).trans
      (Set.subset_iUnion (LogspaceUniformACMod q) i)

/-! #### Concrete non-vacuity witnesses and strict constant-depth uniform separations -/

/-- **Majority lies in `L`-uniform `TC⁰`**: derived from `majority_mem_DLOGTIMEUniformTC0` via
`DLOGTIMEUniformTC_subset_LogspaceUniformTC`. -/
theorem majority_mem_LogspaceUniformTC_zero : Language.ofSlices majority ∈ LogspaceUniformTC 0 :=
  DLOGTIMEUniformTC_subset_LogspaceUniformTC 0
    (DLOGTIMEUniformTC_zero.symm ▸ majority_mem_DLOGTIMEUniformTC0)

/-- **Parity lies in `L`-uniform `AC⁰[2]`**: derived from `parity_mem_DLOGTIMEUniformACMod_two_zero`
via `DLOGTIMEUniformACMod_subset_LogspaceUniformACMod`. -/
theorem parity_mem_LogspaceUniformACMod_two_zero :
    Language.ofSlices parity ∈ LogspaceUniformACMod 2 0 :=
  DLOGTIMEUniformACMod_subset_LogspaceUniformACMod 2 0 parity_mem_DLOGTIMEUniformACMod_two_zero

/-- **`L`-uniform `AC⁰ ⊊ TC⁰`**: majority witnesses the strict separation of uniform `AC⁰`
from uniform `TC⁰` (via `majority_mem_LogspaceUniformTC_zero` and Furst–Saxe–Sipser / Håstad's
`majority_notMem_AC0`). -/
theorem LogspaceUniformAC_zero_ssubset_LogspaceUniformTC_zero :
    LogspaceUniformAC 0 ⊂ LogspaceUniformTC 0 :=
  (Set.ssubset_iff_of_subset (LogspaceUniformAC_subset_LogspaceUniformTC 0)).2
    ⟨Language.ofSlices majority, majority_mem_LogspaceUniformTC_zero,
      fun h => majority_notMem_AC0 (AC_zero ▸ LogspaceUniformDepthClass.subset_depthClass h)⟩

/-- **`L`-uniform `AC⁰ ⊊ AC⁰[2]`**: parity witnesses the strict separation of uniform `AC⁰`
from uniform `AC⁰[2]` (via `parity_mem_LogspaceUniformACMod_two_zero` and Håstad's
`parity_notMem_AC0`). -/
theorem LogspaceUniformAC_zero_ssubset_LogspaceUniformACMod_two_zero :
    LogspaceUniformAC 0 ⊂ LogspaceUniformACMod 2 0 :=
  (Set.ssubset_iff_of_subset (LogspaceUniformAC_subset_LogspaceUniformACMod 2 0)).2
    ⟨Language.ofSlices parity, parity_mem_LogspaceUniformACMod_two_zero,
      fun h => parity_notMem_AC0 (AC_zero ▸ LogspaceUniformDepthClass.subset_depthClass h)⟩

end Cslib.Circuits.Boolean
