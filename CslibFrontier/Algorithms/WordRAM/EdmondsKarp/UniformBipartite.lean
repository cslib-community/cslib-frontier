/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Core
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Spec
import CslibFrontier.Computability.WordRAM.Realization.ArrayFill
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Word-RAM programs for bipartite matching and König vertex cover

Uniform `Basis.exact` flat programs and `O((m + r + 1) ^ 5)` / `O((n + 1) ^ 5)` runtime bounds for
maximum bipartite matching with König minimum vertex cover (`exists_bipartiteMatching_program`) and
perfect matching decision (`exists_perfectMatching_program`) by reduction to `ekProg`.

## Main definitions

* `Cslib.Algorithms.WordRAM.EdmondsKarp.encodeBipartiteMatrix`, `encodeBipartiteInput`,
  `bmMatchAddr`, `bmCovLAddr`, `bmCovRAddr`: input encoding and output matching/cover addresses.

## Main results

* `Cslib.Algorithms.WordRAM.EdmondsKarp.exists_bipartiteMatching_program`,
  `Cslib.Algorithms.WordRAM.EdmondsKarp.exists_perfectMatching_program`: uniform exact-basis
  bipartite matching and perfect matching programs.

## References

* [Koenig1931]
* [CLRS2009]
-/

public section

namespace Cslib.Algorithms.WordRAM.EdmondsKarp

open Cslib.Algorithms.Lean.MaxFlow Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Uniform bipartite matching, König vertex cover, and perfect matching -/

section UniformBipartite

/-- Row-major `0`/`1` encoding of `G : Fin m × Fin r → Bool`. -/
@[expose] def encodeBipartiteMatrix {m r : ℕ} (G : Fin m × Fin r → Bool) : List ℕ :=
  (List.finRange m).flatMap fun u => (List.finRange r).map fun v => if G (u, v) then 1 else 0

/-- Word-RAM input `m :: r :: encodeBipartiteMatrix G`: left count at address `1`, right count at
`2`, and `G (u, v)` (`0` or `1`) at `3 + u * r + v`. -/
@[expose] def encodeBipartiteInput {m r : ℕ} (G : Fin m × Fin r → Bool) : List ℕ :=
  m :: r :: encodeBipartiteMatrix G

private abbrev bmNodes (m r : ℕ) : ℕ := 2 + (m + r)
private abbrev bmMatBase (m r : ℕ) : ℕ := 3 + m * r
private abbrev bmScrBase (m r : ℕ) : ℕ := bmMatBase m r + bmNodes m r * bmNodes m r
private abbrev bmCovLBase (m r : ℕ) : ℕ := bmScrBase m r + ekScratch (bmNodes m r)
private abbrev bmCovRBase (m r : ℕ) : ℕ := bmCovLBase m r + m
private abbrev bmScratch (m r : ℕ) : ℕ :=
  bmNodes m r * bmNodes m r + ekScratch (bmNodes m r) + m + r

/-- Output address of the matching indicator for `(u, v)` (`1` iff `(u, v) ∈ M`). -/
@[expose] def bmMatchAddr (m r u v : ℕ) : ℕ :=
  3 + m * r + (2 + (m + r)) * (2 + (m + r)) + (2 + u) * (2 + (m + r)) + (2 + m + v)

/-- Output address of the König left-cover indicator for `u` (`1` iff `u ∈ C.left`). -/
@[expose] def bmCovLAddr (m r u : ℕ) : ℕ :=
  3 + m * r + 2 * ((2 + (m + r)) * (2 + (m + r))) + 2 * (2 + (m + r)) + u

/-- Output address of the König right-cover indicator for `v` (`1` iff `v ∈ C.right`). -/
@[expose] def bmCovRAddr (m r v : ℕ) : ℕ :=
  3 + m * r + 2 * ((2 + (m + r)) * (2 + (m + r))) + 2 * (2 + (m + r)) + m + v

private abbrev bmWorkspace (m r : ℕ) : ℕ :=
  3 + m * r + 2 * ((2 + (m + r)) * (2 + (m + r))) + 2 * (2 + (m + r)) + m + r

private theorem length_encodeBipartiteMatrix {m r : ℕ} (G : Fin m × Fin r → Bool) :
    (encodeBipartiteMatrix G).length = m * r := by
  rw [encodeBipartiteMatrix,
    List.length_flatMap_of_forall_length_eq (k := r) (fun _ _ => by simp), List.length_finRange]

private theorem getElem_encodeBipartiteMatrix {m r : ℕ} (G : Fin m × Fin r → Bool)
    (u : Fin m) (v : Fin r) :
    (encodeBipartiteMatrix G)[u.val * r + v.val]'(by
      rw [length_encodeBipartiteMatrix]
      exact Nat.mul_comm r u.val ▸ Nat.mul_add_lt_mul_of_lt_of_lt u.isLt v.isLt) =
      if G (u, v) then 1 else 0 := by
  have hlen : ∀ x ∈ List.finRange m,
      ((List.finRange r).map fun w => if G (x, w) then 1 else 0).length = r := fun _ _ => by
    simp
  have hq := List.getElem?_flatMap_mul_add (List.finRange m)
    (fun x => (List.finRange r).map fun w => if G (x, w) then 1 else 0) r hlen
    (i := u.val) (j := v.val) (by simp [u.isLt]) v.isLt
  have hlt : u.val * r + v.val < (encodeBipartiteMatrix G).length := by
    rw [length_encodeBipartiteMatrix]
    exact Nat.mul_comm r u.val ▸ Nat.mul_add_lt_mul_of_lt_of_lt u.isLt v.isLt
  have h1 : (encodeBipartiteMatrix G)[u.val * r + v.val]? = some (if G (u, v) then 1 else 0) := by
    simpa [encodeBipartiteMatrix] using hq
  rw [List.getElem?_eq_getElem hlt] at h1
  exact Option.some.inj h1

private theorem bmInit_mem_edge {m r : ℕ} (G : Fin m × Fin r → Bool) (u : Fin m) (v : Fin r) :
    (Memory.State.init (encodeBipartiteInput G)).mem (3 + u.val * r + v.val) =
      if G (u, v) then 1 else 0 := by
  have hlt : u.val * r + v.val < (encodeBipartiteMatrix G).length := by
    rw [length_encodeBipartiteMatrix]
    exact Nat.mul_comm r u.val ▸ Nat.mul_add_lt_mul_of_lt_of_lt u.isLt v.isLt
  change (if 3 + u.val * r + v.val = 0 then (encodeBipartiteInput G).length
    else (encodeBipartiteInput G).getD (3 + u.val * r + v.val - 1) 0) = _
  rw [ite_eq_right (by omega), show 3 + u.val * r + v.val - 1 = (u.val * r + v.val) + 2 by omega]
  change (encodeBipartiteMatrix G).getD (u.val * r + v.val) 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact getElem_encodeBipartiteMatrix G u v

local macro "bm_omega" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [Fits, bmWorkspace, bmScratch, bmCovRAddr, bmCovLAddr, bmMatchAddr,
    bmCovRBase, bmCovLBase, bmScrBase, bmMatBase, bmNodes, ekScratch, CtxFits] at *
  first | omega | nlinarith))

attribute [local wram_arith] bmNodes bmMatBase bmScrBase bmCovLBase bmCovRBase bmScratch
  bmWorkspace ekScratch bmMatchAddr

private theorem inputFits_encodeBipartiteInput {m r w : ℕ} (G : Fin m × Fin r → Bool)
    (hw : Fits w (bmWorkspace m r)) : InputFits w (encodeBipartiteInput G) := by
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [encodeBipartiteInput, List.length_cons, length_encodeBipartiteMatrix]
    bm_omega
  · simp only [encodeBipartiteInput, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · bm_omega
    · bm_omega
    · simp only [encodeBipartiteMatrix, List.mem_flatMap, List.mem_map] at hx
      obtain ⟨_, _, _, _, rfl⟩ := hx
      split_ifs
      · bm_omega
      · exact fits_zero w

private def bmSrcBody (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit :=
  let ((m, r), u) := d
  Memory.write (bmMatBase m r + (2 + u)) 1

private def bmSnkBody (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit :=
  let ((m, r), v) := d
  Memory.write (bmMatBase m r + (2 + m + v) * bmNodes m r + 1) 1

private def bmEdgeInnerBody (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog Unit := do
  let (((m, r), u), v) := d
  let g ← Memory.read (3 + u * r + v)
  let cap := if g = 0 then 0 else 1
  Memory.write (bmMatBase m r + (2 + u) * bmNodes m r + (2 + m + v)) cap

private def bmEdgeOuterBody (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((m, r), u) := d
  let _ ← Memory.read 0
  forRangeProg bmEdgeInnerBody ((m, r), u) r

private def bmCovRBody (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((m, r), v) := d
  let nv := bmNodes m r
  let dv ← Memory.read (bmScrBase m r + nv * nv + (2 + m + v))
  let bit := if dv < nv then 1 else 0
  Memory.write (bmCovRBase m r + v) bit

private def bmCovLInnerBody (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog Unit := do
  let (((m, r), u), v) := d
  let nv := bmNodes m r
  let g ← Memory.read (3 + u * r + v)
  let dv ← Memory.read (bmScrBase m r + nv * nv + (2 + m + v))
  if g ≠ 0 ∧ dv = nv then
    Memory.write (bmCovLBase m r + u) 1
  else
    pure ()

private def bmCovLOuterBody (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((m, r), u) := d
  let nv := bmNodes m r
  let du ← Memory.read (bmScrBase m r + nv * nv + (2 + u))
  let bit := if du = nv then 1 else 0
  Memory.write (bmCovLBase m r + u) bit
  forRangeProg bmCovLInnerBody ((m, r), u) r

private def bmMain (d : ℕ × ℕ) : Memory.Prog ℕ := do
  let (m, r) := d
  let nv := bmNodes m r
  let _ ← Memory.alloc (bmScratch m r)
  fillConstProg (bmMatBase m r) 0 (nv * nv)
  forRangeProg bmSrcBody (m, r) m
  forRangeProg bmSnkBody (m, r) r
  forRangeProg bmEdgeOuterBody (m, r) m
  let res ← ekProg (⟨nv, bmMatBase m r, bmScrBase m r, 1⟩, (0, 1))
  forRangeProg bmCovRBody (m, r) r
  forRangeProg bmCovLOuterBody (m, r) m
  pure res

private def bmProg (_ : Unit) : Memory.Prog ℕ := do
  let m ← Memory.read 1
  let r ← Memory.read 2
  bmMain (m, r)

private def pmProg (_ : Unit) : Memory.Prog ℕ := do
  let m ← Memory.read 1
  let r ← Memory.read 2
  let res ← bmMain (m, r)
  if m = r ∧ res = m then pure 1 else pure 0

private theorem realizes_bmRange {body : (ℕ × ℕ) × ℕ → Memory.Prog Unit}
    {bound : ℕ × ℕ → ℕ}
    (hbody : Realizes .exact body WordEncoding.encode WordEncoding.encode
      (fun w ((m, r), i) _ => Fits w (bmWorkspace m r) ∧ i < bound (m, r)) (fun _ _ => 0))
    (hcost : ∀ d s, 1 ≤ memoryCost (body d) s) :
    Realizes .exact (fun (d, n) => forRangeProg body d n)
      WordEncoding.encode WordEncoding.encode
      (fun w ((m, r), cnt) _ => cnt = bound (m, r) ∧ Fits w (bmWorkspace m r)) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless hbody hcost
    fun _ _ _ _ _ ⟨hcnt, hw⟩ _ hi _ => ⟨hw, hcnt ▸ hi⟩

private theorem realizes_bmNestedRange
    {inner : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog Unit}
    {outer : (ℕ × ℕ) × ℕ → Memory.Prog Unit}
    (hinner : Realizes .exact inner WordEncoding.encode WordEncoding.encode
      (fun w (((m, r), u), v) _ => Fits w (bmWorkspace m r) ∧ u < m ∧ v < r) (fun _ _ => 0))
    (hinnerCost : ∀ d s, 1 ≤ memoryCost (inner d) s)
    (houter : Realizes .exact (fun (d, n) => forRangeProg inner d n)
        WordEncoding.encode WordEncoding.encode
        (fun w (((m, r), u), cnt) _ => cnt = r ∧ u < m ∧ Fits w (bmWorkspace m r))
        (fun _ _ => 0) →
      Realizes .exact outer WordEncoding.encode WordEncoding.encode
        (fun w ((m, r), u) _ => Fits w (bmWorkspace m r) ∧ u < m) (fun _ _ => 0))
    (houterCost : ∀ d s, 1 ≤ memoryCost (outer d) s) :
    Realizes .exact (fun (d, n) => forRangeProg outer d n)
      WordEncoding.encode WordEncoding.encode
      (fun w ((m, r), cnt) _ => cnt = m ∧ Fits w (bmWorkspace m r)) (fun _ _ => 0) :=
  realizes_bmRange (bound := Prod.fst)
    (houter (realizes_forRangeProg_stateless hinner hinnerCost
      fun _ _ _ _ _ ⟨hcnt, hu, hw⟩ _ hv _ => ⟨hw, hu, hcnt ▸ hv⟩))
    houterCost

private theorem bmEdgeOuterLoop_realizes :
    Realizes .exact (fun (d, n) => forRangeProg bmEdgeOuterBody d n)
      WordEncoding.encode WordEncoding.encode
      (fun w ((m, r), cnt) _ => cnt = m ∧ Fits w (bmWorkspace m r)) (fun _ _ => 0) :=
  realizes_bmNestedRange (inner := bmEdgeInnerBody) (outer := bmEdgeOuterBody)
    (by
      unfold bmEdgeInnerBody
      realize
      all_goals
        obtain ⟨hw, hu, hv⟩ := h
        have h1 : d.1.2 * d.1.1.2 + d.2 < d.1.1.1 * d.1.1.2 :=
          Nat.mul_comm d.1.1.2 d.1.2 ▸ Nat.mul_add_lt_mul_of_lt_of_lt hu hv
        have h2 : (2 + d.1.2) * (2 + (d.1.1.1 + d.1.1.2)) + (2 + d.1.1.1 + d.2) <
            (2 + (d.1.1.1 + d.1.1.2)) * (2 + (d.1.1.1 + d.1.1.2)) :=
          List.mul_add_lt_sq (by omega) (by omega)
        bm_omega)
    (fun _ _ => by prog_cost [bmEdgeInnerBody])
    (fun hinnerLoop => by
      unfold bmEdgeOuterBody
      realize [hinnerLoop]
      all_goals
        obtain ⟨hw, hu⟩ := h
        assumption)
    (fun _ _ => by prog_cost [bmEdgeOuterBody])

private theorem bmCovLOuterLoop_realizes :
    Realizes .exact (fun (d, n) => forRangeProg bmCovLOuterBody d n)
      WordEncoding.encode WordEncoding.encode
      (fun w ((m, r), cnt) _ => cnt = m ∧ Fits w (bmWorkspace m r)) (fun _ _ => 0) :=
  realizes_bmNestedRange (inner := bmCovLInnerBody) (outer := bmCovLOuterBody)
    (by
      unfold bmCovLInnerBody
      realize
      all_goals
        obtain ⟨hw, hu, hv⟩ := h
        have h1 : d.1.2 * d.1.1.2 + d.2 < d.1.1.1 * d.1.1.2 :=
          Nat.mul_comm d.1.1.2 d.1.2 ▸ Nat.mul_add_lt_mul_of_lt_of_lt hu hv
        bm_omega)
    (fun _ _ => by prog_cost [bmCovLInnerBody])
    (fun hinnerLoop => by
      unfold bmCovLOuterBody
      realize [hinnerLoop]
      all_goals
        obtain ⟨hw, hu⟩ := h
        bm_omega)
    (fun _ _ => by prog_cost [bmCovLOuterBody])

private theorem bmMain_realizes :
    Realizes .exact bmMain (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (bmWorkspace d.1 d.2) ∧ Fits w (ekBound (2 + (d.1 + d.2)) 1))
      (fun _ _ => 0) := by
  have hsrcLoop := realizes_bmRange (body := bmSrcBody) (bound := Prod.fst)
    (by
      unfold bmSrcBody
      realize
      all_goals
        obtain ⟨hw, hu⟩ := h
        bm_omega)
    (fun _ _ => by prog_cost [bmSrcBody])
  have hsnkLoop := realizes_bmRange (body := bmSnkBody) (bound := Prod.snd)
    (by
      unfold bmSnkBody
      realize
      all_goals
        obtain ⟨hw, hv⟩ := h
        have h1 : (2 + d.1.1 + d.2) * (2 + (d.1.1 + d.1.2)) + 1 <
            (2 + (d.1.1 + d.1.2)) * (2 + (d.1.1 + d.1.2)) :=
          List.mul_add_lt_sq (by omega) (by omega)
        bm_omega)
    (fun _ _ => by prog_cost [bmSnkBody])
  have hcovRLoop := realizes_bmRange (body := bmCovRBody) (bound := Prod.snd)
    (by
      unfold bmCovRBody
      realize
      all_goals
        obtain ⟨hw, hv⟩ := h
        bm_omega)
    (fun _ _ => by prog_cost [bmCovRBody])
  unfold bmMain
  realize [realizes_fillConstProg_of_fits, hsrcLoop, hsnkLoop, bmEdgeOuterLoop_realizes,
    ekProg_realizes, hcovRLoop, bmCovLOuterLoop_realizes]
  all_goals
    obtain ⟨hw, hwB⟩ := h
    bm_omega

private theorem bmProg_realizes :
    Realizes .exact bmProg (WordEncoding.encode (α := Unit)) (WordEncoding.encode (α := ℕ))
      (fun w _ st => Fits w (bmWorkspace (st.mem 1) (st.mem 2)) ∧
        Fits w (ekBound (2 + (st.mem 1 + st.mem 2)) 1)) (fun _ _ => 0) := by
  unfold bmProg
  realize [bmMain_realizes]
  all_goals
    obtain ⟨hw, hwB⟩ := h
    bm_omega

private theorem pmProg_realizes :
    Realizes .exact pmProg (WordEncoding.encode (α := Unit)) (WordEncoding.encode (α := ℕ))
      (fun w _ st => Fits w (bmWorkspace (st.mem 1) (st.mem 2)) ∧
        Fits w (ekBound (2 + (st.mem 1 + st.mem 2)) 1)) (fun _ _ => 0) := by
  unfold pmProg
  realize [bmMain_realizes]
  all_goals
    obtain ⟨hw, hwB⟩ := h
    bm_omega

private theorem bmCost_le (m r : ℕ) :
    (bmScratch m r + 1) + (bmNodes m r * bmNodes m r + m + r + (1 + 2 * r) * m +
      ekCost (bmNodes m r) + 2 * r + (2 + 3 * r) * m) ≤ 5200 * (m + r + 1) ^ 5 := by
  set k := m + r + 1
  have hek := Internal.ekCost_three_mul_le (nv := bmNodes m r) (k := k) (by
    dsimp only [bmNodes, k]
    omega)
  dsimp only [bmScratch, bmNodes, ekScratch]
  have hk2 : k ^ 2 ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hk1 : 1 ≤ k ^ 5 := Nat.one_le_pow _ _ (by omega)
  have hmr : m * r ≤ k ^ 2 := by
    dsimp only [k]
    nlinarith
  have hnv2 : (2 + (m + r)) * (2 + (m + r)) ≤ 9 * k ^ 2 := by
    dsimp only [k]
    nlinarith
  nlinarith

private theorem bipartiteFinEquiv_val {m r : ℕ} :
    (bipartiteFinEquiv m r .source).val = 0 ∧
    (bipartiteFinEquiv m r .sink).val = 1 ∧
    (∀ u : Fin m, (bipartiteFinEquiv m r (.left u)).val = 2 + u.val) ∧
    (∀ v : Fin r, (bipartiteFinEquiv m r (.right v)).val = 2 + m + v.val) := by
  refine ⟨rfl, rfl, fun u => ?_, fun v => ?_⟩
  · simp [bipartiteFinEquiv, bipartiteVertexEquiv]
  · simp [bipartiteFinEquiv, bipartiteVertexEquiv]
    omega

private def bmBuildProg (m r : ℕ) : Memory.Prog Unit := do
  fillConstProg (bmMatBase m r) 0 (bmNodes m r * bmNodes m r)
  forRangeProg bmSrcBody (m, r) m
  forRangeProg bmSnkBody (m, r) r
  forRangeProg bmEdgeOuterBody (m, r) m

private def bmCapF (m r : ℕ) (E : ℕ → ℕ → ℕ) (k₁ k₂ ku kv x y : ℕ) : ℕ :=
  if (x = 0 ∧ 2 ≤ y ∧ y < 2 + k₁) ∨ (2 + m ≤ x ∧ x < 2 + m + k₂ ∧ y = 1) then 1
  else if (2 ≤ x ∧ x < 2 + ku ∧ 2 + m ≤ y ∧ y < 2 + m + r) ∨
      (x = 2 + ku ∧ 2 + m ≤ y ∧ y < 2 + m + kv) then E (x - 2) (y - (2 + m))
  else 0

private abbrev BmMatInv (m r : ℕ) (E : ℕ → ℕ → ℕ) (fr k₁ k₂ ku kv : ℕ) (t : Memory.State) : Prop :=
  t.frontier = fr ∧ ∀ x y : Fin (bmNodes m r),
    t.mem (bmMatBase m r + x.val * bmNodes m r + y.val) = bmCapF m r E k₁ k₂ ku kv x.val y.val

private theorem bmEdgeLoop_spec {w m r : ℕ} {st t3 : Memory.State}
    (hfr : bmWorkspace m r ≤ st.frontier) (hw : Fits w (bmWorkspace m r))
    (hI3 : BmMatInv m r (fun u v => if st.mem (3 + u * r + v) = 0 then 0 else 1)
      st.frontier m r 0 0 t3)
    (hmod3 : Memory.Modifies (Set.Ico (bmMatBase m r) (bmScrBase m r)) st t3) :
    Memory.FramedTriple w t3 (forRangeProg bmEdgeOuterBody (m, r) m) ((1 + 2 * r) * m)
      (Set.Ico (bmMatBase m r) (bmScrBase m r))
      (fun () t => BmMatInv m r (fun u v => if st.mem (3 + u * r + v) = 0 then 0 else 1)
        st.frontier m r m 0 t) := by
  let S := Set.Ico (bmMatBase m r) (bmScrBase m r)
  let E (u v : ℕ) := if st.mem (3 + u * r + v) = 0 then 0 else 1
  exact forRangeProg_framed_triple (fun ku t => BmMatInv m r E st.frontier m r ku 0 t) hI3
    (fun ku hku t ⟨ht_fr, ht_mat⟩ hmod_o => by
      have hmod_all := hmod3.trans hmod_o
      have hinner : Memory.FramedTriple w t (forRangeProg bmEdgeInnerBody ((m, r), ku) r)
          (2 * r) S (fun () t' => BmMatInv m r E st.frontier m r (ku + 1) 0 t') :=
        forRangeProg_framed_triple (fun kv t' => BmMatInv m r E st.frontier m r ku kv t')
          ⟨ht_fr, ht_mat⟩
          (fun kv hkv t' ⟨ht'_fr, ht'_mat⟩ hmod_i => by
            have hlt : ku * r + kv < m * r :=
              Nat.mul_comm r ku ▸ Nat.mul_add_lt_mul_of_lt_of_lt hku hkv
            have hsq : (2 + ku) * bmNodes m r + (2 + m + kv) < bmNodes m r * bmNodes m r :=
              List.mul_add_lt_sq (by wram_omega) (by wram_omega)
            have hg : t'.mem (3 + ku * r + kv) = st.mem (3 + ku * r + kv) :=
              (hmod_all.trans hmod_i).2 _ (by bm_omega) (by
                simp only [Set.mem_Ico]
                bm_omega)
            have hfit_cap : Fits w (if t'.mem (3 + ku * r + kv) = 0 then 0 else 1) := by
              split_ifs <;> bm_omega
            unfold bmEdgeInnerBody
            framed_triple
            exact ⟨ht'_fr, Internal.rowMajor_update_eq (a := 2 + ku) (b := 2 + m + kv)
              (by bm_omega) (by bm_omega) ht'_mat fun x y _ _ => by
                dsimp only [bmCapF]
                by_cases hxy : x = 2 + ku ∧ y = 2 + m + kv
                · rcases hxy with ⟨rfl, rfl⟩
                  rw [ite_eq_left ⟨rfl, rfl⟩, hg]
                  conv_rhs =>
                    rw [ite_eq_right (by omega), ite_eq_left (Or.inr ⟨rfl, by omega, by omega⟩)]
                  simp only [E, Nat.add_sub_cancel_left]
                · rw [ite_eq_right hxy]
                  split_ifs <;> first | rfl | omega⟩)
          fun _ ⟨ht'_fr, ht'_mat⟩ _ => ⟨ht'_fr, fun x y => (ht'_mat x y).trans (by
            dsimp only [bmCapF]
            split_ifs <;> first | rfl | omega)⟩
      unfold bmEdgeOuterBody
      framed_triple)
    fun _ h _ => h

private theorem bmCapF_eq_bipartiteFinNetwork_cap {m r : ℕ} (G : Fin m × Fin r → Bool)
    {mem : ℕ → ℕ}
    (hG : ∀ u : Fin m, ∀ v : Fin r, mem (3 + u.val * r + v.val) = if G (u, v) then 1 else 0)
    (x y : Fin (bmNodes m r)) :
    bmCapF m r (fun u v => if mem (3 + u * r + v) = 0 then 0 else 1) m r m 0 x.val y.val =
      (bipartiteFinNetwork G).cap x y := by
  obtain ⟨hsrc0, hsnk1, hleft, hright⟩ := bipartiteFinEquiv_val (m := m) (r := r)
  have hx_eq := ((bipartiteFinEquiv m r).apply_symm_apply x).symm
  have hy_eq := ((bipartiteFinEquiv m r).apply_symm_apply y).symm
  change _ = (bipartiteNetwork G).cap ((bipartiteFinEquiv m r).symm x)
      ((bipartiteFinEquiv m r).symm y)
  generalize (bipartiteFinEquiv m r).symm x = bx at hx_eq
  generalize (bipartiteFinEquiv m r).symm y = by_ at hy_eq
  have hxval : x.val = (bipartiteFinEquiv m r bx).val := congrArg Fin.val hx_eq
  have hyval : y.val = (bipartiteFinEquiv m r by_).val := congrArg Fin.val hy_eq
  cases bx <;> cases by_ <;>
    simp only [hsrc0, hsnk1, hleft, hright, capacitatedBipartiteNetwork] at hxval hyval ⊢ <;>
    dsimp only [bmCapF]
  all_goals try (split_ifs <;> omega)
  rename_i u v
  have hu := u.isLt
  have hv := v.isLt
  rw [ite_eq_right (by omega), ite_eq_left (Or.inl (by omega)), show x.val - 2 = u.val by omega,
    show y.val - (2 + m) = v.val by omega]
  rw [hG u v]
  cases G (u, v) <;> rfl

private theorem bmBuild_spec {w m r : ℕ} (G : Fin m × Fin r → Bool) {st : Memory.State}
    (hwf : Memory.WellFormed w st) (hfr : bmWorkspace m r ≤ st.frontier)
    (hw : Fits w (bmWorkspace m r))
    (hG : ∀ u : Fin m, ∀ v : Fin r, st.mem (3 + u.val * r + v.val) = if G (u, v) then 1 else 0) :
    Memory.FramedTriple w st (bmBuildProg m r)
      (bmNodes m r * bmNodes m r + m + r + (1 + 2 * r) * m)
      (Set.Ico (bmMatBase m r) (bmScrBase m r))
      fun () st4 => st4.frontier = st.frontier ∧
        ∀ x y : Fin (bmNodes m r),
          st4.mem (bmMatBase m r + x.val * bmNodes m r + y.val) =
            (bipartiteFinNetwork G).cap x y := by
  let S := Set.Ico (bmMatBase m r) (bmScrBase m r)
  let E (u v : ℕ) := if st.mem (3 + u * r + v) = 0 then 0 else 1
  have h1_ft : Memory.FramedTriple w st
      (fillConstProg (bmMatBase m r) 0 (bmNodes m r * bmNodes m r))
      (bmNodes m r * bmNodes m r) S (fun () t => BmMatInv m r E st.frontier 0 0 0 0 t) :=
    (fillConstProg_spec hwf (fits_zero w) (by bm_omega) (by bm_omega)).mono le_rfl
      fun () t ⟨ht_fr, _, hzero⟩ => ⟨ht_fr, fun x y => by
        rw [Nat.add_assoc, hzero _ (List.mul_add_lt_sq x.isLt y.isLt)]
        dsimp only [bmCapF]
        split_ifs <;> omega⟩
  have h2_ft (t1 : Memory.State) (hI1 : BmMatInv m r E st.frontier 0 0 0 0 t1) :
      Memory.FramedTriple w t1 (forRangeProg bmSrcBody (m, r) m) m S
        (fun () t => BmMatInv m r E st.frontier m 0 0 0 t) :=
    (forRangeProg_framed_triple (c := 1) (fun k t => BmMatInv m r E st.frontier k 0 0 0 t) hI1
      (fun k hk t ⟨ht_fr, ht_mat⟩ _ => by
        have hsq : 2 + k < bmNodes m r * bmNodes m r :=
          Nat.lt_of_lt_of_le (by wram_omega) (Nat.le_mul_self _)
        unfold bmSrcBody
        framed_triple
        refine ⟨ht_fr, ?_⟩
        rw [show bmMatBase m r + (2 + k) = bmMatBase m r + 0 * bmNodes m r + (2 + k) by omega]
        exact Internal.rowMajor_update_eq (a := 0) (b := 2 + k) (by bm_omega) (by bm_omega) ht_mat
          fun x y _ _ => by
            dsimp only [bmCapF]
            split_ifs <;> omega)
      fun _ h _ => h).mono (by omega) fun _ _ => id
  have h3_ft (t2 : Memory.State) (hI2 : BmMatInv m r E st.frontier m 0 0 0 t2) :
      Memory.FramedTriple w t2 (forRangeProg bmSnkBody (m, r) r) r S
        (fun () t => BmMatInv m r E st.frontier m r 0 0 t) :=
    (forRangeProg_framed_triple (c := 1) (fun k t => BmMatInv m r E st.frontier m k 0 0 t) hI2
      (fun k hk t ⟨ht_fr, ht_mat⟩ _ => by
        have hsq : (2 + m + k) * bmNodes m r + 1 < bmNodes m r * bmNodes m r :=
          List.mul_add_lt_sq (by wram_omega) (by wram_omega)
        unfold bmSnkBody
        framed_triple
        exact ⟨ht_fr, Internal.rowMajor_update_eq (a := 2 + m + k) (b := 1) (by bm_omega)
          (by bm_omega) ht_mat fun x y _ _ => by
            dsimp only [bmCapF]
            split_ifs <;> omega⟩)
      fun _ h _ => h).mono (by omega) fun _ _ => id
  have hcomp : Memory.FramedTriple w st (bmBuildProg m r)
      (bmNodes m r * bmNodes m r + m + r + (1 + 2 * r) * m) S
      (fun () t => BmMatInv m r E st.frontier m r m 0 t) := by
    unfold bmBuildProg
    exact (h1_ft.call subset_rfl fun () t1 h1 hm1 =>
      (h2_ft t1 h1).call subset_rfl fun () t2 h2 hm2 =>
        (h3_ft t2 h2).call subset_rfl fun () t3 h3 hm3 =>
          bmEdgeLoop_spec hfr hw h3 ((hm1.trans hm2).trans hm3)).mono (by omega) fun _ _ => id
  exact hcomp.mono le_rfl fun () st4 ⟨hst4_fr, hmat4⟩ =>
    ⟨hst4_fr, fun x y => (hmat4 x y).trans (bmCapF_eq_bipartiteFinNetwork_cap G hG x y)⟩

private theorem bmCovR_spec {w m r : ℕ} {st : Memory.State}
    (hfr : bmWorkspace m r ≤ st.frontier) (hw : Fits w (bmWorkspace m r)) :
    Memory.FramedTriple w st (forRangeProg bmCovRBody (m, r) r) (2 * r)
      (Set.Ico (bmCovRBase m r) (bmCovRBase m r + r))
      fun () st' => st'.frontier = st.frontier ∧
        ∀ v : Fin r, st'.mem (bmCovRBase m r + v.val) =
          if st.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + m + v.val)) < bmNodes m r
          then 1 else 0 :=
  forRangeProg_framed_triple
    (fun k t => t.frontier = st.frontier ∧ ∀ v : Fin r, v.val < k →
      t.mem (bmCovRBase m r + v.val) =
        if st.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + m + v.val)) < bmNodes m r
        then 1 else 0)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk t ⟨ht_fr, hcov⟩ hmod => by
      have hread : t.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + m + k)) =
          st.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + m + k)) :=
        hmod.2 _ (by bm_omega) (by region_omega)
      have hfit_bit : Fits w (if t.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + m + k)) <
          bmNodes m r then 1 else 0) := by split_ifs <;> bm_omega
      unfold bmCovRBody
      framed_triple
      refine ⟨ht_fr, fun v hv => ?_⟩
      dsimp only
      rcases eq_or_ne v.val k with hvk | hne
      · rw [hvk, Function.update_self, hread]
      · rw [Function.update_of_ne (by omega)]
        exact hcov v (by omega))
    fun _ ⟨ht_fr, hcov⟩ _ => ⟨ht_fr, fun v => hcov v v.isLt⟩

private theorem bmCovL_spec {w m r : ℕ} (G : Fin m × Fin r → Bool) {st : Memory.State}
    (hfr : bmWorkspace m r ≤ st.frontier) (hw : Fits w (bmWorkspace m r))
    (hG : ∀ u : Fin m, ∀ v : Fin r, st.mem (3 + u.val * r + v.val) = if G (u, v) then 1 else 0) :
    Memory.FramedTriple w st (forRangeProg bmCovLOuterBody (m, r) m) ((2 + 3 * r) * m)
      (Set.Ico (bmCovLBase m r) (bmCovRBase m r))
      fun () st' => st'.frontier = st.frontier ∧
        ∀ u : Fin m, st'.mem (bmCovLBase m r + u.val) =
          if st.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + u.val)) = bmNodes m r ∨
             ∃ v : Fin r, G (u, v) = true ∧
               st.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + m + v.val)) = bmNodes m r
          then 1 else 0 := by
  let S := Set.Ico (bmCovLBase m r) (bmCovRBase m r)
  let dist (idx : ℕ) := st.mem (bmScrBase m r + bmNodes m r * bmNodes m r + idx)
  let covL (u : Fin m) := dist (2 + u.val) = bmNodes m r ∨
    ∃ v : Fin r, G (u, v) = true ∧ dist (2 + m + v.val) = bmNodes m r
  let covLPre (u : Fin m) (kv : ℕ) := dist (2 + u.val) = bmNodes m r ∨
    ∃ v : Fin r, v.val < kv ∧ G (u, v) = true ∧ dist (2 + m + v.val) = bmNodes m r
  refine forRangeProg_framed_triple
    (fun ku t => t.frontier = st.frontier ∧ ∀ u : Fin m, u.val < ku →
      t.mem (bmCovLBase m r + u.val) = if covL u then 1 else 0)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun ku hku t ⟨ht_fr, hcov⟩ hmod_o => by
      have hdu : t.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + ku)) = dist (2 + ku) :=
        hmod_o.2 _ (by bm_omega) (by region_omega)
      let t1 : Memory.State := ⟨Function.update t.mem (bmCovLBase m r + ku)
        (if t.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + ku)) = bmNodes m r
         then 1 else 0), t.frontier⟩
      have hinner : Memory.FramedTriple w t1 (forRangeProg bmCovLInnerBody ((m, r), ku) r)
          (3 * r) {bmCovLBase m r + ku}
          fun () t' => t'.frontier = st.frontier ∧
            t'.mem (bmCovLBase m r + ku) = if covL ⟨ku, hku⟩ then 1 else 0 :=
        forRangeProg_framed_triple
          (fun kv t' => t'.frontier = st.frontier ∧
            t'.mem (bmCovLBase m r + ku) = if covLPre ⟨ku, hku⟩ kv then 1 else 0)
          ⟨ht_fr, by
            dsimp only [t1]
            rw [Function.update_self, hdu]
            exact if_congr (or_iff_left fun ⟨_, hv, _⟩ => Nat.not_lt_zero _ hv).symm rfl rfl⟩
          (fun kv hkv t' ⟨ht'_fr, hcur⟩ hmod_i => by
            have hlt : ku * r + kv < m * r :=
              Nat.mul_comm r ku ▸ Nat.mul_add_lt_mul_of_lt_of_lt hku hkv
            have hread_orig (a : ℕ) (ha_fr : a < st.frontier) (ha_S : a ∉ S) :
                t'.mem a = st.mem a := by
              have hne : a ≠ bmCovLBase m r + ku := fun h => ha_S (h ▸ ⟨by bm_omega, by bm_omega⟩)
              rw [hmod_i.2 a (by bm_omega) (by simpa only [Set.mem_singleton_iff] using hne)]
              dsimp only [t1]
              rw [Function.update_of_ne hne]
              exact hmod_o.2 a ha_fr ha_S
            have hg : t'.mem (3 + ku * r + kv) = if G (⟨ku, hku⟩, ⟨kv, hkv⟩) then 1 else 0 :=
              (hread_orig _ (by bm_omega) (by region_omega)).trans (hG ⟨ku, hku⟩ ⟨kv, hkv⟩)
            have hdv : t'.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + m + kv)) =
                dist (2 + m + kv) :=
              hread_orig _ (by bm_omega) (by region_omega)
            unfold bmCovLInnerBody
            framed_triple
            · refine ⟨ht'_fr, ?_⟩
              dsimp only
              rw [Function.update_self, ite_eq_left]
              rcases ‹_ ≠ 0 ∧ _› with ⟨hg1, hdv1⟩
              rw [hg] at hg1
              rw [hdv] at hdv1
              exact Or.inr ⟨⟨kv, hkv⟩, Nat.lt_succ_self kv,
                by revert hg1; cases G (⟨ku, hku⟩, ⟨kv, hkv⟩) <;> simp, hdv1⟩
            · refine ⟨ht'_fr, hcur.trans (if_congr (or_congr_right ⟨fun ⟨v, hv, h⟩ =>
                ⟨v, by omega, h⟩, fun ⟨v, hv, h1, h2⟩ => ⟨v, Nat.lt_of_le_of_ne (by omega)
                  fun hvk => ?_, h1, h2⟩⟩) rfl rfl)⟩
              obtain rfl : v = ⟨kv, hkv⟩ := Fin.ext hvk
              exact ‹¬ (_ ∧ _)› ⟨by
                rw [hg]
                simp [h1], hdv.trans h2⟩)
          fun _ ⟨ht'_fr, hcur⟩ _ => ⟨ht'_fr, hcur.trans (if_congr (or_congr_right
            ⟨fun ⟨v, _, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨v, v.isLt, h⟩⟩) rfl rfl)⟩
      have hfit_bit : Fits w (if t.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + ku)) =
          bmNodes m r then 1 else 0) := by split_ifs <;> bm_omega
      have hinner' : Memory.FramedTriple w t1 (forRangeProg bmCovLInnerBody ((m, r), ku) r)
          (3 * r) S fun () t' => t'.frontier = st.frontier ∧ ∀ u : Fin m, u.val < ku + 1 →
            t'.mem (bmCovLBase m r + u.val) = if covL u then 1 else 0 :=
        hinner.weaken (by region_omega) fun _ t' ⟨ht'_fr, ht'_ku⟩ hmod_i => ⟨ht'_fr, fun u hu => by
          rcases eq_or_ne u.val ku with huk | hne
          · obtain rfl : u = ⟨ku, hku⟩ := Fin.ext huk
            exact ht'_ku
          · rw [hmod_i.2 _ (by bm_omega) (by region_omega)]
            dsimp only [t1]
            rw [Function.update_of_ne (by omega)]
            exact hcov u (by omega)⟩
      unfold bmCovLOuterBody
      framed_triple)
    fun _ ⟨ht_fr, hcov⟩ _ => ⟨ht_fr, fun u => hcov u u.isLt⟩

private theorem bipartiteFinNetwork_s_ne_t {m r : ℕ} (G : Fin m × Fin r → Bool) :
    (bipartiteFinNetwork G).s ≠ (bipartiteFinNetwork G).t := fun h =>
  capacitatedBipartiteNetwork_s_ne_t G _ _ ((bipartiteFinEquiv m r).injective h)

private theorem bipartiteFinNetwork_cap_le_one {m r : ℕ} (G : Fin m × Fin r → Bool)
    (x y : Fin (bmNodes m r)) : (bipartiteFinNetwork G).cap x y ≤ 1 := by
  change (bipartiteNetwork G).cap ((bipartiteFinEquiv m r).symm x)
    ((bipartiteFinEquiv m r).symm y) ≤ 1
  cases (bipartiteFinEquiv m r).symm x <;> cases (bipartiteFinEquiv m r).symm y <;>
    simp [capacitatedBipartiteNetwork]
  split_ifs <;> omega

private theorem bmMatch_mem_decode {m r : ℕ} {G : Fin m × Fin r → Bool}
    {st5 st6 st7 : Memory.State} (hfr5 : bmWorkspace m r ≤ st5.frontier)
    (hfr6 : bmWorkspace m r ≤ st6.frontier)
    (hmod_r : Memory.Modifies (Set.Ico (bmCovRBase m r) (bmCovRBase m r + r)) st5 st6)
    (hmod_l : Memory.Modifies (Set.Ico (bmCovLBase m r) (bmCovRBase m r)) st6 st7)
    (fFin : (bipartiteFinNetwork G).Flow)
    (hflow : ∀ x y : Fin (bmNodes m r),
      st5.mem (bmScrBase m r + x.val * bmNodes m r + y.val) = fFin x y)
    (u : Fin m) (v : Fin r) :
    st7.mem (bmMatchAddr m r u.val v.val) =
      if (u, v) ∈ flowToMatching (fFin.ofReindex (bipartiteFinEquiv m r)) then 1 else 0 := by
  obtain ⟨_, _, hleft, hright⟩ := bipartiteFinEquiv_val (m := m) (r := r)
  have hu := u.isLt
  have hv := v.isLt
  have h1 : (2 + u.val) * bmNodes m r + (2 + m + v.val) < bmNodes m r * bmNodes m r :=
    List.mul_add_lt_sq (by wram_omega) (by wram_omega)
  rw [hmod_l.2 _ (by bm_omega) (by region_omega), hmod_r.2 _ (by bm_omega) (by region_omega)]
  have hfl := hflow (bipartiteFinEquiv m r (.left u)) (bipartiteFinEquiv m r (.right v))
  rw [hleft u, hright v] at hfl
  change st5.mem (bmScrBase m r + (2 + u.val) * bmNodes m r + (2 + m + v.val)) = _
  rw [hfl]
  let f := fFin.ofReindex (bipartiteFinEquiv m r)
  have hle1 : f (.left u) (.right v) ≤ 1 := by
    have := f.le_cap (.left u) (.right v)
    simp only [capacitatedBipartiteNetwork] at this
    split_ifs at this <;> omega
  simp only [flowToMatching, Finset.mem_filter, Finset.mem_univ, true_and]
  change f (.left u) (.right v) = if 0 < f (.left u) (.right v) then 1 else 0
  split_ifs <;> omega

private theorem bmCov_mem_decode {m r : ℕ} {G : Fin m × Fin r → Bool}
    {st5 st6 st7 : Memory.State} (hfr5 : bmWorkspace m r ≤ st5.frontier)
    (hfr6 : bmWorkspace m r ≤ st6.frontier)
    (hmod_r : Memory.Modifies (Set.Ico (bmCovRBase m r) (bmCovRBase m r + r)) st5 st6)
    (hmod_l : Memory.Modifies (Set.Ico (bmCovLBase m r) (bmCovRBase m r)) st6 st7)
    (hdist_le : ∀ x : Fin (bmNodes m r),
      st5.mem (distAddr ⟨bmNodes m r, bmMatBase m r, bmScrBase m r, 1⟩ x.val) ≤ bmNodes m r)
    (hR_cov : ∀ v : Fin r, st6.mem (bmCovRBase m r + v.val) =
      if st5.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + m + v.val)) < bmNodes m r
      then 1 else 0)
    (hL_cov : ∀ u : Fin m, st7.mem (bmCovLBase m r + u.val) =
      if st6.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + u.val)) = bmNodes m r ∨
         ∃ v : Fin r, G (u, v) = true ∧
           st6.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + m + v.val)) = bmNodes m r
      then 1 else 0) :
    let CFin : Finset (Fin (bmNodes m r)) := Finset.univ.filter fun x =>
      st5.mem (distAddr ⟨bmNodes m r, bmMatBase m r, bmScrBase m r, 1⟩ x.val) < bmNodes m r
    let S := Network.cutOfReindex (bipartiteFinEquiv m r) CFin
    (∀ u : Fin m, st7.mem (bmCovLAddr m r u.val) =
        if u ∈ (cutToVertexCover G S).left then 1 else 0) ∧
      (∀ v : Fin r, st7.mem (bmCovRAddr m r v.val) =
        if v ∈ (cutToVertexCover G S).right then 1 else 0) := by
  intro CFin S
  obtain ⟨_, _, hleft, hright⟩ := bipartiteFinEquiv_val (m := m) (r := r)
  have hdist_iff (x : Fin (bmNodes m r)) :
      st6.mem (bmScrBase m r + bmNodes m r * bmNodes m r + x.val) = bmNodes m r ↔ x ∉ CFin := by
    have hx := x.isLt
    rw [hmod_r.2 _ (by bm_omega) (by region_omega)]
    have hl := hdist_le x
    have haddr : distAddr ⟨bmNodes m r, bmMatBase m r, bmScrBase m r, 1⟩ x.val =
        bmScrBase m r + bmNodes m r * bmNodes m r + x.val := rfl
    simp only [CFin, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [haddr] at hl ⊢
    omega
  refine ⟨fun u => ?_, fun v => ?_⟩
  · have haddr_l : bmCovLAddr m r u.val = bmCovLBase m r + u.val := by
      dsimp only [bmCovLAddr, bmCovLBase, bmScrBase, bmMatBase, bmNodes, ekScratch]
      ring
    rw [haddr_l, hL_cov u]
    have hlu : st6.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + u.val)) = bmNodes m r ↔
        BipartiteVertex.left u ∉ S := by
      rw [← hleft u, hdist_iff]
      simp [S, Network.cutOfReindex]
    have hrv (v : Fin r) :
        st6.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + m + v.val)) = bmNodes m r ↔
          BipartiteVertex.right v ∉ S := by
      rw [← hright v, hdist_iff]
      simp [S, Network.cutOfReindex]
    simp only [cutToVertexCover, Finset.mem_filter, Finset.mem_univ, true_and]
    exact if_congr (or_congr hlu (exists_congr fun v => and_congr_right fun _ => hrv v)) rfl rfl
  · have hv := v.isLt
    have haddr_r : bmCovRAddr m r v.val = bmCovRBase m r + v.val := by
      dsimp only [bmCovRAddr, bmCovRBase, bmCovLBase, bmScrBase, bmMatBase, bmNodes, ekScratch]
      ring
    rw [haddr_r, hmod_l.2 _ (by bm_omega) (by region_omega), hR_cov v]
    have hrv : st5.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + m + v.val)) < bmNodes m r ↔
        BipartiteVertex.right v ∈ S := by
      rw [← hright v]
      simp [S, Network.cutOfReindex, CFin, distAddr]
    simp only [cutToVertexCover, Finset.mem_filter, Finset.mem_univ, true_and]
    exact if_congr hrv rfl rfl

private theorem bmMain_eq_do (m r : ℕ) :
    bmMain (m, r) = (do
      let _ ← Memory.alloc (bmScratch m r)
      bmBuildProg m r
      let res ← ekProg (⟨bmNodes m r, bmMatBase m r, bmScrBase m r, 1⟩, (0, 1))
      forRangeProg bmCovRBody (m, r) r
      forRangeProg bmCovLOuterBody (m, r) m
      pure res) := by
  simp only [bmMain, bmBuildProg, bind_assoc]

private theorem bmMain_spec {w m r : ℕ} (G : Fin m × Fin r → Bool) {st : Memory.State}
    (hwf : Memory.WellFormed w st) (hfr : st.frontier = 3 + m * r)
    (hw : Fits w (bmWorkspace m r)) (hwB : Fits w (ekBound (bmNodes m r) 1))
    (hG : ∀ u : Fin m, ∀ v : Fin r, st.mem (3 + u.val * r + v.val) = if G (u, v) then 1 else 0) :
    let st' := (Memory.spec 0).clientState st (bmMain (m, r))
    let res := (Memory.spec 0).clientResult st (bmMain (m, r))
    (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st (bmMain (m, r))) ∧
      memoryCost (bmMain (m, r)) st ≤ 5200 * (m + r + 1) ^ 5 ∧
      ∃ (M : Finset (Fin m × Fin r)) (C : VertexCover (Fin m) (Fin r)),
        IsMaxMatching G M ∧ IsMinVertexCover G C ∧ M.card = C.size ∧ res = M.card ∧
        (∀ u : Fin m, ∀ v : Fin r,
          st'.mem (bmMatchAddr m r u.val v.val) = if (u, v) ∈ M then 1 else 0) ∧
        (∀ u : Fin m, st'.mem (bmCovLAddr m r u.val) = if u ∈ C.left then 1 else 0) ∧
        (∀ v : Fin r, st'.mem (bmCovRAddr m r v.val) = if v ∈ C.right then 1 else 0) := by
  have hlt_mr (u : Fin m) (v : Fin r) : u.val * r + v.val < m * r :=
    Nat.mul_comm r u.val ▸ Nat.mul_add_lt_mul_of_lt_of_lt u.isLt v.isLt
  have halloc : (Memory.spec w).ValidHistory st
      ((Memory.spec w).clientHistory st (Memory.alloc (bmScratch m r))) :=
    validHistory_alloc (hfr.symm ▸ by bm_omega)
  set st0 := (Memory.spec 0).clientState st (Memory.alloc (bmScratch m r))
  have hwf0 : Memory.WellFormed w st0 := wellFormed_clientState hwf halloc
  have hfr0 : bmWorkspace m r ≤ st0.frontier := by
    change bmWorkspace m r ≤ st.frontier + bmScratch m r
    bm_omega
  have hG0 (u : Fin m) (v : Fin r) :
      st0.mem (3 + u.val * r + v.val) = if G (u, v) then 1 else 0 :=
    (Memory.mem_step_of_lt_frontier st (.alloc (bmScratch m r)) (by
      have := hlt_mr u v
      omega) (by simp)).trans (hG u v)
  obtain ⟨hvh_b, hmc_b, hmod_b, hfr4_eq, hmat4⟩ :=
    framedTriple_iff_realization.mp (bmBuild_spec G hwf0 hfr0 hw hG0)
  set st4 := (Memory.spec 0).clientState st0 (bmBuildProg m r)
  have hfr4 : bmWorkspace m r ≤ st4.frontier := hfr4_eq.symm ▸ hfr0
  have hvh_ek : (Memory.spec w).ValidHistory st4 ((Memory.spec w).clientHistory st4
      (ekProg (⟨bmNodes m r, bmMatBase m r, bmScrBase m r, 1⟩, (0, 1)))) :=
    validHistory_ekProg (c := ⟨bmNodes m r, bmMatBase m r, bmScrBase m r, 1⟩) (src := 0) (snk := 1)
      ⟨by bm_omega, by bm_omega, hwB⟩ (by bm_omega) (by bm_omega)
      (wellFormed_clientState hwf0 hvh_b) (by bm_omega)
  obtain ⟨hsrc0, hsnk1, _, _⟩ := bipartiteFinEquiv_val (m := m) (r := r)
  have hEk := ekProg_flow_spec (mb := bmMatBase m r) (sb := bmScrBase m r) (B := 1)
    (bipartiteFinNetwork G) (bipartiteFinNetwork_s_ne_t G) (bipartiteFinNetwork_cap_le_one G)
    (le_refl _) hmat4
  rw [show (bipartiteFinNetwork G).s.val = 0 from hsrc0,
    show (bipartiteFinNetwork G).t.val = 1 from hsnk1] at hEk
  obtain ⟨hEk_frame, fFin, hflow, hdist_le, _, hmin, _, hval, hres⟩ := hEk
  set st5 := (Memory.spec 0).clientState st4
    (ekProg (⟨bmNodes m r, bmMatBase m r, bmScrBase m r, 1⟩, (0, 1)))
  have hfr5 : bmWorkspace m r ≤ st5.frontier := hfr4.trans (Memory.frontier_le_clientState st4 _)
  obtain ⟨hvh_r, hmc_r, hmod_r, hfr6_eq, hR_cov⟩ :=
    framedTriple_iff_realization.mp (bmCovR_spec hfr5 hw)
  set st6 := (Memory.spec 0).clientState st5 (forRangeProg bmCovRBody (m, r) r)
  have hfr6 : bmWorkspace m r ≤ st6.frontier := hfr6_eq.symm ▸ hfr5
  have hG6 (u : Fin m) (v : Fin r) :
      st6.mem (3 + u.val * r + v.val) = if G (u, v) then 1 else 0 := by
    have hlt := hlt_mr u v
    rw [hmod_r.2 _ (by bm_omega) (by region_omega), hEk_frame _ (Or.inl (by bm_omega)),
      hmod_b.2 _ (by bm_omega) (by region_omega)]
    exact hG0 u v
  obtain ⟨hvh_l, hmc_l, hmod_l, _, hL_cov⟩ :=
    framedTriple_iff_realization.mp (bmCovL_spec G hfr6 hw hG6)
  set st7 := (Memory.spec 0).clientState st6 (forRangeProg bmCovLOuterBody (m, r) m)
  have hvh :
      (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st (bmMain (m, r))) :=
    bmMain_eq_do m r ▸ validHistory_bind_step halloc (validHistory_bind_step hvh_b
      (validHistory_bind_step hvh_ek (validHistory_bind_step hvh_r
        (validHistory_bind_step hvh_l (validHistory_pure _ _ _)))))
  have hmc : memoryCost (bmMain (m, r)) st ≤ 5200 * (m + r + 1) ^ 5 := by
    rw [bmMain_eq_do]
    have hmc_ek := memoryCost_ekProg_le ⟨bmNodes m r, bmMatBase m r, bmScrBase m r, 1⟩ 0 1 st4
    dsimp only [st0, st4, st5, st6] at hmc_b hmc_ek hmc_r hmc_l
    have := bmCost_le m r
    prog_cost
  have heval_main : Internal.clientEval st (bmMain (m, r)) =
      (st7, (Memory.spec 0).clientResult st4
        (ekProg (⟨bmNodes m r, bmMatBase m r, bmScrBase m r, 1⟩, (0, 1)))) := by
    rw [bmMain_eq_do, Internal.clientEval_bind, Internal.clientEval_bind, Internal.clientEval_bind,
      Internal.clientEval_bind, Internal.clientEval_bind, Internal.clientEval_pure]
  have hst_main := congrArg Prod.fst heval_main
  have hres_main := congrArg Prod.snd heval_main
  dsimp only [Internal.clientEval] at hst_main hres_main
  set CFin : Finset (Fin (bmNodes m r)) := Finset.univ.filter fun x =>
    st5.mem (distAddr ⟨bmNodes m r, bmMatBase m r, bmScrBase m r, 1⟩ x.val) < bmNodes m r
  let f := fFin.ofReindex (bipartiteFinEquiv m r)
  let S := Network.cutOfReindex (bipartiteFinEquiv m r) CFin
  have hcap_eq : (bipartiteNetwork G).cutCapacity S = (bipartiteFinNetwork G).cutCapacity CFin :=
    Network.cutCapacity_cutOfReindex (bipartiteFinEquiv m r) (bipartiteNetwork G) CFin
  have hf_val : f.value = fFin.value := Network.Flow.value_ofReindex (bipartiteFinEquiv m r) fFin
  obtain ⟨hM_max, hC_min, hMC_eq⟩ := bipartiteMatching_of_maxFlow_minCut
    (Network.isCut_cutOfReindex (bipartiteFinEquiv m r) hmin.1) (by rw [hf_val, hval, hcap_eq])
  obtain ⟨hcovL_dec, hcovR_dec⟩ :=
    bmCov_mem_decode hfr5 hfr6 hmod_r hmod_l hdist_le hR_cov hL_cov
  refine ⟨hvh, hmc, flowToMatching f, cutToVertexCover G S, hM_max, hC_min, hMC_eq, ?_,
    fun u v => hst_main ▸ bmMatch_mem_decode hfr5 hfr6 hmod_r hmod_l fFin hflow u v,
    fun u => hst_main ▸ hcovL_dec u,
    fun v => hst_main ▸ hcovR_dec v⟩
  rw [hres_main, hres, ← hcap_eq]
  have hcoe := card_flowToMatching_coe f
  omega

private theorem bmInit_setup {m r w : ℕ} (G : Fin m × Fin r → Bool)
    (hw : Fits w (bmWorkspace m r)) :
    let st := Memory.State.init (encodeBipartiteInput G)
    st.frontier = 3 + m * r ∧ st.mem 1 = m ∧ st.mem 2 = r ∧
      Fits w ((encodeBipartiteInput G).length + 1) ∧ Memory.WellFormed w st := by
  have hfr : (Memory.State.init (encodeBipartiteInput G)).frontier = 3 + m * r := by
    simp only [Memory.State.init, encodeBipartiteInput, List.length_cons,
      length_encodeBipartiteMatrix]
    omega
  have hlen : Fits w ((encodeBipartiteInput G).length + 1) := by
    simp only [encodeBipartiteInput, List.length_cons, length_encodeBipartiteMatrix]
    bm_omega
  exact ⟨hfr, by simp [Memory.State.init, encodeBipartiteInput],
    by simp [Memory.State.init, encodeBipartiteInput], hlen,
    Memory.wellFormed_init (inputFits_encodeBipartiteInput G hw) hlen⟩

private theorem exists_bm_run {body : ℕ → ℕ → Memory.Prog ℕ}
    (hreal : Realizes .exact
      (fun _ : Unit => Memory.read 1 >>= fun m => Memory.read 2 >>= fun r => body m r)
      (WordEncoding.encode (α := Unit)) (WordEncoding.encode (α := ℕ))
      (fun w _ st => Fits w (bmWorkspace (st.mem 1) (st.mem 2)) ∧
        Fits w (ekBound (2 + (st.mem 1 + st.mem 2)) 1)) (fun _ _ => 0)) :
    ∃ R C₀ pc : ℕ, ∃ prog : Program .exact R,
      ∀ {m r w : ℕ} (G : Fin m × Fin r → Bool),
        Fits w (ekBound (2 + (m + r)) 1) →
        let st := Memory.State.init (encodeBipartiteInput G)
        (Memory.WellFormed w st → st.frontier = 3 + m * r → Fits w (bmWorkspace m r) →
          (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st (body m r))) →
        ∃ y steps,
          Runs w prog (State.init (encodeBipartiteInput G)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt ((Memory.spec 0).clientResult st (body m r)) ∧
          y.mem = ((Memory.spec 0).clientState st (body m r)).mem ∧
          steps + 1 ≤ C₀ * (memoryCost (body m r) st + 3) + 1 ∧
          Memory.WellFormed w st ∧ st.frontier = 3 + m * r ∧ Fits w (bmWorkspace m r) := by
  obtain ⟨R, C₀, pc, prog, _, _, hprog⟩ :=
    hreal.exists_standard_init_program_state_from_words 0
  refine ⟨R, C₀, pc, prog, fun {m r w} G hwB hvh => ?_⟩
  have hw : Fits w (bmWorkspace m r) := by
    dsimp only [ekBound] at hwB
    bm_omega
  obtain ⟨hfr, h1, h2, hlen, hwf⟩ := bmInit_setup G hw
  obtain ⟨y, steps, hruns, hhalt, hmem, _, hbound⟩ :=
    hprog w () (encodeBipartiteInput G) (fun j => Fin.elim0 j) (Nat.zero_le _) hlen
      (inputFits_encodeBipartiteInput G hw)
      ⟨h1.symm ▸ h2.symm ▸ hw, h1.symm ▸ h2.symm ▸ hwB⟩
      (validHistory_read_bind (hfr.symm ▸ by omega)
        (validHistory_read_bind (hfr.symm ▸ by omega)
          (h1.symm ▸ h2.symm ▸ hvh hwf hfr hw)))
  rw [clientState_width w, clientState_bind_read, clientState_bind_read, h1, h2] at hmem
  rw [clientResult_width w, clientResult_bind_read, clientResult_bind_read, h1, h2] at hhalt
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, h1, h2] at hbound
  exact ⟨y, steps, hruns, hhalt, congrArg Memory.State.mem hmem,
    hbound.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1), hwf, hfr, hw⟩

/-- **Maximum bipartite matching and König vertex cover on the Word-RAM** ([Koenig1931];
[CLRS2009], Section 26.3): one uniform flat program over `Basis.exact` that, on
`encodeBipartiteInput G` for any `G : Fin m × Fin r → Bool`, halts within `C * (m + r + 1) ^ 5`
instructions at every word width fitting `ekBound (2 + (m + r)) 1`. It returns the maximum
matching cardinality `M.card = C.size`, stores `M` at `bmMatchAddr`, and stores a minimum König
vertex cover `C` at `bmCovLAddr` and `bmCovRAddr`. -/
theorem exists_bipartiteMatching_program :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {m r w : ℕ} (G : Fin m × Fin r → Bool),
        Fits w (ekBound (2 + (m + r)) 1) →
        ∃ (y : Data R) (steps res : ℕ) (M : Finset (Fin m × Fin r))
          (cov : VertexCover (Fin m) (Fin r)),
          Runs w prog (State.init (encodeBipartiteInput G)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * (m + r + 1) ^ 5 ∧
          IsMaxMatching G M ∧ IsMinVertexCover G cov ∧ M.card = cov.size ∧ res = M.card ∧
          (∀ u : Fin m, ∀ v : Fin r,
            y.mem (bmMatchAddr m r u.val v.val) = if (u, v) ∈ M then 1 else 0) ∧
          (∀ u : Fin m, y.mem (bmCovLAddr m r u.val) = if u ∈ cov.left then 1 else 0) ∧
          (∀ v : Fin r, y.mem (bmCovRAddr m r v.val) = if v ∈ cov.right then 1 else 0) := by
  obtain ⟨R, C₀, pc, prog, hrun⟩ := exists_bm_run (body := fun m r => bmMain (m, r)) bmProg_realizes
  refine ⟨R, 5204 * C₀ + 2, pc, by omega, prog, fun {m r w} G hwB => ?_⟩
  set st := Memory.State.init (encodeBipartiteInput G)
  obtain ⟨y, steps, hruns, hhalt, hymem, hbound, hwf, hfr, hw⟩ :=
    hrun G hwB fun hwf hfr hw => (bmMain_spec G hwf hfr hw hwB (bmInit_mem_edge G)).1
  obtain ⟨_, hmc, M, cov, hM, hC, hMC, hres, hm_mem, hcl_mem, hcr_mem⟩ :=
    bmMain_spec G hwf hfr hw hwB (bmInit_mem_edge G)
  change memoryCost (bmMain (m, r)) st ≤ _ at hmc
  have hp : 1 ≤ (m + r + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  exact ⟨y, steps, _, M, cov, hruns, hhalt,
    Internal.step_bound_of_cost_le hp hbound hmc (by omega),
    hM, hC, hMC, hres,
    fun u v => hymem.symm ▸ hm_mem u v,
    fun u => hymem.symm ▸ hcl_mem u,
    fun v => hymem.symm ▸ hcr_mem v⟩

/-- **Bipartite perfect matching decision on the Word-RAM:** one uniform flat program over
`Basis.exact` that, on `encodeBipartiteInput G` for any `G : Fin n × Fin n → Bool`, halts within
`C * (n + 1) ^ 5` instructions at every word width fitting `ekBound (2 + (n + n)) 1`, returning `1`
iff `Cslib.Circuits.BipartiteMatching.HasPerfectMatching G` and `0` otherwise. -/
theorem exists_perfectMatching_program :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n w : ℕ} (G : Fin n × Fin n → Bool),
        Fits w (ekBound (2 + (n + n)) 1) →
        ∃ (y : Data R) (steps res : ℕ),
          Runs w prog (State.init (encodeBipartiteInput G)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * (n + 1) ^ 5 ∧
          (res = 1 ↔ Cslib.Circuits.BipartiteMatching.HasPerfectMatching G) ∧
          res ≤ 1 := by
  obtain ⟨R, C₀, pc, prog, hrun⟩ := exists_bm_run
    (body := fun m r => bmMain (m, r) >>= fun res => if m = r ∧ res = m then pure 1 else pure 0)
    pmProg_realizes
  refine ⟨R, 168000 * C₀ + 2, pc, by omega, prog, fun {n w} G hwB => ?_⟩
  set st := Memory.State.init (encodeBipartiteInput G)
  obtain ⟨y, steps, hruns, hhalt, _, hbound, hwf, hfr, hw⟩ := hrun G hwB fun hwf hfr hw =>
    validHistory_bind_step (bmMain_spec G hwf hfr hw hwB (bmInit_mem_edge G)).1
      (validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _))
  obtain ⟨_, hmc_main, M, _, hM, _, _, hres, _, _, _⟩ :=
    bmMain_spec G hwf hfr hw hwB (bmInit_mem_edge G)
  have hres_pm : (Memory.spec 0).clientResult st
      (bmMain (n, n) >>= fun res => if n = n ∧ res = n then pure 1 else pure 0) =
      if M.card = n then 1 else 0 := by
    rw [clientResult_bind, hres]
    by_cases hc : M.card = n
    · rw [ite_eq_left ⟨rfl, hc⟩, ite_eq_left hc, clientResult_pure]
    · rw [ite_eq_right (fun h => hc h.2), ite_eq_right hc, clientResult_pure]
  have hmc : memoryCost (bmMain (n, n) >>= fun res =>
      if n = n ∧ res = n then pure 1 else pure 0) st ≤ 166400 * (n + 1) ^ 5 := by
    have hmain : memoryCost (bmMain (n, n) >>= fun res =>
        if n = n ∧ res = n then pure 1 else pure 0) st ≤ 5200 * (n + n + 1) ^ 5 + 0 :=
      memoryCost_bind_le hmc_main fun _ _ => by
        rw [memoryCost_ite]
        split_ifs <;> exact le_refl 0
    have h2 : (n + n + 1) ^ 5 ≤ (2 * (n + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h25 : (2 * (n + 1)) ^ 5 = 32 * (n + 1) ^ 5 := by ring
    nlinarith
  have hp : 1 ≤ (n + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  refine ⟨y, steps, _, hruns, hhalt,
    Internal.step_bound_of_cost_le hp hbound hmc (by omega), ?_, ?_⟩
  · rw [hres_pm, hasPerfectMatching_iff_exists_matching_card, Fintype.card_fin]
    constructor
    · intro h
      have hcard : M.card = n := by
        split_ifs at h with hc
        exact hc
      exact ⟨M, hM.1, hcard⟩
    · rintro ⟨M', hM', hcard⟩
      have hle₁ : n ≤ M.card := le_trans (le_of_eq hcard.symm) (hM.2 M' hM')
      have htriv : IsVertexCover G ⟨Finset.univ, ∅⟩ := fun u _ _ => .inl (Finset.mem_univ u)
      have hle₂ : M.card ≤ n := by
        simpa [VertexCover.size] using card_le_size_of_matching_vertexCover hM.1 htriv
      rw [ite_eq_left (by omega)]
  · rw [hres_pm]
    split_ifs <;> omega

end UniformBipartite

end Cslib.Algorithms.WordRAM.EdmondsKarp
