/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
public import CslibFrontier.Algorithms.WordRAM.ResidualBfs

/-!
# Correctness of layered residual-graph breadth-first search

The composed search initializes the distance array and the source predecessor. If the distance
and predecessor arrays occupy successive disjoint ranges and the reader returns residual
capacities while preserving memory, the search records exact residual distances and a
predecessor edge for each reachable vertex other than the source.
-/

public section

namespace Cslib.Algorithms.WordRAM.ResidualBfs

open Cslib.Algorithms.Lean.MaxFlow Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

variable {Ctx : Type} (size distBase predBase : Ctx → ℕ)
variable (readCap : (Ctx × ℕ) × ℕ → Memory.Prog ℕ)
variable {c : Ctx} {N : Network (Fin (size c))}

private abbrev neighbor :=
  visitNeighbor size (fun c i => distBase c + i) (fun c i => predBase c + i) readCap
private abbrev vertex :=
  visitVertex size (fun c i => distBase c + i) (neighbor size distBase predBase readCap)
private abbrev layerStep := visitLayer size (vertex size distBase predBase readCap)

/-- Invariant after the layers below `layer`: distances up to `layer` are exact, the others still
the vertex count, and every reached vertex other than the source has a parent one layer closer. -/
private def LayerInv (f : N.Flow) (layer : ℕ)
    (t : Memory.State) : Prop :=
  (∀ x : Fin (size c),
    (f.resDist x ≤ layer → t.mem (distBase c + x.val) = f.resDist x) ∧
    (layer < f.resDist x → t.mem (distBase c + x.val) = size c)) ∧
  (∀ x : Fin (size c),
    0 < t.mem (distBase c + x.val) → t.mem (distBase c + x.val) < size c →
    ∃ u : Fin (size c),
      t.mem (predBase c + x.val) = u.val ∧
      f.resDist u + 1 = f.resDist x ∧
      0 < f.resCap u x)

/-- During a layer scan, the next layer can be partially discovered. Every vertex on it
with a residual edge from a previously scanned vertex has already been discovered. -/
private structure ScanInv (f : N.Flow) (s : Memory.State) (layer scanned : ℕ)
    (t : Memory.State) : Prop where
  low : ∀ a < distBase c, t.mem a = s.mem a
  settled : ∀ x : Fin (size c), f.resDist x ≤ layer → t.mem (distBase c + x.val) = f.resDist x
  later : ∀ x : Fin (size c), layer + 1 < f.resDist x → t.mem (distBase c + x.val) = size c
  pending : ∀ x : Fin (size c), f.resDist x = layer + 1 →
    t.mem (distBase c + x.val) = layer + 1 ∨ t.mem (distBase c + x.val) = size c
  found : ∀ x : Fin (size c), f.resDist x = layer + 1 →
    (∃ u : Fin (size c), u.val < scanned ∧ f.resDist u = layer ∧ 0 < f.resCap u x) →
    t.mem (distBase c + x.val) = layer + 1
  parent : ∀ x : Fin (size c), 0 < t.mem (distBase c + x.val) →
    t.mem (distBase c + x.val) < size c →
    ∃ p : Fin (size c), t.mem (predBase c + x.val) = p.val ∧
      f.resDist p + 1 = f.resDist x ∧ 0 < f.resCap p x

private theorem scanLayer_spec
    {layer : ℕ} {s st : Memory.State} (f : N.Flow)
    (hlay : distBase c + size c ≤ predBase c)
    (hread : ∀ t, (∀ a < distBase c, t.mem a = s.mem a) → ∀ u v : Fin (size c),
      (Memory.spec 0).clientResult t (readCap ((c, u.val), v.val)) = f.resCap u v ∧
        (Memory.spec 0).clientState t (readCap ((c, u.val), v.val)) = t)
    (hlayer_lt : layer + 1 < size c)
    (hst_low : ∀ a < distBase c, st.mem a = s.mem a)
    (hlinv : LayerInv size distBase predBase (c := c) f layer st) :
    let t_end :=
      (Memory.spec 0).clientState st
      (iterate (vertex size distBase predBase readCap) (c, layer) (size c) 0)
    (Memory.spec 0).clientResult st
      (iterate (vertex size distBase predBase readCap) (c, layer) (size c) 0) = size c ∧
    (∀ a < distBase c, t_end.mem a = s.mem a) ∧
    LayerInv size distBase predBase (c := c) f (layer + 1) t_end := by
  let M := size c
  have hmid := iterate_invariant_of (vertex size distBase predBase readCap) (c, layer)
    (fun urem (u : ℕ) t' =>
      u + urem = M ∧ ScanInv size distBase predBase (c := c) f s layer u t')
    (fun urem u t' ⟨husum, ⟨ht_low, hd_le, hd_gt, hd_eq, hd_found, hpar⟩⟩ => by
      have hu_lt : u < M := by omega
      let uFin : Fin M := ⟨u, hu_lt⟩
      unfold vertex visitVertex
      dsimp only
      rw [clientResult_bind_read, clientState_bind_read]
      by_cases hdu : t'.mem (distBase c + u) = layer
      · rw [ite_eq_left hdu, clientResult_bind, clientState_bind, clientResult_pure,
          clientState_pure]
        have hres_u : f.resDist uFin = layer := by
          have h1 : f.resDist uFin ≤ layer → t'.mem (distBase c + u) = f.resDist uFin :=
            hd_le uFin
          have h2 : layer + 1 < f.resDist uFin → t'.mem (distBase c + u) = M :=
            hd_gt uFin
          have h3 : f.resDist uFin = layer + 1 → t'.mem (distBase c + u) = layer + 1 ∨
              t'.mem (distBase c + u) = M := hd_eq uFin
          omega
        have hinn := iterate_invariant_of (neighbor size distBase predBase readCap)
          ((c, layer), u)
          (fun vrem (v : ℕ) t'' =>
            v + vrem = M ∧ ScanInv size distBase predBase (c := c) f s layer u t'' ∧
            ∀ x : Fin M, x.val < v → 0 < f.resCap uFin x → f.resDist x = layer + 1 →
              t''.mem (distBase c + x.val) = layer + 1)
          (fun vrem v t'' ⟨hvsum, ⟨hi_low, hi_le, hi_gt, hi_eq, hi_found, hi_par⟩, hi_cur⟩ => by
            have hv_lt : v < M := by omega
            let vFin : Fin M := ⟨v, hv_lt⟩
            unfold neighbor visitNeighbor
            dsimp only
            rw [clientResult_bind_read, clientState_bind_read, clientResult_bind, clientState_bind]
            obtain ⟨hrc_r, hrc_s⟩ := hread t'' hi_low uFin vFin
            rw [hrc_r, hrc_s]
            by_cases hcond : t''.mem (distBase c + v) = M ∧ 0 < f.resCap uFin vFin
            · rw [ite_eq_left hcond, clientResult_bind_write, clientState_bind_write,
                clientResult_bind_write,
                clientState_bind_write]
              simp only [client_simps]
              have hv_res : f.resDist vFin = layer + 1 := by
                have htri := f.resDist_le_add_one_of_pos_resCap hcond.2
                rw [hres_u] at htri
                have hnle : ¬ f.resDist vFin ≤ layer := fun hle => by
                  have h1 : t''.mem (distBase c + v) = f.resDist vFin := hi_le vFin hle
                  omega
                omega
              have dist_ne_pred (x : Fin M) : distBase c + x.val ≠ predBase c + v := by
                have := x.isLt
                omega
              have pred_ne_dist (x : Fin M) : predBase c + x.val ≠ distBase c + v := by omega
              refine ⟨by omega, ⟨fun a ha => ?_, fun x hx => ?_, fun x hx => ?_,
                fun x hx => ?_, fun x hx hex => ?_, fun x hpos hlt => ?_⟩,
                fun x hx hpos hx1 => ?_⟩
              all_goals dsimp -failIfUnchanged only
              · rw [Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega)]
                exact hi_low a ha
              · have hxv : x.val ≠ v := fun h => by obtain rfl : x = vFin := Fin.ext h; omega
                rw [Function.update_of_ne (dist_ne_pred x),
                  Function.update_of_ne (by omega)]
                exact hi_le x hx
              · have hxv : x.val ≠ v := fun h => by obtain rfl : x = vFin := Fin.ext h; omega
                rw [Function.update_of_ne (dist_ne_pred x),
                  Function.update_of_ne (by omega)]
                exact hi_gt x hx
              · rw [Function.update_of_ne (dist_ne_pred x)]
                by_cases hxv : x.val = v
                · left; rw [hxv, Function.update_self]
                · rw [Function.update_of_ne (by omega)]; exact hi_eq x hx
              · rw [Function.update_of_ne (dist_ne_pred x)]
                by_cases hxv : x.val = v
                · rw [hxv, Function.update_self]
                · rw [Function.update_of_ne (by omega)]; exact hi_found x hx hex
              · dsimp only at hpos hlt
                rw [Function.update_of_ne (dist_ne_pred x)] at hpos hlt
                by_cases hxv : x.val = v
                · obtain rfl : x = vFin := Fin.ext hxv
                  exact ⟨uFin, by dsimp only [vFin]; rw [Function.update_self],
                    by rw [hres_u, hv_res], hcond.2⟩
                · rw [Function.update_of_ne (by omega)] at hpos hlt
                  obtain ⟨p, hp1, hp2, hp3⟩ := hi_par x hpos hlt
                  exact ⟨p, by
                    rw [Function.update_of_ne (by omega),
                      Function.update_of_ne (pred_ne_dist x)]
                    exact hp1, hp2, hp3⟩
              · rw [Function.update_of_ne (dist_ne_pred x)]
                by_cases hxv : x.val = v
                · rw [hxv, Function.update_self]
                · rw [Function.update_of_ne (by omega)]
                  exact hi_cur x (by omega) hpos hx1
            · rw [ite_eq_right hcond]
              simp only [client_simps]
              refine ⟨by omega, ⟨hi_low, hi_le, hi_gt, hi_eq, hi_found, hi_par⟩,
                fun x hx hpos hx1 => ?_⟩
              by_cases hxv : x.val = v
              · obtain rfl : x = vFin := Fin.ext hxv
                exact (hi_eq _ hx1).resolve_right fun hM' => hcond ⟨hM', hpos⟩
              · exact hi_cur x (by omega) hpos hx1)
          (n := M) (a := 0) (s := t')
          ⟨Nat.zero_add _, ⟨ht_low, hd_le, hd_gt, hd_eq, hd_found, hpar⟩,
            fun _ hx => absurd hx (Nat.not_lt_zero _)⟩
        obtain ⟨hvsum_end, ⟨h1, h2, h3, h4, h5, h7⟩, h6⟩ := hinn
        have hv_end : (Memory.spec 0).clientResult t'
            (iterate (neighbor size distBase predBase readCap) ((c, layer), u) M 0) = M := by
          omega
        rw [hv_end] at h6
        refine ⟨by omega, ⟨h1, h2, h3, h4, fun x hx ⟨u', hu', hru', hrc'⟩ => ?_, h7⟩⟩
        by_cases hu_eq : u'.val = u
        · obtain rfl : u' = uFin := Fin.ext hu_eq
          exact h6 x x.isLt hrc' hx
        · exact h5 x hx ⟨u', by omega, hru', hrc'⟩
      · rw [ite_eq_right hdu]
        simp only [client_simps]
        refine ⟨by omega, ⟨ht_low, hd_le, hd_gt, hd_eq,
          fun x hx ⟨u', hu', hru', hrc'⟩ => ?_, hpar⟩⟩
        by_cases hu_eq : u'.val = u
        · obtain rfl : u' = uFin := Fin.ext hu_eq
          have h1 : t'.mem (distBase c + u) = f.resDist uFin :=
            hd_le uFin (le_of_eq hru')
          omega
        · exact hd_found x hx ⟨u', by omega, hru', hrc'⟩)
    (n := M) (a := 0) (s := st)
    ⟨Nat.zero_add _, ⟨hst_low, fun x hx => (hlinv.1 x).1 hx,
      fun x hx => (hlinv.1 x).2 (by omega),
      fun x hx => Or.inr ((hlinv.1 x).2 (by omega)),
      fun _ _ ⟨_, hu, _⟩ => absurd hu (Nat.not_lt_zero _),
      hlinv.2⟩⟩
  obtain ⟨husum_end, ⟨hm_low, hm_le, hm_gt, _, hm_found, hm_par⟩⟩ := hmid
  have hu_end : (Memory.spec 0).clientResult st
      (iterate (vertex size distBase predBase readCap) (c, layer) M 0) = M := by omega
  rw [hu_end] at hm_found
  refine ⟨hu_end, hm_low, ⟨fun x => ⟨fun hx => ?_, fun hx => hm_gt x hx⟩, hm_par⟩⟩
  by_cases hx_eq : f.resDist x = layer + 1
  · have hcard : layer + 1 < Fintype.card (Fin M) := by rw [Fintype.card_fin]; exact hlayer_lt
    obtain ⟨u', hru', hrc'⟩ := f.exists_pred_of_resDist_eq_succ hcard hx_eq
    rw [hx_eq]
    exact hm_found x hx_eq ⟨u', u'.isLt, hru', hrc'⟩
  · exact hm_le x (by omega)

/-- The layered search preserves memory below the distance array and records exact residual
distances and valid predecessors. The capacity reader may consult any preserved part of memory. -/
theorem search_spec {s : Memory.State} (f : N.Flow)
    (hlay : distBase c + size c ≤ predBase c)
    (hread : ∀ t, (∀ a < distBase c, t.mem a = s.mem a) → ∀ u v : Fin (size c),
      (Memory.spec 0).clientResult t (readCap ((c, u.val), v.val)) = f.resCap u v ∧
        (Memory.spec 0).clientState t (readCap ((c, u.val), v.val)) = t) :
    let t := (Memory.spec 0).clientState s
      (search size (fun c i => distBase c + i) (fun c i => predBase c + i)
        (visitLayer size (visitVertex size (fun c i => distBase c + i)
          (visitNeighbor size (fun c i => distBase c + i) (fun c i => predBase c + i) readCap)))
        (c, N.s.val))
    (∀ a < distBase c, t.mem a = s.mem a) ∧
      (∀ x : Fin (size c), t.mem (distBase c + x.val) = f.resDist x) ∧
      (∀ x : Fin (size c), 0 < f.resDist x → f.resDist x < size c →
        ∃ u : Fin (size c),
          t.mem (predBase c + x.val) = u.val ∧
          f.resDist u + 1 = f.resDist x ∧
          0 < f.resCap u x) := by
  intro t
  let M := size c
  set s1 := (Memory.spec 0).clientState s (fillConstProg (distBase c) M M)
  have hfill := fillConstProg_state (distBase c) M M s
  set s2 : Memory.State :=
    ⟨Function.update (Function.update s1.mem (distBase c + N.s.val) 0)
      (predBase c + N.s.val) N.s.val, s1.frontier⟩
  have hsrc := N.s.isLt
  have hs2_low : ∀ a < distBase c, s2.mem a = s.mem a := by
    intro a ha
    have hne1 : a ≠ (predBase c + N.s.val) := by omega
    have hne2 : a ≠ (distBase c + N.s.val) := by omega
    dsimp only [s2]
    rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
    exact hfill.2 a (Or.inl ha)
  have hdist_fill : ∀ x : Fin (size c), s1.mem (distBase c + x.val) = size c := fun x =>
    hfill.1 x.val x.isLt
  have hinv0 : LayerInv size distBase predBase (c := c) f 0 s2 := by
    refine ⟨fun x => ⟨fun hle => ?_, fun hgt => ?_⟩, fun x hpos hlt => ?_⟩
    · have hx0 : f.resDist x = 0 := Nat.eq_zero_of_le_zero hle
      have hxs : x = N.s := f.eq_source_of_resDist_eq_zero hx0
      subst hxs
      dsimp only [s2]
      rw [Function.update_of_ne (by omega), Function.update_self, hx0]
    · have hxs : x ≠ N.s := fun h => by
        rw [h] at hgt
        exact (Nat.not_lt_zero _) (f.resDist_source ▸ hgt)
      have hxne : x.val ≠ N.s.val := fun h => hxs (Fin.ext h)
      have hx := x.isLt
      dsimp only [s2]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hdist_fill x
    · have hx := x.isLt
      by_cases hx0 : x.val = N.s.val
      · dsimp only [s2] at hpos
        rw [hx0, Function.update_of_ne (by omega), Function.update_self] at hpos
        omega
      · dsimp only [s2] at hlt
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          hdist_fill x] at hlt
        omega
  have hlayers := iterate_invariant_of (layerStep size distBase predBase readCap) c
    (fun rem (layer : ℕ) st =>
      layer + rem = M - 1 ∧ (∀ a < distBase c, st.mem a = s.mem a) ∧
        LayerInv size distBase predBase (c := c) f layer st)
    (fun rem layer st ⟨hsum, hst_low, hlinv⟩ => by
      have hlayer_lt : layer + 1 < M := by omega
      obtain ⟨_, hm_low, hm_inv⟩ := scanLayer_spec size distBase predBase readCap f hlay hread
        hlayer_lt hst_low hlinv
      unfold layerStep visitLayer
      dsimp only
      rw [clientResult_bind_read, clientState_bind_read, clientResult_bind,
        clientState_bind, clientResult_pure, clientState_pure]
      exact ⟨by omega, hm_low, hm_inv⟩)
    (n := M - 1) (a := 0) (s := s2) ⟨Nat.zero_add _, hs2_low, hinv0⟩
  obtain ⟨hsum_end, hs3_low, hinv_end⟩ := hlayers
  set s3 := (Memory.spec 0).clientState s2
    (iterate (layerStep size distBase predBase readCap) c (M - 1) 0)
  have hlay_eq : ((Memory.spec 0).clientResult s2
      (iterate (layerStep size distBase predBase readCap) c (M - 1) 0)) = M - 1 := by omega
  rw [hlay_eq] at hinv_end
  have ht_eq : t = s3 := by
    change (Memory.spec 0).clientState s
      (search size (fun c i => distBase c + i) (fun c i => predBase c + i)
        (layerStep size distBase predBase readCap) (c, N.s.val)) = s3
    unfold search
    dsimp only
    rw [clientState_bind, clientState_bind_write, clientState_bind_write,
      clientState_bind, clientState_pure]
    rfl
  rw [ht_eq]
  refine ⟨hs3_low, ?_⟩
  have hdist_all : ∀ x : Fin M, s3.mem (distBase c + x.val) = f.resDist x := by
    intro x
    have hle_card : f.resDist x ≤ M := by simpa [Fintype.card_fin] using f.resDist_le_card x
    by_cases hx : f.resDist x ≤ M - 1
    · exact (hinv_end.1 x).1 hx
    · have hxM : f.resDist x = M := by omega
      rw [(hinv_end.1 x).2 (by omega), hxM]
  refine ⟨hdist_all, fun x hpos hlt => ?_⟩
  rw [← hdist_all x] at hpos hlt
  exact hinv_end.2 x hpos hlt

/-- Follow the predecessor function `rem` times from `cur`, listing the visited vertices in reverse
order. The list ends at `cur` and starts at the source under the hypotheses of `buildPath_props`. -/
@[expose] def buildPath {M : ℕ} (parOf : Fin M → Fin M) : ℕ → Fin M → List (Fin M)
  | 0, cur => [cur]
  | rem + 1, cur => buildPath parOf rem (parOf cur) ++ [cur]

private theorem buildPath_ne_nil {M : ℕ} (parOf : Fin M → Fin M) :
    ∀ rem cur, buildPath parOf rem cur ≠ []
  | 0, _ => List.cons_ne_nil _ _
  | _ + 1, cur => List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil cur [])

/-- The last vertex of the reconstructed path is the supplied target. -/
theorem buildPath_getLast? {M : ℕ} (parOf : Fin M → Fin M) :
    ∀ rem cur, (buildPath parOf rem cur).getLast? = some cur
  | 0, _ => rfl
  | rem + 1, cur => by
    unfold buildPath
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil cur [])]
    rfl

/-- Valid predecessors give a simple path from the source with positive residual capacities. -/
theorem buildPath_props {M : ℕ} {N : Network (Fin M)} (f : N.Flow)
    (parOf : Fin M → Fin M)
    (hpar : ∀ x : Fin M, 0 < f.resDist x → f.resDist x < M →
      f.resDist (parOf x) + 1 = f.resDist x ∧ 0 < f.resCap (parOf x) x) :
    ∀ rem (cur : Fin M), rem < M → f.resDist cur = rem →
      (buildPath parOf rem cur).head? = some N.s ∧
      (∀ z ∈ buildPath parOf rem cur, f.resDist z ≤ rem) ∧
      (buildPath parOf rem cur).Nodup ∧
      (∀ e ∈ List.consecutivePairs (buildPath parOf rem cur), 1 ≤ f.resCap e.1 e.2)
  | 0, cur, _, hcur => by
    have hs : cur = N.s := f.eq_source_of_resDist_eq_zero hcur
    refine ⟨by simp [buildPath, hs], ?_, List.nodup_singleton cur, by simp [buildPath]⟩
    intro z hz
    simp only [buildPath, List.mem_singleton] at hz
    subst hz
    exact le_of_eq hcur
  | rem + 1, cur, hrem, hcur => by
    obtain ⟨hd_p, hrc_p⟩ := hpar cur (by omega) (by omega)
    have hp_rem : f.resDist (parOf cur) = rem := by omega
    obtain ⟨hhead, hle, hnd, harcs⟩ := buildPath_props f parOf hpar rem (parOf cur)
      (by omega) hp_rem
    have hne := buildPath_ne_nil parOf rem (parOf cur)
    have hlast := buildPath_getLast? parOf rem (parOf cur)
    unfold buildPath
    refine ⟨by rw [List.head?_append_of_ne_nil _ hne]; exact hhead, ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with hz1 | hz2
      · exact (hle z hz1).trans (Nat.le_succ rem)
      · simp only [List.mem_singleton] at hz2; subst hz2; omega
    · refine List.Nodup.append hnd (List.nodup_singleton cur) fun a ha hb => ?_
      simp only [List.mem_singleton] at hb
      subst hb
      have := hle a ha
      omega
    · rw [List.consecutivePairs_append_singleton hne hlast]
      intro e he
      rcases List.mem_append.mp he with he1 | he2
      · exact harcs e he1
      · simp only [List.mem_singleton] at he2; subst he2; exact hrc_p


private theorem length_buildPath {M : ℕ} (parOf : Fin M → Fin M) :
    ∀ rem cur, (buildPath parOf rem cur).length = rem + 1
  | 0, _ => rfl
  | rem + 1, cur => by
    rw [buildPath, List.length_append, length_buildPath parOf rem (parOf cur)]
    rfl

/-- The reconstructed path has one edge per predecessor step. -/
theorem length_pathArcs_buildPath {M : ℕ} (parOf : Fin M → Fin M) (rem : ℕ)
    (cur : Fin M) : (List.consecutivePairs (buildPath parOf rem cur)).length = rem := by
  have h := List.length_consecutivePairs_add_one (buildPath_ne_nil parOf rem cur)
  rw [length_buildPath] at h
  omega

/-- The final edge comes from the target's predecessor. -/
theorem pathArcs_buildPath_succ {M : ℕ} (parOf : Fin M → Fin M) (rem : ℕ)
    (cur : Fin M) :
    List.consecutivePairs (buildPath parOf (rem + 1) cur) =
      List.consecutivePairs (buildPath parOf rem (parOf cur)) ++ [(parOf cur, cur)] := by
  rw [buildPath]
  exact List.consecutivePairs_append_singleton (buildPath_ne_nil parOf rem (parOf cur))
    (buildPath_getLast? parOf rem (parOf cur))

/-- A backwards walk applying one augmentation per predecessor edge updates exactly the
flow entries on the path and their reverses. The step contract supplies the two flow updates;
the frame guarantees that subsequent steps can still read the predecessor table. -/
theorem iterate_augment_spec {m : ℕ} {N : Network (Fin m)} {σ : Type}
    (step : σ × ℕ → Memory.Prog ℕ) (env : σ) (f : N.Flow) (amount : ℕ)
    (parOf : Fin m → Fin m) (predCell : Fin m → ℕ) (flowCell : Fin m → Fin m → ℕ)
    (frame : Set ℕ) (hpred : ∀ x, predCell x ∈ frame)
    (hframe : ∀ (i : ℕ) (a : ℕ), a ∈ frame → PreservesAt a (step (env, i)))
    (hpar : ∀ x : Fin m, 0 < f.resDist x → f.resDist x < m →
      f.resDist (parOf x) + 1 = f.resDist x ∧ 0 < f.resCap (parOf x) x)
    (hstep : ∀ (s : Memory.State) (v : Fin m), 0 < f.resDist v → f.resDist v < m →
      s.mem (predCell v) = (parOf v).val →
      s.mem (flowCell (parOf v) v) = f (parOf v) v →
      s.mem (flowCell v (parOf v)) = f v (parOf v) →
      (Memory.spec 0).clientResult s (step (env, v.val)) = (parOf v).val ∧
      let t := (Memory.spec 0).clientState s (step (env, v.val))
      ∀ x y : Fin m, t.mem (flowCell x y) =
        if (x, y) = (parOf v, v) then f x y + (amount - min amount (f y x))
        else if (y, x) = (parOf v, v) then f x y - min amount (f x y)
        else s.mem (flowCell x y)) :
    ∀ rem (cur : Fin m) (s : Memory.State), rem < m → f.resDist cur = rem →
      (∀ x : Fin m, 0 < f.resDist x → f.resDist x < m →
        s.mem (predCell x) = (parOf x).val) →
      (∀ x y : Fin m,
        ((x, y) ∈ (buildPath parOf rem cur).consecutivePairs ∨
          (y, x) ∈ (buildPath parOf rem cur).consecutivePairs) →
        s.mem (flowCell x y) = f x y) →
      let t := (Memory.spec 0).clientState s (iterate step env rem cur.val)
      (∀ a ∈ frame, t.mem a = s.mem a) ∧
      ∀ x y : Fin m, t.mem (flowCell x y) =
        if (x, y) ∈ (buildPath parOf rem cur).consecutivePairs then
          f x y + (amount - min amount (f y x))
        else if (y, x) ∈ (buildPath parOf rem cur).consecutivePairs then
          f x y - min amount (f x y)
        else s.mem (flowCell x y)
  | 0, cur, s, _, _, _, _ => by
    refine ⟨fun _ _ => rfl, fun x y => ?_⟩
    simp only [iterate, buildPath, List.consecutivePairs_singleton, List.not_mem_nil, ↓reduceIte]
    rfl
  | rem + 1, cur, s, hrem, hcur, hp_mem, hf_sub => by
    have hpos : 0 < f.resDist cur := by omega
    have hlt : f.resDist cur < m := by omega
    have hp_rem : f.resDist (parOf cur) = rem := by
      have := (hpar cur hpos hlt).1
      omega
    have harcs_eq := pathArcs_buildPath_succ parOf rem cur
    have hf_rev := hf_sub cur (parOf cur) (Or.inr (by rw [harcs_eq]; simp))
    have hf_fwd := hf_sub (parOf cur) cur (Or.inl (by rw [harcs_eq]; simp))
    obtain ⟨hres, hflow⟩ := hstep s cur hpos hlt (hp_mem cur hpos hlt) hf_fwd hf_rev
    let s' := (Memory.spec 0).clientState s (step (env, cur.val))
    have hp_mem' : ∀ x : Fin m, 0 < f.resDist x → f.resDist x < m →
        s'.mem (predCell x) = (parOf x).val :=
      fun x hx1 hx2 => (hframe _ _ (hpred x) s).trans (hp_mem x hx1 hx2)
    obtain ⟨_, hle_rem, _, _⟩ := buildPath_props f parOf hpar rem (parOf cur) (by omega) hp_rem
    have hdisj : ∀ a b : Fin m, (a, b) ∈ List.consecutivePairs (buildPath parOf rem (parOf cur)) →
        a ≠ cur ∧ b ≠ cur := by
      intro a b hab
      have ha := hle_rem a (List.fst_mem_of_mem_consecutivePairs hab)
      have hb := hle_rem b (List.snd_mem_of_mem_consecutivePairs hab)
      exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩
    have hf_sub1 : ∀ x y : Fin m,
        ((x, y) ∈ List.consecutivePairs (buildPath parOf rem (parOf cur)) ∨
          (y, x) ∈ List.consecutivePairs (buildPath parOf rem (parOf cur))) →
        s'.mem (flowCell x y) = f x y := by
      intro x y hmem
      obtain ⟨hx, hy⟩ := hmem.elim (hdisj x y) fun h => (hdisj y x h).symm
      rw [hflow x y, ite_eq_right fun e => hy (Prod.mk.inj e).2,
        ite_eq_right fun e => hx (Prod.mk.inj e).2]
      rw [harcs_eq] at hf_sub
      exact hf_sub x y (hmem.imp (List.mem_append_left _) (List.mem_append_left _))
    have ih := iterate_augment_spec step env f amount parOf predCell flowCell frame hpred hframe
      hpar hstep rem (parOf cur) s' (by omega) hp_rem hp_mem' hf_sub1
    dsimp only [iterate]
    rw [clientState_bind, hres]
    refine ⟨fun a ha => (ih.1 a ha).trans (hframe _ _ ha s), fun x y => ?_⟩
    rw [ih.2 x y, hflow x y, harcs_eq]
    simp only [List.mem_append, List.mem_singleton]
    by_cases hxy : (x, y) ∈ (buildPath parOf rem (parOf cur)).consecutivePairs
    · simp only [hxy, true_or, ↓reduceIte]
    by_cases hyx : (y, x) ∈ (buildPath parOf rem (parOf cur)).consecutivePairs
    · have hlast : (x, y) ≠ (parOf cur, cur) :=
        fun h => (hdisj y x hyx).1 (Prod.mk.inj h).2
      simp only [hxy, hyx, hlast, false_or, true_or, ↓reduceIte]
    · simp only [hxy, hyx, false_or, ↓reduceIte]

end Cslib.Algorithms.WordRAM.ResidualBfs
