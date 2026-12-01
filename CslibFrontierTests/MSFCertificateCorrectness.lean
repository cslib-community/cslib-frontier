/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Certificate.Correctness

/-!
# Tests for the correctness of the certificate procedure

Non-vacuity witness for Claim 3.5 and Lemma 3.7 on a triangle on vertices `0, 1, 2` with a
self-loop `3` at `2`, weighted by index, using `msf` as the exact minimum spanning forest
subroutine (`Config.ExactMsf`).

With `γ = 2`, the root has `t = 2` blocks of two rounds and `r = 64`. Every edge acts in round `0`
with estimate *find*. With `n = 3`, the portals satisfy `64 · #P ≤ 6 · 2`, so there are none, no
vertex ever has a spoke, every edge prefers *find* in every round, and round `0` lies in a block
followed by another block with a *find* preference: it is good. Every child receives no edge, so no
edge has an error in any call, and `supported_certificate_root_of_forall_not_hasError` concludes
that every edge of the triangle and the self-loop is supported by the returned forest.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.MSFCertificateCorrectness

open Cslib Cslib.Query Cslib.Query.Certificate Cslib.Multigraph Finset

/-- The ends of the four edges: triangle `0, 1, 2` and self-loop `3` at `2`. -/
def ends : Fin 4 → Sym2 (Fin 3)
  | 0 => s(0, 1)
  | 1 => s(1, 2)
  | 2 => s(0, 2)
  | 3 => s(2, 2)

/-- Weights: the index of the edge. -/
def w : Fin 4 → ℕ := Fin.val

theorem levelT_sq_pos {γ : ℕ} (hγ : 0 < γ) (d : ℕ+) : 0 < levelT γ d ^ 2 := by
  have := d.pos
  simp only [levelT]
  positivity

/-- The root instance: all four edges on the three vertices. -/
abbrev root : Instance (Fin 3) (Fin 4) := Instance.root univ ends univ

theorem root_wellFormed : root.WellFormed :=
  Instance.wellFormed_root fun _ _ _ _ => mem_univ _

theorem hw : Function.Injective w := Fin.val_injective

theorem hS : ∀ e ∈ (univ : Finset (Fin 4)), ∀ v ∈ ends e, v ∈ (univ : Finset (Fin 3)) :=
  fun _ _ _ _ => mem_univ _

/-- `γ = 2`, every edge in round `0`, every estimate *find*, and `msf` as the exact call. -/
noncomputable def cfg : Config (Fin 3) (Fin 4) where
  γ := 2
  sched inst _ := ⟨0, levelT_sq_pos Nat.zero_lt_two inst.level⟩
  est _ _ _ := pure fun _ => .find
  msfSub ends S := pure (msf ends w S)

theorem hmsf : cfg.ExactMsf w := fun _ _ => rfl

theorem levelT_root : levelT cfg.γ root.level = 2 := by
  simp [cfg, levelT]

/-- No vertex has a spoke at the start of rounds `0` to `4`: there are no portals. -/
theorem spoke_eq_none {j : ℕ} (hj : j ≤ 4) (v : Fin 3) :
    (snapshot cfg (LEQuery.keyOracle w) root j).state.spoke v = none := by
  rcases hs : (snapshot cfg (LEQuery.keyOracle w) root j).state.spoke v with _ | s
  · rfl
  · have hinv := (invariant_snapshot hw hmsf root_wellFormed j).state
    have hP := card_portals_snapshot_mul_le cfg (LEQuery.keyOracle w) root j
    rw [levelT_root] at hP
    have hr : levelR cfg.γ root.level = 64 := by simp [levelR, levelT, cfg]
    have h3 : #root.vertices = 3 := by simp
    rw [hr, h3] at hP
    have hj2 : j / 2 ≤ 2 := by omega
    have h0 : #(snapshot cfg (LEQuery.keyOracle w) root j).state.portals = 0 := by
      have := Nat.mul_le_mul_left (2 * 3) hj2
      omega
    have := hinv.proj_mem_portals v s hs
    rw [card_eq_zero.1 h0] at this
    simp at this

/-- Every edge prefers *find* at the start of rounds `0` to `4`. -/
theorem prefSeq_eq_find {j : ℕ} (hj : j ≤ 4) (e : Fin 4) : prefSeq cfg w root e j = .find := by
  rw [prefSeq_eq, pref_eq_find_iff]
  refine prefersFind_of_not_projectable fun hp => ?_
  have := hp.isSome_spoke (Sym2.out_fst_mem _)
  rw [spoke_eq_none hj] at this
  simp at this

/-- No edge has an error at the root. -/
theorem not_hasError_root (e : Fin 4) : ¬HasError cfg w root e := by
  have hsched : (cfg.sched root e : ℕ) = 0 := rfl
  rw [hasError_iff, hsched, levelT_root]
  rintro (hbad | hest)
  · rcases hbad with ⟨h, -⟩ | ⟨-, h⟩
    · rw [prefSeq_eq_find (by omega)] at h
      cases h
    · have := h 2 (by norm_num) (by norm_num)
      rw [prefSeq_eq_find (by omega)] at this
      cases this
  · rw [prefSeq_eq] at hest
    refine ne_of_maskAction_ne hest ?_
    rw [← prefSeq_eq, prefSeq_eq_find (by omega)]
    rfl

/-- The children of the root receive no edge. -/
theorem edges_child_root (i : ℕ) : (child cfg (LEQuery.keyOracle w) root i).edges = ∅ := by
  rw [edges_child]
  refine filter_false_of_mem fun e he h => ?_
  have hi : i = 0 := (mem_filter.1 he).2.symm
  subst hi
  have hpref : pref w (snapshot cfg (LEQuery.keyOracle w) root 0).state e = .find := by
    rw [← prefSeq_eq]; exact prefSeq_eq_find (by norm_num) e
  have hne : estimate cfg (LEQuery.keyOracle w) root 0 e ≠
      pref w (snapshot cfg (LEQuery.keyOracle w) root 0).state e := by
    rw [h, hpref]; decide
  exact ne_of_maskAction_ne hne (by rw [hpref]; rfl)

/-- **Lemma 3.7 applies**: no error occurs in any call, so every edge of the triangle and the
self-loop is supported by the returned forest. -/
example (e : Fin 4) :
    Supported ends w
      ↑((certificate cfg root).eval (LEQuery.keyOracle w)).forest e := by
  refine supported_certificate_root_of_forall_not_hasError hw hmsf hS (mem_univ e) ?_
  intro c hc he
  have hS0 : root.edges ≠ ∅ := ne_empty_of_mem (mem_univ (0 : Fin 4))
  rw [calls_eq] at hc
  simp only [hS0, ↓reduceIte, List.mem_cons, List.mem_flatMap, List.mem_range] at hc
  rcases hc with rfl | ⟨i, -, hci⟩
  · exact not_hasError_root e
  · split at hci
    · rw [calls_eq, edges_child_root] at hci
      simp only [↓reduceIte, List.mem_singleton] at hci
      subst hci
      rw [edges_child_root] at he
      simp at he
    · simp at hci

end CslibFrontierTests.MSFCertificateCorrectness
