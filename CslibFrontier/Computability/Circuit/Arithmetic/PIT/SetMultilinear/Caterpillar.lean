/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.PIT.SetMultilinear.Circuit
import Mathlib.Tactic.Ring

/-!
# Zero-blowup caterpillar decomposition of syntactically set-multilinear circuits

Given a syntactically set-multilinear DAG circuit `C : SMCircuit R d t` over any commutative
semiring `R` of size `s = C.size ≥ 1`, depth `Δ = C.depth`, root degree
`k = (C.blocks C.root).card ≥ 1`, and block-size cap `D ≥ 1`, let `τ = D / 2 + 1`. Selecting a
deterministic antichain of pivot gates `pivotList C D` (`mul` gates with `|B| ≥ τ` and both
children `< τ` when `D ≥ 2`; variable leaves of the minimum root block when `D = 1`) and
differentiating formally with respect to each pivot in sequence while killing earlier pivots
decomposes `C.poly` into a sum of at most `s ^ ((k - 1) / τ)` products of at most
`1 + (k - 1) / τ` factors partitioning `C.blocks C.root` into nonempty subsets of size at most `D`.
Every factor circuit has exact size `s` (zero size blowup at every recursion depth) and depth at
most `Δ`.

## Main definitions

* `Cslib.Circuits.Arithmetic.SetMultilinearPIT.SMCircuit.kill`: replace a set of gates by typed
  `zero` leaves.
* `SMCircuit.scalarDeriv`, `SMCircuit.diffAt`: formal scalar and polynomial partial derivative with
  respect to a gate `u`, folding degree-zero derivatives into unary `scale` gates.
* `SMCircuit.isPivotGate`, `SMCircuit.pivotList`, `SMCircuit.scanKilled`: deterministic pivot
  extraction.
* `SMCircuit.termPoly`, `SMCircuit.decompPoly`, `SMCircuit.caterpillarDecomp`,
  `SMCircuit.decompBuildGates`: recursive caterpillar decomposition and intermediate gate count.

## Main results

* `SMCircuit.poly_kill_eq_add_mul_diff`: single-step affine-linear differentiation identity.
* `SMCircuit.caterpillarDecomp_spec`: exact polynomial equality, term-count bound
  `s ^ ((k - 1) / τ)`, factor-count bound `1 + (k - 1) / τ`, disjoint partition, exact size `s`,
  depth bound `≤ Δ`, and factor degree cap `1 ≤ |S| ≤ D`.
* `SMCircuit.decompBuildGates_le`: intermediate gate copy count bounded by
  `((k - 1) / τ) * s ^ (1 + (k - 1) / τ)`.
-/

public section

namespace Cslib.Circuits.Arithmetic.SetMultilinearPIT

open Finset

namespace SMCircuit

variable {R : Type*} {d t : ℕ}

/-! ### Killing gates, formal partial derivatives, and zero-blowup caterpillar decomposition -/

/-- Replace every gate in `killed` with a typed `zero` leaf, keeping size, blocks, and root. -/
@[expose] def kill (C : SMCircuit R d t) (killed : Finset (Fin C.size)) : SMCircuit R d t where
  size := C.size
  gates i := if i ∈ killed then .zero (C.blocks i) else C.gates i
  blocks := C.blocks
  blocks_nonempty := C.blocks_nonempty
  typed i := by
    by_cases hk : i ∈ killed
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      exact C.typed i
  root := C.root

theorem kill_gates (C : SMCircuit R d t) (killed : Finset (Fin C.size)) (i : Fin C.size) :
    (C.kill killed).gates i = if i ∈ killed then .zero (C.blocks i) else C.gates i := rfl

theorem polyAt_kill_empty [CommSemiring R] (C : SMCircuit R d t) (i : Fin C.size) :
    (C.kill ∅).polyAt i = C.polyAt i := by
  rw [polyAt_eq (C.kill ∅) i, polyAt_eq C i, kill_gates]
  rw [ite_eq_right (notMem_empty i)]
  cases h : C.gates i with
  | var _ _ _ => rfl
  | zero _ => rfl
  | scale g c => exact congrArg (MvPolynomial.C c * ·) (C.polyAt_kill_empty (liftChild g))
  | add g₁ g₂ =>
    exact congrArg₂ (· + ·)
      (C.polyAt_kill_empty (liftChild g₁)) (C.polyAt_kill_empty (liftChild g₂))
  | mul g₁ g₂ =>
    exact congrArg₂ (· * ·)
      (C.polyAt_kill_empty (liftChild g₁)) (C.polyAt_kill_empty (liftChild g₂))
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

/-- Formal scalar derivative `∂(kill C killed)(i) / ∂u` for gates with `C.blocks i = C.blocks u`.
Returns `0` for gates of other types. -/
@[expose] def scalarDeriv [CommSemiring R] (C : SMCircuit R d t)
    (killed : Finset (Fin C.size)) (u i : Fin C.size) : R :=
  if i ∈ killed then 0
  else if i = u then 1
  else if C.blocks i = C.blocks u then
    match C.gates i with
    | .var _ _ _ => 0
    | .zero _ => 0
    | .scale g c => c * C.scalarDeriv killed u (liftChild g)
    | .add g₁ g₂ =>
      C.scalarDeriv killed u (liftChild g₁) + C.scalarDeriv killed u (liftChild g₂)
    | .mul _ _ => 0
  else 0
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

/-- Zero-blowup formal partial derivative `∂(kill C killed) / ∂u` with respect to gate `u`.
Preserves `size = C.size` and topological gate indexing: gates `i` with `B(u) ⊊ B(i)` compute
`∂i / ∂u` on type `B(i) \ B(u)` (folding scalar derivatives on `B(g) = B(u)` into unary `scale`
gates), gates with `B(u) = B(i)` become `zero`, and gates with `¬(B(u) ⊆ B(i))` keep their
`kill`-semantics unchanged. -/
@[expose] def diffAt [CommSemiring R] (C : SMCircuit R d t) (killed : Finset (Fin C.size))
    (u : Fin C.size) : SMCircuit R d t where
  size := C.size
  blocks i := if C.blocks u ⊂ C.blocks i then C.blocks i \ C.blocks u else C.blocks i
  blocks_nonempty i := by
    by_cases hs : C.blocks u ⊂ C.blocks i
    · rw [ite_eq_left hs]
      exact Finset.sdiff_nonempty.mpr hs.not_subset
    · rw [ite_eq_right hs]
      exact C.blocks_nonempty i
  gates i :=
    if hsub : C.blocks u ⊂ C.blocks i then
      if i ∈ killed then .zero (C.blocks i \ C.blocks u)
      else match C.gates i with
        | .var _ _ _ => .zero (C.blocks i \ C.blocks u)
        | .zero _ => .zero (C.blocks i \ C.blocks u)
        | .scale g c => .scale g c
        | .add g₁ g₂ => .add g₁ g₂
        | .mul g₁ g₂ =>
          if C.blocks u = C.blocks (liftChild g₁) then
            .scale g₂ (C.scalarDeriv killed u (liftChild g₁))
          else if C.blocks u ⊂ C.blocks (liftChild g₁) then
            .mul g₁ g₂
          else if C.blocks u = C.blocks (liftChild g₂) then
            .scale g₁ (C.scalarDeriv killed u (liftChild g₂))
          else if C.blocks u ⊂ C.blocks (liftChild g₂) then
            .mul g₁ g₂
          else .zero (C.blocks i \ C.blocks u)
    else if C.blocks u = C.blocks i then .zero (C.blocks i)
    else if i ∈ killed then .zero (C.blocks i)
    else C.gates i
  typed i := by
    have ht := C.typed i
    have hune : (C.blocks u).Nonempty := C.blocks_nonempty u
    by_cases hsub : C.blocks u ⊂ C.blocks i
    · simp only [hsub, ↓reduceDIte, ↓reduceIte]
      by_cases hk : i ∈ killed
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        cases hg : C.gates i with
        | var _ _ _ => rfl
        | zero _ => rfl
        | scale g c =>
          rw [hg] at ht; rw [ht] at hsub ⊢
          simp [hsub]
        | add g₁ g₂ =>
          rw [hg] at ht; rcases ht with ⟨h1, h2⟩
          rw [h1] at hsub ⊢
          have hsub2 : C.blocks u ⊂ C.blocks (liftChild g₂) := h2 ▸ hsub
          simp [hsub2, h2]
        | mul g₁ g₂ =>
          rw [hg] at ht; rcases ht with ⟨hdisj, hunion⟩; dsimp only
          have hnot2_of_sub1 : C.blocks u ⊆ C.blocks (liftChild g₁) →
              ¬ C.blocks u ⊂ C.blocks (liftChild g₂) := by
            intro hs1 hs2
            obtain ⟨b, hb⟩ := hune
            exact disjoint_left.mp hdisj (hs1 hb) (hs2.subset hb)
          have hnot1_of_sub2 : C.blocks u ⊆ C.blocks (liftChild g₂) →
              ¬ C.blocks u ⊂ C.blocks (liftChild g₁) := by
            intro hs2 hs1
            obtain ⟨b, hb⟩ := hune
            exact disjoint_left.mp hdisj (hs1.subset hb) (hs2 hb)
          split_ifs with he1 hs1 he2 hs2
          · dsimp only
            rw [ite_eq_right (hnot2_of_sub1 he1.subset), hunion, he1]
            exact Finset.union_sdiff_cancel_left hdisj
          · dsimp only
            rw [ite_eq_left hs1, ite_eq_right (hnot2_of_sub1 hs1.subset), hunion]
            refine ⟨hdisj.mono_left sdiff_subset, ?_⟩
            rw [Finset.union_sdiff_distrib,
              Finset.sdiff_eq_self_of_disjoint (hdisj.symm.mono_right hs1.subset)]
          · dsimp only
            rw [ite_eq_right (hnot1_of_sub2 he2.subset), hunion, he2]
            exact Finset.union_sdiff_cancel_right hdisj
          · dsimp only
            rw [ite_eq_right (hnot1_of_sub2 hs2.subset), ite_eq_left hs2, hunion]
            refine ⟨hdisj.mono_right sdiff_subset, ?_⟩
            rw [Finset.union_sdiff_distrib,
              Finset.sdiff_eq_self_of_disjoint (hdisj.mono_right hs2.subset)]
          · rfl
    · simp only [hsub, ↓reduceDIte, ↓reduceIte]
      by_cases heq : C.blocks u = C.blocks i
      · simp [heq]
      · simp only [heq, ↓reduceIte]
        have hnsub : ¬ C.blocks u ⊆ C.blocks i := fun hs =>
          hsub (Finset.ssubset_iff_subset_ne.mpr ⟨hs, heq⟩)
        by_cases hk : i ∈ killed
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          cases hg : C.gates i with
          | var j _ _ => rw [hg] at ht; exact ht
          | zero B => rw [hg] at ht; exact ht
          | scale g _ =>
            rw [hg] at ht; rw [ht] at hnsub ⊢; dsimp only
            rw [ite_eq_right (fun hs : C.blocks u ⊂ C.blocks (liftChild g) => hnsub hs.subset)]
          | add g₁ g₂ =>
            rw [hg] at ht; rcases ht with ⟨h1, h2⟩; rw [h1] at hnsub ⊢; dsimp only
            rw [ite_eq_right (fun hs : C.blocks u ⊂ C.blocks (liftChild g₁) => hnsub hs.subset),
              ite_eq_right (fun hs : C.blocks u ⊂ C.blocks (liftChild g₂) =>
                hnsub (h2 ▸ hs.subset))]
            exact ⟨rfl, h2⟩
          | mul g₁ g₂ =>
            rw [hg] at ht; rcases ht with ⟨hdisj, hunion⟩; dsimp only
            have hns1 : ¬ C.blocks u ⊂ C.blocks (liftChild g₁) := fun hs =>
              hnsub (hs.subset.trans (hunion ▸ subset_union_left))
            have hns2 : ¬ C.blocks u ⊂ C.blocks (liftChild g₂) := fun hs =>
              hnsub (hs.subset.trans (hunion ▸ subset_union_right))
            rw [ite_eq_right hns1, ite_eq_right hns2]
            exact ⟨hdisj, hunion⟩
  root := C.root

theorem scalarDeriv_eq [CommSemiring R] (C : SMCircuit R d t)
    (killed : Finset (Fin C.size)) (u i : Fin C.size) :
    C.scalarDeriv killed u i =
      if i ∈ killed then 0
      else if i = u then 1
      else if C.blocks i = C.blocks u then
        match C.gates i with
        | .var _ _ _ => 0
        | .zero _ => 0
        | .scale g c => c * C.scalarDeriv killed u (liftChild g)
        | .add g₁ g₂ =>
          C.scalarDeriv killed u (liftChild g₁) + C.scalarDeriv killed u (liftChild g₂)
        | .mul _ _ => 0
      else 0 := by
  rw [scalarDeriv]

theorem diffAt_gates [CommSemiring R] (C : SMCircuit R d t)
    (killed : Finset (Fin C.size)) (u i : Fin C.size) :
    (C.diffAt killed u).gates i =
      if C.blocks u ⊂ C.blocks i then
        if i ∈ killed then .zero (C.blocks i \ C.blocks u)
        else match C.gates i with
          | .var _ _ _ => .zero (C.blocks i \ C.blocks u)
          | .zero _ => .zero (C.blocks i \ C.blocks u)
          | .scale g c => .scale g c
          | .add g₁ g₂ => .add g₁ g₂
          | .mul g₁ g₂ =>
            if C.blocks u = C.blocks (liftChild g₁) then
              .scale g₂ (C.scalarDeriv killed u (liftChild g₁))
            else if C.blocks u ⊂ C.blocks (liftChild g₁) then .mul g₁ g₂
            else if C.blocks u = C.blocks (liftChild g₂) then
              .scale g₁ (C.scalarDeriv killed u (liftChild g₂))
            else if C.blocks u ⊂ C.blocks (liftChild g₂) then .mul g₁ g₂
            else .zero (C.blocks i \ C.blocks u)
      else if C.blocks u = C.blocks i then .zero (C.blocks i)
      else if i ∈ killed then .zero (C.blocks i)
      else C.gates i := rfl

theorem depthAt_diffAt_le [CommSemiring R] (C : SMCircuit R d t)
    (killed : Finset (Fin C.size)) (u i : Fin C.size) :
    (C.diffAt killed u).depthAt i ≤ C.depthAt i := by
  rw [depthAt_eq (C.diffAt killed u) i, depthAt_eq C i, diffAt_gates]
  split_ifs
  · exact Nat.zero_le _
  · cases hg : C.gates i with
    | var _ _ _ => exact Nat.zero_le _
    | zero _ => exact Nat.zero_le _
    | scale g _ => exact Nat.succ_le_succ (C.depthAt_diffAt_le killed u (liftChild g))
    | add g₁ g₂ =>
      exact Nat.succ_le_succ (max_le_max (C.depthAt_diffAt_le killed u (liftChild g₁))
        (C.depthAt_diffAt_le killed u (liftChild g₂)))
    | mul g₁ g₂ =>
      dsimp only
      have ih1 := C.depthAt_diffAt_le killed u (liftChild g₁)
      have ih2 := C.depthAt_diffAt_le killed u (liftChild g₂)
      split_ifs
      · exact Nat.succ_le_succ (le_trans ih2 (le_max_right _ _))
      · exact Nat.succ_le_succ (max_le_max ih1 ih2)
      · exact Nat.succ_le_succ (le_trans ih1 (le_max_left _ _))
      · exact Nat.succ_le_succ (max_le_max ih1 ih2)
      · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · cases hg : C.gates i with
    | var _ _ _ => exact Nat.zero_le _
    | zero _ => exact Nat.zero_le _
    | scale g _ => exact Nat.succ_le_succ (C.depthAt_diffAt_le killed u (liftChild g))
    | add g₁ g₂ =>
      exact Nat.succ_le_succ (max_le_max (C.depthAt_diffAt_le killed u (liftChild g₁))
        (C.depthAt_diffAt_le killed u (liftChild g₂)))
    | mul g₁ g₂ =>
      exact Nat.succ_le_succ (max_le_max (C.depthAt_diffAt_le killed u (liftChild g₁))
        (C.depthAt_diffAt_le killed u (liftChild g₂)))
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

theorem depth_diffAt_le [CommSemiring R] (C : SMCircuit R d t)
    (killed : Finset (Fin C.size)) (u : Fin C.size) :
    (C.diffAt killed u).depth ≤ C.depth :=
  Finset.sup_le fun i _ => le_trans (C.depthAt_diffAt_le killed u i) (C.depthAt_le_depth i)

/-- Three-way syntactic multilinearity differentiation identity for `diffAt`. -/
private theorem polyAt_kill_diff_trichotomy [CommSemiring R] (C : SMCircuit R d t)
    (killed : Finset (Fin C.size)) (u i : Fin C.size) :
    (¬ C.blocks u ⊆ C.blocks i →
      (C.kill killed).polyAt i = (C.kill (insert u killed)).polyAt i ∧
      (C.diffAt killed u).polyAt i = (C.kill (insert u killed)).polyAt i) ∧
    (C.blocks u = C.blocks i →
      (C.kill killed).polyAt i =
        (C.kill (insert u killed)).polyAt i +
        MvPolynomial.C (C.scalarDeriv killed u i) * (C.kill killed).polyAt u) ∧
    (C.blocks u ⊂ C.blocks i →
      (C.kill killed).polyAt i =
        (C.kill (insert u killed)).polyAt i +
        (C.diffAt killed u).polyAt i * (C.kill killed).polyAt u) := by
  have ht := C.typed i
  have hune := C.blocks_nonempty u
  refine ⟨?_, ?_, ?_⟩
  · intro hnsub
    have hns : ¬ C.blocks u ⊂ C.blocks i := fun h => hnsub h.subset
    have hne : C.blocks u ≠ C.blocks i := fun h => hnsub h.subset
    have hiu : i ≠ u := fun h => hne (by rw [h])
    rw [polyAt_eq (C.kill killed) i, polyAt_eq (C.kill (insert u killed)) i,
      polyAt_eq (C.diffAt killed u) i, kill_gates, kill_gates, diffAt_gates]
    by_cases hk : i ∈ killed
    · simp [hk, hns, hne]
    · have hki : i ∉ insert u killed := by simp [hiu, hk]
      simp only [hk, hki, hns, hne, ↓reduceIte]
      cases hg : C.gates i with
      | var _ _ _ => exact ⟨rfl, rfl⟩
      | zero _ => exact ⟨rfl, rfl⟩
      | scale g c =>
        rw [hg] at ht; dsimp only
        have ih := (C.polyAt_kill_diff_trichotomy killed u (liftChild g)).1 (ht ▸ hnsub)
        exact ⟨congrArg (MvPolynomial.C c * ·) ih.1, congrArg (MvPolynomial.C c * ·) ih.2⟩
      | add g₁ g₂ =>
        rw [hg] at ht; rcases ht with ⟨h1, h2⟩; dsimp only
        have ih1 := (C.polyAt_kill_diff_trichotomy killed u (liftChild g₁)).1 (h1 ▸ hnsub)
        have ih2 := (C.polyAt_kill_diff_trichotomy killed u (liftChild g₂)).1 (h2 ▸ h1 ▸ hnsub)
        exact ⟨congrArg₂ (· + ·) ih1.1 ih2.1, congrArg₂ (· + ·) ih1.2 ih2.2⟩
      | mul g₁ g₂ =>
        rw [hg] at ht; rcases ht with ⟨_, hunion⟩; dsimp only
        have hns1 : ¬ C.blocks u ⊆ C.blocks (liftChild g₁) := fun h =>
          hnsub (h.trans (hunion ▸ subset_union_left))
        have hns2 : ¬ C.blocks u ⊆ C.blocks (liftChild g₂) := fun h =>
          hnsub (h.trans (hunion ▸ subset_union_right))
        have ih1 := (C.polyAt_kill_diff_trichotomy killed u (liftChild g₁)).1 hns1
        have ih2 := (C.polyAt_kill_diff_trichotomy killed u (liftChild g₂)).1 hns2
        exact ⟨congrArg₂ (· * ·) ih1.1 ih2.1, congrArg₂ (· * ·) ih1.2 ih2.2⟩
  · intro heq
    by_cases hk : i ∈ killed
    · rw [polyAt_eq (C.kill killed) i, polyAt_eq (C.kill (insert u killed)) i,
        scalarDeriv_eq, kill_gates, kill_gates]
      simp [hk]
    · by_cases hiu : i = u
      · subst hiu
        rw [scalarDeriv_eq, ite_eq_right hk, ite_eq_left rfl,
          polyAt_eq (C.kill (insert i killed)) i, kill_gates,
          ite_eq_left (mem_insert_self i killed)]
        simp
      · have hki : i ∉ insert u killed := by simp [hiu, hk]
        rw [polyAt_eq (C.kill killed) i, polyAt_eq (C.kill (insert u killed)) i,
          scalarDeriv_eq, kill_gates, kill_gates]
        simp only [hk, hiu, hki, heq.symm, ↓reduceIte]
        cases hg : C.gates i with
        | var _ _ _ => simp
        | zero _ => simp
        | scale g c =>
          rw [hg] at ht; dsimp only
          have ih := (C.polyAt_kill_diff_trichotomy killed u (liftChild g)).2.1 (heq.trans ht)
          calc MvPolynomial.C c * (C.kill killed).polyAt (liftChild g)
              = MvPolynomial.C c * ((C.kill (insert u killed)).polyAt (liftChild g) +
                  MvPolynomial.C (C.scalarDeriv killed u (liftChild g)) *
                    (C.kill killed).polyAt u) := congrArg _ ih
            _ = _ := by rw [mul_add, map_mul, mul_assoc]
        | add g₁ g₂ =>
          rw [hg] at ht; rcases ht with ⟨h1, h2⟩; dsimp only
          have ih1 := (C.polyAt_kill_diff_trichotomy killed u (liftChild g₁)).2.1 (heq.trans h1)
          have ih2 := (C.polyAt_kill_diff_trichotomy killed u (liftChild g₂)).2.1
            ((heq.trans h1).trans h2)
          calc (C.kill killed).polyAt (liftChild g₁) + (C.kill killed).polyAt (liftChild g₂)
              = ((C.kill (insert u killed)).polyAt (liftChild g₁) +
                  MvPolynomial.C (C.scalarDeriv killed u (liftChild g₁)) *
                    (C.kill killed).polyAt u) +
                ((C.kill (insert u killed)).polyAt (liftChild g₂) +
                  MvPolynomial.C (C.scalarDeriv killed u (liftChild g₂)) *
                    (C.kill killed).polyAt u) := congrArg₂ (· + ·) ih1 ih2
            _ = ((C.kill (insert u killed)).polyAt (liftChild g₁) +
                  (C.kill (insert u killed)).polyAt (liftChild g₂)) +
                MvPolynomial.C (C.scalarDeriv killed u (liftChild g₁) +
                  C.scalarDeriv killed u (liftChild g₂)) * (C.kill killed).polyAt u := by
                rw [map_add]; ring
        | mul g₁ g₂ =>
          rw [hg] at ht; rcases ht with ⟨hdisj, hunion⟩; dsimp only
          have hns1 : ¬ C.blocks u ⊆ C.blocks (liftChild g₁) := by
            intro hs
            obtain ⟨b, hb⟩ := C.blocks_nonempty (liftChild g₂)
            have hbu : b ∈ C.blocks u := heq.symm ▸ hunion ▸ mem_union_right _ hb
            exact disjoint_left.mp hdisj (hs hbu) hb
          have hns2 : ¬ C.blocks u ⊆ C.blocks (liftChild g₂) := by
            intro hs
            obtain ⟨b, hb⟩ := C.blocks_nonempty (liftChild g₁)
            have hbu : b ∈ C.blocks u := heq.symm ▸ hunion ▸ mem_union_left _ hb
            exact disjoint_left.mp hdisj hb (hs hbu)
          have ih1 := (C.polyAt_kill_diff_trichotomy killed u (liftChild g₁)).1 hns1
          have ih2 := (C.polyAt_kill_diff_trichotomy killed u (liftChild g₂)).1 hns2
          rw [map_zero, zero_mul, add_zero]
          exact congrArg₂ (· * ·) ih1.1 ih2.1
  · intro hsub
    have hiu : i ≠ u := fun h => hsub.ne (by rw [h])
    rw [polyAt_eq (C.kill killed) i, polyAt_eq (C.kill (insert u killed)) i,
      polyAt_eq (C.diffAt killed u) i, kill_gates, kill_gates, diffAt_gates]
    by_cases hk : i ∈ killed
    · simp [hk, hsub]
    · have hki : i ∉ insert u killed := by simp [hiu, hk]
      simp only [hk, hki, hsub, ↓reduceIte]
      cases hg : C.gates i with
      | var j _ _ =>
        rw [hg] at ht
        have hc := Finset.card_lt_card hsub
        rw [ht, card_singleton] at hc
        have hpos := Finset.card_pos.mpr hune
        omega
      | zero _ => simp
      | scale g c =>
        rw [hg] at ht; dsimp only
        have ih := (C.polyAt_kill_diff_trichotomy killed u (liftChild g)).2.2 (ht ▸ hsub)
        calc MvPolynomial.C c * (C.kill killed).polyAt (liftChild g)
            = MvPolynomial.C c * ((C.kill (insert u killed)).polyAt (liftChild g) +
                (C.diffAt killed u).polyAt (liftChild g) * (C.kill killed).polyAt u) :=
              congrArg _ ih
          _ = MvPolynomial.C c * (C.kill (insert u killed)).polyAt (liftChild g) +
                (MvPolynomial.C c * (C.diffAt killed u).polyAt (liftChild g)) *
                  (C.kill killed).polyAt u := by ring
      | add g₁ g₂ =>
        rw [hg] at ht; rcases ht with ⟨h1, h2⟩; dsimp only
        have ih1 := (C.polyAt_kill_diff_trichotomy killed u (liftChild g₁)).2.2 (h1 ▸ hsub)
        have ih2 := (C.polyAt_kill_diff_trichotomy killed u (liftChild g₂)).2.2 (h2 ▸ h1 ▸ hsub)
        calc (C.kill killed).polyAt (liftChild g₁) + (C.kill killed).polyAt (liftChild g₂)
            = ((C.kill (insert u killed)).polyAt (liftChild g₁) +
                (C.diffAt killed u).polyAt (liftChild g₁) * (C.kill killed).polyAt u) +
              ((C.kill (insert u killed)).polyAt (liftChild g₂) +
                (C.diffAt killed u).polyAt (liftChild g₂) * (C.kill killed).polyAt u) :=
              congrArg₂ (· + ·) ih1 ih2
          _ = ((C.kill (insert u killed)).polyAt (liftChild g₁) +
                (C.kill (insert u killed)).polyAt (liftChild g₂)) +
              ((C.diffAt killed u).polyAt (liftChild g₁) +
                (C.diffAt killed u).polyAt (liftChild g₂)) * (C.kill killed).polyAt u := by ring
      | mul g₁ g₂ =>
        rw [hg] at ht; rcases ht with ⟨hdisj, _⟩; dsimp only
        have hns2_of : C.blocks u ⊆ C.blocks (liftChild g₁) →
            ¬ C.blocks u ⊆ C.blocks (liftChild g₂) := by
          intro h1 h2; obtain ⟨b, hb⟩ := hune
          exact disjoint_left.mp hdisj (h1 hb) (h2 hb)
        have hns1_of : C.blocks u ⊆ C.blocks (liftChild g₂) →
            ¬ C.blocks u ⊆ C.blocks (liftChild g₁) := by
          intro h2 h1; obtain ⟨b, hb⟩ := hune
          exact disjoint_left.mp hdisj (h1 hb) (h2 hb)
        split_ifs with he1 hs1 he2 hs2
        · have ih1 := (C.polyAt_kill_diff_trichotomy killed u (liftChild g₁)).2.1 he1
          have ih2 := (C.polyAt_kill_diff_trichotomy killed u (liftChild g₂)).1 (hns2_of he1.subset)
          dsimp only
          calc (C.kill killed).polyAt (liftChild g₁) * (C.kill killed).polyAt (liftChild g₂)
              = _ * _ := congrArg₂ (· * ·) ih1 ih2.1
            _ = _ := by
                have e : (C.diffAt killed u).polyAt (liftChild g₂) =
                    (C.kill (insert u killed)).polyAt (liftChild g₂) := ih2.2
                rw [add_mul, mul_right_comm]; congr 1; exact congrArg (· * _) (congrArg _ e.symm)
        · have ih1 := (C.polyAt_kill_diff_trichotomy killed u (liftChild g₁)).2.2 hs1
          have ih2 := (C.polyAt_kill_diff_trichotomy killed u (liftChild g₂)).1 (hns2_of hs1.subset)
          dsimp only
          calc (C.kill killed).polyAt (liftChild g₁) * (C.kill killed).polyAt (liftChild g₂)
              = _ * _ := congrArg₂ (· * ·) ih1 ih2.1
            _ = _ := by
                have e : (C.diffAt killed u).polyAt (liftChild g₂) =
                    (C.kill (insert u killed)).polyAt (liftChild g₂) := ih2.2
                rw [add_mul, mul_right_comm]; congr 1; exact congrArg (· * _) (congrArg _ e.symm)
        · have ih2 := (C.polyAt_kill_diff_trichotomy killed u (liftChild g₂)).2.1 he2
          have ih1 := (C.polyAt_kill_diff_trichotomy killed u (liftChild g₁)).1 (hns1_of he2.subset)
          dsimp only
          calc (C.kill killed).polyAt (liftChild g₁) * (C.kill killed).polyAt (liftChild g₂)
              = _ * _ := congrArg₂ (· * ·) ih1.1 ih2
            _ = _ := by
                have e : (C.diffAt killed u).polyAt (liftChild g₁) =
                    (C.kill (insert u killed)).polyAt (liftChild g₁) := ih1.2
                rw [mul_add]; congr 1
                calc (C.kill (insert u killed)).polyAt (liftChild g₁) *
                      (MvPolynomial.C (C.scalarDeriv killed u (liftChild g₂)) *
                        (C.kill killed).polyAt u)
                    = MvPolynomial.C (C.scalarDeriv killed u (liftChild g₂)) *
                        (C.kill (insert u killed)).polyAt (liftChild g₁) *
                        (C.kill killed).polyAt u := by ring
                  _ = MvPolynomial.C (C.scalarDeriv killed u (liftChild g₂)) *
                        (C.diffAt killed u).polyAt (liftChild g₁) *
                        (C.kill killed).polyAt u := congrArg (· * _) (congrArg _ e.symm)
        · have ih2 := (C.polyAt_kill_diff_trichotomy killed u (liftChild g₂)).2.2 hs2
          have ih1 := (C.polyAt_kill_diff_trichotomy killed u (liftChild g₁)).1 (hns1_of hs2.subset)
          dsimp only
          calc (C.kill killed).polyAt (liftChild g₁) * (C.kill killed).polyAt (liftChild g₂)
              = _ * _ := congrArg₂ (· * ·) ih1.1 ih2
            _ = _ := by
                have e : (C.diffAt killed u).polyAt (liftChild g₁) =
                    (C.kill (insert u killed)).polyAt (liftChild g₁) := ih1.2
                rw [mul_add]; congr 1
                calc (C.kill (insert u killed)).polyAt (liftChild g₁) *
                      ((C.diffAt killed u).polyAt (liftChild g₂) * (C.kill killed).polyAt u)
                    = (C.kill (insert u killed)).polyAt (liftChild g₁) *
                        (C.diffAt killed u).polyAt (liftChild g₂) *
                        (C.kill killed).polyAt u := by ring
                  _ = (C.diffAt killed u).polyAt (liftChild g₁) *
                        (C.diffAt killed u).polyAt (liftChild g₂) *
                        (C.kill killed).polyAt u := congrArg (· * _) (congrArg (· * _) e.symm)
        · have hns1 : ¬ C.blocks u ⊆ C.blocks (liftChild g₁) := fun h =>
            hs1 (Finset.ssubset_iff_subset_ne.mpr ⟨h, he1⟩)
          have hns2 : ¬ C.blocks u ⊆ C.blocks (liftChild g₂) := fun h =>
            hs2 (Finset.ssubset_iff_subset_ne.mpr ⟨h, he2⟩)
          have ih1 := (C.polyAt_kill_diff_trichotomy killed u (liftChild g₁)).1 hns1
          have ih2 := (C.polyAt_kill_diff_trichotomy killed u (liftChild g₂)).1 hns2
          dsimp only
          rw [zero_mul, add_zero]
          exact congrArg₂ (· * ·) ih1.1 ih2.1
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

/-- Single-step formal differentiation identity at root `C.root`. -/
theorem poly_kill_eq_add_mul_diff [CommSemiring R] (C : SMCircuit R d t)
    (killed : Finset (Fin C.size)) (u : Fin C.size) (hsub : C.blocks u ⊂ C.blocks C.root) :
    (C.kill killed).poly =
      (C.kill (insert u killed)).poly + (C.diffAt killed u).poly * (C.kill killed).polyAt u :=
  (C.polyAt_kill_diff_trichotomy killed u C.root).2.2 hsub

/-- Pivot selection threshold predicate for one level of the caterpillar decomposition. -/
@[expose] def isPivotGate (C : SMCircuit R d t) (D : ℕ) (i : Fin C.size) : Bool :=
  if 2 ≤ D then
    let τ := D / 2 + 1
    match C.gates i with
    | .mul g₁ g₂ =>
      decide (C.blocks i ⊆ C.blocks C.root ∧ τ ≤ (C.blocks i).card ∧
        (C.blocks (liftChild g₁)).card < τ ∧ (C.blocks (liftChild g₂)).card < τ)
    | _ => false
  else
    let b₀ := (C.blocks C.root).min' (C.blocks_nonempty C.root)
    match C.gates i with
    | .var j _ _ => decide (j = b₀)
    | _ => false

/-- Deterministic list of pivot gates for block-size cap `D ≥ 1`. -/
@[expose] def pivotList (C : SMCircuit R d t) (D : ℕ) : List (Fin C.size) :=
  (List.finRange C.size).filter (C.isPivotGate D)

theorem pivotList_nodup (C : SMCircuit R d t) (D : ℕ) : (C.pivotList D).Nodup :=
  (List.nodup_finRange C.size).filter _

theorem pivotList_length_le (C : SMCircuit R d t) (D : ℕ) :
    (C.pivotList D).length ≤ C.size := by
  calc (C.pivotList D).length
      ≤ (List.finRange C.size).length := List.length_filter_le _ _
    _ = C.size := List.length_finRange

theorem pivot_card_bounds (C : SMCircuit R d t) {D : ℕ} (hD : 1 ≤ D)
    (hgt : D < (C.blocks C.root).card) {u : Fin C.size} (hu : u ∈ C.pivotList D) :
    D / 2 + 1 ≤ (C.blocks u).card ∧ (C.blocks u).card ≤ D ∧
      C.blocks u ⊂ C.blocks C.root := by
  rw [pivotList, List.mem_filter] at hu
  have hp := hu.2
  unfold isPivotGate at hp
  split_ifs at hp with h2
  · have ht := C.typed u
    cases hg : C.gates u with
    | mul g₁ g₂ =>
      rw [hg] at hp ht
      simp only [decide_eq_true_eq] at hp
      rcases hp with ⟨hsub, hge, hlt1, hlt2⟩
      rcases ht with ⟨hdisj, hunion⟩
      have hcard : (C.blocks u).card =
          (C.blocks (liftChild g₁)).card + (C.blocks (liftChild g₂)).card := by
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      refine ⟨hge, by omega, Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub, fun heq => by rw [heq] at hcard; omega⟩⟩
    | var _ _ _ => rw [hg] at hp; cases hp
    | zero _ => rw [hg] at hp; cases hp
    | scale _ _ => rw [hg] at hp; cases hp
    | add _ _ => rw [hg] at hp; cases hp
  · have hD1 : D = 1 := by omega
    subst hD1
    have ht := C.typed u
    cases hg : C.gates u with
    | var j _ _ =>
      rw [hg] at hp ht
      simp only [decide_eq_true_eq] at hp
      have hbmem : j ∈ C.blocks C.root := hp ▸ Finset.min'_mem _ _
      rw [ht]
      refine ⟨by simp, by simp,
        Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hbmem, fun heq => by
          rw [← heq, card_singleton] at hgt; omega⟩⟩
    | zero _ => rw [hg] at hp; cases hp
    | scale _ _ => rw [hg] at hp; cases hp
    | add _ _ => rw [hg] at hp; cases hp
    | mul _ _ => rw [hg] at hp; cases hp

private theorem polyAt_kill_small_eq [CommSemiring R] (C : SMCircuit R d t)
    {killed : Finset (Fin C.size)} {τ : ℕ}
    (hk_ge : ∀ w ∈ killed, τ ≤ (C.blocks w).card)
    (i : Fin C.size) (hi : (C.blocks i).card < τ) :
    (C.kill killed).polyAt i = C.polyAt i := by
  have hnot : i ∉ killed := fun h => by have := hk_ge i h; omega
  have ht := C.typed i
  rw [polyAt_eq (C.kill killed) i, polyAt_eq C i, kill_gates, ite_eq_right hnot]
  cases hg : C.gates i with
  | var _ _ _ => rfl
  | zero _ => rfl
  | scale g c =>
    rw [hg] at ht; dsimp only
    exact congrArg (MvPolynomial.C c * ·) (C.polyAt_kill_small_eq hk_ge (liftChild g) (ht ▸ hi))
  | add g₁ g₂ =>
    rw [hg] at ht; rcases ht with ⟨h1, h2⟩; dsimp only
    exact congrArg₂ (· + ·)
      (C.polyAt_kill_small_eq hk_ge (liftChild g₁) (h1 ▸ hi))
      (C.polyAt_kill_small_eq hk_ge (liftChild g₂) (h2 ▸ h1 ▸ hi))
  | mul g₁ g₂ =>
    rw [hg] at ht; rcases ht with ⟨hdisj, hunion⟩; dsimp only
    have hc : (C.blocks i).card =
        (C.blocks (liftChild g₁)).card + (C.blocks (liftChild g₂)).card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    exact congrArg₂ (· * ·)
      (C.polyAt_kill_small_eq hk_ge (liftChild g₁) (by omega))
      (C.polyAt_kill_small_eq hk_ge (liftChild g₂) (by omega))
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

/-- Killing earlier pivots does not alter the polynomial evaluated at any unkilled pivot `u`. -/
theorem polyAt_kill_pivot_eq [CommSemiring R] (C : SMCircuit R d t) {D : ℕ} (hD : 1 ≤ D)
    (hgt : D < (C.blocks C.root).card) {killed : Finset (Fin C.size)}
    (hksub : ∀ w ∈ killed, w ∈ C.pivotList D)
    {u : Fin C.size} (hu : u ∈ C.pivotList D) (huk : u ∉ killed) :
    (C.kill killed).polyAt u = C.polyAt u := by
  rw [pivotList, List.mem_filter] at hu
  have hp := hu.2
  unfold isPivotGate at hp
  rw [polyAt_eq (C.kill killed) u, polyAt_eq C u, kill_gates, ite_eq_right huk]
  split_ifs at hp with h2
  · cases hg : C.gates u with
    | mul g₁ g₂ =>
      rw [hg] at hp; dsimp only
      simp only [decide_eq_true_eq] at hp
      have hk_ge : ∀ w ∈ killed, D / 2 + 1 ≤ (C.blocks w).card := fun w hw =>
        (C.pivot_card_bounds hD hgt (hksub w hw)).1
      exact congrArg₂ (· * ·)
        (C.polyAt_kill_small_eq hk_ge (liftChild g₁) hp.2.2.1)
        (C.polyAt_kill_small_eq hk_ge (liftChild g₂) hp.2.2.2)
    | var _ _ _ => simp [hg] at hp
    | zero _ => simp [hg] at hp
    | scale _ _ => simp [hg] at hp
    | add _ _ => simp [hg] at hp
  · cases hg : C.gates u with
    | var _ _ _ => rfl
    | zero _ => simp [hg] at hp
    | scale _ _ => simp [hg] at hp
    | add _ _ => simp [hg] at hp
    | mul _ _ => simp [hg] at hp

private theorem polyAt_kill_all_pivots_ge2 [CommSemiring R] (C : SMCircuit R d t)
    {D : ℕ} (h2 : 2 ≤ D) (i : Fin C.size)
    (hsub : C.blocks i ⊆ C.blocks C.root) (hge : D / 2 + 1 ≤ (C.blocks i).card) :
    (C.kill (C.pivotList D).toFinset).polyAt i = 0 := by
  rw [polyAt_eq (C.kill (C.pivotList D).toFinset) i, kill_gates]
  by_cases hm : i ∈ (C.pivotList D).toFinset
  · simp [hm]
  · have ht := C.typed i
    rw [ite_eq_right hm]
    cases hg : C.gates i with
    | var j _ _ => rw [hg] at ht; rw [ht, card_singleton] at hge; omega
    | zero _ => rfl
    | scale g c =>
      rw [hg] at ht; dsimp only
      exact mul_eq_zero_of_right _
        (C.polyAt_kill_all_pivots_ge2 h2 (liftChild g) (ht ▸ hsub) (ht ▸ hge))
    | add g₁ g₂ =>
      rw [hg] at ht; rcases ht with ⟨h1, h2'⟩; dsimp only
      have e1 := C.polyAt_kill_all_pivots_ge2 h2 (liftChild g₁) (h1 ▸ hsub) (h1 ▸ hge)
      have e2 := C.polyAt_kill_all_pivots_ge2 h2 (liftChild g₂) (h2' ▸ h1 ▸ hsub) (h2' ▸ h1 ▸ hge)
      exact (congrArg₂ (· + ·) e1 e2).trans (add_zero 0)
    | mul g₁ g₂ =>
      rw [hg] at ht; rcases ht with ⟨_, hunion⟩; dsimp only
      have hsub1 : C.blocks (liftChild g₁) ⊆ C.blocks C.root :=
        subset_union_left.trans (hunion ▸ hsub)
      have hsub2 : C.blocks (liftChild g₂) ⊆ C.blocks C.root :=
        subset_union_right.trans (hunion ▸ hsub)
      by_cases hc1 : D / 2 + 1 ≤ (C.blocks (liftChild g₁)).card
      · exact mul_eq_zero_of_left (C.polyAt_kill_all_pivots_ge2 h2 (liftChild g₁) hsub1 hc1) _
      · by_cases hc2 : D / 2 + 1 ≤ (C.blocks (liftChild g₂)).card
        · exact mul_eq_zero_of_right _ (C.polyAt_kill_all_pivots_ge2 h2 (liftChild g₂) hsub2 hc2)
        · exfalso; apply hm
          simp only [List.mem_toFinset, pivotList, List.mem_filter, List.mem_finRange, true_and,
            isPivotGate, h2, ↓reduceIte, hg, decide_eq_true_eq]
          exact ⟨hsub, hge, by omega, by omega⟩
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

private theorem polyAt_kill_all_pivots_one [CommSemiring R] (C : SMCircuit R d t)
    (i : Fin C.size)
    (hb : (C.blocks C.root).min' (C.blocks_nonempty C.root) ∈ C.blocks i) :
    (C.kill (C.pivotList 1).toFinset).polyAt i = 0 := by
  rw [polyAt_eq (C.kill (C.pivotList 1).toFinset) i, kill_gates]
  by_cases hm : i ∈ (C.pivotList 1).toFinset
  · simp [hm]
  · have ht := C.typed i
    rw [ite_eq_right hm]
    cases hg : C.gates i with
    | var j _ _ =>
      rw [hg] at ht; rw [ht, mem_singleton] at hb
      exfalso; apply hm
      simp [pivotList, isPivotGate, hg, hb]
    | zero _ => rfl
    | scale g c =>
      rw [hg] at ht; dsimp only
      exact mul_eq_zero_of_right _ (C.polyAt_kill_all_pivots_one (liftChild g) (ht ▸ hb))
    | add g₁ g₂ =>
      rw [hg] at ht; rcases ht with ⟨h1, h2⟩; dsimp only
      exact (congrArg₂ (· + ·)
        (C.polyAt_kill_all_pivots_one (liftChild g₁) (h1 ▸ hb))
        (C.polyAt_kill_all_pivots_one (liftChild g₂) (h2 ▸ h1 ▸ hb))).trans (add_zero 0)
    | mul g₁ g₂ =>
      rw [hg] at ht; rcases ht with ⟨_, hunion⟩; dsimp only
      rw [hunion, mem_union] at hb
      rcases hb with h1 | h2
      · exact mul_eq_zero_of_left (C.polyAt_kill_all_pivots_one (liftChild g₁) h1) _
      · exact mul_eq_zero_of_right _ (C.polyAt_kill_all_pivots_one (liftChild g₂) h2)
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

/-- Setting all pivot gates in `pivotList C D` to `zero` annihilates the root polynomial whenever
`1 ≤ D < (C.blocks C.root).card`. -/
theorem poly_kill_all_pivots [CommSemiring R] (C : SMCircuit R d t) {D : ℕ} (hD : 1 ≤ D)
    (hgt : D < (C.blocks C.root).card) :
    (C.kill (C.pivotList D).toFinset).poly = 0 := by
  by_cases h2 : 2 ≤ D
  · exact C.polyAt_kill_all_pivots_ge2 h2 C.root Subset.rfl (by omega)
  · have hD1 : D = 1 := by omega
    subst hD1
    exact C.polyAt_kill_all_pivots_one C.root (Finset.min'_mem _ _)

/-- Product of root polynomials of a list of factor circuits. -/
@[expose] noncomputable def termPoly [CommSemiring R] (term : List (SMCircuit R d t)) :
    MvPolynomial (Fin d × Fin t) R :=
  (term.map SMCircuit.poly).prod

/-- Sum of `termPoly` over a list of factored terms. -/
@[expose] noncomputable def decompPoly [CommSemiring R]
    (terms : List (List (SMCircuit R d t))) : MvPolynomial (Fin d × Fin t) R :=
  (terms.map termPoly).sum

/-- List of `(killed_prefix, pivot)` pairs produced by scanning `pivots` from left to right. -/
@[expose] def scanKilled {α : Type*} [DecidableEq α] :
    Finset α → List α → List (Finset α × α)
  | _, [] => []
  | acc, u :: rest => (acc, u) :: scanKilled (insert u acc) rest

private theorem scanKilled_length {α : Type*} [DecidableEq α] (acc : Finset α) (l : List α) :
    (scanKilled acc l).length = l.length := by
  induction l generalizing acc with
  | nil => rfl
  | cons u rest ih => simp [scanKilled, ih]

private theorem mem_scanKilled_subset {α : Type*} [DecidableEq α] {acc : Finset α}
    {l : List α} (hnd : l.Nodup) (hdisj : ∀ x ∈ l, x ∉ acc)
    {p : Finset α × α} (hp : p ∈ scanKilled acc l) :
    p.2 ∈ l ∧ p.2 ∉ p.1 ∧ (∀ w ∈ p.1, w ∈ acc ∨ w ∈ l) := by
  induction l generalizing acc with
  | nil => simp [scanKilled] at hp
  | cons u rest ih =>
    simp only [scanKilled, List.mem_cons] at hp
    rcases List.nodup_cons.mp hnd with ⟨hunot, hnd'⟩
    rcases hp with rfl | hrest
    · exact ⟨List.mem_cons_self, hdisj u List.mem_cons_self, fun w hw => Or.inl hw⟩
    · have hdisj' : ∀ x ∈ rest, x ∉ insert u acc := fun x hx hmem => by
        rcases Finset.mem_insert.mp hmem with rfl | hacc
        · exact hunot hx
        · exact hdisj x (List.mem_cons_of_mem u hx) hacc
      rcases ih hnd' hdisj' hrest with ⟨h1, h2, h3⟩
      refine ⟨List.mem_cons_of_mem u h1, h2, fun w hw => ?_⟩
      rcases h3 w hw with hia | hr
      · rcases Finset.mem_insert.mp hia with rfl | ha
        · exact Or.inr List.mem_cons_self
        · exact Or.inl ha
      · exact Or.inr (List.mem_cons_of_mem u hr)

private theorem telescoping_scanKilled [CommSemiring R] (C : SMCircuit R d t)
    (acc : Finset (Fin C.size)) (l : List (Fin C.size))
    (hsub : ∀ u ∈ l, C.blocks u ⊂ C.blocks C.root) :
    (C.kill acc).poly =
      (C.kill (acc ∪ l.toFinset)).poly +
      ((scanKilled acc l).map fun p =>
        (C.kill p.1).polyAt p.2 * (C.diffAt p.1 p.2).poly).sum := by
  induction l generalizing acc with
  | nil => simp [scanKilled]
  | cons u rest ih =>
    have hstep := C.poly_kill_eq_add_mul_diff acc u (hsub u List.mem_cons_self)
    have hrec := ih (insert u acc) (fun x hx => hsub x (List.mem_cons_of_mem u hx))
    have hunion : insert u acc ∪ rest.toFinset = acc ∪ (u :: rest).toFinset := by
      ext x; simp only [mem_union, mem_insert, List.toFinset_cons]; tauto
    rw [hunion] at hrec
    simp only [scanKilled, List.map_cons, List.sum_cons]
    rw [hstep, hrec, mul_comm ((C.diffAt acc u).poly)]
    ring

/-- Deterministic zero-blowup caterpillar decomposition of `C` with factor block-size cap `D`.
Each output term is a list of syntactically set-multilinear factor circuits whose root block sets
partition `C.blocks C.root` into nonempty subsets of size at most `D`, each of exact size
`C.size` and depth at most `C.depth`. -/
@[expose] def caterpillarDecomp [CommSemiring R] (C : SMCircuit R d t) (D : ℕ) :
    List (List (SMCircuit R d t)) :=
  if 1 ≤ D ∧ D < (C.blocks C.root).card then
    (scanKilled ∅ (C.pivotList D)).attach.flatMap fun ⟨⟨killed, u⟩, _⟩ =>
      if C.blocks u ⊂ C.blocks C.root then
        let A : SMCircuit R d t := { C with root := u }
        let B : SMCircuit R d t := C.diffAt killed u
        (B.caterpillarDecomp D).map (A :: ·)
      else []
  else [[C]]
termination_by (C.blocks C.root).card
decreasing_by
  rename_i hss
  change ((C.diffAt killed u).blocks C.root).card < (C.blocks C.root).card
  dsimp only [diffAt]
  rw [ite_eq_left hss]
  exact Finset.card_lt_card (Finset.sdiff_ssubset hss.subset (C.blocks_nonempty u))

theorem caterpillarDecomp_eq [CommSemiring R] (C : SMCircuit R d t) (D : ℕ) :
    C.caterpillarDecomp D =
      if 1 ≤ D ∧ D < (C.blocks C.root).card then
        (scanKilled ∅ (C.pivotList D)).attach.flatMap fun ⟨⟨killed, u⟩, _⟩ =>
          if C.blocks u ⊂ C.blocks C.root then
            ((C.diffAt killed u).caterpillarDecomp D).map ({ C with root := u } :: ·)
          else []
      else [[C]] := by
  rw [caterpillarDecomp]

/-- Total count of gate copies produced across all intermediate differentiated circuits during
`caterpillarDecomp C D`. -/
@[expose] def decompBuildGates [CommSemiring R] (C : SMCircuit R d t) (D : ℕ) : ℕ :=
  if 1 ≤ D ∧ D < (C.blocks C.root).card then
    ((scanKilled ∅ (C.pivotList D)).attach.map fun ⟨⟨killed, u⟩, _⟩ =>
      if C.blocks u ⊂ C.blocks C.root then
        C.size + (C.diffAt killed u).decompBuildGates D
      else 0).sum
  else 0
termination_by (C.blocks C.root).card
decreasing_by
  rename_i hss
  change ((C.diffAt killed u).blocks C.root).card < (C.blocks C.root).card
  dsimp only [diffAt]
  rw [ite_eq_left hss]
  exact Finset.card_lt_card (Finset.sdiff_ssubset hss.subset (C.blocks_nonempty u))

theorem decompBuildGates_eq [CommSemiring R] (C : SMCircuit R d t) (D : ℕ) :
    C.decompBuildGates D =
      if 1 ≤ D ∧ D < (C.blocks C.root).card then
        ((scanKilled ∅ (C.pivotList D)).attach.map fun ⟨⟨killed, u⟩, _⟩ =>
          if C.blocks u ⊂ C.blocks C.root then
            C.size + (C.diffAt killed u).decompBuildGates D
          else 0).sum
      else 0 := by
  rw [decompBuildGates]

private theorem div_step_le {k c D : ℕ} (hgt : D < k)
    (hge : D / 2 + 1 ≤ c) (hle : c ≤ D) :
    (k - c - 1) / (D / 2 + 1) + 1 ≤ (k - 1) / (D / 2 + 1) := by
  set τ := D / 2 + 1
  have hτ : 0 < τ := Nat.succ_pos _
  have hτle : τ ≤ D := by omega
  have hsub : k - c - 1 ≤ k - 1 - τ := by omega
  calc (k - c - 1) / τ + 1
      ≤ (k - 1 - τ) / τ + 1 := Nat.add_le_add_right (Nat.div_le_div_right hsub) 1
    _ = (k - 1 - τ + τ) / τ := (Nat.add_div_right _ hτ).symm
    _ = (k - 1) / τ := by rw [Nat.sub_add_cancel (by omega)]

private theorem depthAt_reroot (C : SMCircuit R d t) (u i : Fin C.size) :
    ({ C with root := u } : SMCircuit R d t).depthAt i = C.depthAt i := by
  rw [depthAt_eq { C with root := u } i, depthAt_eq C i]
  cases h : C.gates i with
  | var _ _ _ => rfl
  | zero _ => rfl
  | scale g _ => exact congrArg (· + 1) (depthAt_reroot C u (liftChild g))
  | add g₁ g₂ =>
    exact congrArg (· + 1) (congrArg₂ max
      (depthAt_reroot C u (liftChild g₁)) (depthAt_reroot C u (liftChild g₂)))
  | mul g₁ g₂ =>
    exact congrArg (· + 1) (congrArg₂ max
      (depthAt_reroot C u (liftChild g₁)) (depthAt_reroot C u (liftChild g₂)))
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

private theorem polyAt_reroot [CommSemiring R] (C : SMCircuit R d t) (u i : Fin C.size) :
    ({ C with root := u } : SMCircuit R d t).polyAt i = C.polyAt i := by
  rw [polyAt_eq { C with root := u } i, polyAt_eq C i]
  cases h : C.gates i with
  | var _ _ _ => rfl
  | zero _ => rfl
  | scale g c => exact congrArg (MvPolynomial.C c * ·) (polyAt_reroot C u (liftChild g))
  | add g₁ g₂ =>
    exact congrArg₂ (· + ·) (polyAt_reroot C u (liftChild g₁)) (polyAt_reroot C u (liftChild g₂))
  | mul g₁ g₂ =>
    exact congrArg₂ (· * ·) (polyAt_reroot C u (liftChild g₁)) (polyAt_reroot C u (liftChild g₂))
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

/-- **Zero-blowup caterpillar decomposition theorem.** Over any commutative semiring `R`, for any
circuit `C` of size `s = C.size ≥ 1`, depth `Δ = C.depth`, root degree `k = (C.blocks C.root).card`,
and block-size cap `D ≥ 1` with threshold `τ = D / 2 + 1`, `C.caterpillarDecomp D` produces a list
of factored product terms such that:
1. their sum of products equals `C.poly`,
2. the number of terms is at most `s ^ ((k - 1) / τ)`,
3. each term has at most `1 + (k - 1) / τ` factors whose root block sets form a pairwise disjoint
   partition of `C.blocks C.root`, and
4. every factor circuit has exact size `s`, depth at most `Δ`, and root block size in `[1, D]`. -/
theorem caterpillarDecomp_spec [CommSemiring R] (C : SMCircuit R d t) {D : ℕ} (hD : 1 ≤ D) :
    let τ := D / 2 + 1
    let k := (C.blocks C.root).card
    let terms := C.caterpillarDecomp D
    decompPoly terms = C.poly ∧
    terms.length ≤ C.size ^ ((k - 1) / τ) ∧
    (∀ term ∈ terms,
      term.length ≤ 1 + (k - 1) / τ ∧
      (term.map fun F => F.blocks F.root).Pairwise Disjoint ∧
      (term.map fun F => F.blocks F.root).foldr (· ∪ ·) ∅ = C.blocks C.root ∧
      ∀ F ∈ term,
        F.size = C.size ∧ F.depth ≤ C.depth ∧
        1 ≤ (F.blocks F.root).card ∧ (F.blocks F.root).card ≤ D) := by
  dsimp only
  set τ := D / 2 + 1
  set k := (C.blocks C.root).card
  rw [caterpillarDecomp_eq]
  by_cases hgt : D < k
  · have hcond : 1 ≤ D ∧ D < (C.blocks C.root).card := ⟨hD, hgt⟩
    rw [ite_eq_left hcond]
    set pairs := scanKilled ∅ (C.pivotList D)
    have hp_info : ∀ p ∈ pairs,
        p.2 ∈ C.pivotList D ∧ p.2 ∉ p.1 ∧ (∀ w ∈ p.1, w ∈ C.pivotList D) := by
      intro p hp
      rcases mem_scanKilled_subset (C.pivotList_nodup D) (fun _ _ => notMem_empty _) hp
        with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun w hw => (h3 w hw).resolve_left (notMem_empty w)⟩
    have hpoly : decompPoly (pairs.attach.flatMap fun ⟨⟨killed, u⟩, _⟩ =>
        if C.blocks u ⊂ C.blocks C.root then
          ((C.diffAt killed u).caterpillarDecomp D).map ({ C with root := u } :: ·)
        else []) = C.poly := by
      have hflat : ∀ (l : List {p // p ∈ pairs}),
          decompPoly (l.flatMap fun ⟨⟨killed, u⟩, _⟩ =>
            if C.blocks u ⊂ C.blocks C.root then
              ((C.diffAt killed u).caterpillarDecomp D).map ({ C with root := u } :: ·)
            else []) =
          (l.map fun ⟨⟨killed, u⟩, _⟩ =>
            (C.kill killed).polyAt u * (C.diffAt killed u).poly).sum := by
        intro l
        induction l with
        | nil => simp [decompPoly]
        | cons x xs ih =>
          rcases x with ⟨⟨killed, u⟩, hx⟩
          rcases hp_info ⟨killed, u⟩ hx with ⟨hu_piv, huk, hksub⟩
          have hss : C.blocks u ⊂ C.blocks C.root := (C.pivot_card_bounds hD hgt hu_piv).2.2
          have ihB := (C.diffAt killed u).caterpillarDecomp_spec hD
          simp only [List.flatMap_cons, decompPoly, List.map_append, List.sum_append,
            ite_eq_left hss, List.map_cons, List.sum_cons]
          have hhead : (((C.diffAt killed u).caterpillarDecomp D).map
              (fun t => termPoly ({ C with root := u } :: t))).sum =
              (C.kill killed).polyAt u * (C.diffAt killed u).poly := by
            have hA : ({ C with root := u } : SMCircuit R d t).poly = (C.kill killed).polyAt u :=
              (polyAt_reroot C u u).trans (C.polyAt_kill_pivot_eq hD hgt hksub hu_piv huk).symm
            have hmul : ∀ ts : List (List (SMCircuit R d t)),
                (ts.map fun t => termPoly ({ C with root := u } :: t)).sum =
                  ({ C with root := u } : SMCircuit R d t).poly * decompPoly ts := by
              intro ts
              induction ts with
              | nil => simp [decompPoly]
              | cons t ts' iht =>
                simp only [List.map_cons, List.sum_cons, termPoly, List.prod_cons, decompPoly,
                  mul_add] at iht ⊢
                rw [iht]
            rw [hmul, hA, ihB.1]
          rw [List.map_map]
          change (((C.diffAt killed u).caterpillarDecomp D).map
            (fun t => termPoly ({ C with root := u } :: t))).sum + _ = _
          rw [hhead]
          exact congrArg _ ih
      rw [hflat, List.map_attach_eq_pmap, List.pmap_eq_map]
      have htel := C.telescoping_scanKilled ∅ (C.pivotList D)
        (fun u hu => (C.pivot_card_bounds hD hgt hu).2.2)
      rw [Finset.empty_union, C.poly_kill_all_pivots hD hgt, zero_add] at htel
      rw [← htel]
      exact C.polyAt_kill_empty C.root
    have hdiv_ge : 1 ≤ (k - 1) / τ := by
      have hτle : τ ≤ D := by omega
      exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by omega)
    have hlen : (pairs.attach.flatMap fun ⟨⟨killed, u⟩, _⟩ =>
        if C.blocks u ⊂ C.blocks C.root then
          ((C.diffAt killed u).caterpillarDecomp D).map ({ C with root := u } :: ·)
        else []).length ≤ C.size ^ ((k - 1) / τ) := by
      have hbound_each : ∀ x ∈ pairs.attach,
          (if C.blocks x.val.2 ⊂ C.blocks C.root then
            ((C.diffAt x.val.1 x.val.2).caterpillarDecomp D).map ({ C with root := x.val.2 } :: ·)
          else []).length ≤ C.size ^ ((k - 1) / τ - 1) := by
        rintro ⟨⟨killed, u⟩, hx⟩ _
        rcases hp_info ⟨killed, u⟩ hx with ⟨hu_piv, _, _⟩
        rcases C.pivot_card_bounds hD hgt hu_piv with ⟨hge, hle, hss⟩
        dsimp only
        rw [ite_eq_left hss, List.length_map]
        have ihB := (C.diffAt killed u).caterpillarDecomp_spec hD
        have hBcard : ((C.diffAt killed u).blocks C.root).card = k - (C.blocks u).card := by
          dsimp only [diffAt]; rw [ite_eq_left hss, Finset.card_sdiff_of_subset hss.subset]
        have hexp : ((k - (C.blocks u).card) - 1) / τ ≤ (k - 1) / τ - 1 := by
          have hd := div_step_le hgt hge hle
          dsimp only [τ] at *; omega
        refine ihB.2.1.trans ?_
        change C.size ^ ((((C.diffAt killed u).blocks C.root).card - 1) / τ) ≤ _
        rw [hBcard]
        exact Nat.pow_le_pow_right C.size_pos hexp
      rw [List.length_flatMap]
      calc (pairs.attach.map _).sum
          ≤ pairs.attach.length * C.size ^ ((k - 1) / τ - 1) := by
            refine (List.sum_le_length_nsmul _ (C.size ^ ((k - 1) / τ - 1)) fun n hn => ?_).trans_eq
              ?_
            · rw [List.mem_map] at hn
              rcases hn with ⟨⟨⟨killed, u⟩, hx⟩, hm, rfl⟩
              exact hbound_each ⟨⟨killed, u⟩, hx⟩ hm
            · simp only [List.length_map, smul_eq_mul]
        _ ≤ C.size * C.size ^ ((k - 1) / τ - 1) := by
            refine Nat.mul_le_mul_right _ ?_
            rw [List.length_attach, scanKilled_length]
            exact C.pivotList_length_le D
        _ = C.size ^ ((k - 1) / τ) := by
            rw [← pow_succ', Nat.sub_add_cancel hdiv_ge]
    refine ⟨hpoly, hlen, ?_⟩
    intro term hterm
    rw [List.mem_flatMap] at hterm
    rcases hterm with ⟨⟨⟨killed, u⟩, hx⟩, _, hterm'⟩
    dsimp only at hterm'
    rcases hp_info ⟨killed, u⟩ hx with ⟨hu_piv, _, _⟩
    rcases C.pivot_card_bounds hD hgt hu_piv with ⟨hge, hle, hss⟩
    rw [ite_eq_left hss, List.mem_map] at hterm'
    rcases hterm' with ⟨rest, hrest, rfl⟩
    have ihB := ((C.diffAt killed u).caterpillarDecomp_spec hD).2.2 rest hrest
    have hBroot : (C.diffAt killed u).blocks (C.diffAt killed u).root =
        C.blocks C.root \ C.blocks u := by
      dsimp only [diffAt]; rw [ite_eq_left hss]
    have hBcard : ((C.diffAt killed u).blocks (C.diffAt killed u).root).card =
        k - (C.blocks u).card := by
      rw [hBroot, Finset.card_sdiff_of_subset hss.subset]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.length_cons]
      have hdiv := div_step_le hgt hge hle
      have h1 := ihB.1
      rw [hBcard] at h1
      dsimp only [τ] at *
      omega
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨fun B hB => ?_, ihB.2.1⟩
      have hsub_fold : ∀ (ls : List (Finset (Fin d))),
          B ∈ ls → B ⊆ ls.foldr (· ∪ ·) ∅ := fun ls => by
        induction ls with
        | nil => intro h; cases h
        | cons x xs ih =>
          intro h
          rcases List.mem_cons.mp h with rfl | hxs
          · exact subset_union_left
          · exact (ih hxs).trans subset_union_right
      have hsubB := hsub_fold _ hB
      rw [ihB.2.2.1, hBroot] at hsubB
      exact disjoint_sdiff_self_right.mono_right hsubB
    · simp only [List.map_cons, List.foldr_cons, ihB.2.2.1, hBroot]
      exact Finset.union_sdiff_of_subset hss.subset
    · intro F hF
      rcases List.mem_cons.mp hF with rfl | hFr
      · refine ⟨rfl, ?_, Finset.card_pos.mpr (C.blocks_nonempty u), hle⟩
        exact Finset.sup_le fun i _ =>
          le_of_eq_of_le (depthAt_reroot C u i) (C.depthAt_le_depth i)
      · rcases ihB.2.2.2 F hFr with ⟨hsF, hdF, hc1, hc2⟩
        exact ⟨hsF, le_trans hdF (C.depth_diffAt_le killed u), hc1, hc2⟩
  · have hcond : ¬ (1 ≤ D ∧ D < (C.blocks C.root).card) := fun h => hgt h.2
    rw [ite_eq_right hcond]
    refine ⟨by simp [decompPoly, termPoly],
      by simp [Nat.one_le_pow _ _ C.size_pos], ?_⟩
    intro term hterm
    simp only [List.mem_singleton] at hterm
    subst hterm
    refine ⟨by simp, by simp, by simp, ?_⟩
    intro F hF
    simp only [List.mem_singleton] at hF
    subst hF
    exact ⟨rfl, le_rfl, Finset.card_pos.mpr (blocks_nonempty F F.root), by omega⟩
termination_by (C.blocks C.root).card
decreasing_by
  all_goals
    dsimp only [diffAt]
    rw [ite_eq_left hss]
    exact Finset.card_lt_card (Finset.sdiff_ssubset hss.subset (blocks_nonempty _ _))

/-- Explicit upper bound on total intermediate gate copies created across `caterpillarDecomp`:
`decompBuildGates C D ≤ ((k - 1) / τ) * s ^ (1 + (k - 1) / τ)` (matching both `s = 1` and
`s ≥ 2`). -/
theorem decompBuildGates_le [CommSemiring R] (C : SMCircuit R d t) {D : ℕ} (hD : 1 ≤ D) :
    C.decompBuildGates D ≤
      ((C.blocks C.root).card - 1) / (D / 2 + 1) *
        C.size ^ (1 + ((C.blocks C.root).card - 1) / (D / 2 + 1)) := by
  set τ := D / 2 + 1
  set k := (C.blocks C.root).card
  rw [decompBuildGates_eq]
  by_cases hgt : D < k
  · have hcond : 1 ≤ D ∧ D < (C.blocks C.root).card := ⟨hD, hgt⟩
    rw [ite_eq_left hcond]
    set pairs := scanKilled ∅ (C.pivotList D)
    set m := (k - 1) / τ
    have hm_pos : 1 ≤ m :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by omega)
    have hterm : ∀ x ∈ pairs.attach,
        (if C.blocks x.val.2 ⊂ C.blocks C.root then
          C.size + (C.diffAt x.val.1 x.val.2).decompBuildGates D
        else 0) ≤ m * C.size ^ m := by
      rintro ⟨⟨killed, u⟩, hx⟩ _
      have hu_piv : u ∈ C.pivotList D :=
        (mem_scanKilled_subset (C.pivotList_nodup D) (fun _ _ => notMem_empty _) hx).1
      rcases C.pivot_card_bounds hD hgt hu_piv with ⟨hge, hle, hss⟩
      rw [ite_eq_left hss]
      have ih : (C.diffAt killed u).decompBuildGates D ≤
          (((C.diffAt killed u).blocks C.root).card - 1) / τ *
            C.size ^ (1 + (((C.diffAt killed u).blocks C.root).card - 1) / τ) :=
        (C.diffAt killed u).decompBuildGates_le hD
      have hBcard : ((C.diffAt killed u).blocks C.root).card = k - (C.blocks u).card := by
        dsimp only [diffAt]; rw [ite_eq_left hss, Finset.card_sdiff_of_subset hss.subset]
      rw [hBcard] at ih
      set m' := (k - (C.blocks u).card - 1) / τ
      have hm' : m' + 1 ≤ m := div_step_le hgt hge hle
      have hpow1 : C.size ≤ C.size ^ m := by
        simpa only [pow_one] using Nat.pow_le_pow_right C.size_pos hm_pos
      have hpow2 : C.size ^ (1 + m') ≤ C.size ^ m :=
        Nat.pow_le_pow_right C.size_pos (by omega)
      calc C.size + (C.diffAt killed u).decompBuildGates D
          ≤ C.size ^ m + m' * C.size ^ (1 + m') := Nat.add_le_add hpow1 ih
        _ ≤ C.size ^ m + (m - 1) * C.size ^ m :=
            Nat.add_le_add_left (Nat.mul_le_mul (by omega) hpow2) _
        _ = (1 + (m - 1)) * C.size ^ m := by ring
        _ = m * C.size ^ m := by rw [Nat.add_sub_cancel' hm_pos]
    calc (pairs.attach.map _).sum
        ≤ pairs.attach.length * (m * C.size ^ m) := by
          refine (List.sum_le_length_nsmul _ (m * C.size ^ m) fun n hn => ?_).trans_eq ?_
          · rw [List.mem_map] at hn
            rcases hn with ⟨⟨⟨killed, u⟩, hx⟩, hm, rfl⟩
            exact hterm ⟨⟨killed, u⟩, hx⟩ hm
          · simp only [List.length_map, smul_eq_mul]
      _ ≤ C.size * (m * C.size ^ m) := by
          refine Nat.mul_le_mul_right _ ?_
          rw [List.length_attach, scanKilled_length]
          exact C.pivotList_length_le D
      _ = m * C.size ^ (1 + m) := by rw [Nat.add_comm 1 m, pow_succ']; ring
  · have hcond : ¬ (1 ≤ D ∧ D < (C.blocks C.root).card) := fun h => hgt h.2
    rw [ite_eq_right hcond]
    exact Nat.zero_le _
termination_by (C.blocks C.root).card
decreasing_by
  change ((C.diffAt killed u).blocks C.root).card < (C.blocks C.root).card
  dsimp only [diffAt]
  rw [ite_eq_left hss]
  exact Finset.card_lt_card (Finset.sdiff_ssubset hss.subset (C.blocks_nonempty u))

end SMCircuit

end Cslib.Circuits.Arithmetic.SetMultilinearPIT
