/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.USTCON
public import CslibFrontier.Probability.MarkovChain.RotationMap
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-length Universal Traversal Sequences (AKLLR 1979)

This module proves the probabilistic existence of polynomial-length **Universal Traversal
Sequences** (UTS) of Aleliunas–Karp–Lipton–Lovász–Rackoff [AleliunasEtAl1979] directly over the
canonical `Cslib.RotationMap` model of regular multigraphs
(`Cslib.Probability.MarkovChain.RotationMap`):

1. **Universal and component-universal traversal sequences (`IsUniversalTraversalSequence`,
   `IsComponentUniversalTraversalSequence`):**
   A port-label sequence `σ : List (Fin d)` is a `(n, d)`-universal traversal sequence if for every
   connected `d`-regular rotation-labeled multigraph `G : Cslib.RotationMap (Fin n) (Fin d)` and
   every pair of vertices `s, t : Fin n`, following `σ` from `s` visits `t` at some step
   `i ≤ σ.length`. `IsComponentUniversalTraversalSequence n d σ` strengthens this to all connected
   `d`-regular multigraphs on `Fin k` for every `k ≤ n`, enabling direct traversal of the connected
   component of `s` in any (possibly disconnected) `USTCONInstance`.
2. **Independent block amplification and union bound (`exists_componentUniversalTraversalSequence`,
   `exists_universalTraversalSequence`):**
   Using `Cslib.RotationMap.hittingTime_randomWalk_le_of_reachable` (`E_s[τ_t] ≤ (k - 1) d k`) and
   `Cslib.RotationMap.survival_randomWalk_mul_pow`, each block of `B := 2 * d * n ^ 2` uniformly
   random port labels hits `t` from any vertex in `t`'s component with probability at least `1 / 2`.
   Repeating `R := Nat.clog 2 (n * d + 2) * (n * d + 3) + 1` independent blocks drives the miss
   probability below `2 ^ (-R) < ((n * d + 2) ^ (n * d + 3))⁻¹`, beating a union bound over all
   `≤ n * n ^ 2 * (n * d) ^ (n * d)` quadruples `(k, G, s, t)` (`1 ≤ k ≤ n`) and yielding a
   sequence of length `≤ 8 * d ^ 2 * n ^ 3 * (Nat.clog 2 (n * d + 2) + 1)`.
3. **Direct `USTCONInstance` rotation map (`USTCONInstance.toRotationMap`):**
   Padding an adjacency matrix `I : USTCONInstance` with self-loops produces a `d`-regular
   `Cslib.RotationMap (Fin I.n) (Fin d)` (`I.n ≤ d`) whose underlying simple graph is `I.graph`
   and whose restriction to the connected component of `I.s` is traversed by any
   `IsComponentUniversalTraversalSequence I.n d σ`
   (`USTCONInstance.mem_USTCON_iff_exists_walkAt_of_componentUTS`).

## Main definitions

* `Cslib.Complexity.IsUniversalTraversalSequence`: universal traversal sequence predicate on
  connected `Cslib.RotationMap (Fin n) (Fin d)`.
* `Cslib.Complexity.IsComponentUniversalTraversalSequence`: component-universal traversal sequence
  predicate covering all connected `Cslib.RotationMap (Fin k) (Fin d)` with `k ≤ n`.
* `Cslib.Complexity.USTCONInstance.toRotationMap`: canonical self-loop-padded `d`-regular
  `Cslib.RotationMap (Fin I.n) (Fin d)` of a `USTCONInstance`.

## Main results

* `Cslib.Complexity.exists_componentUniversalTraversalSequence`: existence of a component-universal
  traversal sequence of length `≤ 8 * d ^ 2 * n ^ 3 * (Nat.clog 2 (n * d + 2) + 1)`.
* `Cslib.Complexity.exists_universalTraversalSequence`: Aleliunas–Karp–Lipton–Lovász–Rackoff
  polynomial-length universal traversal sequence existence theorem [AleliunasEtAl1979].
* `Cslib.Complexity.USTCONInstance.toRotationMap_toSimpleGraph`: the underlying simple graph of
  `I.toRotationMap d hd` is `I.graph`.
* `Cslib.Complexity.USTCONInstance.mem_USTCON_iff_exists_walkAt_of_componentUTS`: exact
  characterization of `I ∈ USTCON` via walking a component-universal traversal sequence.

## References

* [R. Aleliunas, R. M. Karp, R. J. Lipton, L. Lovász, C. Rackoff, *Random Walks, Universal
  Traversal Sequences, and the Complexity of Maze Problems*][AleliunasEtAl1979]
-/

public section

namespace Cslib.Complexity

open Finset Cslib.RotationMap Cslib.Probability.MarkovChain
open scoped ENNReal

/-- A port-label sequence `σ : List (Fin d)` is a **`(n, d)`-universal traversal sequence** if for
every connected `d`-regular rotation-labeled multigraph `G : RotationMap (Fin n) (Fin d)` and
every pair of vertices `s, t : Fin n`, walking along `σ` from `s` visits `t`. -/
@[expose] def IsUniversalTraversalSequence (n d : ℕ) (σ : List (Fin d)) : Prop :=
  ∀ (G : RotationMap (Fin n) (Fin d)), G.toSimpleGraph.Connected →
    ∀ s t : Fin n, ∃ i ≤ σ.length, G.walkAt (s, fun j : Fin σ.length => σ[j.val]) i = t

/-- A port-label sequence `σ : List (Fin d)` is **component-universal up to `(n, d)`** if it is
universal for every connected `d`-regular rotation-labeled multigraph on `Fin k` with `k ≤ n`. -/
@[expose] def IsComponentUniversalTraversalSequence (n d : ℕ) (σ : List (Fin d)) : Prop :=
  ∀ k ≤ n, IsUniversalTraversalSequence k d σ

/-! ### Part 1: Block amplification on `RotationMap` walks -/

/-- Concatenating a prefix walk `k₁` of length `L₁` and a suffix walk `k₂` of length `L₂`. -/
private def appendWalk {D : Type*} {L₁ L₂ : ℕ} (k₁ : Fin L₁ → D) (k₂ : Fin L₂ → D) :
    Fin (L₁ + L₂) → D :=
  fun i => if h : i.val < L₁ then k₁ ⟨i.val, h⟩ else k₂ ⟨i.val - L₁, by omega⟩

private theorem walkAt_appendWalk_le {V D : Type*} (G : RotationMap V D) {L₁ L₂ : ℕ}
    (s : V) (k₁ : Fin L₁ → D) (k₂ : Fin L₂ → D) :
    ∀ i ≤ L₁, G.walkAt (s, appendWalk k₁ k₂) i = G.walkAt (s, k₁) i
  | 0, _ => rfl
  | i + 1, hi => by
    have hlt : i < L₁ := by omega
    rw [G.walkAt_succ_of_lt _ (by omega : i < L₁ + L₂),
      G.walkAt_succ_of_lt _ hlt, walkAt_appendWalk_le G s k₁ k₂ i hlt.le]
    simp only [appendWalk, hlt, ↓reduceDIte]

private theorem walkAt_appendWalk_add {V D : Type*} (G : RotationMap V D) {L₁ L₂ : ℕ}
    (s : V) (k₁ : Fin L₁ → D) (k₂ : Fin L₂ → D) :
    ∀ j ≤ L₂, G.walkAt (s, appendWalk k₁ k₂) (L₁ + j) =
      G.walkAt (G.walkAt (s, k₁) L₁, k₂) j
  | 0, _ => by simpa using walkAt_appendWalk_le G s k₁ k₂ L₁ le_rfl
  | j + 1, hj => by
    have hlt : j < L₂ := by omega
    rw [show L₁ + (j + 1) = (L₁ + j) + 1 by omega,
      G.walkAt_succ_of_lt _ (by omega : L₁ + j < L₁ + L₂),
      G.walkAt_succ_of_lt _ hlt, walkAt_appendWalk_add G s k₁ k₂ j hlt.le]
    have hnot : ¬ (L₁ + j < L₁) := by omega
    simp only [appendWalk, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- Exact bijection splitting `Fin (L₁ + L₂) → D` into `(Fin L₁ → D) × (Fin L₂ → D)`. -/
private def splitFinFunEquiv (D : Type*) (L₁ L₂ : ℕ) :
    (Fin (L₁ + L₂) → D) ≃ (Fin L₁ → D) × (Fin L₂ → D) where
  toFun k := (fun i => k ⟨i.val, by omega⟩, fun j => k ⟨L₁ + j.val, by omega⟩)
  invFun p := appendWalk p.1 p.2
  left_inv k := by
    funext ⟨i, hi⟩
    dsimp only [appendWalk]
    split_ifs with h
    · rfl
    · congr 1; exact Fin.ext (by dsimp only; omega)
  right_inv p := by
    ext i
    · simp [appendWalk, i.isLt]
    · simp [appendWalk]

/-- Single-block miss bound: in a connected `d`-regular multigraph on `k ≤ n` vertices, at most
half of all label sequences of length `B := 2 * d * n ^ 2` avoid target `t` from any `s`. -/
private theorem two_mul_card_avoid_block_le {k n d : ℕ} (hk : k ≤ n) (hd : 1 ≤ d)
    (G : RotationMap (Fin k) (Fin d)) (hG : G.toSimpleGraph.Connected) (s t : Fin k) :
    2 * #{seq : Fin (2 * d * n ^ 2) → Fin d |
        ∀ i ≤ 2 * d * n ^ 2, G.walkAt (s, seq) i ≠ t} ≤ d ^ (2 * d * n ^ 2) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set B := 2 * d * n ^ 2
  have hsurv : 2 * survival G.randomWalk t B s ≤ 1 := by
    have hM := mul_survival_le_hittingTime (P := G.randomWalk) t B s
    have hH := hittingTime_randomWalk_le_of_reachable (G := G) (hG s t)
    simp only [Fintype.card_fin] at hH
    have hnum_nat : 2 * ((k - 1) * (d * k)) ≤ B := by
      dsimp only [B]
      have hk1 : k - 1 ≤ n := by omega
      have hkd : (k - 1) * (d * k) ≤ n * (d * n) :=
        Nat.mul_le_mul hk1 (Nat.mul_le_mul_left d hk)
      calc 2 * ((k - 1) * (d * k)) ≤ 2 * (n * (d * n)) := Nat.mul_le_mul_left 2 hkd
        _ = 2 * d * n ^ 2 := by ring
    have hB_pos : (0 : ℝ≥0∞) < (B : ℝ≥0∞) + 1 := by
      exact_mod_cast (Nat.succ_pos B)
    have hB_top : ((B : ℝ≥0∞) + 1) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top B, by simp⟩
    have h2H : (2 : ℝ≥0∞) * hittingTime G.randomWalk t s ≤ (B : ℝ≥0∞) + 1 := by
      calc (2 : ℝ≥0∞) * hittingTime G.randomWalk t s
          ≤ 2 * (((k - 1 : ℕ) : ℝ≥0∞) * (d * k)) := mul_le_mul_right hH 2
        _ ≤ (B : ℝ≥0∞) := by exact_mod_cast hnum_nat
        _ ≤ (B : ℝ≥0∞) + 1 := le_self_add
    have hmul : ((B : ℝ≥0∞) + 1) * (2 * survival G.randomWalk t B s) ≤ ((B : ℝ≥0∞) + 1) * 1 := by
      calc ((B : ℝ≥0∞) + 1) * (2 * survival G.randomWalk t B s)
          = 2 * (((B : ℝ≥0∞) + 1) * survival G.randomWalk t B s) := by ring
        _ ≤ 2 * hittingTime G.randomWalk t s := mul_le_mul_right hM 2
        _ ≤ (B : ℝ≥0∞) + 1 := h2H
        _ = ((B : ℝ≥0∞) + 1) * 1 := (mul_one _).symm
    exact (ENNReal.mul_le_mul_iff_right hB_pos.ne' hB_top).mp hmul
  have hcnt := G.survival_randomWalk_mul_pow t B s
  simp only [Fintype.card_fin] at hcnt
  have hcast : ((2 * #{seq : Fin B → Fin d | ∀ i ≤ B, G.walkAt (s, seq) i ≠ t} : ℕ) : ℝ≥0∞) ≤
      ((d ^ B : ℕ) : ℝ≥0∞) := by
    push_cast
    rw [← hcnt, ← mul_assoc]
    calc 2 * survival G.randomWalk t B s * (d : ℝ≥0∞) ^ B
        ≤ 1 * (d : ℝ≥0∞) ^ B := mul_le_mul_left hsurv _
      _ = (d : ℝ≥0∞) ^ B := one_mul _
  exact_mod_cast hcast

/-- Multi-block amplification: repeating `R` independent blocks of length `B` reduces the number of
avoiding sequences by a factor of `2 ^ R`. -/
private theorem pow_two_mul_card_avoid_blocks_le {k d B : ℕ}
    (G : RotationMap (Fin k) (Fin d)) (t : Fin k)
    (hblock : ∀ u : Fin k,
      2 * #{seq : Fin B → Fin d | ∀ i ≤ B, G.walkAt (u, seq) i ≠ t} ≤ d ^ B) :
    ∀ R (s : Fin k),
      2 ^ R * #{seq : Fin (R * B) → Fin d | ∀ i ≤ R * B, G.walkAt (s, seq) i ≠ t} ≤
        d ^ (R * B)
  | 0, s => by
    simp only [Nat.zero_mul, pow_zero, one_mul]
    exact (Finset.card_filter_le _ _).trans (by simp)
  | R + 1, s => by
    have hsplit : #{seq : Fin ((R + 1) * B) → Fin d |
          ∀ i ≤ (R + 1) * B, G.walkAt (s, seq) i ≠ t} ≤
        ∑ k₁ ∈ Finset.univ.filter (fun seq : Fin (R * B) → Fin d =>
          ∀ i ≤ R * B, G.walkAt (s, seq) i ≠ t),
          #{k₂ : Fin B → Fin d | ∀ j ≤ B, G.walkAt (G.walkAt (s, k₁) (R * B), k₂) j ≠ t} := by
      have heq_len : (R + 1) * B = R * B + B := by ring
      let e := (Equiv.arrowCongr (finCongr heq_len) (Equiv.refl (Fin d))).trans
        (splitFinFunEquiv (Fin d) (R * B) B)
      rw [← Finset.card_sigma]
      refine Finset.card_le_card_of_injOn (fun seq => ⟨(e seq).1, (e seq).2⟩) (fun seq hseq => ?_)
        (fun a _ b _ hEq => ?_)
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sigma] at hseq ⊢
        have happ : ∀ i ≤ R * B + B,
            G.walkAt (s, appendWalk (e seq).1 (e seq).2) i ≠ t := fun i hi => by
          have hseq_eq : appendWalk (e seq).1 (e seq).2 =
              seq ∘ (finCongr heq_len).symm := by
            have := e.symm_apply_apply seq
            funext idx
            have h1 := congrFun (Equiv.symm_apply_apply (splitFinFunEquiv (Fin d) (R * B) B)
              (seq ∘ (finCongr heq_len).symm)) idx
            exact h1
          have hwalk : ∀ m ≤ R * B + B,
              G.walkAt (s, appendWalk (e seq).1 (e seq).2) m = G.walkAt (s, seq) m := fun m hm => by
            induction m with
            | zero => rfl
            | succ m ihm =>
              have hlt1 : m < R * B + B := by omega
              have hlt2 : m < (R + 1) * B := by omega
              rw [G.walkAt_succ_of_lt _ hlt1, G.walkAt_succ_of_lt _ hlt2, ihm hlt1.le, hseq_eq]
              rfl
          rw [hwalk i hi]
          exact hseq i (by omega)
        refine ⟨fun i hi => ?_, fun j hj => ?_⟩
        · rw [← walkAt_appendWalk_le G s (e seq).1 (e seq).2 i hi]
          exact happ i (by omega)
        · rw [← walkAt_appendWalk_add G s (e seq).1 (e seq).2 j hj]
          exact happ (R * B + j) (by omega)
      · have hp : e a = e b := by
          cases h1 : e a; cases h2 : e b
          simp only [h1, h2, Sigma.mk.inj_iff, heq_eq_eq] at hEq
          rcases hEq with ⟨rfl, rfl⟩; rfl
        exact e.injective hp
    have hsum_le :
        2 * (∑ k₁ ∈ Finset.univ.filter (fun seq : Fin (R * B) → Fin d =>
            ∀ i ≤ R * B, G.walkAt (s, seq) i ≠ t),
            #{k₂ : Fin B → Fin d | ∀ j ≤ B, G.walkAt (G.walkAt (s, k₁) (R * B), k₂) j ≠ t}) ≤
        #{seq : Fin (R * B) → Fin d | ∀ i ≤ R * B, G.walkAt (s, seq) i ≠ t} * d ^ B := by
      rw [Finset.mul_sum]
      calc ∑ k₁ ∈ Finset.univ.filter _,
              2 * #{k₂ : Fin B → Fin d | ∀ j ≤ B, G.walkAt (G.walkAt (s, k₁) (R * B), k₂) j ≠ t}
          ≤ ∑ _k₁ ∈ Finset.univ.filter _, d ^ B :=
            Finset.sum_le_sum fun k₁ _ => hblock _
        _ = #{seq : Fin (R * B) → Fin d | ∀ i ≤ R * B, G.walkAt (s, seq) i ≠ t} * d ^ B := by
            simp
    have hih := pow_two_mul_card_avoid_blocks_le G t hblock R s
    calc 2 ^ (R + 1) * #{seq : Fin ((R + 1) * B) → Fin d |
            ∀ i ≤ (R + 1) * B, G.walkAt (s, seq) i ≠ t}
        = 2 ^ R * (2 * #{seq : Fin ((R + 1) * B) → Fin d |
            ∀ i ≤ (R + 1) * B, G.walkAt (s, seq) i ≠ t}) := by rw [pow_succ]; ring
      _ ≤ 2 ^ R * (#{seq : Fin (R * B) → Fin d | ∀ i ≤ R * B, G.walkAt (s, seq) i ≠ t} *
            d ^ B) :=
          Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 2 hsplit).trans hsum_le)
      _ = (2 ^ R * #{seq : Fin (R * B) → Fin d | ∀ i ≤ R * B, G.walkAt (s, seq) i ≠ t}) *
            d ^ B := by ring
      _ ≤ d ^ (R * B) * d ^ B := Nat.mul_le_mul_right _ hih
      _ = d ^ ((R + 1) * B) := by rw [← pow_add, Nat.add_mul, one_mul]

/-- Cardinality upper bound for `RotationMap (Fin k) (Fin d)` via its underlying involution map. -/
@[instance_reducible]
private noncomputable def rotationMapFintype (k d : ℕ) : Fintype (RotationMap (Fin k) (Fin d)) :=
  Fintype.ofInjective (fun G : RotationMap (Fin k) (Fin d) => G.rot)
    (fun _ _ h => RotationMap.ext h)

private theorem card_rotationMap_le (k d : ℕ) :
    @Fintype.card (RotationMap (Fin k) (Fin d)) (rotationMapFintype k d) ≤ (k * d) ^ (k * d) := by
  let _ := rotationMapFintype k d
  have hinj : Function.Injective (fun G : RotationMap (Fin k) (Fin d) => G.rot) :=
    fun _ _ h => RotationMap.ext h
  calc Fintype.card (RotationMap (Fin k) (Fin d))
      ≤ Fintype.card (Fin k × Fin d → Fin k × Fin d) := Fintype.card_le_of_injective _ hinj
    _ = (k * d) ^ (k * d) := by simp [Fintype.card_prod]

private theorem isComponentUniversalTraversalSequence_nil_of_le_one_or_zero {n d : ℕ}
    (h : n ≤ 1 ∨ d = 0) : IsComponentUniversalTraversalSequence n d [] := by
  intro k hk G hconn s t
  refine ⟨0, le_rfl, ?_⟩
  rw [G.walkAt_zero]
  rcases h with hn | rfl
  · exact Fin.ext (by have := s.isLt; have := t.isLt; omega)
  · obtain ⟨w⟩ := hconn s t
    cases w with
    | nil => rfl
    | @cons _ _ _ hadj _ =>
      obtain ⟨_, p, _⟩ := G.toSimpleGraph_adj.mp hadj
      exact Fin.elim0 p

open scoped Classical in
private theorem card_badAt_biUnion_le {n d R k : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hk : k ≤ n) :
    2 ^ R * (letI := rotationMapFintype k d
      (Finset.univ.filter fun G : RotationMap (Fin k) (Fin d) =>
        G.toSimpleGraph.Connected).biUnion fun G =>
      Finset.univ.biUnion fun s : Fin k => Finset.univ.biUnion fun t : Fin k =>
        Finset.univ.filter fun seq : Fin (R * (2 * d * n ^ 2)) → Fin d =>
          ∀ i ≤ R * (2 * d * n ^ 2), G.walkAt (s, seq) i ≠ t).card ≤
      (n * d) ^ (n * d) * n ^ 2 * d ^ (R * (2 * d * n ^ 2)) := by
  let L := R * (2 * d * n ^ 2)
  let _ := rotationMapFintype k d
  let badAt (G : RotationMap (Fin k) (Fin d)) (s t : Fin k) : Finset (Fin L → Fin d) :=
    Finset.univ.filter fun seq => ∀ i ≤ L, G.walkAt (s, seq) i ≠ t
  have hbG : ((Finset.univ.filter fun G : RotationMap (Fin k) (Fin d) =>
        G.toSimpleGraph.Connected).biUnion fun G =>
      Finset.univ.biUnion fun s : Fin k => Finset.univ.biUnion fun t : Fin k =>
        badAt G s t).card ≤
      ∑ G ∈ Finset.univ.filter (fun G : RotationMap (Fin k) (Fin d) =>
        G.toSimpleGraph.Connected),
        ∑ s : Fin k, ∑ t : Fin k, (badAt G s t).card := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun G _ => ?_)
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ => Finset.card_biUnion_le)
  calc 2 ^ R * _
      ≤ 2 ^ R * ∑ G ∈ Finset.univ.filter (fun G : RotationMap (Fin k) (Fin d) =>
          G.toSimpleGraph.Connected), ∑ s : Fin k, ∑ t : Fin k, (badAt G s t).card :=
        Nat.mul_le_mul_left _ hbG
    _ = ∑ G ∈ Finset.univ.filter (fun G : RotationMap (Fin k) (Fin d) =>
          G.toSimpleGraph.Connected), ∑ s : Fin k, ∑ t : Fin k,
          2 ^ R * (badAt G s t).card := by
        simp only [Finset.mul_sum]
    _ ≤ ∑ _G ∈ Finset.univ.filter (fun G : RotationMap (Fin k) (Fin d) =>
          G.toSimpleGraph.Connected), ∑ _s : Fin k, ∑ _t : Fin k, d ^ L := by
        refine Finset.sum_le_sum fun G hG => Finset.sum_le_sum fun s _ =>
          Finset.sum_le_sum fun t _ => ?_
        have hconn := (Finset.mem_filter.mp hG).2
        exact pow_two_mul_card_avoid_blocks_le G t
          (fun u => two_mul_card_avoid_block_le hk hd G hconn u t) R s
    _ ≤ Fintype.card (RotationMap (Fin k) (Fin d)) * k * k * d ^ L := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hfilt : (Finset.univ.filter fun G : RotationMap (Fin k) (Fin d) =>
            G.toSimpleGraph.Connected).card ≤ Fintype.card (RotationMap (Fin k) (Fin d)) :=
          (Finset.card_filter_le _ _).trans (by simp)
        calc _ = (Finset.univ.filter fun G : RotationMap (Fin k) (Fin d) =>
                G.toSimpleGraph.Connected).card * (k * (k * d ^ L)) := rfl
          _ ≤ Fintype.card (RotationMap (Fin k) (Fin d)) * (k * (k * d ^ L)) :=
              Nat.mul_le_mul_right _ hfilt
          _ = Fintype.card (RotationMap (Fin k) (Fin d)) * k * k * d ^ L := by ring
    _ ≤ (n * d) ^ (n * d) * n ^ 2 * d ^ L := by
        have hrot : Fintype.card (RotationMap (Fin k) (Fin d)) ≤ (n * d) ^ (n * d) := by
          refine (card_rotationMap_le k d).trans ?_
          have hkd : k * d ≤ n * d := Nat.mul_le_mul_right d hk
          calc (k * d) ^ (k * d) ≤ (n * d) ^ (k * d) := Nat.pow_le_pow_left hkd _
            _ ≤ (n * d) ^ (n * d) := Nat.pow_le_pow_right (by nlinarith) hkd
        have hk2 : k * k ≤ n ^ 2 := by
          rw [sq]
          exact Nat.mul_le_mul hk hk
        calc Fintype.card (RotationMap (Fin k) (Fin d)) * k * k * d ^ L
            = Fintype.card (RotationMap (Fin k) (Fin d)) * (k * k) * d ^ L := by ring
          _ ≤ (n * d) ^ (n * d) * n ^ 2 * d ^ L :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hrot hk2)

/-- **Existence of polynomial-length component-universal traversal sequences** [AleliunasEtAl1979]:
for all `n` and `d`, there exists a sequence `σ : List (Fin d)` of length at most
`8 * d ^ 2 * n ^ 3 * (Nat.clog 2 (n * d + 2) + 1)` that traverses every connected `d`-regular
rotation-labeled multigraph on `Fin k` for all `k ≤ n`. -/
theorem exists_componentUniversalTraversalSequence (n d : ℕ) :
    ∃ σ : List (Fin d),
      σ.length ≤ 8 * d ^ 2 * n ^ 3 * (Nat.clog 2 (n * d + 2) + 1) ∧
      IsComponentUniversalTraversalSequence n d σ := by
  by_cases htriv : n ≤ 1 ∨ d = 0
  · exact ⟨[], Nat.zero_le _, isComponentUniversalTraversalSequence_nil_of_le_one_or_zero htriv⟩
  have hn : 2 ≤ n := by omega
  have hd : 1 ≤ d := by omega
  classical
  let c := Nat.clog 2 (n * d + 2)
  let R := c * (n * d + 3) + 1
  let B := 2 * d * n ^ 2
  let L := R * B
  have hL_le : L ≤ 8 * d ^ 2 * n ^ 3 * (c + 1) := by
    have hnd : 2 ≤ n * d := by nlinarith
    have hR_le : R ≤ 4 * n * d * (c + 1) := by
      dsimp only [R]
      nlinarith
    calc L = R * (2 * d * n ^ 2) := rfl
      _ ≤ (4 * n * d * (c + 1)) * (2 * d * n ^ 2) := Nat.mul_le_mul_right _ hR_le
      _ = 8 * d ^ 2 * n ^ 3 * (c + 1) := by ring
  let badAt (k : ℕ) (G : RotationMap (Fin k) (Fin d)) (s t : Fin k) :
      Finset (Fin L → Fin d) :=
    Finset.univ.filter fun seq => ∀ i ≤ L, G.walkAt (s, seq) i ≠ t
  let badAll : Finset (Fin L → Fin d) :=
    (Finset.Icc 1 n).biUnion fun k =>
      letI := rotationMapFintype k d
      (Finset.univ.filter fun G : RotationMap (Fin k) (Fin d) => G.toSimpleGraph.Connected).biUnion
        fun G => Finset.univ.biUnion fun s : Fin k => Finset.univ.biUnion fun t : Fin k =>
          badAt k G s t
  have hbad_card_mul : 2 ^ R * badAll.card ≤ (n * d + 2) ^ (n * d + 3) * d ^ L := by
    have hsum_all : 2 ^ R * badAll.card ≤ n * ((n * d) ^ (n * d) * n ^ 2 * d ^ L) := by
      calc 2 ^ R * badAll.card
          ≤ 2 ^ R * ∑ k ∈ Finset.Icc 1 n, _ := Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ k ∈ Finset.Icc 1 n, 2 ^ R * _ := Finset.mul_sum ..
        _ ≤ ∑ _k ∈ Finset.Icc 1 n, (n * d) ^ (n * d) * n ^ 2 * d ^ L :=
            Finset.sum_le_sum fun k hk => card_badAt_biUnion_le hn hd (Finset.mem_Icc.mp hk).2
        _ = n * ((n * d) ^ (n * d) * n ^ 2 * d ^ L) := by simp
    have hpow_dom : n * ((n * d) ^ (n * d) * n ^ 2) ≤ (n * d + 2) ^ (n * d + 3) := by
      have hn3 : n * n ^ 2 ≤ (n * d + 2) ^ 3 := by
        have h1 : n ≤ n * d + 2 := by nlinarith
        calc n * n ^ 2 = n ^ 3 := by ring
          _ ≤ (n * d + 2) ^ 3 := Nat.pow_le_pow_left h1 3
      have hnd : (n * d) ^ (n * d) ≤ (n * d + 2) ^ (n * d) := Nat.pow_le_pow_left (by omega) _
      calc n * ((n * d) ^ (n * d) * n ^ 2)
          = (n * d) ^ (n * d) * (n * n ^ 2) := by ring
        _ ≤ (n * d + 2) ^ (n * d) * (n * d + 2) ^ 3 := Nat.mul_le_mul hnd hn3
        _ = (n * d + 2) ^ (n * d + 3) := (pow_add _ _ _).symm
    calc 2 ^ R * badAll.card
        ≤ (n * ((n * d) ^ (n * d) * n ^ 2)) * d ^ L := by
          simpa only [mul_assoc] using hsum_all
      _ ≤ (n * d + 2) ^ (n * d + 3) * d ^ L := Nat.mul_le_mul_right _ hpow_dom
  have h2R_gt : (n * d + 2) ^ (n * d + 3) < 2 ^ R := by
    have hclog : n * d + 2 ≤ 2 ^ c := Nat.le_pow_clog (by decide) (n * d + 2)
    have hpow : (n * d + 2) ^ (n * d + 3) ≤ 2 ^ (c * (n * d + 3)) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hclog _
    have hpos : 0 < 2 ^ (c * (n * d + 3)) := Nat.two_pow_pos _
    calc (n * d + 2) ^ (n * d + 3)
        ≤ 2 ^ (c * (n * d + 3)) := hpow
      _ < 2 ^ (c * (n * d + 3) + 1) := by
        rw [pow_succ]
        omega
  have hbad_lt : badAll.card < (Finset.univ : Finset (Fin L → Fin d)).card := by
    have hdL_pos : 0 < d ^ L := Nat.pos_of_ne_zero (pow_ne_zero L (by omega))
    have hstrict : 2 ^ R * badAll.card < 2 ^ R * d ^ L :=
      hbad_card_mul.trans_lt (Nat.mul_lt_mul_of_pos_right h2R_gt hdL_pos)
    have hlt : badAll.card < d ^ L := Nat.lt_of_mul_lt_mul_left hstrict
    simpa [Fintype.card_fun] using hlt
  obtain ⟨seq, _, hseq_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  refine ⟨List.ofFn seq, by simpa only [List.length_ofFn] using hL_le,
    fun k hk G hconn s t => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact Fin.elim0 s
  · have hnot_mem : seq ∉ badAt k G s t := fun hmem => by
      apply hseq_not_bad
      simp only [badAll, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨k, ⟨hk_pos, hk⟩, G, hconn, s, t, hmem⟩
    simp only [badAt, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
      Classical.not_not] at hnot_mem
    obtain ⟨i, hi, hit⟩ := hnot_mem
    refine ⟨i, by simp [hi], ?_⟩
    have hwalk : ∀ m ≤ L,
        G.walkAt (s, fun j : Fin (List.ofFn seq).length => (List.ofFn seq)[j.val]) m =
          G.walkAt (s, seq) m := fun m hm => by
      induction m with
      | zero => rfl
      | succ m ihm =>
        have hlt1 : m < (List.ofFn seq).length := by
          simp only [List.length_ofFn]
          omega
        have hlt2 : m < L := by omega
        rw [G.walkAt_succ_of_lt _ hlt1, G.walkAt_succ_of_lt _ hlt2, ihm hlt2.le]
        simp
    rw [hwalk i hi, hit]

/-- **Aleliunas–Karp–Lipton–Lovász–Rackoff Universal Traversal Sequence Theorem**
[AleliunasEtAl1979]: for all `n` and `d`, there exists a `(n, d)`-universal traversal
sequence of length at most `8 * d ^ 2 * n ^ 3 * (Nat.clog 2 (n * d + 2) + 1)`. -/
theorem exists_universalTraversalSequence (n d : ℕ) :
    ∃ σ : List (Fin d),
      σ.length ≤ 8 * d ^ 2 * n ^ 3 * (Nat.clog 2 (n * d + 2) + 1) ∧
      IsUniversalTraversalSequence n d σ := by
  obtain ⟨σ, hlen, hcomp⟩ := exists_componentUniversalTraversalSequence n d
  exact ⟨σ, hlen, hcomp n le_rfl⟩

/-! ### Part 2: Canonical self-loop-padded `RotationMap` for `USTCONInstance` -/

namespace USTCONInstance

/-- Canonical `d`-regular rotation-labeled multigraph for `I : USTCONInstance` (`I.n ≤ d`):
port `p < I.n` traverses edge `(v, p)` when `I.adj v p = true` and is a self-loop otherwise;
ports `I.n ≤ p < d` are self-loops. -/
@[expose] def toRotationMap (I : USTCONInstance) (d : ℕ) (hd : I.n ≤ d) :
    RotationMap (Fin I.n) (Fin d) where
  rot
    | (v, p) =>
      if hp : p.val < I.n then
        if I.adj v ⟨p.val, hp⟩ then (⟨p.val, hp⟩, ⟨v.val, v.isLt.trans_le hd⟩) else (v, p)
      else (v, p)
  rot_involutive := by
    rintro ⟨v, p⟩
    dsimp only
    by_cases hp : p.val < I.n
    · simp only [hp, ↓reduceDIte]
      by_cases hadj : I.adj v ⟨p.val, hp⟩ = true
      · have hsym : I.adj ⟨p.val, hp⟩ v = true := by rw [I.symm]; exact hadj
        simp only [hadj, ↓reduceIte, v.isLt, ↓reduceDIte, Fin.eta, hsym]
      · have hfalse : I.adj v ⟨p.val, hp⟩ = false := Bool.eq_false_iff.mpr hadj
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, hp, ↓reduceDIte]
    · simp only [hp, ↓reduceDIte]

/-- Explicit formula for the neighbor function of `I.toRotationMap d hd`. -/
theorem neighbor_toRotationMap (I : USTCONInstance) (d : ℕ) (hd : I.n ≤ d)
    (v : Fin I.n) (p : Fin d) :
    (I.toRotationMap d hd).neighbor v p =
      if hp : p.val < I.n then
        if I.adj v ⟨p.val, hp⟩ then ⟨p.val, hp⟩ else v
      else v := by
  unfold RotationMap.neighbor toRotationMap
  dsimp only
  split_ifs <;> rfl

/-- The underlying simple graph of `I.toRotationMap d hd` is identically `I.graph`. -/
theorem toRotationMap_toSimpleGraph (I : USTCONInstance) (d : ℕ) (hd : I.n ≤ d) :
    (I.toRotationMap d hd).toSimpleGraph = I.graph := by
  ext u v
  simp only [RotationMap.toSimpleGraph_adj, USTCONInstance.graph_adj, ne_eq]
  constructor
  · rintro ⟨hne, p, hp⟩
    rw [neighbor_toRotationMap] at hp
    split_ifs at hp with hlt hadj
    · have hveq : (⟨p.val, hlt⟩ : Fin I.n) = v := hp
      subst hveq; exact hadj
    · exact absurd hp hne
    · exact absurd hp hne
  · intro hadj
    refine ⟨fun huv => by subst huv; simp [I.loopless] at hadj, ⟨v.val, v.isLt.trans_le hd⟩, ?_⟩
    rw [neighbor_toRotationMap]
    simp [v.isLt, hadj]

/-- Every step of `I.toRotationMap d hd` stays within the connected component of its start
vertex. -/
theorem reachable_walkAt_toRotationMap (I : USTCONInstance) (d : ℕ) (hd : I.n ≤ d)
    {L : ℕ} (s : Fin I.n) (k : Fin L → Fin d) (i : ℕ) :
    I.graph.Reachable s ((I.toRotationMap d hd).walkAt (s, k) i) := by
  induction i with
  | zero => exact SimpleGraph.Reachable.refl s
  | succ i ih =>
    by_cases h : i < L
    · rw [(I.toRotationMap d hd).walkAt_succ_of_lt _ h, neighbor_toRotationMap]
      split_ifs with hp hadj
      · exact ih.trans (SimpleGraph.Adj.reachable hadj)
      · exact ih
      · exact ih
    · rw [(I.toRotationMap d hd).walkAt_succ_of_le _ (Nat.not_lt.mp h)]
      exact ih

/-- **Exact UTS characterization of `USTCON`**: for any `I : USTCONInstance`, `d ≥ I.n`, and any
component-universal traversal sequence `σ` up to `(I.n, d)`, `I ∈ USTCON` holds if and only if
walking `σ` in `I.toRotationMap d hd` from `I.s` visits `I.t`. -/
theorem mem_USTCON_iff_exists_walkAt_of_componentUTS (I : USTCONInstance) {d : ℕ} (hd : I.n ≤ d)
    {σ : List (Fin d)} (hσ : IsComponentUniversalTraversalSequence I.n d σ) :
    I ∈ USTCON ↔
      ∃ i ≤ σ.length,
        (I.toRotationMap d hd).walkAt (I.s, fun j : Fin σ.length => σ[j.val]) i = I.t := by
  constructor
  · intro hst
    classical
    let C := {v : Fin I.n // I.graph.Reachable I.s v}
    let k := Fintype.card C
    have hk_le : k ≤ I.n := (Fintype.card_subtype_le _).trans (by simp)
    let e : Fin k ≃ C := (Fintype.equivFin C).symm
    let G := I.toRotationMap d hd
    have hclosed : ∀ (u : C) (p : Fin d), I.graph.Reachable I.s (G.neighbor u.val p) := by
      intro u p
      rw [neighbor_toRotationMap]
      split_ifs with hp hadj
      · exact u.property.trans (SimpleGraph.Adj.reachable hadj)
      · exact u.property
      · exact u.property
    let GC : RotationMap (Fin k) (Fin d) :=
      { rot := fun q =>
          let r := G.rot ((e q.1).val, q.2)
          (e.symm ⟨r.1, hclosed (e q.1) q.2⟩, r.2)
        rot_involutive := by
          rintro ⟨u, p⟩
          dsimp only
          simp only [Equiv.apply_symm_apply, Prod.mk.eta, RotationMap.rot_rot, Subtype.coe_eta,
            Equiv.symm_apply_apply] }
    have : Nonempty (Fin k) := ⟨e.symm ⟨I.s, SimpleGraph.Reachable.refl I.s⟩⟩
    have hGC_conn : GC.toSimpleGraph.Connected := by
      refine ⟨fun a b => ?_⟩
      have hab : I.graph.Reachable (e a).val (e b).val := (e a).property.symm.trans (e b).property
      obtain ⟨w⟩ := hab
      have hGeq : G.toSimpleGraph = I.graph := I.toRotationMap_toSimpleGraph d hd
      have hlift : ∀ {u v : Fin I.n} (hu : I.graph.Reachable I.s u) (hv : I.graph.Reachable I.s v),
          I.graph.Walk u v →
            GC.toSimpleGraph.Reachable (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩) := by
        intro u v hu hv p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy p ih =>
          have hy : I.graph.Reachable I.s y := hu.trans (SimpleGraph.Adj.reachable hxy)
          refine SimpleGraph.Reachable.trans ?_ (ih hy hv)
          have hxyG : G.toSimpleGraph.Adj x y := hGeq.symm ▸ hxy
          obtain ⟨hne, port, hport⟩ := G.toSimpleGraph_adj.mp hxyG
          refine SimpleGraph.Adj.reachable (GC.toSimpleGraph_adj.mpr ⟨?_, port, ?_⟩)
          · intro hEq
            have := congrArg (fun q => (e q).val) hEq
            simp only [Equiv.apply_symm_apply] at this
            exact hne this
          · change e.symm ⟨G.neighbor (e (e.symm ⟨x, hu⟩)).val port, _⟩ = e.symm ⟨y, hy⟩
            simp only [Equiv.apply_symm_apply]
            exact congrArg e.symm (Subtype.ext hport)
      have h1 := hlift (e a).property (e b).property w
      simpa only [Subtype.coe_eta, Equiv.symm_apply_apply] using h1
    let sC : Fin k := e.symm ⟨I.s, SimpleGraph.Reachable.refl I.s⟩
    let tC : Fin k := e.symm ⟨I.t, hst⟩
    obtain ⟨i, hi, hit⟩ := hσ k hk_le GC hGC_conn sC tC
    have hsim : ∀ m ≤ σ.length,
        (e (GC.walkAt (sC, fun j : Fin σ.length => σ[j.val]) m)).val =
          G.walkAt (I.s, fun j : Fin σ.length => σ[j.val]) m := fun m hm => by
      induction m with
      | zero => simp [sC]
      | succ m ihm =>
        have hlt : m < σ.length := by omega
        rw [GC.walkAt_succ_of_lt _ hlt, G.walkAt_succ_of_lt _ hlt, ← ihm hlt.le]
        change (e (e.symm ⟨G.neighbor _ _, _⟩)).val = _
        simp only [Equiv.apply_symm_apply]
    refine ⟨i, hi, ?_⟩
    rw [← hsim i hi, hit]
    simp [tC]
  · rintro ⟨i, -, hit⟩
    change I.graph.Reachable I.s I.t
    rw [← hit]
    exact I.reachable_walkAt_toRotationMap d hd I.s _ i

end USTCONInstance

end Cslib.Complexity
