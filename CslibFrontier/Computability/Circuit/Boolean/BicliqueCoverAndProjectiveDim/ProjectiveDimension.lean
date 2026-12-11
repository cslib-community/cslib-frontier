/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Computability.Circuit.Boolean.BicliqueCoverAndProjectiveDim.Invariants
public import CslibFrontier.Computability.Circuit.Boolean.NegationNormalForm
public import CslibFrontier.Computability.Circuit.Formula.Composition
import Mathlib.Tactic.Ring

/-!
# Pudlák–Rödl Branching-Program Subspaces and NNF-to-Branching-Program Translation

This module supplies the two core constructions behind the characteristic-free Pudlák–Rödl
projective-dimension lower bound and `NC¹` transfer in
`CslibFrontier.Computability.Circuit.Boolean.BicliqueCoverAndProjectiveDim`:

* The left and right linear-equation subspaces `bpLeftSubmodule` and `bpRightSubmodule` in
  `Fin (bp.size + 1) → K` characterizing a deterministic branching program's evaluation over any
  division ring `K` [PudlakRodl1992], and
* Sequential branching-program composition (`seqBP`) compiling any depth-`d` NNF Boolean formula
  into a deterministic branching program of size at most `3 * 2 ^ d`.

## Main definitions

* `Cslib.Circuits.Boolean.bpLeftSubmodule`, `Cslib.Circuits.Boolean.bpRightSubmodule`: the left and
  right subspaces in `K ^ (bp.size + 1)` witnessing the Pudlák–Rödl projective representation of a
  deterministic branching program `bp`.

## Main results

* `Cslib.Circuits.Boolean.mem_inf_bpSubmodules_iff_eval`: exact characterization of vectors in
  `bpLeftSubmodule K bp u ⊓ bpRightSubmodule K bp v` in terms of `bp.nodes.eval (Fin.append u v)`.
* `Cslib.Circuits.Boolean.exists_bp_of_isNNF`, `Cslib.Circuits.Boolean.isNNF_rename`:
  depth-preserving NNF-to-branching-program compilation (`size ≤ 3 * 2 ^ depth`) and NNF stability
  under input renaming.
* `Cslib.Circuits.Boolean.three_mul_two_pow_log_le_pow`: polynomial size envelope
  `3 * 2 ^ d + 1 ≤ m ^ (3 * c + 3)` from `d ≤ c * (log₂(2m) + 1) + 1` (`4 ≤ m`).

## Implementation notes

* All node-by-node linear equation predicates (`stepLeftCond`, `stepRightCond`, `bpLeftCond`,
  `bpRightCond`) and their subspace-closure proofs remain `private`, exposing only the assembled
  submodules `bpLeftSubmodule`, `bpRightSubmodule`, and `mem_inf_bpSubmodules_iff_eval`.
* Coordinate `Fin.last bp.size` acts as the homogenizing scalar for `.sink true`, so the
  characterization `bpCond_iff_eval` holds over any `[Zero K]` without any characteristic
  assumption on `K`.
* `seqBP` sequentially composes two branching programs by redirecting `.sink jumpVal` nodes of the
  first program to the start node of the second; all low-level node-splicing helpers stay `private`.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [P. Pudlák, V. Rödl, *A combinatorial approach to complexity*][PudlakRodl1992]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Circuits Cslib.BranchingPrograms

/-! ### Section 1: Characteristic-free branching-program subspace equations -/

section PudlakRodlBridge

variable {K : Type*} {m₁ m₂ s : ℕ}

private def stepLeftCond [Zero K] {n : ℕ}
    (step : BranchingProgram.Step (Fin (m₁ + m₂)) Bool (Fin n))
    (emb : Fin (n + 1) → Fin (s + 1)) (u : BitString m₁) (ψ : Fin (s + 1) → K) : Prop :=
  match step with
  | .sink true => ψ (emb (Fin.last n)) = ψ (Fin.last s)
  | .sink false => ψ (emb (Fin.last n)) = 0
  | .branch i next =>
    Fin.addCases
      (fun i₁ => ψ (emb (Fin.last n)) = ψ (emb (next (u i₁)).castSucc))
      (fun _ => True) i

private def stepRightCond {n : ℕ}
    (step : BranchingProgram.Step (Fin (m₁ + m₂)) Bool (Fin n))
    (emb : Fin (n + 1) → Fin (s + 1)) (v : BitString m₂) (ψ : Fin (s + 1) → K) : Prop :=
  match step with
  | .sink _ => True
  | .branch i next =>
    Fin.addCases
      (fun _ => True)
      (fun i₂ => ψ (emb (Fin.last n)) = ψ (emb (next (v i₂)).castSucc)) i

private def bpLeftCond [Zero K] :
    {n : ℕ} → BranchingProgram.Nodes (Fin (m₁ + m₂)) Bool n →
      (Fin n → Fin (s + 1)) → BitString m₁ → (Fin (s + 1) → K) → Prop
  | _, .empty, _, _, _ => True
  | _, .node P step, emb, u, ψ =>
    bpLeftCond P (emb ∘ Fin.castSucc) u ψ ∧ stepLeftCond step emb u ψ

private def bpRightCond :
    {n : ℕ} → BranchingProgram.Nodes (Fin (m₁ + m₂)) Bool n →
      (Fin n → Fin (s + 1)) → BitString m₂ → (Fin (s + 1) → K) → Prop
  | _, .empty, _, _, _ => True
  | _, .node P step, emb, v, ψ =>
    bpRightCond P (emb ∘ Fin.castSucc) v ψ ∧ stepRightCond step emb v ψ

private theorem bpLeftCond_zero [Zero K] :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes (Fin (m₁ + m₂)) Bool n)
      (emb : Fin n → Fin (s + 1)) (u : BitString m₁),
      bpLeftCond P emb u (0 : Fin (s + 1) → K)
  | _, .empty, _, _ => trivial
  | _, .node P step, emb, u => by
    simp only [bpLeftCond]
    refine ⟨bpLeftCond_zero P _ u, ?_⟩
    cases step with
    | sink b => cases b <;> rfl
    | branch i _ =>
      dsimp only [stepLeftCond]
      induction i using Fin.addCases with
      | left _ =>
        simp only [Fin.addCases_left]
        rfl
      | right _ => simp only [Fin.addCases_right]

private theorem bpLeftCond_add [AddZeroClass K] :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes (Fin (m₁ + m₂)) Bool n)
      (emb : Fin n → Fin (s + 1)) (u : BitString m₁) {ψ₁ ψ₂ : Fin (s + 1) → K},
      bpLeftCond P emb u ψ₁ → bpLeftCond P emb u ψ₂ → bpLeftCond P emb u (ψ₁ + ψ₂)
  | _, .empty, _, _, _, _, _, _ => trivial
  | _, .node P step, emb, u, _, _, h₁, h₂ => by
    simp only [bpLeftCond] at h₁ h₂ ⊢
    rcases h₁ with ⟨hP₁, hs₁⟩
    rcases h₂ with ⟨hP₂, hs₂⟩
    refine ⟨bpLeftCond_add P _ u hP₁ hP₂, ?_⟩
    cases step with
    | sink b =>
      cases b
      · simp only [stepLeftCond, Pi.add_apply] at hs₁ hs₂ ⊢
        rw [hs₁, hs₂, add_zero]
      · simp only [stepLeftCond, Pi.add_apply] at hs₁ hs₂ ⊢
        rw [hs₁, hs₂]
    | branch i next =>
      dsimp only [stepLeftCond] at hs₁ hs₂ ⊢
      induction i using Fin.addCases with
      | left i₁ =>
        simp only [Fin.addCases_left, Pi.add_apply] at hs₁ hs₂ ⊢
        rw [hs₁, hs₂]
      | right _ => simp only [Fin.addCases_right]

private theorem bpLeftCond_smul [Semiring K] :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes (Fin (m₁ + m₂)) Bool n)
      (emb : Fin n → Fin (s + 1)) (u : BitString m₁) (c : K) {ψ : Fin (s + 1) → K},
      bpLeftCond P emb u ψ → bpLeftCond P emb u (c • ψ)
  | _, .empty, _, _, _, _, _ => trivial
  | _, .node P step, emb, u, c, _, h => by
    simp only [bpLeftCond] at h ⊢
    rcases h with ⟨hP, hs⟩
    refine ⟨bpLeftCond_smul P _ u c hP, ?_⟩
    cases step with
    | sink b =>
      cases b
      · simp only [stepLeftCond, Pi.smul_apply, smul_eq_mul] at hs ⊢
        rw [hs, mul_zero]
      · simp only [stepLeftCond, Pi.smul_apply, smul_eq_mul] at hs ⊢
        rw [hs]
    | branch i next =>
      dsimp only [stepLeftCond] at hs ⊢
      induction i using Fin.addCases with
      | left i₁ =>
        simp only [Fin.addCases_left, Pi.smul_apply, smul_eq_mul] at hs ⊢
        rw [hs]
      | right _ => simp only [Fin.addCases_right]

private theorem bpRightCond_zero [Zero K] :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes (Fin (m₁ + m₂)) Bool n)
      (emb : Fin n → Fin (s + 1)) (v : BitString m₂),
      bpRightCond P emb v (0 : Fin (s + 1) → K)
  | _, .empty, _, _ => trivial
  | _, .node P step, emb, v => by
    simp only [bpRightCond]
    refine ⟨bpRightCond_zero P _ v, ?_⟩
    cases step with
    | sink _ => trivial
    | branch i _ =>
      dsimp only [stepRightCond]
      induction i using Fin.addCases with
      | left _ => simp only [Fin.addCases_left]
      | right _ =>
        simp only [Fin.addCases_right]
        rfl

private theorem bpRightCond_add [AddZeroClass K] :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes (Fin (m₁ + m₂)) Bool n)
      (emb : Fin n → Fin (s + 1)) (v : BitString m₂) {ψ₁ ψ₂ : Fin (s + 1) → K},
      bpRightCond P emb v ψ₁ → bpRightCond P emb v ψ₂ → bpRightCond P emb v (ψ₁ + ψ₂)
  | _, .empty, _, _, _, _, _, _ => trivial
  | _, .node P step, emb, v, _, _, h₁, h₂ => by
    simp only [bpRightCond] at h₁ h₂ ⊢
    rcases h₁ with ⟨hP₁, hs₁⟩
    rcases h₂ with ⟨hP₂, hs₂⟩
    refine ⟨bpRightCond_add P _ v hP₁ hP₂, ?_⟩
    cases step with
    | sink _ => trivial
    | branch i next =>
      dsimp only [stepRightCond] at hs₁ hs₂ ⊢
      induction i using Fin.addCases with
      | left _ => simp only [Fin.addCases_left]
      | right i₂ =>
        simp only [Fin.addCases_right, Pi.add_apply] at hs₁ hs₂ ⊢
        rw [hs₁, hs₂]

private theorem bpRightCond_smul [Semiring K] :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes (Fin (m₁ + m₂)) Bool n)
      (emb : Fin n → Fin (s + 1)) (v : BitString m₂) (c : K) {ψ : Fin (s + 1) → K},
      bpRightCond P emb v ψ → bpRightCond P emb v (c • ψ)
  | _, .empty, _, _, _, _, _ => trivial
  | _, .node P step, emb, v, c, _, h => by
    simp only [bpRightCond] at h ⊢
    rcases h with ⟨hP, hs⟩
    refine ⟨bpRightCond_smul P _ v c hP, ?_⟩
    cases step with
    | sink _ => trivial
    | branch i next =>
      dsimp only [stepRightCond] at hs ⊢
      induction i using Fin.addCases with
      | left _ => simp only [Fin.addCases_left]
      | right i₂ =>
        simp only [Fin.addCases_right, Pi.smul_apply, smul_eq_mul] at hs ⊢
        rw [hs]

private theorem bpCond_iff_eval [Zero K]
    (u : BitString m₁) (v : BitString m₂) (ψ : Fin (s + 1) → K) :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes (Fin (m₁ + m₂)) Bool n) (emb : Fin n → Fin (s + 1)),
      (bpLeftCond P emb u ψ ∧ bpRightCond P emb v ψ) ↔
        ∀ q : Fin n, ψ (emb q) = if P.eval (Fin.append u v) q then ψ (Fin.last s) else 0
  | _, .empty, _ => ⟨fun _ q => q.elim0, fun _ => ⟨trivial, trivial⟩⟩
  | _, .node P step, emb => by
    constructor
    · -- Forward: left + right node equations force every node's coordinate to equal its value.
      rintro ⟨⟨hLP, hLs⟩, ⟨hRP, hRs⟩⟩
      have ih := (bpCond_iff_eval u v ψ P (emb ∘ Fin.castSucc)).mp ⟨hLP, hRP⟩
      intro q
      refine Fin.lastCases ?_ (fun q' => ?_) q
      · cases step with
        | sink b =>
          cases b <;> simpa [stepLeftCond, BranchingProgram.Nodes.eval_node_last_sink] using hLs
        | branch i next =>
          rw [BranchingProgram.Nodes.eval_node_last_branch]
          dsimp only [stepLeftCond] at hLs
          dsimp only [stepRightCond] at hRs
          induction i using Fin.addCases with
          | left i₁ =>
            simp only [Fin.addCases_left] at hLs
            rw [hLs, Fin.append_left]
            exact ih (next (u i₁))
          | right i₂ =>
            simp only [Fin.addCases_right] at hRs
            rw [hRs, Fin.append_right]
            exact ih (next (v i₂))
      · rw [BranchingProgram.Nodes.eval_node_castSucc]
        exact ih q'
    · -- Backward: evaluation-consistent vectors satisfy both left and right equations.
      intro hall
      have ih := (bpCond_iff_eval u v ψ P (emb ∘ Fin.castSucc)).mpr fun q' => by
        simpa only [Function.comp_apply, BranchingProgram.Nodes.eval_node_castSucc] using
          hall q'.castSucc
      refine ⟨⟨ih.1, ?_⟩, ⟨ih.2, ?_⟩⟩
      · cases step with
        | sink b =>
          have hlast := hall (Fin.last _)
          rw [BranchingProgram.Nodes.eval_node_last_sink] at hlast
          cases b <;> simpa [stepLeftCond] using hlast
        | branch i next =>
          dsimp only [stepLeftCond]
          induction i using Fin.addCases with
          | left i₁ =>
            simp only [Fin.addCases_left]
            have hlast := hall (Fin.last _)
            have hprev := hall (next (u i₁)).castSucc
            rw [BranchingProgram.Nodes.eval_node_last_branch, Fin.append_left] at hlast
            rw [BranchingProgram.Nodes.eval_node_castSucc] at hprev
            exact hlast.trans hprev.symm
          | right _ => simp only [Fin.addCases_right]
      · cases step with
        | sink _ => trivial
        | branch i next =>
          dsimp only [stepRightCond]
          induction i using Fin.addCases with
          | left _ => simp only [Fin.addCases_left]
          | right i₂ =>
            simp only [Fin.addCases_right]
            have hlast := hall (Fin.last _)
            have hprev := hall (next (v i₂)).castSucc
            rw [BranchingProgram.Nodes.eval_node_last_branch, Fin.append_right] at hlast
            rw [BranchingProgram.Nodes.eval_node_castSucc] at hprev
            exact hlast.trans hprev.symm

/-- Left Pudlák–Rödl subspace in `K ^ (bp.size + 1)` imposing sink and left-input branch equations
for `u : BitString m₁` [PudlakRodl1992]. -/
def bpLeftSubmodule (K : Type*) [DivisionRing K] {m₁ m₂ : ℕ}
    (bp : BranchingProgram (Fin (m₁ + m₂)) Bool) (u : BitString m₁) :
    Submodule K (Fin (bp.size + 1) → K) where
  carrier := {ψ | bpLeftCond bp.nodes Fin.castSucc u ψ}
  zero_mem' := bpLeftCond_zero bp.nodes Fin.castSucc u
  add_mem' := bpLeftCond_add bp.nodes Fin.castSucc u
  smul_mem' c _ h := bpLeftCond_smul bp.nodes Fin.castSucc u c h

/-- Right Pudlák–Rödl subspace in `K ^ (bp.size + 1)` imposing right-input branch equations for
`v : BitString m₂` and the start-node acceptance equation [PudlakRodl1992]. -/
def bpRightSubmodule (K : Type*) [DivisionRing K] {m₁ m₂ : ℕ}
    (bp : BranchingProgram (Fin (m₁ + m₂)) Bool) (v : BitString m₂) :
    Submodule K (Fin (bp.size + 1) → K) where
  carrier := {ψ | bpRightCond bp.nodes Fin.castSucc v ψ ∧
    ψ bp.start.castSucc = ψ (Fin.last bp.size)}
  zero_mem' := ⟨bpRightCond_zero bp.nodes Fin.castSucc v, rfl⟩
  add_mem' := fun ⟨h₁, e₁⟩ ⟨h₂, e₂⟩ =>
    ⟨bpRightCond_add bp.nodes Fin.castSucc v h₁ h₂, by simp [e₁, e₂]⟩
  smul_mem' := fun c _ ⟨h, e⟩ =>
    ⟨bpRightCond_smul bp.nodes Fin.castSucc v c h, by simp [e]⟩

/-- Membership in `bpLeftSubmodule K bp u ⊓ bpRightSubmodule K bp v` is equivalent to consistency
with `bp.nodes.eval (Fin.append u v)` together with `ψ bp.start.castSucc = ψ (Fin.last bp.size)`. -/
theorem mem_inf_bpSubmodules_iff_eval (K : Type*) [DivisionRing K] {m₁ m₂ : ℕ}
    (bp : BranchingProgram (Fin (m₁ + m₂)) Bool) (u : BitString m₁) (v : BitString m₂)
    (ψ : Fin (bp.size + 1) → K) :
    ψ ∈ bpLeftSubmodule K bp u ⊓ bpRightSubmodule K bp v ↔
      (∀ q : Fin bp.size,
        ψ q.castSucc = if bp.nodes.eval (Fin.append u v) q then ψ (Fin.last bp.size) else 0) ∧
      ψ bp.start.castSucc = ψ (Fin.last bp.size) := by
  change (bpLeftCond bp.nodes Fin.castSucc u ψ ∧
      bpRightCond bp.nodes Fin.castSucc v ψ ∧ ψ bp.start.castSucc = ψ (Fin.last bp.size)) ↔ _
  rw [← and_assoc, bpCond_iff_eval]

end PudlakRodlBridge

/-! ### Section 2: NNF formula-to-branching-program compilation -/

section FormulaToBranchingProgram

variable {n : ℕ}

/-- Sequential composition of branching-program node lists: run `P`, jumping to `qStart` in `Q`
whenever `P` reaches `.sink jumpVal`. -/
private def seqNodes {q : ℕ} (i₀ : Fin n) (jumpVal : Bool)
    (Q : BranchingProgram.Nodes (Fin n) Bool q) (qStart : Fin q) :
    {p : ℕ} → BranchingProgram.Nodes (Fin n) Bool p →
      BranchingProgram.Nodes (Fin n) Bool (q + p)
  | _, .empty => Q
  | @Nat.succ p, .node P step =>
    let prev := seqNodes i₀ jumpVal Q qStart P
    let step' : BranchingProgram.Step (Fin n) Bool (Fin (q + p)) :=
      match step with
      | .sink b =>
        if b == jumpVal then .branch i₀ fun _ => qStart.castAdd p
        else .sink b
      | .branch i next => .branch i fun b => Fin.natAdd q (next b)
    prev.node step'

private theorem eval_seqNodes_left {q : ℕ} (i₀ : Fin n) (jumpVal : Bool)
    (Q : BranchingProgram.Nodes (Fin n) Bool q) (qStart : Fin q) (x : BitString n) :
    ∀ {p : ℕ} (P : BranchingProgram.Nodes (Fin n) Bool p) (v : Fin q),
      (seqNodes i₀ jumpVal Q qStart P).eval x (v.castAdd p) = Q.eval x v
  | _, .empty, _ => rfl
  | @Nat.succ p, .node P _, v => by
    have hcast : v.castAdd (p + 1) = (v.castAdd p).castSucc := Fin.ext rfl
    rw [hcast]
    change ((seqNodes i₀ jumpVal Q qStart P).node _).eval x (v.castAdd p).castSucc = _
    rw [BranchingProgram.Nodes.eval_node_castSucc]
    exact eval_seqNodes_left i₀ jumpVal Q qStart x P v

private theorem eval_seqNodes_right {q : ℕ} (i₀ : Fin n) (jumpVal : Bool)
    (Q : BranchingProgram.Nodes (Fin n) Bool q) (qStart : Fin q) (x : BitString n) :
    ∀ {p : ℕ} (P : BranchingProgram.Nodes (Fin n) Bool p) (w : Fin p),
      (seqNodes i₀ jumpVal Q qStart P).eval x (Fin.natAdd q w) =
        if P.eval x w == jumpVal then Q.eval x qStart else P.eval x w
  | _, .empty, w => w.elim0
  | @Nat.succ p, .node P step, w => by
    refine Fin.lastCases ?_ (fun w' => ?_) w
    · have hlast : Fin.natAdd q (Fin.last p) = Fin.last (q + p) := Fin.ext (by simp)
      rw [hlast]
      cases step with
      | sink b =>
        rw [BranchingProgram.Nodes.eval_node_last_sink]
        by_cases hb : b == jumpVal
        · change ((seqNodes i₀ jumpVal Q qStart P).node
            (if b == jumpVal then .branch i₀ fun _ => qStart.castAdd p else .sink b)).eval x
            (Fin.last (q + p)) = _
          simp only [hb, ↓reduceIte, BranchingProgram.Nodes.eval_node_last_branch]
          exact eval_seqNodes_left i₀ jumpVal Q qStart x P qStart
        · change ((seqNodes i₀ jumpVal Q qStart P).node
            (if b == jumpVal then .branch i₀ fun _ => qStart.castAdd p else .sink b)).eval x
            (Fin.last (q + p)) = _
          simp only [hb, Bool.false_eq_true, ↓reduceIte,
            BranchingProgram.Nodes.eval_node_last_sink]
      | branch i next =>
        change ((seqNodes i₀ jumpVal Q qStart P).node
          (.branch i fun b => Fin.natAdd q (next b))).eval x (Fin.last (q + p)) = _
        rw [BranchingProgram.Nodes.eval_node_last_branch,
          BranchingProgram.Nodes.eval_node_last_branch]
        exact eval_seqNodes_right i₀ jumpVal Q qStart x P (next (x i))
    · have hcast : Fin.natAdd q w'.castSucc = (Fin.natAdd q w').castSucc := Fin.ext (by simp)
      rw [hcast]
      change ((seqNodes i₀ jumpVal Q qStart P).node _).eval x (Fin.natAdd q w').castSucc = _
      rw [BranchingProgram.Nodes.eval_node_castSucc, BranchingProgram.Nodes.eval_node_castSucc]
      exact eval_seqNodes_right i₀ jumpVal Q qStart x P w'

/-- Sequential composition of two branching programs: run `P₁`, jumping to `P₂` whenever `P₁`
evaluates to `jumpVal`. -/
private def seqBP (i₀ : Fin n) (jumpVal : Bool)
    (P₁ P₂ : BranchingProgram (Fin n) Bool) : BranchingProgram (Fin n) Bool where
  nodes := seqNodes i₀ jumpVal P₂.nodes P₂.start P₁.nodes
  start := Fin.natAdd P₂.size P₁.start

private theorem eval_seqBP (i₀ : Fin n) (jumpVal : Bool)
    (P₁ P₂ : BranchingProgram (Fin n) Bool) (x : BitString n) :
    (seqBP i₀ jumpVal P₁ P₂).eval x =
      if P₁.eval x == jumpVal then P₂.eval x else P₁.eval x :=
  eval_seqNodes_right i₀ jumpVal P₂.nodes P₂.start x P₁.nodes P₁.start

private theorem size_seqBP_le (i₀ : Fin n) (jumpVal : Bool)
    (P₁ P₂ : BranchingProgram (Fin n) Bool) {d₁ d₂ : ℕ}
    (hsz₁ : P₁.size ≤ 3 * 2 ^ d₁) (hsz₂ : P₂.size ≤ 3 * 2 ^ d₂) :
    (seqBP i₀ jumpVal P₁ P₂).size ≤ 3 * 2 ^ (max d₁ d₂ + 1) := by
  change P₂.size + P₁.size ≤ 3 * 2 ^ (max d₁ d₂ + 1)
  rw [pow_succ, mul_two]
  have h1 : P₁.size ≤ 3 * 2 ^ max d₁ d₂ :=
    hsz₁.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
  have h2 : P₂.size ≤ 3 * 2 ^ max d₁ d₂ :=
    hsz₂.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
  omega

private def bpLit (i : Fin n) (pol : Bool) : BranchingProgram (Fin n) Bool where
  nodes :=
    ((BranchingProgram.Nodes.empty.node (.sink false)).node (.sink true)).node
      (.branch i fun b => if b == pol then Fin.last 1 else (Fin.last 0).castSucc)
  start := Fin.last 2

private theorem eval_bpLit (i : Fin n) (pol : Bool) (x : BitString n) :
    (bpLit i pol).eval x = (x i == pol) := by
  change (((BranchingProgram.Nodes.empty.node (.sink false)).node (.sink true)).node
    (.branch i fun b => if b == pol then Fin.last 1 else (Fin.last 0).castSucc)).eval x
    (Fin.last 2) = (x i == pol)
  rw [BranchingProgram.Nodes.eval_node_last_branch]
  cases h : x i == pol
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [BranchingProgram.Nodes.eval_node_castSucc, BranchingProgram.Nodes.eval_node_last_sink]
  · simp only [↓reduceIte]
    rw [BranchingProgram.Nodes.eval_node_last_sink]

/-- Every NNF Boolean formula `F` over `n` variables compiles into a deterministic branching
program of size at most `3 * 2 ^ F.depth`. -/
theorem exists_bp_of_isNNF :
    ∀ (F : Formula Boolean.signature n), F.IsNNF →
      ∃ bp : BranchingProgram (Fin n) Bool,
        (∀ x, bp.eval x = F.eval Boolean.interpretation x) ∧ bp.size ≤ 3 * 2 ^ F.depth := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro F _
    refine ⟨BranchingProgram.const (Fin 0) Bool (F.eval Boolean.interpretation Fin.elim0),
      fun x => ?_, ?_⟩
    · simp [Subsingleton.elim x Fin.elim0]
    · simp only [BranchingProgram.size_const]
      have : 1 ≤ 2 ^ F.depth := Nat.one_le_two_pow
      omega
  · let i₀ : Fin n := ⟨0, hn⟩
    intro F hF
    induction hF with
    | input i =>
      exact ⟨bpLit i true, fun x => (eval_bpLit i true x).trans (by simp), by simp [bpLit]⟩
    | not_input i =>
      refine ⟨bpLit i false, fun x => (eval_bpLit i false x).trans ?_, by simp [bpLit]⟩
      rw [Formula.eval_not, Formula.eval_input]
      cases x i <;> rfl
    | const b =>
      refine ⟨BranchingProgram.const (Fin n) Bool b, fun x => by simp, ?_⟩
      simp only [BranchingProgram.size_const, Formula.depth_const]
      omega
    | @and F₁ F₂ _ _ ih₁ ih₂ =>
      obtain ⟨P₁, hP₁, hsz₁⟩ := ih₁
      obtain ⟨P₂, hP₂, hsz₂⟩ := ih₂
      refine ⟨seqBP i₀ true P₁ P₂, fun x => ?_, ?_⟩
      · rw [eval_seqBP, hP₁ x, hP₂ x, Formula.eval_and]
        cases F₁.eval Boolean.interpretation x <;> rfl
      · rw [Formula.depth_and]
        exact size_seqBP_le i₀ true P₁ P₂ hsz₁ hsz₂
    | @or F₁ F₂ _ _ ih₁ ih₂ =>
      obtain ⟨P₁, hP₁, hsz₁⟩ := ih₁
      obtain ⟨P₂, hP₂, hsz₂⟩ := ih₂
      refine ⟨seqBP i₀ false P₁ P₂, fun x => ?_, ?_⟩
      · rw [eval_seqBP, hP₁ x, hP₂ x, Formula.eval_or]
        cases F₁.eval Boolean.interpretation x <;> rfl
      · rw [Formula.depth_or]
        exact size_seqBP_le i₀ false P₁ P₂ hsz₁ hsz₂

/-- Renaming input variables preserves negation normal form (`Formula.IsNNF`). -/
theorem isNNF_rename {n₁ n₂ : ℕ} (f : Fin n₁ → Fin n₂)
    (H : Formula Boolean.signature n₁) (hH : H.IsNNF) : (H.rename f).IsNNF := by
  induction hH with
  | input i => exact .input (f i)
  | not_input i =>
    have heq : ((Formula.input i).not).rename f = (Formula.input (f i)).not := by
      simp only [Formula.rename, Formula.not, Formula.gate_bind]
      congr 1
      funext j
      fin_cases j
      rfl
    rw [heq]
    exact .not_input (f i)
  | const b =>
    have heq : (Formula.const b : Formula Boolean.signature n₁).rename f = Formula.const b := by
      simp only [Formula.rename, Formula.const, Formula.gate_bind]
      congr 1
      funext j
      exact j.elim0
    rw [heq]
    exact .const b
  | @and G₁ G₂ _ _ ih₁ ih₂ =>
    have heq : (G₁.and G₂).rename f = (G₁.rename f).and (G₂.rename f) := by
      simp only [Formula.rename, Formula.and, Formula.gate_bind]
      congr 1
      funext j
      fin_cases j <;> rfl
    rw [heq]
    exact .and ih₁ ih₂
  | @or G₁ G₂ _ _ ih₁ ih₂ =>
    have heq : (G₁.or G₂).rename f = (G₁.rename f).or (G₂.rename f) := by
      simp only [Formula.rename, Formula.or, Formula.gate_bind]
      congr 1
      funext j
      fin_cases j <;> rfl
    rw [heq]
    exact .or ih₁ ih₂

/-- Arithmetic envelope bounding branching-program size from an `NC¹` depth bound
`d ≤ c * (log₂(2m) + 1) + 1`. -/
theorem three_mul_two_pow_log_le_pow {m c d : ℕ} (hm2 : 2 ≤ m)
    (hd : d ≤ c * (Nat.log 2 (2 * m) + 1) + 1) :
    3 * 2 ^ d + 1 ≤ m ^ (3 * c + 3) := by
  have h2log : 2 ^ (Nat.log 2 (2 * m) + 1) ≤ m ^ 3 := by
    have h1 : 2 ^ Nat.log 2 (2 * m) ≤ 2 * m := Nat.pow_log_le_self 2 (by omega)
    have hm2_sq : 4 ≤ m * m := Nat.mul_le_mul hm2 hm2
    calc 2 ^ (Nat.log 2 (2 * m) + 1) = 2 * 2 ^ Nat.log 2 (2 * m) := pow_succ' 2 _
      _ ≤ 4 * m := by omega
      _ ≤ (m * m) * m := Nat.mul_le_mul_right m hm2_sq
      _ = m ^ 3 := by ring
  calc 3 * 2 ^ d + 1
      ≤ 3 * 2 ^ (c * (Nat.log 2 (2 * m) + 1) + 1) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hd)) 1
    _ = 6 * (2 ^ (Nat.log 2 (2 * m) + 1)) ^ c + 1 := by
        rw [pow_succ, pow_mul']
        ring
    _ ≤ 6 * (m ^ 3) ^ c + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left h2log c)) 1
    _ = 6 * m ^ (3 * c) + 1 := by rw [← pow_mul]
    _ ≤ m ^ 3 * m ^ (3 * c) := by
        have hm3 : 8 ≤ m ^ 3 :=
          (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hm2 3)
        have hmc_pos : 1 ≤ m ^ (3 * c) := Nat.one_le_pow _ _ (by omega)
        have h6 : 6 * m ^ (3 * c) + 1 ≤ 7 * m ^ (3 * c) := by omega
        exact h6.trans (Nat.mul_le_mul_right _ (by omega))
    _ = m ^ (3 * c + 3) := by rw [← pow_add, add_comm]

end FormulaToBranchingProgram

end Cslib.Circuits.Boolean
