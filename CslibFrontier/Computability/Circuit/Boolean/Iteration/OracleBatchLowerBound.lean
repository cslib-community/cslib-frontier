/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Replication
public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
import CslibFrontier.Probability.Coding.PrefixFreeEntropy
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Black-box multi-instance permutation-inversion lower bound

This module formalizes an unconditional black-box lower bound for batched permutation inversion
`(π^[N! - 1](y₁), …, π^[N! - 1](yₖ)) = (π⁻¹(y₁), …, π⁻¹(yₖ))` in the non-uniform oracle model
(extending Yao's 1990 and De–Trevisan–Tulsiani's 2010 compression argument to `k`-instance batches),
together with its asymptotic advice–query tradeoff and matching zero-log-loss lower bound for
De Morgan circuits augmented with black-box `n`-to-`n` permutation oracle gates.

## Main definitions

* `Cslib.Circuits.Boolean.Iteration.QueryTree`: deterministic adaptive oracle decision trees making
  at most `q` queries to `π : Fin N → Fin N`, with `QueryTree.eval`, `QueryTree.queries`, and
  `QueryTree.weaken`.
* `Cslib.Circuits.Boolean.Iteration.OracleStep`, `Cslib.Circuits.Boolean.Iteration.OracleProgram`,
  and `Cslib.Circuits.Boolean.Iteration.PermOracleCircuit`: topologically ordered De Morgan Boolean
  circuits augmented with black-box `n`-to-`n` permutation oracle gates, with `gateCount`,
  `oracleCount`, `cost`, and `eval`.

## Main results

* `Cslib.Circuits.Boolean.Iteration.perm_iterate_factorial_sub_one`: iterating a permutation of
  `Fin N` `N! - 1` times equals its inverse.
* `Cslib.Circuits.Boolean.Iteration.oracle_batch_inversion_finite_lower_bound`: exact finite
  advice–query compression lower bound for `1 ≤ k < N` and `m = r * k ≤ N`.
* `Cslib.Circuits.Boolean.Iteration.oracle_batch_inversion_finite_lower_bound_single_batch`: exact
  finite lower bound for a single batch `m = k ≤ N` (including `k = N`, with zero Case-2 term).
* `Cslib.Circuits.Boolean.Iteration.oracle_batch_inversion_tradeoff`: asymptotic advice–query
  tradeoff `S + 1 ≥ (3ε / 16) n 2^n ∨ (1 ≤ Q ∧ (S + 1) Q ≥ (ε² / 8) k n 2^n)`.
* `Cslib.Circuits.Boolean.Iteration.permOracleCircuit_wires_ge_mul`: the `x ↦ !x` lower bound
  `k * n ≤ c.gateCount + c.oracleCount * n`.
* `Cslib.Circuits.Boolean.Iteration.permOracleCircuit_batch_inversion_lower_bound`: zero-log-loss
  lower bound `G ≥ (ε / 100) * min (2^n) (√(k * s * 2^n))` for non-uniform De Morgan circuits
  with black-box `n`-bit permutation oracle gates of cost `s ≥ n`.
-/

public section

namespace Cslib.Circuits.Boolean.Iteration

open scoped BigOperators

/-! ### Part 1: Deterministic oracle query trees and exact finite compression lower bound -/

/-- A deterministic adaptive oracle decision tree making at most `q` queries to an oracle
`π : Fin N → Fin N` and returning a value of type `α`. -/
inductive QueryTree (N : ℕ) (α : Type) : ℕ → Type where
  | ret {q : ℕ} (val : α) : QueryTree N α q
  | query {q : ℕ} (x : Fin N) (next : Fin N → QueryTree N α q) : QueryTree N α (q + 1)

/-- Evaluate a deterministic oracle decision tree against an oracle `π : Fin N → Fin N`. -/
@[expose] def QueryTree.eval {N : ℕ} {α : Type} :
    {q : ℕ} → QueryTree N α q → (Fin N → Fin N) → α
  | _, .ret val, _ => val
  | _, .query x next, π => (next (π x)).eval π

/-- The finite set of oracle inputs queried while evaluating `t` against `π`. -/
@[expose] def QueryTree.queries {N : ℕ} {α : Type} :
    {q : ℕ} → QueryTree N α q → (Fin N → Fin N) → Finset (Fin N)
  | _, .ret _, _ => ∅
  | _, .query x next, π => insert x ((next (π x)).queries π)

/-- A depth-`q` query tree makes at most `q` distinct oracle queries on every oracle. -/
theorem QueryTree.card_queries_le {N : ℕ} {α : Type} {q : ℕ}
    (t : QueryTree N α q) (π : Fin N → Fin N) :
    (t.queries π).card ≤ q := by
  induction t with
  | ret _ => simp only [QueryTree.queries, Finset.card_empty, Nat.zero_le]
  | query x next ih =>
      simp only [QueryTree.queries]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (ih (π x)) 1)

/-- Iterating a permutation `π` of `Fin N` `N! - 1` times yields its inverse `π.symm`. -/
theorem perm_iterate_factorial_sub_one {N : ℕ} (π : Equiv.Perm (Fin N)) :
    (π : Fin N → Fin N)^[N.factorial - 1] = π.symm := by
  funext x
  have h := congrFun (Function.injective_iff_iterate_factorial_card_eq_id.mp π.injective)
    (π.symm x)
  rw [Fintype.card_fin] at h
  rwa [← Nat.sub_add_cancel (Nat.factorial_pos N), Function.iterate_succ_apply,
    π.apply_symm_apply] at h

section CompressionCodec

/-- The `i`-th disjoint `k`-tuple extracted from an embedding `Y : Fin (r * k) ↪ Fin N`. -/
private def batchEmbed {N k r : ℕ} (Y : Fin (r * k) ↪ Fin N) (i : Fin r) : Fin k ↪ Fin N :=
  ⟨fun j => Y (finProdFinEquiv (i, j)), fun _ _ h =>
    congrArg Prod.snd (finProdFinEquiv.injective (Y.injective h))⟩

/-- Restriction of `π.symm` to elements outside `Set.range Y`. -/
private def extMap {N m : ℕ} (Y : Fin m ↪ Fin N) (π : Equiv.Perm (Fin N)) :
    {y : Fin N // y ∉ Set.range Y} ↪ Fin N :=
  ⟨fun y => π.symm y.val, fun _ _ h => Subtype.ext (π.symm.injective h)⟩

/-- Initial set of inputs whose images under `π` lie outside `Set.range Y`. -/
private noncomputable def initKnown {N m : ℕ} (Y : Fin m ↪ Fin N) (π : Equiv.Perm (Fin N)) :
    Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun x => π x ∉ Set.range Y

private theorem mem_initKnown_iff {N m : ℕ} (Y : Fin m ↪ Fin N) (π : Equiv.Perm (Fin N))
    (x : Fin N) :
    x ∈ initKnown Y π ↔ π x ∉ Set.range Y := by
  classical
  simp only [initKnown, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem extMap_eq_imp_initKnown {N m : ℕ} {Y : Fin m ↪ Fin N}
    {π₁ π₂ : Equiv.Perm (Fin N)} (h : extMap Y π₁ = extMap Y π₂) :
    initKnown Y π₁ = initKnown Y π₂ ∧ ∀ x ∈ initKnown Y π₁, π₁ x = π₂ x := by
  have hagree : ∀ x, π₁ x ∉ Set.range Y → π₁ x = π₂ x := by
    intro x hx
    have heq : π₁.symm (π₁ x) = π₂.symm (π₁ x) := congrArg (fun f => f ⟨π₁ x, hx⟩) h
    rw [π₁.symm_apply_apply] at heq
    exact (Equiv.symm_apply_eq π₂).mp heq.symm
  have hagree_symm : ∀ x, π₂ x ∉ Set.range Y → π₂ x = π₁ x := by
    intro x hx
    have heq : π₂.symm (π₂ x) = π₁.symm (π₂ x) := congrArg (fun f => f ⟨π₂ x, hx⟩) h.symm
    rw [π₂.symm_apply_apply] at heq
    exact (Equiv.symm_apply_eq π₁).mp heq.symm
  refine ⟨?_, fun x hx => hagree x ((mem_initKnown_iff Y π₁ x).mp hx)⟩
  ext x
  simp only [mem_initKnown_iff]
  exact ⟨fun hx => hagree x hx ▸ hx, fun hx => hagree_symm x hx ▸ hx⟩

private theorem card_extMap_mul_factorial {N m : ℕ} (hm : m ≤ N) (Y : Fin m ↪ Fin N) :
    Fintype.card ({y : Fin N // y ∉ Set.range Y} ↪ Fin N) * m.factorial = N.factorial := by
  classical
  rw [Fintype.card_embedding_eq, Fintype.card_fin]
  have hcard_range : Fintype.card (Set.range Y) = m :=
    (Fintype.card_congr (Equiv.ofInjective Y Y.injective)).symm.trans (Fintype.card_fin m)
  have hcard_compl : Fintype.card {y : Fin N // y ∉ Set.range Y} = N - m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hcard_range]
  rw [hcard_compl, Nat.descFactorial_eq_factorial_mul_choose]
  have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le N m)
  rw [Nat.sub_sub_self hm] at hchoose
  linarith [mul_comm (N - m).factorial (N.choose (N - m))]

private theorem length_encodeFintype_extMap_le {N m : ℕ} (hm : m ≤ N) (Y : Fin m ↪ Fin N)
    (π : Equiv.Perm (Fin N)) :
    ((Cslib.BitString.encodeFintype (extMap Y π)).length : ℝ) ≤
      Real.logb 2 (N.factorial : ℝ) - Real.logb 2 (m.factorial : ℝ) + 1 := by
  classical
  rw [Cslib.BitString.length_encodeFintype]
  have hprod := card_extMap_mul_factorial hm Y
  have hcard_pos : 1 ≤ Fintype.card ({y : Fin N // y ∉ Set.range Y} ↪ Fin N) := by
    by_contra h0
    have hzero : Fintype.card ({y : Fin N // y ∉ Set.range Y} ↪ Fin N) = 0 := by omega
    rw [hzero, zero_mul] at hprod
    exact (Nat.factorial_pos N).ne hprod
  have hlt := Cslib.BitString.clog_two_lt_logb_add_one hcard_pos
  have hprod_real :
      (Fintype.card ({y : Fin N // y ∉ Set.range Y} ↪ Fin N) : ℝ) * (m.factorial : ℝ) =
        (N.factorial : ℝ) := by
    exact_mod_cast hprod
  have hc_pos : (0 : ℝ) < (Fintype.card ({y : Fin N // y ∉ Set.range Y} ↪ Fin N) : ℝ) := by
    exact_mod_cast hcard_pos
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hlog :
      Real.logb 2 (Fintype.card ({y : Fin N // y ∉ Set.range Y} ↪ Fin N) : ℝ) +
        Real.logb 2 (m.factorial : ℝ) = Real.logb 2 (N.factorial : ℝ) := by
    rw [← Real.logb_mul hc_pos.ne' hm_pos.ne', hprod_real]
  linarith

/-- Adaptive hint stream emitted while simulating a single query tree on batch `i`. -/
private noncomputable def encodeTree {N k r : ℕ} {α : Type}
    (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N)) (i : Fin r) :
    {q : ℕ} → QueryTree N α q → Finset (Fin N) → List Bool × Finset (Fin N)
  | _, .ret _, K => ([], K)
  | _, .query x next, K => by
      classical
      exact if x ∈ K then
        encodeTree Y π i (next (π x)) K
      else
        let hint : List Bool :=
          if h₁ : ∃ j : Fin k, batchEmbed Y i j = π x then
            false :: Cslib.BitString.finIdxBits k (Classical.choose h₁)
          else if h₂ : ∃ p : Fin (r * k), Y p = π x then
            true :: Cslib.BitString.finIdxBits (r * k) (Classical.choose h₂)
          else
            []
        let res := encodeTree Y π i (next (π x)) (insert x K)
        (hint ++ res.1, res.2)

private theorem subset_encodeTree_snd {N k r : ℕ} {α : Type}
    (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N)) (i : Fin r)
    {q : ℕ} (t : QueryTree N α q) (K : Finset (Fin N)) :
    K ⊆ (encodeTree Y π i t K).2 := by
  induction t generalizing K with
  | ret _ => exact Finset.Subset.rfl
  | query x next ih =>
      by_cases hxK : x ∈ K
      · simp only [encodeTree, hxK, ↓reduceIte]
        exact ih (π x) K
      · simp only [encodeTree, hxK, ↓reduceIte]
        exact (Finset.subset_insert x K).trans (ih (π x) (insert x K))

private theorem encodeTree_prefix_spec {N k r : ℕ} {α : Type}
    (Y : Fin (r * k) ↪ Fin N) (π₁ π₂ : Equiv.Perm (Fin N)) (i : Fin r)
    {q : ℕ} (t : QueryTree N α q) (K : Finset (Fin N))
    (hK₁ : ∀ x ∉ K, π₁ x ∈ Set.range Y)
    (hK₂ : ∀ x ∉ K, π₂ x ∈ Set.range Y)
    (hAgree : ∀ x ∈ K, π₁ x = π₂ x)
    {tail₁ tail₂ : List Bool}
    (hpref : (encodeTree Y π₁ i t K).1 ++ tail₁ <+: (encodeTree Y π₂ i t K).1 ++ tail₂) :
    (encodeTree Y π₁ i t K).1 = (encodeTree Y π₂ i t K).1 ∧
      (encodeTree Y π₁ i t K).2 = (encodeTree Y π₂ i t K).2 ∧
      t.eval π₁ = t.eval π₂ ∧
      (∀ x ∈ (encodeTree Y π₁ i t K).2, π₁ x = π₂ x) ∧
      tail₁ <+: tail₂ := by
  induction t generalizing K with
  | ret val =>
      simp only [encodeTree, List.nil_append, QueryTree.eval] at hpref ⊢
      exact ⟨trivial, trivial, trivial, hAgree, hpref⟩
  | query x next ih =>
      by_cases hxK : x ∈ K
      · have hpx : π₁ x = π₂ x := hAgree x hxK
        simp only [encodeTree, hxK, ↓reduceIte, hpx, QueryTree.eval] at hpref ⊢
        exact ih (π₂ x) K hK₁ hK₂ hAgree hpref
      · simp only [encodeTree, hxK, ↓reduceIte, QueryTree.eval] at hpref ⊢
        have hY₁ : ∃ p : Fin (r * k), Y p = π₁ x := hK₁ x hxK
        have hY₂ : ∃ p : Fin (r * k), Y p = π₂ x := hK₂ x hxK
        set hint₁ : List Bool :=
          if h₁ : ∃ j : Fin k, batchEmbed Y i j = π₁ x then
            false :: Cslib.BitString.finIdxBits k (Classical.choose h₁)
          else if h₂ : ∃ p : Fin (r * k), Y p = π₁ x then
            true :: Cslib.BitString.finIdxBits (r * k) (Classical.choose h₂)
          else []
        set hint₂ : List Bool :=
          if h₁ : ∃ j : Fin k, batchEmbed Y i j = π₂ x then
            false :: Cslib.BitString.finIdxBits k (Classical.choose h₁)
          else if h₂ : ∃ p : Fin (r * k), Y p = π₂ x then
            true :: Cslib.BitString.finIdxBits (r * k) (Classical.choose h₂)
          else []
        rw [List.append_assoc, List.append_assoc] at hpref
        have hstep : hint₁ = hint₂ ∧ π₁ x = π₂ x ∧
            (encodeTree Y π₁ i (next (π₁ x)) (insert x K)).1 ++ tail₁ <+:
              (encodeTree Y π₂ i (next (π₂ x)) (insert x K)).1 ++ tail₂ := by
          by_cases h₁ : ∃ j : Fin k, batchEmbed Y i j = π₁ x
          · by_cases h₂ : ∃ j : Fin k, batchEmbed Y i j = π₂ x
            · have hh₁ : hint₁ = false :: Cslib.BitString.finIdxBits k (Classical.choose h₁) := by
                simp only [hint₁, h₁, ↓reduceDIte]
              have hh₂ : hint₂ = false :: Cslib.BitString.finIdxBits k (Classical.choose h₂) := by
                simp only [hint₂, h₂, ↓reduceDIte]
              have hlen : hint₁.length = hint₂.length := by
                simp only [hh₁, hh₂, List.length_cons, Cslib.BitString.length_finIdxBits]
              obtain ⟨heq, htail⟩ := Cslib.BitString.prefix_append_of_length_eq hlen hpref
              have hj : Classical.choose h₁ = Classical.choose h₂ := by
                rw [hh₁, hh₂] at heq
                exact Cslib.BitString.finIdxBits_injective k (List.cons.inj heq).2
              have hpx : π₁ x = π₂ x := by
                rw [← Classical.choose_spec h₁, hj, Classical.choose_spec h₂]
              exact ⟨heq, hpx, htail⟩
            · have hh₁ : hint₁ = false :: Cslib.BitString.finIdxBits k (Classical.choose h₁) := by
                simp only [hint₁, h₁, ↓reduceDIte]
              have hh₂ :
                  hint₂ = true :: Cslib.BitString.finIdxBits (r * k) (Classical.choose hY₂) := by
                simp only [hint₂, h₂, hY₂, ↓reduceDIte]
              rw [hh₁, hh₂, List.cons_append, List.cons_append] at hpref
              rcases hpref with ⟨w, hw⟩
              rw [List.cons_append] at hw
              exact False.elim (Bool.false_ne_true (List.cons.inj hw).1)
          · by_cases h₂ : ∃ j : Fin k, batchEmbed Y i j = π₂ x
            · have hh₁ :
                  hint₁ = true :: Cslib.BitString.finIdxBits (r * k) (Classical.choose hY₁) := by
                simp only [hint₁, h₁, hY₁, ↓reduceDIte]
              have hh₂ : hint₂ = false :: Cslib.BitString.finIdxBits k (Classical.choose h₂) := by
                simp only [hint₂, h₂, ↓reduceDIte]
              rw [hh₁, hh₂, List.cons_append, List.cons_append] at hpref
              rcases hpref with ⟨w, hw⟩
              rw [List.cons_append] at hw
              exact False.elim (Bool.false_ne_true (List.cons.inj hw).1.symm)
            · have hh₁ :
                  hint₁ = true :: Cslib.BitString.finIdxBits (r * k) (Classical.choose hY₁) := by
                simp only [hint₁, h₁, hY₁, ↓reduceDIte]
              have hh₂ :
                  hint₂ = true :: Cslib.BitString.finIdxBits (r * k) (Classical.choose hY₂) := by
                simp only [hint₂, h₂, hY₂, ↓reduceDIte]
              have hlen : hint₁.length = hint₂.length := by
                simp only [hh₁, hh₂, List.length_cons, Cslib.BitString.length_finIdxBits]
              obtain ⟨heq, htail⟩ := Cslib.BitString.prefix_append_of_length_eq hlen hpref
              have hp : Classical.choose hY₁ = Classical.choose hY₂ := by
                rw [hh₁, hh₂] at heq
                exact Cslib.BitString.finIdxBits_injective (r * k) (List.cons.inj heq).2
              have hpx : π₁ x = π₂ x := by
                rw [← Classical.choose_spec hY₁, hp, Classical.choose_spec hY₂]
              exact ⟨heq, hpx, htail⟩
        obtain ⟨hh, hpx, htail⟩ := hstep
        have hK₁' : ∀ z ∉ insert x K, π₁ z ∈ Set.range Y := fun z hz =>
          hK₁ z (fun h => hz (Finset.mem_insert_of_mem h))
        have hK₂' : ∀ z ∉ insert x K, π₂ z ∈ Set.range Y := fun z hz =>
          hK₂ z (fun h => hz (Finset.mem_insert_of_mem h))
        have hAgree' : ∀ z ∈ insert x K, π₁ z = π₂ z := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzK
          · exact hpx
          · exact hAgree z hzK
        rw [hpx] at htail ⊢
        obtain ⟨hw, hKeq, heval, hAout, htout⟩ :=
          ih (π₂ x) (insert x K) hK₁' hK₂' hAgree' htail
        exact ⟨by rw [hh, hw], hKeq, heval, hAout, htout⟩

/-- Case-1 preimages for batch `i`: `{x | π x ∈ Set.range (batchEmbed Y i)}`. -/
private noncomputable def batchPreimage {N k r : ℕ}
    (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N)) (i : Fin r) : Finset (Fin N) :=
  Finset.univ.image fun j : Fin k => π.symm (batchEmbed Y i j)

/-- Case-2 preimages for batch `i`: `{x | π x ∈ Set.range Y ∧ π x ∉ Set.range (batchEmbed Y i)}`. -/
private noncomputable def otherPreimage {N k r : ℕ}
    (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N)) (i : Fin r) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun x => π x ∈ Set.range Y ∧ π x ∉ Set.range (batchEmbed Y i)

private theorem card_batchPreimage {N k r : ℕ}
    (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N)) (i : Fin r) :
    (batchPreimage Y π i).card = k := by
  rw [batchPreimage,
    Finset.card_image_of_injective _ (fun _ _ h => (batchEmbed Y i).injective (π.symm.injective h)),
    Finset.card_fin]

private theorem mem_batchPreimage_iff {N k r : ℕ}
    (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N)) (i : Fin r) (x : Fin N) :
    x ∈ batchPreimage Y π i ↔ ∃ j : Fin k, batchEmbed Y i j = π x := by
  simp only [batchPreimage, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, (π.apply_symm_apply _).symm⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, by rw [hj, π.symm_apply_apply]⟩

private theorem mem_otherPreimage_iff {N k r : ℕ}
    (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N)) (i : Fin r) (x : Fin N) :
    x ∈ otherPreimage Y π i ↔ π x ∈ Set.range Y ∧ π x ∉ Set.range (batchEmbed Y i) := by
  classical
  simp only [otherPreimage, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem encodeTree_length_le {N k r : ℕ} {α : Type}
    (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N)) (i : Fin r)
    {q : ℕ} (t : QueryTree N α q) (K : Finset (Fin N)) :
    (encodeTree Y π i t K).1.length ≤
      (batchPreimage Y π i \ K).card * (1 + Nat.clog 2 k) +
      ((t.queries π ∩ otherPreimage Y π i) \ K).card * (1 + Nat.clog 2 (r * k)) := by
  induction t generalizing K with
  | ret _ =>
      simp only [encodeTree, List.length_nil, Nat.zero_le]
  | query x next ih =>
      classical
      have hsub_other (S : Finset (Fin N)) (hKS : K ⊆ S) :
          ((next (π x)).queries π ∩ otherPreimage Y π i) \ S ⊆
            ((QueryTree.query x next).queries π ∩ otherPreimage Y π i) \ K := by
        intro z hz
        simp only [Finset.mem_sdiff, Finset.mem_inter, QueryTree.queries, Finset.mem_insert] at hz ⊢
        exact ⟨⟨Or.inr hz.1.1, hz.1.2⟩, fun h => hz.2 (hKS h)⟩
      by_cases hxK : x ∈ K
      · simp only [encodeTree, hxK, ↓reduceIte]
        exact (ih (π x) K).trans (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (Finset.card_le_card (hsub_other K Finset.Subset.rfl))) _)
      · simp only [encodeTree, hxK, ↓reduceIte, List.length_append]
        have hih := ih (π x) (insert x K)
        have hsubA : batchPreimage Y π i \ insert x K ⊆ batchPreimage Y π i \ K :=
          Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert x K)
        by_cases h₁ : ∃ j : Fin k, batchEmbed Y i j = π x
        · simp only [h₁, ↓reduceDIte, List.length_cons, Cslib.BitString.length_finIdxBits]
          have hxA : x ∈ batchPreimage Y π i \ K :=
            Finset.mem_sdiff.mpr ⟨(mem_batchPreimage_iff Y π i x).mpr h₁, hxK⟩
          have hcardA : (batchPreimage Y π i \ insert x K).card + 1 =
              (batchPreimage Y π i \ K).card := by
            have heq : batchPreimage Y π i \ insert x K = (batchPreimage Y π i \ K).erase x := by
              ext z
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
              tauto
            rw [heq, Finset.card_erase_add_one hxA]
          have hcardB : (((next (π x)).queries π ∩ otherPreimage Y π i) \ insert x K).card ≤
              (((QueryTree.query x next).queries π ∩ otherPreimage Y π i) \ K).card :=
            Finset.card_le_card (hsub_other (insert x K) (Finset.subset_insert x K))
          calc (Nat.clog 2 k + 1) + (encodeTree Y π i (next (π x)) (insert x K)).1.length
              ≤ (1 + Nat.clog 2 k) +
                  ((batchPreimage Y π i \ insert x K).card * (1 + Nat.clog 2 k) +
                    (((next (π x)).queries π ∩ otherPreimage Y π i) \ insert x K).card *
                      (1 + Nat.clog 2 (r * k))) := by omega
            _ = ((batchPreimage Y π i \ insert x K).card + 1) * (1 + Nat.clog 2 k) +
                  (((next (π x)).queries π ∩ otherPreimage Y π i) \ insert x K).card *
                    (1 + Nat.clog 2 (r * k)) := by ring
            _ ≤ (batchPreimage Y π i \ K).card * (1 + Nat.clog 2 k) +
                  (((QueryTree.query x next).queries π ∩ otherPreimage Y π i) \ K).card *
                    (1 + Nat.clog 2 (r * k)) := by
                  rw [hcardA]
                  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hcardB) _
        · by_cases h₂ : ∃ p : Fin (r * k), Y p = π x
          · simp only [h₁, h₂, ↓reduceDIte, List.length_cons, Cslib.BitString.length_finIdxBits]
            have hxB : x ∈ ((QueryTree.query x next).queries π ∩ otherPreimage Y π i) \ K := by
              simp only [Finset.mem_sdiff, Finset.mem_inter, QueryTree.queries, Finset.mem_insert,
                true_or, mem_otherPreimage_iff, true_and]
              exact ⟨⟨h₂, h₁⟩, hxK⟩
            have hsubB : ((next (π x)).queries π ∩ otherPreimage Y π i) \ insert x K ⊆
                (((QueryTree.query x next).queries π ∩ otherPreimage Y π i) \ K).erase x := by
              intro z hz
              simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hz
              exact Finset.mem_erase.mpr ⟨hz.2.1, hsub_other (insert x K) (Finset.subset_insert x K)
                (Finset.mem_sdiff.mpr ⟨hz.1, by simp only [Finset.mem_insert, not_or]; exact hz.2⟩)⟩
            have hcardB : (((next (π x)).queries π ∩ otherPreimage Y π i) \ insert x K).card + 1 ≤
                (((QueryTree.query x next).queries π ∩ otherPreimage Y π i) \ K).card := by
              calc (((next (π x)).queries π ∩ otherPreimage Y π i) \ insert x K).card + 1
                  ≤ ((((QueryTree.query x next).queries π ∩ otherPreimage Y π i) \ K).erase
                      x).card + 1 :=
                    Nat.add_le_add_right (Finset.card_le_card hsubB) 1
                _ = (((QueryTree.query x next).queries π ∩ otherPreimage Y π i) \ K).card :=
                    Finset.card_erase_add_one hxB
            have hcardA := Finset.card_le_card hsubA
            calc (Nat.clog 2 (r * k) + 1) + (encodeTree Y π i (next (π x)) (insert x K)).1.length
                ≤ (1 + Nat.clog 2 (r * k)) +
                    ((batchPreimage Y π i \ insert x K).card * (1 + Nat.clog 2 k) +
                      (((next (π x)).queries π ∩ otherPreimage Y π i) \ insert x K).card *
                        (1 + Nat.clog 2 (r * k))) := by omega
              _ = (batchPreimage Y π i \ insert x K).card * (1 + Nat.clog 2 k) +
                    ((((next (π x)).queries π ∩ otherPreimage Y π i) \ insert x K).card + 1) *
                      (1 + Nat.clog 2 (r * k)) := by ring
              _ ≤ (batchPreimage Y π i \ K).card * (1 + Nat.clog 2 k) +
                    (((QueryTree.query x next).queries π ∩ otherPreimage Y π i) \ K).card *
                      (1 + Nat.clog 2 (r * k)) :=
                    Nat.add_le_add (Nat.mul_le_mul_right _ hcardA) (Nat.mul_le_mul_right _ hcardB)
          · simp only [h₁, h₂, ↓reduceDIte, List.length_nil, zero_add]
            exact hih.trans (Nat.add_le_add
              (Nat.mul_le_mul_right _ (Finset.card_le_card hsubA))
              (Nat.mul_le_mul_right _ (Finset.card_le_card
                (hsub_other (insert x K) (Finset.subset_insert x K)))))

/-- Sequentially simulate batches `0, …, t - 1`, emitting adaptive hints and updating `K`. -/
private noncomputable def encodeBatches {N k r S Q : ℕ}
    (advice : Equiv.Perm (Fin N) → BitString S)
    (alg : BitString S → (Fin k ↪ Fin N) → QueryTree N (Fin k → Fin N) Q)
    (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N)) :
    (t : ℕ) → t ≤ r → Finset (Fin N) → List Bool × Finset (Fin N)
  | 0, _, K => ([], K)
  | t + 1, ht, K =>
      let prev := encodeBatches advice alg Y π t (Nat.le_of_succ_le ht) K
      let i : Fin r := ⟨t, ht⟩
      let tree := alg (advice π) (batchEmbed Y i)
      let cur := encodeTree Y π i tree prev.2
      (prev.1 ++ cur.1, cur.2 ∪ Finset.univ.image (fun j : Fin k => tree.eval π j))

private theorem subset_encodeBatches_snd {N k r S Q : ℕ}
    (advice : Equiv.Perm (Fin N) → BitString S)
    (alg : BitString S → (Fin k ↪ Fin N) → QueryTree N (Fin k → Fin N) Q)
    (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N))
    (t : ℕ) (ht : t ≤ r) (K : Finset (Fin N)) :
    K ⊆ (encodeBatches advice alg Y π t ht K).2 := by
  induction t with
  | zero => exact Finset.Subset.rfl
  | succ t ih =>
      simp only [encodeBatches]
      exact (ih (Nat.le_of_succ_le ht)).trans
        ((subset_encodeTree_snd Y π ⟨t, ht⟩ _ _).trans Finset.subset_union_left)

private theorem mem_encodeBatches_snd_of_lt {N k r S Q : ℕ}
    (advice : Equiv.Perm (Fin N) → BitString S)
    (alg : BitString S → (Fin k ↪ Fin N) → QueryTree N (Fin k → Fin N) Q)
    (halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j))
    (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N))
    (t : ℕ) (ht : t ≤ r) (K : Finset (Fin N))
    (i : Fin r) (hi : i.val < t) (j : Fin k) :
    π.symm (batchEmbed Y i j) ∈ (encodeBatches advice alg Y π t ht K).2 := by
  induction t with
  | zero => omega
  | succ t ih =>
      simp only [encodeBatches]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact (subset_encodeTree_snd Y π ⟨t, ht⟩ _ _ |>.trans Finset.subset_union_left)
          (ih (Nat.le_of_succ_le ht) hlt)
      · have hi' : i = ⟨t, ht⟩ := Fin.ext heq
        subst hi'
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩)
        exact halg π (batchEmbed Y ⟨t, ht⟩) j

private theorem encodeBatches_prefix_spec {N k r S Q : ℕ}
    (advice : Equiv.Perm (Fin N) → BitString S)
    (alg : BitString S → (Fin k ↪ Fin N) → QueryTree N (Fin k → Fin N) Q)
    (halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j))
    (Y : Fin (r * k) ↪ Fin N) (π₁ π₂ : Equiv.Perm (Fin N))
    (hadv : advice π₁ = advice π₂)
    (t : ℕ) (ht : t ≤ r) (K : Finset (Fin N))
    (hK₁ : ∀ x ∉ K, π₁ x ∈ Set.range Y)
    (hK₂ : ∀ x ∉ K, π₂ x ∈ Set.range Y)
    (hAgree : ∀ x ∈ K, π₁ x = π₂ x)
    {tail₁ tail₂ : List Bool}
    (hpref : (encodeBatches advice alg Y π₁ t ht K).1 ++ tail₁ <+:
      (encodeBatches advice alg Y π₂ t ht K).1 ++ tail₂) :
    (encodeBatches advice alg Y π₁ t ht K).1 = (encodeBatches advice alg Y π₂ t ht K).1 ∧
      (encodeBatches advice alg Y π₁ t ht K).2 = (encodeBatches advice alg Y π₂ t ht K).2 ∧
      (∀ x ∈ (encodeBatches advice alg Y π₁ t ht K).2, π₁ x = π₂ x) ∧
      tail₁ <+: tail₂ := by
  induction t generalizing tail₁ tail₂ with
  | zero =>
      simp only [encodeBatches, List.nil_append] at hpref ⊢
      exact ⟨trivial, trivial, hAgree, hpref⟩
  | succ t ih =>
      simp only [encodeBatches] at hpref ⊢
      rw [List.append_assoc, List.append_assoc] at hpref
      obtain ⟨hw₁, hK₁eq, hA₁, htail₁⟩ := ih (Nat.le_of_succ_le ht) hpref
      set K₁ := (encodeBatches advice alg Y π₁ t (Nat.le_of_succ_le ht) K).2
      have hK_sub : K ⊆ K₁ := subset_encodeBatches_snd advice alg Y π₁ t (Nat.le_of_succ_le ht) K
      rw [← hK₁eq, ← hadv] at htail₁ ⊢
      set i : Fin r := ⟨t, ht⟩
      set tree := alg (advice π₁) (batchEmbed Y i)
      obtain ⟨hw₂, hK₂eq, heval, hA₂, htail₂⟩ := encodeTree_prefix_spec Y π₁ π₂ i tree K₁
        (fun x hx => hK₁ x (fun h => hx (hK_sub h)))
        (fun x hx => hK₂ x (fun h => hx (hK_sub h)))
        hA₁ htail₁
      refine ⟨by rw [hw₁, hw₂], by rw [hK₂eq, heval], ?_, htail₂⟩
      intro x hx
      rcases Finset.mem_union.mp hx with hxK₂ | hxImg
      · exact hA₂ x hxK₂
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxImg
        have h1 : π₁ (tree.eval π₁ j) = batchEmbed Y i j := by
          rw [halg π₁ (batchEmbed Y i) j, π₁.apply_symm_apply]
        have h2 : π₂ (tree.eval π₁ j) = batchEmbed Y i j := by
          rw [heval, show tree = alg (advice π₂) (batchEmbed Y i) by simp only [tree, hadv],
            halg π₂ (batchEmbed Y i) j, π₂.apply_symm_apply]
        rw [h1, h2]

private theorem encodeBatches_length_le {N k r S Q : ℕ}
    (advice : Equiv.Perm (Fin N) → BitString S)
    (alg : BitString S → (Fin k ↪ Fin N) → QueryTree N (Fin k → Fin N) Q)
    (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N))
    (t : ℕ) (ht : t ≤ r) (K : Finset (Fin N)) :
    (encodeBatches advice alg Y π t ht K).1.length ≤
      (t * k) * (1 + Nat.clog 2 k) +
      (∑ j : Fin t,
        ((alg (advice π) (batchEmbed Y ⟨j.val, lt_of_lt_of_le j.isLt ht⟩)).queries π ∩
          otherPreimage Y π ⟨j.val, lt_of_lt_of_le j.isLt ht⟩).card) *
        (1 + Nat.clog 2 (r * k)) := by
  induction t with
  | zero =>
      simp only [encodeBatches, List.length_nil, Nat.zero_le]
  | succ t ih =>
      simp only [encodeBatches, List.length_append]
      have hprev := ih (Nat.le_of_succ_le ht)
      set i : Fin r := ⟨t, ht⟩
      set tree := alg (advice π) (batchEmbed Y i)
      have hcur := encodeTree_length_le Y π i tree
        (encodeBatches advice alg Y π t (Nat.le_of_succ_le ht) K).2
      have hA : (batchPreimage Y π i \
          (encodeBatches advice alg Y π t (Nat.le_of_succ_le ht) K).2).card ≤ k :=
        (Finset.card_le_card Finset.sdiff_subset).trans_eq (card_batchPreimage Y π i)
      have hB : ((tree.queries π ∩ otherPreimage Y π i) \
          (encodeBatches advice alg Y π t (Nat.le_of_succ_le ht) K).2).card ≤
          (tree.queries π ∩ otherPreimage Y π i).card :=
        Finset.card_le_card Finset.sdiff_subset
      have hcur' : (encodeTree Y π i tree
          (encodeBatches advice alg Y π t (Nat.le_of_succ_le ht) K).2).1.length ≤
          k * (1 + Nat.clog 2 k) +
          (tree.queries π ∩ otherPreimage Y π i).card * (1 + Nat.clog 2 (r * k)) :=
        hcur.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hB))
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      calc (encodeBatches advice alg Y π t (Nat.le_of_succ_le ht) K).1.length +
            (encodeTree Y π i tree
              (encodeBatches advice alg Y π t (Nat.le_of_succ_le ht) K).2).1.length
          ≤ ((t * k) * (1 + Nat.clog 2 k) +
              (∑ x : Fin t, ((alg (advice π) (batchEmbed Y ⟨x.val, _⟩)).queries π ∩
                otherPreimage Y π ⟨x.val, _⟩).card) * (1 + Nat.clog 2 (r * k))) +
            (k * (1 + Nat.clog 2 k) +
              (tree.queries π ∩ otherPreimage Y π i).card * (1 + Nat.clog 2 (r * k))) :=
            Nat.add_le_add hprev hcur'
        _ = ((t + 1) * k) * (1 + Nat.clog 2 k) +
              ((∑ x : Fin t, ((alg (advice π) (batchEmbed Y ⟨x.val, _⟩)).queries π ∩
                otherPreimage Y π ⟨x.val, _⟩).card) +
                (tree.queries π ∩ otherPreimage Y π i).card) * (1 + Nat.clog 2 (r * k)) := by
            ring

/-- Full self-delimiting codeword for `π` relative to a shared sequence of `r` disjoint `k`-batches
`Y : Fin (r * k) ↪ Fin N`. -/
private noncomputable def encodePerm {N k r S Q : ℕ}
    (advice : Equiv.Perm (Fin N) → BitString S)
    (alg : BitString S → (Fin k ↪ Fin N) → QueryTree N (Fin k → Fin N) Q)
    (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N)) : List Bool :=
  List.ofFn (advice π) ++
    Cslib.BitString.encodeFintype (extMap Y π) ++
    (encodeBatches advice alg Y π r le_rfl (initKnown Y π)).1

private theorem encodePerm_eq_of_prefix {N k r S Q : ℕ}
    (advice : Equiv.Perm (Fin N) → BitString S)
    (alg : BitString S → (Fin k ↪ Fin N) → QueryTree N (Fin k → Fin N) Q)
    (halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j))
    (Y : Fin (r * k) ↪ Fin N) {π₁ π₂ : Equiv.Perm (Fin N)}
    (hpref : encodePerm advice alg Y π₁ <+: encodePerm advice alg Y π₂) :
    π₁ = π₂ := by
  simp only [encodePerm, List.append_assoc] at hpref
  have hlen1 : (List.ofFn (advice π₁)).length = (List.ofFn (advice π₂)).length := by
    simp only [List.length_ofFn]
  obtain ⟨hadv_list, hpref2⟩ := Cslib.BitString.prefix_append_of_length_eq hlen1 hpref
  have hadv : advice π₁ = advice π₂ := List.ofFn_injective hadv_list
  have hlen2 : (Cslib.BitString.encodeFintype (extMap Y π₁)).length =
      (Cslib.BitString.encodeFintype (extMap Y π₂)).length := by
    simp only [Cslib.BitString.length_encodeFintype]
  obtain ⟨hext_bits, hpref3⟩ := Cslib.BitString.prefix_append_of_length_eq hlen2 hpref2
  have hext : extMap Y π₁ = extMap Y π₂ := Cslib.BitString.encodeFintype_injective hext_bits
  obtain ⟨hKeq, hAgree0⟩ := extMap_eq_imp_initKnown hext
  rw [← hKeq] at hpref3
  have hpref3' : (encodeBatches advice alg Y π₁ r le_rfl (initKnown Y π₁)).1 ++ [] <+:
      (encodeBatches advice alg Y π₂ r le_rfl (initKnown Y π₁)).1 ++ [] := by
    simpa only [List.append_nil] using hpref3
  have hK₁ : ∀ x ∉ initKnown Y π₁, π₁ x ∈ Set.range Y := by
    intro x hx
    rw [mem_initKnown_iff, not_not] at hx
    exact hx
  have hK₂ : ∀ x ∉ initKnown Y π₁, π₂ x ∈ Set.range Y := by
    intro x hx
    rw [hKeq, mem_initKnown_iff, not_not] at hx
    exact hx
  obtain ⟨_, _, hAgreeEnd, _⟩ :=
    encodeBatches_prefix_spec advice alg halg Y π₁ π₂ hadv r le_rfl (initKnown Y π₁)
      hK₁ hK₂ hAgree0 hpref3'
  refine Equiv.ext fun x => ?_
  by_cases hx : π₁ x ∈ Set.range Y
  · obtain ⟨p, hp⟩ := hx
    set ij := finProdFinEquiv.symm p
    have hbatch : batchEmbed Y ij.1 ij.2 = π₁ x := by
      change Y (finProdFinEquiv (ij.1, ij.2)) = π₁ x
      rwa [Prod.mk.eta, Equiv.apply_symm_apply]
    have hx_mem : x ∈ (encodeBatches advice alg Y π₁ r le_rfl (initKnown Y π₁)).2 := by
      have hm := mem_encodeBatches_snd_of_lt advice alg halg Y π₁ r le_rfl (initKnown Y π₁)
        ij.1 ij.1.isLt ij.2
      rwa [hbatch, π₁.symm_apply_apply] at hm
    exact hAgreeEnd x hx_mem
  · exact hAgreeEnd x (subset_encodeBatches_snd advice alg Y π₁ r le_rfl (initKnown Y π₁)
      ((mem_initKnown_iff Y π₁ x).mpr hx))

/-- Double-counting lemma: for any finite types `α, β` and any fixed element `v₀ : β`, the number
of embeddings `g : α ↪ β` hitting `v₀` satisfies `#{g | v₀ ∈ range g} * |β| = |α| * |α ↪ β|`. -/
private theorem card_embedding_mem_range_mul {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (v₀ : β) :
    (Finset.univ.filter fun g : α ↪ β => v₀ ∈ Set.range g).card * Fintype.card β =
      Fintype.card α * Fintype.card (α ↪ β) := by
  classical
  have hconst : ∀ v : β,
      (Finset.univ.filter fun g : α ↪ β => v₀ ∈ Set.range g).card =
        (Finset.univ.filter fun g : α ↪ β => v ∈ Set.range g).card := by
    intro v
    refine Finset.card_bij (fun g _ => g.trans (Equiv.swap v₀ v).toEmbedding) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      obtain ⟨a, ha⟩ := hg
      exact ⟨a, by simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, ha,
        Equiv.swap_apply_left]⟩
    · intro g₁ _ g₂ _ heq
      ext a
      have := congrArg (fun f : α ↪ β => f a) heq
      simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply] at this
      exact (Equiv.swap v₀ v).injective this
    · intro g hg
      refine ⟨g.trans (Equiv.swap v₀ v).toEmbedding, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        obtain ⟨a, ha⟩ := hg
        exact ⟨a, by simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, ha,
          Equiv.swap_apply_right]⟩
      · ext a
        simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.swap_apply_self]
  calc (Finset.univ.filter fun g : α ↪ β => v₀ ∈ Set.range g).card * Fintype.card β
      = ∑ v : β, (Finset.univ.filter fun g : α ↪ β => v ∈ Set.range g).card := by
        rw [← Finset.card_univ, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun v _ => hconst v
    _ = ∑ v : β, ∑ g : α ↪ β, if v ∈ Set.range g then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.card_filter]
    _ = ∑ g : α ↪ β, ∑ v : β, if v ∈ Set.range g then 1 else 0 := Finset.sum_comm
    _ = ∑ g : α ↪ β, Fintype.card α := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Finset.card_filter]
        have hfilt : Finset.univ.filter (fun v : β => v ∈ Set.range g) = Finset.univ.image g := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range, Finset.mem_image]
        rw [hfilt, Finset.card_image_of_injective _ g.injective, Finset.card_univ]
    _ = Fintype.card α * Fintype.card (α ↪ β) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Splitting `Y : Fin (r * k) ↪ Fin N` into its `i`-th batch `B : Fin k ↪ Fin N` and the
remaining `r * k - k` entries mapped into `{y : Fin N // y ∉ Set.range B}`. -/
private noncomputable def embeddingSplitEquiv {N k r : ℕ} (i : Fin r) :
    (Fin (r * k) ↪ Fin N) ≃
      Σ B : Fin k ↪ Fin N,
        ({p : Fin (r * k) // (finProdFinEquiv.symm p).1 ≠ i} ↪ {y : Fin N // y ∉ Set.range B}) := by
  classical
  let toF : (Fin (r * k) ↪ Fin N) →
      Σ B : Fin k ↪ Fin N,
        ({p : Fin (r * k) // (finProdFinEquiv.symm p).1 ≠ i} ↪ {y : Fin N // y ∉ Set.range B}) :=
    fun Y =>
      ⟨batchEmbed Y i,
        ⟨fun p => ⟨Y p.val, by
          rintro ⟨j, hj⟩
          have hp : p.val = finProdFinEquiv (i, j) := Y.injective hj.symm
          exact p.property (by rw [hp, Equiv.symm_apply_apply])⟩,
        fun p₁ p₂ h => Subtype.ext (Y.injective (congrArg Subtype.val h))⟩⟩
  let invF : (Σ B : Fin k ↪ Fin N,
        ({p : Fin (r * k) // (finProdFinEquiv.symm p).1 ≠ i} ↪ {y : Fin N // y ∉ Set.range B})) →
      (Fin (r * k) ↪ Fin N) :=
    fun ⟨B, g⟩ =>
      ⟨fun p =>
        if h : (finProdFinEquiv.symm p).1 = i then
          B (finProdFinEquiv.symm p).2
        else
          (g ⟨p, h⟩).val,
      fun p₁ p₂ heq => by
        dsimp only at heq
        split_ifs at heq with h₁ h₂ h₂
        · have hj : (finProdFinEquiv.symm p₁).2 = (finProdFinEquiv.symm p₂).2 := B.injective heq
          exact finProdFinEquiv.symm.injective (Prod.ext (h₁.trans h₂.symm) hj)
        · exact False.elim ((g ⟨p₂, h₂⟩).property ⟨_, heq⟩)
        · exact False.elim ((g ⟨p₁, h₁⟩).property ⟨_, heq.symm⟩)
        · exact congrArg Subtype.val (g.injective (Subtype.ext heq))⟩
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun Y => by
        refine Function.Embedding.ext fun p => ?_
        change (if h : (finProdFinEquiv.symm p).1 = i then
            batchEmbed Y i (finProdFinEquiv.symm p).2
          else Y p) = Y p
        split_ifs with h
        · change Y (finProdFinEquiv (i, (finProdFinEquiv.symm p).2)) = Y p
          rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]
        · rfl
      right_inv := fun ⟨B, g⟩ => by
        have hB : batchEmbed (invF ⟨B, g⟩) i = B := by
          refine Function.Embedding.ext fun j => ?_
          change (if h : (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 = i then
              B (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2
            else _) = B j
          simp only [Equiv.symm_apply_apply, ↓reduceDIte]
        refine Sigma.ext hB ?_
        have hheq : ∀ {B₁ B₂ : Fin k ↪ Fin N} (_ : B₁ = B₂)
            (f₁ : {p : Fin (r * k) // (finProdFinEquiv.symm p).1 ≠ i} ↪
              {y : Fin N // y ∉ Set.range B₁})
            (f₂ : {p : Fin (r * k) // (finProdFinEquiv.symm p).1 ≠ i} ↪
              {y : Fin N // y ∉ Set.range B₂}),
            (∀ p, (f₁ p).val = (f₂ p).val) → HEq f₁ f₂ := by
          rintro B₁ _ rfl f₁ f₂ hval
          exact heq_of_eq (Function.Embedding.ext fun p => Subtype.ext (hval p))
        refine hheq hB _ g fun p => ?_
        change (if h : (finProdFinEquiv.symm p.val).1 = i then
            B (finProdFinEquiv.symm p.val).2
          else (g ⟨p.val, h⟩).val) = (g p).val
        simp only [p.property, ↓reduceDIte] }

private theorem card_otherIdx {k r : ℕ} (i : Fin r) :
    Fintype.card {p : Fin (r * k) // (finProdFinEquiv.symm p).1 ≠ i} = r * k - k := by
  classical
  let e : {p : Fin (r * k) // (finProdFinEquiv.symm p).1 = i} ≃ Fin k :=
    { toFun := fun p => (finProdFinEquiv.symm p.val).2
      invFun := fun j => ⟨finProdFinEquiv (i, j), by simp only [Equiv.symm_apply_apply]⟩
      left_inv := fun ⟨p, hp⟩ => by
        refine Subtype.ext ?_
        change finProdFinEquiv (i, (finProdFinEquiv.symm p).2) = p
        rw [← hp, Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun j => by
        change (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = j
        simp only [Equiv.symm_apply_apply] }
  have h1 : Fintype.card {p : Fin (r * k) // (finProdFinEquiv.symm p).1 = i} = k :=
    (Fintype.card_congr e).trans (Fintype.card_fin k)
  rw [Fintype.card_subtype_compl, Fintype.card_fin, h1]

private theorem card_otherVal {N k : ℕ} (B : Fin k ↪ Fin N) :
    Fintype.card {y : Fin N // y ∉ Set.range B} = N - k := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_fin]
  have hrange : Fintype.card (Set.range B) = k :=
    (Fintype.card_congr (Equiv.ofInjective B B.injective)).symm.trans (Fintype.card_fin k)
  rw [hrange]

private theorem sum_otherPreimage_mul_le {N k r S Q : ℕ}
    (advice : Equiv.Perm (Fin N) → BitString S)
    (alg : BitString S → (Fin k ↪ Fin N) → QueryTree N (Fin k → Fin N) Q)
    (π : Equiv.Perm (Fin N)) (i : Fin r) :
    (N - k) * ∑ Y : Fin (r * k) ↪ Fin N,
        ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card ≤
      Q * (r * k - k) * Fintype.card (Fin (r * k) ↪ Fin N) := by
  classical
  let e := embeddingSplitEquiv (N := N) (k := k) (r := r) i
  have hbatch_symm : ∀ (B : Fin k ↪ Fin N)
      (g : {p : Fin (r * k) // (finProdFinEquiv.symm p).1 ≠ i} ↪ {y : Fin N // y ∉ Set.range B}),
      batchEmbed (e.symm ⟨B, g⟩) i = B := by
    intro B g
    refine Function.Embedding.ext fun j => ?_
    change (if h : (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 = i then
        B (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2
      else _) = B j
    simp only [Equiv.symm_apply_apply, ↓reduceDIte]
  have hreindex :
      ∑ Y : Fin (r * k) ↪ Fin N,
        ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card =
      ∑ B : Fin k ↪ Fin N,
        ∑ g : {p : Fin (r * k) // (finProdFinEquiv.symm p).1 ≠ i} ↪
          {y : Fin N // y ∉ Set.range B},
        ((alg (advice π) B).queries π ∩ otherPreimage (e.symm ⟨B, g⟩) π i).card := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun g _ => ?_
    rw [hbatch_symm B g]
  rw [hreindex, Finset.mul_sum]
  have hcard_total :
      Fintype.card (Fin (r * k) ↪ Fin N) =
        ∑ B : Fin k ↪ Fin N,
          Fintype.card ({p : Fin (r * k) // (finProdFinEquiv.symm p).1 ≠ i} ↪
            {y : Fin N // y ∉ Set.range B}) := by
    rw [Fintype.card_congr e, Fintype.card_sigma]
  rw [hcard_total, Finset.mul_sum]
  refine Finset.sum_le_sum fun B _ => ?_
  set T := (alg (advice π) B).queries π
  have hT_le : T.card ≤ Q := QueryTree.card_queries_le _ π
  let GType := {p : Fin (r * k) // (finProdFinEquiv.symm p).1 ≠ i} ↪ {y : Fin N // y ∉ Set.range B}
  have hmem_iff : ∀ (g : GType) (x : Fin N),
      x ∈ otherPreimage (e.symm ⟨B, g⟩) π i ↔
        ∃ h : π x ∉ Set.range B, ⟨π x, h⟩ ∈ Set.range g := by
    intro g x
    rw [mem_otherPreimage_iff, hbatch_symm B g]
    constructor
    · rintro ⟨⟨p, hp⟩, hnotB⟩
      refine ⟨hnotB, ?_⟩
      change (if h : (finProdFinEquiv.symm p).1 = i then B (finProdFinEquiv.symm p).2
        else (g ⟨p, h⟩).val) = π x at hp
      split_ifs at hp with hpi
      · exact False.elim (hnotB ⟨_, hp⟩)
      · exact ⟨⟨p, hpi⟩, Subtype.ext hp⟩
    · rintro ⟨hnotB, ⟨p, hp⟩⟩
      refine ⟨⟨p.val, ?_⟩, hnotB⟩
      change (if h : (finProdFinEquiv.symm p.val).1 = i then B (finProdFinEquiv.symm p.val).2
        else (g ⟨p.val, h⟩).val) = π x
      simp only [p.property, ↓reduceDIte]
      exact congrArg Subtype.val hp
  have hswap :
      ∑ g : GType, (T ∩ otherPreimage (e.symm ⟨B, g⟩) π i).card =
      ∑ x ∈ T,
        (Finset.univ.filter fun g : GType => x ∈ otherPreimage (e.symm ⟨B, g⟩) π i).card := by
    calc ∑ g : GType, (T ∩ otherPreimage (e.symm ⟨B, g⟩) π i).card
        = ∑ g : GType, ∑ x ∈ T, if x ∈ otherPreimage (e.symm ⟨B, g⟩) π i then 1 else 0 := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
      _ = ∑ x ∈ T, ∑ g : GType, if x ∈ otherPreimage (e.symm ⟨B, g⟩) π i then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ x ∈ T, (Finset.univ.filter fun g : GType =>
            x ∈ otherPreimage (e.symm ⟨B, g⟩) π i).card := by
            refine Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
  rw [hswap, Finset.mul_sum]
  have hterm : ∀ x ∈ T,
      (N - k) * (Finset.univ.filter fun g : GType => x ∈ otherPreimage (e.symm ⟨B, g⟩) π i).card ≤
      (r * k - k) * Fintype.card GType := by
    intro x _
    by_cases hxB : π x ∈ Set.range B
    · have hempty : (Finset.univ.filter fun g : GType =>
          x ∈ otherPreimage (e.symm ⟨B, g⟩) π i) = ∅ := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          hmem_iff]
        rintro ⟨hnotB, _⟩
        exact hnotB hxB
      rw [hempty, Finset.card_empty, mul_zero]
      exact Nat.zero_le _
    · have hfilt : (Finset.univ.filter fun g : GType =>
          x ∈ otherPreimage (e.symm ⟨B, g⟩) π i) =
          (Finset.univ.filter fun g : GType =>
            (⟨π x, hxB⟩ : {y : Fin N // y ∉ Set.range B}) ∈ Set.range g) := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_iff]
        exact ⟨fun ⟨_, hg⟩ => hg, fun hg => ⟨hxB, hg⟩⟩
      rw [hfilt, mul_comm, ← card_otherVal B,
        card_embedding_mem_range_mul (⟨π x, hxB⟩ : {y : Fin N // y ∉ Set.range B}),
        card_otherIdx i]
  calc ∑ x ∈ T, (N - k) * (Finset.univ.filter fun g : GType =>
        x ∈ otherPreimage (e.symm ⟨B, g⟩) π i).card
      ≤ ∑ _x ∈ T, (r * k - k) * Fintype.card GType := Finset.sum_le_sum hterm
    _ = T.card * ((r * k - k) * Fintype.card GType) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Q * (r * k - k) * Fintype.card GType := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_right _ hT_le

end CompressionCodec

/-- Kraft–Gibbs lower bound on the total encoding length of `encodePerm advice alg Y` summed over
all permutations `π : Equiv.Perm (Fin N)`. -/
private theorem sum_encodePerm_length_ge_kraft {N k S Q r : ℕ}
    (advice : Equiv.Perm (Fin N) → BitString S)
    (alg : BitString S → (Fin k ↪ Fin N) → QueryTree N (Fin k → Fin N) Q)
    (halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j))
    (Y : Fin (r * k) ↪ Fin N) :
    (N.factorial : ℝ) * Real.logb 2 (N.factorial : ℝ) ≤
      ∑ π : Equiv.Perm (Fin N), ((encodePerm advice alg Y π).length : ℝ) := by
  classical
  have hperm_card : Fintype.card (Equiv.Perm (Fin N)) = N.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hN_fac_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  let p : PMF (Equiv.Perm (Fin N)) := Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N))
  have hinj : Set.InjOn (encodePerm advice alg Y) p.support := fun π₁ _ π₂ _ heq =>
    encodePerm_eq_of_prefix advice alg halg Y (heq ▸ List.prefix_refl _)
  have hpf : InformationTheory.IsPrefixFree (encodePerm advice alg Y '' p.support) := by
    rintro _ ⟨π₁, _, rfl⟩ _ ⟨π₂, _, rfl⟩ hpre
    exact congrArg (encodePerm advice alg Y) (encodePerm_eq_of_prefix advice alg halg Y hpre)
  have hbound := Cslib.Probability.Coding.entropy_le_expected_length_of_isPrefixFree p
    (encodePerm advice alg Y) hinj hpf
  rw [show p = Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N)) from rfl,
    Cslib.Probability.PMF.entropy_uniform, hperm_card] at hbound
  have hmul : ∀ π : Equiv.Perm (Fin N),
      (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N)) π).toReal =
        (N.factorial : ℝ)⁻¹ := by
    intro π
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, hperm_card, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  simp only [hmul, ← Finset.mul_sum] at hbound
  have h := mul_le_mul_of_nonneg_left hbound hN_fac_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hN_fac_pos.ne', one_mul] at h

/-- **Theorem 4 (Part 1, exact finite inequality, `k < N`)**: Any deterministic adaptive oracle
algorithm using `S` bits of advice on `π ∈ Equiv.Perm (Fin N)` and at most `Q` queries per
`k`-tuple to invert `π` on every `k`-tuple of distinct elements satisfies, for every multiple
`m = r * k` with `1 ≤ r` and `m ≤ N`:
`S + 1 ≥ log₂(m!) - m * (1 + ⌈log₂ k⌉) - (Q * m * (m - k)) / (k * (N - k)) * (1 + ⌈log₂ m⌉)`. -/
theorem oracle_batch_inversion_finite_lower_bound {N k r S Q : ℕ}
    (hk : 1 ≤ k) (hkN : k < N) (hr : 1 ≤ r) (hm : r * k ≤ N)
    (advice : Equiv.Perm (Fin N) → BitString S)
    (alg : BitString S → (Fin k ↪ Fin N) → QueryTree N (Fin k → Fin N) Q)
    (halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j)) :
    let m := r * k
    Real.logb 2 (m.factorial : ℝ) - (m : ℝ) * (1 + (Nat.clog 2 k : ℝ)) -
      ((Q * m * (m - k) : ℕ) : ℝ) / ((k * (N - k) : ℕ) : ℝ) * (1 + (Nat.clog 2 m : ℝ)) ≤
      (S : ℝ) + 1 := by
  classical
  dsimp only
  set m := r * k
  have hY_nonempty : Nonempty (Fin m ↪ Fin N) := ⟨⟨Fin.castLE hm, Fin.castLE_injective hm⟩⟩
  have hY_card_pos : (0 : ℝ) < (Fintype.card (Fin m ↪ Fin N) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin m ↪ Fin N)
  have hperm_card : Fintype.card (Equiv.Perm (Fin N)) = N.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hN_fac_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  -- For every fixed `Y`, Kraft–Gibbs gives `log₂(N!) ≤ E_π[|encodePerm Y π|]`.
  have hkraft : ∀ Y : Fin m ↪ Fin N,
      (N.factorial : ℝ) * Real.logb 2 (N.factorial : ℝ) ≤
        ∑ π : Equiv.Perm (Fin N), ((encodePerm advice alg Y π).length : ℝ) :=
    fun Y => sum_encodePerm_length_ge_kraft advice alg halg Y
  -- Sum Kraft's bound over all `Y : Fin m ↪ Fin N`.
  have hsum_kraft :
      (Fintype.card (Fin m ↪ Fin N) : ℝ) * (N.factorial : ℝ) * Real.logb 2 (N.factorial : ℝ) ≤
        ∑ π : Equiv.Perm (Fin N),
          ∑ Y : Fin m ↪ Fin N, ((encodePerm advice alg Y π).length : ℝ) := by
    calc (Fintype.card (Fin m ↪ Fin N) : ℝ) * (N.factorial : ℝ) * Real.logb 2 (N.factorial : ℝ)
        = ∑ _Y : Fin m ↪ Fin N, (N.factorial : ℝ) * Real.logb 2 (N.factorial : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ Y : Fin m ↪ Fin N, ∑ π : Equiv.Perm (Fin N), ((encodePerm advice alg Y π).length : ℝ) :=
          Finset.sum_le_sum fun Y _ => hkraft Y
      _ = ∑ π : Equiv.Perm (Fin N), ∑ Y : Fin m ↪ Fin N, ((encodePerm advice alg Y π).length : ℝ) :=
          Finset.sum_comm
  -- Upper bound `∑ Y, |encodePerm Y π|` for each fixed `π`.
  have hNk_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hkN
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpi_upper : ∀ π : Equiv.Perm (Fin N),
      ∑ Y : Fin m ↪ Fin N, ((encodePerm advice alg Y π).length : ℝ) ≤
        (Fintype.card (Fin m ↪ Fin N) : ℝ) *
          ((S : ℝ) + (Real.logb 2 (N.factorial : ℝ) - Real.logb 2 (m.factorial : ℝ) + 1) +
            (m : ℝ) * (1 + (Nat.clog 2 k : ℝ)) +
            ((Q * m * (m - k) : ℕ) : ℝ) / ((k * (N - k) : ℕ) : ℝ) * (1 + (Nat.clog 2 m : ℝ))) := by
    intro π
    have hY_len : ∀ Y : Fin m ↪ Fin N,
        ((encodePerm advice alg Y π).length : ℝ) ≤
          ((S : ℝ) + (Real.logb 2 (N.factorial : ℝ) - Real.logb 2 (m.factorial : ℝ) + 1) +
            (m : ℝ) * (1 + (Nat.clog 2 k : ℝ))) +
          ((∑ i : Fin r,
            ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card : ℕ) : ℝ) *
            (1 + (Nat.clog 2 m : ℝ)) := by
      intro Y
      have hlen_split : (encodePerm advice alg Y π).length =
          S + (Cslib.BitString.encodeFintype (extMap Y π)).length +
            (encodeBatches advice alg Y π r le_rfl (initKnown Y π)).1.length := by
        simp only [encodePerm, List.length_append, List.length_ofFn]
      have hfield2 := length_encodeFintype_extMap_le hm Y π
      have hfield3 : ((encodeBatches advice alg Y π r le_rfl (initKnown Y π)).1.length : ℝ) ≤
          (m : ℝ) * (1 + (Nat.clog 2 k : ℝ)) +
          ((∑ i : Fin r,
            ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card : ℕ) : ℝ) *
            (1 + (Nat.clog 2 m : ℝ)) := by
        exact_mod_cast encodeBatches_length_le advice alg Y π r le_rfl (initKnown Y π)
      have hsplit_real : ((encodePerm advice alg Y π).length : ℝ) =
          (S : ℝ) + ((Cslib.BitString.encodeFintype (extMap Y π)).length : ℝ) +
            ((encodeBatches advice alg Y π r le_rfl (initKnown Y π)).1.length : ℝ) := by
        exact_mod_cast hlen_split
      linarith
    have hcase2_sum :
        ∑ Y : Fin m ↪ Fin N,
          ((∑ i : Fin r,
            ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card : ℕ) : ℝ) ≤
        (Fintype.card (Fin m ↪ Fin N) : ℝ) *
          (((Q * m * (m - k) : ℕ) : ℝ) / ((k * (N - k) : ℕ) : ℝ)) := by
      have hnat : (N - k) * ∑ Y : Fin m ↪ Fin N,
          ∑ i : Fin r, ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card ≤
          r * (Q * (m - k) * Fintype.card (Fin m ↪ Fin N)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        calc ∑ i : Fin r, (N - k) * ∑ Y : Fin m ↪ Fin N,
              ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card
            ≤ ∑ _i : Fin r, Q * (m - k) * Fintype.card (Fin m ↪ Fin N) :=
              Finset.sum_le_sum fun i _ => sum_otherPreimage_mul_le advice alg π i
          _ = r * (Q * (m - k) * Fintype.card (Fin m ↪ Fin N)) := by
              rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      have hreal : ((N - k : ℕ) : ℝ) *
          ∑ Y : Fin m ↪ Fin N,
            ((∑ i : Fin r,
              ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card : ℕ) : ℝ) ≤
          (r : ℝ) * (Q : ℝ) * ((m - k : ℕ) : ℝ) * (Fintype.card (Fin m ↪ Fin N) : ℝ) := by
        have h' : (((N - k) * ∑ Y : Fin m ↪ Fin N,
            ∑ i : Fin r,
              ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card : ℕ) : ℝ) ≤
            ((r * (Q * (m - k) * Fintype.card (Fin m ↪ Fin N)) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at h'
        linarith
      have hdiv :
          ∑ Y : Fin m ↪ Fin N,
            ((∑ i : Fin r,
              ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card : ℕ) : ℝ) ≤
          (Fintype.card (Fin m ↪ Fin N) : ℝ) *
            ((r : ℝ) * (Q : ℝ) * ((m - k : ℕ) : ℝ) / ((N - k : ℕ) : ℝ)) := by
        rw [← mul_div_assoc, le_div_iff₀ hNk_pos]
        linarith
      have hfrac_eq :
          (r : ℝ) * (Q : ℝ) * ((m - k : ℕ) : ℝ) / ((N - k : ℕ) : ℝ) =
            ((Q * m * (m - k) : ℕ) : ℝ) / ((k * (N - k) : ℕ) : ℝ) := by
        have hm_real : (m : ℝ) = (r : ℝ) * (k : ℝ) := by exact_mod_cast rfl
        push_cast
        rw [hm_real]
        field_simp [hk_pos.ne', hNk_pos.ne']
      rwa [hfrac_eq] at hdiv
    calc ∑ Y : Fin m ↪ Fin N, ((encodePerm advice alg Y π).length : ℝ)
        ≤ ∑ Y : Fin m ↪ Fin N,
            (((S : ℝ) + (Real.logb 2 (N.factorial : ℝ) - Real.logb 2 (m.factorial : ℝ) + 1) +
              (m : ℝ) * (1 + (Nat.clog 2 k : ℝ))) +
            ((∑ i : Fin r,
              ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card : ℕ) : ℝ) *
              (1 + (Nat.clog 2 m : ℝ))) := Finset.sum_le_sum fun Y _ => hY_len Y
      _ = (Fintype.card (Fin m ↪ Fin N) : ℝ) *
            ((S : ℝ) + (Real.logb 2 (N.factorial : ℝ) - Real.logb 2 (m.factorial : ℝ) + 1) +
              (m : ℝ) * (1 + (Nat.clog 2 k : ℝ))) +
          (∑ Y : Fin m ↪ Fin N,
            ((∑ i : Fin r,
              ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card : ℕ) : ℝ)) *
            (1 + (Nat.clog 2 m : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.sum_mul]
      _ ≤ (Fintype.card (Fin m ↪ Fin N) : ℝ) *
            ((S : ℝ) + (Real.logb 2 (N.factorial : ℝ) - Real.logb 2 (m.factorial : ℝ) + 1) +
              (m : ℝ) * (1 + (Nat.clog 2 k : ℝ))) +
          ((Fintype.card (Fin m ↪ Fin N) : ℝ) *
            (((Q * m * (m - k) : ℕ) : ℝ) / ((k * (N - k) : ℕ) : ℝ))) *
            (1 + (Nat.clog 2 m : ℝ)) := by
          gcongr
      _ = (Fintype.card (Fin m ↪ Fin N) : ℝ) *
            ((S : ℝ) + (Real.logb 2 (N.factorial : ℝ) - Real.logb 2 (m.factorial : ℝ) + 1) +
              (m : ℝ) * (1 + (Nat.clog 2 k : ℝ)) +
              ((Q * m * (m - k) : ℕ) : ℝ) / ((k * (N - k) : ℕ) : ℝ) *
                (1 + (Nat.clog 2 m : ℝ))) := by
          ring
  -- Sum over all `π : Equiv.Perm (Fin N)` and divide by `|Emb| * N! > 0`.
  have htotal :
      (Fintype.card (Fin m ↪ Fin N) : ℝ) * (N.factorial : ℝ) * Real.logb 2 (N.factorial : ℝ) ≤
        (Fintype.card (Fin m ↪ Fin N) : ℝ) * (N.factorial : ℝ) *
          ((S : ℝ) + (Real.logb 2 (N.factorial : ℝ) - Real.logb 2 (m.factorial : ℝ) + 1) +
            (m : ℝ) * (1 + (Nat.clog 2 k : ℝ)) +
            ((Q * m * (m - k) : ℕ) : ℝ) / ((k * (N - k) : ℕ) : ℝ) *
              (1 + (Nat.clog 2 m : ℝ))) := by
    calc _ ≤ ∑ π : Equiv.Perm (Fin N), ∑ Y : Fin m ↪ Fin N,
              ((encodePerm advice alg Y π).length : ℝ) := hsum_kraft
      _ ≤ ∑ _π : Equiv.Perm (Fin N), _ := Finset.sum_le_sum fun π _ => hpi_upper π
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, hperm_card, nsmul_eq_mul]
          ring
  have hcancel := le_of_mul_le_mul_left htotal (mul_pos hY_card_pos hN_fac_pos)
  linarith

/-- **Theorem 4 (Part 1, single-batch boundary `m = k ≤ N`, including `k = N`)**: When `r = 1`
(`m = k`), every element of `Y` lies in the single batch `B`, so zero Case-2 hints are emitted
and `S + 1 ≥ log₂(k!) - k * (1 + ⌈log₂ k⌉)` without requiring `k < N`. -/
theorem oracle_batch_inversion_finite_lower_bound_single_batch {N k S Q : ℕ}
    (hkN : k ≤ N)
    (advice : Equiv.Perm (Fin N) → BitString S)
    (alg : BitString S → (Fin k ↪ Fin N) → QueryTree N (Fin k → Fin N) Q)
    (halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j)) :
    Real.logb 2 (k.factorial : ℝ) - (k : ℝ) * (1 + (Nat.clog 2 k : ℝ)) ≤ (S : ℝ) + 1 := by
  classical
  have hm : 1 * k ≤ N := by simpa only [Nat.one_mul] using hkN
  let Y : Fin (1 * k) ↪ Fin N := ⟨Fin.castLE hm, Fin.castLE_injective hm⟩
  have hperm_card : Fintype.card (Equiv.Perm (Fin N)) = N.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hN_fac_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hkraft : (N.factorial : ℝ) * Real.logb 2 (N.factorial : ℝ) ≤
      ∑ π : Equiv.Perm (Fin N), ((encodePerm advice alg Y π).length : ℝ) :=
    sum_encodePerm_length_ge_kraft advice alg halg Y
  have hother_empty : ∀ (π : Equiv.Perm (Fin N)) (i : Fin 1), otherPreimage Y π i = ∅ := by
    intro π i
    ext x
    simp only [mem_otherPreimage_iff, Finset.notMem_empty, iff_false, not_and, not_not]
    rintro ⟨p, hp⟩
    refine ⟨(finProdFinEquiv.symm p).2, ?_⟩
    have hi : (finProdFinEquiv.symm p).1 = i := Subsingleton.elim _ _
    change Y (finProdFinEquiv (i, (finProdFinEquiv.symm p).2)) = π x
    rwa [← hi, Prod.mk.eta, Equiv.apply_symm_apply]
  have hlen : ∀ π : Equiv.Perm (Fin N),
      ((encodePerm advice alg Y π).length : ℝ) ≤
        (S : ℝ) + (Real.logb 2 (N.factorial : ℝ) - Real.logb 2 (k.factorial : ℝ) + 1) +
          (k : ℝ) * (1 + (Nat.clog 2 k : ℝ)) := by
    intro π
    have hlen_split : (encodePerm advice alg Y π).length =
        S + (Cslib.BitString.encodeFintype (extMap Y π)).length +
          (encodeBatches advice alg Y π 1 le_rfl (initKnown Y π)).1.length := by
      simp only [encodePerm, List.length_append, List.length_ofFn]
    have hfield2 : ((Cslib.BitString.encodeFintype (extMap Y π)).length : ℝ) ≤
        Real.logb 2 (N.factorial : ℝ) - Real.logb 2 (k.factorial : ℝ) + 1 := by
      simpa only [Nat.one_mul] using length_encodeFintype_extMap_le hm Y π
    have hfield3_nat :
        (encodeBatches advice alg Y π 1 le_rfl (initKnown Y π)).1.length ≤
          k * (1 + Nat.clog 2 k) := by
      have h3 := encodeBatches_length_le advice alg Y π 1 le_rfl (initKnown Y π)
      simp only [Nat.one_mul, hother_empty, Finset.inter_empty, Finset.card_empty,
        Finset.sum_const_zero, zero_mul, add_zero] at h3
      exact h3
    have hfield3 : ((encodeBatches advice alg Y π 1 le_rfl (initKnown Y π)).1.length : ℝ) ≤
        (k : ℝ) * (1 + (Nat.clog 2 k : ℝ)) := by
      exact_mod_cast hfield3_nat
    have hsplit_real : ((encodePerm advice alg Y π).length : ℝ) =
        (S : ℝ) + ((Cslib.BitString.encodeFintype (extMap Y π)).length : ℝ) +
          ((encodeBatches advice alg Y π 1 le_rfl (initKnown Y π)).1.length : ℝ) := by
      exact_mod_cast hlen_split
    linarith
  have htotal : (N.factorial : ℝ) * Real.logb 2 (N.factorial : ℝ) ≤
      (N.factorial : ℝ) *
        ((S : ℝ) + (Real.logb 2 (N.factorial : ℝ) - Real.logb 2 (k.factorial : ℝ) + 1) +
          (k : ℝ) * (1 + (Nat.clog 2 k : ℝ))) := by
    calc _ ≤ ∑ π : Equiv.Perm (Fin N), ((encodePerm advice alg Y π).length : ℝ) := hkraft
      _ ≤ ∑ _π : Equiv.Perm (Fin N), _ := Finset.sum_le_sum fun π _ => hlen π
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, hperm_card, nsmul_eq_mul]
  have hcancel := le_of_mul_le_mul_left htotal hN_fac_pos
  linarith

/-! ### Part 2: Asymptotic advice–query tradeoff -/

/-- Elementary factorial lower bound `m * log₂(m / e) ≤ log₂(m!)` for `m ≥ 1`, derived directly
from `m^m / m! ≤ e^m`. -/
private theorem mul_logb_div_exp_le_logb_factorial {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * Real.logb 2 ((m : ℝ) / Real.exp 1) ≤ Real.logb 2 (m.factorial : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hterm : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ (Real.exp 1) ^ m := by
    have h := Real.pow_div_factorial_le_exp (m : ℝ) hm_pos.le m
    rw [← Real.exp_natCast_mul, mul_one]
    exact h
  have hpow : ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
    rw [div_pow, div_le_iff₀ (pow_pos hexp_pos m)]
    have hmul := mul_le_mul_of_nonneg_right hterm hfac_pos.le
    rw [div_mul_cancel₀ _ hfac_pos.ne'] at hmul
    linarith [mul_comm ((Real.exp 1) ^ m) (m.factorial : ℝ)]
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (pow_pos (div_pos hm_pos hexp_pos) m) hpow
  rwa [Real.logb_pow] at hlog

/-- Simplified finite lower bound at `N = 2 ^ n` using `m! ≥ (m / e)^m`, `⌈log₂ k⌉ < log₂ k + 1`,
and `⌈log₂ m⌉ ≤ n`. -/
private theorem finite_lower_bound_simplified {n k r S Q : ℕ}
    (hk : 1 ≤ k) (hkN : k < 2 ^ n) (hr : 1 ≤ r) (hm : r * k ≤ 2 ^ n)
    (advice : Equiv.Perm (Fin (2 ^ n)) → BitString S)
    (alg : BitString S → (Fin k ↪ Fin (2 ^ n)) → QueryTree (2 ^ n) (Fin k → Fin (2 ^ n)) Q)
    (halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j)) :
    ((r * k : ℕ) : ℝ) *
      (Real.logb 2 ((r : ℝ) / (4 * Real.exp 1)) -
        ((Q : ℝ) * (r : ℝ) / ((2 ^ n - k : ℕ) : ℝ)) * ((n : ℝ) + 1)) ≤
      (S : ℝ) + 1 := by
  have hbase := oracle_batch_inversion_finite_lower_bound hk hkN hr hm advice alg halg
  dsimp only at hbase
  set m := r * k
  have hm_pos_nat : 1 ≤ m := Nat.mul_le_mul hr hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos_nat
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hNk_pos : (0 : ℝ) < ((2 ^ n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkN
  have hfac := mul_logb_div_exp_le_logb_factorial hm_pos_nat
  have hclog_k : (Nat.clog 2 k : ℝ) ≤ Real.logb 2 (k : ℝ) + 1 :=
    (Cslib.BitString.clog_two_lt_logb_add_one hk).le
  have hclog_m_nat : Nat.clog 2 m ≤ n := by
    calc Nat.clog 2 m ≤ Nat.clog 2 (2 ^ n) := Nat.clog_mono_right 2 hm
      _ = n := Nat.clog_pow 2 n (by norm_num)
  have hclog_m : (Nat.clog 2 m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hclog_m_nat
  have hlog_eq :
      Real.logb 2 ((m : ℝ) / Real.exp 1) - (Real.logb 2 (k : ℝ) + 2) =
        Real.logb 2 ((r : ℝ) / (4 * Real.exp 1)) := by
    have hm_real : (m : ℝ) = (r : ℝ) * (k : ℝ) := by exact_mod_cast rfl
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    rw [hm_real, Real.logb_div (mul_pos hr_pos hk_pos).ne' (Real.exp_pos 1).ne',
      Real.logb_mul hr_pos.ne' hk_pos.ne',
      Real.logb_div hr_pos.ne' (mul_pos (by norm_num : (0 : ℝ) < 4) (Real.exp_pos 1)).ne',
      Real.logb_mul (by norm_num : (4 : ℝ) ≠ 0) (Real.exp_pos 1).ne', h4]
    ring
  have hterm1 : (m : ℝ) * Real.logb 2 ((r : ℝ) / (4 * Real.exp 1)) ≤
      Real.logb 2 (m.factorial : ℝ) - (m : ℝ) * (1 + (Nat.clog 2 k : ℝ)) := by
    have h1 : (m : ℝ) * (1 + (Nat.clog 2 k : ℝ)) ≤ (m : ℝ) * (Real.logb 2 (k : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
    rw [← hlog_eq]
    linarith
  have hterm2 :
      ((Q * m * (m - k) : ℕ) : ℝ) / ((k * (2 ^ n - k) : ℕ) : ℝ) * (1 + (Nat.clog 2 m : ℝ)) ≤
        (m : ℝ) * (((Q : ℝ) * (r : ℝ) / ((2 ^ n - k : ℕ) : ℝ)) * ((n : ℝ) + 1)) := by
    have hmk_le : ((m - k : ℕ) : ℝ) ≤ (r : ℝ) * (k : ℝ) := by
      have : m - k ≤ r * k := Nat.sub_le m k
      exact_mod_cast this
    have hfrac : ((Q * m * (m - k) : ℕ) : ℝ) / ((k * (2 ^ n - k) : ℕ) : ℝ) ≤
        (m : ℝ) * ((Q : ℝ) * (r : ℝ) / ((2 ^ n - k : ℕ) : ℝ)) := by
      push_cast
      rw [div_le_iff₀ (mul_pos hk_pos hNk_pos)]
      have heq : (m : ℝ) * ((Q : ℝ) * (r : ℝ) / ((2 ^ n - k : ℕ) : ℝ)) *
          ((k : ℝ) * ((2 ^ n - k : ℕ) : ℝ)) =
          (Q : ℝ) * (m : ℝ) * ((r : ℝ) * (k : ℝ)) := by
        field_simp [hNk_pos.ne']
      rw [heq]
      gcongr
    have h1 : (0 : ℝ) ≤ ((Q * m * (m - k) : ℕ) : ℝ) / ((k * (2 ^ n - k) : ℕ) : ℝ) := by
      positivity
    have h2 : (1 : ℝ) + (Nat.clog 2 m : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have h3 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    calc ((Q * m * (m - k) : ℕ) : ℝ) / ((k * (2 ^ n - k) : ℕ) : ℝ) * (1 + (Nat.clog 2 m : ℝ))
        ≤ ((Q * m * (m - k) : ℕ) : ℝ) / ((k * (2 ^ n - k) : ℕ) : ℝ) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left h2 h1
      _ ≤ (m : ℝ) * ((Q : ℝ) * (r : ℝ) / ((2 ^ n - k : ℕ) : ℝ)) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hfrac h3
      _ = (m : ℝ) * (((Q : ℝ) * (r : ℝ) / ((2 ^ n - k : ℕ) : ℝ)) * ((n : ℝ) + 1)) := by ring
  linarith

private theorem large_n_bounds_of_eps {n : ℕ} {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4)
    (hn_large : 32 * Real.exp 1 / ε ≤ (2 : ℝ) ^ (ε * (n : ℝ))) :
    (256 : ℝ) < (2 : ℝ) ^ (ε * (n : ℝ)) ∧ (8 : ℝ) < ε * (n : ℝ) ∧ 33 ≤ n := by
  have he_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2en_gt : (256 : ℝ) < (2 : ℝ) ^ (ε * (n : ℝ)) := by
    have h1 : (256 : ℝ) < 32 * Real.exp 1 / ε := by
      rw [lt_div_iff₀ hε_pos]
      linarith
    linarith
  have hεn_gt : (8 : ℝ) < ε * (n : ℝ) := by
    have hpow : (2 : ℝ) ^ (8 : ℝ) < (2 : ℝ) ^ (ε * (n : ℝ)) := by
      have : (2 : ℝ) ^ (8 : ℝ) = 256 := by norm_num
      linarith
    exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow
  have hn_gt : (32 : ℝ) < (n : ℝ) := by
    have h1 : ε * (n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hε_lt.le (Nat.cast_nonneg n)
    linarith
  have hn_ge : 33 ≤ n := by
    by_contra hlt
    have : (n : ℝ) ≤ 32 := by exact_mod_cast Nat.le_of_not_lt hlt
    linarith
  exact ⟨h2en_gt, hεn_gt, hn_ge⟩

private theorem eps_mul_le_logb_div_four_exp {x r : ℝ}
    (hr : 4 * Real.exp 1 * (2 : ℝ) ^ x ≤ r) :
    x ≤ Real.logb 2 (r / (4 * Real.exp 1)) := by
  have hdiv : (2 : ℝ) ^ x ≤ r / (4 * Real.exp 1) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hdiv
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h

/-- **Theorem 4 (Part 2, asymptotic advice–query tradeoff)**: For `0 < ε < 1 / 4`, `n` with
`2^(ε * n) ≥ 32 * e / ε`, `1 ≤ k ≤ 2^((1 - 2ε) n)`, and `Q ≤ (ε / (32 * e)) * 2^((1 - ε) n)`
(including `Q = 0`), any `S`-bit advice, `Q`-query deterministic oracle algorithm inverting
every `π ∈ Equiv.Perm (Fin (2 ^ n))` on all distinct `k`-tuples satisfies either
`S + 1 ≥ (3ε / 16) * n * 2^n` or `1 ≤ Q ∧ (S + 1) * Q ≥ (ε² / 8) * k * n * 2^n`. -/
theorem oracle_batch_inversion_tradeoff {n k S Q : ℕ} {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4)
    (hn_large : 32 * Real.exp 1 / ε ≤ (2 : ℝ) ^ (ε * (n : ℝ)))
    (hk_pos : 1 ≤ k) (hk_le : (k : ℝ) ≤ (2 : ℝ) ^ ((1 - 2 * ε) * (n : ℝ)))
    (hQ_le : (Q : ℝ) ≤ (ε / (32 * Real.exp 1)) * (2 : ℝ) ^ ((1 - ε) * (n : ℝ)))
    (advice : Equiv.Perm (Fin (2 ^ n)) → BitString S)
    (alg : BitString S → (Fin k ↪ Fin (2 ^ n)) → QueryTree (2 ^ n) (Fin k → Fin (2 ^ n)) Q)
    (halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j)) :
    (3 * ε / 16) * (n : ℝ) * (2 : ℝ) ^ n ≤ (S : ℝ) + 1 ∨
      (1 ≤ Q ∧ (ε ^ 2 / 8) * (k : ℝ) * (n : ℝ) * (2 : ℝ) ^ n ≤ ((S : ℝ) + 1) * (Q : ℝ)) := by
  have he_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  obtain ⟨h2en_gt, hεn_gt, hn_ge⟩ := large_n_bounds_of_eps hε_pos hε_lt hn_large
  have hn_gt : (32 : ℝ) < (n : ℝ) := by
    have : (33 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  -- Relate `2^((1 - 2ε) n)` and `2^((1 - ε) n)` to `2^n` and `2^(ε n)`.
  have hpow2 : (2 : ℝ) ^ ((1 - 2 * ε) * (n : ℝ)) * ((2 : ℝ) ^ (ε * (n : ℝ))) ^ 2 = (2 : ℝ) ^ n := by
    rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hexp : (1 - 2 * ε) * (n : ℝ) + (ε * (n : ℝ) + ε * (n : ℝ)) = (n : ℝ) := by ring
    rw [hexp, Real.rpow_natCast]
  have hpow1 : (2 : ℝ) ^ ((1 - ε) * (n : ℝ)) * (2 : ℝ) ^ (ε * (n : ℝ)) = (2 : ℝ) ^ n := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hexp : (1 - ε) * (n : ℝ) + ε * (n : ℝ) = (n : ℝ) := by ring
    rw [hexp, Real.rpow_natCast]
  have hk_mul_sq : (k : ℝ) * ((2 : ℝ) ^ (ε * (n : ℝ))) ^ 2 ≤ (2 : ℝ) ^ n := by
    calc (k : ℝ) * ((2 : ℝ) ^ (ε * (n : ℝ))) ^ 2
        ≤ (2 : ℝ) ^ ((1 - 2 * ε) * (n : ℝ)) * ((2 : ℝ) ^ (ε * (n : ℝ))) ^ 2 := by gcongr
      _ = (2 : ℝ) ^ n := hpow2
  have hk_small : (k : ℝ) * 65536 < (2 : ℝ) ^ n := by
    have hsq : (65536 : ℝ) < ((2 : ℝ) ^ (ε * (n : ℝ))) ^ 2 := by
      rw [sq]
      calc (65536 : ℝ) = 256 * 256 := by norm_num
        _ < (2 : ℝ) ^ (ε * (n : ℝ)) * (2 : ℝ) ^ (ε * (n : ℝ)) :=
          mul_lt_mul'' h2en_gt h2en_gt (by norm_num) (by norm_num)
    have h1 : (k : ℝ) * 65536 < (k : ℝ) * ((2 : ℝ) ^ (ε * (n : ℝ))) ^ 2 := by gcongr
    linarith
  have hkN : k < 2 ^ n := by
    have : (k : ℝ) < ((2 ^ n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hNk_real : ((2 ^ n - k : ℕ) : ℝ) = (2 : ℝ) ^ n - (k : ℝ) := by
    rw [Nat.cast_sub hkN.le, Nat.cast_pow, Nat.cast_ofNat]
  have hNk_ge : (9 / 10 : ℝ) * (2 : ℝ) ^ n ≤ ((2 ^ n - k : ℕ) : ℝ) := by
    rw [hNk_real]; linarith
  have h4e2en_ge : (2048 : ℝ) ≤ 4 * Real.exp 1 * (2 : ℝ) ^ (ε * (n : ℝ)) := by
    calc (2048 : ℝ) = 4 * 2 * 256 := by norm_num
      _ ≤ 4 * Real.exp 1 * (2 : ℝ) ^ (ε * (n : ℝ)) := by gcongr
  -- Parameter `r₁ = ⌊2^n / (2k)⌋`.
  set r₁ : ℕ := 2 ^ n / (2 * k)
  have hr₁_mul_le : r₁ * k ≤ 2 ^ n := by
    have hdiv := Nat.div_mul_le_self (2 ^ n) (2 * k)
    calc r₁ * k ≤ r₁ * (2 * k) := Nat.mul_le_mul_left r₁ (by omega)
      _ ≤ 2 ^ n := hdiv
  have hr₁_gt : (2 : ℝ) ^ n / (2 * (k : ℝ)) - 1 < (r₁ : ℝ) := by
    have hmod : (2 * k) * r₁ + 2 ^ n % (2 * k) = 2 ^ n := Nat.div_add_mod (2 ^ n) (2 * k)
    have hlt : 2 ^ n % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
    have hnat : 2 ^ n < (2 * k) * (r₁ + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hreal : (2 : ℝ) ^ n < (2 * (k : ℝ)) * ((r₁ : ℝ) + 1) := by exact_mod_cast hnat
    have hdiv : (2 : ℝ) ^ n / (2 * (k : ℝ)) < (r₁ : ℝ) + 1 :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mpr (by linarith)
    linarith
  have hr₁_ge_quarter : (2 : ℝ) ^ n / (4 * (k : ℝ)) ≤ (r₁ : ℝ) := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ n / (2 * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h3 : (2 : ℝ) ^ n / (4 * (k : ℝ)) = (2 : ℝ) ^ n / (2 * (k : ℝ)) / 2 := by ring
    linarith
  have hr₁_mul_k_ge : (2 : ℝ) ^ n / 4 ≤ (r₁ : ℝ) * (k : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hr₁_ge_quarter hk_real_pos.le
    have heq : (2 : ℝ) ^ n / (4 * (k : ℝ)) * (k : ℝ) = (2 : ℝ) ^ n / 4 := by
      field_simp [hk_real_pos.ne']
    linarith
  have hr₁_ge_4e : 4 * Real.exp 1 * (2 : ℝ) ^ (ε * (n : ℝ)) ≤ (r₁ : ℝ) := by
    have h1 : ((2 : ℝ) ^ (ε * (n : ℝ))) ^ 2 / 4 ≤ (2 : ℝ) ^ n / (4 * (k : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity)]
      linarith [hk_mul_sq]
    have h2 : 4 * Real.exp 1 ≤ (2 : ℝ) ^ (ε * (n : ℝ)) / 4 := by
      have hmul : 16 * Real.exp 1 * ε ≤ 16 * Real.exp 1 * (1 / 4) :=
        mul_le_mul_of_nonneg_left hε_lt.le (by positivity)
      have : 16 * Real.exp 1 ≤ 32 * Real.exp 1 / ε := by
        rw [le_div_iff₀ hε_pos]
        linarith
      linarith
    have h3 : 4 * Real.exp 1 * (2 : ℝ) ^ (ε * (n : ℝ)) ≤ ((2 : ℝ) ^ (ε * (n : ℝ))) ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (ε * (n : ℝ)))
      linarith [sq ((2 : ℝ) ^ (ε * (n : ℝ)))]
    linarith
  have hr₁_pos : 1 ≤ r₁ := by
    have : (1 : ℝ) ≤ (r₁ : ℝ) := by linarith
    exact_mod_cast this
  -- Handle `Q = 0` directly using `r = r₁`.
  by_cases hQ0 : Q = 0
  · left
    have hfin := finite_lower_bound_simplified hk_pos hkN hr₁_pos hr₁_mul_le advice alg halg
    rw [hQ0, Nat.cast_zero, zero_mul, zero_div, zero_mul, sub_zero] at hfin
    have hlog_ge : ε * (n : ℝ) ≤ Real.logb 2 ((r₁ : ℝ) / (4 * Real.exp 1)) :=
      eps_mul_le_logb_div_four_exp hr₁_ge_4e
    have hmul : (2 : ℝ) ^ n / 4 * (ε * (n : ℝ)) ≤
        ((r₁ * k : ℕ) : ℝ) * Real.logb 2 ((r₁ : ℝ) / (4 * Real.exp 1)) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hr₁_mul_k_ge hlog_ge (by positivity) (by positivity)
    linarith
  · have hQ_pos_nat : 1 ≤ Q := Nat.pos_of_ne_zero hQ0
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos_nat
    set x₂ : ℝ := (ε * (n : ℝ)) / (4 * ((n : ℝ) + 1)) * (((2 ^ n - k : ℕ) : ℝ) / (Q : ℝ))
    have hx₂_nonneg : 0 ≤ x₂ := by positivity
    have hn_ratio : (9 / 10 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 10) (by positivity)]
      linarith
    have hQ_inv : (32 * Real.exp 1 / ε) * (2 : ℝ) ^ (ε * (n : ℝ)) ≤ (2 : ℝ) ^ n / (Q : ℝ) := by
      rw [le_div_iff₀ hQ_pos]
      have hmul := mul_le_mul_of_nonneg_left hQ_le
        (by positivity : 0 ≤ (32 * Real.exp 1 / ε) * (2 : ℝ) ^ (ε * (n : ℝ)))
      have heq : (32 * Real.exp 1 / ε) * (2 : ℝ) ^ (ε * (n : ℝ)) *
          ((ε / (32 * Real.exp 1)) * (2 : ℝ) ^ ((1 - ε) * (n : ℝ))) = (2 : ℝ) ^ n := by
        have hcancel : (32 * Real.exp 1 / ε) * (ε / (32 * Real.exp 1)) = 1 := by
          field_simp [hε_pos.ne', he_pos.ne']
        calc (32 * Real.exp 1 / ε) * (2 : ℝ) ^ (ε * (n : ℝ)) *
              ((ε / (32 * Real.exp 1)) * (2 : ℝ) ^ ((1 - ε) * (n : ℝ)))
            = ((32 * Real.exp 1 / ε) * (ε / (32 * Real.exp 1))) *
                ((2 : ℝ) ^ ((1 - ε) * (n : ℝ)) * (2 : ℝ) ^ (ε * (n : ℝ))) := by ring
          _ = (2 : ℝ) ^ n := by rw [hcancel, one_mul, hpow1]
      linarith
    have hx₂_ge : 6 * Real.exp 1 * (2 : ℝ) ^ (ε * (n : ℝ)) ≤ x₂ := by
      have hfrac : (9 / 10 : ℝ) * ((2 : ℝ) ^ n / (Q : ℝ)) ≤ ((2 ^ n - k : ℕ) : ℝ) / (Q : ℝ) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hNk_ge hQ_pos.le
      have hx₂_rewrite :
          x₂ = (ε / 4) * ((n : ℝ) / ((n : ℝ) + 1)) * (((2 ^ n - k : ℕ) : ℝ) / (Q : ℝ)) := by
        dsimp only [x₂]
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn1, hQ_pos.ne']
      rw [hx₂_rewrite]
      have hprod1 :
          (ε / 4) * (9 / 10) * ((9 / 10) * ((32 * Real.exp 1 / ε) * (2 : ℝ) ^ (ε * (n : ℝ)))) ≤
          (ε / 4) * ((n : ℝ) / ((n : ℝ) + 1)) * (((2 ^ n - k : ℕ) : ℝ) / (Q : ℝ)) := by
        gcongr
        exact (mul_le_mul_of_nonneg_left hQ_inv (by norm_num)).trans hfrac
      have hsimp :
          (ε / 4) * (9 / 10) * ((9 / 10) * ((32 * Real.exp 1 / ε) * (2 : ℝ) ^ (ε * (n : ℝ)))) =
          (162 / 25 : ℝ) * (Real.exp 1 * (2 : ℝ) ^ (ε * (n : ℝ))) := by
        field_simp [hε_pos.ne']
        ring
      have hcoef : (6 : ℝ) * (Real.exp 1 * (2 : ℝ) ^ (ε * (n : ℝ))) ≤
          (162 / 25 : ℝ) * (Real.exp 1 * (2 : ℝ) ^ (ε * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith
    have hx₂_ge_ten : 10 ≤ x₂ := by linarith
    have hx₂Q : x₂ * (Q : ℝ) = (ε / 4) * ((n : ℝ) / ((n : ℝ) + 1)) * ((2 ^ n - k : ℕ) : ℝ) := by
      dsimp only [x₂]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hQ_pos.ne', hn1]
    set r₂ : ℕ := ⌊x₂⌋₊
    have hr₂_le : (r₂ : ℝ) ≤ x₂ := Nat.floor_le hx₂_nonneg
    have hr₂_gt : x₂ - 1 < (r₂ : ℝ) := by linarith [Nat.lt_floor_add_one x₂]
    have hr₂_ge_4e : 4 * Real.exp 1 * (2 : ℝ) ^ (ε * (n : ℝ)) ≤ (r₂ : ℝ) := by linarith
    set r : ℕ := min r₁ r₂
    have hr_ge_4e : 4 * Real.exp 1 * (2 : ℝ) ^ (ε * (n : ℝ)) ≤ (r : ℝ) := by
      rcases le_total r₁ r₂ with h | h
      · simpa only [r, min_eq_left h] using hr₁_ge_4e
      · simpa only [r, min_eq_right h] using hr₂_ge_4e
    have hr_pos : 1 ≤ r := by
      have : (1 : ℝ) ≤ (r : ℝ) := by linarith
      exact_mod_cast this
    have hr_mul_le : r * k ≤ 2 ^ n :=
      (Nat.mul_le_mul_right k (min_le_left r₁ r₂)).trans hr₁_mul_le
    have hfin := finite_lower_bound_simplified hk_pos hkN hr_pos hr_mul_le advice alg halg
    have hlog_ge : ε * (n : ℝ) ≤ Real.logb 2 ((r : ℝ) / (4 * Real.exp 1)) :=
      eps_mul_le_logb_div_four_exp hr_ge_4e
    have hcase2_le :
        ((Q : ℝ) * (r : ℝ) / ((2 ^ n - k : ℕ) : ℝ)) * ((n : ℝ) + 1) ≤ ε * (n : ℝ) / 4 := by
      have hNk_pos : (0 : ℝ) < ((2 ^ n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkN
      have hr_le_x₂ : (r : ℝ) ≤ x₂ := by
        have : (r : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast min_le_right r₁ r₂
        linarith
      calc ((Q : ℝ) * (r : ℝ) / ((2 ^ n - k : ℕ) : ℝ)) * ((n : ℝ) + 1)
          ≤ ((Q : ℝ) * x₂ / ((2 ^ n - k : ℕ) : ℝ)) * ((n : ℝ) + 1) := by gcongr
        _ = ε * (n : ℝ) / 4 := by
            rw [mul_comm (Q : ℝ) x₂, hx₂Q]
            have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hNk_pos.ne', hn1]
    have hbracket : (3 / 4 : ℝ) * (ε * (n : ℝ)) ≤
        Real.logb 2 ((r : ℝ) / (4 * Real.exp 1)) -
          ((Q : ℝ) * (r : ℝ) / ((2 ^ n - k : ℕ) : ℝ)) * ((n : ℝ) + 1) := by
      linarith
    have hS_ge : (r : ℝ) * (k : ℝ) * ((3 / 4 : ℝ) * (ε * (n : ℝ))) ≤ (S : ℝ) + 1 := by
      have hmul : (r : ℝ) * (k : ℝ) * ((3 / 4 : ℝ) * (ε * (n : ℝ))) ≤
          ((r * k : ℕ) : ℝ) *
            (Real.logb 2 ((r : ℝ) / (4 * Real.exp 1)) -
              ((Q : ℝ) * (r : ℝ) / ((2 ^ n - k : ℕ) : ℝ)) * ((n : ℝ) + 1)) := by
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left hbracket (by positivity)
      linarith
    rcases le_total r₁ r₂ with hle | hle
    · left
      have hr_eq : r = r₁ := min_eq_left hle
      rw [hr_eq] at hS_ge
      have hmul := mul_le_mul_of_nonneg_right hr₁_mul_k_ge
        (by positivity : 0 ≤ (3 / 4 : ℝ) * (ε * (n : ℝ)))
      linarith
    · right
      refine ⟨hQ_pos_nat, ?_⟩
      have hr_eq : r = r₂ := min_eq_right hle
      rw [hr_eq] at hS_ge
      have hr₂_ge_frac : (9 / 10 : ℝ) * x₂ ≤ (r₂ : ℝ) := by linarith
      have hr₂Q : (9 / 10 : ℝ) * ((ε / 4) * (9 / 10) * ((9 / 10) * (2 : ℝ) ^ n)) ≤
          (r₂ : ℝ) * (Q : ℝ) := by
        have h1 : (9 / 10 : ℝ) * (x₂ * (Q : ℝ)) ≤ (r₂ : ℝ) * (Q : ℝ) := by
          have := mul_le_mul_of_nonneg_right hr₂_ge_frac hQ_pos.le
          linarith
        have h2 : (ε / 4) * (9 / 10) * ((9 / 10) * (2 : ℝ) ^ n) ≤ x₂ * (Q : ℝ) := by
          rw [hx₂Q]
          gcongr
        linarith
      have hmul := mul_le_mul_of_nonneg_right hS_ge hQ_pos.le
      have hfinal : (ε ^ 2 / 8) * (k : ℝ) * (n : ℝ) * (2 : ℝ) ^ n ≤
          (r₂ : ℝ) * (Q : ℝ) * ((k : ℝ) * ((3 / 4 : ℝ) * (ε * (n : ℝ)))) := by
        have h1 := mul_le_mul_of_nonneg_right hr₂Q
          (by positivity : 0 ≤ (k : ℝ) * ((3 / 4 : ℝ) * (ε * (n : ℝ))))
        have hcoef : (ε ^ 2 / 8) * (k : ℝ) * (n : ℝ) * (2 : ℝ) ^ n ≤
            (9 / 10 : ℝ) * ((ε / 4) * (9 / 10) * ((9 / 10) * (2 : ℝ) ^ n)) *
              ((k : ℝ) * ((3 / 4 : ℝ) * (ε * (n : ℝ)))) := by
          have h2 : (1 / 8 : ℝ) * (ε ^ 2 * (k : ℝ) * (n : ℝ) * (2 : ℝ) ^ n) ≤
              (2187 / 16000 : ℝ) * (ε ^ 2 * (k : ℝ) * (n : ℝ) * (2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          linarith
        linarith
      linarith

/-! ### Part 3: Black-box permutation-oracle circuits and zero-log-loss lower bound -/

/-- Embed a query tree of depth `q₁` into any larger query budget `q₂ ≥ q₁`. -/
@[expose] def QueryTree.weaken {N : ℕ} {α : Type} :
    {q₁ q₂ : ℕ} → QueryTree N α q₁ → q₁ ≤ q₂ → QueryTree N α q₂
  | _, _, .ret val, _ => .ret val
  | _ + 1, _ + 1, .query x next, h =>
      .query x fun y => (next y).weaken (Nat.le_of_succ_le_succ h)

/-- Weakening the query budget of a query tree does not change its evaluation. -/
@[simp] theorem QueryTree.eval_weaken {N : ℕ} {α : Type} {q₁ q₂ : ℕ}
    (t : QueryTree N α q₁) (h : q₁ ≤ q₂) (π : Fin N → Fin N) :
    (t.weaken h).eval π = t.eval π := by
  induction t generalizing q₂ with
  | ret _ => simp only [QueryTree.weaken, QueryTree.eval]
  | query x next ih =>
      cases q₂ with
      | zero => omega
      | succ q₂ => exact ih (π x) (Nat.le_of_succ_le_succ h)

/-- One topologically ordered step in an `n`-bit permutation-oracle circuit with `w` previously
defined wires: either a De Morgan gate (`Boolean.Op`, adding 1 wire) or a black-box `n`-to-`n`
permutation oracle gate (adding `n` wires simultaneously). -/
inductive OracleStep (n w : ℕ) where
  /-- A De Morgan Boolean gate (`const`, `not`, `and`, `or`) of arity 0, 1, or 2. -/
  | gate (op : Boolean.Op) (args : Fin (Boolean.signature.Arity op) → Fin w)
  /-- A black-box `n`-to-`n` permutation oracle call. -/
  | oracle (args : Fin n → Fin w)

/-- Number of new wires introduced by one step (`1` for a De Morgan gate, `n` for an oracle
call). -/
@[expose] def OracleStep.width {n w : ℕ} : OracleStep n w → ℕ
  | .gate _ _ => 1
  | .oracle _ => n

/-- Evaluate one step against an oracle `π : BitString n → BitString n`, appending its output
wire(s) to the existing `w` wire values. -/
@[expose] def OracleStep.eval {n w : ℕ} (π : BitString n → BitString n)
    (vals : Fin w → Bool) : (step : OracleStep n w) → Fin (w + step.width) → Bool
  | .gate op args =>
      Fin.append vals (fun _ : Fin 1 => Boolean.interpretation op (vals ∘ args))
  | .oracle args =>
      Fin.append vals (π (vals ∘ args))

/-- A topologically ordered sequence of De Morgan gates and black-box `n`-bit oracle calls,
starting from `w₀` available wires and ending with `w` total wires. -/
inductive OracleProgram (n : ℕ) : ℕ → ℕ → Type where
  | nil {w : ℕ} : OracleProgram n w w
  | cons {w₀ w : ℕ} (step : OracleStep n w₀)
      (rest : OracleProgram n (w₀ + step.width) w) : OracleProgram n w₀ w

/-- Number of De Morgan Boolean gates in an oracle program. -/
@[expose] def OracleProgram.gateCount {n : ℕ} : {w₀ w : ℕ} → OracleProgram n w₀ w → ℕ
  | _, _, .nil => 0
  | _, _, .cons (.gate _ _) rest => rest.gateCount + 1
  | _, _, .cons (.oracle _) rest => rest.gateCount

/-- Number of black-box `n`-bit permutation oracle calls in an oracle program. -/
@[expose] def OracleProgram.oracleCount {n : ℕ} : {w₀ w : ℕ} → OracleProgram n w₀ w → ℕ
  | _, _, .nil => 0
  | _, _, .cons (.gate _ _) rest => rest.oracleCount
  | _, _, .cons (.oracle _) rest => rest.oracleCount + 1

/-- Evaluate an oracle program from initial wire values `vals : Fin w₀ → Bool`. -/
@[expose] def OracleProgram.eval {n : ℕ} (π : BitString n → BitString n) :
    {w₀ w : ℕ} → OracleProgram n w₀ w → (Fin w₀ → Bool) → (Fin w → Bool)
  | _, _, .nil, vals => vals
  | _, _, .cons step rest, vals => rest.eval π (step.eval π vals)

/-- Exact total wire count of an oracle program: initial wires plus 1 per De Morgan gate plus `n`
per oracle call. -/
theorem OracleProgram.totalWires_eq {n w₀ w : ℕ} (p : OracleProgram n w₀ w) :
    w = w₀ + p.gateCount + p.oracleCount * n := by
  induction p with
  | nil =>
      simp only [OracleProgram.gateCount, OracleProgram.oracleCount, Nat.zero_mul, Nat.add_zero]
  | cons step rest ih =>
      cases step with
      | gate op args =>
          simp only [OracleStep.width, OracleProgram.gateCount, OracleProgram.oracleCount] at ih ⊢
          omega
      | oracle args =>
          simp only [OracleStep.width, OracleProgram.gateCount, OracleProgram.oracleCount] at ih ⊢
          rw [Nat.add_mul, Nat.one_mul]
          omega

/-- An oracle program never reduces the number of wires. -/
theorem OracleProgram.le_totalWires {n w₀ w : ℕ} (p : OracleProgram n w₀ w) : w₀ ≤ w := by
  have := p.totalWires_eq
  omega

/-- Initial wires retain their values after evaluating an oracle program. -/
theorem OracleProgram.eval_castLE {n w₀ w : ℕ} (p : OracleProgram n w₀ w)
    (π : BitString n → BitString n) (vals : Fin w₀ → Bool) (i : Fin w₀) :
    p.eval π vals (Fin.castLE p.le_totalWires i) = vals i := by
  induction p with
  | nil => rfl
  | cons step rest ih =>
      simp only [OracleProgram.eval]
      have hidx : Fin.castLE (OracleProgram.cons step rest).le_totalWires i =
          Fin.castLE rest.le_totalWires (Fin.castAdd step.width i) := Fin.ext rfl
      rw [hidx, ih]
      cases step with
      | gate op args => exact Fin.append_left vals _ i
      | oracle args => exact Fin.append_left vals _ i

/-- A non-uniform De Morgan circuit augmented with black-box `n`-to-`n` permutation oracle gates,
mapping `k` blocks of `n` input bits to `k` blocks of `n` output bits. -/
structure PermOracleCircuit (n k : ℕ) where
  /-- Total number of wires (`k * n` inputs plus all gate and oracle outputs). -/
  totalWires : ℕ
  /-- Topologically ordered sequence of De Morgan gates and `n`-bit oracle calls. -/
  program : OracleProgram n (k * n) totalWires
  /-- Wire index for each of the `k * n` output bits. -/
  outputs : Fin (k * n) → Fin totalWires

/-- Number of De Morgan Boolean gates (`const`, `not`, `and`, `or`) in `c`. -/
@[expose] def PermOracleCircuit.gateCount {n k : ℕ} (c : PermOracleCircuit n k) : ℕ :=
  c.program.gateCount

/-- Number of black-box `n`-bit permutation oracle calls in `c`. -/
@[expose] def PermOracleCircuit.oracleCount {n k : ℕ} (c : PermOracleCircuit n k) : ℕ :=
  c.program.oracleCount

/-- Weighted cost of `c`: `1` per De Morgan gate plus `s` per `n`-bit oracle call. -/
@[expose] def PermOracleCircuit.cost {n k : ℕ} (c : PermOracleCircuit n k) (s : ℕ) : ℕ :=
  c.gateCount + c.oracleCount * s

/-- Evaluate `c` with permutation oracle `π : BitString n → BitString n` on input
`x : BitString (k * n)`. -/
@[expose] def PermOracleCircuit.eval {n k : ℕ} (c : PermOracleCircuit n k)
    (π : BitString n → BitString n) (x : BitString (k * n)) : BitString (k * n) :=
  fun i => c.program.eval π x (c.outputs i)

/-- Iterating a permutation `π` of `BitString n` `(2^n)! - 1` times yields its inverse `π.symm`. -/
theorem perm_bitString_iterate_factorial_sub_one {n : ℕ} (π : Equiv.Perm (BitString n)) :
    (π : BitString n → BitString n)^[(2 ^ n).factorial - 1] = π.symm := by
  funext x
  have h := congrFun (Function.injective_iff_iterate_factorial_card_eq_id.mp π.injective)
    (π.symm x)
  rw [BitString.card] at h
  rwa [← Nat.sub_add_cancel (Nat.factorial_pos (2 ^ n)), Function.iterate_succ_apply,
    π.apply_symm_apply] at h

/-- Bitwise complement `x ↦ !x` as an involution in `Equiv.Perm (BitString n)`. -/
@[expose] def bitFlipPerm (n : ℕ) : Equiv.Perm (BitString n) where
  toFun x i := !x i
  invFun x i := !x i
  left_inv x := funext fun i => Bool.not_not (x i)
  right_inv x := funext fun i => Bool.not_not (x i)

/-- Any `PermOracleCircuit n k` computing batched inversion on the single permutation
`π(x) = x ⊕ 1^n` must have at least `k * n` non-input wires:
`k * n ≤ c.gateCount + c.oracleCount * n`. Hence `k * n ≤ c.cost s` whenever `n ≤ s`. -/
theorem permOracleCircuit_wires_ge_mul_of_bitFlip {n k : ℕ} (c : PermOracleCircuit n k)
    (hc : ∀ x : BitString (k * n),
      c.eval (bitFlipPerm n) x =
        blockMap (bitFlipPerm n : BitString n → BitString n)^[(2 ^ n).factorial - 1] k x) :
    k * n ≤ c.gateCount + c.oracleCount * n := by
  have heval_not : ∀ (x : BitString (k * n)) (i : Fin (k * n)),
      c.eval (bitFlipPerm n) x i = !x i := by
    intro x i
    rw [hc x, perm_bitString_iterate_factorial_sub_one]
    change (!(x (finProdFinEquiv ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2)))) = !x i
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  have hout_ge : ∀ i : Fin (k * n), k * n ≤ (c.outputs i).val := by
    intro i
    by_contra hlt
    have hlt' : (c.outputs i).val < k * n := Nat.lt_of_not_ge hlt
    let j : Fin (k * n) := ⟨(c.outputs i).val, hlt'⟩
    have hwire : c.outputs i = Fin.castLE c.program.le_totalWires j := Fin.ext rfl
    have h0 := heval_not (fun _ => false) i
    simp only [PermOracleCircuit.eval, hwire, OracleProgram.eval_castLE, Bool.not_false] at h0
    exact Bool.false_ne_true h0
  have hout_inj : Function.Injective c.outputs := by
    intro i₁ i₂ heq
    let x : BitString (k * n) := fun j => decide (j = i₁)
    have h1 := heval_not x i₁
    have h2 := heval_not x i₂
    have hsame : c.eval (bitFlipPerm n) x i₁ = c.eval (bitFlipPerm n) x i₂ := by
      simp only [PermOracleCircuit.eval, heq]
    have hnot_eq : (!x i₁) = (!x i₂) := h1.symm.trans (hsame.trans h2)
    have hx_eq : x i₁ = x i₂ := Bool.not_inj hnot_eq
    simp only [x, decide_true, true_eq_decide_iff] at hx_eq
    exact hx_eq.symm
  have htw : c.totalWires = k * n + c.gateCount + c.oracleCount * n := c.program.totalWires_eq
  let f : Fin (k * n) → Fin (c.gateCount + c.oracleCount * n) :=
    fun i => ⟨(c.outputs i).val - k * n, by have := (c.outputs i).isLt; have := hout_ge i; omega⟩
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    have hval : (c.outputs i₁).val - k * n = (c.outputs i₂).val - k * n := congrArg Fin.val heq
    have h1 := hout_ge i₁
    have h2 := hout_ge i₂
    exact hout_inj (Fin.ext (by omega))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj

/-- If a `PermOracleCircuit n k` computes batched permutation inversion for every permutation
`π : Equiv.Perm (BitString n)`, then `k * n ≤ c.gateCount + c.oracleCount * n` (and hence
`k * n ≤ c.cost s` whenever `n ≤ s`). -/
theorem permOracleCircuit_wires_ge_mul {n k : ℕ} (c : PermOracleCircuit n k)
    (hc : ∀ π : Equiv.Perm (BitString n), ∀ x : BitString (k * n),
      c.eval π x = blockMap (π : BitString n → BitString n)^[(2 ^ n).factorial - 1] k x) :
    k * n ≤ c.gateCount + c.oracleCount * n :=
  permOracleCircuit_wires_ge_mul_of_bitFlip c (hc (bitFlipPerm n))

section CircuitEncodingAndCompilation

/-- Bijective numbering of the 5 De Morgan operations into `Fin 5`. -/
private def opToFin : Boolean.Op → Fin 5
  | .const false => 0
  | .const true => 1
  | .not => 2
  | .and => 3
  | .or => 4

private theorem opToFin_injective : Function.Injective opToFin := by
  intro a b h
  cases a with
  | const va =>
      cases va <;> cases b with
      | const vb => cases vb <;> first | rfl | cases h
      | not => cases h
      | and => cases h
      | or => cases h
  | not =>
      cases b with
      | const vb => cases vb <;> cases h
      | not => rfl
      | and => cases h
      | or => cases h
  | and =>
      cases b with
      | const vb => cases vb <;> cases h
      | not => cases h
      | and => rfl
      | or => cases h
  | or =>
      cases b with
      | const vb => cases vb <;> cases h
      | not => cases h
      | and => cases h
      | or => rfl

/-- Fixed-width encoding of a tuple of `d` wire indices in `Fin w` (embedded into `Fin W`). -/
private def encodeWires {W w : ℕ} (hw : w ≤ W) : {d : ℕ} → (Fin d → Fin w) → List Bool
  | 0, _ => []
  | d + 1, args =>
      Cslib.BitString.finIdxBits W (Fin.castLE hw (args 0)) ++
        encodeWires hw (fun j : Fin d => args j.succ)

private theorem length_encodeWires {W w : ℕ} (hw : w ≤ W) {d : ℕ} (args : Fin d → Fin w) :
    (encodeWires hw args).length = d * Nat.clog 2 W := by
  induction d with
  | zero => simp only [encodeWires, List.length_nil, Nat.zero_mul]
  | succ d ih =>
      simp only [encodeWires, List.length_append, Cslib.BitString.length_finIdxBits, ih]
      ring

private theorem encodeWires_inj_of_append {W w : ℕ} (hw : w ≤ W) {d : ℕ}
    {args₁ args₂ : Fin d → Fin w} {t₁ t₂ : List Bool}
    (h : encodeWires hw args₁ ++ t₁ = encodeWires hw args₂ ++ t₂) :
    args₁ = args₂ ∧ t₁ = t₂ := by
  induction d with
  | zero =>
      simp only [encodeWires, List.nil_append] at h
      exact ⟨funext fun i => Fin.elim0 i, h⟩
  | succ d ih =>
      simp only [encodeWires, List.append_assoc] at h
      have hlen : (Cslib.BitString.finIdxBits W (Fin.castLE hw (args₁ 0))).length =
          (Cslib.BitString.finIdxBits W (Fin.castLE hw (args₂ 0))).length := by
        simp only [Cslib.BitString.length_finIdxBits]
      obtain ⟨hhead, htail⟩ := List.append_inj h hlen
      have h0 : args₁ 0 = args₂ 0 :=
        Fin.castLE_injective hw (Cslib.BitString.finIdxBits_injective W hhead)
      obtain ⟨hrest, ht⟩ := ih htail
      refine ⟨funext fun i => Fin.cases h0 (fun j => congrFun hrest j) i, ht⟩

/-- Prefix-free encoding of an `OracleProgram n w₀ w` with all wire indices bounded by `W`. -/
private def encodeProgram {n W : ℕ} :
    {w₀ w : ℕ} → w ≤ W → OracleProgram n w₀ w → List Bool
  | _, _, _, .nil => [false]
  | _, _, hw, .cons (.gate op args) rest =>
      let hw₀ : _ ≤ W :=
        le_trans (Nat.le_add_right _ (OracleStep.width (.gate op args)))
          (le_trans rest.le_totalWires hw)
      true :: false :: Cslib.BitString.finIdxBits 5 (opToFin op) ++
        encodeWires hw₀ args ++ encodeProgram hw rest
  | _, _, hw, .cons (.oracle args) rest =>
      let hw₀ : _ ≤ W :=
        le_trans (Nat.le_add_right _ (OracleStep.width (.oracle args)))
          (le_trans rest.le_totalWires hw)
      true :: true :: encodeWires hw₀ args ++ encodeProgram hw rest

private theorem encodeProgram_eq_of_append {n W w₀ : ℕ} :
    ∀ {w₁ : ℕ} (hw₁ : w₁ ≤ W) (p₁ : OracleProgram n w₀ w₁)
      {w₂ : ℕ} (hw₂ : w₂ ≤ W) (p₂ : OracleProgram n w₀ w₂)
      {t₁ t₂ : List Bool},
      encodeProgram hw₁ p₁ ++ t₁ = encodeProgram hw₂ p₂ ++ t₂ →
      w₁ = w₂ ∧ HEq p₁ p₂ ∧ t₁ = t₂
  | _, _, .nil, _, _, .nil, _, _, heq => by
      simp only [encodeProgram, List.cons_append, List.nil_append] at heq
      exact ⟨rfl, HEq.rfl, (List.cons.inj heq).2⟩
  | _, _, .nil, _, _, .cons (.gate _ _) _, _, _, heq => by
      simp only [encodeProgram, List.cons_append, List.nil_append] at heq
      exact False.elim (Bool.false_ne_true (List.cons.inj heq).1)
  | _, _, .nil, _, _, .cons (.oracle _) _, _, _, heq => by
      simp only [encodeProgram, List.cons_append, List.nil_append] at heq
      exact False.elim (Bool.false_ne_true (List.cons.inj heq).1)
  | _, _, .cons (.gate _ _) _, _, _, .nil, _, _, heq => by
      simp only [encodeProgram, List.cons_append, List.nil_append] at heq
      exact False.elim (Bool.false_ne_true (List.cons.inj heq).1.symm)
  | _, _, .cons (.oracle _) _, _, _, .nil, _, _, heq => by
      simp only [encodeProgram, List.cons_append, List.nil_append] at heq
      exact False.elim (Bool.false_ne_true (List.cons.inj heq).1.symm)
  | _, _, .cons (.gate _ _) _, _, _, .cons (.oracle _) _, _, _, heq => by
      simp only [encodeProgram, List.append_assoc, List.cons_append] at heq
      exact False.elim (Bool.false_ne_true (List.cons.inj (List.cons.inj heq).2).1)
  | _, _, .cons (.oracle _) _, _, _, .cons (.gate _ _) _, _, _, heq => by
      simp only [encodeProgram, List.append_assoc, List.cons_append] at heq
      exact False.elim (Bool.false_ne_true (List.cons.inj (List.cons.inj heq).2).1.symm)
  | _, hw₁, .cons (.gate op₁ args₁) rest₁, _, hw₂, .cons (.gate op₂ args₂) rest₂, _, _, heq => by
      simp only [encodeProgram, List.append_assoc, List.cons_append] at heq
      have heq' := (List.cons.inj (List.cons.inj heq).2).2
      have hlen_op : (Cslib.BitString.finIdxBits 5 (opToFin op₁)).length =
          (Cslib.BitString.finIdxBits 5 (opToFin op₂)).length := by
        simp only [Cslib.BitString.length_finIdxBits]
      obtain ⟨hop_bits, hrest1⟩ := List.append_inj heq' hlen_op
      have hop : op₁ = op₂ := opToFin_injective (Cslib.BitString.finIdxBits_injective 5 hop_bits)
      subst hop
      obtain ⟨hargs, hrest2⟩ := encodeWires_inj_of_append _ hrest1
      subst hargs
      obtain ⟨hw_eq, hrest_heq, ht⟩ := encodeProgram_eq_of_append hw₁ rest₁ hw₂ rest₂ hrest2
      subst hw_eq
      obtain rfl := eq_of_heq hrest_heq
      exact ⟨rfl, HEq.rfl, ht⟩
  | _, hw₁, .cons (.oracle args₁) rest₁, _, hw₂, .cons (.oracle args₂) rest₂, _, _, heq => by
      simp only [encodeProgram, List.append_assoc, List.cons_append] at heq
      have heq' := (List.cons.inj (List.cons.inj heq).2).2
      obtain ⟨hargs, hrest2⟩ := encodeWires_inj_of_append _ heq'
      subst hargs
      obtain ⟨hw_eq, hrest_heq, ht⟩ := encodeProgram_eq_of_append hw₁ rest₁ hw₂ rest₂ hrest2
      subst hw_eq
      obtain rfl := eq_of_heq hrest_heq
      exact ⟨rfl, HEq.rfl, ht⟩

private theorem length_encodeProgram_le {n w₀ w : ℕ} (hw : w ≤ 2 ^ (3 * n))
    (p : OracleProgram n w₀ w) :
    (encodeProgram hw p).length ≤
      p.gateCount * (6 * n + 5) + p.oracleCount * (3 * n * n + 2) + 1 := by
  have hclogW : Nat.clog 2 (2 ^ (3 * n)) = 3 * n := Nat.clog_pow 2 (3 * n) (by norm_num)
  have hclog5 : Nat.clog 2 5 = 3 := by decide
  induction p with
  | nil =>
      simp only [encodeProgram, List.length_singleton, OracleProgram.gateCount,
        OracleProgram.oracleCount, Nat.zero_mul, Nat.add_zero, le_refl]
  | cons step rest ih =>
      cases step with
      | gate op args =>
          have harity : Boolean.signature.Arity op ≤ 2 := by
            cases op <;> simp
          have hlen_step :
              (encodeProgram hw (.cons (.gate op args) rest)).length =
                2 + 3 + Boolean.signature.Arity op * (3 * n) + (encodeProgram hw rest).length := by
            simp only [encodeProgram, List.length_append, List.length_cons,
              Cslib.BitString.length_finIdxBits, length_encodeWires, hclogW, hclog5]
          simp only [OracleProgram.gateCount, OracleProgram.oracleCount]
          have harity_mul : Boolean.signature.Arity op * (3 * n) ≤ 6 * n := by
            calc Boolean.signature.Arity op * (3 * n)
                ≤ 2 * (3 * n) := Nat.mul_le_mul_right (3 * n) harity
              _ = 6 * n := by ring
          have hih := ih hw
          rw [hlen_step, Nat.add_mul, Nat.one_mul]
          omega
      | oracle args =>
          have hlen_step :
              (encodeProgram hw (.cons (.oracle args) rest)).length =
                2 + n * (3 * n) + (encodeProgram hw rest).length := by
            simp only [encodeProgram, List.length_append, List.length_cons,
              length_encodeWires, hclogW]
            omega
          simp only [OracleProgram.gateCount, OracleProgram.oracleCount]
          have hih := ih hw
          have hmul : n * (3 * n) = 3 * n * n := by ring
          rw [hlen_step, hmul, Nat.add_mul, Nat.one_mul]
          omega

/-- Raw prefix-free bitstring encoding of a `PermOracleCircuit n k` (program + all `k * n` output
wire pointers). -/
private def encodeCircuitRaw {n k : ℕ} (c : PermOracleCircuit n k)
    (hw : c.totalWires ≤ 2 ^ (3 * n)) : List Bool :=
  encodeProgram hw c.program ++ encodeWires hw c.outputs

private theorem totalWires_le_two_pow_three_mul {n k s G : ℕ}
    (hn : 1 ≤ n) (hs : n ≤ s) (hknG : k * n ≤ G) (hG_le : G ≤ 2 ^ (2 * n))
    (c : PermOracleCircuit n k) (hc : c.cost s ≤ G) :
    c.totalWires ≤ 2 ^ (3 * n) := by
  have htw : c.totalWires = k * n + c.gateCount + c.oracleCount * n := c.program.totalWires_eq
  have hcost_n : c.gateCount + c.oracleCount * n ≤ G :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left c.oracleCount hs) c.gateCount).trans hc
  have h2G : c.totalWires ≤ 2 * G := by omega
  calc c.totalWires ≤ 2 * G := h2G
    _ ≤ 2 * 2 ^ (2 * n) := Nat.mul_le_mul_left 2 hG_le
    _ = 2 ^ (2 * n + 1) := by rw [pow_succ']
    _ ≤ 2 ^ (3 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem length_encodeCircuitRaw_le {n k s G : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hs : n ≤ s) (hknG : k * n ≤ G) (hG_le : G ≤ 2 ^ (2 * n))
    (c : PermOracleCircuit n k) (hc : c.cost s ≤ G) :
    (encodeCircuitRaw c (totalWires_le_two_pow_three_mul hn hs hknG hG_le c hc)).length ≤
      18 * G * n := by
  have hw := totalWires_le_two_pow_three_mul hn hs hknG hG_le c hc
  have hclogW : Nat.clog 2 (2 ^ (3 * n)) = 3 * n := Nat.clog_pow 2 (3 * n) (by norm_num)
  have hprog := length_encodeProgram_le hw c.program
  have hout : (encodeWires hw c.outputs).length = (k * n) * (3 * n) := by
    rw [length_encodeWires, hclogW]
  have hG_ge1 : 1 ≤ G := le_trans (Nat.mul_le_mul hk hn) hknG
  have h1 : 6 * n + 5 ≤ 11 * n := by omega
  have h2 : 3 * n * n + 2 ≤ 11 * n * s := by
    have hns : n * n ≤ n * s := Nat.mul_le_mul_left n hs
    have hn2 : 2 ≤ 2 * (n * n) := by
      have : 1 ≤ n * n := Nat.mul_le_mul hn hn
      omega
    nlinarith
  have h3 : c.gateCount * (6 * n + 5) + c.oracleCount * (3 * n * n + 2) ≤ 11 * G * n := by
    calc c.gateCount * (6 * n + 5) + c.oracleCount * (3 * n * n + 2)
        ≤ c.gateCount * (11 * n) + c.oracleCount * (11 * n * s) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
      _ = (c.gateCount + c.oracleCount * s) * (11 * n) := by ring
      _ ≤ G * (11 * n) := Nat.mul_le_mul_right (11 * n) hc
      _ = 11 * G * n := by ring
  have h4 : (k * n) * (3 * n) ≤ 3 * G * n := by
    calc (k * n) * (3 * n) ≤ G * (3 * n) := Nat.mul_le_mul_right (3 * n) hknG
      _ = 3 * G * n := by ring
  have h5 : 1 ≤ G * n := Nat.mul_le_mul hG_ge1 hn
  simp only [encodeCircuitRaw, List.length_append, hout]
  calc (encodeProgram hw c.program).length + (k * n) * (3 * n)
      ≤ (c.gateCount * (6 * n + 5) + c.oracleCount * (3 * n * n + 2) + 1) + (k * n) * (3 * n) :=
        Nat.add_le_add_right hprog _
    _ ≤ (11 * G * n + G * n) + 3 * G * n := by linarith
    _ ≤ 18 * G * n := by linarith

/-- Padded fixed-width `BitString (18 * G * n)` encoding of a `PermOracleCircuit n k`. -/
private def encodeCircuitBits {n k G : ℕ} (c : PermOracleCircuit n k)
    (hw : c.totalWires ≤ 2 ^ (3 * n)) : BitString (18 * G * n) :=
  fun i =>
    if h : i.val < (encodeCircuitRaw c hw).length then (encodeCircuitRaw c hw)[i.val] else false

private theorem ofFn_encodeCircuitBits {n k G : ℕ} (c : PermOracleCircuit n k)
    (hw : c.totalWires ≤ 2 ^ (3 * n)) (hlen : (encodeCircuitRaw c hw).length ≤ 18 * G * n) :
    List.ofFn (encodeCircuitBits (G := G) c hw) =
      encodeCircuitRaw c hw ++
        List.replicate (18 * G * n - (encodeCircuitRaw c hw).length) false := by
  refine List.ext_getElem ?_ ?_
  · simp only [List.length_ofFn, List.length_append, List.length_replicate]
    omega
  · intro i h₁ h₂
    simp only [List.getElem_ofFn, encodeCircuitBits]
    by_cases hi : i < (encodeCircuitRaw c hw).length
    · simp only [hi, ↓reduceDIte, List.getElem_append_left hi]
    · have hi' : (encodeCircuitRaw c hw).length ≤ i := Nat.le_of_not_lt hi
      simp only [hi, ↓reduceDIte, List.getElem_append_right hi', List.getElem_replicate]

private theorem encodeCircuitBits_injective {n k G : ℕ}
    {c₁ c₂ : PermOracleCircuit n k}
    {hw₁ : c₁.totalWires ≤ 2 ^ (3 * n)} {hw₂ : c₂.totalWires ≤ 2 ^ (3 * n)}
    (hlen₁ : (encodeCircuitRaw c₁ hw₁).length ≤ 18 * G * n)
    (hlen₂ : (encodeCircuitRaw c₂ hw₂).length ≤ 18 * G * n)
    (heq : encodeCircuitBits (G := G) c₁ hw₁ = encodeCircuitBits (G := G) c₂ hw₂) :
    c₁ = c₂ := by
  have hlist : List.ofFn (encodeCircuitBits (G := G) c₁ hw₁) =
      List.ofFn (encodeCircuitBits (G := G) c₂ hw₂) := congrArg List.ofFn heq
  rw [ofFn_encodeCircuitBits c₁ hw₁ hlen₁, ofFn_encodeCircuitBits c₂ hw₂ hlen₂] at hlist
  simp only [encodeCircuitRaw, List.append_assoc] at hlist
  obtain ⟨htw, hprog_heq, htail⟩ :=
    encodeProgram_eq_of_append hw₁ c₁.program hw₂ c₂.program hlist
  cases c₁ with
  | mk w₁ p₁ out₁ =>
      cases c₂ with
      | mk w₂ p₂ out₂ =>
          dsimp only at htw hprog_heq htail
          subst htw
          obtain rfl := eq_of_heq hprog_heq
          obtain ⟨hout, _⟩ := encodeWires_inj_of_append hw₁ htail
          subst hout
          rfl

/-- Compile an `OracleProgram` into a deterministic `QueryTree` on `Fin (2 ^ n)` with exact
query depth `p.oracleCount`. -/
private def OracleProgram.toQueryTree {n : ℕ} {α : Type} :
    {w₀ w : ℕ} → (p : OracleProgram n w₀ w) → (Fin w₀ → Bool) → ((Fin w → Bool) → α) →
      QueryTree (2 ^ n) α p.oracleCount
  | _, _, .nil, vals, finish => .ret (finish vals)
  | _, _, .cons (.gate op args) rest, vals, finish =>
      rest.toQueryTree
        (Fin.append vals (fun _ : Fin 1 => Boolean.interpretation op (vals ∘ args)))
        finish
  | _, _, .cons (.oracle args) rest, vals, finish =>
      .query (BitString.equivFin n (vals ∘ args)) fun y =>
        rest.toQueryTree (Fin.append vals ((BitString.equivFin n).symm y)) finish

private theorem OracleProgram.eval_toQueryTree {n : ℕ} {α : Type} {w₀ w : ℕ}
    (p : OracleProgram n w₀ w) (vals : Fin w₀ → Bool) (finish : (Fin w → Bool) → α)
    (π : Fin (2 ^ n) → Fin (2 ^ n)) :
    (p.toQueryTree vals finish).eval π =
      finish (p.eval (fun u => (BitString.equivFin n).symm (π (BitString.equivFin n u))) vals) := by
  induction p with
  | nil => rfl
  | cons step rest ih =>
      cases step with
      | gate op args =>
          exact ih _ finish
      | oracle args =>
          exact ih _ finish

/-- Compile a `PermOracleCircuit n k` with `c.oracleCount ≤ Q` and a `k`-tuple
`B : Fin k ↪ Fin (2 ^ n)` into a depth-`Q` `QueryTree` returning `Fin k → Fin (2 ^ n)`. -/
private def PermOracleCircuit.toQueryTree {n k Q : ℕ} (c : PermOracleCircuit n k)
    (hcQ : c.program.oracleCount ≤ Q) (B : Fin k ↪ Fin (2 ^ n)) :
    QueryTree (2 ^ n) (Fin k → Fin (2 ^ n)) Q :=
  let init : BitString (k * n) :=
    BitString.blocksEquiv.symm fun j => (BitString.equivFin n).symm (B j)
  let finish : (Fin c.totalWires → Bool) → (Fin k → Fin (2 ^ n)) :=
    fun wires j => BitString.equivFin n (BitString.block (fun i => wires (c.outputs i)) j)
  (c.program.toQueryTree init finish).weaken hcQ

private theorem PermOracleCircuit.eval_toQueryTree {n k Q : ℕ} (c : PermOracleCircuit n k)
    (hcQ : c.program.oracleCount ≤ Q) (π : Equiv.Perm (Fin (2 ^ n)))
    (hc_correct : ∀ x : BitString (k * n),
      c.eval ((BitString.equivFin n).symm ∘ π ∘ BitString.equivFin n) x =
        blockMap (((BitString.equivFin n).trans π).trans (BitString.equivFin n).symm :
          BitString n → BitString n)^[(2 ^ n).factorial - 1] k x)
    (B : Fin k ↪ Fin (2 ^ n)) (j : Fin k) :
    (c.toQueryTree hcQ B).eval π j = π.symm (B j) := by
  let π_bs : Equiv.Perm (BitString n) :=
    ((BitString.equivFin n).trans π).trans (BitString.equivFin n).symm
  dsimp only [PermOracleCircuit.toQueryTree]
  rw [QueryTree.eval_weaken, OracleProgram.eval_toQueryTree]
  change BitString.equivFin n
      (BitString.block (c.eval ((BitString.equivFin n).symm ∘ π ∘ BitString.equivFin n)
        (BitString.blocksEquiv.symm fun j' => (BitString.equivFin n).symm (B j'))) j) =
    π.symm (B j)
  rw [hc_correct, perm_bitString_iterate_factorial_sub_one π_bs, block_blockMap,
    BitString.block_blocksEquiv_symm]
  simp only [π_bs, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

end CircuitEncodingAndCompilation

/-- **Theorem 4 (Part 3, exact zero-log-loss black-box oracle circuit lower bound)**:
For every `0 < ε < 1 / 4`, every `n` with `2^(ε * n) ≥ 32 * e / ε`, every `1 ≤ k ≤ 2^((1 - 2ε) n)`,
and every oracle gate cost `s ≥ n`, if for every permutation `π : Equiv.Perm (BitString n)` there
exists a non-uniform De Morgan + permutation-oracle circuit `c : PermOracleCircuit n k` of total
weighted cost `c.cost s ≤ G` computing `blockMap π^[(2^n)! - 1] k`, then
`G ≥ (ε / 100) * min (2^n) (√(k * s * 2^n))`. -/
theorem permOracleCircuit_batch_inversion_lower_bound {n k s G : ℕ} {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4)
    (hn_large : 32 * Real.exp 1 / ε ≤ (2 : ℝ) ^ (ε * (n : ℝ)))
    (hk_pos : 1 ≤ k) (hk_le : (k : ℝ) ≤ (2 : ℝ) ^ ((1 - 2 * ε) * (n : ℝ)))
    (hs : n ≤ s)
    (hcircuit : ∀ π : Equiv.Perm (BitString n), ∃ c : PermOracleCircuit n k,
      c.cost s ≤ G ∧
      ∀ x : BitString (k * n),
        c.eval π x = blockMap (π : BitString n → BitString n)^[(2 ^ n).factorial - 1] k x) :
    (ε / 100) * min ((2 : ℝ) ^ n) (Real.sqrt ((k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n)) ≤ (G : ℝ) := by
  classical
  have he_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  obtain ⟨h2en_gt, hεn_gt, hn_ge⟩ := large_n_bounds_of_eps hε_pos hε_lt hn_large
  have hn_gt : (32 : ℝ) < (n : ℝ) := by
    have : (33 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    linarith
  have hn_pos_nat : 1 ≤ n := by omega
  have hs_pos_nat : 1 ≤ s := le_trans hn_pos_nat hs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos_nat
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  -- Use `π(x) = x ⊕ 1^n` to establish `k * n ≤ G`.
  have hknG : k * n ≤ G := by
    obtain ⟨c_flip, hc_cost, hc_eval⟩ := hcircuit (bitFlipPerm n)
    have hwires := permOracleCircuit_wires_ge_mul_of_bitFlip c_flip hc_eval
    have hle : c_flip.gateCount + c_flip.oracleCount * n ≤ c_flip.cost s :=
      Nat.add_le_add_left (Nat.mul_le_mul_left c_flip.oracleCount hs) c_flip.gateCount
    exact hwires.trans (hle.trans hc_cost)
  have hG_pos_nat : 1 ≤ G := le_trans (Nat.mul_le_mul hk_pos hn_pos_nat) hknG
  -- Case 1: `G > 2 ^ (2 * n)` immediately exceeds `(ε / 100) * 2 ^ n`.
  by_cases hG_huge : 2 ^ (2 * n) < G
  · have hG_ge : (2 : ℝ) ^ n ≤ (G : ℝ) := by
      have hnat : 2 ^ n ≤ G := (Nat.pow_le_pow_right (by norm_num) (by omega : n ≤ 2 * n)).trans
        hG_huge.le
      exact_mod_cast hnat
    have h1 : (ε / 100) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n := by
      have : ε / 100 ≤ 1 := by linarith
      calc (ε / 100) * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right this h2n_pos.le
        _ = (2 : ℝ) ^ n := one_mul _
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans (h1.trans hG_ge)
  -- Case 2: `G ≤ 2 ^ (2 * n)`.
  · have hG_le : G ≤ 2 ^ (2 * n) := Nat.le_of_not_lt hG_huge
    set S : ℕ := 18 * G * n
    set Q : ℕ := G / s
    have hQs_le_G : (Q : ℝ) * (s : ℝ) ≤ (G : ℝ) := by
      have hnat : Q * s ≤ G := Nat.div_mul_le_self G s
      exact_mod_cast hnat
    have hQ_le_div : (Q : ℝ) ≤ (G : ℝ) / (s : ℝ) := (le_div_iff₀ hs_pos).mpr hQs_le_G
    -- Split on whether `Q` exceeds the tradeoff ceiling `(ε / (32 * e)) * 2 ^ ((1 - ε) * n)`.
    by_cases hQ_high : (ε / (32 * Real.exp 1)) * (2 : ℝ) ^ ((1 - ε) * (n : ℝ)) < (Q : ℝ)
    · have hG_gt :
          (ε / (32 * Real.exp 1)) * ((s : ℝ) * (2 : ℝ) ^ ((1 - ε) * (n : ℝ))) ≤ (G : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hQ_high.le hs_pos.le
        linarith
      have hsqrt_le : Real.sqrt ((k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n) ≤
          (s : ℝ) * (2 : ℝ) ^ ((1 - ε) * (n : ℝ)) := by
        rw [Real.sqrt_le_left (by positivity)]
        have hpow : ((2 : ℝ) ^ ((1 - ε) * (n : ℝ))) ^ 2 =
            (2 : ℝ) ^ n * (2 : ℝ) ^ ((1 - 2 * ε) * (n : ℝ)) := by
          rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          ring
        have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos_nat
        have hks : (k : ℝ) ≤ (s : ℝ) * (2 : ℝ) ^ ((1 - 2 * ε) * (n : ℝ)) := by
          calc (k : ℝ) ≤ (2 : ℝ) ^ ((1 - 2 * ε) * (n : ℝ)) := hk_le
            _ = 1 * (2 : ℝ) ^ ((1 - 2 * ε) * (n : ℝ)) := (one_mul _).symm
            _ ≤ (s : ℝ) * (2 : ℝ) ^ ((1 - 2 * ε) * (n : ℝ)) :=
                mul_le_mul_of_nonneg_right hs_ge1 (by positivity)
        calc (k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n
            ≤ ((s : ℝ) * (2 : ℝ) ^ ((1 - 2 * ε) * (n : ℝ))) * ((s : ℝ) * (2 : ℝ) ^ n) := by
              have := mul_le_mul_of_nonneg_right hks (by positivity : 0 ≤ (s : ℝ) * (2 : ℝ) ^ n)
              linarith
          _ = (s : ℝ) ^ 2 * ((2 : ℝ) ^ n * (2 : ℝ) ^ ((1 - 2 * ε) * (n : ℝ))) := by ring
          _ = ((s : ℝ) * (2 : ℝ) ^ ((1 - ε) * (n : ℝ))) ^ 2 := by rw [← hpow]; ring
      have hconst : ε / 100 ≤ ε / (32 * Real.exp 1) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 100) (by positivity)]
        have : 32 * Real.exp 1 ≤ 100 := by linarith
        exact mul_le_mul_of_nonneg_left this hε_pos.le
      have h1 : (ε / 100) * Real.sqrt ((k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n) ≤ (G : ℝ) := by
        calc (ε / 100) * Real.sqrt ((k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n)
            ≤ (ε / (32 * Real.exp 1)) * ((s : ℝ) * (2 : ℝ) ^ ((1 - ε) * (n : ℝ))) :=
              mul_le_mul hconst hsqrt_le (Real.sqrt_nonneg _) (by positivity)
          _ ≤ (G : ℝ) := hG_gt
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans h1
    -- Subcase 2b: `Q ≤ (ε / (32 * e)) * 2^((1 - ε) n)` — encode circuits and invoke Part 2.
    · have hQ_le : (Q : ℝ) ≤ (ε / (32 * Real.exp 1)) * (2 : ℝ) ^ ((1 - ε) * (n : ℝ)) :=
        le_of_not_gt hQ_high
      -- Pick a witness circuit `circ π` for each `π : Equiv.Perm (Fin (2 ^ n))`.
      let liftPerm : Equiv.Perm (Fin (2 ^ n)) → Equiv.Perm (BitString n) :=
        fun π => ((BitString.equivFin n).trans π).trans (BitString.equivFin n).symm
      let circ : Equiv.Perm (Fin (2 ^ n)) → PermOracleCircuit n k :=
        fun π => Classical.choose (hcircuit (liftPerm π))
      have hcirc_cost : ∀ π, (circ π).cost s ≤ G :=
        fun π => (Classical.choose_spec (hcircuit (liftPerm π))).1
      have hcirc_eval : ∀ π x, (circ π).eval (liftPerm π) x =
          blockMap (liftPerm π : BitString n → BitString n)^[(2 ^ n).factorial - 1] k x :=
        fun π => (Classical.choose_spec (hcircuit (liftPerm π))).2
      have hcirc_wires : ∀ π, (circ π).totalWires ≤ 2 ^ (3 * n) :=
        fun π => totalWires_le_two_pow_three_mul hn_pos_nat hs hknG hG_le (circ π) (hcirc_cost π)
      have hcirc_len : ∀ π, (encodeCircuitRaw (circ π) (hcirc_wires π)).length ≤ S :=
        fun π => length_encodeCircuitRaw_le hn_pos_nat hk_pos hs hknG hG_le (circ π) (hcirc_cost π)
      have hcirc_Q : ∀ π, (circ π).oracleCount ≤ Q := by
        intro π
        exact (Nat.le_div_iff_mul_le hs_pos_nat).mpr
          ((Nat.le_add_left ((circ π).oracleCount * s) (circ π).gateCount).trans (hcirc_cost π))
      let advice : Equiv.Perm (Fin (2 ^ n)) → BitString S :=
        fun π => encodeCircuitBits (G := G) (circ π) (hcirc_wires π)
      let alg : BitString S → (Fin k ↪ Fin (2 ^ n)) → QueryTree (2 ^ n) (Fin k → Fin (2 ^ n)) Q :=
        fun a B =>
          if h : ∃ c : PermOracleCircuit n k, ∃ hc : c.cost s ≤ G,
              encodeCircuitBits (G := G) c
                (totalWires_le_two_pow_three_mul hn_pos_nat hs hknG hG_le c hc) = a then
            let c := Classical.choose h
            have hc : c.cost s ≤ G := (Classical.choose_spec h).1
            have hcQ : c.oracleCount ≤ Q :=
              (Nat.le_div_iff_mul_le hs_pos_nat).mpr
                ((Nat.le_add_left (c.oracleCount * s) c.gateCount).trans hc)
            c.toQueryTree hcQ B
          else
            .ret fun _ => ⟨0, Nat.two_pow_pos n⟩
      have halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j) := by
        intro π B j
        have hex : ∃ c : PermOracleCircuit n k, ∃ hc : c.cost s ≤ G,
            encodeCircuitBits (G := G) c
              (totalWires_le_two_pow_three_mul hn_pos_nat hs hknG hG_le c hc) = advice π :=
          ⟨circ π, hcirc_cost π, rfl⟩
        simp only [alg, hex, ↓reduceDIte]
        set c := Classical.choose hex
        have hc : c.cost s ≤ G := (Classical.choose_spec hex).1
        have hcode : encodeCircuitBits (G := G) c
            (totalWires_le_two_pow_three_mul hn_pos_nat hs hknG hG_le c hc) = advice π :=
          (Classical.choose_spec hex).2
        have hce : c = circ π := encodeCircuitBits_injective
          (length_encodeCircuitRaw_le hn_pos_nat hk_pos hs hknG hG_le c hc)
          (hcirc_len π) hcode
        have hceval : ∀ x : BitString (k * n),
            c.eval ((BitString.equivFin n).symm ∘ π ∘ BitString.equivFin n) x =
              blockMap (liftPerm π : BitString n → BitString n)^[(2 ^ n).factorial - 1] k x := by
          rw [hce]
          exact hcirc_eval π
        exact c.eval_toQueryTree _ π hceval B j
      have htrade := oracle_batch_inversion_tradeoff hε_pos hε_lt hn_large hk_pos hk_le hQ_le
        advice alg halg
      have hS1_le : (S : ℝ) + 1 ≤ (75 / 4 : ℝ) * (G : ℝ) * (n : ℝ) := by
        have hS_real : (S : ℝ) = 18 * (G : ℝ) * (n : ℝ) := by exact_mod_cast rfl
        have hGn : (2 : ℝ) ≤ (G : ℝ) * (n : ℝ) := by
          have : 2 ≤ G * n := by
            have := Nat.mul_le_mul hG_pos_nat hn_ge
            omega
          exact_mod_cast this
        linarith
      rcases htrade with h1 | ⟨_, h2⟩
      · have hG_ge : (ε / 100) * (2 : ℝ) ^ n ≤ (G : ℝ) := by
          have hmul : (3 * ε / 16) * (2 : ℝ) ^ n * (n : ℝ) ≤
              (75 / 4 : ℝ) * (G : ℝ) * (n : ℝ) := by linarith
          have hdiv := le_of_mul_le_mul_right hmul hn_pos
          linarith
        exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans hG_ge
      · have hG_sq : ((ε / 100) * Real.sqrt ((k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n)) ^ 2 ≤
            (G : ℝ) ^ 2 := by
          have hprod : ((S : ℝ) + 1) * (Q : ℝ) ≤
              ((75 / 4 : ℝ) * (G : ℝ) * (n : ℝ)) * ((G : ℝ) / (s : ℝ)) :=
            mul_le_mul hS1_le hQ_le_div (Nat.cast_nonneg Q) (by positivity)
          have hcomb : (ε ^ 2 / 8) * (k : ℝ) * (2 : ℝ) ^ n * (n : ℝ) ≤
              ((75 / 4 : ℝ) * (G : ℝ) * ((G : ℝ) / (s : ℝ))) * (n : ℝ) := by linarith
          have hno_n := le_of_mul_le_mul_right hcomb hn_pos
          have hmul_s := mul_le_mul_of_nonneg_right hno_n hs_pos.le
          have hrhs : (75 / 4 : ℝ) * (G : ℝ) * ((G : ℝ) / (s : ℝ)) * (s : ℝ) =
              (75 / 4 : ℝ) * (G : ℝ) ^ 2 := by
            field_simp [hs_pos.ne']
          rw [hrhs] at hmul_s
          have hsqrt_sq : (Real.sqrt ((k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n)) ^ 2 =
              (k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n := Real.sq_sqrt (by positivity)
          rw [mul_pow, hsqrt_sq]
          have hlhs : (ε / 100) ^ 2 * ((k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n) =
              (1 / 10000 : ℝ) * (ε ^ 2 * (k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n) := by ring
          have hle_G2 :
              (1 / 150 : ℝ) * (ε ^ 2 * (k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n) ≤ (G : ℝ) ^ 2 := by
            linarith
          have h10000 : (1 / 10000 : ℝ) * (ε ^ 2 * (k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n) ≤
              (1 / 150 : ℝ) * (ε ^ 2 * (k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          linarith
        have hG_ge : (ε / 100) * Real.sqrt ((k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n) ≤ (G : ℝ) := by
          nlinarith [sq_nonneg ((G : ℝ) - (ε / 100) * Real.sqrt ((k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n)),
            Nat.cast_nonneg (α := ℝ) G, Real.sqrt_nonneg ((k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n)]
        exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans hG_ge

end Cslib.Circuits.Boolean.Iteration
