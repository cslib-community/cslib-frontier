/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PoorMansCat.Registers

/-!
# Internal parallel-layer and block-concatenation helpers for `PoorMansCat`

Private shared proof engine imported (non-publicly) by `PoorMansCat.Round1` and
`PoorMansCat.Round2`. Provides:

* `regEmb_surj`: canonical `(div, mod)` surjectivity of `regEmb k b`.
* `concatBlock` and its round-trip/gluing lemmas unifying data/bond and input/data splits.
* `isDisjointLayer_parallelGateLayer` and `eval_parallelGateLayer_ket_apply`: exact matrix-entry
  evaluation of a parallel layer of identical gates on pairwise-disjoint wire embeddings.
-/

public section

namespace Cslib.Quantum.PoorMansCat.Internal

open Finset Matrix

/-! ### Register-embedding surjectivity -/

/-- Every qubit in `Fin (k * b)` lies in the range of `regEmb k b`. -/
theorem regEmb_surj {k b : ℕ} (q : Fin (k * b)) :
    ∃ (i : Fin k) (t : Fin b), regEmb k b i t = q := by
  have hb : 0 < b := Nat.pos_of_ne_zero fun h =>
    Nat.not_lt_zero q.val (Nat.lt_of_lt_of_eq q.isLt (by rw [h, mul_zero]))
  refine ⟨⟨q.val / b, Nat.div_lt_of_lt_mul (mul_comm k b ▸ q.isLt)⟩,
    ⟨q.val % b, Nat.mod_lt _ hb⟩, Fin.ext ?_⟩
  simp only [regEmb_apply_val, mul_comm _ b, Nat.div_add_mod]

/-! ### Two-block bit-string concatenation -/

/-- Concatenate two bit strings on contiguous blocks of lengths `m₁` and `m₂` with `m₁ + m₂ = N`. -/
@[expose] def concatBlock {m₁ m₂ N : ℕ} (h : m₁ + m₂ = N)
    (x : Fin m₁ → Bool) (y : Fin m₂ → Bool) : Fin N → Bool :=
  fun q => if hq : q.val < m₁ then x ⟨q.val, hq⟩ else y ⟨q.val - m₁, by omega⟩

/-- Reading the left block of `concatBlock h x y` recovers `x`. -/
@[simp, scoped grind =]
theorem concatBlock_comp_left {m₁ m₂ N : ℕ} (h : m₁ + m₂ = N)
    (x : Fin m₁ → Bool) (y : Fin m₂ → Bool) :
    concatBlock h x y ∘ blockEmb 0 (by omega) = x := by
  funext i
  simp only [Function.comp_apply, concatBlock, blockEmb_apply_val, add_zero, i.isLt, ↓reduceDIte,
    Fin.eta]

/-- Reading the right block of `concatBlock h x y` recovers `y`. -/
@[simp, scoped grind =]
theorem concatBlock_comp_right {m₁ m₂ N : ℕ} (h : m₁ + m₂ = N)
    (x : Fin m₁ → Bool) (y : Fin m₂ → Bool) :
    concatBlock h x y ∘ blockEmb m₁ (by omega) = y := by
  funext j
  have hnot : ¬ (j.val + m₁ < m₁) := by omega
  simp only [Function.comp_apply, concatBlock, blockEmb_apply_val, hnot, ↓reduceDIte]
  congr 1
  exact Fin.ext (Nat.add_sub_cancel j.val m₁)

/-- Recombining the left and right blocks of `u` recovers `u`. -/
@[simp, scoped grind =]
theorem concatBlock_eta {m₁ m₂ N : ℕ} (h : m₁ + m₂ = N) (u : Fin N → Bool) :
    concatBlock h (u ∘ blockEmb 0 (by omega)) (u ∘ blockEmb m₁ (by omega)) = u := by
  funext q
  dsimp only [concatBlock]
  split_ifs with hq
  · rfl
  · simp only [Function.comp_apply]
    congr 1
    exact Fin.ext <| by
      rw [blockEmb_apply_val]
      dsimp only
      omega

/-- Two concatenated bit strings agree iff their left and right blocks agree. -/
theorem concatBlock_eq_iff {m₁ m₂ N : ℕ} (h : m₁ + m₂ = N)
    (x₁ x₂ : Fin m₁ → Bool) (y₁ y₂ : Fin m₂ → Bool) :
    concatBlock h x₁ y₁ = concatBlock h x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun heq => ⟨by rw [← concatBlock_comp_left h x₁ y₁, heq, concatBlock_comp_left],
      by rw [← concatBlock_comp_right h x₁ y₁, heq, concatBlock_comp_right]⟩,
    fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

/-- `concatBlock` coincides with nested `glue` on the two complementary blocks. -/
theorem concatBlock_eq_glue {m₁ m₂ N : ℕ} (h : m₁ + m₂ = N)
    (x : Fin m₁ → Bool) (y : Fin m₂ → Bool) :
    concatBlock h x y =
      glue (blockEmb 0 (by omega)) x (glue (blockEmb m₁ (by omega)) y (fun _ => false)) := by
  funext q
  rw [glue_blockEmb_apply, glue_blockEmb_apply]
  dsimp only [concatBlock]
  by_cases hq : q.val < m₁
  · have h1 : 0 ≤ q.val ∧ q.val < 0 + m₁ := by omega
    rw [dite_eq_left hq, dite_eq_left h1]
    simp only [Nat.sub_zero]
  · have h1 : ¬ (0 ≤ q.val ∧ q.val < 0 + m₁) := by omega
    have h2 : m₁ ≤ q.val ∧ q.val < m₁ + m₂ := by omega
    rw [dite_eq_right hq, dite_eq_right h1, dite_eq_left h2]

/-- The left and right contiguous blocks of a partition `m₁ + m₂ = N` are wire-disjoint. -/
theorem blockEmb_disjoint_split {m₁ m₂ N : ℕ} (h : m₁ + m₂ = N)
    (i : Fin m₁) (j : Fin m₂) :
    blockEmb 0 (by omega : 0 + m₁ ≤ N) i ≠ blockEmb m₁ (by omega : m₁ + m₂ ≤ N) j := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [blockEmb_apply_val, add_zero] at hv
  omega

/-- Every wire of `Fin N` belongs to either the left or the right block of a partition
`m₁ + m₂ = N`. -/
theorem blockEmb_cover_split {m₁ m₂ N : ℕ} (h : m₁ + m₂ = N) (q : Fin N) :
    (∃ i : Fin m₁, blockEmb 0 (by omega : 0 + m₁ ≤ N) i = q) ∨
      (∃ j : Fin m₂, blockEmb m₁ (by omega : m₁ + m₂ ≤ N) j = q) := by
  by_cases hq : q.val < m₁
  · exact Or.inl ⟨⟨q.val, hq⟩, Fin.ext (by simp only [blockEmb_apply_val, add_zero])⟩
  · exact Or.inr ⟨⟨q.val - m₁, by omega⟩, Fin.ext <| by
      simp only [blockEmb_apply_val]
      omega⟩

/-- Agreement off all registers embedded in the left block is equivalent to agreement on the
right block. -/
theorem off_left_regEmb_iff {n b m₂ N : ℕ} (h : n * b + m₂ = N) (u w : Fin N → Bool) :
    (∀ q, (∀ (i : Fin n) (t : Fin b),
        ((regEmb n b i).trans (blockEmb 0 (by omega : 0 + n * b ≤ N))) t ≠ q) → u q = w q) ↔
      u ∘ blockEmb (n * b) (by omega : n * b + m₂ ≤ N) =
        w ∘ blockEmb (n * b) (by omega : n * b + m₂ ≤ N) := by
  refine ⟨fun hall => funext fun r => hall _ fun i t => blockEmb_disjoint_split h _ r,
    fun hright q hq => ?_⟩
  rcases blockEmb_cover_split h q with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · obtain ⟨i, t, rfl⟩ := regEmb_surj r
    exact absurd rfl (hq i t)
  · exact congrFun hright r

/-- Agreement off all registers embedded in the right block is equivalent to agreement on the
left block. -/
theorem off_right_regEmb_iff {m₁ n b N : ℕ} (h : m₁ + n * b = N) (u w : Fin N → Bool) :
    (∀ q, (∀ (i : Fin n) (t : Fin b),
        ((regEmb n b i).trans (blockEmb m₁ (by omega : m₁ + n * b ≤ N))) t ≠ q) → u q = w q) ↔
      u ∘ blockEmb 0 (by omega : 0 + m₁ ≤ N) = w ∘ blockEmb 0 (by omega : 0 + m₁ ≤ N) := by
  refine ⟨fun hall => funext fun r => hall _ fun i t => (blockEmb_disjoint_split h r _).symm,
    fun hleft q hq => ?_⟩
  rcases blockEmb_cover_split h q with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact congrFun hleft r
  · obtain ⟨i, t, rfl⟩ := regEmb_surj r
    exact absurd rfl (hq i t)

/-! ### Parallel disjoint gate layers -/

/-- Placing a gate `G` along pairwise wire-disjoint embeddings forms an `IsDisjointLayer`. -/
theorem isDisjointLayer_parallelGateLayer {w n N : ℕ} (G : Gate w)
    (e : Fin n → Fin w ↪ Fin N)
    (hdisj : ∀ ⦃i j : Fin n⦄, i ≠ j → ∀ t₁ t₂, e i t₁ ≠ e j t₂) :
    IsDisjointLayer ((List.finRange n).map fun i => PlacedGate.mk w G (e i)) := by
  unfold IsDisjointLayer
  rw [List.pairwise_map]
  exact (List.nodup_finRange n).imp fun hne t₁ t₂ => hdisj hne t₁ t₂

/-- Exact basis-state amplitude formula for a parallel layer of identical gates `G` placed along
pairwise wire-disjoint embeddings `e : Fin n → Fin w ↪ Fin N`. -/
theorem eval_parallelGateLayer_ket_apply {w n N : ℕ} (G : Gate w)
    (e : Fin n → Fin w ↪ Fin N)
    (hdisj : ∀ ⦃i j : Fin n⦄, i ≠ j → ∀ t₁ t₂, e i t₁ ≠ e j t₂)
    (u₀ y : Fin N → Bool) :
    (Circuit.eval ((List.finRange n).map fun i => PlacedGate.mk w G (e i)) (ket u₀)).ofLp y =
      if ∀ q, (∀ i t, e i t ≠ q) → y q = u₀ q then
        ∏ i : Fin n, (G : Matrix (Fin w → Bool) (Fin w → Bool) ℂ) (y ∘ e i) (u₀ ∘ e i)
      else 0 := by
  let embs : List (Fin w ↪ Fin N) := (List.finRange n).map e
  let g₀ : Circuit w := [PlacedGate.mk w G (Function.Embedding.refl _)]
  have hcirc : ((List.finRange n).map fun i => PlacedGate.mk w G (e i)) =
      embs.flatMap (Circuit.mapWires · g₀) := by
    simp only [embs, g₀, List.flatMap_map, Circuit.mapWires_cons, Circuit.mapWires_nil,
      PlacedGate.mapWires, Function.Embedding.refl_trans]
    exact List.map_eq_flatMap
  have hpair : embs.Pairwise fun e₁ e₂ => ∀ t₁ t₂, e₁ t₁ ≠ e₂ t₂ := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange n).imp fun hne t₁ t₂ => hdisj hne t₁ t₂
  rw [hcirc, Circuit.eval_ket_apply, Circuit.matrix_flatMap_mapWires g₀ embs hpair]
  have hcond : (∀ q, (∀ f ∈ embs, ∀ t, f t ≠ q) → y q = u₀ q) ↔
      (∀ q, (∀ i t, e i t ≠ q) → y q = u₀ q) := by
    refine forall_congr' fun q => imp_congr_left ?_
    simp only [embs, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
  have hsingle (a b : Fin w → Bool) :
      (Circuit.matrix g₀ : Matrix (Fin w → Bool) (Fin w → Bool) ℂ) a b =
        (G : Matrix (Fin w → Bool) (Fin w → Bool) ℂ) a b := by
    simp only [g₀, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply,
      Function.Embedding.refl_apply, exists_eq, not_true_eq_false, IsEmpty.forall_iff,
      implies_true, ↓reduceIte, Function.Embedding.coe_refl, Function.comp_id]
  have hprod : (embs.map fun f : Fin w ↪ Fin N =>
      (Circuit.matrix g₀ : Matrix (Fin w → Bool) (Fin w → Bool) ℂ) (y ∘ ⇑f) (u₀ ∘ ⇑f)).prod =
      ∏ i : Fin n, (G : Matrix (Fin w → Bool) (Fin w → Bool) ℂ) (y ∘ ⇑(e i)) (u₀ ∘ ⇑(e i)) := by
    dsimp only [embs]
    rw [List.map_map, ← Fin.prod_ofFn, List.ofFn_eq_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    exact hsingle (y ∘ ⇑(e i)) (u₀ ∘ ⇑(e i))
  exact if_congr hcond hprod rfl

/-- Parallel layer of identical permutation gates on pairwise disjoint embeddings sends `|u₀⟩` to
`|u₁⟩` whenever `u₁` agrees with `u₀` off all embeddings and applies `σ` on each embedding. -/
theorem eval_parallelPermLayer_ket {w m N : ℕ} (σ : Equiv.Perm (Fin w → Bool))
    (e : Fin m → Fin w ↪ Fin N)
    (hdisj : ∀ ⦃i j : Fin m⦄, i ≠ j → ∀ t₁ t₂, e i t₁ ≠ e j t₂)
    (u₀ u₁ : Fin N → Bool)
    (hoff : ∀ q, (∀ i t, e i t ≠ q) → u₁ q = u₀ q)
    (hon : ∀ i, u₁ ∘ e i = σ (u₀ ∘ e i)) :
    Circuit.eval ((List.finRange m).map fun i => PlacedGate.mk w (Gate.ofPerm σ) (e i)) (ket u₀) =
      ket u₁ := by
  ext y
  rw [eval_parallelGateLayer_ket_apply (Gate.ofPerm σ) e hdisj, ket_apply]
  by_cases hy : y = u₁
  · subst hy
    simp only [ite_eq_left hoff, ↓reduceIte, Gate.ofPerm_apply,
      Finset.prod_congr rfl fun i _ => ite_eq_left (hon i), Finset.prod_const_one]
  · rw [ite_eq_right hy]
    split_ifs with h1
    · by_contra hne
      refine hy (funext fun q => ?_)
      by_cases hq : ∃ i t, e i t = q
      · obtain ⟨i, t, rfl⟩ := hq
        have hi : (Gate.ofPerm σ : Matrix _ _ ℂ) (y ∘ e i) (u₀ ∘ e i) ≠ 0 :=
          fun h0 => hne (Finset.prod_eq_zero (mem_univ i) h0)
        rw [Gate.ofPerm_apply] at hi
        have heq : y ∘ e i = σ (u₀ ∘ e i) := by
          by_contra h
          exact hi (ite_eq_right h)
        exact (congrFun heq t).trans (congrFun (hon i) t).symm
      · push Not at hq
        exact (h1 q hq).trans (hoff q hq).symm
    · rfl

end Cslib.Quantum.PoorMansCat.Internal
