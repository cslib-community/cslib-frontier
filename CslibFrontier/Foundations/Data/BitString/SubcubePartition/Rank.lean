/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Crossing
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Tactic.NormNum

/-!
# The number of distinct patterns in a subcube partition

Give a row weight equal to the number of inputs that it covers. Read each fixed bit as its
sign and each free bit as zero. The signed coordinate columns, together with the constant
column, are orthogonal. For each edge of a matching we add the product of the two endpoint
columns after removing its components along them. The resulting columns remain orthogonal
and depend only on the retained pattern.

## Main results

* `IsPartition.sum_prod_sign_eq_zero` proves cancellation for every nonempty square-free
  product of columns.
* `IsPartition.rank_le` bounds the number of retained coordinates plus the size of any
  matching on them, plus one, by the number of distinct patterns.
* `IsPartition.card_le_pow_of_support_card_le` bounds the number of cells in terms of their
  maximum codimension. `IsPartition.clog_le_of_support_card_le` and
  `IsPartition.clog_le_of_matching_of_support_card_le` bound that maximum from below.
-/

namespace Cslib.BitString.SubcubePartition

open Finset

variable {ι : Type*} {P : Finset (PartialAssignment ι)}

section Cancellation

variable [Fintype ι]

/-- Sum a product of one-bit factors on the cube by splitting it into the partition cells. -/
private theorem sum_prod_cells (h : IsPartition P) (f : ι → Bool → ℝ) :
    (∑ ρ ∈ P, ∏ i, ∑ b : Bool, if ∀ v, ρ i = some v → b = v then f i b else 0) =
      ∏ i, ∑ b, f i b := by
  classical
  simp_rw [Fintype.prod_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨ρ, ⟨hρ, ha⟩, hu⟩ := h x
  rw [sum_eq_single_of_mem ρ hρ]
  · exact prod_congr rfl fun i _ => ite_eq_left (ha i)
  · intro τ hτ hne
    have hbad : ¬τ.Agrees x := fun ht => hne (hu τ ⟨hτ, ht⟩)
    obtain ⟨i, hi⟩ := not_forall.mp hbad
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- Every nonempty product of distinct signed coordinates has weighted sum zero over a
partition. Free coordinates contribute zero and a row is counted once per input it covers. -/
public theorem IsPartition.sum_prod_sign_eq_zero (h : IsPartition P) {s : Finset ι}
    (hs : s.Nonempty) :
    ∑ ρ ∈ P, (2 : ℝ) ^ ρ.free.card * ∏ i ∈ s, ((ρ i).map signVal).getD 0 = 0 := by
  classical
  let f (i : ι) (b : Bool) : ℝ := if i ∈ s then signVal b else 1
  have bit (ρ : PartialAssignment ι) (i : ι) :
      (∑ b : Bool, if ∀ v, ρ i = some v → b = v then f i b else 0) =
        (if i ∈ ρ.free then 2 else 1) * (if i ∈ s then ((ρ i).map signVal).getD 0 else 1) := by
    by_cases hi : i ∈ s <;> rcases hρ : ρ i with _ | (_ | _) <;>
      simp [f, hi, hρ, one_add_one_eq_two]
  have he := sum_prod_cells h f
  simp only [bit, prod_mul_distrib, prod_ite_mem_eq, prod_const] at he
  rw [he]
  obtain ⟨i, hi⟩ := hs
  exact prod_eq_zero (mem_univ i) (by simp [f, hi])

end Cancellation

section Orthogonality

variable {α β : Type*} (μ : (α → ℝ) →ₗ[ℝ] ℝ) (X Y : α → ℝ)

/-- Remove the two endpoint components of a product of orthogonal columns. -/
private noncomputable def residual : α → ℝ :=
  X * Y - ((μ (X * Y * X) / μ (X * X)) • X + (μ (X * Y * Y) / μ (Y * Y)) • Y)

private theorem residual_comm : residual μ X Y = residual μ Y X := by
  rw [residual, residual, mul_comm X Y, add_comm]

private theorem residual_mul_left (hxy : μ (X * Y) = 0) (hx : μ (X * X) ≠ 0) :
    μ (residual μ X Y * X) = 0 := by
  simp [residual, sub_mul, add_mul, mul_comm Y X, hxy, div_mul_cancel₀ _ hx]

/-- If the product were in the plane of the two columns with a nonzero coefficient on
`X`, then `X` would vanish wherever `Y` vanishes. In that case `X * Y * Y = X`, forcing
the coefficient on `Y` to vanish. -/
private theorem residual_ne_zero (hx : μ X = 0) (hy : ∀ z, Y z ≠ 0 → Y z * Y z = 1)
    (hxy : ∀ a : ℝ, X * Y ≠ a • X) (hyx : ∀ b : ℝ, X * Y ≠ b • Y) :
    residual μ X Y ≠ 0 := by
  intro heq
  let a := μ (X * Y * X) / μ (X * X)
  let b := μ (X * Y * Y) / μ (Y * Y)
  have he : X * Y = a • X + b • Y := sub_eq_zero.mp heq
  have ha : a ≠ 0 := fun h => hyx b (by simpa [h] using he)
  have hxyy : X * Y * Y = X := by
    funext z
    by_cases hz : Y z = 0
    · have h : X z = 0 := by simpa [hz, ha] using (congrFun he z).symm
      simp [hz, h]
    · simp [mul_assoc, hy z hz]
  have hb : b = 0 := by simp [b, hxyy, hx]
  exact hxy a (by simpa [hb] using he)

variable {μ} {C : β → α → ℝ}
  (hm : ∀ s : Finset β, s.Nonempty → μ (∏ i ∈ s, C i) = 0)

include hm in
private theorem pair_zero {i j : β} (hij : i ≠ j) : μ (C i * C j) = 0 := by
  classical
  simpa only [prod_pair hij] using hm {i, j} (by simp)

include hm in
private theorem residual_mul_prod {i j : β} (hij : i ≠ j) (s : Finset β)
    (hi : i ∉ s) (hj : j ∉ s) :
    μ (residual μ (C i) (C j) * ∏ k ∈ s, C k) = 0 := by
  classical
  have h (k : β) (hk : k ∉ s) : μ (C k * ∏ v ∈ s, C v) = 0 := by
    simpa only [prod_insert hk] using hm (insert k s) (insert_nonempty _ _)
  have hi' : i ∉ insert j s := by simp [hij, hi]
  have h' := hm (insert i (insert j s)) (insert_nonempty _ _)
  rw [prod_insert hi', prod_insert hj, ← mul_assoc] at h'
  simp [residual, sub_mul, add_mul, h', h i hi, h j hj]

include hm in
private theorem residual_mul_column (hn : ∀ i, μ (C i * C i) ≠ 0) {i j : β}
    (hij : i ≠ j) (k : β) : μ (residual μ (C i) (C j) * C k) = 0 := by
  rcases eq_or_ne k i with rfl | hi
  · exact residual_mul_left _ _ _ (pair_zero hm hij) (hn _)
  rcases eq_or_ne k j with rfl | hj
  · rw [residual_comm]
    exact residual_mul_left _ _ _ (pair_zero hm hij.symm) (hn _)
  simpa using residual_mul_prod hm hij {k} (by simp [hi.symm]) (by simp [hj.symm])

end Orthogonality

/-- Each disjoint pair whose residual is nonzero contributes one more independent column. -/
private theorem rank_le_of_moments {α β E : Type*} [Fintype α] [Nonempty α] [Fintype β]
    [Fintype E] (μ : (α → ℝ) →ₗ[ℝ] ℝ) (C : β → α → ℝ) (u v : E → β)
    (hn : ∀ X, X ≠ 0 → μ (X * X) ≠ 0)
    (hm : ∀ s : Finset β, s.Nonempty → μ (∏ i ∈ s, C i) = 0)
    (hc : ∀ i, C i ≠ 0) (he : ∀ e, u e ≠ v e)
    (hd : ∀ e f, e ≠ f → u e ∉ ({u f, v f} : Set β) ∧ v e ∉ ({u f, v f} : Set β))
    (hr : ∀ e, residual μ (C (u e)) (C (v e)) ≠ 0) :
    1 + Fintype.card β + Fintype.card E ≤ Fintype.card α := by
  classical
  let R e := residual μ (C (u e)) (C (v e))
  have h₁ (i : β) : μ (C i) = 0 := by simpa using hm {i} (singleton_nonempty _)
  have h₂ (e : E) : μ (R e) = 0 := by
    simpa [R] using residual_mul_prod hm (he e) ∅ (by simp) (by simp)
  have h₃ (e : E) (i : β) : μ (R e * C i) = 0 :=
    residual_mul_column hm (fun j => hn _ (hc j)) (he e) i
  have h₄ (e f : E) (hef : e ≠ f) : μ (R e * R f) = 0 := by
    obtain ⟨hu, hv⟩ := hd e f hef
    have h : μ (R e * (C (u f) * C (v f))) = 0 := by
      rw [← prod_pair (he f)]
      exact residual_mul_prod hm (he e) _ (by simpa using hu) (by simpa using hv)
    change μ (R e * residual μ (C (u f)) (C (v f))) = 0
    simp [residual, mul_sub, mul_add, h, h₃]
  let w : Unit ⊕ β ⊕ E → α → ℝ := Sum.elim (fun _ => 1) (Sum.elim C R)
  have hw : LinearIndependent ℝ w := by
    refine LinearMap.linearIndependent_of_isOrthoᵢ
      (B := (LinearMap.mul ℝ (α → ℝ)).compr₂ μ) ?_ ?_
    · rw [LinearMap.isOrthoᵢ_def]
      intro a b hab
      change μ (w a * w b) = 0
      rcases a with ⟨⟩ | i | e <;> rcases b with ⟨⟩ | j | f
      · exact (hab rfl).elim
      · simpa [w] using h₁ j
      · simpa [w] using h₂ f
      · simpa [w] using h₁ i
      · exact pair_zero hm (show i ≠ j by simpa using hab)
      · rw [mul_comm]
        exact h₃ f i
      · simpa [w] using h₂ e
      · exact h₃ e j
      · exact h₄ e f (by simpa using hab)
    · intro a
      change μ (w a * w a) ≠ 0
      apply hn
      rcases a with ⟨⟩ | i | e
      · exact one_ne_zero
      · exact hc i
      · exact hr e
  simpa only [Fintype.card_sum, Fintype.card_unit, add_assoc] using
    (Pi.basisFun ℝ α).card_le_card_of_linearIndependent hw

section Patterns

/-- No two different rows coalesce when all coordinates are retained. -/
@[simp] public theorem patterns_card_univ (P : Finset (PartialAssignment ι)) :
    (patterns P Set.univ).card = P.card := by
  classical
  rw [patterns, card_image_of_injective]
  intro ρ τ he
  funext i
  exact congrFun he ⟨i, Set.mem_univ i⟩

variable {U : Set ι}

open Classical in
/-- The pattern in the projection corresponding to a given row. -/
private noncomputable def patternOf (U : Set ι) (ρ : P) : patterns P U :=
  ⟨fun i => ρ.val i, mem_image_of_mem _ ρ.property⟩

private theorem patternOf_surjective (U : Set ι) :
    Function.Surjective (patternOf U (P := P)) := by
  classical
  intro p
  obtain ⟨ρ, hρ, he⟩ := mem_image.mp p.property
  exact ⟨⟨ρ, hρ⟩, Subtype.ext he⟩

/-- Read a projected coordinate by its sign, with a zero for a free coordinate. -/
@[expose] public noncomputable def column (P : Finset (PartialAssignment ι)) (i : U)
    (p : patterns P U) : ℝ :=
  ((p.val i).map signVal).getD 0

private theorem sign_injective :
    Function.Injective (fun o : Option Bool => (o.map signVal).getD 0) := by
  rintro (_ | (_ | _)) (_ | (_ | _)) <;> norm_num

private theorem column_mul_ne_smul {i j : U} (hij : (crossingGraph P).Adj i j)
    (a : ℝ) : column P i * column P j ≠ a • column P i := by
  intro he
  have fixed (ρ : PartialAssignment ι) (hρ : ρ ∈ P) (hi : ρ i ≠ none) :
      column P j (patternOf U ⟨ρ, hρ⟩) = a := by
    let p := patternOf U (P := P) ⟨ρ, hρ⟩
    have hv : column P i p ≠ 0 := sign_injective.ne hi
    apply mul_left_cancel₀ hv
    exact (congrFun he p).trans (mul_comm a _)
  obtain ⟨_, ⟨ρ, hρ, hi, hj⟩, hn, _⟩ := hij
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hj
  apply hn
  refine ⟨b, fun τ hτ ht => ?_⟩
  rw [← hb]
  exact sign_injective ((fixed τ hτ ht).trans (fixed ρ hρ hi).symm)

variable [Fintype ι]

/-- Sum a function on patterns, counting each row according to its volume. -/
public noncomputable def mass (P : Finset (PartialAssignment ι)) (U : Set ι) :
    (patterns P U → ℝ) →ₗ[ℝ] ℝ :=
  ∑ ρ : P, (2 : ℝ) ^ ρ.val.free.card • LinearMap.proj (patternOf U ρ)

/-- The weighted sum of squares of a nonzero function on patterns is nonzero. -/
public theorem mass_mul_self_ne_zero (f : patterns P U → ℝ) (hf : f ≠ 0) :
    mass P U (f * f) ≠ 0 := by
  classical
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hf
  obtain ⟨ρ, hp'⟩ := patternOf_surjective U p
  simp only [mass, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, Pi.mul_apply]
  apply ne_of_gt
  refine sum_pos' (fun _ _ => mul_nonneg (pow_nonneg zero_le_two _) (mul_self_nonneg _))
    ⟨ρ, mem_univ _, mul_pos (pow_pos zero_lt_two _) ?_⟩
  rw [hp']
  exact mul_self_pos.mpr hp

/-- A nonempty product of distinct projected columns has weighted sum zero. -/
public theorem mass_prod_column (h : IsPartition P) (s : Finset U) (hs : s.Nonempty) :
    mass P U (∏ i ∈ s, column P i) = 0 := by
  classical
  have hs' : (s.map (Function.Embedding.subtype (· ∈ U))).Nonempty := hs.map
  have he := h.sum_prod_sign_eq_zero hs'
  rw [← sum_attach P] at he
  simp only [mass, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, Finset.prod_apply]
  simp only [prod_map] at he
  exact he

end Patterns

/-- Retaining a set `U` of coordinates of a tight partition leaves at least one pattern for
the constant column, one per retained coordinate and one per edge of any matching on `U`
in the crossing graph. -/
public theorem IsPartition.rank_le [Finite ι] (h : IsPartition P) (ht : Tight P)
    (U : Set ι) (M : (crossingGraph P).Subgraph) (hm : M.IsMatching)
    (hU : M.verts ⊆ U) : 1 + U.ncard + M.edgeSet.ncard ≤ (patterns P U).card := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨ρ, ⟨hρ, _⟩, _⟩ := h (fun _ => false)
  have : Nonempty (patterns P U) := ⟨patternOf U ⟨ρ, hρ⟩⟩
  have endpoints (e : M.edgeSet) : ∃ i j : U, M.Adj i j ∧ s(i.val, j.val) = e.val := by
    rcases e with ⟨⟨i, j⟩, he⟩
    have hij : M.Adj i j := he
    exact ⟨⟨i, hU hij.fst_mem⟩, ⟨j, hU hij.snd_mem⟩, hij, rfl⟩
  choose u v huv he using endpoints
  rw [← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard, ← Fintype.card_coe]
  refine rank_le_of_moments (mass P U) (column P) u v mass_mul_self_ne_zero
    (mass_prod_column h) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨τ, hτ, hfix⟩ := ht i
    exact sign_injective.ne hfix (congrFun hi (patternOf U ⟨τ, hτ⟩))
  · exact fun e heq => (huv e).ne (congrArg Subtype.val heq)
  · intro e f hef
    have hd {i : U} (hi : i.val ∈ e.val) : i ∉ ({u f, v f} : Set U) := by
      intro hf
      have hj : i.val ∈ f.val := by
        rw [← he f]
        simpa [Sym2.mem_iff, Subtype.ext_iff] using hf
      obtain ⟨a, ha⟩ := hi
      obtain ⟨b, hb⟩ := hj
      have adj {k : ι} {g : M.edgeSet} (hk : s(i.val, k) = g.val) : M.Adj i k := by
        rw [← SimpleGraph.Subgraph.mem_edgeSet, hk]
        exact g.property
      have hab := hm.eq_of_adj_left (adj ha.symm) (adj hb.symm)
      subst b
      exact hef (Subtype.ext (ha.trans hb.symm))
    exact ⟨hd (by simp [← he e]), hd (by simp [← he e])⟩
  · intro e
    have ha := (huv e).adj_sub
    refine residual_ne_zero _ _ _ ?_ ?_ (column_mul_ne_smul ha) ?_
    · simpa using mass_prod_column h {u e} (singleton_nonempty _)
    · intro p hp
      cases hv : p.val (v e) <;> simp [column, hv, signVal_mul_self] at hp ⊢
    · rw [mul_comm]
      exact column_mul_ne_smul ha.symm

section Width

variable [Fintype ι] {w : ℕ}

/-- If every cell fixes at most `w` coordinates, the partition has at most `2 ^ w` cells. -/
public theorem IsPartition.card_le_pow_of_support_card_le (h : IsPartition P)
    (hw : ∀ ρ ∈ P, ρ.support.card ≤ w) : P.card ≤ 2 ^ w := by
  classical
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos (Fintype.card ι))
  calc
    _ = ∑ _ρ ∈ P, 2 ^ Fintype.card ι := by simp
    _ ≤ ∑ ρ ∈ P, 2 ^ w * 2 ^ ρ.free.card := by
      refine sum_le_sum fun ρ hρ => ?_
      have he := card_add_card_compl ρ.support
      rw [PartialAssignment.compl_support] at he
      rw [← pow_add, ← he]
      exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (hw ρ hρ) _)
    _ = _ := by rw [← mul_sum, h.volume]

/-- A matching in the crossing graph strengthens the logarithmic lower bound on the maximum
number of fixed coordinates in a tight partition. -/
public theorem IsPartition.clog_le_of_matching_of_support_card_le (h : IsPartition P)
    (ht : Tight P) (M : (crossingGraph P).Subgraph) (hm : M.IsMatching)
    (hw : ∀ ρ ∈ P, ρ.support.card ≤ w) :
    Nat.clog 2 (Fintype.card ι + 1 + M.edgeSet.ncard) ≤ w := by
  classical
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  have hp := h.rank_le ht Set.univ M hm (Set.subset_univ _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Nat.add_comm 1, patterns_card_univ] at hp
  exact hp.trans (h.card_le_pow_of_support_card_le hw)

/-- A tight partition in `n` coordinates has a cell fixing at least `⌈log₂(n + 1)⌉`
coordinates, giving an upper bound on its minimum cell dimension. -/
public theorem IsPartition.clog_le_of_support_card_le (h : IsPartition P) (ht : Tight P)
    (hw : ∀ ρ ∈ P, ρ.support.card ≤ w) : Nat.clog 2 (Fintype.card ι + 1) ≤ w := by
  have hm : (⊥ : (crossingGraph P).Subgraph).IsMatching := by
    intro v hv
    simp at hv
  simpa using h.clog_le_of_matching_of_support_card_le ht _ hm hw

end Width

end Cslib.BitString.SubcubePartition
