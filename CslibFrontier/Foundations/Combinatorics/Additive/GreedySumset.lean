/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Additive.EllenbergGijswijtCapSetAndNaslundSawin
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.FieldTheory.Finite.Basic
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Greedy covers in terms of the size of the sumset

Pick an uncovered sum and select both endpoints of any representation. Each new
sum has no representation using a previously selected endpoint. This order
condition becomes a tricolored sum-free condition on words with fixed letter
counts. A linear map isolates at least half the target sums from all competing
pair sums. Thus the dimension used by the slice rank bound depends only on the
number of distinct sums in the power.

The estimate in terms of the pair sumset and the variable distinguished part
are original claims. The ambient-dimension cover is due to Ellenberg.

## Main results

* `Cslib.GreedySumset.length_bound` bounds ordered triples with a distinguished
  part that may vary with the index.
* `Cslib.GreedySumset.exists_cover` gives a two-sided cover satisfying the finite
  power estimate simultaneously for all powers and admissible dimensions.

## References

* [J. S. Ellenberg, *Sumsets as unions of sumsets of subsets*, Theorem 1 and
  Question 7][Ellenberg2017Sumsets]
-/

open Finset Matrix
open scoped Pointwise

namespace Cslib.GreedySumset

variable {p k : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

private theorem zero_count [DecidableEq ι] (v : ι → ZMod p) (hv : v ≠ 0) (k : ℕ) :
    #{M : Matrix (Fin k) ι (ZMod p) | M *ᵥ v = 0} * p ^ k =
      Fintype.card (Matrix (Fin k) ι (ZMod p)) := by
  let f : Matrix (Fin k) ι (ZMod p) →+ (Fin k → ZMod p) :=
    Matrix.mulVec.addMonoidHomLeft v
  have hf : Function.Surjective f := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    intro y
    refine ⟨Matrix.of fun i l => if l = j then y i / v j else 0, funext fun i => ?_⟩
    change (_ *ᵥ v) i = y i
    simp only [mulVec, dotProduct, of_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    exact div_mul_cancel₀ _ hj
  have h := AddMonoidHom.card_filter_eq_mul_card_of_surjective f hf 0
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at h
  exact h

private theorem isolate {α : Type} [Fintype α] (z : α → ι → ZMod p)
    (W : Finset (ι → ZMod p)) (hk : 2 * #W ≤ p ^ k) :
    ∃ (M : Matrix (Fin k) ι (ZMod p)) (S : Finset α), Fintype.card α ≤ 2 * #S ∧
      ∀ i ∈ S, ∀ w ∈ W, M *ᵥ w = M *ᵥ z i → w = z i := by
  classical
  let R := Matrix (Fin k) ι (ZMod p)
  let bad (i : α) : Finset R := (W.erase (z i)).biUnion fun w =>
    univ.filter fun M => M *ᵥ (w - z i) = 0
  have hbad (i : α) : 2 * #(bad i) ≤ Fintype.card R := by
    let U (w : ι → ZMod p) := univ.filter fun M : R => M *ᵥ (w - z i) = 0
    have h : #(bad i) * p ^ k ≤ #(W.erase (z i)) * Fintype.card R := by
      refine (Nat.mul_le_mul_right _ (card_biUnion_le (s := W.erase (z i)) (t := U))).trans ?_
      rw [sum_mul, sum_congr rfl (fun w hw =>
        zero_count (w - z i) (sub_ne_zero.mpr (mem_erase.mp hw).1) k), sum_const, smul_eq_mul]
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (Fact.out : p.Prime).pos k)
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left 2 h).trans ?_
    rw [← mul_assoc, mul_comm _ (p ^ k)]
    exact Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_left 2 (card_le_card (erase_subset _ _))).trans hk)
  let B (M : R) := univ.filter fun i => M ∈ bad i
  have hsum : (∑ M : R, 2 * #(B M)) ≤ Fintype.card R * Fintype.card α := by
    have h := sum_le_sum (s := univ) fun i _ => hbad i
    rw [sum_const, card_univ, smul_eq_mul, mul_comm, ← mul_sum] at h
    rw [← mul_sum]
    simp only [B, card_filter]
    rw [sum_comm]
    simpa only [sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id] using h
  obtain ⟨M, _, hm⟩ := univ.exists_min_image (fun M => 2 * #(B M)) univ_nonempty
  have h := (univ.card_nsmul_le_sum (fun M => 2 * #(B M)) _ hm).trans hsum
  rw [card_univ, smul_eq_mul] at h
  have := Nat.le_of_mul_le_mul_left h (Fintype.card_pos (α := R))
  refine ⟨M, (B M)ᶜ, by rw [card_compl]; omega, ?_⟩
  intro i hi w hw he
  by_contra hn
  exact mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr
    ⟨w, mem_erase.mpr ⟨hn, hw⟩, mem_filter.mpr ⟨mem_univ _, by rw [mulVec_sub, he, sub_self]⟩⟩⟩)

variable {m t : ℕ}

private def hist (u : Fin t → Fin m) (i : Fin m) : ℕ := #{a | u a = i}

private theorem layer {u v w : Fin t → Fin m} (hv : hist u = hist v) (hw : hist u = hist w)
    (h : ∀ i, (∀ a, u a = i → i ≤ v a ∧ i ≤ w a) ∨
      (∀ a, v a = i → i ≤ u a ∧ i ≤ w a) ∨ (∀ a, w a = i → i ≤ u a ∧ i ≤ v a)) :
    u = v ∧ v = w := by
  let S : Finset (Fin t) := {a | ¬(u a = v a ∧ v a = w a)}
  by_cases hs : S.Nonempty
  · have same (f : Fin t → Fin m) (hf : hist u = hist f) (he : ∀ a ∉ S, u a = f a) :
        S.image u = S.image f := by
      ext i
      have hc : #{a ∈ S | u a = i} = #{a ∈ S | f a = i} := by
        have hout : {a ∈ Sᶜ | u a = i} = {a ∈ Sᶜ | f a = i} :=
          filter_congr fun a ha => by rw [he a (mem_compl.mp ha)]
        have part (g : Fin t → Fin m) :
            #{a ∈ S | g a = i} + #{a ∈ Sᶜ | g a = i} = hist g i := by
          rw [← card_union_of_disjoint (disjoint_compl_right.mono
            (filter_subset _ _) (filter_subset _ _)), ← filter_union, union_compl]
          rfl
        have := part u
        rw [hout, hf] at this
        exact Nat.add_right_cancel (this.trans (part f).symm)
      rw [mem_image, mem_image, ← filter_nonempty_iff, ← filter_nonempty_iff, ← card_pos,
        ← card_pos, hc]
    have ev := same v hv (fun a ha => by
      simp only [S, mem_filter, mem_univ, true_and, not_not] at ha
      exact ha.1)
    have ew := same w hw (fun a ha => by
      simp only [S, mem_filter, mem_univ, true_and, not_not] at ha
      exact ha.1.trans ha.2)
    obtain ⟨i, hi, hmax⟩ := (S.image u).exists_max_image id (hs.image _)
    have impossible (a) (ha : a ∈ S) (hu : i ≤ u a) (hv : i ≤ v a) (hw : i ≤ w a) : False := by
      have h₁ : u a ≤ i := hmax _ (mem_image_of_mem u ha)
      have h₂ : v a ≤ i := hmax _ (ev.symm ▸ mem_image_of_mem v ha)
      have h₃ : w a ≤ i := hmax _ (ew.symm ▸ mem_image_of_mem w ha)
      exact (mem_filter.mp ha).2 (by omega)
    exfalso
    rcases h i with he | he | he
    · obtain ⟨a, ha, hu⟩ := mem_image.mp hi
      exact impossible a ha hu.ge (he a hu).1 (he a hu).2
    · obtain ⟨a, ha, hv⟩ := mem_image.mp (ev ▸ hi : i ∈ S.image v)
      exact impossible a ha (he a hv).1 hv.ge (he a hv).2
    · obtain ⟨a, ha, hw⟩ := mem_image.mp (ew ▸ hi : i ∈ S.image w)
      exact impossible a ha (he a hw).1 (he a hw).2 hw.ge
  have hall (a) : u a = v a ∧ v a = w a :=
    Classical.byContradiction fun hn => hs ⟨a, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
  exact ⟨funext fun a => (hall a).1, funext fun a => (hall a).2⟩

open Combinatorics.SliceRankMethod

omit [Fintype ι] in
private theorem compress [Finite ι] {α : Type} [Fintype α] (x y z : α → ι → ZMod p)
    (W : Finset (ι → ZMod p)) (hW : ∀ i j, x i + y j ∈ W) (hk : 2 * #W ≤ p ^ k)
    (hd : ∀ i j l, x i + y j + z l = 0 ↔ i = j ∧ j = l) :
    Fintype.card α ≤ 6 * lowDegMonomialCount p k := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨M, S, hs, hi⟩ := isolate (fun i => -z i) W hk
  let e := S.equivFin.symm
  have h := card_tricoloredSumFree_le_lowDeg p (fun i => M *ᵥ x (e i))
    (fun i => M *ᵥ y (e i)) (fun i => M *ᵥ z (e i)) (by
      intro i j l
      rw [← mulVec_add, ← mulVec_add]
      constructor
      · intro h
        rw [mulVec_add, add_eq_zero_iff_eq_neg] at h
        have he : x (e i) + y (e j) = -z (e l) :=
          hi _ (e l).property _ (hW _ _) (by rw [mulVec_neg]; exact h)
        obtain ⟨h₁, h₂⟩ := (hd (e i) (e j) (e l)).mp (add_eq_zero_iff_eq_neg.mpr he)
        exact ⟨e.injective (Subtype.ext h₁), e.injective (Subtype.ext h₂)⟩
      · rintro ⟨rfl, rfl⟩
        rw [(hd _ _ _).mpr ⟨rfl, rfl⟩, mulVec_zero])
  omega

private theorem power_bound {n : ℕ} (x y z : Fin m → Fin n → ZMod p)
    (hd : ∀ i, x i + y i + z i = 0)
    (hg : ∀ i, (∀ j l, x i + y j + z l = 0 → i ≤ j ∧ i ≤ l) ∨
      (∀ j l, x j + y i + z l = 0 → i ≤ j ∧ i ≤ l) ∨
      (∀ j l, x j + y l + z i = 0 → i ≤ j ∧ i ≤ l))
    (W : Finset (Fin n → ZMod p)) (hW : ∀ i j, x i + y j ∈ W)
    (hk : 2 * #W ^ t ≤ p ^ k) (S : Finset (Fin t → Fin m))
    (hs : ∀ u ∈ S, ∀ v ∈ S, hist u = hist v) : #S ≤ 6 * lowDegMonomialCount p k := by
  let lift (f : Fin m → Fin n → ZMod p) (u : S) (a : Fin t × Fin n) := f (u.val a.1) a.2
  let V := univ.image fun g : Fin t → W => fun a : Fin t × Fin n => (g a.1).val a.2
  have hv : #V ≤ #W ^ t := card_image_le.trans (by simp)
  rw [← Fintype.card_coe]
  refine compress (lift x) (lift y) (lift z) V ?_ ((Nat.mul_le_mul_left 2 hv).trans hk) ?_
  · intro u v
    exact mem_image.mpr ⟨fun i => ⟨_, hW (u.val i) (v.val i)⟩, mem_univ _, rfl⟩
  intro u v w
  constructor
  · intro h
    have he (a : Fin t) : x (u.val a) + y (v.val a) + z (w.val a) = 0 :=
      funext fun b => congrFun h (a, b)
    have hvw := layer (hs _ u.property _ v.property) (hs _ u.property _ w.property) (by
      intro i
      rcases hg i with hx | hy | hz
      · exact Or.inl fun a ha => hx _ _ (ha ▸ he a)
      · exact Or.inr (Or.inl fun a ha => hy _ _ (ha ▸ he a))
      · exact Or.inr (Or.inr fun a ha => hz _ _ (ha ▸ he a)))
    exact ⟨Subtype.ext hvw.1, Subtype.ext hvw.2⟩
  · rintro ⟨rfl, rfl⟩
    exact funext fun a => congrFun (hd (u.val a.1)) a.2

/-- In each zero-sum triple at least one occurrence has no solution using an earlier
occurrence from another part. Bound the length of any such sequence in terms of a
set containing the pair sums from the first two parts. Permuting the parts gives
the estimate for any of the three pair sumsets. -/
public theorem length_bound {n : ℕ} (x y z : Fin m → Fin n → ZMod p)
    (hd : ∀ i, x i + y i + z i = 0)
    (hg : ∀ i, (∀ j l, x i + y j + z l = 0 → i ≤ j ∧ i ≤ l) ∨
      (∀ j l, x j + y i + z l = 0 → i ≤ j ∧ i ≤ l) ∨
      (∀ j l, x j + y l + z i = 0 → i ≤ j ∧ i ≤ l))
    (W : Finset (Fin n → ZMod p)) (hW : ∀ i j, x i + y j ∈ W)
    (t k : ℕ) (hk : 2 * #W ^ t ≤ p ^ k) :
    m ^ t ≤ (t + 1) ^ m * (6 * lowDegMonomialCount p k) := by
  let f (u : Fin t → Fin m) (i : Fin m) : Fin (t + 1) :=
    ⟨hist u i, Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))⟩
  have h := (univ : Finset (Fin t → Fin m)).card_le_mul_card_image
    (f := f) (6 * lowDegMonomialCount p k) (by
      intro b _
      apply power_bound x y z hd hg W hW hk
      intro u hu v hv
      have he := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
      exact funext fun i => congrArg Fin.val (congrFun he i))
  rw [mul_comm] at h
  simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using
    h.trans (Nat.mul_le_mul_right _ (card_le_univ _))

variable {n : ℕ}

private theorem maximal {G : Type*} [Add G] [DecidableEq G] (A B : Finset G) :
    ∃ (m : ℕ) (x y : Fin m → G), (∀ i, x i ∈ A ∧ y i ∈ B) ∧
      (∀ i j l, x j + y l = x i + y i → i ≤ j ∧ i ≤ l) ∧
      A + B ⊆ (univ.image x + B) ∪ (A + univ.image y) := by
  classical
  let P (m : ℕ) := ∃ x y : Fin m → G, (∀ i, x i ∈ A ∧ y i ∈ B) ∧
    ∀ i j, (∀ b ∈ B, x j + b = x i + y i → i ≤ j) ∧ (∀ a ∈ A, a + y j = x i + y i → i ≤ j)
  have hb (m) (h : P m) : m ≤ #A := by
    obtain ⟨x, y, hxy, h⟩ := h
    have hi : Function.Injective x := fun i j e =>
      le_antisymm ((h i j).1 _ (hxy i).2 (by rw [e])) ((h j i).1 _ (hxy j).2 (by rw [e]))
    simpa [card_image_of_injective _ hi] using
      card_le_card (show univ.image x ⊆ A from image_subset_iff.mpr fun i _ => (hxy i).1)
  have h₀ : P 0 := ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  let m := Nat.findGreatest P #A
  have hm : P m := Nat.findGreatest_spec (Nat.zero_le _) h₀
  obtain ⟨x, y, hxy, h⟩ := hm
  refine ⟨m, x, y, hxy, fun i j l he =>
    ⟨(h i j).1 _ (hxy l).2 he, (h i l).2 _ (hxy j).1 he⟩, ?_⟩
  intro s hs
  obtain ⟨a, ha, b, hb', rfl⟩ := mem_add.mp hs
  by_contra hn
  have hnew : P (m + 1) := by
    refine ⟨Fin.snoc x a, Fin.snoc y b, ?_, ?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using And.intro ha hb'
      | cast i => simpa using hxy i
    intro i j
    cases j using Fin.lastCases with
    | last => exact ⟨fun _ _ _ => Fin.le_last _, fun _ _ _ => Fin.le_last _⟩
    | cast j =>
      cases i using Fin.lastCases with
      | cast i => simpa using h i j
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        refine ⟨fun b' hb'' he => ?_, fun a' ha' he => ?_⟩
        · exact (hn (mem_union_left _ (mem_add.mpr
            ⟨_, mem_image_of_mem x (mem_univ j), _, hb'', he⟩))).elim
        · exact (hn (mem_union_right _ (mem_add.mpr
            ⟨_, ha', _, mem_image_of_mem y (mem_univ j), he⟩))).elim
  exact Nat.not_succ_le_self m (Nat.le_findGreatest (hb _ hnew) hnew)

/-- Cover the sumset with at most `m` representatives on each side. The dimension
parameter in the estimate depends only on the size of the sumset and the power. -/
public theorem exists_cover (A B : Finset (Fin n → ZMod p)) :
    ∃ (X Y : Finset (Fin n → ZMod p)) (m : ℕ), X ⊆ A ∧ Y ⊆ B ∧
      A + B = (X + B) ∪ (A + Y) ∧ #X ≤ m ∧ #Y ≤ m ∧
      ∀ t k : ℕ, 2 * #(A + B) ^ t ≤ p ^ k →
        m ^ t ≤ (t + 1) ^ m * (6 * lowDegMonomialCount p k) := by
  obtain ⟨m, x, y, hxy, h, hc⟩ := maximal A B
  have hx : univ.image x ⊆ A := image_subset_iff.mpr fun i _ => (hxy i).1
  have hy : univ.image y ⊆ B := image_subset_iff.mpr fun i _ => (hxy i).2
  refine ⟨_, _, m, hx, hy, Subset.antisymm hc (union_subset
    (add_subset_add hx Subset.rfl) (add_subset_add Subset.rfl hy)), ?_, ?_, ?_⟩
  · simpa using (card_image_le (s := univ) (f := x))
  · simpa using (card_image_le (s := univ) (f := y))
  exact length_bound x y (fun i => -(x i + y i)) (fun i => add_neg_cancel _)
    (fun i => Or.inr (Or.inr fun j l he => h i j l (by rwa [add_neg_eq_zero] at he)))
    (A + B) (fun i j => add_mem_add (hxy i).1 (hxy j).2)

end Cslib.GreedySumset
