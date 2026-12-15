/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.MidpointFlatness
public import CslibFrontier.Foundations.Geometry.CAT0.GridExtract

/-!
# Power-realizable extension by a midpoint

In Lemma 6.4 of [OpenAI2026HamiltonianPermanent], the linked distances of flat grids impose
closed constraints on the one-coordinate profiles and on the diagonal cross terms. These
constraints survive Ramsey extraction and eliminate the Euclidean cross kernel.

## Main results

* `PowerRealizable.exists_midpoint_extension` extends the table by a midpoint.
* `PowerRealizable.exists_realized_midpoint` realizes the midpoint constraints.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Lemma 6.4][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.CAT0.HadamardClass

private theorem sum_update_pair {s : ℕ} {B : Type*} (L : B → B → ℝ) (w v : Fin s → B)
    (i : Fin s) (x y : B) :
    (∑ k, L (Function.update w i x k) (Function.update v i y k)) + L (w i) (v i) =
      (∑ k, L (w k) (v k)) + L x y := by
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add (s := univ) (fun k => L (w k) (v k))
    (mem_univ i)]
  simp only [Function.update_self]
  have eqn : (∑ k ∈ univ.erase i, L (Function.update w i x k) (Function.update v i y k)) =
      ∑ k ∈ univ.erase i, L (w k) (v k) := by
    apply sum_congr rfl
    intro k hk
    simp [Function.update_of_ne (mem_erase.mp hk).1]
  rw [eqn]
  ring

private theorem updated_linked {B : Type*} {a b : B} {s : ℕ} {w v : Fin s → Option B}
    (h : ∀ k, MidpointLinked a b (w k) (v k)) (i : Fin s) {x y : Option B}
    (hxy : MidpointLinked a b x y) :
    ∀ k, MidpointLinked a b (Function.update w i x k) (Function.update v i y k) := by
  intro k
  by_cases hk : k = i
  · simpa [hk] using hxy
  · simpa [Function.update_of_ne hk] using h k

/-- **Midpoint extension** (Lemma 6.4 of [OpenAI2026HamiltonianPermanent]). A finite
power-realizable table extends by one extra label with prescribed half lengths. -/
theorem PowerRealizable.exists_midpoint_extension {A : Type*} [Finite A] {M : HadamardClass}
    {d : A → A → ℝ} (h : M.PowerRealizable d) (a b : A) :
    ∃ d' : Option A → Option A → ℝ, M.PowerRealizable d' ∧
      ∀ x y, MidpointLinked a b x y → d' x y = midpointLinkLength d a b x y := by
  classical
  let := Fintype.ofFinite A
  let L := midpointLinkLength d a b
  obtain ⟨Z, _, f₀, _, hf₀⟩ := h.allowed
  have hself (x) : d x x = 0 := by rw [← hf₀, dist_self]
  have hL0 (x y) : 0 ≤ L x y := by
    cases x <;> cases y <;> simp [L, midpointLinkLength, h.nonneg, div_nonneg]
  have hLS (x) : L x x = 0 := by cases x <;> simp [L, midpointLinkLength, hself]
  let R := ∑ x : Option A, ∑ y : Option A, L x y
  have hR : 0 ≤ R := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hL0 _ _
  have hbound (x y) : L x y ≤ R :=
    (single_le_sum (s := univ) (fun z _ => hL0 x z) (mem_univ y)).trans
      (single_le_sum (s := univ) (fun z _ => sum_nonneg fun k _ => hL0 z k) (mem_univ x))
  let K : Set (Option A → Option A → ℝ) := {p | ∀ x y, (0 ≤ p x y ∧ p x y ≤ 2 * R) ∧
    (MidpointLinked a b x y → p x y = L x y)}
  let B : Set ((Option A × Option A) → (Option A × Option A) → ℝ) := {bxy | ∀ x y,
    MidpointLinked a b x y → bxy (x, y) (x, y) = 0}
  have hK : IsClosed K := by
    simp only [K, Set.ofPred_forall, Set.ofPred_and]
    apply isClosed_iInter
    intro x
    apply isClosed_iInter
    intro y
    have ev : Continuous (fun p : Option A → Option A → ℝ => p x y) :=
      (continuous_apply y).comp (continuous_apply x)
    exact ((isClosed_le continuous_const ev).inter (isClosed_le ev continuous_const)).inter
      (isClosed_iInter fun _ => isClosed_eq ev continuous_const)
  have hKc : IsCompact K := by
    apply (isCompact_Icc (a := 0) (b := fun _ _ => 2 * R)).of_isClosed_subset hK
    exact fun p hp => ⟨fun x y => (hp x y).1.1, fun x y => (hp x y).1.2⟩
  have hB : IsClosed B := by
    simp only [B, Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply (x, y)).comp (continuous_apply (x, y))) continuous_const
  have anchor (x : Option A) : MidpointLinked a b x (some a) := by
    cases x with
    | none => exact Or.inl rfl
    | some _ => trivial
  have supply (δ : ℝ) (hδ : 0 < δ) (N : ℕ) : ∃ Gd : GridExtract.GoodGrid.{0, _} M (Option A) K δ N,
      ∀ i ∈ Gd.G, ∀ j ∈ Gd.G, i ≠ j → Gd.bc i j ∈ B := by
    obtain ⟨Y, _, g, hY, hflat, hpow⟩ := h.exists_flat_linked_grid a b N
    let := M.cat0 Y hY
    let o : Fin N → Option A := fun _ => some a
    have hp (w v : Fin N → Option A) (hwv : ∀ k, MidpointLinked a b (w k) (v k)) :
        dist (g w) (g v) ^ 2 = ∑ k, L (w k) (v k) ^ 2 := by
      rw [hpow w v hwv, powTable, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    have one (w : Fin N → Option A) (i : Fin N) (x y : Option A) (hxy : MidpointLinked a b x y) :
        dist (g (Function.update w i x)) (g (Function.update w i y)) = L x y := by
      apply (sq_eq_sq₀ dist_nonneg (hL0 x y)).mp
      rw [hp _ _ (updated_linked (fun k => MidpointLinked.refl (w k)) i hxy)]
      have eqn := sum_update_pair (fun x y => L x y ^ 2) w w i x y
      simpa only [hLS, zero_pow (by decide : 2 ≠ 0), sum_const_zero, add_zero, zero_add] using eqn
    have two (w : Fin N → Option A) (i j : Fin N) (hij : i ≠ j) (x y : Option A)
        (hxy : MidpointLinked a b x y) :
        dist (g (Function.update (Function.update w i x) j x))
          (g (Function.update (Function.update w i y) j y)) ^ 2 = 2 * L x y ^ 2 := by
      rw [hp _ _ (updated_linked (updated_linked (fun k => MidpointLinked.refl (w k)) i hxy) j hxy)]
      have h₁ := sum_update_pair (fun x y => L x y ^ 2) w w i x y
      have h₂ := sum_update_pair (fun x y => L x y ^ 2)
        (Function.update w i x) (Function.update w i y) j x y
      simp only [Function.update_of_ne hij.symm, hLS, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sum_const_zero, add_zero, zero_add] at h₁ h₂
      linarith
    let Gd : GridExtract.GoodGrid.{0, _} M (Option A) K δ N := {
      ι := Fin N, Y := Y, mem := hY,
      g := g, o := o, G := univ, card_le := by simp
      flat := fun J S _ _ hJS u v w y => (hflat J S hJS u v w y).le.trans hδ.le
      one := by
        intro i _ w x y
        have same : dist (g (Function.update w i x)) (g (Function.update w i y)) =
            dist (g (Function.update o i x)) (g (Function.update o i y)) := by
          apply FlatTable.dist_eq_of_agree hflat <;> intro k hk <;> by_cases hki : k = i <;>
            simp_all [Function.update_of_ne]
        rw [same]
        linarith
      prof := by
        intro i _ x y
        refine ⟨⟨dist_nonneg, ?_⟩, one o i x y⟩
        have ht := dist_triangle (g (Function.update o i x)) (g (Function.update o i (some a)))
          (g (Function.update o i y))
        rw [one _ _ _ _ (anchor x), one _ _ _ _ (anchor y).symm] at ht
        linarith [hbound x (some a), hbound (some a) y] }
    refine ⟨Gd, fun i _ j _ hij x y hxy => ?_⟩
    change (dist (g (Function.update (Function.update o i x) j x))
        (g (Function.update (Function.update o i y) j y)) ^ 2 -
      dist (g (Function.update o i x)) (g (Function.update o i y)) ^ 2 -
      dist (g (Function.update o j x)) (g (Function.update o j y)) ^ 2) / 2 = 0
    rw [two o i j hij x y hxy, one o i x y hxy, one o j x y hxy]
    ring
  obtain ⟨p, hp, kernel, hk, hreal, hodd, -⟩ :=
    GridExtract.exists_realizedIn_with_kernel hKc hB supply
  refine exists_powerRealizable_midpoint_of_homogeneousGrid a b hreal hodd ?_
    (fun x => (hk x (some a) (anchor x)).le)
  intro x y hxy
  exact (Real.sqrt_sq (hp x y).1.1).trans ((hp x y).2 hxy)

/-- The extra label in the extension can be realized as the actual CAT(0) midpoint, while the
distance table of the enlarged tuple is still power-realizable. -/
theorem PowerRealizable.exists_realized_midpoint {A : Type*} [Finite A] {M : HadamardClass}
    {d : A → A → ℝ} (h : M.PowerRealizable d) (a b : A) :
    ∃ (Y : Type) (_ : MetricSpace Y) (f : Option A → Y) (hY : M.Mem Y),
      letI := M.cat0 Y hY
      (∀ x y, dist (f (some x)) (f (some y)) = d x y) ∧ f none = mid (f (some a)) (f (some b)) ∧
        M.PowerRealizable (fun x y => dist (f x) (f y)) := by
  obtain ⟨e, hpow, hl⟩ := h.exists_midpoint_extension a b
  obtain ⟨Y, _, f, hY, hf⟩ := hpow.allowed
  let := M.cat0 Y hY
  refine ⟨Y, _, f, hY, fun _ _ => (hf _ _).trans (hl _ _ trivial), eq_mid_of_dist ?_ ?_, ?_⟩
  · rw [hf, hf, hl (some a) none (Or.inl rfl), hl (some a) (some b) trivial]
    rfl
  · rw [hf, hf, hl none (some b) (Or.inr rfl), hl (some a) (some b) trivial]
    rfl
  · simpa only [hf] using hpow

end Cslib.CAT0.HadamardClass
