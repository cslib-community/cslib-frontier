/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.MonotoneRelevance
public import Mathlib.Data.Nat.Sqrt
import CslibFrontier.Computability.QueryComplexity.Degree
import CslibFrontier.Computability.QueryComplexity.NestedDegree
import CslibFrontier.Foundations.BooleanAnalysis.ChainHit
import CslibFrontier.Foundations.BooleanAnalysis.RestrictionDegree
import CslibFrontier.Foundations.Data.Nat.Choose.Central

/-!
# The number of relevant variables of a monotone function of bounded decision-tree depth

Write `d = k + r` with `r` of order `√d`. At most `2 ^ k` coordinates occur in the first
`k` levels. Pad their set to at least `k` coordinates if possible and call the result `H`.
Fixing the bits in `H` leaves a Boolean function of the remaining variables. As the fixing
runs along a chain these functions are nested, by monotonicity.

Let `q i` be the largest order of a Fourier support containing a late variable `i` in any
of these restrictions, allowing every fixing. On each chain, the variables relevant somewhere
along the chain have total weight at most 20, giving `i` weight `2 ^ (-q i)`. For the reverse
estimate, follow a witness for a support of order `q i` through the first `k` queries. On
the resulting face, the coefficient has degree at most `r - q i` in the remaining fixed bits.
Changing that many bits suffices to make it nonzero. The chain counting lemma gives a hit
probability of at least `r / (256 * 2 ^ (d - q i))`. Multiplication by the weight cancels
the dependence on `q i`, so summing gives the bound.

These original results answer the decision-tree question in [Wellens2022], §§3.6 and 5.
Wegener’s middle-layer construction, formalized in
`CslibFrontier.Computability.DecisionTree.MonotoneAddress`, gives the matching order of growth.
The constants here are chosen for simple finite estimates.

## Main results

* `Cslib.DecisionTree.sqrt_sub_one_mul_card_relevant_le_of_monotone` gives the square-root saving.
* `Cslib.DecisionTree.card_relevant_le_choose_of_monotone` compares directly with the construction.

## References

* [J. Wellens, *Relationships between the number of inputs and other complexity measures
  of Boolean functions*][Wellens2022], §§3.6 and 5.
-/

public section

namespace Cslib.DecisionTree

open BitString QueryComplexity Finset Function

variable {ι : Type*} [DecidableEq ι]
variable {n : ℕ} {f : (Fin n → Bool) → Bool} {t : DecisionTree (Fin n) Bool} {k r : ℕ}

-- Fix the distinct queries of a prefix, padding to exactly k coordinates in H.
-- Repeated queries to those coordinates in the suffix stay fixed.
private theorem exists_prefix_lowDegree (ht : t.Computes f) (hd : t.depth ≤ k + r)
    {H : Finset (Fin n)} (hH : (t.truncate k).allQueries ⊆ H) (hk : k ≤ #H) (z : BitString n) :
    ∃ P ⊆ H, #P = k ∧
      (fun y => bitVal ℝ (f (P.piecewise z y))) ∈ lowDegree ℝ (Fin n) r := by
  obtain ⟨Q, hQ, hq, u, hu, he⟩ := exists_prefix_restriction t hd z
  obtain ⟨P, hQP, hP, hp⟩ := exists_subsuperset_card_eq (hQ.trans hH) hq hk
  have heq (y : BitString n) : f (P.piecewise z y) = u.eval (P.piecewise z y) := by
    rw [← ht]
    exact he _ fun j hj => piecewise_eq_of_mem _ _ _ (hQP hj)
  refine ⟨P, hP, hp, ?_⟩
  simp only [heq]
  exact piecewise_mem_lowDegree (lowDegree_mono hu (comp_eval_mem_lowDegree (bitVal ℝ) u)) P z

-- A coordinate i in a support S of some residual function can be made relevant
-- on that whole prefix by changing at most r − |S| additional bits.
private theorem exists_relevant_face (ht : t.Computes f) (hd : t.depth ≤ k + r)
    {H : Finset (Fin n)} (hH : (t.truncate k).allQueries ⊆ H) (hk : k ≤ #H)
    {i : Fin n} {S : Finset (Fin n)}
    (hS : S ∈ supportsAt (fun z y => f (Hᶜ.piecewise y z)) i) :
    ∃ (P T : Finset (Fin n)) (z : BitString n), #P = k ∧ Disjoint P T ∧ #T + #S ≤ r ∧
      ∀ u : BitString n, (∀ j ∈ P, u j = z j) → ∃ w, (∀ j, j ∉ T → w j = u j) ∧
        ∃ x, f (Hᶜ.piecewise (update x i (!x i)) w) ≠ f (Hᶜ.piecewise x w) := by
  obtain ⟨hi, z, hz⟩ := mem_supportsAt.mp hS
  obtain ⟨P, hP, hp, hdeg⟩ := exists_prefix_lowDegree ht hd hH hk z
  have he (y w : BitString n) :
      P.piecewise z (Hᶜ.piecewise y w) = Hᶜ.piecewise y (P.piecewise z w) := by
    funext j
    by_cases hj : j ∈ P
    · simp [hj, hP hj]
    · simp [piecewise, hj]
  have hc : fourierCoeff (fun y => bitVal ℝ (f (P.piecewise z (Hᶜ.piecewise y z)))) S ≠ 0 := by
    simpa only [he, piecewise_same] using hz
  obtain ⟨T, hT, ha⟩ := exists_face_fourierCoeff_ne_zero hdeg hc
  refine ⟨P, T \ P, z, hp, disjoint_left.mpr fun _ hj he => (mem_sdiff.mp he).2 hj,
    (Nat.add_le_add_right
    (card_le_card sdiff_subset) _).trans hT, fun u hu => ?_⟩
  obtain ⟨w, hw, hw'⟩ := ha u
  refine ⟨P.piecewise z w, fun j hj => ?_, ?_⟩
  · by_cases hjP : j ∈ P
    · simp [hjP, hu j hjP]
    · simp [hjP, hw j fun h => hj (mem_sdiff.mpr ⟨h, hjP⟩)]
  · simp only [he] at hw'
    obtain ⟨x, hx⟩ := (exists_mem_fourierCoeff_ne_zero_iff
      (fun y => bitVal ℝ (f (Hᶜ.piecewise y (P.piecewise z w)))) i).mp ⟨S, hi, hw'⟩
    exact ⟨x, fun h => hx (congrArg (bitVal ℝ) h)⟩

-- Sum lower bounds on the number of hits against a per-chain upper bound on total weight.
omit [DecidableEq ι] in
private theorem card_mul_le_of_weighted_hits {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (s : Finset ι) (A : ι → Ω → Prop) [∀ i, DecidablePred (A i)] (q : ι → ℕ) {C d : ℕ}
    (hl : ∀ i ∈ s, r * Fintype.card Ω * 2 ^ q i ≤ 256 * 2 ^ d * #{z | A i z})
    (hu : ∀ z, ∑ i ∈ s with A i z, (2 : ℝ)⁻¹ ^ q i ≤ C) :
    r * #s ≤ 256 * C * 2 ^ d := by
  have h (i : ι) (hi : i ∈ s) : (r : ℝ) * Fintype.card Ω ≤
      256 * (2 : ℝ) ^ d * (#{z | A i z} * (2 : ℝ)⁻¹ ^ q i) := by
    rw [← mul_assoc, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact_mod_cast hl i hi
  have hs : ∑ i ∈ s, (#{z | A i z} * (2 : ℝ)⁻¹ ^ q i) ≤ (Fintype.card Ω : ℝ) * C := by
    have hu' := sum_le_sum (s := (univ : Finset Ω)) fun z _ => hu z
    simp only [sum_filter, sum_const, nsmul_eq_mul, card_univ] at hu'
    rw [sum_comm] at hu'
    simp only [← sum_filter, sum_const, nsmul_eq_mul] at hu'
    exact hu'
  have hb := sum_le_sum h
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at hb
  have hh := hb.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hh' : (r : ℝ) * #s * Fintype.card Ω ≤ 256 * (C : ℝ) * 2 ^ d * Fintype.card Ω := by
    convert hh using 1 <;> ring
  exact_mod_cast le_of_mul_le_mul_right hh' (Nat.cast_pos.mpr Fintype.card_pos)

private theorem relevant_restriction {H : Finset (Fin n)} {i : Fin n} (hi : i ∉ H)
    (hr : ∃ x, f (update x i (!x i)) ≠ f x) :
    (supportsAt (fun z y => f (Hᶜ.piecewise y z)) i).Nonempty := by
  obtain ⟨x, hx⟩ := hr
  apply (supportsAt_nonempty_iff _ _).mpr
  refine ⟨x, x, ?_⟩
  have he : Hᶜ.piecewise (update x i (!x i)) x = update x i (!x i) := by
    funext j
    by_cases hj : j = i
    · simp [hj, hi]
    · simp [piecewise, update_of_ne hj]
  rwa [he, piecewise_same]

private theorem chain_hit_lower_bound (ht : t.Computes f) (hd : t.depth ≤ k + r)
    (hk : r ^ 2 ≤ k) (hk' : k ≤ 4 * r ^ 2)
    {H : Finset (Fin n)} (hH : (t.truncate k).allQueries ⊆ H) (hc : k ≤ #H)
    {i : Fin n} (hi : i ∉ H) (hrel : ∃ x, f (update x i (!x i)) ≠ f x) :
    let F := fun z y => f (Hᶜ.piecewise y z)
    let N := 16 * r ^ 2
    r * Fintype.card (Fin n → Fin N) * 2 ^ (supportsAt F i).sup card ≤
      256 * 2 ^ (k + r) * #{z : Fin n → Fin N | ∃ a : Fin (N + 1), ∃ x,
        F (chainCut z a.val) (update x i (!x i)) ≠ F (chainCut z a.val) x} := by
  classical
  intro F N
  obtain ⟨S, hS, heq⟩ := exists_mem_eq_sup _ (relevant_restriction hi hrel) card
  obtain ⟨P, T, x, hp, hdis, hsum, hw⟩ := exists_relevant_face ht hd hH hc hS
  have hhit := card_mul_le_chainHit (r := r) P T (by omega) (by omega) (by omega) hdis x
    (fun w => ∃ y, F w (update y i (!y i)) ≠ F w y) hw
  rw [heq]
  refine (Nat.mul_le_mul_right _ hhit).trans ?_
  rw [mul_right_comm, mul_assoc 256, ← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (by omega)))

private theorem card_late (hf : Monotone f) (ht : t.Computes f) (hd : t.depth ≤ k + r)
    (hr : 0 < r) (hk : r ^ 2 ≤ k) (hk' : k ≤ 4 * r ^ 2)
    {H : Finset (Fin n)} (hH : (t.truncate k).allQueries ⊆ H) (hc : k ≤ #H)
    {s : Finset (Fin n)} (hl : ∀ i ∈ s, i ∉ H)
    (hrel : ∀ i ∈ s, ∃ x, f (update x i (!x i)) ≠ f x) :
    r * #s ≤ 256 * 20 * 2 ^ (k + r) := by
  classical
  let N := 16 * r ^ 2
  let F := fun z y => f (Hᶜ.piecewise y z)
  let A (i : Fin n) (z : Fin n → Fin N) := ∃ a : Fin (N + 1), ∃ x,
    F (chainCut z a.val) (update x i (!x i)) ≠ F (chainCut z a.val) x
  let q (i : Fin n) := (supportsAt F i).sup card
  have : NeZero N := ⟨by
    unfold N
    positivity⟩
  refine card_mul_le_of_weighted_hits s A q (fun i hi =>
    chain_hit_lower_bound ht hd hk hk' hH hc (hl i hi) (hrel i hi)) (fun z => ?_)
  let G (a : Fin (N + 1)) := F (chainCut z a.val)
  have hG : Monotone G := by
    intro a b hab x
    apply hf
    intro j
    by_cases hj : j ∈ H
    · simp only [mem_compl, hj, not_true_eq_false, piecewise_eq_of_notMem, not_false_eq_true,
        chainCut, Bool.le_iff_imp, decide_eq_true_eq]
      exact fun h => h.trans_le hab
    · simp [hj]
  refine sum_inv_two_pow_le_of_nested G hG _ _ (fun i hi => (mem_filter.mp hi).2)
    (fun i _ a S hi h => ?_)
  exact le_sup (f := card) (mem_supportsAt.mpr ⟨hi, chainCut z a.val, h⟩)

private theorem card_mul_le_of_depth_split (hf : Monotone f) (ht : t.Computes f)
    (hd : t.depth ≤ k + r) (hr : 0 < r) (hk : r ^ 2 ≤ k) (hk' : k ≤ 4 * r ^ 2)
    {s : Finset (Fin n)} (hrel : ∀ i ∈ s, ∃ x, f (update x i (!x i)) ≠ f x) :
    r * #s ≤ 5121 * 2 ^ (k + r) := by
  have hearly : r * 2 ^ k ≤ 2 ^ (k + r) := by
    rw [pow_add, mul_comm r]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  have hq := t.card_allQueries_truncate_lt k
  by_cases hn : k ≤ #(univ : Finset (Fin n))
  · obtain ⟨H, hH, hc, hH'⟩ : ∃ H, (t.truncate k).allQueries ⊆ H ∧ k ≤ #H ∧ #H ≤ 2 ^ k := by
      rcases le_total k #((t.truncate k).allQueries) with h | h
      · exact ⟨_, Subset.rfl, h, hq.le⟩
      obtain ⟨H, hsub, -, he⟩ := exists_subsuperset_card_eq (subset_univ _) h hn
      exact ⟨H, hsub, he.ge, he.trans_le Nat.lt_two_pow_self.le⟩
    have hlate := card_late hf ht hd hr hk hk' hH hc (s := s \ H)
      (fun _ hi => (mem_sdiff.mp hi).2) (fun i hi => hrel i (mem_sdiff.mp hi).1)
    refine (Nat.mul_le_mul_left r (card_le_card_sdiff_add_card (s := s) (t := H))).trans ?_
    rw [mul_add]
    have := (Nat.mul_le_mul_left r hH').trans hearly
    omega
  · have hs : #s ≤ 2 ^ k :=
      (card_le_card (subset_univ s)).trans ((le_of_not_ge hn).trans Nat.lt_two_pow_self.le)
    exact ((Nat.mul_le_mul_left r hs).trans hearly).trans (Nat.le_mul_of_pos_left _ (by decide))

private theorem card_mul_le_of_monotone_fin (hf : Monotone f) {d : ℕ}
    (hd : complexity f ≤ d) (hd' : 9 ≤ d)
    {s : Finset (Fin n)} (hrel : ∀ i ∈ s, ∃ x, f (update x i (!x i)) ≠ f x) :
    (d.sqrt - 1) * #s ≤ 5121 * 2 ^ d := by
  let r := d.sqrt - 1
  have hs : 3 ≤ d.sqrt := le_of_not_gt fun h => by
    have := Nat.sqrt_lt.mp h
    omega
  have he : d.sqrt = r + 1 := (Nat.sub_add_cancel (by omega)).symm
  have h₁ := Nat.sqrt_le d
  have h₂ := Nat.lt_succ_sqrt d
  rw [he] at h₁ h₂
  have hr : 2 ≤ r := by omega
  have hr' : r ≤ d := by nlinarith
  obtain ⟨t, ht, htd⟩ := complexity_le_iff.mp hd
  rw [← Nat.sub_add_cancel hr'] at htd
  have hk : r ^ 2 ≤ d - r := Nat.le_sub_of_add_le (by nlinarith)
  have hk' : d - r ≤ 4 * r ^ 2 := Nat.sub_le_iff_le_add.mpr (by nlinarith)
  exact (card_mul_le_of_depth_split hf ht htd (by omega) hk hk' hrel).trans_eq
    (by rw [Nat.sub_add_cancel hr'])

variable [Finite ι] {g : (ι → Bool) → Bool} {s : Finset ι}

private theorem card_relevant_small (hg : Monotone g) {d : ℕ} (hd : complexity g ≤ d)
    (hsmall : d < 9) (hs : ∀ i ∈ s, ∃ x, g (update x i (!x i)) ≠ g x) : #s < 326 := by
  exact card_relevant_lt_of_monotone (k := 8) (b := 0) hg (by omega) hs

/-- For every depth budget d, a monotone Boolean function uses at most a constant times
2^d / √d relevant coordinates. In particular the limsup in [Wellens2022] §3.6 is zero. -/
theorem sqrt_sub_one_mul_card_relevant_le_of_monotone (hg : Monotone g) {d : ℕ}
    (hd : complexity g ≤ d) (hs : ∀ i ∈ s, ∃ x, g (update x i (!x i)) ≠ g x) :
    (d.sqrt - 1) * #s ≤ 5121 * 2 ^ d := by
  rcases lt_or_ge d 9 with h | h
  · have hl : d.sqrt < 3 := Nat.sqrt_lt.mpr h
    have ht := card_relevant_small hg hd h hs
    have hp : 0 < 2 ^ d := by positivity
    exact (Nat.mul_le_mul_right #s (by omega : d.sqrt - 1 ≤ 1)).trans (by omega)
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let F := fun y => g (y ∘ e)
  have hF : Monotone F := fun _ _ hxy => hg fun i => hxy (e i)
  obtain ⟨u, hu, hud⟩ := complexity_le_iff.mp hd
  have hc : complexity F ≤ d :=
    complexity_le_iff.mpr ⟨u.mapQueries e, fun y => (eval_mapQueries _ _ _).trans
      (hu (y ∘ e)), (depth_mapQueries _ _).trans_le hud⟩
  rw [← card_map (f := e.toEmbedding) (s := s)]
  apply card_mul_le_of_monotone_fin hF hc h
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
  obtain ⟨x, hx⟩ := hs i hi
  refine ⟨x ∘ e.symm, ?_⟩
  change g (update (x ∘ e.symm) (e i) (!(x ∘ e.symm) (e i)) ∘ e) ≠ g (x ∘ e.symm ∘ e)
  simpa [update_comp_eq_of_injective _ e.injective, comp_assoc] using hx

private theorem two_pow_le_sqrt_mul_choose (k : ℕ) (h : 9 ≤ k + 1) :
    2 ^ (k + 1) ≤ 12 * ((k + 1).sqrt - 1) * k.choose (k / 2) := by
  let m := k / 2
  let r := (k + 1).sqrt - 1
  have hs : 3 ≤ (k + 1).sqrt := le_of_not_gt fun hl => by
    have := Nat.sqrt_lt.mp hl
    omega
  have he : (k + 1).sqrt = r + 1 := (Nat.sub_add_cancel (by omega)).symm
  have ht := Nat.lt_succ_sqrt (k + 1)
  rw [he] at ht
  have hr : 2 ≤ r := by omega
  have hm : 4 * m + 1 ≤ (3 * r) ^ 2 := by
    have : 4 * m + 1 ≤ 2 * (k + 1) := by omega
    nlinarith
  have hpow : 2 ^ (2 * m) ≤ 3 * r * m.centralBinom := by
    apply (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp
    rw [← pow_mul, show 2 * m * 2 = 4 * m by omega, pow_mul, mul_pow]
    exact (Nat.sixteen_pow_le_mul_centralBinom_sq m).trans (Nat.mul_le_mul_right _ hm)
  calc
    _ ≤ 2 ^ (2 * m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4 * 2 ^ (2 * m) := by rw [pow_add, mul_comm, show (2 : ℕ) ^ 2 = 4 by decide]
    _ ≤ 4 * (3 * r * k.choose m) := Nat.mul_le_mul_left _ (hpow.trans
      (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega : 2 * m ≤ k))))
    _ = _ := by
      change _ = 12 * r * k.choose m
      ring

/-- Matching the middle-layer addressing construction up to an absolute constant,
for all input dimensions and all positive depth bounds. -/
theorem card_relevant_le_choose_of_monotone (hg : Monotone g) (hd : complexity g ≤ k + 1)
    (hs : ∀ i ∈ s, ∃ x, g (update x i (!x i)) ≠ g x) :
    #s ≤ 61452 * k.choose (k / 2) := by
  rcases lt_or_ge (k + 1) 9 with h | h
  · have := card_relevant_small hg hd h hs
    have := Nat.choose_pos (Nat.div_le_self k 2)
    omega
  have hp : 0 < (k + 1).sqrt - 1 := by
    have : 3 ≤ (k + 1).sqrt := le_of_not_gt (fun he => by
      have := Nat.sqrt_lt.mp he
      omega)
    omega
  apply Nat.le_of_mul_le_mul_left _ hp
  exact (sqrt_sub_one_mul_card_relevant_le_of_monotone hg hd hs).trans
    ((Nat.mul_le_mul_left _ (two_pow_le_sqrt_mul_choose k h)).trans_eq (by ring))

end Cslib.DecisionTree
