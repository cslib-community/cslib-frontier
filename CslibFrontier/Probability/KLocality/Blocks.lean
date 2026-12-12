/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.KLocality
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Map

/-!
# Conditioning and independent blocks in localization complexity

Conditioning on a possible value of one visible block cannot increase the cost.
Indeed, a higher-entropy competitor on that slice would improve the original
joint entropy by the probability of the slice times the entropy improvement.
This works even when the original law has zeros.

For independent blocks this supplies two lower bounds. Conversely, two independent
local lifts can share an interaction order and use disjoint hidden registers.

## Main definitions

* `bindBlocks` joins a visible sample and a second sample drawn conditionally on it.

## Main results

* `localizationComplexity_le_bindBlocks` handles arbitrary supported conditioning.
* `localizationComplexity_eq_top_iff_of_le_one` shows that hidden bits cannot help below
  order two.
* `localizationComplexity_independent_bounds` bounds the cost of a product between
  the maximum and the sum of the two costs.

## References

* We use the hidden-bit convention of [Schlesinger and Grochow][SchlesingerGrochow2026].
-/

public section

namespace Cslib.BitString

open Cslib.Probability.PMF

variable {ι κ : Type*} {k : ℕ} {p : PMF (ι → Bool)} {q : PMF (κ → Bool)}
    {g : (ι → Bool) → PMF (κ → Bool)}

/-- Draw the first block from `p`, then draw the second block according to `g`
given the first. Constant kernels give independent blocks. -/
@[expose] noncomputable def bindBlocks (p : PMF (ι → Bool)) (g : (ι → Bool) → PMF (κ → Bool)) :
    PMF ((ι ⊕ κ) → Bool) :=
  p.bind fun x => (g x).map (Sum.elim x)

/-- Reinterpreting sum-indexed bit strings as pairs turns `bindBlocks p g` into the paired
kernel distribution `p.bind fun a => (g a).map (a, ·)`. -/
theorem map_sumArrowEquivProdArrow_bindBlocks (p : PMF (ι → Bool))
    (g : (ι → Bool) → PMF (κ → Bool)) :
    (bindBlocks p g).map (Equiv.sumArrowEquivProdArrow ι κ Bool) =
      p.bind fun a => (g a).map (a, ·) := by
  simp only [bindBlocks, PMF.map_bind, PMF.map_comp]
  rfl

/-- Point masses of `bindBlocks p g` factor into the first-block mass and the conditional
second-block mass. -/
theorem bindBlocks_apply (p : PMF (ι → Bool)) (g : (ι → Bool) → PMF (κ → Bool))
    (z : (ι ⊕ κ) → Bool) :
    bindBlocks p g z = p (z ∘ Sum.inl) * g (z ∘ Sum.inl) (z ∘ Sum.inr) := by
  rw [← map_apply_of_injective _ (Equiv.sumArrowEquivProdArrow ι κ Bool).injective,
    map_sumArrowEquivProdArrow_bindBlocks, bind_map_prodMk_apply]
  rfl

/-- The first-block marginal of `bindBlocks p g` is `p`. -/
theorem map_inl_bindBlocks (p : PMF (ι → Bool)) (g : (ι → Bool) → PMF (κ → Bool)) :
    (bindBlocks p g).map (fun z => z ∘ Sum.inl) = p := by
  have h := congrArg (PMF.map Prod.fst) (map_sumArrowEquivProdArrow_bindBlocks p g)
  rw [PMF.map_comp, map_fst_bind_pair] at h
  exact h

/-- The second-block marginal of `bindBlocks p g` is the mixture `p.bind g`. -/
theorem map_inr_bindBlocks (p : PMF (ι → Bool)) (g : (ι → Bool) → PMF (κ → Bool)) :
    (bindBlocks p g).map (fun z => z ∘ Sum.inr) = p.bind g := by
  simp only [bindBlocks, PMF.map_bind, PMF.map_comp]
  change (p.bind fun x => (g x).map id) = p.bind g
  simp only [PMF.map_id]

/-- Every distribution on a disjoint union of coordinate blocks disintegrates as `bindBlocks`
of its first-block marginal and its conditional second-block kernel. -/
theorem bindBlocks_conditionalSnd (r : PMF ((ι ⊕ κ) → Bool)) :
    bindBlocks (r.map fun z => z ∘ Sum.inl)
      (conditionalSnd (r.map (Equiv.sumArrowEquivProdArrow ι κ Bool))) = r := by
  apply Cslib.Probability.PMF.map_injective (Equiv.sumArrowEquivProdArrow ι κ Bool).injective
  have hf : r.map (fun z => z ∘ Sum.inl) =
      (r.map (Equiv.sumArrowEquivProdArrow ι κ Bool)).map Prod.fst := by
    rw [PMF.map_comp]
    rfl
  rw [map_sumArrowEquivProdArrow_bindBlocks, hf, bind_conditionalSnd]

private theorem bindBlocks_congr {p' : PMF (ι → Bool)} {g' : (ι → Bool) → PMF (κ → Bool)}
    (h : bindBlocks p g = bindBlocks p' g') {x : ι → Bool} (hx : x ∈ p'.support) :
    x ∈ p.support ∧ g x = g' x := by
  have hp : p = p' := by
    rw [← map_inl_bindBlocks p g, h, map_inl_bindBlocks]
  subst p'
  refine ⟨hx, ?_⟩
  have he := congrArg (PMF.map (Equiv.sumArrowEquivProdArrow ι κ Bool)) h
  rw [map_sumArrowEquivProdArrow_bindBlocks, map_sumArrowEquivProdArrow_bindBlocks] at he
  rw [← conditionalSnd_bind_pair p g x hx, he, conditionalSnd_bind_pair p g' x hx]

private theorem sameMarginals_bindBlocks {f : (ι → Bool) → PMF (κ → Bool)}
    (h : ∀ x, SameMarginals k (g x) (f x)) :
    SameMarginals k (bindBlocks p g) (bindBlocks p f) := by
  intro s hs
  simp only [bindBlocks, PMF.map_bind, PMF.map_comp]
  congr 1
  funext x
  have hcard : (Sum.inr ⁻¹' s).encard ≤ s.encard :=
    Set.encard_le_encard_of_injOn (fun _ hi => hi) Sum.inr_injective.injOn
  apply (h x).map_eq (hcard.trans hs)
  intro u v huv
  funext i
  obtain ⟨i | i, hi⟩ := i
  · rfl
  exact huv i hi

private theorem sameMarginals_of_singletons (hk : k ≤ 1) {u v : PMF (ι → Bool)}
    (h : ∀ i : ι, 1 ≤ k → u.map (fun x => x i) = v.map (fun x => x i)) :
    SameMarginals k u v := by
  intro s hs
  have h1 : s.encard ≤ 1 := hs.trans (by exact_mod_cast hk)
  rcases Set.encard_le_one_iff_eq.mp h1 with rfl | ⟨i, rfl⟩
  · have he : (∅ : Set ι).domRestrict (π := fun _ => Bool) =
        Function.const (ι → Bool) (fun _ => false) := by
      funext x i
      exact i.property.elim
    rw [he, PMF.map_const, PMF.map_const]
  have he : ({i} : Set ι).domRestrict (π := fun _ => Bool) =
      (fun b _ => b) ∘ (fun x : ι → Bool => x i) := by
    funext x j
    exact congrArg x j.property
  rw [he, ← PMF.map_comp, ← PMF.map_comp, h i (by simpa using hs)]

variable [Finite ι] [Finite κ]

private theorem entropy_bindBlocks [Fintype ι] [DecidableEq ι]
    (p : PMF (ι → Bool)) (g : (ι → Bool) → PMF (κ → Bool)) :
    entropy (bindBlocks p g) = entropy p + ∑ x, (p x).toReal * entropy (g x) := by
  rw [← entropy_map_of_injective _ (Equiv.sumArrowEquivProdArrow ι κ Bool).injective,
    map_sumArrowEquivProdArrow_bindBlocks, entropy_bind_pair]

/-- Conditioning a local law on a supported first block preserves locality on the
remaining coordinates. Nothing is asserted on zero-probability slices. -/
theorem IsKLocal.of_bindBlocks (h : IsKLocal k (bindBlocks p g)) {x : ι → Bool}
    (hx : x ∈ p.support) : IsKLocal k (g x) := by
  classical
  let := Fintype.ofFinite ι
  intro r hr
  by_contra! hlt
  let f (z) := if z = x then r else g z
  have hm (z) : SameMarginals k (g z) (f z) := by
    by_cases hz : z = x
    · subst z
      simpa only [f, ite_true] using hr
    simp only [f, ite_eq_right hz]
    exact fun _ _ => rfl
  have he := h _ (sameMarginals_bindBlocks hm)
  rw [entropy_bindBlocks, entropy_bindBlocks, add_le_add_iff_left] at he
  refine he.not_gt (Finset.sum_lt_sum ?_ ⟨x, Finset.mem_univ _, ?_⟩)
  · intro z _
    by_cases hz : z = x
    · subst z
      simp only [f, ite_true]
      exact mul_le_mul_of_nonneg_left hlt.le ENNReal.toReal_nonneg
    simp [f, hz]
  simp only [f, ite_true]
  exact mul_lt_mul_of_pos_left hlt (ENNReal.toReal_pos hx (p.apply_ne_top x))

private theorem cost_of_lift {H : Type} [Finite H] {r : PMF (((ι ⊕ κ) ⊕ H) → Bool)}
    (hr : IsKLocal k r) (he : r.map (fun z => z ∘ Sum.inl) = bindBlocks p g)
    {x : ι → Bool} (hx : x ∈ p.support) :
    localizationComplexity k (g x) ≤ (Nat.card H : ℕ∞) := by
  let e := (Equiv.sumAssoc ι κ H).symm
  let r' := r.map fun z => z ∘ e
  let P := r'.map (Equiv.sumArrowEquivProdArrow ι (κ ⊕ H) Bool)
  let f := conditionalSnd P
  have heq : bindBlocks (r'.map fun z => z ∘ Sum.inl) f = r' := bindBlocks_conditionalSnd r'
  have hl : IsKLocal k (bindBlocks (r'.map fun z => z ∘ Sum.inl) f) := heq.symm ▸ hr.reindex e
  let read (z : (ι ⊕ κ ⊕ H) → Bool) (i : ι ⊕ κ) := z (e.symm (Sum.inl i))
  have hv : bindBlocks (r'.map fun z => z ∘ Sum.inl) (fun a => (f a).map fun z => z ∘ Sum.inl) =
      bindBlocks p g := by
    calc
      _ = (bindBlocks (r'.map fun z => z ∘ Sum.inl) f).map read := by
        simp only [bindBlocks, PMF.map_bind, PMF.map_comp]
        congr 1
        funext a
        congr 1
        funext z i
        cases i <;> rfl
      _ = _ := by
        rw [heq, ← he]
        unfold r'
        rw [PMF.map_comp]
        congr 1
        funext z i
        exact congrArg z (e.apply_symm_apply (Sum.inl i))
  obtain ⟨ha, hg⟩ := bindBlocks_congr hv hx
  rw [← hg]
  exact (hl.of_bindBlocks ha).localizationComplexity_map_inl_le

/-- Fixing a possible visible block cannot increase the minimum number of hidden bits. -/
theorem localizationComplexity_le_bindBlocks {x : ι → Bool} (hx : x ∈ p.support)
    (g : (ι → Bool) → PMF (κ → Bool)) :
    localizationComplexity k (g x) ≤ localizationComplexity k (bindBlocks p g) := by
  by_cases ht : localizationComplexity k (bindBlocks p g) = ⊤
  · rw [ht]
    exact le_top
  obtain ⟨l, hl, r, hr, he⟩ := localizationComplexity_le_iff.mp (ENat.natCast_toNat ht).symm.le
  refine (cost_of_lift hr he hx).trans ?_
  rw [Nat.card_fin]
  exact (Nat.cast_le.mpr hl).trans_eq (ENat.natCast_toNat ht)

private theorem entropy_split_le (r : PMF ((ι ⊕ κ) → Bool)) :
    entropy r ≤ entropy (r.map fun z => z ∘ Sum.inl) + entropy (r.map fun z => z ∘ Sum.inr) := by
  let e := Equiv.sumArrowEquivProdArrow ι κ Bool
  have h := entropy_le_entropy_map_fst_add_entropy_map_snd (r.map e)
  rw [entropy_map_of_injective r e.injective, PMF.map_comp, PMF.map_comp] at h
  exact h

private theorem entropy_independent (v : PMF (ι → Bool)) (w : PMF (κ → Bool)) :
    entropy (bindBlocks v fun _ => w) = entropy v + entropy w := by
  rw [← entropy_map_of_injective (bindBlocks v _) (Equiv.sumArrowEquivProdArrow ι κ Bool).injective,
    map_sumArrowEquivProdArrow_bindBlocks, entropy_prod]

/-- At orders zero and one, forgetting a whole block preserves locality. An
independent replacement preserves all allowed observations at these orders. -/
theorem IsKLocal.map_inl_of_le_one (hk : k ≤ 1) {r : PMF ((ι ⊕ κ) → Bool)}
    (hr : IsKLocal k r) : IsKLocal k (r.map fun z => z ∘ Sum.inl) := by
  intro v hv
  let w := r.map fun z => z ∘ Sum.inr
  have hm : SameMarginals k r (bindBlocks v fun _ => w) := by
    apply sameMarginals_of_singletons hk
    rintro (i | i) hi
    · have h := hv.map_eq (f := fun x => x i) (s := {i}) (by simpa using hi)
        (fun _ _ h => h i (Set.mem_singleton i))
      rw [PMF.map_comp] at h
      have he := congrArg (PMF.map (fun x => x i)) (map_inl_bindBlocks v (fun _ => w))
      rw [PMF.map_comp] at he
      exact h.trans he.symm
    have he' := congrArg (PMF.map (fun x => x i)) (map_inr_bindBlocks v (fun _ => w))
    rw [PMF.bind_const] at he'
    unfold w at he'
    rw [PMF.map_comp, PMF.map_comp] at he'
    exact he'.symm
  have hle := (hr _ hm).trans (entropy_split_le r)
  rw [entropy_independent] at hle
  exact le_of_add_le_add_right hle

/-- At orders zero and one the minimum is either zero or infinity. Hidden bits
cannot realize any new visible law. -/
theorem localizationComplexity_eq_top_iff_of_le_one (hk : k ≤ 1) :
    localizationComplexity k p = ⊤ ↔ ¬ IsKLocal k p := by
  constructor
  · intro h hp
    rw [localizationComplexity_eq_zero_iff.mpr hp] at h
    simp at h
  intro h
  apply ENat.eq_top_iff_forall_gt.mpr
  intro m
  by_contra! hm
  obtain ⟨_, _, r, hr, rfl⟩ := localizationComplexity_le_iff.mp hm
  exact h (hr.map_inl_of_le_one hk)

/-- Independent local blocks stay local at the same order. -/
theorem IsKLocal.independentBlocks (hp : IsKLocal k p) (hq : IsKLocal k q) :
    IsKLocal k (bindBlocks p fun _ => q) := by
  intro r h
  have hl := h.comp Sum.inl
  have hr := h.comp Sum.inr
  rw [map_inl_bindBlocks] at hl
  rw [map_inr_bindBlocks, PMF.bind_const] at hr
  rw [entropy_independent]
  exact (entropy_split_le r).trans (add_le_add (hp _ hl) (hq _ hr))

private theorem localizationComplexity_reindex_le (e : κ ≃ ι) (p : PMF (ι → Bool)) :
    localizationComplexity k (p.map fun z => z ∘ e) ≤ localizationComplexity k p := by
  by_cases ht : localizationComplexity k p = ⊤
  · rw [ht]
    exact le_top
  obtain ⟨l, hl, r, hr, he⟩ := localizationComplexity_le_iff.mp (ENat.natCast_toNat ht).symm.le
  refine le_trans ?_ (ENat.natCast_toNat ht).le
  refine localizationComplexity_le_iff.mpr
    ⟨l, hl, _, hr.reindex (Equiv.sumCongr e (Equiv.refl (Fin l))), ?_⟩
  rw [← he, PMF.map_comp, PMF.map_comp]
  rfl

private theorem independent_upper {a b : ℕ}
    (hp : localizationComplexity k p ≤ a) (hq : localizationComplexity k q ≤ b) :
    localizationComplexity k (bindBlocks p fun _ => q) ≤ (a : ℕ∞) + b := by
  obtain ⟨l, hl, u, hu, rfl⟩ := localizationComplexity_le_iff.mp hp
  obtain ⟨j, hj, v, hv, rfl⟩ := localizationComplexity_le_iff.mp hq
  let e := Equiv.sumSumSumComm ι κ (Fin l) (Fin j)
  have hb := ((hu.independentBlocks hv).reindex e).localizationComplexity_map_inl_le
  rw [Nat.card_sum, Nat.card_fin, Nat.card_fin, Nat.cast_add] at hb
  refine le_trans ?_ (add_le_add (Nat.cast_le.mpr hl) (Nat.cast_le.mpr hj))
  convert hb using 1
  congr 1
  simp only [bindBlocks, PMF.bind_map, PMF.map_bind, PMF.map_comp]
  congr 1
  funext x
  dsimp only [Function.comp_apply]
  congr 1
  funext y i
  cases i <;> rfl

/-- **Product bounds.** Conditioning recovers either factor. In the other direction,
separate lifts work with disjoint hidden registers. Both bounds allow infinite cost. -/
theorem localizationComplexity_independent_bounds (k : ℕ) (p : PMF (ι → Bool))
    (q : PMF (κ → Bool)) :
    max (localizationComplexity k p) (localizationComplexity k q) ≤
        localizationComplexity k (bindBlocks p fun _ => q) ∧
      localizationComplexity k (bindBlocks p fun _ => q) ≤
        localizationComplexity k p + localizationComplexity k q := by
  constructor
  · refine max_le ?_ (localizationComplexity_le_bindBlocks p.support_nonempty.choose_spec
      (fun _ => q))
    have he : (bindBlocks p fun _ => q).map (fun z => z ∘ Equiv.sumComm κ ι) =
        bindBlocks q fun _ => p := by
      have hs (x : ι → Bool) :
          (fun z : (ι ⊕ κ) → Bool => z ∘ Equiv.sumComm κ ι) ∘ Sum.elim x =
            fun y => Sum.elim y x := funext fun _ => Sum.elim_swap
      simp only [bindBlocks, PMF.map_bind, PMF.map_comp, hs]
      exact PMF.bind_comm p q fun a b => PMF.pure (Sum.elim b a)
    refine le_trans ?_ (localizationComplexity_reindex_le (Equiv.sumComm κ ι) _)
    rw [he]
    exact localizationComplexity_le_bindBlocks q.support_nonempty.choose_spec (fun _ => p)
  by_cases hp : localizationComplexity k p = ⊤
  · simp [hp]
  by_cases hq : localizationComplexity k q = ⊤
  · simp [hq]
  have hp' := ENat.natCast_toNat hp
  have hq' := ENat.natCast_toNat hq
  exact (independent_upper hp'.symm.le hq'.symm.le).trans_eq (congrArg₂ (· + ·) hp' hq')

end Cslib.BitString
