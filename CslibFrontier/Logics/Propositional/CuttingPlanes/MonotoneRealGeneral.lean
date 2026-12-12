/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Sunflower
public import CslibFrontier.Logics.Propositional.CuttingPlanes.MonotoneReal
import Mathlib.Data.Fintype.Pi

/-!
# Generalized Step-Function Lower Bounds for Monotone Ordered-Value Circuits

This module generalizes the Pudlák–Razborov sunflower step-function method of approximations for
`Cslib.Logic.PL.CuttingPlanes.MonRealDAG` (polymorphic over any `[LinearOrder Val]`, including `ℤ`,
`WithBot ℤ`, and `ℝ`) from planted Clique–Coloring to **arbitrary** finite indexed families of
accepted inputs `uMap : ιU → Fin m → Bool` (`U : Finset ιU`) and rejected inputs
`vMap : ιV → Fin m → Bool` (`V : Finset ιV`) satisfying low-overlap / spread conditions
[Pudlak1997], [HrubesPudlak2017]:

* Every `(r + 1)`-subset of input coordinates is simultaneously `true` on at most `capU` indices
  `a ∈ U`;
* Every `p`-subset of input coordinates is simultaneously `false` on at most `capV` indices
  `b ∈ V`;
* Every single coordinate is `false` on at most `cap1` indices `b ∈ V`.

Under these three combinatorial spread hypotheses, any `D : MonRealDAG m Val` over any
`[LinearOrder Val]` separating `U` (`∀ a ∈ U, τ ≤ D.eval (uMap a)`) from `V`
(`∀ b ∈ V, D.eval (vMap b) < τ`) must satisfy either
`U.card ≤ D.binCount * (stepTermCap p r ^ 2 * capU)` or
`V.card ≤ r * cap1 + D.binCount * (r * stepTermCap p r ^ 2 * (r ^ p * capV))`, where
`stepTermCap p r = (r + 1) * sunflowerBound p r`.

Indexing by `ιU, ιV` keeps exact uniform multiplicity counts (e.g., `2 ^ n` over all Boolean
assignments `Fin n → Bool`) without requiring injectivity of `uMap` or `vMap`.

## Main definitions

* `Cslib.Logic.PL.CuttingPlanes.AllTrue`: predicate asserting `∀ i ∈ s, x i = true`.
* `Cslib.Logic.PL.CuttingPlanes.stepTermCap`: uniform upper bound `(r + 1) * sunflowerBound p r`
  on `terms.card + 1` in a `(p, r)`-plucked step approximator.

## Main results

* `Cslib.Logic.PL.CuttingPlanes.monRealDAG_separating_binCount_lower_bound`: general binary-gate
  lower bound for `MonRealDAG m Val` separating spread indexed families `U` and `V` over any
  `[LinearOrder Val]` [Pudlak1997], [HrubesPudlak2017].

## References

* [P. Erdős, R. Rado, *Intersection theorems for systems of sets*][ErdosRado1960]
* [P. Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone
  computations*][Pudlak1997]
* [P. Hrubeš, P. Pudlák, *Random formulas, monotone circuits, and
  interpolation*][HrubesPudlak2017]
-/

public section

namespace Cslib.Logic.PL.CuttingPlanes

open Cslib Finset

/-! ### Coordinate conjunctions and step-function capacity -/

/-- A Boolean input vector `x : Fin m → Bool` satisfies `AllTrue x s` when every coordinate in
`s : Finset (Fin m)` is `true`. -/
@[expose] def AllTrue {m : ℕ} (x : Fin m → Bool) (s : Finset (Fin m)) : Prop :=
  ∀ i ∈ s, x i = true

instance {m : ℕ} (x : Fin m → Bool) (s : Finset (Fin m)) : Decidable (AllTrue x s) :=
  inferInstanceAs (Decidable (∀ i ∈ s, x i = true))

private theorem AllTrue.mono {m : ℕ} {x : Fin m → Bool} {s t : Finset (Fin m)}
    (h : AllTrue x t) (hst : s ⊆ t) : AllTrue x s :=
  fun i hi => h i (hst hi)

private theorem allTrue_empty {m : ℕ} (x : Fin m → Bool) : AllTrue x ∅ :=
  fun _ hi => absurd hi (notMem_empty _)

private theorem allTrue_singleton_iff {m : ℕ} (x : Fin m → Bool) (e : Fin m) :
    AllTrue x {e} ↔ x e = true := by
  simp [AllTrue]

/-- Upper bound `(r + 1) * sunflowerBound p r` on `terms.card + 1` for a `(p, r)`-plucked step
approximator with term widths in `[1, r]`. -/
@[expose] def stepTermCap (p r : ℕ) : ℕ :=
  (r + 1) * sunflowerBound p r

/-- Negative indices that can increase during a sunflower pluck `(S, K)`: those whose vector
matches the core `K` while missing every petal `s ∈ S`. -/
private def pluckBad {m : ℕ} {ιV : Type*} (vMap : ιV → Fin m → Bool) (V : Finset ιV)
    (S : Finset (Finset (Fin m))) (K : Finset (Fin m)) : Finset ιV :=
  V.filter fun b => AllTrue (vMap b) K ∧ ∀ s ∈ S, ¬ AllTrue (vMap b) s

private theorem card_pluckBad_le {m p r capV : ℕ} {ιV : Type*}
    {vMap : ιV → Fin m → Bool} {V : Finset ιV}
    {S : Finset (Finset (Fin m))} {K : Finset (Fin m)}
    (hScard : S.card = p) (hSF : IsSunflower S K) (hSr : ∀ s ∈ S, s.card ≤ r)
    (hcapV : ∀ T : Finset (Fin m), T.card = p →
      (V.filter fun b => ∀ c ∈ T, vMap b c = false).card ≤ capV) :
    (pluckBad vMap V S K).card ≤ r ^ p * capV := by
  classical
  let choices : Finset (∀ s ∈ S, Fin m) := S.pi fun s => s \ K
  let badFor (f : ∀ s ∈ S, Fin m) : Finset ιV :=
    V.filter fun b => ∀ s (hs : s ∈ S), vMap b (f s hs) = false
  have hcover : pluckBad vMap V S K ⊆ choices.biUnion badFor := by
    intro b hb
    obtain ⟨hbV, hK, hmiss⟩ := mem_filter.1 hb
    have hex : ∀ s ∈ S, ∃ c ∈ s \ K, vMap b c = false := fun s hs => by
      have hnot := hmiss s hs
      unfold AllTrue at hnot
      push Not at hnot
      obtain ⟨c, hcs, hvc⟩ := hnot
      exact ⟨c, mem_sdiff.2 ⟨hcs, fun hcK => hvc (hK c hcK)⟩, Bool.eq_false_iff.2 hvc⟩
    refine mem_biUnion.2 ⟨fun s hs => (hex s hs).choose,
      mem_pi.2 fun s hs => (hex s hs).choose_spec.1,
      mem_filter.2 ⟨hbV, fun s hs => (hex s hs).choose_spec.2⟩⟩
  have hbad_le : ∀ f ∈ choices, (badFor f).card ≤ capV := by
    intro f hf
    have hmem : ∀ s (hs : s ∈ S), f s hs ∈ s \ K := fun s hs => mem_pi.1 hf s hs
    let T : Finset (Fin m) := S.attach.image fun s => f s.val s.property
    have hinj : Function.Injective (fun s : {x // x ∈ S} => f s.val s.property) := by
      intro s₁ s₂ heq
      dsimp only at heq
      by_contra hne
      have h1 := mem_sdiff.1 (hmem s₁.val s₁.property)
      have h2 := mem_sdiff.1 (hmem s₂.val s₂.property)
      have hinter : f s₁.val s₁.property ∈ s₁.val ∩ s₂.val := mem_inter.2 ⟨h1.1, heq ▸ h2.1⟩
      rw [hSF.2 s₁.property s₂.property fun h => hne (Subtype.ext h)] at hinter
      exact h1.2 hinter
    refine (card_le_card ?_).trans (hcapV T
      (by rw [card_image_of_injective _ hinj, card_attach, hScard]))
    intro b hb
    obtain ⟨hbV, hbf⟩ := mem_filter.1 hb
    refine mem_filter.2 ⟨hbV, fun c hc => ?_⟩
    obtain ⟨⟨s, hs⟩, -, rfl⟩ := mem_image.1 hc
    exact hbf s hs
  have hchoices_card : choices.card ≤ r ^ p := by
    rw [Finset.card_pi]
    calc ∏ s ∈ S, (s \ K).card
        ≤ ∏ _s ∈ S, r := prod_le_prod fun s hs => (card_le_card sdiff_subset).trans (hSr s hs)
      _ = r ^ p := by rw [prod_const, hScard]
  calc (pluckBad vMap V S K).card
      ≤ ∑ f ∈ choices, (badFor f).card := (card_le_card hcover).trans card_biUnion_le
    _ ≤ ∑ _f ∈ choices, capV := sum_le_sum hbad_le
    _ = choices.card * capV := by rw [sum_const, smul_eq_mul]
    _ ≤ r ^ p * capV := Nat.mul_le_mul_right capV hchoices_card

/-- **Generalized monotone ordered-value circuit lower bound** [Pudlak1997], [HrubesPudlak2017]:
if `D : MonRealDAG m Val` over any `[LinearOrder Val]` separates `uMap '' U`
(`∀ a ∈ U, τ ≤ D.eval (uMap a)`) from `vMap '' V` (`∀ b ∈ V, D.eval (vMap b) < τ`), and `U, V`
satisfy `(r + 1)`-positive spread `capU`, `p`-negative spread `capV`, and single-coordinate
negative spread `cap1`, then either
`U.card ≤ D.binCount * (stepTermCap p r ^ 2 * capU)` or
`V.card ≤ r * cap1 + D.binCount * (r * stepTermCap p r ^ 2 * (r ^ p * capV))`. -/
theorem monRealDAG_separating_binCount_lower_bound {m r p capU capV cap1 : ℕ}
    {ιU ιV Val : Type*} [LinearOrder Val]
    {uMap : ιU → Fin m → Bool} {vMap : ιV → Fin m → Bool}
    {U : Finset ιU} {V : Finset ιV} {τ : Val} (hr : 1 ≤ r) (hp : 2 ≤ p)
    (hcapU : ∀ t : Finset (Fin m), t.card = r + 1 →
      (U.filter fun a => AllTrue (uMap a) t).card ≤ capU)
    (hcapV : ∀ T : Finset (Fin m), T.card = p →
      (V.filter fun b => ∀ c ∈ T, vMap b c = false).card ≤ capV)
    (hcap1 : ∀ c : Fin m, (V.filter fun b => vMap b c = false).card ≤ cap1)
    (D : MonRealDAG m Val)
    (hU : ∀ a ∈ U, τ ≤ D.eval (uMap a)) (hV : ∀ b ∈ V, D.eval (vMap b) < τ) :
    U.card ≤ D.binCount * (stepTermCap p r ^ 2 * capU) ∨
      V.card ≤ r * cap1 + D.binCount * (r * stepTermCap p r ^ 2 * (r ^ p * capV)) := by
  classical
  have hdich := monRealDAG_stepApprox_dichotomy (Val := Val) (cmin := 1) (w := r) (p := p)
    (cap := stepTermCap p r) (capU := capU) (errCap := r ^ p * capV)
    (Sat := AllTrue) (PosSat := fun a s => AllTrue (uMap a) s)
    (uMap := uMap) (vMap := vMap) (U := U) (V := V) (bad := pluckBad vMap V)
    (varTerm := fun e => {e})
    (Nat.le_refl 1) hp (by rw [show r + 1 - 1 + 1 = r + 1 by omega]; exact Nat.le_refl _)
    (fun _ _ _ hst ht => ht.mono hst)
    (fun _ _ K hK => by rw [card_eq_zero.1 (show K.card = 0 by omega)]; exact allTrue_empty _)
    (fun _ _ => allTrue_empty _)
    (fun _ _ _ _ hs => hs)
    (fun _ _ _ _ h1 h2 i hi => (mem_union.1 hi).elim (h1 i) (h2 i))
    (fun _ _ _ _ hts hs => hs.mono hts)
    (fun _ _ _ _ hu => hu)
    (fun t ht S hSU hS =>
      (card_le_card fun a ha => mem_filter.2 ⟨hSU ha, hS a ha⟩).trans (hcapU t ht))
    (fun _ _ hSc hSK hSr => card_pluckBad_le hSc hSK hSr hcapV)
    (fun S K b hbV hgood hK => by
      by_contra! hnone
      exact hgood (mem_filter.2 ⟨hbV, hK, hnone⟩))
    (fun e => ⟨by simp, by simpa using hr⟩)
    (fun x e => allTrue_singleton_iff x e)
    D τ hU (fun b hbV => not_le_of_gt (hV b hbV))
  rcases hdich with h1 | h2 | ⟨F, acc, ⟨s, hsF⟩, hFw, hacc, hacc_le⟩
  · exact Or.inl h1
  · exact Or.inr (h2.trans (Nat.le_add_left _ _))
  · let miss : Finset ιV := V.filter fun b => ¬ AllTrue (vMap b) s
    have hmiss_sub : miss ⊆ s.biUnion fun c => V.filter fun b => vMap b c = false := by
      intro b hb
      obtain ⟨hbV, hnot⟩ := mem_filter.1 hb
      unfold AllTrue at hnot
      push Not at hnot
      obtain ⟨c, hcs, hvc⟩ := hnot
      exact mem_biUnion.2 ⟨c, hcs, mem_filter.2 ⟨hbV, Bool.eq_false_iff.2 hvc⟩⟩
    have hmiss_card : miss.card ≤ r * cap1 := calc
      miss.card ≤ ∑ c ∈ s, (V.filter fun b => vMap b c = false).card :=
        (card_le_card hmiss_sub).trans card_biUnion_le
      _ ≤ ∑ _c ∈ s, cap1 := sum_le_sum fun c _ => hcap1 c
      _ = s.card * cap1 := by rw [sum_const, smul_eq_mul]
      _ ≤ r * cap1 := Nat.mul_le_mul_right cap1 (hFw s hsF).2
    have hV_sub : V ⊆ miss ∪ acc := fun b hbV => by
      by_cases hbs : AllTrue (vMap b) s
      · exact mem_union_right _ (hacc b hbV ⟨s, hsF, hbs⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨hbV, hbs⟩)
    exact Or.inr ((card_le_card hV_sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add hmiss_card hacc_le)))

end Cslib.Logic.PL.CuttingPlanes
