/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.PACLearning.ListDSVandermonde.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# List Sample Compression Bounds on List-DS Dimension

Establishes universal alphabet-free upper bounds on the `L`-list Daniely–Shalev-Shwartz (DS)
dimension ([DanielyShalevShwartz2014]; [BrukhimCarmonDinurMoranYehudayoff2022]; Charikar and
Pabst 2023) of concept classes admitting unordered or unlabeled `L'`-list sample compression
schemes, generalizing the Floyd–Warmuth bound [FloydWarmuth1995] to arbitrary (possibly infinite)
label spaces and list hypotheses, together with a sharp size-1 `L`-list compression witness
attaining `DS_L = L + 1`.

## Main results

- `listPseudoCube_fiber_slicing` (**Theorem 11**): fiber-slicing inequality
  `|P|_S| * (L + 1) ^ (|ι| - |S|) ≤ |P|` for every `(L + 1)`-pseudo-cube `P` and subset `S ⊆ ι`.
- `listCompression_ds_bound` (**Theorem 12**): universal alphabet-free unordered `(L', k, B)`-list
  compression bound on `L`-DS-shattered sets.
- `unlabeledListCompression_ds_bound` (**Theorem 13**): universal unlabeled `(L', k, B)`-list
  compression bound on `L`-DS-shattered sets.
- `dsDim_le_of_unlabeledCompression` (**Corollary 14**) and
  `dsDim_le_of_unlabeledListCompression`: generalized Floyd–Warmuth theorem showing that an
  unlabeled single-label size-`k` compression scheme with zero side information forces
  `dsDim C ≤ k` over arbitrary label spaces.
- `cyclicShift_listCompression_sharpness` (**Theorem 15**): explicit size-1 `L`-list compression
  witness on `Fin (L + 1) → Fin (L + 1)` attaining `DS_L = L + 1`.

## References

* [N. Brukhim, D. Carmon, I. Dinur, S. Moran, A. Yehudayoff, *A Characterization of Multiclass
  Learnability*][BrukhimCarmonDinurMoranYehudayoff2022]
* [A. Daniely, S. Shalev-Shwartz, *Optimal Learners for Multiclass
  Problems*][DanielyShalevShwartz2014]
* [S. Floyd, M. K. Warmuth, *Sample Compression, Learnability, and the Vapnik–Chervonenkis
  Dimension*][FloydWarmuth1995]
-/

public section

open Finset BigOperators

namespace Cslib.MachineLearning.PACLearning

/-- **Theorem 11 (Fiber-Slicing Inequality for `(L + 1)`-Pseudo-Cubes):** For every finite `ι`,
arbitrary `β`, `(L + 1)`-pseudo-cube `P : Finset (ι → β)`, and subset `S : Finset ι`,
`|P.image (fun f (x : S) => f x.val)| * (L + 1) ^ (Fintype.card ι - S.card) ≤ P.card`. -/
theorem listPseudoCube_fiber_slicing {ι β : Type*} [Fintype ι] [DecidableEq β]
    {L : ℕ} (P : Finset (ι → β)) (hP : IsListPseudoCube L P) (S : Finset ι) :
    (P.image fun f (x : S) => f x.val).card * (L + 1) ^ (Fintype.card ι - S.card) ≤ P.card := by
  classical
  let proj : (ι → β) → (S → β) := fun f x => f x.val
  let Q : Finset (S → β) := P.image proj
  have hfib_ge : ∀ σ ∈ Q, (L + 1) ^ (Fintype.card ι - S.card) ≤
      (P.filter fun f => proj f = σ).card := by
    intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨f₀, hf₀P, rfl⟩
    let F : Finset (ι → β) := P.filter fun f => proj f = proj f₀
    let Sc : Finset ι := Sᶜ
    let projC : (ι → β) → (Sc → β) := fun f x => f x.val
    have hinjC : Set.InjOn projC (F : Set (ι → β)) := by
      intro g₁ hg₁ g₂ hg₂ hEq
      funext i
      by_cases hiS : i ∈ S
      · have h1 := congrFun (Finset.mem_filter.mp hg₁).2 ⟨i, hiS⟩
        have h2 := congrFun (Finset.mem_filter.mp hg₂).2 ⟨i, hiS⟩
        exact h1.trans h2.symm
      · exact congrFun hEq ⟨i, Finset.mem_compl.mpr hiS⟩
    let FC : Finset (Sc → β) := F.image projC
    have hFCcube : IsListPseudoCube L FC := by
      have hf₀F : f₀ ∈ F := Finset.mem_filter.mpr ⟨hf₀P, rfl⟩
      refine ⟨Finset.Nonempty.image ⟨f₀, hf₀F⟩ projC, fun u hu x => ?_⟩
      rcases Finset.mem_image.mp hu with ⟨f, hfF, rfl⟩
      have hfP : f ∈ P := (Finset.mem_filter.mp hfF).1
      obtain ⟨T, hTP, hTcard, hTeq⟩ := hP.2 f hfP x.val
      have hTF : T ⊆ F := by
        intro g hgT
        refine Finset.mem_filter.mpr ⟨hTP hgT, ?_⟩
        funext s
        have hne : s.val ≠ x.val := fun h => (Finset.mem_compl.mp x.property) (h ▸ s.property)
        exact (hTeq g hgT s.val hne).trans (congrFun (Finset.mem_filter.mp hfF).2 s)
      refine ⟨T.image projC, Finset.image_subset_image hTF, ?_, fun v hv y hy => ?_⟩
      · rwa [Finset.card_image_of_injOn (hinjC.mono (Finset.coe_subset.mpr hTF))]
      · rcases Finset.mem_image.mp hv with ⟨g, hgT, rfl⟩
        exact hTeq g hgT y.val (fun h => hy (Subtype.ext h))
    have hcardSc : Fintype.card Sc = Fintype.card ι - S.card := by
      rw [Fintype.card_coe, Finset.card_compl]
    calc (L + 1) ^ (Fintype.card ι - S.card)
        = (L + 1) ^ Fintype.card Sc := by rw [hcardSc]
      _ ≤ FC.card := hFCcube.pow_card_le_card
      _ = F.card := Finset.card_image_of_injOn hinjC
  calc Q.card * (L + 1) ^ (Fintype.card ι - S.card)
      = ∑ _σ ∈ Q, (L + 1) ^ (Fintype.card ι - S.card) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ σ ∈ Q, (P.filter fun f => proj f = σ).card := Finset.sum_le_sum hfib_ge
    _ = P.card :=
        (Finset.card_eq_sum_card_fiberwise (f := proj) (s := P) (t := Q)
          fun f hf => Finset.mem_image_of_mem _ hf).symm

private theorem compression_fiber_card_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    {C : ConceptClass α β} {L' k B : ℕ} (κ : UnorderedListCompressionScheme C L' k B)
    {W : Finset α} (P : Finset (W → β)) (S : Finset W) (t : Fin B) (σ : S → β) :
    (P.filter fun f => (fun z : S => f z.val) = σ ∧
      ∀ x : W, f x ∈ κ.reconstruct (S.image fun z : W => (z.val, f z)) t x.val).card ≤
      L' ^ (W.card - S.card) := by
  classical
  let T : Finset (α × β) := S.attach.image fun z : S => (z.val.val, σ z)
  let h : α → Finset β := κ.reconstruct T t
  let F := P.filter fun f => (fun z : S => f z.val) = σ ∧
      ∀ x : W, f x ∈ κ.reconstruct (S.image fun z : W => (z.val, f z)) t x.val
  let emb : F → ((x : (Sᶜ : Finset W)) → h x.val.val) := fun f x =>
    ⟨f.val x.val, by
      have hf := (Finset.mem_filter.mp f.property).2
      have hTeq : S.image (fun z : W => (z.val, f.val z)) = T := by
        ext ⟨a, b⟩
        simp only [Finset.mem_image, Finset.mem_attach, true_and, T]
        exact ⟨fun ⟨z, hzS, hEq⟩ => ⟨⟨z, hzS⟩, by rw [← hf.1]; exact hEq⟩,
          fun ⟨⟨z, hzS⟩, hEq⟩ => ⟨z, hzS, by rw [← hf.1] at hEq; exact hEq⟩⟩
      simpa only [h, hTeq] using hf.2 x.val⟩
  have hinj : Function.Injective emb := fun f₁ f₂ hEq => Subtype.ext (funext fun x => by
    by_cases hxS : x ∈ S
    · exact (congrFun (Finset.mem_filter.mp f₁.property).right.left ⟨x, hxS⟩).trans
        (congrFun (Finset.mem_filter.mp f₂.property).right.left ⟨x, hxS⟩).symm
    · exact congrArg Subtype.val (congrFun hEq ⟨x, Finset.mem_compl.mpr hxS⟩))
  calc F.card = Fintype.card F := (Fintype.card_coe F).symm
    _ ≤ Fintype.card ((x : (Sᶜ : Finset W)) → h x.val.val) :=
          Fintype.card_le_of_injective emb hinj
    _ = ∏ x : (Sᶜ : Finset W), (h x.val.val).card := by
          simp only [Fintype.card_pi, Fintype.card_coe]
    _ ≤ ∏ _x : (Sᶜ : Finset W), L' :=
          Finset.prod_le_prod fun x _ => κ.list_card_le T t x.val.val
    _ = L' ^ (W.card - S.card) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_compl,
            Fintype.card_coe]

private theorem compression_cell_mul_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    {C : ConceptClass α β} {L' L k B : ℕ} (κ : UnorderedListCompressionScheme C L' k B)
    {W : Finset α} {P : Finset (W → β)} (hPcube : IsListPseudoCube L P) (S : Finset W) (t : Fin B) :
    (P.filter fun f =>
      ∀ x : W, f x ∈ κ.reconstruct (S.image fun z : W => (z.val, f z)) t x.val).card *
      (L + 1) ^ W.card ≤ P.card * (L' ^ (W.card - S.card) * (L + 1) ^ S.card) := by
  classical
  let proj : (W → β) → (S → β) := fun f z => f z.val
  let Q := P.image proj
  let cell := P.filter fun f =>
    ∀ x : W, f x ∈ κ.reconstruct (S.image fun z : W => (z.val, f z)) t x.val
  have hfib : cell.card ≤ ∑ σ ∈ Q, (P.filter fun f => proj f = σ ∧
      ∀ x : W, f x ∈ κ.reconstruct (S.image fun z : W => (z.val, f z)) t x.val).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := proj) (s := cell) (t := Q)
      (fun f hf => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hf).1)]
    refine Finset.sum_le_sum fun σ _ => Finset.card_le_card fun f hf => ?_
    rcases Finset.mem_filter.mp hf with ⟨hfc, hfp⟩
    rcases Finset.mem_filter.mp hfc with ⟨hfP, hfrec⟩
    exact Finset.mem_filter.mpr ⟨hfP, hfp, hfrec⟩
  have hcell_le : cell.card ≤ Q.card * L' ^ (W.card - S.card) :=
    hfib.trans ((Finset.sum_le_sum fun σ _ => compression_fiber_card_le κ P S t σ).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul]))
  have hslice := listPseudoCube_fiber_slicing P hPcube S
  rw [Fintype.card_coe] at hslice
  have hS_le : S.card ≤ W.card := by
    simpa only [Finset.card_univ, Fintype.card_coe] using Finset.card_le_univ S
  calc cell.card * (L + 1) ^ W.card
      ≤ (Q.card * L' ^ (W.card - S.card)) * ((L + 1) ^ (W.card - S.card) * (L + 1) ^ S.card) := by
        rw [← pow_add, Nat.sub_add_cancel hS_le]; exact Nat.mul_le_mul_right _ hcell_le
    _ = (Q.card * (L + 1) ^ (W.card - S.card)) *
          (L' ^ (W.card - S.card) * (L + 1) ^ S.card) := by ring
    _ ≤ P.card * (L' ^ (W.card - S.card) * (L + 1) ^ S.card) := Nat.mul_le_mul_right _ hslice

/-- **Theorem 12 (Universal Alphabet-Free `L'`-List Sample Compression Bound on `DS_L`):**
If `C : ConceptClass α β` admits an unordered `(L', k, B)`-list sample compression scheme and
`C` `L`-DS-shatters `W`, then
`(L + 1) ^ W.card ≤ B * ∑_{r ≤ k} C(W.card, r) * (L') ^ (W.card - r) * (L + 1) ^ r`. -/
theorem listCompression_ds_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    {C : ConceptClass α β} {L' L k B : ℕ}
    (κ : UnorderedListCompressionScheme C L' k B)
    {W : Finset α} (hW : ListDSShatters L C W) :
    (L + 1) ^ W.card ≤
      B * ∑ r ∈ Finset.range (k + 1), W.card.choose r * L' ^ (W.card - r) * (L + 1) ^ r := by
  classical
  rcases hW with ⟨P, hPcube, hPmem⟩
  let subK : Finset (Finset W) := Finset.univ.filter fun S : Finset W => S.card ≤ k
  let cell (S : Finset W) (t : Fin B) : Finset (W → β) :=
    P.filter fun f => ∀ x : W, f x ∈ κ.reconstruct (S.image fun z : W => (z.val, f z)) t x.val
  have hPsub : P ⊆ (subK ×ˢ (Finset.univ : Finset (Fin B))).biUnion fun p => cell p.1 p.2 := by
    intro f hfP
    obtain ⟨c, hcC, hcf⟩ := hPmem f hfP
    obtain ⟨S₀, t, hS₀W, hS₀card, hrec⟩ := κ.compress_exists W c hcC
    let S : Finset W := Finset.univ.filter fun z : W => z.val ∈ S₀
    have hScard : S.card = S₀.card := Finset.card_bij (fun z _ => z.val)
      (fun _ hz => (Finset.mem_filter.mp hz).2) (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, hS₀W hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
    have himg : S.image (fun z : W => (z.val, f z)) = S₀.image (fun z => (z, c z)) := by
      ext ⟨x, y⟩; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
      refine ⟨fun ⟨z, hz, h⟩ => ?_, fun ⟨x', hx', h⟩ => ?_⟩
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨z.val, hz, Prod.ext rfl (hcf z)⟩
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨⟨x', hS₀W hx'⟩, hx', Prod.ext rfl (hcf ⟨x', hS₀W hx'⟩).symm⟩
    exact Finset.mem_biUnion.mpr ⟨(S, t),
      Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hScard ▸ hS₀card⟩, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨hfP, fun x => by rw [himg, ← hcf x]; exact hrec x.val x.property⟩⟩
  have hsum_subK : ∑ S ∈ subK, L' ^ (W.card - S.card) * (L + 1) ^ S.card =
      ∑ r ∈ Finset.range (k + 1), W.card.choose r * L' ^ (W.card - r) * (L + 1) ^ r := by
    rw [sum_filter_card_le_eq_sum_range (ι := W) k (fun r => L' ^ (W.card - r) * (L + 1) ^ r)]
    exact Finset.sum_congr rfl fun _ _ => by rw [Fintype.card_coe, mul_assoc]
  have hmain : P.card * (L + 1) ^ W.card ≤
      P.card * (B * ∑ r ∈ Finset.range (k + 1),
        W.card.choose r * L' ^ (W.card - r) * (L + 1) ^ r) := by
    calc P.card * (L + 1) ^ W.card
        ≤ ((subK ×ˢ (Finset.univ : Finset (Fin B))).biUnion fun p => cell p.1 p.2).card *
            (L + 1) ^ W.card :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hPsub)
      _ ≤ (∑ p ∈ subK ×ˢ (Finset.univ : Finset (Fin B)), (cell p.1 p.2).card) * (L + 1) ^ W.card :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ p ∈ subK ×ˢ (Finset.univ : Finset (Fin B)), (cell p.1 p.2).card * (L + 1) ^ W.card :=
            Finset.sum_mul _ _ _
      _ ≤ ∑ p ∈ subK ×ˢ (Finset.univ : Finset (Fin B)),
            P.card * (L' ^ (W.card - p.1.card) * (L + 1) ^ p.1.card) :=
            Finset.sum_le_sum fun p _ => compression_cell_mul_le κ hPcube p.1 p.2
      _ = ∑ S ∈ subK, B * (P.card * (L' ^ (W.card - S.card) * (L + 1) ^ S.card)) := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun _ _ => ?_
            dsimp only
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = P.card * (B * ∑ S ∈ subK, L' ^ (W.card - S.card) * (L + 1) ^ S.card) := by
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hsum_subK]
  exact Nat.le_of_mul_le_mul_left hmain (Finset.card_pos.mpr hPcube.1)

/-- **Theorem 13 (Universal Unlabeled `L'`-List Compression Bound on `DS_L`):** If `C` admits an
unlabeled `(L', k, B)`-list sample compression scheme and `L`-DS-shatters `W`, then
`(L + 1) ^ W.card ≤ B * L' ^ W.card * ∑_{r ≤ k} C(W.card, r)`. -/
theorem unlabeledListCompression_ds_bound {α β : Type*} {C : ConceptClass α β} {L' L k B : ℕ}
    (κ : UnlabeledListCompressionScheme C L' k B)
    {W : Finset α} (hW : ListDSShatters L C W) :
    (L + 1) ^ W.card ≤
      B * L' ^ W.card * ∑ r ∈ Finset.range (k + 1), W.card.choose r := by
  classical
  rcases hW with ⟨P, hPcube, hPmem⟩
  let subK : Finset (Finset W) := Finset.univ.filter fun S : Finset W => S.card ≤ k
  let lift (S : Finset W) : Finset α := S.image Subtype.val
  let cell (S : Finset W) (t : Fin B) : Finset (W → β) :=
    P.filter fun f => ∀ x : W, f x ∈ κ.reconstruct (lift S) t x.val
  have hPsub : P ⊆ (subK ×ˢ (Finset.univ : Finset (Fin B))).biUnion fun p => cell p.1 p.2 := by
    intro f hfP
    obtain ⟨c, hcC, hcf⟩ := hPmem f hfP
    obtain ⟨S₀, t, hS₀W, hS₀card, hrec⟩ := κ.compress_exists W c hcC
    let S : Finset W := Finset.univ.filter fun z : W => z.val ∈ S₀
    have hlift : lift S = S₀ := by
      ext x
      simp only [lift, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨z, hz, hzx⟩ => hzx ▸ hz, fun hx => ⟨⟨x, hS₀W hx⟩, hx, rfl⟩⟩
    have hScard : S.card ≤ k := by
      rw [← Finset.card_image_of_injective S Subtype.val_injective]
      change (lift S).card ≤ k
      rwa [hlift]
    exact Finset.mem_biUnion.mpr ⟨(S, t),
      Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hScard⟩, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨hfP, fun x => hlift ▸ hcf x ▸ hrec x.val x.property⟩⟩
  have hcell_le : ∀ (S : Finset W) (t : Fin B), (cell S t).card ≤ L' ^ W.card := by
    intro S t
    let emb : cell S t → ((x : W) → κ.reconstruct (lift S) t x.val) :=
      fun f x => ⟨f.val x, (Finset.mem_filter.mp f.property).2 x⟩
    have hinj : Function.Injective emb := fun f₁ f₂ h =>
      Subtype.ext (funext fun x => congrArg Subtype.val (congrFun h x))
    calc (cell S t).card
        = Fintype.card (cell S t) := (Fintype.card_coe _).symm
      _ ≤ Fintype.card ((x : W) → κ.reconstruct (lift S) t x.val) :=
            Fintype.card_le_of_injective emb hinj
      _ = ∏ x : W, (κ.reconstruct (lift S) t x.val).card := by
            simp only [Fintype.card_pi, Fintype.card_coe]
      _ ≤ ∏ _x : W, L' := Finset.prod_le_prod fun x _ => κ.list_card_le (lift S) t x.val
      _ = L' ^ W.card := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hsubK_card : subK.card = ∑ r ∈ Finset.range (k + 1), W.card.choose r := by
    have h := sum_filter_card_le_eq_sum_range (ι := W) k (fun _ => 1)
    simpa only [subK, Finset.sum_const, smul_eq_mul, mul_one, Fintype.card_coe] using h
  have hPge : (L + 1) ^ W.card ≤ P.card := by
    simpa only [Fintype.card_coe] using hPcube.pow_card_le_card
  calc (L + 1) ^ W.card
      ≤ P.card := hPge
    _ ≤ ((subK ×ˢ (Finset.univ : Finset (Fin B))).biUnion fun p => cell p.1 p.2).card :=
          Finset.card_le_card hPsub
    _ ≤ ∑ p ∈ subK ×ˢ (Finset.univ : Finset (Fin B)), (cell p.1 p.2).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ subK ×ˢ (Finset.univ : Finset (Fin B)), L' ^ W.card :=
          Finset.sum_le_sum fun p _ => hcell_le p.1 p.2
    _ = (subK.card * B) * L' ^ W.card := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
    _ = B * L' ^ W.card * ∑ r ∈ Finset.range (k + 1), W.card.choose r := by
          rw [hsubK_card]; ring

/-- **Corollary 14 (Generalized Floyd–Warmuth Theorem for Infinite-Label DS Dimension):**
Every concept class `C : ConceptClass α β` admitting an unlabeled single-label size-`k`
compression scheme with zero side information (`L' = 1, B = 1`) satisfies
`HasListDSDimLe 1 k C` [FloydWarmuth1995]. -/
theorem dsDim_le_of_unlabeledCompression {α β : Type*} {C : ConceptClass α β} {k : ℕ}
    (κ : UnlabeledListCompressionScheme C 1 k 1) :
    HasListDSDimLe 1 k C := by
  intro W hW
  have hb := unlabeledListCompression_ds_bound κ hW
  simp only [one_pow, mul_one, one_mul] at hb
  change 2 ^ W.card ≤ ∑ r ∈ Finset.range (k + 1), W.card.choose r at hb
  by_contra hgt
  have hlt := sum_range_choose_lt_two_pow (by omega : k < W.card)
  omega

/-- Canonical `dsDim` form of Corollary 14: an unlabeled single-label size-`k` compression scheme
with zero side information forces `dsDim C ≤ k` [FloydWarmuth1995]. -/
theorem dsDim_le_of_unlabeledListCompression {α β : Type*} {C : ConceptClass α β} {k : ℕ}
    (κ : UnlabeledListCompressionScheme C 1 k 1) :
    dsDim C ≤ k :=
  hasListDSDimLe_one_iff_dsDim_le.mp (dsDim_le_of_unlabeledCompression κ)

private theorem cyclicShift_forbid_exists (L : ℕ) {U : Finset (Fin (L + 1))} (hUne : U.Nonempty)
    (c : Fin (L + 1) → Fin (L + 1)) :
    ∃ t ∈ U, ∀ j ∈ U, j ≠ t →
      c j ≠ (if t < j
        then ⟨((c t).val + 1) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩ else c t) := by
  classical
  let succC (y : Fin (L + 1)) : Fin (L + 1) :=
    ⟨(y.val + 1) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩
  by_cases hsurj : U.image c = Finset.univ
  · have hUcard : U.card = L + 1 := by
      have h1 : (U.image c).card ≤ U.card := Finset.card_image_le
      have h2 : U.card ≤ L + 1 := by
        simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ U
      rw [hsurj, Finset.card_univ, Fintype.card_fin] at h1; omega
    have hinj : Set.InjOn c (U : Set (Fin (L + 1))) :=
      Finset.injOn_of_card_image_eq (by rw [hsurj, Finset.card_univ, Fintype.card_fin, hUcard])
    refine ⟨U.max' hUne, Finset.max'_mem U hUne, fun j hjU hjt => ?_⟩
    simp only [not_lt.mpr (Finset.le_max' U j hjU), ↓reduceIte]
    exact fun hEq => hjt (hinj hjU (Finset.max'_mem U hUne) hEq)
  · let img := U.image c
    have hmiss : ∃ y₀ : Fin (L + 1), y₀ ∉ img := by
      by_contra hall; apply hsurj; ext y
      simp only [Finset.mem_univ, iff_true]; by_contra hny; exact hall ⟨y, hny⟩
    rcases hmiss with ⟨y₀, hy₀⟩
    have hstep_ex : ∃ y ∈ img, succC y ∉ img := by
      by_contra hno
      have hclosed : ∀ y ∈ img, succC y ∈ img := fun y hy => by_contra fun hns => hno ⟨y, hy, hns⟩
      rcases hUne.image c with ⟨y₁, hy₁⟩
      have hiter : ∀ k : ℕ,
          (⟨(y₁.val + k) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩ : Fin (L + 1)) ∈ img := by
        intro k
        induction k with
        | zero =>
          simpa only [Fin.eta, Nat.add_zero, Nat.mod_eq_of_lt y₁.isLt] using hy₁
        | succ k ih =>
          have hEq : succC ⟨(y₁.val + k) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩ =
              ⟨(y₁.val + (k + 1)) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩ :=
            Fin.ext (by dsimp only [succC]; rw [Nat.mod_add_mod, ← Nat.add_assoc])
          exact hEq ▸ hclosed _ ih
      have hEq : (⟨(y₁.val + ((L + 1) - y₁.val + y₀.val)) % (L + 1),
          Nat.mod_lt _ (Nat.succ_pos L)⟩ : Fin (L + 1)) = y₀ := by
        apply Fin.ext; dsimp only
        have hle : y₁.val ≤ L + 1 := Nat.le_of_lt y₁.isLt
        have hsum : y₁.val + ((L + 1) - y₁.val + y₀.val) = y₀.val + (L + 1) := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt y₀.isLt]
      exact hy₀ (hEq ▸ hiter ((L + 1) - y₁.val + y₀.val))
    rcases hstep_ex with ⟨y, hy_img, hsucc_not⟩
    let Uy : Finset (Fin (L + 1)) := U.filter fun i => c i = y
    have hUy_ne : Uy.Nonempty := by
      rcases Finset.mem_image.mp hy_img with ⟨i, hiU, hci⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨hiU, hci⟩⟩
    let t := Uy.min' hUy_ne
    have htUy : t ∈ Uy := Finset.min'_mem Uy hUy_ne
    have hct : c t = y := (Finset.mem_filter.mp htUy).2
    refine ⟨t, (Finset.mem_filter.mp htUy).1, fun j hjU hjt => ?_⟩
    by_cases hlt : t < j
    · simp only [hlt, ↓reduceIte, hct]
      intro hEq
      have hsc : succC y = c j := hEq.symm
      exact hsucc_not (hsc ▸ Finset.mem_image_of_mem c hjU)
    · simp only [hlt, ↓reduceIte, hct]
      intro hEq
      have htle : t ≤ j := Finset.min'_le Uy j (Finset.mem_filter.mpr ⟨hjU, hEq⟩)
      exact hlt (lt_of_le_of_ne htle (Ne.symm hjt))

/-- **Theorem 15 (Explicit Size-1 `L`-List Compression Witness Attaining `DS_L = L + 1`):**
For every `L ≥ 1`, the full `(L + 1)`-cube on `Fin (L + 1)` both `L`-DS-shatters `Finset.univ`
and admits an explicit deterministic zero-side-information size-1 `L`-list compression scheme. -/
theorem cyclicShift_listCompression_sharpness (L : ℕ) (hL : 1 ≤ L) :
    ListDSShatters L (Set.univ : ConceptClass (Fin (L + 1)) (Fin (L + 1))) Finset.univ ∧
    Nonempty (UnorderedListCompressionScheme
      (Set.univ : ConceptClass (Fin (L + 1)) (Fin (L + 1))) L 1 1) := by
  classical
  constructor
  · let U0 : Finset (Fin (L + 1)) := Finset.univ
    refine ⟨Finset.univ, ⟨Finset.univ_nonempty, fun f _ i => ?_⟩, fun f _ => ?_⟩
    · let S : Finset (U0 → Fin (L + 1)) :=
        Finset.univ.image fun y : Fin (L + 1) => Function.update f i y
      have hinj : Function.Injective (fun y : Fin (L + 1) => Function.update f i y) :=
        fun _ _ h => by simpa only [Function.update_self] using congrFun h i
      refine ⟨S, Finset.subset_univ _, ?_, fun g hg j hji => ?_⟩
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      · rcases Finset.mem_image.mp hg with ⟨y, _, rfl⟩; exact Function.update_of_ne hji y f
    · exact ⟨fun x => f ⟨x, Finset.mem_univ x⟩, Set.mem_univ _, fun _ => rfl⟩
  · let forbid (t y j : Fin (L + 1)) : Fin (L + 1) :=
      if t < j then ⟨(y.val + 1) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩ else y
    let recFn (T : Finset (Fin (L + 1) × Fin (L + 1))) (_ : Fin 1) (j : Fin (L + 1)) :
        Finset (Fin (L + 1)) :=
      if h : ∃ p, T = {p} then
        let p := h.choose
        if j = p.1 then {p.2} else Finset.univ.erase (forbid p.1 p.2 j)
      else Finset.univ.erase 0
    refine ⟨⟨recFn, fun T _ j => by
      dsimp only [recFn]; split_ifs
      · simpa only [Finset.card_singleton] using hL
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega,
      fun U c _ => ?_⟩⟩
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · exact ⟨∅, 0, Finset.empty_subset _, by simp only [Finset.card_empty, Nat.zero_le],
        fun x hx => False.elim (Finset.notMem_empty x hx)⟩
    · obtain ⟨t, htU, hcov⟩ := cyclicShift_forbid_exists L hUne c
      refine ⟨{t}, 0, Finset.singleton_subset_iff.mpr htU,
        by simp only [Finset.card_singleton, le_refl], fun j hjU => ?_⟩
      rw [Finset.image_singleton]
      have hexp : ∃ p : Fin (L + 1) × Fin (L + 1), ({(t, c t)} : Finset _) = {p} := ⟨(t, c t), rfl⟩
      have hch : hexp.choose = (t, c t) := (Finset.singleton_injective hexp.choose_spec).symm
      dsimp only [recFn]; simp only [hexp, ↓reduceDIte, hch]
      by_cases hjt : j = t
      · subst hjt; simp only [↓reduceIte, Finset.mem_singleton]
      · simp only [hjt, ↓reduceIte]
        exact Finset.mem_erase.mpr ⟨hcov j hjU hjt, Finset.mem_univ _⟩

end Cslib.MachineLearning.PACLearning
