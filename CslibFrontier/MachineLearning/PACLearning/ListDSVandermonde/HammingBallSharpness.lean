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
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Exact Sharpness of Generalized Hamming Balls for `L`-List DS Dimension

Establishes exact combinatorial identities and sharpness witnesses for the generalized Hamming
ball `listHammingBall m q d L = {f : Fin m → Fin q | |{i | L ≤ f i}| ≤ d}` in the `L`-list
Daniely–Shalev-Shwartz (DS) framework ([DanielyShalevShwartz2014];
[BrukhimCarmonDinurMoranYehudayoff2022]; Charikar and Pabst 2023).

## Main results

- `card_support_eq_subset`: exact count `(q - L) ^ |A| * L ^ (m - |A|)` of functions
  `Fin m → Fin q` whose above-threshold support `{i | L ≤ f i}` equals `A`.
- `card_listHammingBall`: exact cardinality
  `∑_{r ≤ d} C(m, r) * (q - L) ^ r * L ^ (m - r)` of `listHammingBall m q d L`, attaining the
  uniform `q`-ary list-DS growth bound with equality.
- `excess_listHammingBall`: exact `L`-list one-inclusion hypergraph excess
  `∑_{r ≤ d} r * C(m, r) * (q - L) ^ r * L ^ (m - r)` of `listHammingBall m q d L`.
- `listHammingBall_exact_sharpness` (**Theorem 9**): `listHammingBall m q d L` has exact
  `L`-list DS dimension `d`, attains the exact growth and excess identities, and for `1 ≤ d`
  and `L + d * L * 2 ^ m ≤ q` forces at least `d` leave-one-out mistakes under every
  deterministic `L`-list orientation.

## References

* [N. Brukhim, D. Carmon, I. Dinur, S. Moran, A. Yehudayoff, *A Characterization of Multiclass
  Learnability*][BrukhimCarmonDinurMoranYehudayoff2022]
* [A. Daniely, S. Shalev-Shwartz, *Optimal Learners for Multiclass
  Problems*][DanielyShalevShwartz2014]
-/

public section

open Finset BigOperators

namespace Cslib.MachineLearning.PACLearning

private theorem card_filter_fin_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n => i.val < k).card = k := by
  trans (Finset.univ : Finset (Fin k)).card
  · refine Finset.card_bij (fun (i : Fin n) hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro r _
      exact ⟨⟨r.val, lt_of_lt_of_le r.isLt hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, rfl⟩
  · simp only [Finset.card_univ, Fintype.card_fin]

private theorem eq_of_eval_eq_of_dropCoord_eq {ι β : Type*} {i : ι} {f g : ι → β}
    (hi : f i = g i) (hdrop : dropCoord i f = dropCoord i g) : f = g := by
  funext j
  by_cases hji : j = i
  · subst hji
    exact hi
  · exact congrFun hdrop ⟨j, hji⟩

private theorem filter_listHammingBall_support_eq {m q d L : ℕ} {A : Finset (Fin m)}
    (hA : A.card ≤ d) :
    (listHammingBall m q d L).filter
      (fun f => Finset.univ.filter (fun i : Fin m => L ≤ (f i : ℕ)) = A) =
      Finset.univ.filter
        (fun f => Finset.univ.filter (fun i : Fin m => L ≤ (f i : ℕ)) = A) := by
  ext f
  simp only [listHammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by rw [h]; exact hA, h⟩⟩

/-- Exact count of functions `Fin m → Fin q` whose set of coordinates with label at least `L`
equals a prescribed subset `A : Finset (Fin m)`. -/
theorem card_support_eq_subset {m q L : ℕ} (hq : L ≤ q) (A : Finset (Fin m)) :
    ((Finset.univ : Finset (Fin m → Fin q)).filter
      fun f => Finset.univ.filter (fun i : Fin m => L ≤ (f i : ℕ)) = A).card =
    (q - L) ^ A.card * L ^ (m - A.card) := by
  classical
  let T := Finset.univ.filter
    fun f : Fin m → Fin q => Finset.univ.filter (fun i : Fin m => L ≤ (f i : ℕ)) = A
  let hiSet : Finset (Fin q) := Finset.univ.filter fun y : Fin q => L ≤ y.val
  let loSet : Finset (Fin q) := Finset.univ.filter fun y : Fin q => y.val < L
  have hlo : loSet.card = L := card_filter_fin_lt hq
  have hhi : hiSet.card = q - L := by
    have hsplit :=
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q)))
        (p := fun y : Fin q => L ≤ y.val)
    have hneg : (Finset.univ.filter fun y : Fin q => ¬ L ≤ y.val) = loSet := by
      ext y
      simp only [loSet, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    rw [hneg, hlo, Finset.card_univ, Fintype.card_fin] at hsplit
    change hiSet.card + L = q at hsplit
    omega
  let ProdType := (A → hiSet) × ((Aᶜ : Finset (Fin m)) → loSet)
  let e : T ≃ ProdType :=
    { toFun := fun f =>
        (fun i => ⟨f.val i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hA : Finset.univ.filter (fun j : Fin m => L ≤ (f.val j : ℕ)) = A :=
              (Finset.mem_filter.mp f.property).2
            have hi : i.val ∈ Finset.univ.filter (fun j : Fin m => L ≤ (f.val j : ℕ)) := by
              rw [hA]
              exact i.property
            exact (Finset.mem_filter.mp hi).2⟩⟩,
         fun j => ⟨f.val j.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hA : Finset.univ.filter (fun k : Fin m => L ≤ (f.val k : ℕ)) = A :=
              (Finset.mem_filter.mp f.property).2
            have hnj : j.val ∉ Finset.univ.filter (fun k : Fin m => L ≤ (f.val k : ℕ)) := by
              rw [hA]
              exact Finset.mem_compl.mp j.property
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnj
            omega⟩⟩)
      invFun := fun p =>
        ⟨fun i =>
          if h : i ∈ A then (p.fst ⟨i, h⟩).val else (p.snd ⟨i, Finset.mem_compl.mpr h⟩).val,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
           ext i
           simp only [Finset.mem_filter, Finset.mem_univ, true_and]
           by_cases hi : i ∈ A
           · simp only [hi, ↓reduceDIte, iff_true]
             exact (Finset.mem_filter.mp (p.fst ⟨i, hi⟩).property).2
           · simp only [hi, ↓reduceDIte, iff_false]
             have hlt :=
               (Finset.mem_filter.mp (p.snd ⟨i, Finset.mem_compl.mpr hi⟩).property).2
             omega⟩⟩
      left_inv := fun f => by
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ A <;> simp only [hi, ↓reduceDIte]
      right_inv := fun ⟨p₁, p₂⟩ => by
        apply Prod.ext
        · funext ⟨i, hi⟩
          apply Subtype.ext
          simp only [hi, ↓reduceDIte]
        · funext ⟨j, hj⟩
          apply Subtype.ext
          have hnj : j ∉ A := Finset.mem_compl.mp hj
          simp only [hnj, ↓reduceDIte] }
  calc T.card
      = Fintype.card T := (Fintype.card_coe T).symm
    _ = Fintype.card ProdType := Fintype.card_congr e
    _ = (hiSet.card ^ A.card) * (loSet.card ^ (Aᶜ : Finset (Fin m)).card) := by
          simp only [ProdType, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
            Fintype.card_coe, Finset.card_univ]
    _ = (q - L) ^ A.card * L ^ (m - A.card) := by
          rw [hhi, hlo, Finset.card_compl, Fintype.card_fin]

/-- Exact cardinality of the generalized Hamming ball `listHammingBall m q d L`. -/
theorem card_listHammingBall (m q d L : ℕ) (hq : L ≤ q) :
    (listHammingBall m q d L).card =
      ∑ r ∈ Finset.range (d + 1), m.choose r * (q - L) ^ r * L ^ (m - r) := by
  classical
  let wt (f : Fin m → Fin q) : Finset (Fin m) := Finset.univ.filter fun i => L ≤ (f i : ℕ)
  let subD : Finset (Finset (Fin m)) := Finset.univ.filter fun A : Finset (Fin m) => A.card ≤ d
  have hfib : (listHammingBall m q d L).card =
      ∑ A ∈ subD, ((listHammingBall m q d L).filter fun f => wt f = A).card :=
    Finset.card_eq_sum_card_fiberwise (f := wt) (s := listHammingBall m q d L) (t := subD)
      fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩
  rw [hfib]
  have hterm : ∀ A ∈ subD,
      ((listHammingBall m q d L).filter fun f => wt f = A).card =
        (q - L) ^ A.card * L ^ (m - A.card) := by
    intro A hA
    rw [filter_listHammingBall_support_eq (Finset.mem_filter.mp hA).2]
    exact card_support_eq_subset hq A
  rw [Finset.sum_congr rfl hterm]
  rw [sum_filter_card_le_eq_sum_range (ι := Fin m) d (fun r => (q - L) ^ r * L ^ (m - r))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.card_fin, mul_assoc]

private theorem excess_listHammingBall_fiber_eq {m q d L : ℕ} (hq : L ≤ q) (i : Fin m)
    {u : {j : Fin m // j ≠ i} → Fin q}
    (hu : u ∈ (listHammingBall m q d L).image (dropCoord i)) :
    ((listHammingBall m q d L).filter fun c => dropCoord i c = u).card - L =
      (((listHammingBall m q d L).filter fun c => dropCoord i c = u).filter
        fun c => L ≤ (c i : ℕ)).card := by
  let B := listHammingBall m q d L
  let fib := B.filter fun c => dropCoord i c = u
  have hlo_card : (fib.filter fun c => ¬ L ≤ (c i : ℕ)).card = L := by
    obtain ⟨c₀, hc₀B, hc₀u⟩ := Finset.mem_image.mp hu
    trans (Finset.univ : Finset (Fin L)).card
    · refine Finset.card_bij
        (fun (c : Fin m → Fin q) hc => ⟨(c i).val, not_le.mp (Finset.mem_filter.mp hc).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun c₁ hc₁ c₂ hc₂ h => eq_of_eval_eq_of_dropCoord_eq (Fin.ext (Fin.mk.inj h))
          ((Finset.mem_filter.mp (Finset.mem_filter.mp hc₁).1).2.trans
            (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).2.symm))
        fun r _ => ?_
      let c' : Fin m → Fin q := Function.update c₀ i ⟨r.val, lt_of_lt_of_le r.isLt hq⟩
      have hc'B : c' ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.card_le_card fun j hj => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hlj := (Finset.mem_filter.mp hj).2
        by_cases hji : j = i
        · subst hji; simp only [c', Function.update_self] at hlj
          exact absurd r.isLt (not_lt.mpr hlj)
        · simpa only [c', Function.update_of_ne hji] using hlj).trans (Finset.mem_filter.mp hc₀B).2⟩
      have hc'u : dropCoord i c' = u := funext fun j => by
        rw [← hc₀u]; exact Function.update_of_ne j.property _ c₀
      exact ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hc'B, hc'u⟩, by
        simp only [c', Function.update_self, not_le]; exact r.isLt⟩,
        Fin.ext (by simp only [c', Function.update_self])⟩
    · simp only [Finset.card_univ, Fintype.card_fin]
  have hsplit := Finset.card_filter_add_card_filter_not (s := fib) (p := fun c => L ≤ (c i : ℕ))
  rw [hlo_card] at hsplit; dsimp only [fib, B] at hsplit; omega

/-- Exact `L`-list one-inclusion hypergraph excess of `listHammingBall m q d L`. -/
theorem excess_listHammingBall (m q d L : ℕ) (hq : L ≤ q) :
    listOneInclusionExcess L (listHammingBall m q d L) =
      ∑ r ∈ Finset.range (d + 1), r * m.choose r * (q - L) ^ r * L ^ (m - r) := by
  classical
  let B := listHammingBall m q d L
  have hex_eq_wt : listOneInclusionExcess L B =
      ∑ c ∈ B, (Finset.univ.filter fun i : Fin m => L ≤ (c i : ℕ)).card := by
    rw [listOneInclusionExcess_eq]
    have hstep1 : ∑ i : Fin m, ∑ u ∈ B.image (dropCoord i),
          ((B.filter fun c => dropCoord i c = u).card - L) =
        ∑ i : Fin m, (B.filter fun c => L ≤ (c i : ℕ)).card := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcongr : ∑ u ∈ B.image (dropCoord i), ((B.filter fun c => dropCoord i c = u).card - L) =
          ∑ u ∈ B.image (dropCoord i),
            ((B.filter fun c => dropCoord i c = u).filter fun c => L ≤ (c i : ℕ)).card :=
        Finset.sum_congr rfl fun u hu => by convert excess_listHammingBall_fiber_eq hq i hu
      rw [hcongr]
      have hrew : ∀ u, ((B.filter fun c => dropCoord i c = u).filter fun c => L ≤ (c i : ℕ)) =
          (B.filter fun c => L ≤ (c i : ℕ)).filter (fun c => dropCoord i c = u) := fun u => by
        ext c; simp only [Finset.mem_filter]; tauto
      simp_rw [hrew]
      exact (Finset.card_eq_sum_card_fiberwise (f := dropCoord i)
        (s := B.filter fun c : Fin m → Fin q => L ≤ (c i : ℕ)) (t := B.image (dropCoord i))
        fun c hc => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hc).1).symm
    rw [hstep1]; simp_rw [Finset.card_filter]; exact Finset.sum_comm
  rw [hex_eq_wt]
  let wt (f : Fin m → Fin q) : Finset (Fin m) := Finset.univ.filter fun i => L ≤ (f i : ℕ)
  let subD : Finset (Finset (Fin m)) := Finset.univ.filter fun A : Finset (Fin m) => A.card ≤ d
  rw [← Finset.sum_fiberwise_of_maps_to (g := wt) (s := B) (t := subD)
    (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩)]
  have hterm : ∀ A ∈ subD,
      ∑ c ∈ B.filter (fun f => wt f = A), (wt c).card =
        A.card * ((q - L) ^ A.card * L ^ (m - A.card)) := fun A hA => by
    have hconst : ∑ c ∈ B.filter (fun f => wt f = A), (wt c).card =
        ∑ _c ∈ B.filter (fun f => wt f = A), A.card :=
      Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1; rw [filter_listHammingBall_support_eq (Finset.mem_filter.mp hA).2]
    exact card_support_eq_subset hq A
  rw [Finset.sum_congr rfl hterm,
    sum_filter_card_le_eq_sum_range (ι := Fin m) d (fun r => r * ((q - L) ^ r * L ^ (m - r)))]
  exact Finset.sum_congr rfl fun r _ => by rw [Fintype.card_fin]; ring

private theorem hasListDSDimLe_listHammingBall (m q d L : ℕ) :
    HasListDSDimLe L d (↑(listHammingBall m q d L) : ConceptClass (Fin m) (Fin q)) := by
  classical
  intro W ⟨P, ⟨hPne, hPfib⟩, hPmem⟩
  let wP (f : W → Fin q) : ℕ := (Finset.univ.filter fun x : W => L ≤ (f x : ℕ)).card
  obtain ⟨f, hfP, hfmax⟩ := Finset.exists_max_image P wP hPne
  have hall : ∀ x : W, L ≤ (f x : ℕ) := fun x => by
    by_contra hlt
    obtain ⟨S, hSP, hScard, hSeq⟩ := hPfib f hfP x
    have hinj : Set.InjOn (fun g : W → Fin q => g x) (S : Set (W → Fin q)) :=
      fun g₁ hg₁ g₂ hg₂ hEq => by
        funext y
        by_cases hyx : y = x
        · subst hyx; exact hEq
        · exact (hSeq g₁ hg₁ y hyx).trans (hSeq g₂ hg₂ y hyx).symm
    have hex_ge : ∃ g ∈ S, L ≤ (g x : ℕ) := by
      by_contra hno
      have hall_lt : ∀ g ∈ S, (g x : ℕ) < L := fun g hg =>
        Nat.lt_of_not_ge fun hge => hno ⟨g, hg, hge⟩
      let emb : S → Fin L := fun g => ⟨(g.val x).val, hall_lt g.val g.property⟩
      have hemb : Function.Injective emb := fun g₁ g₂ h =>
        Subtype.ext (hinj g₁.property g₂.property
          (Fin.ext (by simpa only [emb] using congrArg Fin.val h)))
      have hleL : S.card ≤ L :=
        (Fintype.card_coe S).symm.trans_le
          ((Fintype.card_le_of_injective emb hemb).trans_eq (Fintype.card_fin L))
      omega
    rcases hex_ge with ⟨g, hgS, hgx⟩
    have hss : Finset.univ.filter (fun y : W => L ≤ (f y : ℕ)) ⊂
        Finset.univ.filter (fun y : W => L ≤ (g y : ℕ)) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        by_cases hyx : y = x
        · subst hyx; exact hgx
        · rw [hSeq g hgS y hyx]; exact (Finset.mem_filter.mp hy).2⟩, fun hEq => by
        have hxmem : x ∈ Finset.univ.filter (fun y : W => L ≤ (f y : ℕ)) := by
          rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgx⟩
        exact hlt (Finset.mem_filter.mp hxmem).2⟩
    have hgt : wP f < wP g := Finset.card_lt_card hss
    have hle := hfmax g (hSP hgS)
    omega
  obtain ⟨c, hcB, hcf⟩ := hPmem f hfP
  have hsub : W ⊆ Finset.univ.filter (fun i : Fin m => L ≤ (c i : ℕ)) := fun i hiW =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcf ⟨i, hiW⟩]; exact hall ⟨i, hiW⟩⟩
  exact (Finset.card_le_card hsub).trans (Finset.mem_filter.mp (Finset.mem_coe.mp hcB)).2

private theorem exists_listDSShatters_listHammingBall (m q d L : ℕ) (hL : 1 ≤ L) (hLq : L < q)
    (hdm : d ≤ m) :
    ∃ W : Finset (Fin m), W.card = d ∧
      ListDSShatters L (↑(listHammingBall m q d L) : ConceptClass (Fin m) (Fin q)) W := by
  classical
  let W : Finset (Fin m) := Finset.univ.filter fun i : Fin m => i.val < d
  have hWcard : W.card = d := card_filter_fin_lt hdm
  have hqpos : 0 < q := by omega
  have : Nonempty (Fin q) := ⟨⟨0, hqpos⟩⟩
  refine ⟨W, hWcard, Finset.univ, ⟨Finset.univ_nonempty, fun f _ x => ?_⟩, fun f _ => ?_⟩
  · let S : Finset (W → Fin q) := Finset.univ.image fun y : Fin q => Function.update f x y
    have hinj : Function.Injective (fun y : Fin q => Function.update f x y) := fun _ _ h => by
      simpa only [Function.update_self] using congrFun h x
    refine ⟨S, Finset.subset_univ _, ?_, fun g hg y hyx => ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]; omega
    · rcases Finset.mem_image.mp hg with ⟨y, _, rfl⟩; exact Function.update_of_ne hyx y f
  · let c : Fin m → Fin q := fun i => if h : i ∈ W then f ⟨i, h⟩ else ⟨0, hqpos⟩
    refine ⟨c, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
      fun x => by simp only [c, x.property, ↓reduceDIte]⟩
    refine (Finset.card_le_card fun i hi => by
      by_contra hni
      have hli := (Finset.mem_filter.mp hi).2
      simp only [c, hni, ↓reduceDIte] at hli; omega).trans (le_of_eq hWcard)

private theorem excess_le_sum_orientation_mistakes {m q L : ℕ} (B : Finset (Fin m → Fin q))
    (ϕ : (i : Fin m) → (({j : Fin m // j ≠ i} → Fin q) → Finset (Fin q)))
    (hϕ : ∀ i u, (ϕ i u).card ≤ L) :
    listOneInclusionExcess L B ≤
      ∑ c ∈ B, (Finset.univ.filter fun i : Fin m => c i ∉ ϕ i (dropCoord i c)).card := by
  classical
  rw [listOneInclusionExcess_eq]
  have hrhs : ∑ c ∈ B, (Finset.univ.filter fun i : Fin m => c i ∉ ϕ i (dropCoord i c)).card =
      ∑ i : Fin m, (B.filter fun c => c i ∉ ϕ i (dropCoord i c)).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.card_eq_sum_card_fiberwise (f := dropCoord i)
    (s := B.filter fun c => c i ∉ ϕ i (dropCoord i c)) (t := B.image (dropCoord i))
    fun c hc => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hc).1]
  refine Finset.sum_le_sum fun u _ => ?_
  let fib := B.filter fun c => dropCoord i c = u
  have hsub_hit : (fib.filter fun c => c i ∈ ϕ i u).card ≤ L :=
    (card_filter_eval_mem_le_of_dropCoord_eq
      (fun c hc => (Finset.mem_filter.mp hc).2) (ϕ i u)).trans (hϕ i u)
  have hsplit := Finset.card_filter_add_card_filter_not (s := fib) (p := fun c => c i ∈ ϕ i u)
  have hfilt_eq :
      (B.filter fun c => c i ∉ ϕ i (dropCoord i c)).filter (fun c => dropCoord i c = u) =
      fib.filter fun c => c i ∉ ϕ i u := by
    ext c; simp only [fib, Finset.mem_filter]
    exact ⟨fun ⟨⟨hcB, hnot⟩, rfl⟩ => ⟨⟨hcB, rfl⟩, hnot⟩,
      fun ⟨⟨hcB, rfl⟩, hnot⟩ => ⟨⟨hcB, hnot⟩, rfl⟩⟩
  rw [hfilt_eq]; dsimp only [fib] at hsplit hsub_hit ⊢; omega

private theorem mul_card_lt_excess_listHammingBall {m q d L : ℕ}
    (hL : 1 ≤ L) (hdm : d ≤ m) (hd1 : 1 ≤ d) (hqbig : L + d * L * 2 ^ m ≤ q) :
    (d - 1) * (listHammingBall m q d L).card <
      listOneInclusionExcess L (listHammingBall m q d L) := by
  have hq : L ≤ q := by omega
  rw [card_listHammingBall m q d L hq, excess_listHammingBall m q d L hq,
    Finset.sum_range_succ, Finset.sum_range_succ, Nat.mul_add, Finset.mul_sum]
  let term (r : ℕ) : ℕ := m.choose r * (q - L) ^ r * L ^ (m - r)
  have hle_diff : ∑ r ∈ Finset.range d, (d - 1) * term r ≤
      (∑ r ∈ Finset.range d, r * term r) + ∑ r ∈ Finset.range d, (d - 1 - r) * term r := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r hr => le_of_eq ?_
    have hlt : r < d := Finset.mem_range.mp hr
    have h1 : d - 1 = r + (d - 1 - r) := by omega
    calc (d - 1) * term r = (r + (d - 1 - r)) * term r := by rw [← h1]
      _ = r * term r + (d - 1 - r) * term r := Nat.add_mul _ _ _
  have hL_le_qL : L ≤ q - L := by
    have h1 : L ≤ d * L * 2 ^ m := by
      calc L = 1 * L * 1 := by ring
        _ ≤ d * L * 2 ^ m :=
          Nat.mul_le_mul (Nat.mul_le_mul_right L hd1) (Nat.one_le_pow _ _ (by omega))
    omega
  have hterm_le : ∀ r ∈ Finset.range d,
      (d - 1 - r) * term r ≤ d * m.choose r * ((q - L) ^ (d - 1) * L ^ (m - d + 1)) := by
    intro r hr
    have hlt : r < d := Finset.mem_range.mp hr
    have hpow_le : (q - L) ^ r * L ^ (m - r) ≤ (q - L) ^ (d - 1) * L ^ (m - d + 1) := by
      have h2 : (q - L) ^ r * L ^ (d - 1 - r) ≤ (q - L) ^ (d - 1) := by
        calc (q - L) ^ r * L ^ (d - 1 - r)
            ≤ (q - L) ^ r * (q - L) ^ (d - 1 - r) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL_le_qL _)
          _ = (q - L) ^ (r + (d - 1 - r)) := (pow_add _ _ _).symm
          _ = (q - L) ^ (d - 1) := by congr 1; omega
      calc (q - L) ^ r * L ^ (m - r)
          = (q - L) ^ r * (L ^ (d - 1 - r) * L ^ (m - d + 1)) := by
            rw [show m - r = (d - 1 - r) + (m - d + 1) by omega, pow_add]
        _ = ((q - L) ^ r * L ^ (d - 1 - r)) * L ^ (m - d + 1) := by ring
        _ ≤ (q - L) ^ (d - 1) * L ^ (m - d + 1) := Nat.mul_le_mul_right _ h2
    calc (d - 1 - r) * term r
        = (d - 1 - r) * m.choose r * ((q - L) ^ r * L ^ (m - r)) := by dsimp only [term]; ring
      _ ≤ d * m.choose r * ((q - L) ^ (d - 1) * L ^ (m - d + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hpow_le
  have hchoose_lt : ∑ r ∈ Finset.range d, m.choose r < 2 ^ m := by
    have h := sum_range_choose_lt_two_pow (n := m) (k := d - 1) (by omega)
    rwa [Nat.sub_add_cancel hd1] at h
  have hpos_pow : 0 < (q - L) ^ (d - 1) * L ^ (m - d) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hlow_lt : ∑ r ∈ Finset.range d, (d - 1 - r) * term r < term d := by
    calc ∑ r ∈ Finset.range d, (d - 1 - r) * term r
        ≤ ∑ r ∈ Finset.range d, d * m.choose r * ((q - L) ^ (d - 1) * L ^ (m - d + 1)) :=
          Finset.sum_le_sum hterm_le
      _ = (∑ r ∈ Finset.range d, m.choose r) * (d * L * ((q - L) ^ (d - 1) * L ^ (m - d))) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by rw [pow_succ]; ring
      _ < 2 ^ m * (d * L * ((q - L) ^ (d - 1) * L ^ (m - d))) :=
          Nat.mul_lt_mul_of_pos_right hchoose_lt (Nat.mul_pos (Nat.mul_pos hd1 hL) hpos_pow)
      _ = (d * L * 2 ^ m) * ((q - L) ^ (d - 1) * L ^ (m - d)) := by ring
      _ ≤ (q - L) * ((q - L) ^ (d - 1) * L ^ (m - d)) := Nat.mul_le_mul_right _ (by omega)
      _ = (q - L) ^ d * L ^ (m - d) := by
          rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hd1]
      _ ≤ m.choose d * ((q - L) ^ d * L ^ (m - d)) := Nat.le_mul_of_pos_left _ (Nat.choose_pos hdm)
      _ = term d := by dsimp only [term]; ring
  have hd_term : (d - 1) * term d + term d = d * term d := by
    calc (d - 1) * term d + term d = ((d - 1) + 1) * term d := by ring
      _ = d * term d := by rw [Nat.sub_add_cancel hd1]
  have hterm_eq : ∀ r, r * m.choose r * (q - L) ^ r * L ^ (m - r) = r * term r := fun r => by
    dsimp only [term]; ring
  simp_rw [hterm_eq]
  change (∑ r ∈ Finset.range d, (d - 1) * term r) + (d - 1) * term d <
    (∑ r ∈ Finset.range d, r * term r) + d * term d
  omega

/-- **Theorem 9 (Exact Sharpness & Non-Vacuity Witness — Generalized Hamming Ball):**
For all `m, q, d, L : ℕ` with `1 ≤ L < q` and `d ≤ m`, `listHammingBall m q d L` has exact
`L`-list DS dimension `d`, attains the uniform `q`-ary list-DS growth bound with exact equality,
has exact excess `∑_{r ≤ d} r * C(m, r) * (q - L)^r * L^(m - r)`, and for `1 ≤ d` and
`L + d * L * 2 ^ m ≤ q` forces at least `d` leave-one-out mistakes under every deterministic
`L`-list orientation. -/
theorem listHammingBall_exact_sharpness (m q d L : ℕ) (hL : 1 ≤ L) (hLq : L < q) (hdm : d ≤ m) :
    HasListDSDimLe L d (↑(listHammingBall m q d L) : ConceptClass (Fin m) (Fin q)) ∧
    (∃ W : Finset (Fin m), W.card = d ∧
      ListDSShatters L (↑(listHammingBall m q d L) : ConceptClass (Fin m) (Fin q)) W) ∧
    (listHammingBall m q d L).card =
      ∑ r ∈ Finset.range (d + 1), m.choose r * (q - L) ^ r * L ^ (m - r) ∧
    listOneInclusionExcess L (listHammingBall m q d L) =
      ∑ r ∈ Finset.range (d + 1), r * m.choose r * (q - L) ^ r * L ^ (m - r) ∧
    (1 ≤ d → L + d * L * 2 ^ m ≤ q →
      ∀ ϕ : (i : Fin m) → (({j : Fin m // j ≠ i} → Fin q) → Finset (Fin q)),
        (∀ i u, (ϕ i u).card ≤ L) →
        ∃ c ∈ listHammingBall m q d L,
          d ≤ (Finset.univ.filter fun i : Fin m => c i ∉ ϕ i (dropCoord i c)).card) := by
  have hq : L ≤ q := Nat.le_of_lt hLq
  refine ⟨hasListDSDimLe_listHammingBall m q d L,
    exists_listDSShatters_listHammingBall m q d L hL hLq hdm,
    card_listHammingBall m q d L hq, excess_listHammingBall m q d L hq,
    fun hd1 hqbig ϕ hϕ => ?_⟩
  let B := listHammingBall m q d L
  have hsum_ge := excess_le_sum_orientation_mistakes B ϕ hϕ
  have hstrict := mul_card_lt_excess_listHammingBall hL hdm hd1 hqbig
  by_contra hall_lt
  have hall_le : ∀ c ∈ B,
      (Finset.univ.filter fun i : Fin m => c i ∉ ϕ i (dropCoord i c)).card ≤ d - 1 := fun c hc => by
    by_contra hgt; exact hall_lt ⟨c, hc, by omega⟩
  have hsum_le : ∑ c ∈ B, (Finset.univ.filter fun i : Fin m => c i ∉ ϕ i (dropCoord i c)).card ≤
      (d - 1) * B.card :=
    (Finset.sum_le_sum hall_le).trans_eq (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  dsimp only [B] at hsum_ge hsum_le
  omega

end Cslib.MachineLearning.PACLearning
