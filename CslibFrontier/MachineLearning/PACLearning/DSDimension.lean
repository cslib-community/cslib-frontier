/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.DSDimension.Core
public import CslibFrontier.MachineLearning.PACLearning.NatarajanDimension
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiclass Dimension Hierarchy, Equivalence, and Separations

Building on `GraphDimension.lean`, `DSDimension/Core.lean`, and `NatarajanDimension.lean`, this
module establishes:

1. **The universal hierarchy** `natarajanDim C ≤ dsDim C ≤ graphDim C`.
2. **Quantitative equivalence over finite label spaces** [BenDavidCesaBianchiHausslerLong1995]:
   `graphDim C ≤ 4 * natarajanDim C * (⌊log₂ |β|⌋ + 2)`, so `HasFiniteDSDim`, `HasFiniteGraphDim`,
   and `HasFiniteNatarajanDim` coincide whenever `β` is finite.
3. **Strict separations** at both inequalities:
   - `hexagonClass`: `natarajanDim = 1 < 2 = dsDim = graphDim` on `Fin 2 → Fin 3`
     [DanielyShalevShwartz2014; BrukhimCarmonDinurMoranYehudayoff2022].
   - `revealingSetClass α`: `natarajanDim = dsDim = 1 < ⊤ = graphDim` on infinite domains
     [BenDavidCesaBianchiHausslerLong1995; DanielyShalevShwartz2014].

## Main results

- `NatarajanShatters.dsShatters`, `NatarajanShatters.graphShatters`, `natarajanDim_le_dsDim`,
  `natarajanDim_le_graphDim`: multiclass shattering and dimension inequalities.
- `GraphShatters.two_pow_card_le_natarajanSum`, `natarajanSum_two_mul_lt_two_pow`,
  `card_le_of_graphShatters`, `graphDim_le_mul_natarajanDim`, `dsDim_le_mul_natarajanDim`,
  `hasFiniteDSDim_iff_hasFiniteNatarajanDim`, `hasFiniteGraphDim_iff_hasFiniteNatarajanDim`.
- `natarajanDim_hexagonClass`, `dsDim_hexagonClass`, `graphDim_hexagonClass`.
- `natarajanDim_revealingSetClass`, `dsDim_revealingSetClass`,
  `graphDim_revealingSetClass_of_infinite`.

## References

* [S. Ben-David, N. Cesa-Bianchi, D. Haussler, P. M. Long, *Characterizations of Learnability for
  Classes of `{0, …, n}`-Valued Functions*][BenDavidCesaBianchiHausslerLong1995]
* [N. Brukhim, D. Carmon, I. Dinur, S. Moran, A. Yehudayoff, *A Characterization of Multiclass
  Learnability*][BrukhimCarmonDinurMoranYehudayoff2022]
* [A. Daniely, S. Shalev-Shwartz, *Optimal Learners for Multiclass
  Problems*][DanielyShalevShwartz2014]
* [B. K. Natarajan, *On Learning Sets and Functions*][Natarajan1989]
-/

public section

open Finset

namespace Cslib.MachineLearning.PACLearning

variable {α β : Type*}

/-! ### The multiclass dimension hierarchy `natarajanDim ≤ dsDim ≤ graphDim` -/

/-- Every finite N-shattered set is DS-shattered via its embedded `2 ^ |W|` Boolean hypercube. -/
theorem NatarajanShatters.dsShatters {C : ConceptClass α β} {W : Finset α}
    (hW : NatarajanShatters C ↑W) : DSShatters C ↑W := by
  classical
  obtain ⟨f₀, f₁, hne, h⟩ := hW
  let cubeMap : Finset α → (↑W → β) := fun B x => if x.val ∈ B then f₀ x.val else f₁ x.val
  refine ⟨W.powerset.image cubeMap, fun _ hg => ?_,
    ⟨⟨cubeMap ∅, mem_image_of_mem _ (empty_mem_powerset W)⟩, fun _ hg i => ?_⟩⟩
  · rcases mem_image.mp (mem_coe.mp hg) with ⟨B, hBW, rfl⟩
    obtain ⟨c, hc, h₀, h₁⟩ := h ↑B (coe_subset.mpr (mem_powerset.mp hBW))
    refine ⟨c, hc, funext fun ⟨x, hxW⟩ => ?_⟩
    by_cases hxB : x ∈ B
    · simpa [cubeMap, hxB] using h₀ x hxB
    · simpa [cubeMap, hxB] using h₁ x ⟨hxW, hxB⟩
  · rcases mem_image.mp hg with ⟨B, hBW, rfl⟩
    let B' : Finset α := if i.val ∈ B then B.erase i.val else insert i.val B
    have hB'W : B' ∈ W.powerset := mem_powerset.mpr <| by
      dsimp only [B']
      split_ifs
      · exact (erase_subset _ _).trans (mem_powerset.mp hBW)
      · exact insert_subset i.property (mem_powerset.mp hBW)
    refine ⟨cubeMap B', mem_image_of_mem _ hB'W, ?_, fun j hj => ?_⟩
    · by_cases hiB : i.val ∈ B <;>
        simp [cubeMap, B', hiB, hne i.val i.property, (hne i.val i.property).symm]
    · have hij : j.val ≠ i.val := fun heq => hj (Subtype.ext heq)
      by_cases hiB : i.val ∈ B <;> simp [cubeMap, B', hiB, hij]

/-- Every N-shattered set is G-shattered. -/
theorem NatarajanShatters.graphShatters {C : ConceptClass α β} {W : Set α}
    (hW : NatarajanShatters C W) : GraphShatters C W :=
  let ⟨f₀, _, hne, h⟩ := hW
  ⟨f₀, fun B hB => let ⟨c, hc, h₀, h₁⟩ := h B hB
    ⟨c, hc, h₀, fun x hx => h₁ x hx ▸ (hne x hx.1).symm⟩⟩

/-- The Natarajan dimension never exceeds the Daniely–Shalev-Shwartz dimension. -/
theorem natarajanDim_le_dsDim (C : ConceptClass α β) : natarajanDim C ≤ dsDim C :=
  natarajanDim_le_iff.mpr fun _ hW => hW.dsShatters.card_le_dsDim

/-- The Natarajan dimension never exceeds the graph dimension. -/
theorem natarajanDim_le_graphDim (C : ConceptClass α β) : natarajanDim C ≤ graphDim C :=
  (natarajanDim_le_dsDim C).trans (dsDim_le_graphDim C)

/-! ### Quantitative equivalence over finite label spaces (`O(d log |β|)`) -/

/-- If `C` G-shatters `W` and N-shatters no finite set of size exceeding `d`, then
`2 ^ |W| ≤ natarajanSum |W| |β| d`. -/
theorem GraphShatters.two_pow_card_le_natarajanSum [Fintype β] {C : ConceptClass α β}
    {W : Finset α} {d : ℕ} (hW : GraphShatters C ↑W)
    (hd : ∀ V : Finset α, NatarajanShatters C ↑V → V.card ≤ d) :
    2 ^ W.card ≤ natarajanSum W.card (Fintype.card β) d := by
  classical
  obtain ⟨f, hf⟩ := hW
  let e : Fin W.card → α := fun i => (W.equivFin.symm i).val
  let proj : (Fin W.card → β) → Finset (Fin W.card) :=
    fun g => Finset.univ.filter fun i => g i = f (e i)
  have hsurj : (Set.univ : Set (Finset (Fin W.card))) ⊆ proj '' ((· ∘ e) '' C) := fun s _ => by
    obtain ⟨c, hc, h₀, h₁⟩ := hf {x ∈ (↑W : Set α) | ∃ i ∈ s, e i = x} fun _ hx => hx.1
    refine ⟨c ∘ e, ⟨c, hc, rfl⟩, ext fun i => ?_⟩
    simp only [proj, mem_filter, mem_univ, true_and, Function.comp_apply]
    refine ⟨fun hceq => by_contra fun his => h₁ (e i) ⟨(W.equivFin.symm i).property, ?_⟩ hceq,
      fun his => h₀ (e i) ⟨(W.equivFin.symm i).property, i, his, rfl⟩⟩
    rintro ⟨_, ⟨j, hjs, hej⟩⟩
    exact his (W.equivFin.symm.injective (Subtype.ext hej) ▸ hjs)
  calc 2 ^ W.card
      = (Set.univ : Set (Finset (Fin W.card))).ncard := by simp [Set.ncard_univ]
    _ ≤ (proj '' ((· ∘ e) '' C)).ncard := Set.ncard_le_ncard hsurj (Set.toFinite _)
    _ ≤ ((· ∘ e) '' C).ncard := Set.ncard_image_le (Set.toFinite _)
    _ ≤ natarajanSum W.card (Fintype.card β) d := ncard_restriction_le_natarajanSum hd e

/-- Numerical contradiction for [BenDavidCesaBianchiHausslerLong1995]: at `s = 2 d (⌊log₂ k⌋ + 2)`
with `d > 0` and `k > 0`, `2 ^ (2 s) ≤ natarajanSum (2 s) k d` is impossible. -/
theorem natarajanSum_two_mul_lt_two_pow {d k : ℕ} (hdpos : 0 < d) (hkpos : 0 < k) :
    let s := 2 * d * (Nat.log 2 k + 2)
    natarajanSum (2 * s) k d < 2 ^ (2 * s) := by
  intro s
  by_contra hnot
  have hsum : 2 ^ (2 * s) ≤ natarajanSum (2 * s) k d := not_lt.mp hnot
  have hnatar := natarajanSum_le_sum_choose_mul (2 * s) d hkpos
  have hmul3 : 2 ^ (2 * s) * 3 ^ (2 * s) ≤ 3 ^ d * 4 ^ (2 * s) * k ^ (2 * d) := by
    calc 2 ^ (2 * s) * 3 ^ (2 * s)
        ≤ (∑ i ∈ range (d + 1), (2 * s).choose i) * 3 ^ (2 * s) * k ^ (2 * d) := by
          have := Nat.mul_le_mul_right (3 ^ (2 * s)) (hsum.trans hnatar)
          linarith
      _ ≤ 3 ^ d * 4 ^ (2 * s) * k ^ (2 * d) :=
          Nat.mul_le_mul_right _ (Cslib.sum_range_choose_mul_pow_le 3 (2 * s) d)
  have h4split : (4 : ℕ) ^ (2 * s) = 2 ^ (2 * s) * 4 ^ s := by
    calc (4 : ℕ) ^ (2 * s) = (2 ^ 2 * 4) ^ s := by rw [pow_mul]; rfl
      _ = 2 ^ (2 * s) * 4 ^ s := by rw [mul_pow, ← pow_mul]
  have h9eq : (3 : ℕ) ^ (2 * s) = 9 ^ s := by
    calc (3 : ℕ) ^ (2 * s) = (3 ^ 2) ^ s := pow_mul 3 2 s
      _ = 9 ^ s := rfl
  have h9le : 9 ^ s ≤ 4 ^ s * (3 ^ d * k ^ (2 * d)) := by
    refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 ^ (2 * s))
    calc 2 ^ (2 * s) * 9 ^ s = 2 ^ (2 * s) * 3 ^ (2 * s) := by rw [h9eq]
      _ ≤ 3 ^ d * (2 ^ (2 * s) * 4 ^ s) * k ^ (2 * d) := by rwa [h4split] at hmul3
      _ = 2 ^ (2 * s) * (4 ^ s * (3 ^ d * k ^ (2 * d))) := by ring
  have hcoeff_lt : 3 ^ d * k ^ (2 * d) < 2 ^ s := by
    have h3lt : 3 ^ d < 2 ^ (2 * d) := by
      calc 3 ^ d < 4 ^ d := Nat.pow_lt_pow_left (by decide) hdpos.ne'
        _ = 2 ^ (2 * d) := by rw [pow_mul]; rfl
    have hkle : k ^ (2 * d) ≤ 2 ^ ((Nat.log 2 k + 1) * (2 * d)) := by
      calc k ^ (2 * d) ≤ (2 ^ (Nat.log 2 k + 1)) ^ (2 * d) :=
            Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) k).le _
        _ = 2 ^ ((Nat.log 2 k + 1) * (2 * d)) := by rw [← pow_mul]
    calc 3 ^ d * k ^ (2 * d)
        < 2 ^ (2 * d) * k ^ (2 * d) := Nat.mul_lt_mul_of_pos_right h3lt (by positivity)
      _ ≤ 2 ^ (2 * d) * 2 ^ ((Nat.log 2 k + 1) * (2 * d)) := Nat.mul_le_mul_left _ hkle
      _ = 2 ^ s := by
        rw [← pow_add]
        congr 1
        dsimp only [s]
        ring
  have h9lt8 : 9 ^ s < 8 ^ s := by
    calc 9 ^ s ≤ 4 ^ s * (3 ^ d * k ^ (2 * d)) := h9le
      _ < 4 ^ s * 2 ^ s := Nat.mul_lt_mul_of_pos_left hcoeff_lt (by positivity)
      _ = 8 ^ s := (mul_pow 4 2 s).symm
  exact absurd h9lt8 (not_lt_of_ge (Nat.pow_le_pow_left (by decide : 8 ≤ 9) s))

/-- **Ben-David–Cesa-Bianchi–Haussler–Long `O(d log |β|)` graph-dimension bound**
[BenDavidCesaBianchiHausslerLong1995]: over a finite label space `β`, if every finite N-shattered
set of `C` has size at most `d`, then every finite G-shattered set of `C` has size at most
`4 * d * (⌊log₂ |β|⌋ + 2)`. -/
theorem card_le_of_graphShatters [Fintype β] {C : ConceptClass α β} {W : Finset α} {d : ℕ}
    (hW : GraphShatters C ↑W) (hd : ∀ V : Finset α, NatarajanShatters C ↑V → V.card ≤ d) :
    W.card ≤ 4 * d * (Nat.log 2 (Fintype.card β) + 2) := by
  set k := Fintype.card β
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · have : IsEmpty β := Fintype.card_eq_zero_iff.mp hk0
    rcases W.eq_empty_or_nonempty with rfl | ⟨x, _⟩
    · simp
    · exact isEmptyElim (hW.choose x)
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · have h := hW.two_pow_card_le_natarajanSum hd
    rw [natarajanSum_zero_right] at h
    by_contra hne
    have : 1 < 2 ^ W.card := Nat.one_lt_pow (by omega) (by decide)
    omega
  set s := 2 * d * (Nat.log 2 k + 2)
  suffices hlt : W.card < 2 * s by
    have : 2 * s = 4 * d * (Nat.log 2 k + 2) := by dsimp only [s]; ring
    omega
  by_contra hge
  obtain ⟨V, hVW, hVcard⟩ := exists_subset_card_eq (not_lt.mp hge)
  have hsum : 2 ^ (2 * s) ≤ natarajanSum (2 * s) k d := by
    simpa only [hVcard] using (hW.subset (coe_subset.mpr hVW)).two_pow_card_le_natarajanSum hd
  exact absurd hsum (not_le_of_gt (natarajanSum_two_mul_lt_two_pow hdpos hkpos))

/-- Over a finite label space, `graphDim C ≤ 4 * natarajanDim C * (⌊log₂ |β|⌋ + 2)`. -/
theorem graphDim_le_mul_natarajanDim [Fintype β] (C : ConceptClass α β) :
    graphDim C ≤ 4 * natarajanDim C * (Nat.log 2 (Fintype.card β) + 2) := by
  rcases eq_or_ne (natarajanDim C) ⊤ with htop | hfin
  · simp [htop]
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hfin
    rw [← hd]
    refine graphDim_le_iff.mpr fun W hW => ?_
    exact_mod_cast card_le_of_graphShatters hW fun V hV =>
      Nat.cast_le.mp (hd ▸ hV.card_le_natarajanDim)

/-- Over a finite label space, `dsDim C ≤ 4 * natarajanDim C * (⌊log₂ |β|⌋ + 2)`. -/
theorem dsDim_le_mul_natarajanDim [Fintype β] (C : ConceptClass α β) :
    dsDim C ≤ 4 * natarajanDim C * (Nat.log 2 (Fintype.card β) + 2) :=
  (dsDim_le_graphDim C).trans (graphDim_le_mul_natarajanDim C)

/-- Over a finite label space, `graphDim C` is finite iff `natarajanDim C` is finite. -/
theorem hasFiniteGraphDim_iff_hasFiniteNatarajanDim [Finite β] (C : ConceptClass α β) :
    HasFiniteGraphDim C ↔ HasFiniteNatarajanDim C := by
  have := Fintype.ofFinite β
  refine ⟨fun h => ne_top_of_le_ne_top h (natarajanDim_le_graphDim C), fun h => ?_⟩
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp h
  refine ne_top_of_le_ne_top (ENat.natCast_ne_top (4 * d * (Nat.log 2 (Fintype.card β) + 2))) ?_
  simpa only [← hd, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using graphDim_le_mul_natarajanDim C

/-- Over a finite label space, `dsDim C` is finite iff `natarajanDim C` is finite. -/
theorem hasFiniteDSDim_iff_hasFiniteNatarajanDim [Finite β] (C : ConceptClass α β) :
    HasFiniteDSDim C ↔ HasFiniteNatarajanDim C :=
  ⟨fun h => ne_top_of_le_ne_top h (natarajanDim_le_dsDim C),
    fun h => ne_top_of_le_ne_top ((hasFiniteGraphDim_iff_hasFiniteNatarajanDim C).mpr h)
      (dsDim_le_graphDim C)⟩

/-! ### Separation 1: Finite-label (`|β| = 3`) separation `natarajanDim < dsDim` -/

/-- The 6-cycle ("hexagon") concept class `{f : Fin 2 → Fin 3 | f 0 ≠ f 1}` on two points and
three labels [DanielyShalevShwartz2014; BrukhimCarmonDinurMoranYehudayoff2022]. -/
@[expose] def hexagonClass : ConceptClass (Fin 2) (Fin 3) :=
  {f | f 0 ≠ f 1}

/-- `hexagonClass` has Natarajan dimension `1`: no `2 × 2` Cartesian product fits inside the
off-diagonal of `Fin 3 × Fin 3`. -/
theorem natarajanDim_hexagonClass : natarajanDim hexagonClass = 1 := by
  refine le_antisymm (natarajanDim_le_iff.mpr fun W hW => ?_) ?_
  · by_contra hgt
    have hcard2 : 2 ≤ W.card := by
      have : ¬ W.card ≤ 1 := fun h => hgt (by exact_mod_cast h)
      omega
    obtain rfl : W = Finset.univ :=
      eq_univ_of_card W (le_antisymm (card_le_univ W) (by simpa using hcard2))
    obtain ⟨f₀, f₁, hne, h⟩ := hW
    obtain ⟨_, hc_all, ha₀, _⟩ := h ↑(Finset.univ : Finset (Fin 2)) Set.Subset.rfl
    obtain ⟨_, hc_emp, _, he₁⟩ := h ∅ (Set.empty_subset _)
    obtain ⟨_, hc_0, h0₀, h0₁⟩ := h {0} (by simp)
    obtain ⟨_, hc_1, h1₀, h1₁⟩ := h {1} (by simp)
    let S₀ : Finset (Fin 3) := {f₀ 0, f₁ 0}
    let S₁ : Finset (Fin 3) := {f₀ 1, f₁ 1}
    have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun y hy0 hy1 => by
      simp only [S₀, S₁, mem_insert, mem_singleton] at hy0 hy1
      rcases hy0 with rfl | rfl <;> rcases hy1 with h | h
      · rw [← ha₀ 0 (by simp), ← ha₀ 1 (by simp)] at h
        exact hc_all h
      · rw [← h0₀ 0 rfl, ← h0₁ 1 ⟨by simp, by decide⟩] at h
        exact hc_0 h
      · rw [← h1₁ 0 ⟨by simp, by decide⟩, ← h1₀ 1 rfl] at h
        exact hc_1 h
      · rw [← he₁ 0 (by simp), ← he₁ 1 (by simp)] at h
        exact hc_emp h
    have hcard4 : (S₀ ∪ S₁).card = 4 := by
      rw [card_union_of_disjoint hdisj, card_pair (hne 0 (by simp)), card_pair (hne 1 (by simp))]
    have hle3 : (S₀ ∪ S₁).card ≤ 3 := (card_le_univ _).trans_eq (by simp)
    omega
  · have hsh : NatarajanShatters hexagonClass (↑({0} : Finset (Fin 2)) : Set (Fin 2)) := by
      refine ⟨fun _ => 0, fun _ => 1, fun _ _ => by simp, fun B hB => ?_⟩
      by_cases h0B : (0 : Fin 2) ∈ B
      · exact ⟨![0, 2], by simp [hexagonClass],
          fun x hx => by simp [show x = 0 by simpa using hB hx],
          fun x hx => ((show x = 0 by simpa using hx.1) ▸ hx.2 <| h0B).elim⟩
      · exact ⟨![1, 2], by simp [hexagonClass],
          fun x hx => (h0B <| (show x = 0 by simpa using hB hx) ▸ hx).elim,
          fun x hx => by simp [show x = 0 by simpa using hx.1]⟩
    simpa using hsh.card_le_natarajanDim

/-- `hexagonClass` DS-shatters `{0, 1}` as a 2-dimensional 6-cycle pseudo-cube, so
`dsDim hexagonClass = 2`. -/
theorem dsDim_hexagonClass : dsDim hexagonClass = 2 := by
  refine le_antisymm
    (dsDim_le_iff.mpr fun W _ => by exact_mod_cast (card_le_univ W).trans_eq (by simp)) ?_
  classical
  let W : Finset (Fin 2) := Finset.univ
  let x₀ : (↑W : Set (Fin 2)) := ⟨0, mem_univ 0⟩
  let x₁ : (↑W : Set (Fin 2)) := ⟨1, mem_univ 1⟩
  let P : Finset (↑W → Fin 3) := Finset.univ.filter fun g => g x₀ ≠ g x₁
  have hsh : DSShatters hexagonClass ↑W := by
    refine ⟨P, fun g hg => ⟨fun u => g ⟨u, mem_univ u⟩, (mem_filter.mp hg).2,
        funext fun ⟨_, _⟩ => rfl⟩,
      ⟨⟨fun x => if x = x₀ then 0 else 1, by simp [P, x₀, x₁]⟩, fun f _ i => ?_⟩⟩
    obtain ⟨b, hb0, hb1⟩ := (by decide : ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ b) (f x₀) (f x₁)
    refine ⟨Function.update f i b, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_,
      fun _ hj => Function.update_of_ne hj b f⟩
    · rcases i with ⟨u, _⟩
      fin_cases u
      · change Function.update f x₀ b x₀ ≠ Function.update f x₀ b x₁
        rw [Function.update_self, Function.update_of_ne (by decide : x₁ ≠ x₀)]
        exact hb1
      · change Function.update f x₁ b x₀ ≠ Function.update f x₁ b x₁
        rw [Function.update_self, Function.update_of_ne (by decide : x₀ ≠ x₁)]
        exact hb0.symm
    · rcases i with ⟨u, _⟩
      fin_cases u
      · exact hb0
      · exact hb1
  simpa [W] using hsh.card_le_dsDim

/-- `hexagonClass` also has graph dimension `2`. -/
theorem graphDim_hexagonClass : graphDim hexagonClass = 2 :=
  le_antisymm (graphDim_le_iff.mpr fun W _ => by exact_mod_cast (card_le_univ W).trans_eq (by simp))
    (dsDim_hexagonClass ▸ dsDim_le_graphDim hexagonClass)

/-! ### Separation 2: Infinite-label separation `dsDim = 1 < ⊤ = graphDim` -/

/-- Revealing-subset concept associated with `B : Finset α`: outputs `none` on `B` and reveals the
entire active set `some B` outside `B` [BenDavidCesaBianchiHausslerLong1995;
DanielyShalevShwartz2014]. -/
@[expose] def revealingConcept [DecidableEq α] (B : Finset α) (x : α) : Option (Finset α) :=
  if x ∈ B then none else some B

/-- The *revealing-subset class* `{revealingConcept B | B : Finset α}`: every finite subset is
G-shattered against constant `none`, yet any non-`none` label uniquely identifies `B`, preventing
any 2-dimensional pseudo-cube. -/
@[expose] def revealingSetClass (α : Type*) [DecidableEq α] :
    ConceptClass α (Option (Finset α)) :=
  Set.range revealingConcept

/-- `revealingSetClass α` G-shatters every finite subset `W : Finset α`. -/
theorem graphShatters_revealingSetClass [DecidableEq α] (W : Finset α) :
    GraphShatters (revealingSetClass α) ↑W := by
  classical
  refine ⟨fun _ => none, fun B₀ hB₀ => ?_⟩
  let B : Finset α := W.filter (· ∈ B₀)
  refine ⟨revealingConcept B, ⟨B, rfl⟩, fun x hx => ?_,
    fun x hx => by simp [revealingConcept, B, hx.2]⟩
  have hxW : x ∈ W := hB₀ hx
  simp [revealingConcept, B, hxW, hx]

/-- On any infinite domain, `revealingSetClass α` has infinite graph dimension (`⊤`). -/
theorem graphDim_revealingSetClass_of_infinite [DecidableEq α] [Infinite α] :
    graphDim (revealingSetClass α) = ⊤ := by
  by_contra hne
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  obtain ⟨W, hWcard⟩ := Infinite.exists_subset_card_eq α (n + 1)
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ n := by
    simpa only [hWcard, ← hn] using (graphShatters_revealingSetClass W).card_le_graphDim
  exact absurd (Nat.cast_le.mp hle) (by omega)

/-- No set of two or more points is DS-shattered by `revealingSetClass α`. -/
theorem card_le_one_of_dsShatters_revealingSetClass [DecidableEq α] {W : Finset α}
    (hW : DSShatters (revealingSetClass α) ↑W) : W.card ≤ 1 := by
  by_contra hgt
  obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ := one_lt_card.mp (by omega : 1 < W.card)
  let i₁ : (↑W : Set α) := ⟨x₁, hx₁⟩
  let i₂ : (↑W : Set α) := ⟨x₂, hx₂⟩
  have hine : i₁ ≠ i₂ := fun h => hxne (Subtype.mk.inj h)
  obtain ⟨P, hPsub, ⟨g₀, hg₀⟩, hnbr⟩ := hW
  have no_some : ∀ g ∈ P, ∀ (i : ↑W) (B : Finset α), g i ≠ some B := fun g hg i B hgi => by
    let j : (↑W : Set α) := if i = i₁ then i₂ else i₁
    have hji : j ≠ i := by
      by_cases hi : i = i₁
      · subst hi; simpa [j] using hine.symm
      · simpa [j, hi] using Ne.symm hi
    obtain ⟨g', hg'P, hgj_ne, hgj_eq⟩ := hnbr g hg j
    obtain ⟨_, ⟨B₁, rfl⟩, hB₁⟩ := hPsub hg
    obtain ⟨_, ⟨B₂, rfl⟩, hB₂⟩ := hPsub hg'P
    have hinv : ∀ {B' : Finset α}, revealingConcept B' i.val = some B → B' = B := fun h => by
      simp only [revealingConcept] at h
      split_ifs at h
      exact Option.some.inj h
    have hB₁_eq : B₁ = B := hinv ((congrFun hB₁ i).trans hgi)
    have hB₂_eq : B₂ = B := hinv ((congrFun hB₂ i).trans ((hgj_eq i hji.symm).trans hgi))
    have hgg' : g' = g := by rw [← hB₂, hB₂_eq, ← hB₁_eq, hB₁]
    exact hgj_ne (congrFun hgg' j)
  cases hg0_val : g₀ i₁ with
  | some B => exact no_some g₀ hg₀ i₁ B hg0_val
  | none =>
    obtain ⟨g₁, hg₁, hg₁_ne, _⟩ := hnbr g₀ hg₀ i₁
    cases hg1_val : g₁ i₁ with
    | none => exact hg₁_ne (hg1_val.trans hg0_val.symm)
    | some B => exact no_some g₁ hg₁ i₁ B hg1_val

private theorem natarajanShatters_singleton_revealingSetClass [DecidableEq α] (x₀ : α) :
    NatarajanShatters (revealingSetClass α) (↑({x₀} : Finset α) : Set α) := by
  refine ⟨fun _ => none, fun _ => some ∅, fun _ _ => by simp, fun B hB => ?_⟩
  by_cases hxB : x₀ ∈ B
  · exact ⟨revealingConcept {x₀}, ⟨{x₀}, rfl⟩,
      fun x hx => by simp [revealingConcept, show x = x₀ by simpa using hB hx],
      fun x hx => ((show x = x₀ by simpa using hx.1) ▸ hx.2 <| hxB).elim⟩
  · exact ⟨revealingConcept ∅, ⟨∅, rfl⟩,
      fun x hx => (hxB <| (show x = x₀ by simpa using hB hx) ▸ hx).elim,
      fun _ _ => by simp [revealingConcept]⟩

/-- On any nonempty domain, `revealingSetClass α` has DS dimension `1`. -/
theorem dsDim_revealingSetClass [DecidableEq α] [Nonempty α] :
    dsDim (revealingSetClass α) = 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  have hle1 : dsDim (revealingSetClass α) ≤ 1 :=
    dsDim_le_iff.mpr fun W hW => by exact_mod_cast card_le_one_of_dsShatters_revealingSetClass hW
  have hge1 : (1 : ℕ∞) ≤ natarajanDim (revealingSetClass α) := by
    simpa using (natarajanShatters_singleton_revealingSetClass x₀).card_le_natarajanDim
  exact le_antisymm hle1 (hge1.trans (natarajanDim_le_dsDim _))

/-- On any nonempty domain, `revealingSetClass α` has Natarajan dimension `1`. -/
theorem natarajanDim_revealingSetClass [DecidableEq α] [Nonempty α] :
    natarajanDim (revealingSetClass α) = 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  exact le_antisymm
    ((natarajanDim_le_dsDim _).trans_eq dsDim_revealingSetClass)
    (by simpa using (natarajanShatters_singleton_revealingSetClass x₀).card_le_natarajanDim)

end Cslib.MachineLearning.PACLearning
