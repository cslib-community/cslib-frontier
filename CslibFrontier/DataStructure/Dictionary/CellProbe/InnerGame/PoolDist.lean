/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.CellProbe.Consistency
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Generic Inner Candidate-Pool Distributions and Consistency Predicate

Generic `(seed, B)` candidate-pool distribution `innerPoolDist`, probe-capped consistency
`IsSeedConsistent`, density and event-probability laws, and `< m / 2` intersection aggregation
([LiLiangYuZhou2023], Sections 4.2, 4.3, 5, and 8.1).

## Main definitions

* `Cslib.DataStructure.Dictionary.CellProbe.IsSeedConsistent`
* `Cslib.DataStructure.Dictionary.CellProbe.innerPoolDist`

## Main results

* `Cslib.DataStructure.Dictionary.CellProbe.mem_support_innerPoolDist_iff`
* `Cslib.DataStructure.Dictionary.CellProbe.prob_innerPoolDist_eq`
* `Cslib.DataStructure.Dictionary.CellProbe.toReal_innerPoolDist_apply`
* `Cslib.DataStructure.Dictionary.CellProbe.prob_and_expect_innerPoolDist_lt_half_le`

## References

* [T. Li, J. Liang, H. Yu and R. Zhou, *Tight Cell-Probe Lower Bounds for Dynamic Succinct
  Dictionaries*][LiLiangYuZhou2023], Sections 4.2, 4.3, 5, and 8.1 (`arXiv:2306.02253v3`).
-/

public section

namespace Cslib.DataStructure.Dictionary.CellProbe

open Cslib.CellProbe Cslib.DataStructure Cslib.DataStructure.Dictionary Cslib.Probability
open scoped BigOperators ENNReal

/-- Single-segment probe-capped consistency on `HardKeyValSeed` ([LiLiangYuZhou2023], Definition 4.3
and Section 5.1, adapted with the deterministic `c = 1` probe cap `|S_A|, |S_B| ≤ m * t`). -/
@[expose] def IsSeedConsistent {U V n cells w : ℕ}
    (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w)
    (t₀ m : ℕ) (ht₀ : t₀ + m ≤ n) (γ t : ℝ) (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    Prop :=
  ∃ hB : B.card = m,
    IsCappedConsistent D_det (n + 3 * t₀) (D_det.runSeq (s.ops.take (n + 3 * t₀))).2 γ m t
      (elemSlice n 3 s.ops t₀ (t₀ + m)) (s.candidateOps t₀ m ht₀ B hB)

open Classical in
/-- Joint `(seed, B)` distribution drawing `s` uniformly from `HardKeyValSeed U V n` and `B`
uniformly from a nonempty candidate pool `F s`. -/
noncomputable def innerPoolDist {U V n : ℕ} (hU : 2 * n ≤ U) (hV : 1 ≤ V)
    (F : HardKeyValSeed U V n → Finset (Finset (Fin U))) (hne : ∀ s, (F s).Nonempty) :
    PMF (HardKeyValSeed U V n × Finset (Fin U)) :=
  letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  (PMF.uniformOfFintype (HardKeyValSeed U V n)).bind fun s =>
    letI : Nonempty ↥(F s) := (hne s).to_subtype
    (PMF.uniformOfFintype ↥(F s)).map fun B => (s, B.val)

/-- A seed and candidate occur in the pool distribution exactly when the candidate belongs
to that seed's pool. -/
theorem mem_support_innerPoolDist_iff {U V n : ℕ} {hU : 2 * n ≤ U} {hV : 1 ≤ V}
    {F : HardKeyValSeed U V n → Finset (Finset (Fin U))} {hne : ∀ s, (F s).Nonempty}
    {sb : HardKeyValSeed U V n × Finset (Fin U)} :
    sb ∈ (innerPoolDist hU hV F hne).support ↔ sb.2 ∈ F sb.1 := by
  classical
  rcases sb with ⟨s, B⟩
  simp [innerPoolDist, Subtype.exists]

open Classical in
/-- Event probability under `innerPoolDist` when every pool `F s` has constant cardinality `C`. -/
theorem prob_innerPoolDist_eq {U V n : ℕ} (hU : 2 * n ≤ U) (hV : 1 ≤ V)
    (F : HardKeyValSeed U V n → Finset (Finset (Fin U))) {C : ℕ}
    (hC : ∀ s, (F s).card = C) (hne : ∀ s, (F s).Nonempty)
    (ev : HardKeyValSeed U V n → Finset (Fin U) → Prop) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
    (((innerPoolDist hU hV F hne).map fun sb => decide (ev sb.1 sb.2)) true).toReal =
      (C : ℝ)⁻¹ * ∑ s, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
        (((F s).filter (ev s)).card : ℝ) := by
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  rw [innerPoolDist, _root_.PMF.map_bind, PMF.bind_apply_toReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : Nonempty ↥(F s) := (hne s).to_subtype
  rw [_root_.PMF.map_comp, PMF.map_apply_toReal]
  simp only [PMF.uniformOfFintype_apply_toReal, Fintype.card_coe, hC s, true_eq_decide_iff,
    Function.comp_def]
  rw [Finset.sum_coe_sort (F s) fun B => if ev s B then (C : ℝ)⁻¹ else 0, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  ring

open Classical in
/-- Pointwise probability mass of `innerPoolDist` at `(s, B)`. -/
theorem toReal_innerPoolDist_apply {U V n : ℕ} (hU : 2 * n ≤ U) (hV : 1 ≤ V)
    (F : HardKeyValSeed U V n → Finset (Finset (Fin U))) (hne : ∀ s, (F s).Nonempty)
    (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
    ((innerPoolDist hU hV F hne) (s, B)).toReal =
      if B ∈ F s then
        ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal / ((F s).card : ℝ)
      else 0 := by
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  rw [innerPoolDist, PMF.bind_apply_toReal, Finset.sum_eq_single s (fun s' _ hs' => by
    have : Nonempty ↥(F s') := (hne s').to_subtype
    simp [Ne.symm hs']) (by simp)]
  have : Nonempty ↥(F s) := (hne s).to_subtype
  rw [PMF.map_apply_toReal]
  split_ifs with hB
  · rw [Finset.sum_eq_single ⟨B, hB⟩
      (fun b _ hb => by simp [show B ≠ b.val from fun h => hb (Subtype.ext h.symm)]) (by simp)]
    simp [div_eq_mul_inv]
  · rw [Finset.sum_eq_zero fun b _ => by simp [show B ≠ b.val from fun h => hB (h ▸ b.property)],
      mul_zero]

open Classical in
/-- Generic `< m / 2` intersection aggregation over `innerPoolDist`: if an event `ev` has
probability at most `Bnd` on every fixed-intersection slice `|A ∩ B| = g` (`g < m / 2`) of
`(pool s).powersetCard m` (`(pool s).card = P_size ≥ 2 * m`, `A ⊆ pool s`), then `ev` has
probability at most `Bnd` on the `< m / 2` pool and expected count at most `C(P_size, m) * Bnd`. -/
theorem prob_and_expect_innerPoolDist_lt_half_le {U V n t₀ m P_size : ℕ} {Bnd : ℝ}
    (hU : 2 * n ≤ U) (hV : 1 ≤ V) (ht₀ : t₀ + m ≤ n)
    (hP_ge : 2 * m ≤ P_size) (hBnd_nn : 0 ≤ Bnd)
    (pool : HardKeyValSeed U V n → Finset (Fin U))
    (hcard_pool : ∀ s, (pool s).card = P_size)
    (hA_pool : ∀ s, s.insertedSet t₀ m ht₀ ⊆ pool s)
    (ev : HardKeyValSeed U V n → Finset (Fin U) → Prop)
    (hprob_eq : ∀ g (_hg : g < m / 2)
      (hne_g : ∀ s, (((pool s).powersetCard m).filter
        fun B => (s.insertedSet t₀ m ht₀ ∩ B).card = g).Nonempty),
      (((innerPoolDist hU hV
        (fun s => ((pool s).powersetCard m).filter
          fun B => (s.insertedSet t₀ m ht₀ ∩ B).card = g) hne_g).map
          fun sb => decide (ev sb.1 sb.2)) true).toReal ≤ Bnd) :
    let F_lt : HardKeyValSeed U V n → Finset (Finset (Fin U)) := fun s =>
      ((pool s).powersetCard m).filter fun B => (s.insertedSet t₀ m ht₀ ∩ B).card < m / 2
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
    ∀ hne : ∀ s, (F_lt s).Nonempty,
      (((innerPoolDist hU hV F_lt hne).map fun sb => decide (ev sb.1 sb.2)) true).toReal ≤ Bnd ∧
      (∑ s : HardKeyValSeed U V n, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
        (((F_lt s).filter (ev s)).card : ℝ)) ≤ (P_size.choose m : ℝ) * Bnd := by
  dsimp only
  intro hne
  let s₀ : HardKeyValSeed U V n := ⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨s₀⟩
  set F_lt : HardKeyValSeed U V n → Finset (Finset (Fin U)) := fun s =>
    ((pool s).powersetCard m).filter fun B => (s.insertedSet t₀ m ht₀ ∩ B).card < m / 2
  let Fg (g : ℕ) (s : HardKeyValSeed U V n) :=
    ((pool s).powersetCard m).filter fun B => (s.insertedSet t₀ m ht₀ ∩ B).card = g
  let cg (g : ℕ) := m.choose g * (P_size - m).choose (m - g)
  have hFg_card (g : ℕ) (s : HardKeyValSeed U V n) : (Fg g s).card = cg g := by
    rw [card_inter_filter_powersetCard (hA_pool s)
      (by simp [HardKeyValSeed.insertedSet,
        Finset.card_image_of_injective _ (segInsertedKeys ..).injective]), hcard_pool]
  have hcard_filter (P : Finset (Fin U) → Prop) (s : HardKeyValSeed U V n) :
      ((F_lt s).filter P).card = ∑ g ∈ Finset.range (m / 2), ((Fg g s).filter P).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun B => (s.insertedSet t₀ m ht₀ ∩ B).card)
      (t := Finset.range (m / 2))
      fun B hB => Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2]
    refine Finset.sum_congr rfl fun g hg => congrArg Finset.card <| Finset.ext fun B => ?_
    simp only [Fg, Finset.mem_filter, Finset.mem_range] at hg ⊢
    exact ⟨fun ⟨⟨⟨hB, _⟩, hP⟩, heq⟩ => ⟨⟨hB, heq⟩, hP⟩,
      fun ⟨⟨hB, heq⟩, hP⟩ => ⟨⟨⟨hB, heq ▸ hg⟩, hP⟩, heq⟩⟩
  let clt := ∑ g ∈ Finset.range (m / 2), cg g
  have hcard_Flt (s : HardKeyValSeed U V n) : (F_lt s).card = clt := by
    simpa [hFg_card, clt] using hcard_filter (fun _ => True) s
  have hclt_le : (clt : ℝ) ≤ (P_size.choose m : ℝ) := by
    rw [← hcard_Flt s₀]
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (by rw [Finset.card_powersetCard, hcard_pool])
  have hexp_lt : (∑ s, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
      (((F_lt s).filter (ev s)).card : ℝ)) ≤ (clt : ℝ) * Bnd := by
    simp_rw [hcard_filter, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun g => (cg g : ℝ) * Bnd) fun g hg => ?_).trans_eq <| by
      rw [← Finset.sum_mul]
      simp [clt]
    have hg_lt : g < m / 2 := Finset.mem_range.mp hg
    have hne_g (s : HardKeyValSeed U V n) : (Fg g s).Nonempty :=
      Finset.card_pos.mp (hFg_card g s ▸ mul_pos (Nat.choose_pos (by omega))
        (Nat.choose_pos (by omega)))
    have h1 := hprob_eq g hg_lt hne_g
    rw [prob_innerPoolDist_eq hU hV (Fg g) (hFg_card g) hne_g] at h1
    exact (inv_mul_le_iff₀
      (hFg_card g s₀ ▸ Nat.cast_pos.mpr (Finset.card_pos.mpr (hne_g s₀)))).mp h1
  refine ⟨?_, hexp_lt.trans (mul_le_mul_of_nonneg_right hclt_le hBnd_nn)⟩
  rw [prob_innerPoolDist_eq hU hV F_lt hcard_Flt hne]
  exact (inv_mul_le_iff₀
    (hcard_Flt s₀ ▸ Nat.cast_pos.mpr (Finset.card_pos.mpr (hne s₀)))).mpr hexp_lt

end Cslib.DataStructure.Dictionary.CellProbe
