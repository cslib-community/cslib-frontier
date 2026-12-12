/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Open
public import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Substitution
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Minimum volume of a trivalent realization

Minimize over every finite internal graph realizing a specified exterior table. A minimum
for a product table may connect its factors internally. Any trivalent realization witnesses
attainment, including a disjoint union of implementations for the individual factors.

`exists_batch_of_isUnit` interpolates arbitrary batch sizes for tables with a unit entry.
-/

namespace Cslib.Circuits.Frontier.OpenBitNetwork

variable {R : Type*} [CommSemiring R]

variable {J : Type} [Fintype J] (table : (J → Bool) → R)

private def realizationVolumes : Set ℕ :=
  {s : ℕ | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
    (N : OpenBitNetwork R J V E), N.Trivalent ∧
      (∀ x, N.contraction x = table x) ∧ N.volume = s}

/-- The minimum volume among exact trivalent realizations of an exterior table with finite
vertex and edge sets in `Type`. As usual for natural infima, an empty set has infimum zero. -/
public noncomputable def minTrivalentVolume : ℕ := sInf (realizationVolumes table)

variable {V' E' : Type} [Fintype V'] [Fintype E'] [DecidableEq E']
  (N' : OpenBitNetwork R J V' E') (hN : N'.Trivalent) (htable : ∀ x, N'.contraction x = table x)

include hN htable in
/-- Every exact trivalent realization is an upper bound for the minimum. -/
public theorem minTrivalentVolume_le : minTrivalentVolume table ≤ N'.volume :=
  Nat.sInf_le ⟨V', E', inferInstance, inferInstance, inferInstance, N', hN, htable, rfl⟩

include hN htable in
/-- If there is a trivalent realization, one with minimum volume attains the same table. -/
public theorem exists_volume_eq_minTrivalentVolume :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (M : OpenBitNetwork R J V E), M.Trivalent ∧ (∀ x, M.contraction x = table x) ∧
        M.volume = minTrivalentVolume table :=
  Nat.sInf_mem (s := realizationVolumes table)
    ⟨N'.volume, V', E', inferInstance, inferInstance, inferInstance, N', hN, htable, rfl⟩

/-- Disjoint realizations give a tensor power of at most the sum of their volumes. -/
public theorem exists_tensorPower {R J V E : Type} [CommSemiring R] [Finite J] [Fintype V]
    [Fintype E] [DecidableEq E] (N : OpenBitNetwork R J V E) (hN : N.Trivalent) (j : ℕ) :
    ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (_ : DecidableEq E')
      (M : OpenBitNetwork R (Fin j × J) V' E'), M.Trivalent ∧ M.volume ≤ j * N.volume ∧
        ∀ x, M.contraction x = ∏ i : Fin j, N.contraction (fun k => x (i, k)) := by
  classical
  let B := fun _ : Fin j => N
  let D := disjointUnion B
  let e := (Equiv.sigmaEquivProd (Fin j) J).symm
  obtain ⟨M, hM, hv, hc⟩ := D.exists_reindex (trivalent_disjointUnion B fun _ => hN) e
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, M, hM, ?_, fun x => ?_⟩
  · simp [hv, D, B, volume_disjointUnion]
  · rw [hc, contraction_disjointUnion]
    rfl

private def scaleVertex {R I V E : Type*} [CommSemiring R] [Finite I] [Finite V] [Finite E]
    [DecidableEq V] (N : OpenBitNetwork R I V E) (v₀ : V) (c : R) : OpenBitNetwork R I V E where
  src := N.src
  tgt := N.tgt
  site := N.site
  tensor v α x := if v = v₀ then c * N.tensor v α x else N.tensor v α x
  tensor_congr v α β h := by
    funext x
    split_ifs <;> simp only [N.tensor_congr v α β h]
  exterior_congr v α x y h := by
    split_ifs <;> simp only [N.exterior_congr v α x y h]

private theorem contraction_scaleVertex {R I V E : Type*} [CommSemiring R] [Finite I]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (N : OpenBitNetwork R I V E)
    (v₀ : V) (c : R) (x : I → Bool) :
    (N.scaleVertex v₀ c).contraction x = c * N.contraction x := by
  simp only [TensorNetwork.contraction, Finset.sum_apply, Finset.prod_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀)]
  simp only [scaleVertex, ite_true, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun v hv => ite_eq_right fun h => (Finset.ne_of_mem_erase hv h).elim

section BatchInterpolation

universe u v

/-- Original batch interpolation. Repeat a joint realization, pin unused slots to an input
with unit weight, and rescale one vertex to cancel the pinned factor. Repetition includes the
entire final partial batch in the budget. -/
public theorem exists_batch_of_isUnit {R L : Type*} {V : Type u} {E : Type v}
    [CommSemiring R] [Finite L] [Fintype V] [Nonempty V] [Fintype E] [DecidableEq E] {j : ℕ}
    (N : OpenBitNetwork R (Fin j × L) V E) (hN : N.Trivalent) (hj : 0 < j) (k : ℕ)
    (table : (L → Bool) → R) (a : L → Bool) (ha : IsUnit (table a))
    (hc : ∀ x, N.contraction x = ∏ i : Fin j, table (fun l => x (i, l))) :
    ∃ (W : Type u) (F : Type v) (_ : Fintype W) (_ : Fintype F) (_ : DecidableEq F)
      (M : OpenBitNetwork R (Fin k × L) W F), M.Trivalent ∧
      M.volume ≤ (k ⌈/⌉ j) * N.volume ∧
      ∀ x, M.contraction x = ∏ i : Fin k, table (fun l => x (i, l)) := by
  classical
  obtain ⟨u, hu⟩ := ha
  let d := k ⌈/⌉ j
  have fit : k ≤ d * j := Nat.le_ceilDiv_mul hj
  let slot : Fin k ↪ Fin d × Fin j :=
    (Fin.castLEEmb fit).trans finProdFinEquiv.symm.toEmbedding
  let e : Fin k × L ↪ Σ _ : Fin d, Fin j × L :=
    ⟨fun p => ⟨(slot p.1).1, ((slot p.1).2, p.2)⟩, by
      rintro ⟨i₁, l₁⟩ ⟨i₂, l₂⟩ h
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
      exact Prod.ext (slot.injective (Prod.ext h.1 h.2.1)) h.2.2⟩
  let D := disjointUnion (fun _ : Fin d => N)
  obtain ⟨M₀, _, _, hM₀, hvol₀, hcon₀⟩ :=
    D.exists_pin (trivalent_disjointUnion _ fun _ => hN) e (fun p => a p.2.2)
  have hvol : M₀.volume ≤ d * N.volume := hvol₀.trans (by simp [D, volume_disjointUnion])
  have hcon (x) : M₀.contraction x =
      (u : R) ^ (d * j - k) * ∏ i : Fin k, table (fun l => x (i, l)) := by
    rw [hcon₀, contraction_disjointUnion]
    simp_rw [hc]
    rw [← Fintype.prod_prod_type', ← Finset.prod_mul_prod_compl (Finset.univ.image slot), mul_comm]
    congr 1
    · have hcard : (Finset.univ.image slot)ᶜ.card = d * j - k := by
        rw [Finset.card_compl, Finset.card_image_of_injective _ slot.injective, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
      rw [← hcard, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hu]
      congr 1
      funext l
      apply Function.extend_apply'
      rintro ⟨⟨i, l'⟩, hi⟩
      exact Finset.mem_compl.mp hp (Finset.mem_image.mpr ⟨i, Finset.mem_univ _,
        Prod.ext (congrArg Sigma.fst hi) (congrArg (fun q => q.2.1) hi)⟩)
    · rw [Finset.prod_image (fun _ _ _ _ h => slot.injective h)]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      funext l
      exact e.injective.extend_apply x _ (i, l)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨_, _, inferInstance, inferInstance, inferInstance, M₀, hM₀, hvol, fun x => ?_⟩
    simpa [d] using hcon x
  · have hd : 0 < d := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at fit; lia
    let w₀ : Σ _ : Fin d, V := ⟨⟨0, hd⟩, Classical.arbitrary V⟩
    refine ⟨_, _, inferInstance, inferInstance, inferInstance,
      M₀.scaleVertex w₀ ((↑u⁻¹ : R) ^ (d * j - k)), hM₀, hvol, fun x => ?_⟩
    rw [contraction_scaleVertex, hcon, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]

end BatchInterpolation

end Cslib.Circuits.Frontier.OpenBitNetwork
