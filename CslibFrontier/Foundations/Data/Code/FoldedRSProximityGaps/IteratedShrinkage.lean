/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs

import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Echelon
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.FoldedWronskian
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Hereditary Boundedness from Nullity Bounds and Iterated Kernel Shrinkage

This module lifts Wronskian-type local-kernel nullity bounds on subspaces `V ≤ degreeLT F k` to the
weighted polymatroid hereditary bound `IsHereditarilyBounded` with constant `MStar k s d`, and
applies it with `folded_wronskian_nullity_bound` to establish iterated kernel shrinkage over
`m`-tuples of folded Reed–Solomon evaluation blocks.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.isHereditarilyBounded_of_nullity_bound`: lifts any
  Wronskian-type local-kernel nullity bound for a predicate-defined local kernel family to
  `IsHereditarilyBounded Finset.univ (fun α => localKer α V) μ (MStar k s d)`.
* `Cslib.Code.FoldedRSProximityGaps.iterated_kernel_shrinkage`: lower bound on the number of
  `m`-tuples in `S` on which folded block evaluation is injective on `V`.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators
open Polynomial Finset

/-- Lift a Wronskian-type local-kernel nullity bound on subspaces of `degreeLT F k` to the weighted
polymatroid hereditary condition `IsHereditarilyBounded` with constant `MStar k s d`. -/
theorem isHereditarilyBounded_of_nullity_bound {F ι : Type*} [Field F] [Fintype ι]
    {s k d : ℕ} (hs : 1 ≤ s) (hdk : d ≤ k) (hds : d ≤ s)
    (V : Submodule F F[X]) (hV : V ≤ Polynomial.degreeLT F k) (hd : Module.finrank F V = d)
    (localKer : ι → (W : Submodule F F[X]) → Submodule F W)
    (Pker : ι → F[X] → Prop)
    (hmem : ∀ (α : ι) (W : Submodule F F[X]) (w : W), w ∈ localKer α W ↔ Pker α w.val)
    (hnull : ∀ (U' : Submodule F F[X]), U' ≤ Polynomial.degreeLT F k →
      ∀ {u : ℕ}, Module.finrank F U' = u → 1 ≤ u → u ≤ k → u ≤ s →
        (s - u + 1) * ∑ α : ι, Module.finrank F (localKer α U') ≤ u * (k - u))
    (μ : ι → ℝ) (hμ : ∀ α, 0 ≤ μ α ∧ μ α ≤ 1) :
    IsHereditarilyBounded (Finset.univ : Finset ι) (fun α => localKer α V) μ (MStar k s d) := by
  have hdegLT := degreeLT_finiteDimensional F k
  have : FiniteDimensional F (Polynomial.degreeLT F k) := hdegLT.left
  have : FiniteDimensional F V :=
    FiniteDimensional.of_injective (Submodule.inclusion hV) (Submodule.inclusion_injective hV)
  refine ⟨fun α _ => (hμ α).left, MStar_nonneg hs, fun U => ?_⟩
  let u := Module.finrank F U
  by_cases hu0 : u = 0
  · have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp hu0
    subst hbot
    have hinf0 : ∀ α : ι, Module.finrank F (localKer α V ⊓ ⊥ : Submodule F V) = 0 := fun α => by
      rw [inf_bot_eq, finrank_bot]
    simp [hinf0]
  · have hu1 : 1 ≤ u := by omega
    have hud : u ≤ d := by simpa only [u, hd] using Submodule.finrank_le U
    let U' : Submodule F F[X] := U.map V.subtype
    have hU'_le : U' ≤ Polynomial.degreeLT F k := by
      rintro x ⟨v, _, rfl⟩
      exact hV v.property
    have hU'_dim : Module.finrank F U' = u := Submodule.finrank_map_subtype_eq V U
    have hker_eq : ∀ α : ι,
        Module.finrank F (localKer α V ⊓ U : Submodule F V) = Module.finrank F (localKer α U') := by
      intro α
      let e : (localKer α V ⊓ U : Submodule F V) ≃ₗ[F] localKer α U' :=
        { toFun := fun x =>
            ⟨⟨x.val.val, ⟨x.val, x.property.right, rfl⟩⟩,
              (hmem α U' _).mpr ((hmem α V x.val).mp x.property.left)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y =>
            let v : V :=
              ⟨y.val.val, by rcases y.val.property with ⟨w, _, hw⟩; rw [← hw]; exact w.property⟩
            ⟨v, (hmem α V v).mpr ((hmem α U' y.val).mp y.property), by
              rcases y.val.property with ⟨w, hwU, hw⟩
              have hv_eq : v = w := Subtype.ext hw.symm
              rw [hv_eq]; exact hwU⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.finrank_eq
    have hwr := hnull U' hU'_le hU'_dim hu1 (hud.trans hdk) (hud.trans hds)
    have hwrR : ((s : ℝ) - (u : ℝ) + 1) * (∑ α : ι, (Module.finrank F (localKer α U') : ℝ)) ≤
        (u : ℝ) * ((k : ℝ) - (u : ℝ)) := by
      have h1 : (((s - u + 1) * ∑ α : ι, Module.finrank F (localKer α U') : ℕ) : ℝ) ≤
          ((u * (k - u) : ℕ) : ℝ) := by exact_mod_cast hwr
      push_cast [Nat.cast_sub (hud.trans hds), Nat.cast_sub (hud.trans hdk)] at h1
      exact h1
    have hsu_pos : (0 : ℝ) < (s : ℝ) - (u : ℝ) + 1 := by
      have : (u : ℝ) ≤ s := Nat.cast_le.mpr (hud.trans hds)
      linarith
    have hsum_le : ∑ α : ι, (Module.finrank F (localKer α U') : ℝ) ≤
        (u : ℝ) * (((k : ℝ) - (u : ℝ)) / ((s : ℝ) - (u : ℝ) + 1)) := by
      rw [mul_div_assoc', le_div_iff₀ hsu_pos, mul_comm]
      exact hwrR
    calc ∑ α : ι, μ α * (Module.finrank F (localKer α V ⊓ U : Submodule F V) : ℝ)
        ≤ ∑ α : ι, 1 * (Module.finrank F (localKer α U') : ℝ) := by
          apply Finset.sum_le_sum
          intro α _
          rw [hker_eq α]
          exact mul_le_mul_of_nonneg_right (hμ α).right (Nat.cast_nonneg _)
      _ = ∑ α : ι, (Module.finrank F (localKer α U') : ℝ) := by simp only [one_mul]
      _ ≤ (u : ℝ) * (((k : ℝ) - (u : ℝ)) / ((s : ℝ) - (u : ℝ) + 1)) := hsum_le
      _ ≤ (u : ℝ) * MStar k s d :=
          mul_le_mul_of_nonneg_left (psi_le_MStar hs hu1 hud hdk hds) (Nat.cast_nonneg _)
      _ = MStar k s d * (u : ℝ) := mul_comm _ _

/-- Local-kernel dimension shrinkage sum over `m`-tuples of blocks (core of Lemma 14). -/
private lemma sum_finrank_iterated_ker_le {F : Type*} [Field F]
    (P : FRSParams F) (V : Submodule F F[X]) (hV : V ≤ Polynomial.degreeLT F P.k)
    {d : ℕ} (hd : Module.finrank F V = d) (hdk : d ≤ P.k) (hds : d ≤ P.s)
    (S : Finset P.D) :
    ∀ m : ℕ,
      (∑ T : Fin m → S,
        (Module.finrank F
          (⨅ a : Fin m, frsLocalKer P.s P.γ ((T a).val : F) V : Submodule F V) : ℝ)) ≤
        (d : ℝ) * (MStar P.k P.s d) ^ m := by
  classical
  have hdegLT := degreeLT_finiteDimensional F P.k
  have : FiniteDimensional F (Polynomial.degreeLT F P.k) := hdegLT.left
  have : FiniteDimensional F V :=
    FiniteDimensional.of_injective (Submodule.inclusion hV) (Submodule.inclusion_injective hV)
  let μ : P.D → ℝ := fun α => if α ∈ S then 1 else 0
  have hhb : IsHereditarilyBounded (Finset.univ : Finset P.D)
      (fun α => frsLocalKer P.s P.γ (α : F) V) μ (MStar P.k P.s d) :=
    isHereditarilyBounded_of_nullity_bound P.hs hdk hds V hV hd
      (fun (α : P.D) W => frsLocalKer P.s P.γ (α : F) W)
      (fun (α : P.D) f => frsEval P.s P.γ (α : F) f = 0)
      (fun _ _ _ => Iff.rfl)
      (fun U' hU' _ hU'dim hu1 huk hus =>
        folded_wronskian_nullity_bound P U' hU' hU'dim hu1 huk hus)
      μ (fun α => by dsimp only [μ]; split_ifs <;> constructor <;> norm_num)
  intro m
  induction m with
  | zero =>
    have hcard1 : (Finset.univ : Finset (Fin 0 → S)) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim f Fin.elim0
    rw [hcard1, Finset.sum_singleton, pow_zero, mul_one]
    have htop :
        (⨅ a : Fin 0, frsLocalKer P.s P.γ (((Fin.elim0 a : S).val : F)) V : Submodule F V) = ⊤ :=
      by simp
    rw [htop, finrank_top, hd]
  | succ m ih =>
    let e : S × (Fin m → S) ≃ (Fin (m + 1) → S) :=
      { toFun := fun p => Fin.cons p.fst p.snd
        invFun := fun T => (T 0, Fin.tail T)
        left_inv := fun ⟨a, T⟩ => by ext <;> simp
        right_inv := fun T => by simp }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    have hstep : ∀ T' : Fin m → S,
        let U : Submodule F V := ⨅ a : Fin m, frsLocalKer P.s P.γ ((T' a).val : F) V
        (∑ α : S, (Module.finrank F (⨅ a : Fin (m + 1),
            frsLocalKer P.s P.γ ((e (α, T') a).val : F) V : Submodule F V) : ℝ)) ≤
          (Module.finrank F U : ℝ) * MStar P.k P.s d := by
      intro T' U
      have hinf_eq : ∀ α : S,
          (⨅ a : Fin (m + 1), frsLocalKer P.s P.γ ((e (α, T') a).val : F) V : Submodule F V) =
            frsLocalKer P.s P.γ (α.val : F) V ⊓ U := by
        intro α
        apply le_antisymm
        · exact le_inf (iInf_le _ 0) (le_iInf fun a => iInf_le _ a.succ)
        · refine le_iInf fun a => ?_
          induction a using Fin.cases with
          | zero => exact inf_le_left
          | succ a' => exact inf_le_right.trans (iInf_le _ a')
      calc ∑ α : S, (Module.finrank F (⨅ a : Fin (m + 1),
              frsLocalKer P.s P.γ ((e (α, T') a).val : F) V : Submodule F V) : ℝ)
          = ∑ α : S, (Module.finrank F
              (frsLocalKer P.s P.γ (α.val : F) V ⊓ U : Submodule F V) : ℝ) :=
            Finset.sum_congr rfl fun α _ => by rw [hinf_eq α]
        _ = ∑ α ∈ S, (Module.finrank F
              (frsLocalKer P.s P.γ (α : F) V ⊓ U : Submodule F V) : ℝ) :=
            Finset.sum_attach S fun α =>
              (Module.finrank F (frsLocalKer P.s P.γ (α : F) V ⊓ U : Submodule F V) : ℝ)
        _ = ∑ α : P.D, μ α * (Module.finrank F
              (frsLocalKer P.s P.γ (α : F) V ⊓ U : Submodule F V) : ℝ) := by
            simp only [μ, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
        _ ≤ MStar P.k P.s d * (Module.finrank F U : ℝ) := hhb.right.right U
        _ = (Module.finrank F U : ℝ) * MStar P.k P.s d := mul_comm _ _
    calc ∑ T' : Fin m → S, ∑ α : S, (Module.finrank F (⨅ a : Fin (m + 1),
            frsLocalKer P.s P.γ ((e (α, T') a).val : F) V : Submodule F V) : ℝ)
        ≤ ∑ T' : Fin m → S, (Module.finrank F (⨅ a : Fin m,
            frsLocalKer P.s P.γ ((T' a).val : F) V : Submodule F V) : ℝ) * MStar P.k P.s d :=
          Finset.sum_le_sum fun T' _ => hstep T'
      _ = (∑ T' : Fin m → S, (Module.finrank F (⨅ a : Fin m,
            frsLocalKer P.s P.γ ((T' a).val : F) V : Submodule F V) : ℝ)) * MStar P.k P.s d :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((d : ℝ) * (MStar P.k P.s d) ^ m) * MStar P.k P.s d :=
          mul_le_mul_of_nonneg_right ih (MStar_nonneg P.hs)
      _ = (d : ℝ) * (MStar P.k P.s d) ^ (m + 1) := by rw [pow_succ, mul_assoc]

open scoped Classical in
/-- Lemma 14: Iterated folded-Wronskian kernel shrinkage over `m`-tuples of blocks. -/
theorem iterated_kernel_shrinkage {F : Type*} [Field F] (P : FRSParams F)
    (V : Submodule F F[X]) (hV : V ≤ Polynomial.degreeLT F P.k)
    {d : ℕ} (hd : Module.finrank F V = d) (hdk : d ≤ P.k) (hds : d ≤ P.s)
    (S : Finset P.D) (m : ℕ) :
    ((S.card : ℝ) ^ m - (d : ℝ) * (MStar P.k P.s d) ^ m) ≤
      ((Finset.univ.filter (fun T : Fin m → S =>
        ∀ v ∈ V, (∀ a, frsEval P.s P.γ ((T a).val : F) v = 0) → v = 0)).card : ℝ) := by
  have hdegLT := degreeLT_finiteDimensional F P.k
  have : FiniteDimensional F (Polynomial.degreeLT F P.k) := hdegLT.left
  have : FiniteDimensional F V :=
    FiniteDimensional.of_injective (Submodule.inclusion hV) (Submodule.inclusion_injective hV)
  let Good := Finset.univ.filter (fun T : Fin m → S =>
    ∀ v ∈ V, (∀ a, frsEval P.s P.γ ((T a).val : F) v = 0) → v = 0)
  let Bad := Finset.univ.filter (fun T : Fin m → S =>
    ¬ ∀ v ∈ V, (∀ a, frsEval P.s P.γ ((T a).val : F) v = 0) → v = 0)
  have hpart : Good.card + Bad.card = S.card ^ m := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → S)))
      (p := fun T : Fin m → S => ∀ v ∈ V, (∀ a, frsEval P.s P.γ ((T a).val : F) v = 0) → v = 0)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hsum
    exact hsum
  have hBad_le : (Bad.card : ℝ) ≤ (d : ℝ) * (MStar P.k P.s d) ^ m := by
    have hge1 : ∀ T ∈ Bad, (1 : ℝ) ≤ (Module.finrank F
        (⨅ a : Fin m, frsLocalKer P.s P.γ ((T a).val : F) V : Submodule F V) : ℝ) := by
      intro T hT
      have hnot := (Finset.mem_filter.mp hT).right
      push Not at hnot
      obtain ⟨v, hvV, hv0, hvne⟩ := hnot
      have hmem : (⟨v, hvV⟩ : V) ∈
          (⨅ a : Fin m, frsLocalKer P.s P.γ ((T a).val : F) V : Submodule F V) :=
        (Submodule.mem_iInf _).mpr hv0
      exact_mod_cast one_le_finrank_of_exists_ne_zero hmem fun h0 => hvne (congrArg Subtype.val h0)
    calc (Bad.card : ℝ)
        = ∑ _T ∈ Bad, (1 : ℝ) := by simp
      _ ≤ ∑ T ∈ Bad, (Module.finrank F
            (⨅ a : Fin m, frsLocalKer P.s P.γ ((T a).val : F) V : Submodule F V) : ℝ) :=
          Finset.sum_le_sum hge1
      _ ≤ ∑ T : Fin m → S, (Module.finrank F
            (⨅ a : Fin m, frsLocalKer P.s P.γ ((T a).val : F) V : Submodule F V) : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      _ ≤ (d : ℝ) * (MStar P.k P.s d) ^ m := sum_finrank_iterated_ker_le P V hV hd hdk hds S m
  have hpartR : (Good.card : ℝ) + (Bad.card : ℝ) = (S.card : ℝ) ^ m := by exact_mod_cast hpart
  linarith

end Cslib.Code.FoldedRSProximityGaps
