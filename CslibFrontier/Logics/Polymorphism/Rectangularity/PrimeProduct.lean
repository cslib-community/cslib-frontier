/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.Critical
public import CslibFrontier.Logics.Polymorphism.PCLinear.AffineSum
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.Algebra.Group.ShiftAddSubgroup
import CslibFrontier.Foundations.Data.ZMod.PrimeProduct
import CslibFrontier.Foundations.Data.ZMod.PrimeSplitting
import CslibFrontier.Foundations.Data.ZMod.SubgroupEquations
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.ZMod

/-!
# Meet-Irreducible Hyperplanes in Prime-Field Product Algebras

This submodule isolates the `IdemAlg`-specific affine-Maltsev and meet-irreducible hyperplane
results for finite products of prime-field coordinatewise-sum `wnuSig m` algebras
`∀ j : κ, ZMod (q j)` (for prime moduli `q j` satisfying `m • a = a`, equivalently `q j ∣ m - 1`).
The underlying pure `ZMod`/`AddSubgroup` splitting, weighted-sum, and basis-parametrization
infrastructure lives in `CslibFrontier.Foundations.Data.ZMod.PrimeSplitting` and
`CslibFrontier.Foundations.Data.ZMod.PrimeProduct`.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.maltsev_mem_of_pi_sum`: every subalgebra of a product of
  coordinatewise-sum `wnuSig m` algebras (`2 ≤ m`) is closed under `t - u + v`.
* `Cslib.Logic.Polymorphism.IdemAlg.primeProduct_isMeetIrred_iff_hyperplane`: equivalence between
  meet-irreducible subalgebras (when nonempty, `2 ≤ m`) and single-prime nonzero affine
  hyperplanes (without requiring `IsSubdirectPi`).

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

open Cslib.ForMathlib.AddSubgroup Cslib.ForMathlib.ZMod

universe u

public section

/-- Every subalgebra of a product of coordinatewise-sum `wnuSig m` algebras (`2 ≤ m`) is closed
under the affine-Maltsev operation `t - u + v`. -/
theorem maltsev_mem_of_pi_sum {m : ℕ} [NeZero m] (hm : 2 ≤ m) {κ : Type*}
    {β : κ → Type*} [∀ j, AddCommGroup (β j)] {hsum : ∀ (j : κ) (a : β j), m • a = a}
    {S : Set (∀ j, β j)}
    (hS : (IdemAlg.pi fun j => addCommGroupWNUAlg m (β j) (hsum j)).IsSubalg S)
    (t u v : ∀ j, β j) (ht : t ∈ S) (hu : u ∈ S) (hv : v ∈ S) :
    t - u + v ∈ S :=
  let ⟨_, hw, heq⟩ := maltsev_mem_of_map_sum hm
    (A := IdemAlg.pi fun j => addCommGroupWNUAlg m (β j) (hsum j)) (f := id)
    (fun x => funext fun j => (Finset.sum_apply j Finset.univ x).symm) hS ht hu hv
  heq ▸ hw

end

/-! ### Internal single-prime hyperplane helpers -/

/-- Every single-prime affine hyperplane whose prime `p` occurs among `q` is a subalgebra of the
coordinatewise-sum `wnuSig m` product algebra. -/
theorem primeProduct_hyperplane_isSubalg {m : ℕ} [NeZero m] {κ : Type u} [Fintype κ]
    {q : κ → ℕ} (hq_sum : ∀ (j : κ) (a : ZMod (q j)), m • a = a)
    {p : ℕ} (hp_mem : ∃ j : κ, q j = p)
    (c : ∀ j : κ, q j = p → ZMod p) (b : ZMod p) :
    (IdemAlg.pi fun j : κ => addCommGroupWNUAlg m (ZMod (q j)) (hq_sum j)).IsSubalg
      {a | primeWeightedSum c a = b} := by
  intro n ⟨hnm⟩ x hx
  subst n
  obtain ⟨j₀, rfl⟩ := hp_mem
  have hpi : (IdemAlg.pi fun j => addCommGroupWNUAlg m (ZMod (q j)) (hq_sum j)).op (wnuOp m) x =
      ∑ k : Fin m, x k := funext fun j => (Finset.sum_apply j Finset.univ x).symm
  change primeWeightedSum c
    ((IdemAlg.pi fun j => addCommGroupWNUAlg m (ZMod (q j)) (hq_sum j)).op (wnuOp m) x) = b
  rw [hpi, map_sum]
  simp only [show ∀ k, primeWeightedSum c (x k) = b from hx, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, hq_sum j₀]

/-- For `2 ≤ m` and prime `p`, every single-prime affine hyperplane with at least one nonzero
coefficient is a maximal proper (hence meet-irreducible) subalgebra. -/
theorem primeProduct_isMeetIrred_of_hyperplane {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {κ : Type u} [Fintype κ] {q : κ → ℕ}
    (hq_sum : ∀ (j : κ) (a : ZMod (q j)), m • a = a)
    {p : ℕ} (hp : p.Prime)
    (c : ∀ j : κ, q j = p → ZMod p) (b : ZMod p)
    (hc : ∃ (j : κ) (hj : q j = p), c j hj ≠ 0) :
    (IdemAlg.pi fun j : κ => addCommGroupWNUAlg m (ZMod (q j)) (hq_sum j)).IsMeetIrredSubalg
      {a | primeWeightedSum c a = b} := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨j₀, hj₀, hc₀⟩ := hc
  let f := primeWeightedSum c
  have hsurj : Function.Surjective f := primeWeightedSum_surjective hp c ⟨j₀, hj₀, hc₀⟩
  have hneU : {a | f a = b} ≠ Set.univ := fun hU => by
    obtain ⟨a₁, ha₁⟩ := hsurj (b + 1)
    have hmem : f a₁ = b := (Set.ext_iff.mp hU a₁).mpr trivial
    exact one_ne_zero (add_left_cancel (ha₁.symm.trans (hmem.trans (add_zero b).symm)))
  have hmax (T : Set (∀ j : κ, ZMod (q j)))
      (hT : (IdemAlg.pi fun j : κ => addCommGroupWNUAlg m (ZMod (q j)) (hq_sum j)).IsSubalg T)
      (hST : {a | f a = b} ⊆ T) (hneT : {a | f a = b} ≠ T) : T = Set.univ := by
    obtain ⟨y, hyT, hyS⟩ := Set.nonempty_of_ssubset (Set.ssubset_iff_subset_ne.mpr ⟨hST, hneT⟩)
    obtain ⟨a₀, ha₀⟩ := hsurj b
    let H := shiftAddSubgroup (maltsev_mem_of_pi_sum hm hT) (hST ha₀)
    have hyH : y - a₀ ∈ H := by simpa only [H, mem_shiftAddSubgroup, add_sub_cancel] using hyT
    have hfy : f (y - a₀) ≠ 0 := fun h0 => hyS <| by
      rw [map_sub, ha₀, sub_eq_zero] at h0
      exact h0
    refine Set.eq_univ_of_forall fun x => ?_
    let n := (f (x - a₀) * (f (y - a₀))⁻¹).val
    have hfn : f (n • (y - a₀)) = f (x - a₀) := by
      rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hfy, mul_one]
    have hdiff : x - a₀ - n • (y - a₀) ∈ H := mem_shiftAddSubgroup.mpr <| hST <| by
      change f (a₀ + (x - a₀ - n • (y - a₀))) = b
      rw [map_add, map_sub, ha₀, hfn, sub_self, add_zero]
    have hxH : x - a₀ ∈ H := sub_add_cancel (x - a₀) _ ▸ H.add_mem hdiff (H.nsmul_mem hyH n)
    simpa only [add_sub_cancel] using mem_shiftAddSubgroup.mp hxH
  refine ⟨primeProduct_hyperplane_isSubalg hq_sum ⟨j₀, hj₀⟩ c b, hneU, fun T₁ T₂ hT₁ hT₂ hEq => ?_⟩
  by_contra! hne
  rw [hmax T₁ hT₁ (hEq ▸ Set.inter_subset_left) hne.1,
    hmax T₂ hT₂ (hEq ▸ Set.inter_subset_right) hne.2, Set.univ_inter] at hEq
  exact hneU hEq

public section

/-- For `2 ≤ m` and a finite product of prime-field coordinatewise-sum `wnuSig m` algebras, a
nonempty subset `S` is a meet-irreducible subalgebra if and only if it is the exact solution set of
a single-prime affine hyperplane with at least one nonzero coefficient. -/
theorem primeProduct_isMeetIrred_iff_hyperplane {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {κ : Type u} [Fintype κ] {q : κ → ℕ}
    (hq : ∀ j, (q j).Prime)
    (hq_sum : ∀ (j : κ) (a : ZMod (q j)), m • a = a)
    {S : Set (∀ j : κ, ZMod (q j))} (hS_ne : S.Nonempty) :
    (IdemAlg.pi fun j : κ => addCommGroupWNUAlg m (ZMod (q j)) (hq_sum j)).IsMeetIrredSubalg S ↔
      ∃ (p : ℕ) (_ : p.Prime)
        (c : ∀ j : κ, q j = p → ZMod p) (b : ZMod p),
        (∃ (j : κ) (hj : q j = p), c j hj ≠ 0) ∧
        ∀ a : ∀ j : κ, ZMod (q j),
          a ∈ S ↔ (∑ j : κ, if hj : q j = p then c j hj * (hj ▸ a j) else 0) = b := by
  classical
  refine ⟨fun hS_mir => ?_, fun ⟨p, hp, c, b, hc, hS⟩ => ?_⟩
  swap
  · have hS_eq : S = {a | primeWeightedSum c a = b} :=
      Set.ext fun a => by simpa only [Set.mem_ofPred_eq, primeWeightedSum_apply] using hS a
    exact hS_eq ▸ primeProduct_isMeetIrred_of_hyperplane hm hq_sum hp c b hc
  have : ∀ j, Fact (q j).Prime := fun j => ⟨hq j⟩
  obtain ⟨a₀, ha₀⟩ := hS_ne
  let H := shiftAddSubgroup (maltsev_mem_of_pi_sum hm hS_mir.1) ha₀
  let P := (Finset.univ : Finset κ).image q
  have hp_mem (p : P) : p.val ∈ Set.range q :=
    let ⟨j, _, hj⟩ := Finset.mem_image.mp p.property
    ⟨j, hj⟩
  choose s hs using fun p : P =>
    addSubgroup_zmod_prime_eq_inter_dot_zero (let ⟨j, hj⟩ := hp_mem p; hj ▸ hq j)
      (primeBlockSubgroup q p.val H)
  let efun (p : P) (c : {j : κ // q j = p.val} → ZMod p.val) :=
    primeWeightedSum fun j hj => c ⟨j, hj⟩
  have heval_eq (p : P) (c : {j : κ // q j = p.val} → ZMod p.val) (z : ∀ j : κ, ZMod (q j)) :
      (∑ j : {j : κ // q j = p.val}, c j * (j.property ▸ z j.val)) = efun p c z := by
    rw [primeWeightedSum_apply, Finset.sum_dite, Finset.sum_const_zero, add_zero]
    exact Fintype.sum_equiv
      { toFun := fun j => ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩⟩
        invFun := fun j => ⟨j.val, (Finset.mem_filter.mp j.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ fun _ => rfl
  have heval_iff (p : P) (c : {j : κ // q j = p.val} → ZMod p.val) (a : ∀ j : κ, ZMod (q j)) :
      (∑ j : {j : κ // q j = p.val}, c j * (j.property ▸ (a - a₀) j.val)) = 0 ↔
        efun p c a = efun p c a₀ := by
    rw [heval_eq, map_sub, sub_eq_zero]
  let F (k : Σ p : P, {j : κ // q j = p.val} → ZMod p.val) : Set (∀ j : κ, ZMod (q j)) :=
    {a | efun k.1 k.2 a = efun k.1 k.2 a₀}
  obtain ⟨⟨p, c⟩, _, hSpc⟩ := hS_mir.exists_mem_finset_eq (Finset.univ.sigma s) F
    (fun k _ => primeProduct_hyperplane_isSubalg hq_sum (hp_mem k.1)
      (fun j hj => k.2 ⟨j, hj⟩) (efun k.1 k.2 a₀)) fun a => by
    have haS : a ∈ S ↔ a - a₀ ∈ H := by simp only [H, mem_shiftAddSubgroup, add_sub_cancel]
    rw [haS, mem_addSubgroup_iff_forall_primeBlock q (Set.finite_range q) H (a - a₀)]
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, F, Set.mem_ofPred_eq,
      Sigma.forall, Subtype.forall, Set.mem_range]
    exact ⟨fun h p hp c hc => (heval_iff ⟨p, hp⟩ c a).mp
        ((hs ⟨p, hp⟩ _).mp (h p (hp_mem ⟨p, hp⟩)) c hc),
      fun h p hp => let hp' : p ∈ P := by simpa only [P, Finset.mem_image, Finset.mem_univ,
        true_and] using hp
        (hs ⟨p, hp'⟩ _).mpr fun c hc => (heval_iff ⟨p, hp'⟩ c a).mpr (h p hp' c hc)⟩
  have hc_ne : ∃ (j : κ) (hj : q j = p.val), c ⟨j, hj⟩ ≠ 0 := by
    by_contra! hc0
    exact hS_mir.2.1 (hSpc.trans (Set.eq_univ_of_forall fun a =>
      (primeWeightedSum_eq_zero hc0 a).trans (primeWeightedSum_eq_zero hc0 a₀).symm))
  exact ⟨p.val, let ⟨j, hj⟩ := hp_mem p; hj ▸ hq j, fun j hj => c ⟨j, hj⟩, efun p c a₀, hc_ne,
    fun a => by
      simpa only [F, efun, Set.mem_ofPred_eq, primeWeightedSum_apply] using Set.ext_iff.mp hSpc a⟩

end

end Cslib.Logic.Polymorphism.IdemAlg
