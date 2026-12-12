/-
Copyright (c) 2026 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.Functions
import CslibFrontier.Computability.Communication.Nondeterministic.Basic
import CslibFrontier.Computability.Communication.Nondeterministic.Functions

/-! # Nondeterministic communication complexity (covers, relations, and inner product) tests -/

set_option linter.privateModule false

namespace CslibFrontierTests.NondeterministicCommunication

open Finset Cslib Cslib.Communication Cslib.Communication.Nondeterministic

private theorem card_mul_le_one_of_equality (S T : Finset (Fin 3))
    (h : ∀ x ∈ S, ∀ y ∈ T, equality x y = true) : #S * #T ≤ 1 := by
  revert h
  decide +revert

private theorem ecomplexityFun_false_equality_bool :
    ecomplexityFun false (equality : Bool → Bool → Bool) Set.univ Set.univ = 1 := by
  refine le_antisymm (ecomplexityFun_le_iff.mpr ?_) ?_
  · refine ⟨fun w => ({w 0}, {!w 0}), isCover_fun_iff.mpr ⟨?_, ?_⟩⟩
    · intro w x _ hx y _ hy
      simp only [Set.mem_singleton_iff] at hx hy
      simp [equality, hx, hy]
    · intro x _ y _ h
      refine ⟨fun _ => x, rfl, ?_⟩
      cases x <;> cases y <;> simp_all [equality]
  · refine le_ecomplexityFun_of_isFoolingSet (S := {(false, true), (true, false)}) ?_ (by simp)
      (by decide)
    simp [IsFoolingSet, equality]

private def promiseEq (x y : Bool) (b : Bool) : Prop := x = y → b = true

private def eqProtocol : Protocol Bool Bool Bool :=
  .alice id (.bob id (.output true) (.output false)) (.bob id (.output false) (.output true))

/-- Exact `N¹(EQ)` on `Fin 3`, subdomain collapse, fooling-set and rectangle-size bounds, `N⁰(EQ)`
and negation on `Bool`, `promiseEq` vs unsatisfiable relation, protocol upper bound, and
`N⁰(IP₁) = 1`. -/
example :
    ecomplexityFun true (equality : Fin 3 → Fin 3 → Bool) Set.univ Set.univ = 2 ∧
    ecomplexityFun true (equality : Fin 3 → Fin 3 → Bool) {0} {0, 1} = 0 ∧
    (1 : ℕ∞) ≤ ecomplexityFun true (equality : Fin 3 → Fin 3 → Bool) {0, 1} {0, 1} ∧
    ecomplexityFun true (fun x y : Bool => !equality x y) Set.univ Set.univ = 1 ∧
    ecomplexity true (fun x y b => promiseEq x y (!b)) Set.univ Set.univ = 0 ∧
    ecomplexity true (fun (_ _ _ : Bool) => False) Set.univ Set.univ = ⊤ ∧
    ecomplexityFun true (equality : Bool → Bool → Bool) Set.univ Set.univ ≤ 2 ∧
    ecomplexity true promiseEq Set.univ Set.univ = 0 ∧
    ecomplexityFun false (fun x y : BitString 1 => x ⬝ᵥ y) Set.univ Set.univ = 1 := by
  have hzero : ecomplexityFun true (equality : Fin 3 → Fin 3 → Bool) {0} Set.univ = 0 :=
    nonpos_iff_eq_zero.mp <| ecomplexityFun_le_iff.mpr ⟨fun _ => ({0}, {0}), isCover_fun_iff.mpr
      ⟨fun _ x hx _ y _ hy => by simp_all [equality],
        fun x hx y _ h => ⟨0, hx, by simp_all [equality]⟩⟩⟩
  have hprom : ecomplexity false promiseEq Set.univ Set.univ = 0 :=
    nonpos_iff_eq_zero.mp <| ecomplexity_le_iff.mpr
      ⟨fun _ => (∅, ∅), fun _ _ _ hx => hx.elim, fun _ _ _ _ h => (h fun _ => rfl).elim⟩
  refine ⟨?_,
    nonpos_iff_eq_zero.mp <| (ecomplexityFun_mono le_rfl (Set.subset_univ _)).trans hzero.le,
    le_ecomplexityFun_of_isFoolingSet (isFoolingSet_equality {0, 1}) (by decide) (by decide),
    by rw [ecomplexityFun_not, Bool.not_true, ecomplexityFun_false_equality_bool],
    by rw [ecomplexity_not, Bool.not_true, hprom],
    top_le_iff.mp <| le_ecomplexity_iff.mpr fun _ ⟨C, hmem, hcov⟩ => by
      obtain ⟨w, hx, hy⟩ := hcov false trivial false trivial id
      exact (hmem w _ trivial hx _ trivial hy).elim,
    (ecomplexityFun_le_protocol true).trans <|
      (Protocol.ecomplexityFun_le_depth (p := eqProtocol)
        (funext₂ fun x y => by cases x <;> cases y <;> rfl)).trans (by decide),
    nonpos_iff_eq_zero.mp <| (ecomplexity_le_protocol true).trans <|
      (Protocol.ecomplexity_le_depth (p := .output true) (R := promiseEq) (A := Set.univ)
        (B := Set.univ) fun _ _ _ _ _ => rfl).trans (by simp),
    ?_⟩
  · refine le_antisymm (ecomplexityFun_le_iff.mpr ?_) (le_ecomplexityFun_iff.mpr fun k hk => ?_)
    · let e := BitString.equivFin 2
      refine ⟨fun w => ({x | (x : ℕ) = e w}, {y | (y : ℕ) = e w}), isCover_fun_iff.mpr ⟨?_, ?_⟩⟩
      · intro w x _ hx y _ hy
        simp only [Set.mem_ofPred_eq] at hx hy
        simp [equality, Fin.ext_iff, hx, hy]
      · intro x _ y _ h
        simp only [equality, decide_eq_true_eq] at h
        exact ⟨e.symm ⟨x, by omega⟩, by simp, by simp [h]⟩
    · have : #{q ∈ (univ : Finset (Fin 3)) ×ˢ univ | equality q.1 q.2 = true} ≤ 2 ^ k * 1 :=
        HasCover.card_le_two_pow_mul (fun S _ T _ h => card_mul_le_one_of_equality S T h)
          (by simpa only [coe_univ] using hk)
      have h3 : #{q ∈ (univ : Finset (Fin 3)) ×ˢ univ | equality q.1 q.2 = true} = 3 := by decide
      rw [h3, mul_one] at this
      have : 2 ≤ k := by rcases k with _ | _ | k <;> simp_all
      exact_mod_cast this
  · refine le_antisymm (ecomplexityFun_le_iff.mpr ?_) (le_ecomplexityFun_false_dotProduct 1)
    refine ⟨fun w => if w 0 then ({x | x 0 = false}, Set.univ) else (Set.univ, {y | y 0 = false}),
      isCover_fun_iff.mpr ⟨fun w x _ hx y _ hy => ?_, fun x _ y _ h => ?_⟩⟩
    · cases hw : w 0 <;> simp only [hw, ite_true, ite_false, Bool.false_eq_true, Set.mem_ofPred_eq,
        Set.mem_univ] at hx hy <;> simp [dotProduct, Bool.mul_eq_and, hx, hy]
    · cases hx : x 0
      · exact ⟨fun _ => true, by simp [hx], trivial⟩
      · refine ⟨fun _ => false, trivial, ?_⟩
        simpa [dotProduct, Bool.mul_eq_and, hx] using h

end CslibFrontierTests.NondeterministicCommunication
