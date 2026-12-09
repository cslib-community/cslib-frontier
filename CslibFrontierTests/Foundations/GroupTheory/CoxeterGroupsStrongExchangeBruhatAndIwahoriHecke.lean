/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.GroupTheory.CoxeterGroupsStrongExchangeBruhatAndIwahoriHecke
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Checked Witnesses and Axiom Guards for `CoxeterGroupsStrongExchangeBruhatAndIwahoriHecke`

Exercises:
1. Universal `CoxeterGroup m` realization (`coxeterGroup_realization_and_universal`) on the
   non-crystallographic dihedral matrix `I_2(5)` (`m 0 1 = 5`), the infinite dihedral matrix
   `I_2(∞)` (`m 0 1 = 0`), rank-`0` `A_0`, and `A_2` (`Equiv.Perm (Fin 3)`), together with
   computable `decide` checks on `IsCoxeterMatrix` and `IsCoxeterWordOfLength`.
2. Three-way equivalence `StrongExchange ↔ Exchange ↔ Deletion`
   (`coxeter_strongExchange_exchange_deletion_iff`) on `S_3`, a checked `PUnit` boundary witness
   demonstrating that `∀ i, s i ≠ 1` is necessary (`HasStrongExchangeProperty` holds while
   `HasExchangeProperty` and `HasDeletionProperty` fail), and `coxeterLength_sign_and_invSet_laws`.
3. Concrete reduced-word Matsumoto braid equivalence (`[0, 1, 0]` vs. `[1, 0, 1]` and
   inequivalence `[0, 1]` vs. `[1, 0]`), Bruhat partial order, Deodhar's `Z`-lifting lemma,
   unique longest involution `w_0`, and Kostant–Deodhar parabolic coset factorization (`J = {0}`).
4. All-`CommRing` Iwahori–Hecke algebras (`IwahoriHeckeAlg`) instantiated over `ℤ` (`q = 2`
   non-root-of-unity length-additivity `iff`), `ZMod 4` (`q = 3` unit invertibility in
   characteristic `4` with zero divisors on `B_2`), `ZMod 1` (zero ring), `q = 1` group-algebra
   isomorphism (`iwahoriHeckeOneAlgEquiv`), and `q = 0` idempotent `0`-Hecke / Demazure monoid.
5. Classical `A_n` (`Equiv.Perm`) and `B_n` (`HyperoctPerm`) Coxeter systems, signed inversion
   counts, longest elements, and Poincaré polynomial factorizations, plus standard-axiom
   `#guard_msgs` verification on all `16` public theorems.
-/

assert_not_exists Real
assert_not_exists Complex

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.GroupTheory
namespace CoxeterGroupsStrongExchangeBruhatAndIwahoriHecke

open Cslib.GroupTheory.CoxeterAndHecke
open scoped BigOperators

/-! ### 1. Universal Coxeter groups (`I_2(5)`, `I_2(0)`, `A_0`, `A_2`), Strong Exchange, & `hne` -/

/-- Non-crystallographic pentagonal dihedral Coxeter matrix `I_2(5)` (`m 0 1 = 5`). -/
private def i2FiveMatrix (i j : Fin 2) : ℕ :=
  if i = j then 1 else 5

/-- Infinite dihedral Coxeter matrix `I_2(∞)` (`m 0 1 = 0`). -/
private def i2InfMatrix (i j : Fin 2) : ℕ :=
  if i = j then 1 else 0

/-- Computable `instDecidableIsCoxeterMatrix` checks on `I_2(5)`, `I_2(∞)`, `A_2`, `B_2`, and a
non-Coxeter off-diagonal-`1` matrix. -/
example :
    IsCoxeterMatrix i2FiveMatrix ∧
    IsCoxeterMatrix i2InfMatrix ∧
    IsCoxeterMatrix (symmCoxeterMatrix 0) ∧
    IsCoxeterMatrix (symmCoxeterMatrix 2) ∧
    IsCoxeterMatrix (hyperoctCoxeterMatrix 2) ∧
    ¬ IsCoxeterMatrix (fun _ _ : Fin 2 => 1) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Non-crystallographic `I_2(5)` and infinite `I_2(∞)` universal Coxeter realizations:
`orderOf (s_0 * s_1) = 5` in `CoxeterGroup i2FiveMatrix`, `orderOf (s_0 * s_1) = 0` in
`CoxeterGroup i2InfMatrix`, and generator injectivity. -/
example :
    (IsCoxeterGroupSystem (coxeterGroupGen i2FiveMatrix) i2FiveMatrix ∧
      Function.Injective (coxeterGroupGen i2FiveMatrix) ∧
      orderOf (coxeterGroupGen i2FiveMatrix 0 * coxeterGroupGen i2FiveMatrix 1) = 5) ∧
    (IsCoxeterGroupSystem (coxeterGroupGen i2InfMatrix) i2InfMatrix ∧
      Function.Injective (coxeterGroupGen i2InfMatrix) ∧
      orderOf (coxeterGroupGen i2InfMatrix 0 * coxeterGroupGen i2InfMatrix 1) = 0) := by
  have h5 := coxeterGroup_realization_and_universal.{0} (m := i2FiveMatrix) (by decide)
  have h0 := coxeterGroup_realization_and_universal.{0} (m := i2InfMatrix) (by decide)
  exact ⟨⟨h5.left, h5.right.left, h5.left.left.right.right.left 0 1⟩,
    ⟨h0.left, h0.right.left, h0.left.left.right.right.left 0 1⟩⟩

/-- Universal property and canonical isomorphism `CoxeterGroup (symmCoxeterMatrix 2) ≃* S_3`. -/
example :
    (∃! φ : CoxeterGroup (symmCoxeterMatrix 2) →* Equiv.Perm (Fin 3),
      ∀ i : Fin 2, φ (coxeterGroupGen (symmCoxeterMatrix 2) i) = symmSimpleGen 2 i) ∧
    (∃ e : CoxeterGroup (symmCoxeterMatrix 2) ≃* Equiv.Perm (Fin 3),
      ∀ i : Fin 2, e (coxeterGroupGen (symmCoxeterMatrix 2) i) = symmSimpleGen 2 i) := by
  obtain ⟨hWS3, _⟩ := symmGroup_coxeter_and_poincare_poly.left 2
  have huniv := coxeterGroup_realization_and_universal (m := symmCoxeterMatrix 2) (by decide)
  refine ⟨huniv.right.right.left (symmSimpleGen 2) (fun i => by fin_cases i <;> decide)
    (fun i j _ => by fin_cases i <;> fin_cases j <;> decide),
    huniv.right.right.right hWS3⟩

/-- Computable `instDecidableIsCoxeterWordOfLength` evaluation on `S_3` (`Fin.revPerm` has a word
of length `3` and no word of length `0, 1, 2`). -/
example :
    ¬ IsCoxeterWordOfLength (symmSimpleGen 2) (Fin.revPerm : Equiv.Perm (Fin 3)) 0 ∧
    ¬ IsCoxeterWordOfLength (symmSimpleGen 2) (Fin.revPerm : Equiv.Perm (Fin 3)) 1 ∧
    ¬ IsCoxeterWordOfLength (symmSimpleGen 2) (Fin.revPerm : Equiv.Perm (Fin 3)) 2 ∧
    IsCoxeterWordOfLength (symmSimpleGen 2) (Fin.revPerm : Equiv.Perm (Fin 3)) 3 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Three-way equivalence `StrongExchange ↔ Exchange ↔ Deletion` on `S_3`, paired with
`exists_isCoxeterWordOfLength`. -/
example :
    HasStrongExchangeProperty (symmSimpleGen 2) ∧
    HasExchangeProperty (symmSimpleGen 2) ∧
    HasDeletionProperty (symmSimpleGen 2) ∧
    ∃ d : ℕ, IsCoxeterWordOfLength (symmSimpleGen 2) (Fin.revPerm : Equiv.Perm (Fin 3)) d := by
  obtain ⟨hWS3, _⟩ := symmGroup_coxeter_and_poincare_poly.left 2
  have hpre := hWS3.left
  have hiff := coxeter_strongExchange_exchange_deletion_iff
    (fun i => (hpre.right.left i).left)
    (fun i => (hpre.right.left i).right)
    hpre.right.right.right
  exact ⟨hiff.left.mpr hWS3.right, hWS3.right, hiff.right.mp hWS3.right,
    exists_isCoxeterWordOfLength hpre.right.right.right Fin.revPerm⟩

/-- Boundary witness on `PUnit` (`r = 1, s 0 = 1`) confirming that `(hne : ∀ i, s i ≠ 1)` is
required in `coxeter_strongExchange_exchange_deletion_iff`: `HasStrongExchangeProperty` holds
vacuously while both `HasExchangeProperty` and `HasDeletionProperty` fail. -/
example :
    let s : Fin 1 → PUnit := fun _ => 1
    (∀ i : Fin 1, s i * s i = 1) ∧
    (∀ g : PUnit, ∃ w : List (Fin 1), coxeterWordEval s w = g) ∧
    HasStrongExchangeProperty s ∧
    ¬ HasExchangeProperty s ∧
    ¬ HasDeletionProperty s := by
  intro s
  refine ⟨fun _ => rfl, fun _ => ⟨[], rfl⟩, ?_, ?_, ?_⟩
  · intro w t _ ⟨w₁, _, hw₁⟩
    exact absurd (hw₁ [] rfl) (Nat.not_lt_zero _)
  · intro hex
    have hred_nil : IsReducedCoxeterWord s [] := fun _ _ => Nat.zero_le _
    have hnred_one : ¬ IsReducedCoxeterWord s [0] := fun h =>
      Nat.not_succ_le_zero 0 (h [] rfl)
    obtain ⟨k, _⟩ := hex [] 0 hred_nil hnred_one
    exact Fin.elim0 k
  · intro hdel
    have hnred_one : ¬ IsReducedCoxeterWord s [0] := fun h =>
      Nat.not_succ_le_zero 0 (h [] rfl)
    obtain ⟨j, k, hjk, _⟩ := hdel [0] hnred_one
    have hjk_val : j.val < k.val := hjk
    have hj_lt : j.val < 1 := j.isLt
    have hk_lt : k.val < 1 := k.isLt
    omega

/-- Coxeter length, sign homomorphism, and left/right reflection-inversion cardinalities on
`S_3`. -/
example :
    ∃ hW : IsCoxeterGroupSystem (symmSimpleGen 2) (symmCoxeterMatrix 2),
      let len := coxeterLength (symmSimpleGen 2) hW.left.right.right.right
      len 1 = 0 ∧
      len (symmSimpleGen 2 0) = 1 ∧
      len (Fin.revPerm : Equiv.Perm (Fin 3)) = 3 ∧
      ((coxeterSignHom hW (Fin.revPerm : Equiv.Perm (Fin 3)) : ℤˣ) : ℤ) = -1 ∧
      (leftInvReflSet hW (Fin.revPerm : Equiv.Perm (Fin 3))).card = 3 ∧
      (rightInvReflSet hW (Fin.revPerm : Equiv.Perm (Fin 3))).card = 3 := by
  obtain ⟨hW, hlen, hrev, _⟩ := symmGroup_coxeter_and_poincare_poly.left 2
  have hlaws := coxeterLength_sign_and_invSet_laws hW
  refine ⟨hW, hlaws.left, hlaws.right.left 0, ?_, ?_, ?_⟩
  · rw [hlen, hrev]
  · rw [hlaws.right.right.right.right.right.right.right.left, hlen, hrev]; norm_num
  · have hc :=
      hlaws.right.right.right.right.right.right.right.right (Fin.revPerm : Equiv.Perm (Fin 3))
    rw [hlen, hrev] at hc
    exact hc

/-! ### 2. Matsumoto's theorem, Bruhat order, Deodhar lifting, `w_0`, and parabolic cosets -/

/-- Concrete Matsumoto braid equivalence `[0, 1, 0] ~ [1, 0, 1]` and braid inequivalence
`¬ ([0, 1] ~ [1, 0])` for reduced words in `S_3`. -/
example :
    CoxeterBraidEquiv (symmCoxeterMatrix 2) [0, 1, 0] [1, 0, 1] ∧
    ¬ CoxeterBraidEquiv (symmCoxeterMatrix 2) [0, 1] [1, 0] := by
  obtain ⟨hW, hlen, _, _⟩ := symmGroup_coxeter_and_poincare_poly.left 2
  have hred_iff := (coxeterLength_sign_and_invSet_laws hW).right.right.right.right.right.left
  have hw1 : IsReducedCoxeterWord (symmSimpleGen 2) [0, 1, 0] := by
    rw [hred_iff, hlen]; decide
  have hw2 : IsReducedCoxeterWord (symmSimpleGen 2) [1, 0, 1] := by
    rw [hred_iff, hlen]; decide
  have hw01 : IsReducedCoxeterWord (symmSimpleGen 2) [0, 1] := by
    rw [hred_iff, hlen]; decide
  have hw10 : IsReducedCoxeterWord (symmSimpleGen 2) [1, 0] := by
    rw [hred_iff, hlen]; decide
  refine ⟨(matsumoto_reduced_word_iff hW hw1 hw2).mp (by decide), fun hb => ?_⟩
  have heq := (matsumoto_reduced_word_iff hW hw01 hw10).mpr hb
  revert heq; decide

/-- Non-vacuous Bruhat order, partial-order structure, and Deodhar `Z`-lifting witness in `S_3`
(`u = s_1`, `v = Fin.revPerm`, `i = 0`, where `ℓ(s_0 * v) = 2 < 3 = ℓ(v)` and
`ℓ(u) = 1 < 2 = ℓ(s_0 * u)`). -/
example :
    (∃ po : PartialOrder (Equiv.Perm (Fin 3)),
      ∀ a b, po.le a b ↔ CoxeterBruhatLe (symmSimpleGen 2) a b) ∧
    CoxeterBruhatLe (symmSimpleGen 2) (symmSimpleGen 2 1) Fin.revPerm ∧
    CoxeterBruhatLe (symmSimpleGen 2) (symmSimpleGen 2 0 * symmSimpleGen 2 1) Fin.revPerm ∧
    CoxeterBruhatLe (symmSimpleGen 2) (symmSimpleGen 2 1)
      (symmSimpleGen 2 0 * Fin.revPerm) := by
  obtain ⟨hW, hlen, _, _⟩ := symmGroup_coxeter_and_poincare_poly.left 2
  have hbru := coxeterBruhat_subword_indep_and_partialOrder hW
  have hshort_iff :=
    (coxeterLength_sign_and_invSet_laws hW).right.right.right.right.right.right.left
  have hv : CoxeterStrictlyShorter (symmSimpleGen 2)
      (symmSimpleGen 2 0 * Fin.revPerm) Fin.revPerm := by
    rw [hshort_iff, hlen, hlen]; decide
  have hu : CoxeterStrictlyShorter (symmSimpleGen 2)
      (symmSimpleGen 2 1) (symmSimpleGen 2 0 * symmSimpleGen 2 1) := by
    rw [hshort_iff, hlen, hlen]; decide
  have hle_uv : CoxeterBruhatLe (symmSimpleGen 2) (symmSimpleGen 2 1) Fin.revPerm := by
    have hred_iff := (coxeterLength_sign_and_invSet_laws hW).right.right.right.right.right.left
    refine ⟨[1], [0, 1, 0], ?_, ?_, by decide, by decide,
      List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ List.Sublist.slnil))⟩
    · rw [hred_iff, hlen]; decide
    · rw [hred_iff, hlen]; decide
  have hdeo := deodhar_bruhat_lifting hW hv hu
  exact ⟨hbru.right.left, hle_uv, hdeo.left.mp hle_uv, hdeo.right.mp hle_uv⟩

/-- Unique longest element `w_0` and Kostant–Deodhar parabolic coset `∃!` factorization (`J = {0}`)
on `S_3`. -/
example :
    ∃ hW : IsCoxeterGroupSystem (symmSimpleGen 2) (symmCoxeterMatrix 2),
      let hgen := hW.left.right.right.right
      let len := coxeterLength (symmSimpleGen 2) hgen
      (∃! w₀ : Equiv.Perm (Fin 3),
        (∀ w, len w ≤ len w₀) ∧
        w₀ * w₀ = 1 ∧
        len w₀ = (Finset.univ.filter (fun t : Equiv.Perm (Fin 3) =>
          ∃ (g : Equiv.Perm (Fin 3)) (i : Fin 2), t = g * symmSimpleGen 2 i * g⁻¹)).card ∧
        (∀ w, CoxeterBruhatLe (symmSimpleGen 2) w w₀ ∧
          len (w₀ * w) = len w₀ - len w ∧ len (w * w₀) = len w₀ - len w) ∧
        ∀ u v, CoxeterBruhatLe (symmSimpleGen 2) u v ↔
          CoxeterBruhatLe (symmSimpleGen 2) (w₀ * v) (w₀ * u)) ∧
      ∃! p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3),
        (Fin.revPerm : Equiv.Perm (Fin 3)) = p.fst * p.snd ∧
        IsMinParabolicCosetRep (symmSimpleGen 2) ({0} : Finset (Fin 2)) p.fst ∧
        p.snd ∈ parabolicSubgroup (symmSimpleGen 2) ({0} : Finset (Fin 2)) ∧
        ∀ [DecidableEq (Equiv.Perm (Fin 3))],
          coxeterLength (symmSimpleGen 2) hgen Fin.revPerm =
            coxeterLength (symmSimpleGen 2) hgen p.fst +
              coxeterLength (symmSimpleGen 2) hgen p.snd ∧
          ∀ v' ∈ parabolicSubgroup (symmSimpleGen 2) ({0} : Finset (Fin 2)),
            coxeterLength (symmSimpleGen 2) hgen (p.fst * v') =
              coxeterLength (symmSimpleGen 2) hgen p.fst +
                coxeterLength (symmSimpleGen 2) hgen v' := by
  obtain ⟨hW, _⟩ := symmGroup_coxeter_and_poincare_poly.left 2
  exact ⟨hW, finite_coxeter_existsUnique_longest hW,
    kostant_deodhar_parabolic_coset hW ({0} : Finset (Fin 2)) Fin.revPerm⟩

/-! ### 3. All-`CommRing` Iwahori–Hecke algebras (`ℤ`, `ZMod 4`, `ZMod 1`, `q = 1`, `q = 0`) -/

/-- Over `ℤ` at `q = 2` on `S_3`: quadratic law, index character `ind (T w₀) = 8`, and exact
non-root-of-unity length-additivity `iff`. -/
example :
    ∃ hW : IsCoxeterGroupSystem (symmSimpleGen 2) (symmCoxeterMatrix 2),
      let T := iwahoriHeckeBasis ℤ (2 : ℤ) hW
      let len := coxeterLength (symmSimpleGen 2) hW.left.right.right.right
      (T (symmSimpleGen 2 0) - (2 : ℤ) • 1) * (T (symmSimpleGen 2 0) + 1) = 0 ∧
      (∃ ind : IwahoriHeckeAlg ℤ (2 : ℤ) hW →ₐ[ℤ] ℤ, ind (T Fin.revPerm) = 8) ∧
      ∀ u v : Equiv.Perm (Fin 3), T (u * v) = T u * T v ↔ len (u * v) = len u + len v := by
  obtain ⟨hW, hlen, hrev, _⟩ := symmGroup_coxeter_and_poincare_poly.left 2
  have hquad := iwahoriHecke_quadratic_step_and_index (2 : ℤ) hW
  have hmul := iwahoriHecke_basis_mul_and_additivity_iff (2 : ℤ) hW
  obtain ⟨ind, hind⟩ := hquad.right.right.right.right.right.right
  have hpow_inj : ∀ a b : ℕ, a < b → (2 : ℤ) ^ a ≠ (2 : ℤ) ^ b := by
    intro a b hab heq
    have hnat : (2 : ℕ) ^ a < (2 : ℕ) ^ b := Nat.pow_lt_pow_right (by decide) hab
    have heq_z : ((2 ^ a : ℕ) : ℤ) = ((2 ^ b : ℕ) : ℤ) := by push_cast; exact heq
    exact absurd (Nat.cast_injective heq_z) (ne_of_lt hnat)
  refine ⟨hW, hquad.right.right.right.left 0, ⟨ind, ?_⟩, hmul.right.left hpow_inj⟩
  rw [hind, hlen, hrev]; norm_num

/-- Over `ZMod 4` (non-domain of characteristic `4`) at unit `q = 3` on `B_2` (`HyperoctPerm 2`),
and over the zero ring `ZMod 1` on `A_0`: basis invertibility and degenerate ring compatibility. -/
example :
    (∃ hWB2 : IsCoxeterGroupSystem (hyperoctSimpleGen 2) (hyperoctCoxeterMatrix 2),
      ∀ w : HyperoctPerm 2, IsUnit (iwahoriHeckeBasis (ZMod 4) (3 : ZMod 4) hWB2 w)) ∧
    ∃ hWA0 : IsCoxeterGroupSystem (symmSimpleGen 0) (symmCoxeterMatrix 0),
      ∀ u v : Equiv.Perm (Fin 1),
        iwahoriHeckeBasis (ZMod 1) (0 : ZMod 1) hWA0 (u * v) =
          iwahoriHeckeBasis (ZMod 1) (0 : ZMod 1) hWA0 u *
            iwahoriHeckeBasis (ZMod 1) (0 : ZMod 1) hWA0 v := by
  obtain ⟨_, _, _, ⟨hWB2, _⟩, _⟩ := hyperoct_coxeter_and_poincare_poly 2
  obtain ⟨hWA0, _⟩ := symmGroup_coxeter_and_poincare_poly.left 0
  have hq3 : IsUnit (3 : ZMod 4) := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
  exact ⟨⟨hWB2, (iwahoriHecke_basis_isUnit_of_isUnit hq3 hWB2).right⟩,
    ⟨hWA0, (iwahoriHecke_basis_mul_and_additivity_iff (0 : ZMod 1) hWA0).right.right.right.mpr
      (Or.inr rfl)⟩⟩

/-- At `q = 1` over `ℤ` (`iwahoriHeckeOneAlgEquiv` group-algebra convolution isomorphism) and at
`q = 0` over `ℤ` (`0`-Hecke idempotent generators `π_i^2 = π_i`, braid law, and Demazure monoid). -/
example :
    ∃ hW : IsCoxeterGroupSystem (symmSimpleGen 2) (symmCoxeterMatrix 2),
      (∀ w : Equiv.Perm (Fin 3),
        iwahoriHeckeOneAlgEquiv ℤ hW (iwahoriHeckeBasis ℤ (1 : ℤ) hW w) =
          coxeterGroupAlgOf ℤ w) ∧
      (∀ g h : Equiv.Perm (Fin 3),
        coxeterGroupAlgOf ℤ (g * h) = coxeterGroupAlgOf ℤ g * coxeterGroupAlgOf ℤ h) ∧
      (zeroHeckePi ℤ hW 0) ^ 2 = zeroHeckePi ℤ hW 0 ∧
      ((coxeterAltWord (0 : Fin 2) 1 3).map (zeroHeckePi ℤ hW)).prod =
        ((coxeterAltWord (1 : Fin 2) 0 3).map (zeroHeckePi ℤ hW)).prod ∧
      (∀ u v w : Equiv.Perm (Fin 3),
        demazureMul hW (demazureMul hW u v) w = demazureMul hW u (demazureMul hW v w)) ∧
      CoxeterBruhatLe (symmSimpleGen 2) (symmSimpleGen 2 0 * symmSimpleGen 2 0)
        (demazureMul hW (symmSimpleGen 2 0) (symmSimpleGen 2 0)) := by
  obtain ⟨hW, _⟩ := symmGroup_coxeter_and_poincare_poly.left 2
  have h1 := iwahoriHeckeOneAlgEquiv_apply_and_conv ℤ hW
  have h0 := iwahoriHecke_zero_idempotent_and_demazure ℤ hW
  refine ⟨hW, h1.left, fun g h => (h1.right 1 1 g h).right, (h0.left 0).right, ?_,
    h0.right.right.left, (h0.right.right.right (symmSimpleGen 2 0) (symmSimpleGen 2 0)).left⟩
  simpa only [show symmCoxeterMatrix 2 0 1 = 3 by decide] using
    h0.right.left 0 1 (by decide)

/-! ### 4. Classical `A_n` (`Equiv.Perm`) and `B_n` (`HyperoctPerm`) Poincaré polynomials -/

/-- Concrete `A_n` and `B_n` cardinalities, longest-element lengths, signed inversions, and
expanded Poincaré polynomials in `Polynomial ℤ` for `S_3` and `B_2`. -/
example :
    symmInversionCount (Fin.revPerm : Equiv.Perm (Fin 4)) = 6 ∧
    Fintype.card (HyperoctPerm 2) = 8 ∧
    Fintype.card (HyperoctPerm 3) = 48 ∧
    hyperoctInversionCount (hyperoctLongest 2) = 4 ∧
    hyperoctInversionCount (hyperoctLongest 3) = 9 ∧
    (∑ w : Equiv.Perm (Fin 3), (Polynomial.X : Polynomial ℤ) ^ symmInversionCount w) =
      1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 ∧
    (∑ g : HyperoctPerm 2, (Polynomial.X : Polynomial ℤ) ^ hyperoctInversionCount g) =
      (1 + Polynomial.X) * (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3) := by
  have hB2 := hyperoct_coxeter_and_poincare_poly 2
  have hB3 := hyperoct_coxeter_and_poincare_poly 3
  refine ⟨by decide, by rw [hB2.right.right.left]; decide, by rw [hB3.right.right.left]; decide,
    by decide, by decide, ?_, ?_⟩
  · rw [symmGroup_coxeter_and_poincare_poly.right 3]
    simp only [Fin.prod_univ_castSucc, Fin.prod_univ_zero, Fin.val_last, Fin.val_castSucc,
      Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  · rw [hB2.right.right.right.right]
    simp only [Fin.prod_univ_castSucc, Fin.prod_univ_zero, Fin.val_last, Fin.val_castSucc,
      Finset.sum_range_succ, Finset.sum_range_zero]
    ring

/-! ### 5. Standard-axiom `#guard_msgs` verification on all `16` public theorems -/

/-- info: 'Cslib.GroupTheory.CoxeterAndHecke.exists_isCoxeterWordOfLength' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_isCoxeterWordOfLength

/-- info: 'Cslib.GroupTheory.CoxeterAndHecke.coxeterGroup_realization_and_universal' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coxeterGroup_realization_and_universal

/-- info: 'Cslib.GroupTheory.CoxeterAndHecke.coxeter_strongExchange_exchange_deletion_iff' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coxeter_strongExchange_exchange_deletion_iff

/-- info: 'Cslib.GroupTheory.CoxeterAndHecke.coxeterLength_sign_and_invSet_laws' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coxeterLength_sign_and_invSet_laws

/-- info: 'Cslib.GroupTheory.CoxeterAndHecke.matsumoto_reduced_word_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms matsumoto_reduced_word_iff

/-- info: 'Cslib.GroupTheory.CoxeterAndHecke.coxeterBruhat_subword_indep_and_partialOrder' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coxeterBruhat_subword_indep_and_partialOrder

/-- info: 'Cslib.GroupTheory.CoxeterAndHecke.deodhar_bruhat_lifting' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deodhar_bruhat_lifting

/-- info: 'Cslib.GroupTheory.CoxeterAndHecke.finite_coxeter_existsUnique_longest' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_coxeter_existsUnique_longest

/-- info: 'Cslib.GroupTheory.CoxeterAndHecke.kostant_deodhar_parabolic_coset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kostant_deodhar_parabolic_coset

/-- info: 'Cslib.GroupTheory.CoxeterAndHecke.iwahoriHecke_quadratic_step_and_index' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms iwahoriHecke_quadratic_step_and_index

/-- info: 'Cslib.GroupTheory.CoxeterAndHecke.iwahoriHecke_basis_mul_and_additivity_iff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms iwahoriHecke_basis_mul_and_additivity_iff

/-- info: 'Cslib.GroupTheory.CoxeterAndHecke.iwahoriHecke_basis_isUnit_of_isUnit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms iwahoriHecke_basis_isUnit_of_isUnit

/-- info: 'Cslib.GroupTheory.CoxeterAndHecke.iwahoriHeckeOneAlgEquiv_apply_and_conv' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms iwahoriHeckeOneAlgEquiv_apply_and_conv

/-- info: 'Cslib.GroupTheory.CoxeterAndHecke.iwahoriHecke_zero_idempotent_and_demazure' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms iwahoriHecke_zero_idempotent_and_demazure

/-- info: 'Cslib.GroupTheory.CoxeterAndHecke.symmGroup_coxeter_and_poincare_poly' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms symmGroup_coxeter_and_poincare_poly

/-- info: 'Cslib.GroupTheory.CoxeterAndHecke.hyperoct_coxeter_and_poincare_poly' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hyperoct_coxeter_and_poincare_poly

end CoxeterGroupsStrongExchangeBruhatAndIwahoriHecke
end CslibFrontierTests.Foundations.GroupTheory
