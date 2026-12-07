/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.GraphIsomorphism
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Concrete witnesses for `SumOfSquares.GraphIsomorphism`

Exercises:
* Small isomorphic graphs (`K₃` vs `K₃` on `Fin 3`): soundness (`exists_eval_isoEqs_iff`,
  `exists_eval_isoQuadEqs_iff` over `ZMod 2`) and non-refutability at every degree over `ℤ` and `ℚ`.
* Concrete degree-`1` Sherali–Adams refutation of `K₃` vs `P₃` over `ℚ` via
  `refutableInDegree_one_iso_of_edgeCount_ne`, and of `K₂` vs `K₃` via
  `refutableInDegree_one_iso_of_card_ne`.
* Concrete non-isomorphic `1`-WL-equivalent pair (`C₆` vs `K₃ ⊔ K₃`): exhibits a direct
  `2`-pebble bijective back-and-forth invariant, deducing non-refutability at degree `1` for
  `isoEqs` and degree `2` for `isoQuadEqs` over `ℤ` and `ℚ`.
* Instantiation of the Cai–Fürer–Immerman lower bounds `not_refutableInDegree_iso_cfiEven_cfiOdd`,
  `exists_nonisomorphic_not_refutableInDegree_iso`, and
  `exists_nonisomorphic_linear_degree_not_refutableInDegree_iso` over `ℤ` and `ℚ`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GraphIsomorphism

open Finset SimpleGraph Cslib.Logic.PL Cslib.Logic.PL.SheraliAdams Cslib.Logic.FO FirstOrder
  Language

/-! ### 1. Small concrete graphs: `K₃`, `P₃`, `K₂` -/

/-- `K₃` is isomorphic to itself, so `(SOS.Psatz.boxIneqs _ R, isoEqs K3 K3)` has a `{0, 1}`
solution and no Sherali–Adams refutation at any degree over `ℤ` or `ℚ`. -/
example (d : ℕ) :
    let K3 : SimpleGraph (Fin 3) := ⊤
    (∃ x : Fin 3 × Fin 3 → ℚ,
      (∀ f ∈ SOS.Psatz.boxIneqs (Fin 3 × Fin 3) ℚ, 0 ≤ MvPolynomial.eval x f) ∧
      (∀ g ∈ isoEqs (R := ℚ) K3 K3, MvPolynomial.eval x g = 0)) ∧
    (∃ x : Fin 3 × Fin 3 → ZMod 2,
      ∀ g ∈ isoQuadEqs (R := ZMod 2) K3 K3, MvPolynomial.eval x g = 0) ∧
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs (Fin 3 × Fin 3) ℤ) (isoEqs (R := ℤ) K3 K3) d ∧
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs (Fin 3 × Fin 3) ℚ) (isoEqs (R := ℚ) K3 K3) d := by
  intro K3
  refine ⟨exists_eval_isoEqs_iff.2 ⟨SimpleGraph.Iso.refl⟩,
    exists_eval_isoQuadEqs_iff.2 ⟨SimpleGraph.Iso.refl⟩,
    (Iso.isoPseudoExpectation (R := ℤ) SimpleGraph.Iso.refl d).not_refutableInDegree,
    (Iso.isoPseudoExpectation (R := ℚ) SimpleGraph.Iso.refl d).not_refutableInDegree⟩

/-- Ordinary-`import` client check of `Iso.isoPseudoExpectation_toLinearMap` and
`wlQuadPseudoExpectation_toLinearMap_eq`. -/
example (d : ℕ) (p : MvPolynomial (Fin 3 × Fin 3) ℚ) :
    let K3 : SimpleGraph (Fin 3) := ⊤
    (Iso.isoPseudoExpectation (R := ℚ) (SimpleGraph.Iso.refl (G := K3)) d).toLinearMap
        (MvPolynomial.X (0, 0)) = 1 ∧
      (wlQuadPseudoExpectation (R := ℚ) (k := 1) (G := K3) (H := K3)
        (fun _ => rfl)).toLinearMap p =
        (wlPseudoExpectation (R := ℚ) (k := 1) (G := K3) (H := K3)
          (fun _ => rfl)).toLinearMap p := by
  intro K3
  refine ⟨?_, congrArg (fun f => f p) (wlQuadPseudoExpectation_toLinearMap_eq (fun _ => rfl))⟩
  simp only [Iso.isoPseudoExpectation_toLinearMap, AlgHom.toLinearMap_apply, MvPolynomial.aeval_X,
    isoEval_apply, RelIso.refl_apply, ↓reduceIte]

/-- Concrete degree-`1` static Sherali–Adams refutation of `K₃` vs `P₃` over `ℚ` (and hence
non-isomorphism `IsEmpty (K3 ≃g P3)`). -/
example :
    let K3 : SimpleGraph (Fin 3) := ⊤
    let P3 : SimpleGraph (Fin 3) :=
      { Adj := fun u v =>
          (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
        symm := ⟨fun _ _ h => by rcases h with h | h | h | h <;> tauto⟩
        loopless := ⟨fun v h => by fin_cases v <;> simp at h⟩ }
    RefutableInDegree (SOS.Psatz.boxIneqs (Fin 3 × Fin 3) ℚ) (isoEqs (R := ℚ) K3 P3) 1 ∧
    IsEmpty (K3 ≃g P3) := by
  intro K3 P3
  have hcard_eq : ∀ (P : Fin 3 → Prop) [DecidablePred P] (S : Finset (Fin 3)),
      (∀ x, P x ↔ x ∈ S) → #(Finset.univ.filter P) = #S := fun P _ S hS =>
    congrArg Finset.card (by ext x; simpa only [mem_filter, mem_univ, true_and] using hS x)
  have href := refutableInDegree_one_iso_of_edgeCount_ne (R := ℚ) K3 P3 (by
    have hK : (∑ v : Fin 3, #(Finset.univ.filter (K3.Adj v))) = 6 := by
      rw [Fin.sum_univ_three,
        hcard_eq _ ({1, 2} : Finset (Fin 3)) (fun x => by fin_cases x <;> decide),
        hcard_eq _ ({0, 2} : Finset (Fin 3)) (fun x => by fin_cases x <;> decide),
        hcard_eq _ ({0, 1} : Finset (Fin 3)) (fun x => by fin_cases x <;> decide)]
      decide
    have hP : (∑ w : Fin 3, #(Finset.univ.filter (P3.Adj w))) = 4 := by
      rw [Fin.sum_univ_three,
        hcard_eq _ ({1} : Finset (Fin 3)) (fun x => by fin_cases x <;> decide),
        hcard_eq _ ({0, 2} : Finset (Fin 3)) (fun x => by fin_cases x <;> decide),
        hcard_eq _ ({1} : Finset (Fin 3)) (fun x => by fin_cases x <;> decide)]
      decide
    refine ne_of_eq_of_ne ?_ (ne_of_ne_of_eq (by decide : (6 : ℕ) ≠ 4) ?_)
    · exact (Finset.sum_congr rfl fun v _ => congrArg Finset.card (by ext x; simp)).trans hK
    · exact ((Finset.sum_congr rfl fun w _ => congrArg Finset.card (by ext x; simp)).trans hP).symm)
  exact ⟨href, isEmpty_iso_of_refutableInDegree_iso href⟩

/-- Concrete degree-`1` static Sherali–Adams refutation of `K₂` vs `K₃` over `ℚ` via vertex-count
mismatch. -/
example :
    RefutableInDegree (SOS.Psatz.boxIneqs (Fin 2 × Fin 3) ℚ)
      (isoEqs (R := ℚ) (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3))) 1 :=
  refutableInDegree_one_iso_of_card_ne (R := ℚ) (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3))
    (by decide)

/-! ### 2. Concrete non-isomorphic `1`-WL-equivalent pair: `C₆` vs `K₃ ⊔ K₃` -/

private def C6 : SimpleGraph (Fin 6) where
  Adj u v := (u + 1 = v) ∨ (v + 1 = u)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by fin_cases v <;> simp at h⟩

private def TwoK3 : SimpleGraph (Fin 2 × Fin 3) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private def c6BaseFun : Fin 6 → Fin 2 × Fin 3
  | 0 => (0, 0) | 1 => (0, 1) | 5 => (0, 2)
  | 2 => (1, 0) | 3 => (1, 1) | 4 => (1, 2)

private lemma c6_twoK3_bij_neighbor (u : Fin 6) (w : Fin 2 × Fin 3) :
    ∃ f : Fin 6 ≃ Fin 2 × Fin 3, f u = w ∧ ∀ v : Fin 6, C6.Adj u v ↔ TwoK3.Adj w (f v) := by
  have hf0_bij : Function.Bijective c6BaseFun := by decide
  have hf0_adj : ∀ x : Fin 6, C6.Adj 0 x ↔ TwoK3.Adj (0, 0) (c6BaseFun x) := by
    dsimp [C6, TwoK3]
    decide
  have hrot_adj : ∀ u' x y : Fin 6, C6.Adj (x + u') (y + u') ↔ C6.Adj x y := by
    dsimp [C6]
    decide
  have haut_adj : ∀ (w' x y : Fin 2 × Fin 3),
      TwoK3.Adj (x.1 + w'.1, x.2 + w'.2) (y.1 + w'.1, y.2 + w'.2) ↔ TwoK3.Adj x y := by
    dsimp [TwoK3]
    decide
  let e0 : Fin 6 ≃ Fin 2 × Fin 3 := Equiv.ofBijective c6BaseFun hf0_bij
  let ew : Fin 2 × Fin 3 ≃ Fin 2 × Fin 3 :=
    Equiv.prodCongr (Equiv.addRight w.1) (Equiv.addRight w.2)
  refine ⟨((Equiv.addRight u).symm.trans e0).trans ew, ?_, ?_⟩
  · have h0 : (Equiv.addRight u).symm u = 0 := by simp
    change ((c6BaseFun ((Equiv.addRight u).symm u)).1 + w.1,
      (c6BaseFun ((Equiv.addRight u).symm u)).2 + w.2) = w
    rw [h0]
    simp [c6BaseFun]
  · intro v
    have h1 : C6.Adj u v ↔ C6.Adj 0 ((Equiv.addRight u).symm v) := by
      simpa using hrot_adj u 0 ((Equiv.addRight u).symm v)
    have h2 := haut_adj w (0, 0) (c6BaseFun ((Equiv.addRight u).symm v))
    have hw0 : ((0 : Fin 2) + w.1, (0 : Fin 3) + w.2) = w := by simp
    rw [hw0] at h2
    change C6.Adj u v ↔ TwoK3.Adj w
      ((c6BaseFun ((Equiv.addRight u).symm v)).1 + w.1,
        (c6BaseFun ((Equiv.addRight u).symm v)).2 + w.2)
    rw [h1, hf0_adj, ← h2]

private lemma c6_twoK3_bijPebbleWinsForever :
    (letI := C6.structure
     letI := TwoK3.structure
     BijPebbleWinsForever Language.graph (k := 2) ∅
       (fun _ : Fin 2 => (0 : Fin 6)) (fun _ : Fin 2 => ((0, 0) : Fin 2 × Fin 3))) := by
  let := C6.structure
  let := TwoK3.structure
  refine genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth.2
    ⟨fun S a b => PartialIsoOn Language.graph S a b, ⟨fun h => h, ?_⟩, partialIsoOn_empty _ _⟩
  intro S a b _ i
  let j : Fin 2 := 1 - i
  have hjne : j ≠ i := by fin_cases i <;> decide
  have hfin2 : ∀ x : Fin 2, x = i ∨ x = j := fun x => by fin_cases i <;> fin_cases x <;> decide
  by_cases hother : j ∈ S
  · obtain ⟨f, hfu, hfadj⟩ := c6_twoK3_bij_neighbor (a j) (b j)
    refine ⟨f, fun c => ⟨fun x _ y _ => ?_, fun {l} R g _ => ?_⟩⟩
    · rcases hfin2 x with rfl | rfl <;> rcases hfin2 y with rfl | rfl
      · simp
      · simp only [Function.update_self, Function.update_of_ne hjne]
        rw [← hfu]
        exact eq_comm.trans (f.injective.eq_iff.symm.trans eq_comm)
      · simp only [Function.update_self, Function.update_of_ne hjne]
        rw [← hfu]
        exact f.injective.eq_iff.symm
      · simp
    · match l, R with
      | 2, .adj =>
        change C6.Adj (Function.update a i c (g 0)) (Function.update a i c (g 1)) ↔
          TwoK3.Adj (Function.update b i (f c) (g 0)) (Function.update b i (f c) (g 1))
        rcases hfin2 (g 0) with h0 | h0 <;> rcases hfin2 (g 1) with h1 | h1 <;>
          simp only [h0, h1, Function.update_self, Function.update_of_ne hjne]
        · exact iff_of_false C6.irrefl TwoK3.irrefl
        · rw [C6.adj_comm, TwoK3.adj_comm]
          exact hfadj c
        · exact hfadj c
        · exact iff_of_false C6.irrefl TwoK3.irrefl
  · let e0 : Fin 6 ≃ Fin 2 × Fin 3 := Equiv.ofBijective c6BaseFun (by decide)
    refine ⟨e0, fun c => ?_⟩
    have hSsub : insert i S = {i} := by
      ext x
      rcases hfin2 x with rfl | rfl
      · simp
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hjne, false_or, iff_false]
        exact hother
    rw [hSsub]
    refine ⟨fun x hx y hy => ?_, fun {l} R g hg => ?_⟩
    · simp only [Set.mem_singleton_iff] at hx hy
      subst hx hy
      simp
    · match l, R with
      | 2, .adj =>
        have h0 : g 0 = i := by simpa using hg 0
        have h1 : g 1 = i := by simpa using hg 1
        change C6.Adj (Function.update a i c (g 0)) (Function.update a i c (g 1)) ↔
          TwoK3.Adj (Function.update b i (e0 c) (g 0)) (Function.update b i (e0 c) (g 1))
        rw [h0, h1]
        exact iff_of_false C6.irrefl TwoK3.irrefl

/-- `C₆` (on `Fin 6`) and `K₃ ⊔ K₃` (on `Fin 2 × Fin 3`) are non-isomorphic (`K₃ ⊔ K₃` has a
triangle while `C₆` is triangle-free), yet Duplicator wins the infinite `2`-pebble bijective game
from `∅`, ruling out degree-`1` Sherali–Adams refutations for `isoEqs` and degree-`2` refutations
for `isoQuadEqs` over both `ℤ` and `ℚ`. -/
example :
    IsEmpty (C6 ≃g TwoK3) ∧
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs _ ℤ) (isoEqs (R := ℤ) C6 TwoK3) 1 ∧
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs _ ℚ) (isoEqs (R := ℚ) C6 TwoK3) 1 ∧
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs _ ℤ) (isoQuadEqs (R := ℤ) C6 TwoK3) 2 := by
  have hnoiso : IsEmpty (C6 ≃g TwoK3) := ⟨fun e => by
    have h01 : TwoK3.Adj (0, 0) (0, 1) := by dsimp [TwoK3]; decide
    have h12 : TwoK3.Adj (0, 1) (0, 2) := by dsimp [TwoK3]; decide
    have h02 : TwoK3.Adj (0, 0) (0, 2) := by dsimp [TwoK3]; decide
    have hnotri : ∀ a b c : Fin 6, ¬ (C6.Adj a b ∧ C6.Adj b c ∧ C6.Adj a c) := by
      dsimp [C6]
      decide
    exact hnotri _ _ _
      ⟨e.symm.map_adj_iff.2 h01, e.symm.map_adj_iff.2 h12, e.symm.map_adj_iff.2 h02⟩⟩
  exact ⟨hnoiso,
    not_refutableInDegree_iso_of_bijPebbleWinsForever (R := ℤ) c6_twoK3_bijPebbleWinsForever,
    not_refutableInDegree_iso_of_bijPebbleWinsForever (R := ℚ) c6_twoK3_bijPebbleWinsForever,
    not_refutableInDegree_isoQuad_of_bijPebbleWinsForever (R := ℤ) c6_twoK3_bijPebbleWinsForever⟩

/-! ### 3. Cai–Fürer–Immerman Sherali–Adams lower bound instantiations -/

/-- Unconditional Sherali–Adams degree lower bound on `cfiEven 2` vs `cfiOdd 2` over `ℤ` and `ℚ`,
together with `exists_nonisomorphic_not_refutableInDegree_iso 3` and
`exists_nonisomorphic_linear_degree_not_refutableInDegree_iso`. -/
example :
    IsEmpty (cfiEven 2 ≃g cfiOdd 2) ∧
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs _ ℤ)
        (isoEqs (R := ℤ) (cfiEven 2) (cfiOdd 2)) 2 ∧
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs _ ℚ)
        (isoEqs (R := ℚ) (cfiEven 2) (cfiOdd 2)) 2 ∧
    (∃ (G H : SimpleGraph (Fin (14 * (2 * 3 + 3) ^ 2))),
      IsEmpty (G ≃g H) ∧
      ¬ RefutableInDegree (SOS.Psatz.boxIneqs _ ℤ) (isoEqs (R := ℤ) G H) 3) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ (N : ℕ) (G H : SimpleGraph (Fin N)),
      100 ≤ N ∧ IsEmpty (G ≃g H) ∧
      ¬ RefutableInDegree (SOS.Psatz.boxIneqs (Fin N × Fin N) ℤ)
          (isoEqs (R := ℤ) G H) ⌊c * (N : ℝ)⌋₊) := by
  obtain ⟨G, H, hne, _, hnr⟩ := exists_nonisomorphic_not_refutableInDegree_iso 3
  obtain ⟨c, hc, hlin⟩ := exists_nonisomorphic_linear_degree_not_refutableInDegree_iso
  obtain ⟨N, G', H', hN, hne', _, hnr'⟩ := hlin 100
  exact ⟨isEmpty_iso_cfiEven_cfiOdd 2,
    not_refutableInDegree_iso_cfiEven_cfiOdd (R := ℤ) 2,
    not_refutableInDegree_iso_cfiEven_cfiOdd (R := ℚ) 2,
    ⟨G, H, hne, hnr ℤ⟩,
    ⟨c, hc, N, G', H', hN, hne', hnr' ℤ⟩⟩

end CslibFrontierTests.GraphIsomorphism
