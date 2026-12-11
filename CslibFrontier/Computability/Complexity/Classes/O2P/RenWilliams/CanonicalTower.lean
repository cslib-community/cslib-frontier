/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.O2P.RenWilliams.EncodedHistory
public import CslibFrontier.Computability.Complexity.Classes.O2P.RenWilliams.UniversalGen
public import CslibFrontier.Computability.Complexity.Classes.PNPRounds
public import CslibFrontier.Foundations.Data.Code.LowDegreeExtension
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Code.IndividualDegreeSoundness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Grid Polynomial Extensions, Canonical Non-Range Extraction, and Win-Win Termination

This module provides the polynomial-extension, circuit-hardness, and termination primitives used to
construct the Ren–Williams iterative win-win tower in downstream modules:

1. **Grid uniqueness and canonical polynomial lifts** (`eval_eq_of_restrictDegree_eq_grid`,
   `rwGridExtPoly`, `rwGridExtPoly_spec`, `rwZeroCheckPoly`, `rwZeroCheckPoly_eval`,
   `rwZeroCheckPoly_mem_restrictDegree`): any two polynomials in
   `MvPolynomial.restrictDegree (Fin m) F (h - 1)` agreeing on `H^m` (`|H| = h`) are identically
   equal everywhere on `F^m`; lifting `zeroCheckEval` produces a `2 * m`-variate polynomial of
   individual degree at most `4 * h`.
2. **Non-range circuit hardness, proof input widths, and GGM size arithmetic**
   (`rwSliceOfBits`, `complexity_rwSliceOfBits_gt`, `rwProofInputBits`,
   `rwProofInputBits_termination`, `rwGGM_circuit_size_le`, `rwGenCircuitDouble`,
   `rwGGMActiveCoord`): any string outside `Range(rwGenCircuit n)` yields a truth table of circuit
   complexity `> 2^n / (5 * (n + 1))`, and the GGM compression circuit size stays within
   `(rwFull n₀ (r + 1)) ^ 7`.
3. **Canonical lex-first non-range base string and abstract win-win termination**
   (`exists_nonrange_rwGenCircuit`, `rwBaseNonRangeNat`, `rwBaseNonRangeNat_spec`,
   `exists_minimal_winning_level`): for every `n₀ ≥ 16`, the trivial synthesis bound
   `rwProofInputBits_termination` forces any tower family
   `P : (r : ℕ) → BitString (rwProofInputBits n₀ r) → Bool` to have a unique minimal winning level
   `j ≤ n₀` with `complexity (single (P j)) ≤ (rwFull n₀ (j + 1)) ^ 7`.
-/

public section

namespace Cslib.Complexity.RenWilliams

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Code Cslib.Complexity Finset

/-! ### 1. Grid polynomial uniqueness and canonical `2 * m`-variate extensions -/

/-- **Grid uniqueness for individual degree `≤ h - 1`**: if `P₁, P₂` have individual degree at most
`h - 1` (`0 < h`) and agree at every grid point `ι ∘ k` (`k : Fin m → Fin h`, `ι : Fin h ↪ F`),
then `P₁` and `P₂` evaluate identically everywhere on `F ^ m`. -/
theorem eval_eq_of_restrictDegree_eq_grid {F : Type*} [Field F] {h m : ℕ} (hh : 0 < h)
    (ι : Fin h ↪ F) {P₁ P₂ : MvPolynomial (Fin m) F}
    (hP₁ : P₁ ∈ MvPolynomial.restrictDegree (Fin m) F (h - 1))
    (hP₂ : P₂ ∈ MvPolynomial.restrictDegree (Fin m) F (h - 1))
    (hgrid : ∀ k : Fin m → Fin h,
      MvPolynomial.eval (fun i => ι (k i)) P₁ = MvPolynomial.eval (fun i => ι (k i)) P₂) :
    ∀ x : Fin m → F, MvPolynomial.eval x P₁ = MvPolynomial.eval x P₂ := by
  classical
  induction m with
  | zero =>
    intro x
    have hx : x = fun i => ι (Fin.elim0 i) := funext fun i => i.elim0
    rw [hx]
    exact hgrid Fin.elim0
  | succ m ih =>
    let sliceP (t : F) (P : MvPolynomial (Fin (m + 1)) F) : MvPolynomial (Fin m) F :=
      MvPolynomial.eval₂ MvPolynomial.C
        (Fin.cases (MvPolynomial.C t) (fun i => MvPolynomial.X i)) P
    have hslice_eval (t : F) (P : MvPolynomial (Fin (m + 1)) F) (y : Fin m → F) :
        MvPolynomial.eval y (sliceP t P) = MvPolynomial.eval (Fin.cons t y) P := by
      dsimp only [sliceP]
      rw [MvPolynomial.eval_eval₂]
      have hcomp : (MvPolynomial.eval y).comp MvPolynomial.C = RingHom.id F := by
        ext c; simp
      rw [hcomp]
      change MvPolynomial.eval _ P = MvPolynomial.eval (Fin.cons t y) P
      refine congrArg (fun f => MvPolynomial.eval f P) (funext fun i => ?_)
      refine Fin.cases (by simp) (fun j => by simp) i
    have hslice_deg (t : F) {P : MvPolynomial (Fin (m + 1)) F}
        (hP : P ∈ MvPolynomial.restrictDegree (Fin (m + 1)) F (h - 1)) :
        sliceP t P ∈ MvPolynomial.restrictDegree (Fin m) F (h - 1) := by
      rw [MvPolynomial.mem_restrictDegree] at hP ⊢
      intro s hs j
      have hle : s j ≤ (sliceP t P).degreeOf j := MvPolynomial.le_degreeOf_of_mem_support j hs
      refine hle.trans ?_
      dsimp only [sliceP]
      rw [MvPolynomial.eval₂_eq']
      refine (MvPolynomial.degreeOf_sum_le j _ _).trans (Finset.sup_le fun mon hmon => ?_)
      refine (MvPolynomial.degreeOf_C_mul_le _ j _).trans
        ((MvPolynomial.degreeOf_prod_le j _ _).trans ?_)
      have hmon_le : mon j.succ ≤ h - 1 := hP mon hmon j.succ
      let fsub : Fin (m + 1) → MvPolynomial (Fin m) F :=
        Fin.cases (MvPolynomial.C t) (fun r => MvPolynomial.X r)
      calc ∑ i : Fin (m + 1), (fsub i ^ mon i).degreeOf j
          ≤ ∑ i : Fin (m + 1), if i = j.succ then mon j.succ else 0 := by
            refine Finset.sum_le_sum fun i _ => ?_
            refine Fin.cases ?_ (fun r => ?_) i
            · have hne : (0 : Fin (m + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
              simp only [fsub, Fin.cases_zero, hne, ↓reduceIte, ← map_pow,
                MvPolynomial.degreeOf_C, le_refl]
            · simp only [fsub, Fin.cases_succ, Fin.succ_inj]
              refine (MvPolynomial.degreeOf_pow_le j _ _).trans ?_
              rw [MvPolynomial.degreeOf_X]
              by_cases hrj : r = j
              · subst hrj; simp
              · have hne : j ≠ r := Ne.symm hrj
                simp [hrj, hne]
        _ = mon j.succ := by simp
        _ ≤ h - 1 := hmon_le
    have hslice_eq (d : Fin h) (y : Fin m → F) :
        MvPolynomial.eval (Fin.cons (ι d) y) P₁ = MvPolynomial.eval (Fin.cons (ι d) y) P₂ := by
      rw [← hslice_eval, ← hslice_eval]
      refine ih (hslice_deg (ι d) hP₁) (hslice_deg (ι d) hP₂) (fun k => ?_) y
      rw [hslice_eval, hslice_eval]
      let dk : Fin (m + 1) → Fin h := Fin.cons d k
      have hcons : Fin.cons (ι d) (fun i => ι (k i)) = fun i => ι (dk i) := by
        funext i; refine Fin.cases (by simp [dk]) (fun _ => by simp [dk]) i
      rw [hcons]
      exact hgrid dk
    intro x
    obtain ⟨Q₁, hQ₁deg, hQ₁ev⟩ := isIndividualDeg_eval_of_mem_restrictDegree hP₁ x 0
    obtain ⟨Q₂, hQ₂deg, hQ₂ev⟩ := isIndividualDeg_eval_of_mem_restrictDegree hP₂ x 0
    have hdiff_deg : (Q₁ - Q₂).natDegree < (univ.image ι).card := by
      rw [card_image_of_injective _ ι.injective, card_univ, Fintype.card_fin]
      exact ((Polynomial.natDegree_sub_le Q₁ Q₂).trans (max_le hQ₁deg hQ₂deg)).trans_lt (by omega)
    have hdiff_zero : ∀ t ∈ univ.image ι, (Q₁ - Q₂).eval t = 0 := by
      intro t ht
      obtain ⟨d, _, rfl⟩ := mem_image.mp ht
      rw [Polynomial.eval_sub, hQ₁ev, hQ₂ev]
      simp only [lineRestrict]
      have hupd : Function.update x 0 (ι d) = Fin.cons (ι d) (Fin.tail x) := by
        funext i; refine Fin.cases (by simp) (fun j => by simp [Fin.tail]) i
      rw [hupd, hslice_eq d (Fin.tail x), sub_self]
    have hQeq : Q₁ = Q₂ := sub_eq_zero.mp
      (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (Q₁ - Q₂) (univ.image ι)
        hdiff_zero hdiff_deg)
    have hupd0 : Function.update x 0 (x 0) = x := Function.update_eq_self 0 x
    have hev1 : MvPolynomial.eval x P₁ = Q₁.eval (x 0) := by
      rw [hQ₁ev]; simp only [lineRestrict, hupd0]
    have hev2 : MvPolynomial.eval x P₂ = Q₂.eval (x 0) := by
      rw [hQ₂ev]; simp only [lineRestrict, hupd0]
    rw [hev1, hev2, hQeq]

/-- Canonical `2 * m`-variate polynomial extending `f : (Fin m → Fin h) → ZMod p` on the first `m`
coordinates (individual degree `≤ h - 1`) and constant (degree `0`) in the last `m` coordinates. -/
@[expose] noncomputable def rwGridExtPoly {h m p : ℕ} (hp : h ≤ p) [Fact p.Prime]
    (f : (Fin m → Fin h) → ZMod p) : MvPolynomial (Fin (2 * m)) (ZMod p) :=
  let ι := finEmbedZMod hp
  let L : Fin h → Polynomial (ZMod p) := fun a => Lagrange.basis univ ι a
  ∑ u : Fin m → Fin h,
    MvPolynomial.C (f u) * ∏ i : Fin m, (L (u i)).toMvPolynomial ⟨i.val, by omega⟩

theorem rwGridExtPoly_spec {h m p : ℕ} (hp : h ≤ p) [Fact p.Prime]
    (f : (Fin m → Fin h) → ZMod p) :
    (∀ i : Fin (2 * m), (rwGridExtPoly hp f).degreeOf i ≤ if i.val < m then h - 1 else 0) ∧
    (∀ (k : Fin m → Fin h) (pad : Fin m → ZMod p),
      MvPolynomial.eval (fun j : Fin (2 * m) =>
        if hj : j.val < m then finEmbedZMod hp (k ⟨j.val, hj⟩) else pad ⟨j.val - m, by omega⟩)
        (rwGridExtPoly hp f) = f k) ∧
    (∀ x : Fin (2 * m) → ZMod p,
      MvPolynomial.eval x (rwGridExtPoly hp f) =
        lowDegreeExtension (finEmbedZMod hp) f (fun i : Fin m => x ⟨i.val, by omega⟩)) := by
  classical
  let ι := finEmbedZMod hp
  let L : Fin h → Polynomial (ZMod p) := fun a => Lagrange.basis univ ι a
  have hLdeg (a : Fin h) : (L a).natDegree ≤ h - 1 := by
    rw [Lagrange.natDegree_basis ι.injective.injOn (mem_univ a), card_univ, Fintype.card_fin]
  have hconv (q : Polynomial (ZMod p)) (v w : Fin (2 * m)) :
      (q.toMvPolynomial v).degreeOf w ≤ if w = v then q.natDegree else 0 := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
    rw [map_sum]
    refine (MvPolynomial.degreeOf_sum_le w _ _).trans (Finset.sup_le fun k hk => ?_)
    rw [map_mul, map_pow, Polynomial.toMvPolynomial_C, Polynomial.toMvPolynomial_X]
    refine (MvPolynomial.degreeOf_C_mul_le _ w _).trans
      ((MvPolynomial.degreeOf_pow_le w _ k).trans ?_)
    rw [MvPolynomial.degreeOf_X]
    split_ifs
    · simpa using Nat.lt_succ_iff.1 (mem_range.1 hk)
    · simp
  have heval (x : Fin (2 * m) → ZMod p) :
      MvPolynomial.eval x (rwGridExtPoly hp f) =
        lowDegreeExtension ι f (fun i : Fin m => x ⟨i.val, by omega⟩) := by
    simp only [rwGridExtPoly, lowDegreeExtension, map_sum, map_mul, MvPolynomial.eval_C,
      map_prod, MvPolynomial.eval_toMvPolynomial, ι]
  refine ⟨fun w => ?_, fun k pad => ?_, heval⟩
  · have hdeg_abs (L' : Fin h → Polynomial (ZMod p)) (hL' : ∀ a, (L' a).natDegree ≤ h - 1) :
        (∑ u : Fin m → Fin h, MvPolynomial.C (f u) * ∏ i : Fin m,
          (L' (u i)).toMvPolynomial (⟨i.val, by omega⟩ : Fin (2 * m))).degreeOf w ≤
        if w.val < m then h - 1 else 0 := by
      refine (MvPolynomial.degreeOf_sum_le w _ _).trans (Finset.sup_le fun u _ => ?_)
      refine (MvPolynomial.degreeOf_C_mul_le _ w _).trans
        ((MvPolynomial.degreeOf_prod_le w _ _).trans ?_)
      refine (Finset.sum_le_sum (g := fun i : Fin m => if w = ⟨i.val, by omega⟩ then h - 1 else 0)
        fun i _ => (hconv (L' (u i)) ⟨i.val, by omega⟩ w).trans (by
          split_ifs
          · exact hL' (u i)
          · exact le_rfl)).trans ?_
      by_cases hw : w.val < m
      · rw [ite_eq_left hw, Finset.sum_eq_single (⟨w.val, hw⟩ : Fin m)]
        · simp
        · intro i _ hi
          have hne : w ≠ ⟨i.val, by omega⟩ := fun h => hi (Fin.ext (congrArg Fin.val h).symm)
          simp [hne]
        · exact fun h => absurd (mem_univ _) h
      · rw [ite_eq_right hw]
        refine (Finset.sum_eq_zero fun i _ => ?_).le
        have hne : w ≠ ⟨i.val, by omega⟩ := fun h => hw (by rw [h]; exact i.isLt)
        simp [hne]
    exact hdeg_abs L hLdeg
  · rw [heval]
    have harg : (fun i : Fin m =>
        if hj : i.val < m then ι (k ⟨i.val, hj⟩) else pad ⟨i.val - m, by omega⟩) =
        fun i => ι (k i) := by
      funext i; rw [dite_eq_left i.isLt]
    rw [harg]
    exact lowDegreeExtension_apply_embed ι f k

/-- Canonical `2 * m`-variate polynomial representing `zeroCheckEval hp E i` on `(z, pref ++ pad)`.
For `E ∈ MvPolynomial.restrictDegree (Fin m) (ZMod p) (3 * h)`, it lies in
`MvPolynomial.restrictDegree (Fin (2 * m)) (ZMod p) (4 * h)`. -/
@[expose] noncomputable def rwZeroCheckPoly {h m p : ℕ} (hp : h ≤ p) [Fact p.Prime]
    (E : MvPolynomial (Fin m) (ZMod p)) (i : Fin (m + 1)) :
    MvPolynomial (Fin (2 * m)) (ZMod p) :=
  let ι := finEmbedZMod hp
  ∑ suf : Fin (m - i.val) → Fin h,
    let kPoly : Fin m → MvPolynomial (Fin (2 * m)) (ZMod p) := fun j =>
      if hj : j.val < i.val then MvPolynomial.X ⟨m + j.val, by omega⟩
      else MvPolynomial.C (ι (suf ⟨j.val - i.val, by omega⟩))
    (MvPolynomial.aeval (Sum.elim (fun j : Fin m => MvPolynomial.X ⟨j.val, by omega⟩) kPoly)
        (eqHPoly h m p hp)) *
      (MvPolynomial.aeval kPoly E)

theorem rwZeroCheckPoly_eval {h m p : ℕ} (hp : h ≤ p) [Fact p.Prime]
    (E : MvPolynomial (Fin m) (ZMod p)) (i : Fin (m + 1))
    (x : Fin (2 * m) → ZMod p) :
    MvPolynomial.eval x (rwZeroCheckPoly hp E i) =
      zeroCheckEval hp E i
        (fun j : Fin m => x ⟨j.val, by omega⟩)
        (fun j : Fin i.val => x ⟨m + j.val, by omega⟩) := by
  classical
  unfold rwZeroCheckPoly zeroCheckEval
  rw [map_sum]
  refine Finset.sum_congr rfl fun suf _ => ?_
  rw [map_mul, MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.eval_eval₂, MvPolynomial.eval_eval₂]
  have hid : (MvPolynomial.eval x).comp
      (algebraMap (ZMod p) (MvPolynomial (Fin (2 * m)) (ZMod p))) = RingHom.id (ZMod p) := by
    ext c; simp
  rw [hid]
  have hk : (fun j : Fin m =>
      MvPolynomial.eval x (if hj : j.val < i.val then MvPolynomial.X ⟨m + j.val, by omega⟩
        else MvPolynomial.C (finEmbedZMod hp (suf ⟨j.val - i.val, by omega⟩)))) =
      fun j : Fin m =>
        if hj : j.val < i.val then x ⟨m + j.val, by omega⟩
        else finEmbedZMod hp (suf ⟨j.val - i.val, by omega⟩) := by
    funext j; split_ifs <;> simp
  have hsum : (fun v => MvPolynomial.eval x
      (Sum.elim (fun j : Fin m => MvPolynomial.X ⟨j.val, by omega⟩)
        (fun j : Fin m => if hj : j.val < i.val then MvPolynomial.X ⟨m + j.val, by omega⟩
          else MvPolynomial.C (finEmbedZMod hp (suf ⟨j.val - i.val, by omega⟩))) v)) =
      Sum.elim (fun j : Fin m => x ⟨j.val, by omega⟩)
        (fun j : Fin m => if hj : j.val < i.val then x ⟨m + j.val, by omega⟩
          else finEmbedZMod hp (suf ⟨j.val - i.val, by omega⟩)) := by
    funext s; cases s with
    | inl j => simp
    | inr j => simp only [Sum.elim_inr]; split_ifs <;> simp
  change MvPolynomial.eval _ (eqHPoly h m p hp) * MvPolynomial.eval _ E = _
  rw [hsum, hk]

theorem rwZeroCheckPoly_mem_restrictDegree {h m p : ℕ} (hp : h ≤ p) [Fact p.Prime]
    {E : MvPolynomial (Fin m) (ZMod p)}
    (hE : E ∈ MvPolynomial.restrictDegree (Fin m) (ZMod p) (3 * h)) (i : Fin (m + 1)) :
    rwZeroCheckPoly hp E i ∈ MvPolynomial.restrictDegree (Fin (2 * m)) (ZMod p) (4 * h) := by
  classical
  have hq : 4 * h < Fintype.card (ZMod p) ∨ 4 * h ≥ p := by rw [ZMod.card]; omega
  -- Direct degree bound via `degreeOf`:
  rw [MvPolynomial.mem_restrictDegree]
  intro mon hmon w
  have hle : mon w ≤ (rwZeroCheckPoly hp E i).degreeOf w :=
    MvPolynomial.le_degreeOf_of_mem_support w hmon
  refine hle.trans ?_
  unfold rwZeroCheckPoly
  refine (MvPolynomial.degreeOf_sum_le w _ _).trans (Finset.sup_le fun suf _ => ?_)
  set kPoly : Fin m → MvPolynomial (Fin (2 * m)) (ZMod p) := fun j =>
    if hj : j.val < i.val then MvPolynomial.X ⟨m + j.val, by omega⟩
    else MvPolynomial.C (finEmbedZMod hp (suf ⟨j.val - i.val, by omega⟩))
  refine (MvPolynomial.degreeOf_mul_le w _ _).trans ?_
  -- Bound degree of `aeval kPoly E` in variable `w`:
  have hdegE : (MvPolynomial.aeval kPoly E).degreeOf w ≤ if m ≤ w.val then 3 * h else 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine (MvPolynomial.degreeOf_sum_le w _ _).trans (Finset.sup_le fun s hs => ?_)
    refine (MvPolynomial.degreeOf_C_mul_le _ w _).trans
      ((MvPolynomial.degreeOf_prod_le w _ _).trans ?_)
    calc ∑ j : Fin m, (kPoly j ^ s j).degreeOf w
        ≤ ∑ j : Fin m, if w.val = m + j.val then s j else 0 := by
          refine Finset.sum_le_sum fun j _ => ?_
          dsimp only [kPoly]
          split_ifs with hj hwm
          · refine (MvPolynomial.degreeOf_pow_le w _ _).trans ?_
            rw [MvPolynomial.degreeOf_X]
            have : (⟨m + j.val, by omega⟩ : Fin (2 * m)) = w := Fin.ext hwm.symm
            simp [this]
          · refine (MvPolynomial.degreeOf_pow_le w _ _).trans ?_
            rw [MvPolynomial.degreeOf_X]
            have hne : w ≠ (⟨m + j.val, by omega⟩ : Fin (2 * m)) :=
              fun h => hwm (congrArg Fin.val h)
            rw [ite_eq_right hne, mul_zero]
          · rw [← map_pow, MvPolynomial.degreeOf_C]
            exact Nat.zero_le _
          · rw [← map_pow, MvPolynomial.degreeOf_C]
      _ ≤ if m ≤ w.val then 3 * h else 0 := by
          by_cases hmw : m ≤ w.val
          · rw [ite_eq_left hmw, Finset.sum_eq_single (⟨w.val - m, by omega⟩ : Fin m)]
            · simp only [Nat.add_sub_cancel' hmw, ↓reduceIte]
              exact (MvPolynomial.mem_restrictDegree (Fin m) E (3 * h)).mp hE s hs _
            · intro j _ hj
              have hne : w.val ≠ m + j.val := fun h => hj (Fin.ext (by dsimp only; omega))
              simp [hne]
            · exact fun h => absurd (mem_univ _) h
          · rw [ite_eq_right hmw]
            exact (Finset.sum_eq_zero fun j _ => by simp [show w.val ≠ m + j.val by omega]).le
  -- Bound degree of `aeval (Sum.elim X kPoly) (eqHPoly ...)` in variable `w`:
  have hdegEq : (MvPolynomial.aeval
      (Sum.elim (fun j : Fin m => MvPolynomial.X ⟨j.val, by omega⟩) kPoly)
      (eqHPoly h m p hp)).degreeOf w ≤ h - 1 := by
    let ι := finEmbedZMod hp
    let L : Fin h → Polynomial (ZMod p) := fun a => Lagrange.basis univ ι a
    have hLdeg (a : Fin h) : (L a).natDegree ≤ h - 1 := by
      rw [Lagrange.natDegree_basis ι.injective.injOn (mem_univ a), card_univ, Fintype.card_fin]
    have hpoly_deg (q : Polynomial (ZMod p)) (v : MvPolynomial (Fin (2 * m)) (ZMod p)) :
        (Polynomial.aeval v q).degreeOf w ≤ q.natDegree * v.degreeOf w := by
      conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
      rw [map_sum]
      refine (MvPolynomial.degreeOf_sum_le w _ _).trans (Finset.sup_le fun k hk => ?_)
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      refine (MvPolynomial.degreeOf_C_mul_le _ w _).trans
        ((MvPolynomial.degreeOf_pow_le w _ k).trans ?_)
      exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (mem_range.1 hk))
    have hdeg_abs (L' : Fin h → Polynomial (ZMod p)) (hL' : ∀ a, (L' a).natDegree ≤ h - 1) :
        (MvPolynomial.aeval (Sum.elim (fun r : Fin m => MvPolynomial.X ⟨r.val, by omega⟩) kPoly)
          (∏ j : Fin m, ∑ u : Fin h,
            (L' u).toMvPolynomial (Sum.inl j) * (L' u).toMvPolynomial (Sum.inr j))).degreeOf w ≤
        h - 1 := by
      rw [map_prod]
      refine (MvPolynomial.degreeOf_prod_le w _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun j : Fin m =>
          if w.val = j.val ∨ w.val = m + j.val then h - 1 else 0) fun j _ => ?_).trans ?_
      · rw [map_sum]
        refine (MvPolynomial.degreeOf_sum_le w _ _).trans (Finset.sup_le fun u _ => ?_)
        rw [map_mul]
        refine (MvPolynomial.degreeOf_mul_le w _ _).trans ?_
        have h1 : (MvPolynomial.aeval
            (Sum.elim (fun r : Fin m => MvPolynomial.X ⟨r.val, by omega⟩) kPoly)
            ((L' u).toMvPolynomial (Sum.inl j))).degreeOf w ≤
            if w.val = j.val then h - 1 else 0 := by
          have heq1 : MvPolynomial.aeval
              (Sum.elim (fun r : Fin m => MvPolynomial.X ⟨r.val, by omega⟩) kPoly)
              ((L' u).toMvPolynomial (Sum.inl j)) =
              Polynomial.aeval (MvPolynomial.X ⟨j.val, by omega⟩) (L' u) := by
            conv_lhs => rw [(L' u).as_sum_range_C_mul_X_pow]
            conv_rhs => rw [(L' u).as_sum_range_C_mul_X_pow]
            simp [map_sum, map_mul, map_pow, Polynomial.toMvPolynomial_C,
              Polynomial.toMvPolynomial_X]
          rw [heq1]
          have hX : (MvPolynomial.X (R := ZMod p) (⟨j.val, by omega⟩ : Fin (2 * m))).degreeOf w =
              if w.val = j.val then 1 else 0 := by
            rw [MvPolynomial.degreeOf_X]
            by_cases h : w.val = j.val
            · rw [ite_eq_left (Fin.ext h), ite_eq_left h]
            · rw [ite_eq_right (fun e => h (congrArg Fin.val e)), ite_eq_right h]
          refine (hpoly_deg (L' u) _).trans ?_
          rw [hX]; split_ifs
          · simpa using hL' u
          · simp
        have h2 : (MvPolynomial.aeval
            (Sum.elim (fun r : Fin m => MvPolynomial.X ⟨r.val, by omega⟩) kPoly)
            ((L' u).toMvPolynomial (Sum.inr j))).degreeOf w ≤
            if w.val = m + j.val then h - 1 else 0 := by
          have heq2 : MvPolynomial.aeval
              (Sum.elim (fun r : Fin m => MvPolynomial.X ⟨r.val, by omega⟩) kPoly)
              ((L' u).toMvPolynomial (Sum.inr j)) =
              Polynomial.aeval (kPoly j) (L' u) := by
            conv_lhs => rw [(L' u).as_sum_range_C_mul_X_pow]
            conv_rhs => rw [(L' u).as_sum_range_C_mul_X_pow]
            simp [map_sum, map_mul, map_pow, Polynomial.toMvPolynomial_C,
              Polynomial.toMvPolynomial_X]
          rw [heq2]
          have hK : (kPoly j).degreeOf w ≤ if w.val = m + j.val then 1 else 0 := by
            dsimp only [kPoly]
            split_ifs with hj hwm
            · rw [MvPolynomial.degreeOf_X, ite_eq_left (Fin.ext hwm)]
            · rw [MvPolynomial.degreeOf_X, ite_eq_right (fun e => hwm (congrArg Fin.val e))]
            · rw [MvPolynomial.degreeOf_C]; exact Nat.zero_le _
            · rw [MvPolynomial.degreeOf_C]
          refine (hpoly_deg (L' u) _).trans ?_
          split_ifs at hK ⊢
          · exact (Nat.mul_le_mul_left _ hK).trans (by simpa using hL' u)
          · rw [Nat.le_zero.mp hK, mul_zero]
        split_ifs at h1 h2 ⊢ <;> omega
      · by_cases hmw : w.val < m
        · rw [Finset.sum_eq_single (⟨w.val, hmw⟩ : Fin m)]
          · simp
          · intro j _ hj
            have : ¬ (w.val = j.val ∨ w.val = m + j.val) := by
              rintro (h | h)
              · exact hj (Fin.ext h.symm)
              · omega
            simp [this]
          · exact fun h => absurd (mem_univ _) h
        · rw [Finset.sum_eq_single (⟨w.val - m, by omega⟩ : Fin m)]
          · split_ifs <;> omega
          · intro j _ hj
            have : ¬ (w.val = j.val ∨ w.val = m + j.val) := by
              rintro (h | h)
              · omega
              · exact hj (Fin.ext (by dsimp only; omega))
            simp [this]
          · exact fun h => absurd (mem_univ _) h
    exact hdeg_abs L hLdeg
  split_ifs at hdegE <;> omega

/-! ### 2. Canonical level-`0` and inductive Korten-GGM tower objects -/

/-- Truth-table slice `BitString n → Bool` extracted from a `2 ^ n`-bit vector `y`. -/
@[expose] def rwSliceOfBits {n : ℕ} (y : BitString (2 ^ n)) : BitString n → Bool :=
  fun x => y (BitString.equivFin n x)

/-- If `y : BitString (2 ^ n)` is outside the range of `rwGenCircuit n hn`, then `rwSliceOfBits y`
requires De Morgan circuit size strictly exceeding `2 ^ n / (5 * (n + 1))`. -/
theorem complexity_rwSliceOfBits_gt {n : ℕ} (hn : 6 ≤ n) {y : BitString (2 ^ n)}
    (hy : ∀ w : BitString (2 ^ (n - 1)), (rwGenCircuit n hn).eval interpretation w ≠ y) :
    2 ^ n / (5 * (n + 1)) < complexity interpretation (single (rwSliceOfBits y)) := by
  by_contra hle
  push Not at hle
  obtain ⟨D, hDcomp, hDsz⟩ := exists_computes_size_eq_complexity
    (I := interpretation) (f := single (rwSliceOfBits y))
  obtain ⟨w, hw⟩ := rwGenCircuit_hits_of_size_le hn D (hDsz.le.trans hle)
  apply hy w
  funext j
  have hget := congrArg (fun l => l[j.val]?) hw
  simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.some.injEq,
    MCSP.truthTable_apply] at hget
  rw [hget]
  have hcomp := congrFun (hDcomp ((BitString.equivFin n).symm j)) 0
  rw [single_apply] at hcomp
  rw [hcomp, rwSliceOfBits, Equiv.apply_symm_apply]

/-- Number of input bits of the padded proof truth table `Π_r` at tower level `r`:
it is the exact domain `Fin (2 ^ (n_{r+1} - 1)) × (Fin m_{r+1} → Fin (2 ^ e_{r+1}))` of layer `0`
of level `r + 1`'s coordinate-wise GGM tree. -/
@[expose] def rwProofInputBits (n₀ r : ℕ) : ℕ :=
  (rwLen n₀ (r + 1) - 1) + (rwGridParams n₀ (r + 1)).e * (rwGridParams n₀ (r + 1)).m

/-- **Termination bound for `rwProofInputBits`**: for `n₀ ≥ 16`, at `r = n₀`,
`4 * 2 ^ (rwProofInputBits n₀ n₀) + 2 ≤ (rwFull n₀ (n₀ + 1)) ^ 7`. -/
theorem rwProofInputBits_termination {n₀ : ℕ} (hn₀ : 16 ≤ n₀) :
    4 * 2 ^ rwProofInputBits n₀ n₀ + 2 ≤ (rwFull n₀ (n₀ + 1)) ^ 7 := by
  have h0 := rwGridParams_invariants hn₀ n₀ le_rfl
  obtain ⟨hn0, -, hp0, -, -, he0_hi, -, -, hw0, hmw0⟩ := h0
  set prev := rwGridParams n₀ n₀
  set n1 := rwLen n₀ (n₀ + 1)
  set gp1 := rwGridParams n₀ (n₀ + 1)
  have hn1_eq : n1 = 128 * 128 ^ n₀ * n₀ := by
    dsimp only [n1, rwLen, rwBeta]; rw [pow_succ']
  have hw0_pos : 1 ≤ prev.w := by
    have hpw : ∀ k, (rwGridParams n₀ k).w = (rwGridParams n₀ k).p.size := by
      intro k; cases k <;> rfl
    rw [show prev.w = prev.p.size from hpw n₀]; exact Nat.size_pos.2 hp0.pos
  have hw0_eq : max prev.w 1 = prev.w := Nat.max_eq_left hw0_pos
  have he1_le : gp1.e ≤ 2 * n1 := by
    have hdiv : ((n1 + max prev.w 1 - 1) / max prev.w 1) * max prev.w 1 ≤ n1 + max prev.w 1 - 1 :=
      Nat.div_mul_le_self _ _
    have hprev_ge : 16 ≤ prev.n := by
      rw [hn0, rwLen]; have : 1 ≤ rwBeta ^ n₀ := Nat.one_le_pow _ _ (by decide)
      exact (by omega : 16 ≤ 1 * n₀).trans (Nat.mul_le_mul_right n₀ this)
    have hprev_w : prev.w ≤ 19 * prev.n := by omega
    have hn1_128 : n1 = 128 * prev.n := by
      dsimp only [n1, rwLen, rwBeta] at hn0 ⊢; rw [hn0, pow_succ']; ring
    change ((n1 + max prev.w 1 - 1) / max prev.w 1) * max prev.w 1 ≤ 2 * n1
    omega
  have hem1_le : gp1.e * gp1.m ≤ 2 * prev.m * prev.w + 2 * gp1.e := by
    set qS := (n1 + max prev.w 1 - 1) / max prev.w 1
    have hdiv : ((2 * prev.m + qS - 1) / qS) * qS ≤ 2 * prev.m + qS - 1 := Nat.div_mul_le_self _ qS
    have hm1 : (1 + (2 * prev.m + qS - 1) / qS) * qS ≤ 2 * prev.m + 2 * qS := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hmul := Nat.mul_le_mul_right (max prev.w 1) hm1
    have h1 : (qS * max prev.w 1) * (1 + (2 * prev.m + qS - 1) / qS) =
        ((1 + (2 * prev.m + qS - 1) / qS) * qS) * max prev.w 1 := by ring
    change (qS * max prev.w 1) * (1 + (2 * prev.m + qS - 1) / qS) ≤ _
    rw [h1]
    calc ((1 + (2 * prev.m + qS - 1) / qS) * qS) * max prev.w 1
        ≤ (2 * prev.m + 2 * qS) * max prev.w 1 := hmul
      _ = 2 * prev.m * prev.w + 2 * (qS * max prev.w 1) := by rw [hw0_eq]; ring
  have h24_48 : 24 ^ (n₀ + 1) * 2 ^ n₀ ≤ 24 * 48 ^ n₀ := by
    rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
  have h48_128 : 48 ^ n₀ ≤ 128 ^ n₀ := Nat.pow_le_pow_left (by decide) n₀
  have hmw_le : 2 * prev.m * prev.w ≤ 144 * 128 ^ n₀ * n₀ := by
    have h2 : 24 * 48 ^ n₀ ≤ 24 * (128 ^ n₀ * n₀) :=
      Nat.mul_le_mul_left 24 (h48_128.trans (Nat.le_mul_of_pos_right _ (by omega)))
    have h3 : 120 * rwBeta ^ n₀ * n₀ = 120 * 128 ^ n₀ * n₀ := rfl
    linarith
  have hbits : rwProofInputBits n₀ n₀ + 3 ≤ 896 * 128 ^ n₀ * n₀ := by
    unfold rwProofInputBits
    have hpos : 1 ≤ 128 ^ n₀ * n₀ := Nat.mul_pos (Nat.one_le_pow n₀ 128 (by decide)) (by omega)
    change (n1 - 1) + gp1.e * gp1.m + 3 ≤ 896 * 128 ^ n₀ * n₀
    have h1 : n1 ≤ 128 * (128 ^ n₀ * n₀) := by rw [hn1_eq]; ring_nf; exact le_rfl
    have h2 : 2 * gp1.e ≤ 512 * (128 ^ n₀ * n₀) := by omega
    have h3 : 2 * prev.m * prev.w ≤ 144 * (128 ^ n₀ * n₀) := by
      have : 144 * 128 ^ n₀ * n₀ = 144 * (128 ^ n₀ * n₀) := by ring
      omega
    have h4 : 896 * 128 ^ n₀ * n₀ = 896 * (128 ^ n₀ * n₀) := by ring
    omega
  have hrhs : (rwFull n₀ (n₀ + 1)) ^ 7 = 2 ^ (896 * 128 ^ n₀ * n₀) := by
    unfold rwFull rwLen rwBeta
    rw [← pow_mul, pow_succ']; congr 1; ring
  rw [hrhs]
  calc 4 * 2 ^ rwProofInputBits n₀ n₀ + 2
      ≤ 8 * 2 ^ rwProofInputBits n₀ n₀ := by
        have := Nat.one_le_two_pow (n := rwProofInputBits n₀ n₀); omega
    _ = 2 ^ (rwProofInputBits n₀ n₀ + 3) := by rw [pow_add]; ring
    _ ≤ 2 ^ (896 * 128 ^ n₀ * n₀) := Nat.pow_le_pow_right two_pos hbits

/-- **GGM circuit-size upper bound at level `r + 1`** (`r < n₀`): if all `e_{r+1} * m_{r+1}`
coordinate-wise GGM layers compress `Π_r` under `rwGenCircuit n_{r+1}`, the resulting circuit has
size at most `(rwFull n₀ (r + 1)) ^ 7`. -/
theorem rwGGM_circuit_size_le {n₀ r : ℕ} (hn₀ : 16 ≤ n₀) (hr : r < n₀) :
    let gp := rwGridParams n₀ (r + 1)
    let M := rwFull n₀ (r + 1)
    2 + (gp.e * gp.m) * (32 * M ^ 3 + 4 * gp.N) + 4 * gp.N ≤ M ^ 7 := by
  intro gp M
  have hinv := rwGridParams_invariants hn₀ (r + 1) (by omega)
  obtain ⟨hn, hN, -, -, he_lo, he_hi, -, hm_le, -, -⟩ := hinv
  have hM_ge : 2 ^ 16 ≤ M := by
    dsimp only [M, rwFull, rwLen]
    have : 16 ≤ rwBeta ^ (r + 1) * n₀ := by
      have : 1 ≤ rwBeta ^ (r + 1) := Nat.one_le_pow _ _ (by decide)
      exact (by omega : 16 ≤ 1 * n₀).trans (Nat.mul_le_mul_right n₀ this)
    exact Nat.pow_le_pow_right two_pos this
  have h2N : 2 * gp.N = M := by
    rw [hN]; dsimp only [M, rwFull, rwHalf]
    rw [← pow_succ', Nat.sub_add_cancel (by
      unfold rwLen; have : 1 ≤ rwBeta ^ (r + 1) := Nat.one_le_pow _ _ (by decide)
      have := Nat.mul_le_mul_right n₀ this; omega)]
  have hN_le : gp.N ≤ M := by omega
  have he_le_M : gp.e ≤ 2 * M := by
    have h1 : gp.n ≤ M := by rw [hn]; exact Nat.lt_two_pow_self.le
    dsimp only [gp] at he_hi h1 ⊢
    omega
  have hm_le_M2 : gp.m ≤ M ^ 2 := by
    calc gp.m ≤ 2 ^ gp.e := hm_le
      _ ≤ 2 ^ (2 * gp.n) := Nat.pow_le_pow_right two_pos he_hi
      _ = (2 ^ gp.n) ^ 2 := by rw [pow_mul']
      _ = M ^ 2 := by rw [hn]; rfl
  have hem_le : gp.e * gp.m ≤ 2 * M ^ 3 := by
    calc gp.e * gp.m ≤ (2 * M) * M ^ 2 := Nat.mul_le_mul he_le_M hm_le_M2
      _ = 2 * M ^ 3 := by ring
  have hM3_pos : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega)
  have hM1_le : M ≤ M ^ 3 := Nat.le_self_pow (by decide) M
  have hinner : 32 * M ^ 3 + 4 * gp.N ≤ 36 * M ^ 3 := by omega
  have hprod : (gp.e * gp.m) * (32 * M ^ 3 + 4 * gp.N) ≤ 72 * M ^ 6 := by
    calc (gp.e * gp.m) * (32 * M ^ 3 + 4 * gp.N)
        ≤ (2 * M ^ 3) * (36 * M ^ 3) := Nat.mul_le_mul hem_le hinner
      _ = 72 * M ^ 6 := by ring
  have hM6_pos : 1 ≤ M ^ 6 := Nat.one_le_pow 6 M (by omega)
  have hM1_le6 : M ≤ M ^ 6 := Nat.le_self_pow (by decide) M
  have h78 : 78 * M ^ 6 ≤ M ^ 7 := by
    calc 78 * M ^ 6 ≤ M * M ^ 6 := Nat.mul_le_mul_right (M ^ 6) (by omega : 78 ≤ M)
      _ = M ^ 7 := by ring
  omega

/-- Cast `rwGenCircuit n hn : Circuit signature (2 ^ (n - 1)) (2 ^ n)` to output width
`2 ^ (n - 1) + 2 ^ (n - 1)` for `exists_circuit_of_ggmCoord_layers`. -/
@[expose] def rwGenCircuitDouble (n : ℕ) (hn : 6 ≤ n) :
    Circuit signature (2 ^ (n - 1)) (2 ^ (n - 1) + 2 ^ (n - 1)) :=
  (Circuit.wiring signature fun i : Fin (2 ^ (n - 1) + 2 ^ (n - 1)) =>
    ⟨i.val, by
      have hi := i.isLt
      have h2 : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
        rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
      omega⟩).comp (rwGenCircuit n hn)

theorem size_rwGenCircuitDouble_le {n : ℕ} (hn : 6 ≤ n) :
    (rwGenCircuitDouble n hn).size ≤ 32 * (2 ^ n) ^ 3 := by
  unfold rwGenCircuitDouble
  simp only [Circuit.size_comp, Circuit.size_wiring]
  exact size_rwGenCircuit_le hn

theorem eval_rwGenCircuitDouble {n : ℕ} (hn : 6 ≤ n) (w : BitString (2 ^ (n - 1)))
    (i : Fin (2 ^ (n - 1) + 2 ^ (n - 1))) :
    (rwGenCircuitDouble n hn).eval interpretation w i =
      (rwGenCircuit n hn).eval interpretation w ⟨i.val, by
        have hi := i.isLt
        have h2 : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
          rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
        omega⟩ := by
  unfold rwGenCircuitDouble
  rw [Circuit.eval_comp, Circuit.eval_wiring]
  rfl

/-- Active grid-index bijection `rwGGMActiveCoord e m ℓ idx` mapping `idx < 2 ^ (e * m - ℓ)` to
the corresponding active coordinate tuple at GGM layer `ℓ` (`0 ≤ ℓ ≤ e * m`). -/
@[expose] def rwGGMActiveCoord (e m ℓ idx : ℕ) : Fin m → Fin (2 ^ e) := fun i =>
  let q := ℓ / e
  let s := ℓ % e
  if i.val < q then ⟨0, Nat.two_pow_pos e⟩
  else if i.val = q then
    ⟨idx % 2 ^ (e - s),
      (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le e s))⟩
  else
    ⟨(idx / 2 ^ (e - s)) / (2 ^ e) ^ (i.val - q - 1) % 2 ^ e, Nat.mod_lt _ (Nat.two_pow_pos e)⟩

/-- **Base non-range existence (`r = 0`)**: since `2 ^ (n - 1) < 2 ^ n`, there exists a
lexicographically smallest `y₀ : BitString (2 ^ n)` outside the range of `rwGenCircuit n hn`. -/
theorem exists_nonrange_rwGenCircuit {n : ℕ} (hn : 6 ≤ n) :
    ∃ y : BitString (2 ^ n),
      ∀ w : BitString (2 ^ (n - 1)), (rwGenCircuit n hn).eval interpretation w ≠ y := by
  classical
  have hcard_lt : Fintype.card (BitString (2 ^ (n - 1))) < Fintype.card (BitString (2 ^ n)) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hlt : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right one_lt_two (by omega)
    exact Nat.pow_lt_pow_right one_lt_two hlt
  by_contra hall
  push Not at hall
  have hsurj : Function.Surjective ((rwGenCircuit n hn).eval interpretation) := hall
  have hle := Fintype.card_le_of_surjective _ hsurj
  exact absurd hle (not_le_of_gt hcard_lt)

theorem exists_nonrange_nat (n : ℕ) (hn : 6 ≤ n) :
    ∃ u : ℕ, ∃ hu : u < 2 ^ (2 ^ n),
      ∀ w : BitString (2 ^ (n - 1)),
        (rwGenCircuit n hn).eval interpretation w ≠ (BitString.equivFin (2 ^ n)).symm ⟨u, hu⟩ := by
  obtain ⟨y, hy⟩ := exists_nonrange_rwGenCircuit hn
  refine ⟨(BitString.equivFin (2 ^ n) y).val, (BitString.equivFin (2 ^ n) y).isLt, fun w => ?_⟩
  simpa only [Fin.eta, Equiv.symm_apply_apply] using hy w

/-- Canonical lexicographically smallest natural number `y₀ < 2 ^ (2 ^ n)` whose `2 ^ n`-bit
vector lies outside the range of `rwGenCircuit n hn`. -/
@[expose] noncomputable def rwBaseNonRangeNat (n : ℕ) (hn : 6 ≤ n) : ℕ :=
  @Nat.find (fun u : ℕ =>
    ∃ hu : u < 2 ^ (2 ^ n),
      ∀ w : BitString (2 ^ (n - 1)),
        (rwGenCircuit n hn).eval interpretation w ≠ (BitString.equivFin (2 ^ n)).symm ⟨u, hu⟩)
    (Classical.decPred _) (exists_nonrange_nat n hn)

theorem rwBaseNonRangeNat_spec {n : ℕ} (hn : 6 ≤ n) :
    ∃ hlt : rwBaseNonRangeNat n hn < 2 ^ (2 ^ n),
      (∀ w : BitString (2 ^ (n - 1)),
        (rwGenCircuit n hn).eval interpretation w ≠
          (BitString.equivFin (2 ^ n)).symm ⟨rwBaseNonRangeNat n hn, hlt⟩) ∧
      ∀ u (hu : u < rwBaseNonRangeNat n hn),
        ∃ w : BitString (2 ^ (n - 1)),
          (rwGenCircuit n hn).eval interpretation w =
            (BitString.equivFin (2 ^ n)).symm ⟨u, hu.trans hlt⟩ := by
  have hspec := @Nat.find_spec (fun u : ℕ =>
    ∃ hu : u < 2 ^ (2 ^ n),
      ∀ w : BitString (2 ^ (n - 1)),
        (rwGenCircuit n hn).eval interpretation w ≠ (BitString.equivFin (2 ^ n)).symm ⟨u, hu⟩)
    (Classical.decPred _) (exists_nonrange_nat n hn)
  obtain ⟨hlt, hnon⟩ := hspec
  refine ⟨hlt, hnon, fun u hu => ?_⟩
  have hnot := @Nat.find_min (fun u : ℕ =>
    ∃ hu : u < 2 ^ (2 ^ n),
      ∀ w : BitString (2 ^ (n - 1)),
        (rwGenCircuit n hn).eval interpretation w ≠ (BitString.equivFin (2 ^ n)).symm ⟨u, hu⟩)
    (Classical.decPred _) (exists_nonrange_nat n hn) u hu
  push Not at hnot
  exact hnot (hu.trans hlt)

/-- **Abstract iterative win-win termination**: given any step-wise proof builder
`buildProof : (r : ℕ) → r ≤ n₀ → BitString (rwProofInputBits n₀ r) → Bool` (defined for all
levels up to the first winning level), there ALWAYS exists a **unique minimal** winning level
`j ≤ n₀` where `complexity (single (buildProof j)) ≤ (rwFull n₀ (j + 1)) ^ 7`! -/
theorem exists_minimal_winning_level {n₀ : ℕ} (hn₀ : 16 ≤ n₀)
    (P : (r : ℕ) → BitString (rwProofInputBits n₀ r) → Bool) :
    ∃ j ≤ n₀,
      complexity interpretation (single (P j)) ≤ (rwFull n₀ (j + 1)) ^ 7 ∧
      ∀ r < j, (rwFull n₀ (r + 1)) ^ 7 < complexity interpretation (single (P r)) := by
  classical
  have hex : ∃ j, complexity interpretation (single (P j)) ≤ (rwFull n₀ (j + 1)) ^ 7 := by
    obtain ⟨C, hCsz, hCev⟩ := exists_circuit_trivial_of_truthTable (P n₀)
    have hcomp : complexity interpretation (single (P n₀)) ≤ C.size :=
      complexity_le_of_computes C (Circuit.computes_single_iff.2 hCev)
    exact ⟨n₀, hcomp.trans (hCsz.trans (rwProofInputBits_termination hn₀))⟩
  let j := Nat.find hex
  have hj_spec : complexity interpretation (single (P j)) ≤ (rwFull n₀ (j + 1)) ^ 7 :=
    Nat.find_spec hex
  have hj_le : j ≤ n₀ := by
    refine Nat.find_min' hex ?_
    obtain ⟨C, hCsz, hCev⟩ := exists_circuit_trivial_of_truthTable (P n₀)
    exact (complexity_le_of_computes C (Circuit.computes_single_iff.2 hCev)).trans
      (hCsz.trans (rwProofInputBits_termination hn₀))
  refine ⟨j, hj_le, hj_spec, fun r hr => ?_⟩
  have hnot := Nat.find_min hex hr
  omega

end Cslib.Complexity.RenWilliams
