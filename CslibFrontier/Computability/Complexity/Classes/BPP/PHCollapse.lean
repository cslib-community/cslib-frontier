/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.PH

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.BPP.Amplification
import CslibFrontier.Computability.Complexity.Classes.BPP.Reduction
import CslibFrontier.Computability.Complexity.Classes.PH.Collapse
import CslibFrontier.Computability.Complexity.Classes.PH.SipserLautemann
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.Data.List.TakeQuantifiers

/-!
# Collapse of the Polynomial Hierarchy into `BPP`

If `NP` on raw bitstrings is contained in `BPP`, then every level `Σ_k^P` of the polynomial
hierarchy is contained in `BPP`, and `PH = BPP` for every instance encoding `enc` ([Zachos1988],
§7, Theorem 10(c), p. 447), strengthening the Karp–Lipton-style collapse
`PH_eq_SigmaP_two_of_NP_subset_BPP` in `BPP.KarpLipton`.

In Lean, `NP encBits ⊆ BPP encBits` (equivalent via `NP_encBits_subset_BPP_iff` to
`NP enc ⊆ BPP enc` for all encodings) implies `PH enc = BPP enc`
(`PH_eq_BPP_of_NP_encBits_subset_BPP`) for the seeded-verifier `BPP` and bounded-quantifier `PH`
classes.

The proof proceeds by induction on the hierarchy level `k`. At level `k + 1`, a language `A` in
`Σ_{k+1}^P` is the existential projection of a language `B` in `Π_k^P`. By the induction
hypothesis and closure of `BPP` under complementation, `B` lies in `BPP`. Amplifying the `BPP`
verifier for `B` to exponentially small error `2^{-(|encProd (a, w)| + 2)}` lets us swap the
existential witness quantifier with the random coin quantifier via a union bound over all
`2^{p(|enc a|)}` candidate witnesses, reducing membership in `A` to a `BPP` query on an `NP`
language `C`. Applying `NP ⊆ BPP` to `C` and amplifying its error to `1 / 16` yields a `BPP`
algorithm for `A` with error strictly below `1 / 3`.

## Main results

* `Cslib.Complexity.NP_encBits_subset_BPP_iff`: equivalence between `NP encBits ⊆ BPP encBits`
  and `NP enc ⊆ BPP enc` for all encodings.
* `Cslib.Complexity.PH_eq_BPP_of_NP_encBits_subset_BPP`: `NP encBits ⊆ BPP encBits` implies
  `PH enc = BPP enc` for every encoding `enc` (via `BPP_subset_PH`).

## References

* [S. Zachos, *Probabilistic Quantifiers and Games*, JCSS 36(3), 433–451][Zachos1988]
-/

public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Cslib.BitString Cslib.Complexity
open scoped BigOperators

private theorem preimage_enc_mem_BPP {α : Type} {enc : α ↪ List Bool} {B : Set (List Bool)}
    (hB : B ∈ BPP encBits) : enc ⁻¹' B ∈ BPP enc := by
  have hred : PolyTimeReducible enc encBits (enc ⁻¹' B) B :=
    ⟨enc, ComputableInPolyTime.of_eq fun _ => rfl, fun _ => Iff.rfl⟩
  exact hred.mem_BPP hB

private theorem NP_subset_BPP_of_encBits (hNP : NP encBits ⊆ BPP encBits)
    {α : Type} (enc : α ↪ List Bool) : NP enc ⊆ BPP enc := by
  intro A hA
  have hS1 : A ∈ SigmaP 1 enc := by rwa [SigmaP_one]
  obtain ⟨B, hB, hBA⟩ := exists_mem_SigmaP_encBits_preimage hS1
  have hB' : B ∈ NP encBits := by rwa [← SigmaP_one]
  rw [← hBA]
  exact preimage_enc_mem_BPP (hNP hB')

private theorem SigmaP_subset_BPP_of_NP_subset_BPP (hNP : NP encBits ⊆ BPP encBits) :
    ∀ (k : ℕ) {α : Type} (enc : α ↪ List Bool), SigmaP k enc ⊆ BPP enc
  | 0, _, enc => by
      rw [SigmaP_zero]
      exact P_subset_BPP
  | k + 1, α, enc => by
      intro A hA
      obtain ⟨p, B, hB, rfl⟩ := mem_SigmaP_succ_iff.mp hA
      have hBc_BPP : Bᶜ ∈ BPP (encProd enc encBits) :=
        SigmaP_subset_BPP_of_NP_subset_BPP hNP k (encProd enc encBits)
          (compl_mem_SigmaP_iff.mpr hB)
      have hB_BPP : B ∈ BPP (encProd enc encBits) := by
        simpa [compl_compl] using compl_mem_BPP hBc_BPP
      obtain ⟨r1, V, hV, hVB⟩ :=
        mem_BPP_iff_forall_decidesWithErrorExponent.mp hB_BPP (Polynomial.X + 2)
      let LPoly : Polynomial ℕ := 2 * Polynomial.X + 1 + p
      let R1Poly : Polynomial ℕ := r1.comp LPoly
      let C : Set (α × List Bool) :=
        {ar | ∃ w : List Bool, w.length = p.eval (enc ar.1).length ∧ V ((ar.1, w), ar.2) = true}
      have hC_NP : C ∈ NP (encProd enc encBits) := by
        refine mem_NP.mpr ⟨p, fun x => V ((x.1.1, x.2.take (p.eval (enc x.1.1).length)), x.1.2),
          ?_, fun ar => ?_⟩
        · have hpLen : ComputableInPolyTime
              (fun x : (α × List Bool) × List Bool => p.eval (enc x.1.1).length)
              (encProd (encProd enc encBits) encBits) encUnary :=
            ((ComputableInPolyTime.unary_eval p).comp
              (ComputableInPolyTime.encoding_length enc)).comp
              ((ComputableInPolyTime.fst enc encBits).comp (ComputableInPolyTime.fst _ _))
          have hw : ComputableInPolyTime
              (fun x : (α × List Bool) × List Bool => x.2.take (p.eval (enc x.1.1).length))
              (encProd (encProd enc encBits) encBits) encBits :=
            ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd _ _) hpLen
          have ha : ComputableInPolyTime (fun x : (α × List Bool) × List Bool => x.1.1)
              (encProd (encProd enc encBits) encBits) enc :=
            (ComputableInPolyTime.fst enc encBits).comp (ComputableInPolyTime.fst _ _)
          have hr : ComputableInPolyTime (fun x : (α × List Bool) × List Bool => x.1.2)
              (encProd (encProd enc encBits) encBits) encBits :=
            (ComputableInPolyTime.snd enc encBits).comp (ComputableInPolyTime.fst _ _)
          exact hV.comp ((ha.prod hw).prod hr)
        · exact (List.exists_length_eq_take_iff
            (p.monotone_eval (length_le_encProd_left enc encBits ar))).symm
      have hC_BPP : C ∈ BPP (encProd enc encBits) :=
        NP_subset_BPP_of_encBits hNP (encProd enc encBits) hC_NP
      obtain ⟨r2, U, hU, hUC⟩ :=
        mem_BPP_iff_forall_decidesWithErrorExponent.mp hC_BPP 4
      let L2Poly : Polynomial ℕ := 2 * Polynomial.X + 1 + R1Poly
      let R2Poly : Polynomial ℕ := r2.comp L2Poly
      let F : α × List Bool → Bool := fun x =>
        U ((x.1, x.2.take (R1Poly.eval (enc x.1).length)),
          x.2.drop (R1Poly.eval (enc x.1).length))
      have hF : ComputableInPolyTime F (encProd enc encBits) encBool := by
        have hR1 : ComputableInPolyTime
            (fun x : α × List Bool => R1Poly.eval (enc x.1).length)
            (encProd enc encBits) encUnary :=
          ((ComputableInPolyTime.unary_eval R1Poly).comp
            (ComputableInPolyTime.encoding_length enc)).comp (ComputableInPolyTime.fst _ _)
        exact hU.comp (((ComputableInPolyTime.fst _ _).prod
          (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd _ _) hR1)).prod
          (ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.snd _ _) hR1))
      refine mem_BPP.mpr ⟨R1Poly + R2Poly, F, hF, fun a => ?_⟩
      classical
      set n := (enc a).length
      set m := p.eval n
      set L := LPoly.eval n
      set R1 := R1Poly.eval n
      set R2 := R2Poly.eval n
      have hR1R2 : (R1Poly + R2Poly).eval n = R1 + R2 := Polynomial.eval_add
      have hL_eq : ∀ w : List Bool, w.length = m → (encProd enc encBits (a, w)).length = L := by
        intro w hw
        simp only [L, LPoly, length_encProd, encBits_apply, hw, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, n, m]
      have hL2_eq : ∀ r : List Bool, r.length = R1 →
          (encProd enc encBits (a, r)).length = L2Poly.eval n := by
        intro r hr
        simp only [L2Poly, length_encProd, encBits_apply, hr, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, n, R1]
      have hr2_eq : ∀ r : List Bool, r.length = R1 →
          r2.eval (encProd enc encBits (a, r)).length = R2 := by
        intro r hr; rw [hL2_eq r hr]; simp [R2, R2Poly]
      have hr1_eq : ∀ w : List Bool, w.length = m →
          r1.eval (encProd enc encBits (a, w)).length = R1 := by
        intro w hw; rw [hL_eq w hw]; simp [R1, R1Poly, L]
      have hcomb : ∀ (b : Bool),
          3 * 2 ^ R1 ≤ 4 * (Finset.univ.filter fun r : Fin R1 → Bool =>
            (a, List.ofFn r) ∈ (if b then C else Cᶜ)).card →
          BoundedErrorAt enc (R1Poly + R2Poly) F a b := by
        intro b hG1
        let G1 : Finset (Fin R1 → Bool) := Finset.univ.filter fun r : Fin R1 → Bool =>
          (a, List.ofFn r) ∈ (if b then C else Cᶜ)
        have hG2 : ∀ r ∈ G1, 15 * 2 ^ R2 ≤
            16 * (Finset.univ.filter fun r' : Fin R2 → Bool =>
              U ((a, List.ofFn r), List.ofFn r') = b).card := by
          intro r hr
          have hmem := (Finset.mem_filter.mp hr).2
          cases b
          · have herr :=
              errorExponentAt_false_iff.mp ((hUC (a, List.ofFn r)).2 (by simpa using hmem))
            rw [Polynomial.eval_ofNat, hr2_eq (List.ofFn r) (by simp)] at herr
            have htot :=
              acceptCount_add_card_filter_eq_false (V := U) (a := (a, List.ofFn r)) (n := R2)
            norm_num at herr
            omega
          · have herr :=
              errorExponentAt_true_iff.mp ((hUC (a, List.ofFn r)).1 (by simpa using hmem))
            rw [Polynomial.eval_ofNat, hr2_eq (List.ofFn r) (by simp)] at herr
            have hle : acceptCount U (a, List.ofFn r) R2 ≤ 2 ^ R2 := by
              have :=
                acceptCount_add_card_filter_eq_false (V := U) (a := (a, List.ofFn r)) (n := R2)
              omega
            change 15 * 2 ^ R2 ≤ 16 * acceptCount U (a, List.ofFn r) R2
            norm_num at herr
            omega
        unfold BoundedErrorAt
        change 2 * 2 ^ (R1Poly + R2Poly).eval n ≤
          3 * (Finset.univ.filter fun z : Fin ((R1Poly + R2Poly).eval n) → Bool =>
            F (a, List.ofFn z) = b).card
        rw [hR1R2]
        have hsum_eq : (Finset.univ.filter fun z : Fin (R1 + R2) → Bool =>
            F (a, List.ofFn z) = b).card =
            ∑ r : Fin R1 → Bool, (Finset.univ.filter fun r' : Fin R2 → Bool =>
              U ((a, List.ofFn r), List.ofFn r') = b).card := by
          simpa only [F, R1, n] using
            Cslib.BitString.card_filter_ofFn_add R1 R2 (fun u v => U ((a, u), v) = b)
        rw [hsum_eq]
        have hstep1 : G1.card * (15 * 2 ^ R2) ≤
            16 * ∑ r : Fin R1 → Bool, (Finset.univ.filter fun r' : Fin R2 → Bool =>
              U ((a, List.ofFn r), List.ofFn r') = b).card := by
          calc G1.card * (15 * 2 ^ R2)
              = ∑ _r ∈ G1, (15 * 2 ^ R2) := by simp
            _ ≤ ∑ r ∈ G1, 16 * (Finset.univ.filter fun r' : Fin R2 → Bool =>
                  U ((a, List.ofFn r), List.ofFn r') = b).card :=
                Finset.sum_le_sum fun r hr => hG2 r hr
            _ = 16 * ∑ r ∈ G1, (Finset.univ.filter fun r' : Fin R2 → Bool =>
                  U ((a, List.ofFn r), List.ofFn r') = b).card := (Finset.mul_sum _ _ _).symm
            _ ≤ 16 * ∑ r : Fin R1 → Bool, (Finset.univ.filter fun r' : Fin R2 → Bool =>
                  U ((a, List.ofFn r), List.ofFn r') = b).card :=
                Nat.mul_le_mul_left 16 (Finset.sum_le_sum_of_subset (Finset.subset_univ G1))
        have hstep2 : 45 * 2 ^ (R1 + R2) ≤
            64 * ∑ r : Fin R1 → Bool, (Finset.univ.filter fun r' : Fin R2 → Bool =>
              U ((a, List.ofFn r), List.ofFn r') = b).card := by
          rw [pow_add]
          calc 45 * (2 ^ R1 * 2 ^ R2)
              = (3 * 2 ^ R1) * (15 * 2 ^ R2) := by ring
            _ ≤ (4 * G1.card) * (15 * 2 ^ R2) := Nat.mul_le_mul_right _ hG1
            _ = 4 * (G1.card * (15 * 2 ^ R2)) := by ring
            _ ≤ 4 * (16 * ∑ r : Fin R1 → Bool, (Finset.univ.filter fun r' : Fin R2 → Bool =>
                  U ((a, List.ofFn r), List.ofFn r') = b).card) := Nat.mul_le_mul_left 4 hstep1
            _ = _ := by ring
        omega
      constructor
      · rintro ⟨w₀, hw₀, hB₀⟩
        refine hcomb true ?_
        have herr := errorExponentAt_true_iff.mp ((hVB (a, w₀)).1 hB₀)
        rw [hr1_eq w₀ hw₀, hL_eq w₀ hw₀] at herr
        have hq_ge : 4 ≤ 2 ^ ((Polynomial.X + 2).eval L) := by
          have h2 : 2 ≤ (Polynomial.X + 2).eval L := by simp
          simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) h2
        have htot := acceptCount_add_card_filter_eq_false (V := V) (a := (a, w₀)) (n := R1)
        have herr4 : 4 * (2 ^ R1 - acceptCount V (a, w₀) R1) ≤ 2 ^ R1 :=
          (Nat.mul_le_mul_right _ hq_ge).trans herr
        have hsub : (Finset.univ.filter fun r : Fin R1 → Bool =>
            V ((a, w₀), List.ofFn r) = true) ⊆
            (Finset.univ.filter fun r : Fin R1 → Bool => (a, List.ofFn r) ∈ C) := by
          intro r hr
          rw [Finset.mem_filter] at hr ⊢
          exact ⟨Finset.mem_univ _, w₀, hw₀, hr.2⟩
        have hle : acceptCount V (a, w₀) R1 ≤
            (Finset.univ.filter fun r : Fin R1 → Bool => (a, List.ofFn r) ∈ C).card :=
          Finset.card_le_card hsub
        simp only [↓reduceIte]
        omega
      · intro ha
        refine hcomb false ?_
        have hL_ge : m + 2 ≤ (Polynomial.X + 2).eval L := by
          simp only [L, LPoly, m, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
            Polynomial.eval_one, Polynomial.eval_ofNat]; omega
        have hunion : 2 ^ (m + 2) * (Finset.univ.filter fun r : Fin R1 → Bool =>
            ∃ w : Fin m → Bool, V ((a, List.ofFn w), List.ofFn r) = true).card ≤
            2 ^ m * 2 ^ R1 :=
          Cslib.BitString.two_pow_mul_card_filter_exists_le fun w => by
            have hnotB : (a, List.ofFn w) ∉ B :=
              fun hB => ha ⟨List.ofFn w, by simp [m, n], hB⟩
            have herr := errorExponentAt_false_iff.mp ((hVB (a, List.ofFn w)).2 hnotB)
            rw [hr1_eq (List.ofFn w) (by simp), hL_eq (List.ofFn w) (by simp)] at herr
            exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hL_ge)).trans herr
        have hBad_eq : (Finset.univ.filter fun r : Fin R1 → Bool => (a, List.ofFn r) ∈ C) =
            Finset.univ.filter fun r : Fin R1 → Bool =>
              ∃ w : Fin m → Bool, V ((a, List.ofFn w), List.ofFn r) = true := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, C]
          constructor
          · rintro ⟨w, hw, hVw⟩
            have hw' : w.length = m := hw
            refine ⟨fun i => w[i.val]'(by omega), ?_⟩
            have heq : List.ofFn (fun i : Fin m => w[i.val]'(by omega)) = w :=
              List.ext_getElem (by simp [hw']) fun i _ _ => by simp
            rwa [heq]
          · rintro ⟨w, hVw⟩
            exact ⟨List.ofFn w, by simp [m, n], hVw⟩
        have hBad_card : 4 * (Finset.univ.filter fun r : Fin R1 → Bool =>
            (a, List.ofFn r) ∈ C).card ≤ 2 ^ R1 := by
          rw [hBad_eq]
          rw [pow_add, show (2 : ℕ) ^ 2 = 4 by rfl, mul_assoc] at hunion
          exact Nat.le_of_mul_le_mul_left hunion (Nat.two_pow_pos m)
        have htot : (Finset.univ.filter fun r : Fin R1 → Bool => (a, List.ofFn r) ∈ C).card +
            (Finset.univ.filter fun r : Fin R1 → Bool => (a, List.ofFn r) ∈ Cᶜ).card = 2 ^ R1 := by
          have h := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin R1 → Bool))) (fun r => (a, List.ofFn r) ∈ C)
          simpa using h
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega

/-- `NP encBits ⊆ BPP encBits` holds iff `NP enc ⊆ BPP enc` holds for every encoding `enc`. -/
theorem NP_encBits_subset_BPP_iff :
    NP encBits ⊆ BPP encBits ↔
      ∀ {β : Type} (encB : β ↪ List Bool), NP encB ⊆ BPP encB :=
  ⟨fun h _ encB => NP_subset_BPP_of_encBits h encB, fun h => h encBits⟩

/-- If `NP encBits ⊆ BPP encBits`, then `PH enc = BPP enc` for every instance encoding `enc`. -/
theorem PH_eq_BPP_of_NP_encBits_subset_BPP {α : Type} {enc : α ↪ List Bool}
    (hNP : NP encBits ⊆ BPP encBits) : PH enc = BPP enc :=
  Set.Subset.antisymm
    (fun _ hA => by
      obtain ⟨k, hk⟩ := mem_PH.mp hA
      exact SigmaP_subset_BPP_of_NP_subset_BPP hNP k enc hk)
    BPP_subset_PH

end Cslib.Complexity
