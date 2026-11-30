/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.PH

import CslibFrontier.Computability.Complexity.Classes.BPP.Amplification
import CslibFrontier.Computability.Complexity.Classes.BPP.Reduction
import CslibFrontier.Computability.Complexity.Classes.PH.Collapse
import CslibFrontier.Computability.Complexity.Classes.PH.SipserLautemann
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Cslib.Foundations.Data.Polynomial.Monotone

/-!
# Collapse of the Polynomial Hierarchy into `BPP`

If `NP` on raw bitstrings is contained in `BPP`, then every level `Σ_k^P` of the polynomial
hierarchy—and hence all of `PH`—is contained in `BPP` for every instance encoding `enc`.

The proof proceeds by induction on the hierarchy level `k`. At level `k + 1`, a language `A` in
`Σ_{k+1}^P` is the existential projection of a language `B` in `Π_k^P`. By the induction
hypothesis and closure of `BPP` under complementation, `B` lies in `BPP`. Amplifying the `BPP`
verifier for `B` to exponentially small error `2^{-(|encPair (a, w)| + 2)}` lets us swap the
existential witness quantifier with the random coin quantifier via a union bound over all
`2^{p(|enc a|)}` candidate witnesses, reducing membership in `A` to a `BPP` query on an `NP`
language `C`. Applying `NP ⊆ BPP` to `C` and amplifying its error to `1 / 16` yields a `BPP`
algorithm for `A` with error strictly below `1 / 3`.

## Main results

* `Cslib.Complexity.preimage_enc_mem_BPP`: pulling a `BPP` bit-language back along an
  encoding stays in `BPP`.
* `Cslib.Complexity.NP_subset_BPP_of_encBits`: `NP encBits ⊆ BPP encBits` transfers to
  every instance encoding.
* `Cslib.Complexity.NP_encBits_subset_BPP_iff`: equivalence between `NP encBits ⊆ BPP encBits`
  and `NP enc ⊆ BPP enc` for all encodings.
* `Cslib.Complexity.SigmaP_subset_BPP_of_NP_subset_BPP`: `NP ⊆ BPP` implies
  `SigmaP k enc ⊆ BPP enc` for every `k` and every encoding `enc`.
* `Cslib.Complexity.PH_subset_BPP_of_NP_subset_BPP`: `NP ⊆ BPP` implies `PH enc ⊆ BPP enc`
  for every encoding `enc`.
* `Cslib.Complexity.PH_eq_BPP_of_NP_encBits_subset_BPP`: `NP encBits ⊆ BPP encBits` implies
  `PH enc = BPP enc` for every encoding `enc` (via `BPP_subset_PH`).
-/

public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Cslib.BitString Cslib.Complexity
open scoped BigOperators

/-- Pulling a `BPP` language on `encBits` back along any encoding `enc` stays in `BPP`. -/
theorem preimage_enc_mem_BPP {α : Type} {enc : α ↪ List Bool} {B : Set (List Bool)}
    (hB : B ∈ BPP encBits) : enc ⁻¹' B ∈ BPP enc := by
  have hred : PolyTimeReducible enc encBits (enc ⁻¹' B) B :=
    ⟨enc, ComputableInPolyTime.of_eq fun _ => rfl, fun _ => Iff.rfl⟩
  exact hred.mem_BPP hB

/-- `NP encBits ⊆ BPP encBits` transfers to every encoding `enc : α ↪ List Bool`. -/
theorem NP_subset_BPP_of_encBits (hNP : NP encBits ⊆ BPP encBits)
    {α : Type} (enc : α ↪ List Bool) : NP enc ⊆ BPP enc := by
  intro A hA
  have hS1 : A ∈ SigmaP 1 enc := by rwa [SigmaP_one]
  obtain ⟨B, hB, hBA⟩ := exists_mem_SigmaP_encBits_preimage hS1
  have hB' : B ∈ NP encBits := by rwa [← SigmaP_one]
  rw [← hBA]
  exact preimage_enc_mem_BPP (hNP hB')

private def finAddBitEquiv (a b : ℕ) :
    (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun f := (fun i => f ⟨i.val, by omega⟩, fun j => f ⟨a + j.val, by omega⟩)
  invFun p i := if hi : i.val < a then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - a, by omega⟩
  left_inv f := funext fun i => by
    by_cases hi : i.val < a
    · simp [hi]
    · simp [hi, Nat.add_sub_cancel' (by omega : a ≤ i.val)]
  right_inv p := Prod.ext (funext fun i => by simp [i.isLt])
    (funext fun j => by
      have hnot : ¬ (a + j.val < a) := by omega
      simp [hnot])

private theorem ofFn_finAddBitEquiv_symm {a b : ℕ}
    (r1 : Fin a → Bool) (r2 : Fin b → Bool) :
    List.ofFn ((finAddBitEquiv a b).symm (r1, r2)) = List.ofFn r1 ++ List.ofFn r2 := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_ofFn, finAddBitEquiv, Equiv.coe_fn_symm_mk]
  by_cases h1 : i < a
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_left (by simp [h1])]; simp
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_right (by simp; omega)]; simp

private theorem card_filter_finAdd_eq {a b : ℕ} (P : List Bool → List Bool → Prop)
    [DecidablePred fun f : Fin (a + b) → Bool =>
      P ((List.ofFn f).take a) ((List.ofFn f).drop a)]
    [∀ r1 : Fin a → Bool, DecidablePred fun r2 : Fin b → Bool =>
      P (List.ofFn r1) (List.ofFn r2)] :
    (Finset.univ.filter fun f : Fin (a + b) → Bool =>
        P ((List.ofFn f).take a) ((List.ofFn f).drop a)).card =
      ∑ r1 : Fin a → Bool,
        (Finset.univ.filter fun r2 : Fin b → Bool => P (List.ofFn r1) (List.ofFn r2)).card := by
  classical
  have h1 : (Finset.univ.filter fun f : Fin (a + b) → Bool =>
      P ((List.ofFn f).take a) ((List.ofFn f).drop a)).card =
      (Finset.univ.filter fun p : (Fin a → Bool) × (Fin b → Bool) =>
        P (List.ofFn p.1) (List.ofFn p.2)).card := by
    refine Finset.card_bij (fun f _ => finAddBitEquiv a b f) ?_
      (fun _ _ _ _ h => (finAddBitEquiv a b).injective h) ?_
    · intro f hf
      rw [Finset.mem_filter] at hf ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq : List.ofFn f = List.ofFn (finAddBitEquiv a b f).1 ++
          List.ofFn (finAddBitEquiv a b f).2 := by
        simpa [Equiv.symm_apply_apply] using
          ofFn_finAddBitEquiv_symm (finAddBitEquiv a b f).1 (finAddBitEquiv a b f).2
      have htake : (List.ofFn f).take a = List.ofFn (finAddBitEquiv a b f).1 := by
        rw [heq, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have hdrop : (List.ofFn f).drop a = List.ofFn (finAddBitEquiv a b f).2 := by
        rw [heq, List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
          List.nil_append]
      rw [← htake, ← hdrop]; exact hf.2
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨(finAddBitEquiv a b).symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (finAddBitEquiv a b).apply_symm_apply p⟩
      rw [ofFn_finAddBitEquiv_symm, List.take_append_of_le_length (by simp),
        List.take_of_length_le (by simp), List.drop_append_of_le_length (by simp),
        List.drop_of_length_le (by simp), List.nil_append]
      exact hp.2
  rw [h1, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r1 _ => ?_
  rw [Finset.card_filter]

/-- If `NP ⊆ BPP`, then every level `Σ_k^P` of the polynomial hierarchy is contained in `BPP` for
every instance encoding `enc`. -/
theorem SigmaP_subset_BPP_of_NP_subset_BPP (hNP : NP encBits ⊆ BPP encBits) :
    ∀ (k : ℕ) {α : Type} (enc : α ↪ List Bool), SigmaP k enc ⊆ BPP enc
  | 0, _, enc => by
      rw [SigmaP_zero]
      exact P_subset_BPP
  | k + 1, α, enc => by
      intro A hA
      obtain ⟨p, B, hB, rfl⟩ := mem_SigmaP_succ_iff.mp hA
      have hBc_BPP : Bᶜ ∈ BPP (encPair enc encBits) :=
        SigmaP_subset_BPP_of_NP_subset_BPP hNP k (encPair enc encBits)
          (compl_mem_SigmaP_iff.mpr hB)
      have hB_BPP : B ∈ BPP (encPair enc encBits) := by
        simpa [compl_compl] using compl_mem_BPP hBc_BPP
      obtain ⟨r1, V, hV, hVB⟩ :=
        mem_BPP_iff_forall_decidesWithErrorExponent.mp hB_BPP (Polynomial.X + 2)
      let LPoly : Polynomial ℕ := 2 * Polynomial.X + 1 + p
      let R1Poly : Polynomial ℕ := r1.comp LPoly
      let C : Set (α × List Bool) :=
        {ar | ∃ w : List Bool, w.length = p.eval (enc ar.1).length ∧ V ((ar.1, w), ar.2) = true}
      have hC_NP : C ∈ NP (encPair enc encBits) := by
        refine mem_NP.mpr ⟨p, fun x => V ((x.1.1, x.2.take (p.eval (enc x.1.1).length)), x.1.2),
          ?_, fun ar => ?_⟩
        · have hpLen : ComputableInPolyTime
              (fun x : (α × List Bool) × List Bool => p.eval (enc x.1.1).length)
              (encPair (encPair enc encBits) encBits) encUnary :=
            ((ComputableInPolyTime.unary_eval p).comp
              (ComputableInPolyTime.encoding_length enc)).comp
              ((ComputableInPolyTime.fst enc encBits).comp (ComputableInPolyTime.fst _ _))
          have hw : ComputableInPolyTime
              (fun x : (α × List Bool) × List Bool => x.2.take (p.eval (enc x.1.1).length))
              (encPair (encPair enc encBits) encBits) encBits :=
            ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd _ _) hpLen
          have ha : ComputableInPolyTime (fun x : (α × List Bool) × List Bool => x.1.1)
              (encPair (encPair enc encBits) encBits) enc :=
            (ComputableInPolyTime.fst enc encBits).comp (ComputableInPolyTime.fst _ _)
          have hr : ComputableInPolyTime (fun x : (α × List Bool) × List Bool => x.1.2)
              (encPair (encPair enc encBits) encBits) encBits :=
            (ComputableInPolyTime.snd enc encBits).comp (ComputableInPolyTime.fst _ _)
          exact hV.comp ((ha.prod hw).prod hr)
        · have hle : p.eval (enc ar.1).length ≤ p.eval (encPair enc encBits ar).length :=
            p.monotone_eval (length_le_encPair_left enc encBits ar)
          constructor
          · rintro ⟨w, hw, hVw⟩
            refine ⟨w ++ List.replicate (p.eval (encPair enc encBits ar).length - w.length) false,
              by simp only [List.length_append, List.length_replicate]; omega, ?_⟩
            have htake1 : p.eval (enc ar.1).length ≤ w.length := by omega
            have htake2 : w.length ≤ p.eval (enc ar.1).length := by omega
            simpa [List.take_append_of_le_length htake1, List.take_of_length_le htake2] using hVw
          · rintro ⟨u, hu, hVu⟩
            exact ⟨u.take (p.eval (enc ar.1).length),
              by simp only [List.length_take, hu]; omega, hVu⟩
      have hC_BPP : C ∈ BPP (encPair enc encBits) :=
        NP_subset_BPP_of_encBits hNP (encPair enc encBits) hC_NP
      obtain ⟨r2, U, hU, hUC⟩ :=
        mem_BPP_iff_forall_decidesWithErrorExponent.mp hC_BPP 4
      let L2Poly : Polynomial ℕ := 2 * Polynomial.X + 1 + R1Poly
      let R2Poly : Polynomial ℕ := r2.comp L2Poly
      let F : α × List Bool → Bool := fun x =>
        U ((x.1, x.2.take (R1Poly.eval (enc x.1).length)),
          x.2.drop (R1Poly.eval (enc x.1).length))
      have hF : ComputableInPolyTime F (encPair enc encBits) encBool := by
        have hR1 : ComputableInPolyTime
            (fun x : α × List Bool => R1Poly.eval (enc x.1).length)
            (encPair enc encBits) encUnary :=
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
      have hL_eq : ∀ w : List Bool, w.length = m → (encPair enc encBits (a, w)).length = L := by
        intro w hw
        simp only [L, LPoly, length_encPair, encBits_apply, hw, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, n, m]
      have hL2_eq : ∀ r : List Bool, r.length = R1 →
          (encPair enc encBits (a, r)).length = L2Poly.eval n := by
        intro r hr
        simp only [L2Poly, length_encPair, encBits_apply, hr, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, n, R1]
      have hr2_eq : ∀ r : List Bool, r.length = R1 →
          r2.eval (encPair enc encBits (a, r)).length = R2 := by
        intro r hr; rw [hL2_eq r hr]; simp [R2, R2Poly]
      have hr1_eq : ∀ w : List Bool, w.length = m →
          r1.eval (encPair enc encBits (a, w)).length = R1 := by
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
          have herr : ErrorExponentAt (encPair enc encBits) 4 r2 U (a, List.ofFn r) b := by
            cases b
            · exact (hUC (a, List.ofFn r)).2 (by simpa using hmem)
            · exact (hUC (a, List.ofFn r)).1 (by simpa using hmem)
          unfold ErrorExponentAt at herr
          rw [Polynomial.eval_ofNat, hr2_eq (List.ofFn r) (by simp)] at herr
          have htot : (Finset.univ.filter fun r' : Fin R2 → Bool =>
                U ((a, List.ofFn r), List.ofFn r') = b).card +
              (Finset.univ.filter fun r' : Fin R2 → Bool =>
                U ((a, List.ofFn r), List.ofFn r') = !b).card = 2 ^ R2 := by
            have h := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin R2 → Bool)))
              (fun r' => U ((a, List.ofFn r), List.ofFn r') = b)
            simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
              Fintype.card_fin] at h
            have hnot : (Finset.univ.filter fun r' : Fin R2 → Bool =>
                ¬ U ((a, List.ofFn r), List.ofFn r') = b) =
                Finset.univ.filter fun r' : Fin R2 → Bool =>
                U ((a, List.ofFn r), List.ofFn r') = !b := by
              ext r'; cases U ((a, List.ofFn r), List.ofFn r') <;> cases b <;> simp
            rw [hnot] at h; exact h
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
            card_filter_finAdd_eq (a := R1) (b := R2) (fun u v => U ((a, u), v) = b)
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
          have hpow : 2 ^ (R1 + R2) = 2 ^ R1 * 2 ^ R2 := pow_add 2 R1 R2
          rw [hpow]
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
        have herr := (hVB (a, w₀)).1 hB₀
        unfold ErrorExponentAt at herr
        rw [hr1_eq w₀ hw₀, hL_eq w₀ hw₀] at herr
        have hq_ge : 4 ≤ 2 ^ ((Polynomial.X + 2).eval L) := by
          have h2 : 2 ≤ (Polynomial.X + 2).eval L := by simp
          simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) h2
        have herr4 : 4 * (Finset.univ.filter fun r : Fin R1 → Bool =>
            V ((a, w₀), List.ofFn r) = false).card ≤ 2 ^ R1 :=
          (Nat.mul_le_mul_right _ hq_ge).trans herr
        have hsub : (Finset.univ.filter fun r : Fin R1 → Bool =>
            V ((a, w₀), List.ofFn r) = true) ⊆
            (Finset.univ.filter fun r : Fin R1 → Bool => (a, List.ofFn r) ∈ C) := by
          intro r hr
          rw [Finset.mem_filter] at hr ⊢
          exact ⟨Finset.mem_univ _, w₀, hw₀, hr.2⟩
        have htot : (Finset.univ.filter fun r : Fin R1 → Bool =>
              V ((a, w₀), List.ofFn r) = true).card +
            (Finset.univ.filter fun r : Fin R1 → Bool =>
              V ((a, w₀), List.ofFn r) = false).card = 2 ^ R1 := by
          have h := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin R1 → Bool)))
            (fun r => V ((a, w₀), List.ofFn r) = true)
          simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
            Fintype.card_fin, Bool.not_eq_true] at h
          exact h
        have hle := Finset.card_le_card hsub
        simp only [↓reduceIte]
        omega
      · intro ha
        refine hcomb false ?_
        let Bad : Finset (Fin R1 → Bool) := Finset.univ.filter fun r : Fin R1 → Bool =>
          (a, List.ofFn r) ∈ C
        have hBad_sub : Bad ⊆ Finset.univ.biUnion (fun w : Fin m → Bool =>
            Finset.univ.filter fun r : Fin R1 → Bool =>
              V ((a, List.ofFn w), List.ofFn r) = true) := by
          intro r hr
          obtain ⟨w, hw, hVw⟩ := (Finset.mem_filter.mp hr).2
          have hw' : w.length = m := hw
          rw [Finset.mem_biUnion]
          refine ⟨fun i => w[i.val]'(by omega), Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ?_⟩⟩
          have heq : List.ofFn (fun i : Fin m => w[i.val]'(by omega)) = w :=
            List.ext_getElem (by simp [hw']) fun i _ _ => by simp
          rwa [heq]
        have hL_ge : m + 2 ≤ (Polynomial.X + 2).eval L := by
          simp only [L, LPoly, m, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
            Polynomial.eval_one, Polynomial.eval_ofNat]; omega
        have hBad_card : 4 * Bad.card ≤ 2 ^ R1 := by
          have h1 : 2 ^ (m + 2) * Bad.card ≤
              2 ^ (m + 2) * ∑ w : Fin m → Bool, (Finset.univ.filter fun r : Fin R1 → Bool =>
                V ((a, List.ofFn w), List.ofFn r) = true).card :=
            Nat.mul_le_mul_left _ ((Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le)
          have h2 : 2 ^ (m + 2) * ∑ w : Fin m → Bool, (Finset.univ.filter fun r : Fin R1 → Bool =>
              V ((a, List.ofFn w), List.ofFn r) = true).card ≤ 2 ^ m * 2 ^ R1 := by
            rw [Finset.mul_sum]
            calc ∑ w : Fin m → Bool, 2 ^ (m + 2) * (Finset.univ.filter fun r : Fin R1 → Bool =>
                  V ((a, List.ofFn w), List.ofFn r) = true).card
                ≤ ∑ _w : Fin m → Bool, 2 ^ R1 := Finset.sum_le_sum fun w _ => by
                  have hnotB : (a, List.ofFn w) ∉ B :=
                    fun hB => ha ⟨List.ofFn w, by simp [m, n], hB⟩
                  have herr := (hVB (a, List.ofFn w)).2 hnotB
                  unfold ErrorExponentAt at herr
                  rw [hr1_eq (List.ofFn w) (by simp), hL_eq (List.ofFn w) (by simp),
                    Bool.not_false] at herr
                  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hL_ge)).trans herr
              _ = 2 ^ m * 2 ^ R1 := by simp [Fintype.card_pi, Fintype.card_bool]
          have h3 : 2 ^ (m + 2) * Bad.card ≤ 2 ^ m * 2 ^ R1 := h1.trans h2
          rw [pow_add, show (2 : ℕ) ^ 2 = 4 by rfl, mul_assoc] at h3
          exact Nat.le_of_mul_le_mul_left h3 (Nat.two_pow_pos m)
        have htot : Bad.card + (Finset.univ.filter fun r : Fin R1 → Bool =>
            (a, List.ofFn r) ∈ Cᶜ).card = 2 ^ R1 := by
          have h := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin R1 → Bool))) (fun r => (a, List.ofFn r) ∈ C)
          simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
            Fintype.card_fin] at h
          exact h
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega

/-- `NP encBits ⊆ BPP encBits` holds iff `NP enc ⊆ BPP enc` holds for every encoding `enc`. -/
theorem NP_encBits_subset_BPP_iff :
    NP encBits ⊆ BPP encBits ↔
      ∀ {β : Type} (encB : β ↪ List Bool), NP encB ⊆ BPP encB :=
  ⟨fun h _ encB => NP_subset_BPP_of_encBits h encB, fun h => h encBits⟩

/-- If `NP ⊆ BPP`, then the entire polynomial hierarchy is contained in `BPP` for every instance
encoding `enc`. -/
theorem PH_subset_BPP_of_NP_subset_BPP (hNP : NP encBits ⊆ BPP encBits)
    {α : Type} (enc : α ↪ List Bool) : PH enc ⊆ BPP enc := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_PH.mp hA
  exact SigmaP_subset_BPP_of_NP_subset_BPP hNP k enc hk

/-- If `NP encBits ⊆ BPP encBits`, then `PH enc = BPP enc` for every instance encoding `enc`. -/
theorem PH_eq_BPP_of_NP_encBits_subset_BPP {α : Type} {enc : α ↪ List Bool}
    (hNP : NP encBits ⊆ BPP encBits) : PH enc = BPP enc :=
  Set.Subset.antisymm (PH_subset_BPP_of_NP_subset_BPP hNP enc) BPP_subset_PH

end Cslib.Complexity
