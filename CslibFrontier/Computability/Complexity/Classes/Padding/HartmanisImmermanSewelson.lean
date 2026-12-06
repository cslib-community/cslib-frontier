/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Padding.TallyEquiv
public import CslibFrontier.Computability.Complexity.Classes.Sparse
public import CslibFrontier.Computability.Complexity.Classes.Tally
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Tactic.PolyTime

/-!
# Hartmanis–Immerman–Sewelson sparse equivalence: `E = NE ↔ SPARSE ∩ NP ⊆ P`

Building on the tally equivalence `E = NE ↔ TALLY ∩ NP ⊆ P ↔ P encUnary = NP encUnary` proved in
`CslibFrontier.Computability.Complexity.Classes.Padding.TallyEquiv`
(`Cslib.Complexity.E_eq_NE_iff_tally`, `Cslib.Complexity.P_encUnary_eq_NP_encUnary_iff_E_eq_NE`),
this module proves the sparse-set collapse of Hartmanis, Immerman, and Sewelson
[HartmanisImmermanSewelson1985]: `E = NE ↔ SPARSE ∩ NP ⊆ P` on binary words, via a conjunctive
truth-table reduction to `Tally.fingerprints` [ArvindKoblerMundhenk1992], together with its
extension to any encoding equipped with a total polynomial-time decoder.

## Main results

* `Cslib.Complexity.E_eq_NE_iff_sparse_inter_NP_subset_P`: **`E = NE ↔ SPARSE ∩ NP ⊆ P`** on binary
  words [HartmanisImmermanSewelson1985].
* `Cslib.Complexity.sparse_inter_NP_subset_P_of_E_eq_NE_of_decoder`: extension of the sparse `NP`
  collapse to any encoding equipped with a total polynomial-time decoder.

## References

* [J. Hartmanis, N. Immerman, V. Sewelson, *Sparse sets in NP − P: EXPTIME versus
  NEXPTIME*][HartmanisImmermanSewelson1985]
* [V. Arvind, J. Köbler, M. Mundhenk, *On Bounded Truth-Table, Conjunctive, and Randomized
  Reductions to Sparse Sets*][ArvindKoblerMundhenk1992]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-! ### Sparse `NP` collapse from `E = NE` via conjunctive fingerprint reduction -/

private theorem fingerprints_mem_NP_encUnary {S : Set (List Bool)} (hS : S ∈ NP encBits) :
    Tally.fingerprints S ∈ NP encUnary := by
  obtain ⟨p, V, hV, hVS⟩ := mem_NP.mp hS
  let check : ℕ × (List Bool × List Bool) → Bool := fun x =>
    decide (Tally.fingerprint x.2.1 x.1.unpair.2.unpair.1 = x.1) &&
      decide (x.2.2.length = p.eval x.2.1.length) &&
      V (x.2.1, x.2.2)
  have hcheck :
      ComputableInPolyTime check (encProd encUnary (encProd encBits encBits)) encBool := by
    let encIn := encProd encUnary (encProd encBits encBits)
    have hfp : ComputableInPolyTime
        (fun x : ℕ × (List Bool × List Bool) => Tally.fingerprint x.2.1 x.1.unpair.2.unpair.1)
        encIn encUnary :=
      computableInPolyTime_fingerprint (by polytime) (by polytime)
    have h1 : ComputableInPolyTime
        (fun x : ℕ × (List Bool × List Bool) =>
          decide (Tally.fingerprint x.2.1 x.1.unpair.2.unpair.1 = x.1)) encIn encBool :=
      ComputableInPolyTime.decide_eq' hfp (by polytime)
    have h2 : ComputableInPolyTime
        (fun x : ℕ × (List Bool × List Bool) => decide (x.2.2.length = p.eval x.2.1.length))
        encIn encBool :=
      ComputableInPolyTime.decide_eq' (encB := encUnary) (by polytime) (by polytime)
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) (by polytime)
  refine mem_NP_of_check (p := 2 * Polynomial.X + 1 + p)
    (Decoder.pair Decoder.bits Decoder.bits) hcheck (fun c uw h => ?_) (fun c hc => ?_)
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨uw.1, (hVS uw.1).mpr ⟨uw.2, h.1.2, h.2⟩, c.unpair.2.unpair.1, h.1.1⟩
  · obtain ⟨u, huS, m, rfl⟩ := hc
    obtain ⟨w, hwlen, hVw⟩ := (hVS u).mp huS
    have hm_eq : (Tally.fingerprint u m).unpair.2.unpair.1 = m := by
      simp [Tally.fingerprint]
    have hulen : u.length ≤ Tally.fingerprint u m := by
      simpa [Tally.fingerprint] using Nat.unpair_left_le (Tally.fingerprint u m)
    refine ⟨(u, w), ?_, ?_⟩
    · simp only [check, encBits_apply, hm_eq, hwlen, hVw, decide_true, Bool.and_self]
    · simp only [length_encProd, encBits_apply, encUnary_apply, List.length_replicate,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        Polynomial.eval_one, hwlen]
      have hp : p.eval u.length ≤ p.eval (Tally.fingerprint u m) := p.eval_mono hulen
      omega

/-- **Sparse `NP` collapse from `E = NE`** [HartmanisImmermanSewelson1985]: if `E = NE` on binary
words, then every sparse binary language in `NP` belongs to `P`. -/
private theorem sparse_inter_NP_subset_P_of_E_eq_NE (h : E encBits = NE encBits) :
    ∀ S ∈ SPARSE encBits, S ∈ NP encBits → S ∈ P encBits := by
  intro S hSp hNP
  have hfp_P : Tally.fingerprints S ∈ P encUnary :=
    (P_encUnary_eq_NP_encUnary_iff_E_eq_NE.mpr h).symm ▸ fingerprints_mem_NP_encUnary hNP
  have hred := polyTimeCTTReducible_fingerprints_of_mem_SPARSE hSp
  have himg : encBits '' S = S := by
    ext w
    simp [encBits_apply]
  rw [himg] at hred
  exact hred.mem_P hfp_P

/-- **Hartmanis–Immerman–Sewelson equivalence for sparse sets** [HartmanisImmermanSewelson1985]:
`E = NE` on binary words if and only if every sparse binary language in `NP` belongs to `P`. -/
theorem E_eq_NE_iff_sparse_inter_NP_subset_P :
    E encBits = NE encBits ↔ ∀ S ∈ SPARSE encBits, S ∈ NP encBits → S ∈ P encBits :=
  ⟨sparse_inter_NP_subset_P_of_E_eq_NE,
    fun h => E_eq_NE_of_tally fun T hT => h T (TALLY_subset_SPARSE hT)⟩

/-- **Sparse `NP` collapse for any decodable encoding**: if `E = NE` on binary words and `encB`
admits a total polynomial-time decoder `D`, then every sparse `NP` problem under `encB` belongs
to `P encB`. -/
theorem sparse_inter_NP_subset_P_of_E_eq_NE_of_decoder (h : E encBits = NE encBits)
    {β : Type} {encB : β ↪ List Bool} (D : Decoder encB) {S : Set β}
    (hSp : S ∈ SPARSE encB) (hNP : S ∈ NP encB) : S ∈ P encB := by
  have himg_Sp : encB '' S ∈ SPARSE encBits := image_mem_SPARSE_encBits_iff.mpr hSp
  have himg_NP : encB '' S ∈ NP encBits := by
    have hrange_P : Set.range encB ∈ P encBits := by
      refine ⟨fun w => decide (encB (D.decode w) = w),
        ComputableInPolyTime.decide_eq'
          (ComputableInPolyTime.encoding_comp D.computableInPolyTime) .id',
        fun w => ?_⟩
      simp only [Set.mem_range, decide_eq_true_eq]
      exact ⟨fun ⟨b, hb⟩ => hb ▸ by rw [D.decode_enc], fun hw => ⟨D.decode w, hw⟩⟩
    have hpre_NP : D.decode ⁻¹' S ∈ NP encBits :=
      PolyTimeReducible.mem_NP ⟨D.decode, D.computableInPolyTime, fun _ => Iff.rfl⟩ hNP
    have hEq : encB '' S = Set.range encB ∩ D.decode ⁻¹' S := by
      ext w
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_range, Set.mem_preimage]
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨⟨b, rfl⟩, by simpa [D.decode_enc] using hb⟩
      · rintro ⟨⟨b, rfl⟩, hb⟩
        exact ⟨b, by simpa [D.decode_enc] using hb, rfl⟩
    rw [hEq]
    exact inter_mem_NP (P_subset_NP hrange_P) hpre_NP
  have himg_P : encB '' S ∈ P encBits :=
    sparse_inter_NP_subset_P_of_E_eq_NE h (encB '' S) himg_Sp himg_NP
  exact PolyTimeReducible.mem_P (B := encB '' S)
    ⟨encB, ComputableInPolyTime.of_eq fun _ => rfl,
      fun b => (encB.injective.mem_set_image).symm⟩ himg_P

end Cslib.Complexity
