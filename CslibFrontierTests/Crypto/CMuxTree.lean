/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.CMuxTree

/-!
# Concrete Witnesses for Binary CMux Tree and RGSW Monomial Folding

External-module multi-premise non-vacuity witness for
`CslibFrontier.Crypto.Computational.RLWE.CMuxTree` (without `import all`) at
`d = 4`, `t = 2`, `k = 2`, `b = 4`, `ℓ = 3`, `q = 2017` (`2017 ≤ 2 ^ (3 * 4) = 4096` and
`2 * 721 < 2017`):

1. **Depth-2 binary CMux tree** (`cmuxTree_correct_and_noise_le`): selects asymmetric LSB-first
   index `2 = 0 + 2 * 1`, certifying only leaf `ct₂` with nonzero input noise `B_in = 1` while
   leaving `ct₀`, `ct₁`, and `ct₃` uncertified, with total noise bounded by `1 + 2 * 360 = 721`.
2. **Monomial folding** (`rgswExternalProduct_monomialFold_correct`): recovers slot `rFold = 1`
   (`![30, 40]`) from a `2`-strided packed ciphertext with nonzero input noise `B_in = 1` and
   manifestly nonzero output noise bounded by `1 + 360 = 361`.
-/

set_option linter.privateModule false

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE
open scoped Matrix

/-- Concrete multi-premise non-vacuity witness at `d = 4`, `t = 2`, `k = 2`, `b = 4`, `ℓ = 3`,
`q = 2017`: exercises depth-2 `cmuxTree_correct_and_noise_le` (asymmetric index `2`, certifying
only `ct₂` with nonzero `B_in = 1` and leaving unselected leaves arbitrary) and
`rgswExternalProduct_monomialFold_correct` (nonzero `B_in = 1`, nonzero output noise `≤ 361`). -/
example :
    let s : Negacyclic (ZMod 2017) 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let e_in : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let e₀ : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![1, 0, 0, -1]
    let e₁ : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![0, -1, 1, 0]
    let selA₀ : Fin 3 → Negacyclic (ZMod 2017) 4 := fun _ => Negacyclic.ofCoeffs ![7, 13, 29, 41]
    let selA₁ : Fin 3 → Negacyclic (ZMod 2017) 4 := fun _ => Negacyclic.ofCoeffs ![11, 19, 31, 53]
    let monoA₀ : Fin 3 → Negacyclic (ZMod 2017) 4 := fun _ => Negacyclic.ofCoeffs ![3, 17, 23, 37]
    let monoA₁ : Fin 3 → Negacyclic (ZMod 2017) 4 := fun _ => Negacyclic.ofCoeffs ![5, 25, 43, 61]
    let C_zero : RGSWCiphertext 4 2017 3 := rgswEncrypt 4 s 0 selA₀ selA₁ e₀ e₁
    let C_one : RGSWCiphertext 4 2017 3 := rgswEncrypt 4 s 1 selA₀ selA₁ e₀ e₁
    let sel : Fin 2 → RGSWCiphertext 4 2017 3 := ![C_zero, C_one]
    let rFold : Fin 2 := ⟨1, by decide⟩
    let C_mono : RGSWCiphertext 4 2017 3 :=
      rgswEncrypt 4 s (negacyclicMonomial (2 * 4 - rFold.val * (4 / 2))) monoA₀ monoA₁ e₀ e₁
    let ct₀ : Ciphertext 4 2017 :=
      ⟨Negacyclic.ofCoeffs ![3, 1, 4, 2], Negacyclic.ofCoeffs ![100, 200, 300, 400]⟩
    let ct₁ : Ciphertext 4 2017 :=
      ⟨Negacyclic.ofCoeffs ![5, 2, 1, 7], Negacyclic.ofCoeffs ![500, 600, 700, 800]⟩
    let ct₂ : Ciphertext 4 2017 :=
      ⟨Negacyclic.ofCoeffs ![8, 3, 6, 5],
       Negacyclic.ofCoeffs ![8, 3, 6, 5] * s +
         Negacyclic.ofCoeffs ![12, 24, 36, 48] + castPoly e_in⟩
    let ct₃ : Ciphertext 4 2017 :=
      ⟨Negacyclic.ofCoeffs ![9, 4, 2, 1], Negacyclic.ofCoeffs ![900, 1000, 1100, 1200]⟩
    let f_pack : Fin 2 → Fin 2 → ZMod 2017 := ![![10, 20], ![30, 40]]
    let packed : Ciphertext 4 2017 :=
      ⟨Negacyclic.ofCoeffs ![2, 5, 9, 3],
       Negacyclic.ofCoeffs ![2, 5, 9, 3] * s +
         (∑ r : Fin 2, ∑ w : Fin 2, f_pack r w • negacyclicMonomial (r.val * 2 + w.val)) +
         castPoly e_in⟩
    let e_fold :=
      negacyclicMonomial (R := ℤ) (d := 4) (2 * 4 - rFold.val * (4 / 2)) * e_in +
        rgswExtNoise 4 3 packed e₀ e₁
    -- 1. Depth-2 CMux tree selects `ct₂` (`![12, 24, 36, 48]`) with noise `≤ 1 + 2 * 360`.
    (∃ e_out : Negacyclic ℤ 4,
      (cmuxTree 4 3 2 sel ![ct₀, ct₁, ct₂, ct₃]).phase s =
        Negacyclic.ofCoeffs ![12, 24, 36, 48] + castPoly e_out ∧
      ∀ i : Fin 4, |e_out.coeffs i| ≤ 721) ∧
    -- 2. Monomial folding recovers slot `rFold = 1` (`![30, 40]`) with nonzero noise `≤ 361`.
    ((∀ i : Fin 2,
      ((rgswExternalProduct 4 3 C_mono packed).phase s).coeffs ⟨i.val, by omega⟩ =
        f_pack rFold i + (castPoly (q := 2017) e_fold).coeffs ⟨i.val, by omega⟩) ∧
      (∀ i : Fin 4, |e_fold.coeffs i| ≤ 361) ∧ e_fold ≠ 0) := by
  intro s e_in e₀ e₁ selA₀ selA₁ monoA₀ monoA₁ C_zero C_one sel rFold C_mono
    ct₀ ct₁ ct₂ ct₃ f_pack packed e_fold
  have hein : ∀ i : Fin 4, |e_in.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have he₀ : ∀ (j : Fin 3) (i : Fin 4), |(e₀ j).coeffs i| ≤ (1 : ℕ) := fun _ i => by
    fin_cases i <;> decide
  have he₁ : ∀ (j : Fin 3) (i : Fin 4), |(e₁ j).coeffs i| ≤ (1 : ℕ) := fun _ i => by
    fin_cases i <;> decide
  have hCzero : IsRGSW 4 s (if false then 1 else 0) C_zero e₀ e₁ := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using isRGSW_rgswEncrypt 4 s 0 selA₀ selA₁ e₀ e₁
  have hCone : IsRGSW 4 s (if true then 1 else 0) C_one e₀ e₁ := by
    simpa only [↓reduceIte] using isRGSW_rgswEncrypt 4 s 1 selA₀ selA₁ e₀ e₁
  have hCmono : IsRGSW 4 s (negacyclicMonomial (2 * 4 - rFold.val * (4 / 2)))
      C_mono e₀ e₁ :=
    isRGSW_rgswEncrypt 4 s _ monoA₀ monoA₁ e₀ e₁
  refine ⟨?_, ?_⟩
  · let rTree : Fin (2 ^ 2) := ⟨2, by decide⟩
    have hsel : ∀ lvl : Fin 2,
        IsRGSW 4 s (if rTree.val.testBit lvl.val then 1 else 0) (sel lvl) e₀ e₁ := fun lvl => by
      fin_cases lvl
      · simpa [rTree, sel] using hCzero
      · simpa [rTree, sel, show Nat.testBit 2 1 = true by decide] using hCone
    obtain ⟨e_tree, hph, hbd⟩ := cmuxTree_correct_and_noise_le (d := 4) (q := 2017) 4 3 1 2
      (by decide) s rTree sel (fun _ => e₀) (fun _ => e₁) hsel
      (fun _ => he₀) (fun _ => he₁) ![ct₀, ct₁, ct₂, ct₃]
    have hct₂ : ((![ct₀, ct₁, ct₂, ct₃] : Fin 4 → Ciphertext 4 2017) rTree).phase s =
        Negacyclic.ofCoeffs ![12, 24, 36, 48] + castPoly e_in := by
      simp [rTree, ct₂, Ciphertext.phase, add_assoc]
    refine ⟨e_in + e_tree, ?_, fun i => ?_⟩
    · rw [hph, hct₂, map_add, add_assoc]
    · rw [Negacyclic.coeffs_add, Pi.add_apply]
      have hsum := (abs_add_le (e_in.coeffs i) (e_tree.coeffs i)).trans
        (add_le_add (hein i) (hbd i))
      exact hsum.trans (by decide)
  · have hpacked : packed.phase s =
        (∑ r : Fin 2, ∑ w : Fin 2,
          f_pack r w • negacyclicMonomial (r.val * (4 / 2) + w.val)) + castPoly e_in := by
      simp only [packed, Ciphertext.phase]
      ring
    obtain ⟨hph, hbd⟩ := rgswExternalProduct_monomialFold_correct (d := 4) (q := 2017) (t := 2)
      4 3 1 1 (by decide) s rFold C_mono e₀ e₁ hCmono he₀ he₁ packed f_pack e_in hpacked hein
    exact ⟨hph, fun i => (hbd i).trans (by decide), by decide⟩
