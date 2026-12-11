/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch

/-!
# Concrete Witnesses for RLWE Galois Automorphisms and Key-Switching

External-module computable checks and multi-premise non-vacuity witnesses for
`CslibFrontier.Crypto.Computational.RLWE.Automorphism` and
`CslibFrontier.Crypto.Computational.RLWE.KeySwitch`:

1. **Direct computable evaluations** (proved by `decide` without theorem rewriting):
   factored Galois trace at the sharp `m = 1` (`d = 2`) boundary, `galoisAutomorph`, half-trace,
   full Galois trace, and base-`2^2` `polyDecomp` at `d = 4, q = 17`.
2. **Automorphism key-switching witness at `d = 4, q = 17, b = 2, ℓ = 3`**: exercises
   `phase_automorphKeySwitch_noise_le` with manifestly nonzero key-switching noise bounded by
   `3 * 4 * 3 * 1 = 36`.
3. **BGV-style `t`-scaled KSK witness at `d = 4, q = 17, t = 2, b = 1, ℓ = 5`**: exercises
   `phase_keySwitch` and `abs_dotProduct_le` with nonzero `2`-scaled KSK noise bounded by
   `5 * 4 * 1 * 1 = 20`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto.RLWE
open scoped Matrix

/-- Direct computable evaluation at the sharp `m = 1` (`d = 2`) boundary: the factored Galois trace
of `![3, 7]` over `ZMod 17` computes to `![6, 0]`. -/
example :
    (∑ s : Fin 2, ∑ e : Fin (2 ^ 1 / 2),
        galoisAutomorph (5 ^ e.val * (2 * 2 ^ 1 - 1) ^ s.val)
          (odd_five_pow_mul_neg_pow 1 e.val s.val)
          (Negacyclic.ofCoeffs ![3, 7] : Negacyclic (ZMod 17) (2 ^ 1))) =
      Negacyclic.ofCoeffs ![6, 0] := by
  decide

/-- Direct computable evaluations at `d = 4`, `q = 17`: `galoisAutomorph 5`, half-trace at `r = 0`,
full Galois trace, and base-4 `polyDecomp` on concrete polynomials. -/
example :
    let msg : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs ![2, 5, 1, 3]
    let a : Negacyclic (ZMod 17) 4 := Negacyclic.ofCoeffs ![3, 14, 5, 11]
    galoisAutomorph 5 ⟨2, rfl⟩ msg = Negacyclic.ofCoeffs ![2, -5, 1, -3] ∧
      msg + galoisAutomorph (2 ^ 2 / 2 ^ 0 + 1) (odd_two_pow_div_add_one (by decide)) msg =
        Negacyclic.ofCoeffs ![4, 0, 2, 0] ∧
      (∑ j : Fin (2 ^ 2), galoisAutomorph (2 * j.val + 1) ⟨j.val, rfl⟩ msg) =
        Negacyclic.ofCoeffs ![8, 0, 0, 0] ∧
      polyDecomp 2 3 a =
        ![Negacyclic.ofCoeffs ![3, 2, 1, 3],
          Negacyclic.ofCoeffs ![0, 3, 1, 2],
          Negacyclic.ofCoeffs ![0, 0, 0, 0]] := by
  decide

/-- Concrete multi-premise non-vacuity witness for `phase_automorphKeySwitch_noise_le` at
`d = 4 = 2^2`, odd NTT prime `q = 17`, base `2^2 = 4`, length `ℓ = 3` (`17 ≤ 64`): verifies exact
phase preservation with nonzero key-switching noise bounded by `3 * 4 * 3 * 1 = 36`. -/
example :
    let d : ℕ := 2 ^ 2
    let s : Negacyclic (ZMod 17) d := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let a : Negacyclic (ZMod 17) d := Negacyclic.ofCoeffs ![3, 14, 5, 11]
    let msg : Negacyclic (ZMod 17) d := Negacyclic.ofCoeffs ![2, 5, 1, 3]
    let ct : Ciphertext d 17 := ⟨a, a * s + msg⟩
    let e_int : Fin 3 → Negacyclic ℤ d :=
      ![Negacyclic.ofCoeffs ![1, 0, -1, 0],
        Negacyclic.ofCoeffs ![0, -1, 0, 1],
        Negacyclic.ofCoeffs ![1, -1, 1, 0]]
    let kskA : Fin 3 → Negacyclic (ZMod 17) d :=
      ![Negacyclic.ofCoeffs ![2, 3, 5, 7],
        Negacyclic.ofCoeffs ![11, 1, 4, 6],
        Negacyclic.ofCoeffs ![8, 9, 2, 13]]
    let ksk : KeySwitchKey d 17 3 :=
      ⟨fun j => ⟨kskA j, kskA j * s + (2 ^ (j.val * 2) : ZMod 17) •
        galoisAutomorph 5 ⟨2, rfl⟩ s + castPoly (e_int j)⟩⟩
    let e_ks := polyDecomp 2 3 (galoisAutomorph 5 ⟨2, rfl⟩ ct.mask) ⬝ᵥ e_int
    (automorphKeySwitch 2 3 5 ⟨2, rfl⟩ ksk ct).phase s =
        galoisAutomorph 5 ⟨2, rfl⟩ msg - castPoly e_ks ∧
      (∀ i : Fin d, |e_ks.coeffs i| ≤ 36) ∧
      e_ks ≠ 0 := by
  intro d s a msg ct e_int kskA ksk e_ks
  have hksk : ∀ j : Fin 3,
      (ksk.entries j).phase s =
        (2 ^ (j.val * 2) : ZMod 17) • galoisAutomorph 5 ⟨2, rfl⟩ s + castPoly (e_int j) := by
    intro j
    simp only [Ciphertext.phase, ksk]
    ring
  have he : ∀ (j : Fin 3) (i : Fin d), |(e_int j).coeffs i| ≤ (1 : ℕ) := by
    intro j i
    fin_cases j <;> fin_cases i <;> decide
  have hres := phase_automorphKeySwitch_noise_le (d := d) (q := 17) 2 3 1 (by decide)
    5 ⟨2, rfl⟩ s ksk e_int hksk he ct
  have hphase : ct.phase s = msg := by
    simp only [Ciphertext.phase, ct]
    ring
  refine ⟨?_, ?_, by decide⟩
  · simpa only [hphase] using hres.1
  · intro i
    simpa [d, e_ks] using hres.2 i

/-- BGV-style `t`-scaled KSK witness at `d = 4`, `q = 17`, `t = 2`, binary gadget `b = 1`, `ℓ = 5`
(`17 ≤ 32`): switching from `s_in = s * s` back to `s` with `2`-scaled KSK errors preserves the
phase up to `2 • castPoly e_ks` with nonzero `e_ks` and `‖e_ks‖_∞ ≤ 5 * 4 * 1 * 1 = 20`. -/
example :
    let d : ℕ := 4
    let s : Negacyclic (ZMod 17) d := Negacyclic.ofCoeffs ![1, 1, 0, -1]
    let s_in : Negacyclic (ZMod 17) d := s * s
    let a : Negacyclic (ZMod 17) d := Negacyclic.ofCoeffs ![5, 2, 13, 4]
    let msg : Negacyclic (ZMod 17) d := Negacyclic.ofCoeffs ![1, 0, 1, 1]
    let ct : Ciphertext d 17 := ⟨a, a * s_in + msg⟩
    let e_int : Fin 5 → Negacyclic ℤ d := fun _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let ksk : KeySwitchKey d 17 5 :=
      ⟨fun j => ⟨a, a * s + (2 ^ (j.val * 1) : ZMod 17) • s_in +
        (2 : ZMod 17) • castPoly (e_int j)⟩⟩
    let e_ks := polyDecomp 1 5 ct.mask ⬝ᵥ e_int
    (keySwitch 1 5 ksk ct).phase s = msg - (2 : ZMod 17) • castPoly e_ks ∧
      (∀ i : Fin d, |e_ks.coeffs i| ≤ 20) ∧
      e_ks ≠ 0 := by
  intro d s s_in a msg ct e_int ksk e_ks
  have hksk : ∀ j : Fin 5, (ksk.entries j).phase s =
      (2 ^ (j.val * 1) : ZMod 17) • s_in + (2 : ZMod 17) • castPoly (e_int j) := by
    intro j
    simp only [Ciphertext.phase, ksk]
    ring
  have hphase : ct.phase s_in = msg := by
    simp only [Ciphertext.phase, ct]
    ring
  have hks := phase_keySwitch (d := d) (q := 17) 1 5 (by decide) s s_in ksk
    (fun j => (2 : ZMod 17) • castPoly (e_int j)) hksk ct
  refine ⟨?_, ?_, by decide⟩
  · rw [hks, hphase]
    congr 1
    simp only [e_ks, dotProduct, map_sum, map_mul, Finset.smul_sum, mul_smul_comm]
  · intro i
    have he : ∀ (j : Fin 5) (r : Fin d), |(e_int j).coeffs r| ≤ (1 : ℕ) := fun _ r => by
      fin_cases r <;> decide
    simpa [d, e_ks] using abs_dotProduct_le (abs_polyDecomp_le 1 5 ct.mask) he i
