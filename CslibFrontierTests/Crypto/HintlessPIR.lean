/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.Computational.HintlessPIR
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity Witnesses for HintlessPIR

External-module client tests for `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR`:

* Direct HintlessPIR non-vacuity witness at `r = 4, c = 4, n = 2, d = 4, B = 1, q = 32, Q = 65537`
  verifying exact server-side SimplePIR hint size (`40` bits, not sent to the client),
  exact online communication (`448` bits), and `hintlessPIR_correct` with nonzero LWE and RLWE
  noise (`B_e = 1, B_s = 31, B_rlwe = 1`).
* End-to-end InspiRING-packed HintlessPIR witness at `r = 4, c = 4, n = 2, d = 4, B = 1, q = 32`,
  `Q = 1048575` (`b_dec = 5, ℓ = 4, B_ksk = 1, B_lwe = 1, B_s = 31, B_e = 1`) running the actual
  client `hintlessPackedQuery`, server `hintlessPackedAnswer`, and `hintlessDecode` (with no
  secret-dependent slot oracle).
* Joint sublinear IT-PIR separation witness at `r = 1024, c = 1024, n = 2, d = 4, B = 1, w = 16`,
  `Q = 2 ^ 36 + 1`, simultaneously verifying `hintlessPIR_correct` with nonzero noise
  (`B_e = 1, B_s = 65535, B_rlwe = 1`), `hintlessOnlineCommBits P = 109136 < 1048576 = r * c * B`,
  and strict separation against every single-server IT-PIR `IndexedScheme`.
-/
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.HintlessPIR

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.InspiRING
open Cslib.Crypto.Protocols.PIR.Computational Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR
open scoped _root_.Matrix

private def hintlessWitnessParams : HintlessPIRParams where
  r := 4
  c := 4
  n := 2
  B := 1
  w := 5
  m := 2
  Q := 65537

/-- Concrete non-vacuity witness for `hintlessPIR_correct` and `hintlessPIR_comm_bits` at
`r = 4, c = 4, n = 2, d = 4, B = 1, q = 32, Q = 65537` with nonzero LWE/RLWE errors. -/
example
    (D : Fin 4 × Fin 4 → Fin (2 ^ 1))
    (A : _root_.Matrix (Fin 4) (Fin 2) (ZMod (2 ^ 5)))
    (s : Fin 2 → ZMod (2 ^ 5))
    (s_rlwe : Negacyclic (ZMod 65537) (2 ^ 2))
    (a_rlwe : Fin 2 → Negacyclic (ZMod 65537) (2 ^ 2))
    (i j : Fin 4) :
    let P := hintlessWitnessParams
    let e : Fin 4 → ℤ := ![-1, 1, -1, 1]
    let e_rlwe : Fin 2 → Negacyclic ℤ (2 ^ 2) :=
      ![Negacyclic.ofCoeffs ![1, 0, -1, 1], Negacyclic.ofCoeffs ![0, -1, 1, 0]]
    let q := hintlessQuery P A s (fun k => ((s k).val : ℤ)) e j s_rlwe a_rlwe e_rlwe
    (Cslib.Matrix.toBinary (simplePIRHint D A)).length = 40 ∧
      (serializeHintlessQueryFixed q).length +
        (serializeHintlessAnswerFixed (hintlessAnswer P D A q)).length = 448 ∧
      hintlessDecode P s_rlwe (hintlessAnswer P D A q) i = D (i, j) := by
  dsimp only
  have hcomm := hintlessPIR_comm_bits hintlessWitnessParams D A
    (hintlessQuery hintlessWitnessParams A s (fun k => ((s k).val : ℤ)) ![-1, 1, -1, 1] j
      s_rlwe a_rlwe ![Negacyclic.ofCoeffs ![1, 0, -1, 1], Negacyclic.ofCoeffs ![0, -1, 1, 0]])
  have hhint40 : hintlessWitnessParams.r * hintlessWitnessParams.n * hintlessWitnessParams.w = 40 :=
    by decide
  have hcomm448 : hintlessOnlineCommBits hintlessWitnessParams = 448 := by decide
  refine ⟨hcomm.1.trans hhint40, hcomm.2.2.2.trans hcomm448, ?_⟩
  refine hintlessPIR_correct hintlessWitnessParams D A s (fun k => ((s k).val : ℤ))
    ![-1, 1, -1, 1] s_rlwe a_rlwe
    ![Negacyclic.ofCoeffs ![1, 0, -1, 1], Negacyclic.ofCoeffs ![0, -1, 1, 0]]
    i j 1 31 1 (by decide) ?_ ?_ ?_ ?_ (by decide) (by decide)
  · intro k; fin_cases k <;> decide
  · intro k; exact (Int.cast_natCast (s k).val).trans (ZMod.natCast_zmod_val (s k))
  · intro k
    have hlt : (s k).val < 32 := ZMod.val_lt (s k)
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    omega
  · intro k t; fin_cases k <;> fin_cases t <;> decide

/-- End-to-end non-vacuity witness for `hintlessPackedPIR_correct` (InspiRING 2-KSK packing) at
`r = 4, c = 4, n = 2, d = 4, B = 1, q = 32, Q = 1048575` (`b_dec = 5`, `ℓ = 4`, `B_ksk = 1`,
`B_lwe = 1`, `B_s = 31`, `B_e = 1`), running the actual client `hintlessPackedQuery`, server
`hintlessPackedAnswer`, and `hintlessDecode`. -/
example
    (D : Fin 4 × Fin 4 → Fin (2 ^ 1))
    (A : _root_.Matrix (Fin 4) (Fin 2) (ZMod (2 ^ 5)))
    (s : Fin 2 → ZMod (2 ^ 5)) (i j : Fin 4)
    (s_rlwe : Negacyclic (ZMod 1048575) (2 ^ 2))
    (a_lwe : Fin 2 → Fin (2 ^ 2) → ZMod 1048575)
    (ksk5A kskNegA : Fin 4 → Negacyclic (ZMod 1048575) (2 ^ 2)) :
    let P : HintlessPIRParams := ⟨4, 4, 2, 1, 5, 2, 1048575⟩
    let e5 : Fin 4 → Negacyclic ℤ (2 ^ 2) := fun _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let eNeg : Fin 4 → Negacyclic ℤ (2 ^ 2) := fun _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let kb : KeyBundle (2 ^ 2) 1048575 4 :=
      { ksk5 := ⟨fun r =>
          ⟨ksk5A r, ksk5A r * s_rlwe +
            (2 ^ (r.val * 5) : ZMod 1048575) • galoisAutomorph 5 odd_five s_rlwe +
            castPoly (e5 r)⟩⟩
        kskNeg := ⟨fun r =>
          ⟨kskNegA r, kskNegA r * s_rlwe +
            (2 ^ (r.val * 5) : ZMod 1048575) •
              galoisAutomorph (2 * 2 ^ 2 - 1) (odd_two_mul_two_pow_sub_one 2) s_rlwe +
            castPoly (eNeg r)⟩⟩ }
    let q := hintlessPackedQuery P A s (fun k => ((s k).val : ℤ)) (fun _ => -1) j
      s_rlwe a_lwe ![1, -1]
    hintlessDecode P s_rlwe (hintlessPackedAnswer P 5 D A kb q) i = D (i, j) := by
  intro P e5 eNeg kb q
  refine hintlessPackedPIR_correct P (ℓ := 4) (B_ksk := 1) (B_s := 31) (B_lwe := 1) (B_e := 1)
    5 (by decide) (by decide) ⟨524287, by decide⟩ (by norm_num [P]) D A s
    (fun k => ((s k).val : ℤ)) (fun _ => -1)
    i j s_rlwe a_lwe ![1, -1] kb e5 eNeg
    ⟨fun _ => by simp only [kb, P, Ciphertext.phase, add_assoc, add_sub_cancel_left],
      fun _ => by simp only [kb, P, Ciphertext.phase, add_assoc, add_sub_cancel_left]⟩
    (fun _ t => by fin_cases t <;> decide) (fun _ t => by fin_cases t <;> decide)
    (fun _ => by decide)
    (fun k => (Int.cast_natCast (s k).val).trans (ZMod.natCast_zmod_val (s k)))
    (fun k => by
      have hlt : (s k).val < 32 := ZMod.val_lt (s k)
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      omega)
    (fun k => by fin_cases k <;> decide)
    (by decide) (by norm_num [P, packNoiseBound])

/-- Joint sublinear IT-PIR separation witness at `r = 1024, c = 1024, n = 2, d = 4, B = 1`,
`w = 16, Q = 2 ^ 36 + 1`: simultaneously satisfies exact correctness
(`hintlessPIR_correct`) with nonzero noise (`B_e = 1, B_s = 65535, B_rlwe = 1`),
`hintlessOnlineCommBits P = 109136 < 1048576 = r * c * B`, and strict communication separation
against every single-server IT-PIR `IndexedScheme`. -/
example {S R : Type} {QMsg AMsg : S → Type}
    [Fintype S] [Unique S] [∀ srv, Fintype (QMsg srv)] [∀ srv, Fintype (AMsg srv)]
    (P_pir : Protocols.PIR.IndexedScheme (Fin 1024 × Fin 1024 × Fin 1) S R QMsg AMsg)
    (hcorr : P_pir.IsCorrect) (hpriv : P_pir.IsPrivate)
    (D : Fin 1024 × Fin 1024 → Fin (2 ^ 1))
    (A : _root_.Matrix (Fin 1024) (Fin 2) (ZMod (2 ^ 16)))
    (s : Fin 2 → ZMod (2 ^ 16))
    (s_rlwe : Negacyclic (ZMod (2 ^ 36 + 1)) (2 ^ 2))
    (a_rlwe : Fin 2 → Negacyclic (ZMod (2 ^ 36 + 1)) (2 ^ 2))
    (i j : Fin 1024) :
    let P : HintlessPIRParams := ⟨1024, 1024, 2, 1, 16, 2, 2 ^ 36 + 1⟩
    let e_rlwe : Fin 2 → Negacyclic ℤ (2 ^ 2) :=
      ![Negacyclic.ofCoeffs ![1, 0, -1, 1], Negacyclic.ofCoeffs ![0, -1, 1, 0]]
    let q := hintlessQuery P A s (fun k => ((s k).val : ℤ)) (fun _ => -1) j s_rlwe a_rlwe e_rlwe
    hintlessOnlineCommBits P < P.r * P.c * P.B ∧
      hintlessOnlineCommBits P < Protocols.PIR.indexedCommunication S QMsg AMsg ∧
      hintlessDecode P s_rlwe (hintlessAnswer P D A q) i = D (i, j) := by
  intro P e_rlwe q
  have hQsize : P.Q.size = 37 := by decide
  have hlt : hintlessOnlineCommBits P < P.r * P.c * P.B := by
    simp only [hintlessOnlineCommBits, HintlessPIRParams.numBlocks, hQsize]
    norm_num [P]
  have hsep : hintlessOnlineCommBits P < Protocols.PIR.indexedCommunication S QMsg AMsg :=
    hintlessPIR_beats_itpir P hcorr hpriv (by norm_num [P]) (by rw [hQsize]; norm_num [P])
      (by rw [hQsize]; norm_num [P])
  refine ⟨hlt, hsep, ?_⟩
  refine hintlessPIR_correct P D A s (fun k => ((s k).val : ℤ)) (fun _ => -1) s_rlwe a_rlwe e_rlwe
    i j 1 65535 1 (by decide) (fun _ => by decide)
    (fun k => (Int.cast_natCast (s k).val).trans (ZMod.natCast_zmod_val (s k)))
    (fun k => by
      have hlt : (s k).val < 65536 := ZMod.val_lt (s k)
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      omega)
    (fun k t => by fin_cases k <;> fin_cases t <;> decide)
    (by norm_num [P]) (by norm_num [P])

end CslibFrontierTests.Crypto.HintlessPIR
