/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.Derandomizer
public import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Foundations.Data.Nat.Power

/-!
# The quasi-polynomial derandomizing language is in `NQuasiP`

Let `V` be a verifier of a language in `NQuasiP`
(`Cslib.Complexity.EasyWitness.QuasiPolyVerifier`), which runs in time `2 ^ O((log |x|) ^ k)` on
witnesses of length `ℓ x`, with `ℓ x < 2 ^ (log₂ |x| + 1) ^ B`. The certificates of the language of
`Cslib.Complexity.EasyWitness.QuasiPoly.derandomizer` have `2 ^ O((log |w|) ^ B')` bits:
the proof has at most `2 ^ (log₂ |z| + 1) ^ k` bits, and the table has `2 ^ ⌈log₂ (ℓ x)⌉` bits
with `|x| ≤ |w|`. The verifier runs `V` on the table, and enumerates the `2 ^ Λ |z|` seeds of the
generator, with `Λ` polylogarithmic (`Cslib.Complexity.exists_computableInO_seedDecider`). By
`Cslib.Complexity.EasyWitness.QuasiPolyVerifier.language_mem_NQuasiP` the language is in `NQuasiP`
[MurrayWilliams2018].

## Main results

* `Cslib.Complexity.EasyWitness.QuasiPoly.Derandomizer.language_mem_NQuasiP`.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018]
-/

open Turing Turing.MultiTapeTM Cslib.Crypto.PRG.NisanWigderson Cslib.Complexity

public section

namespace Cslib.Complexity.EasyWitness.QuasiPoly.Derandomizer

variable (M : QPMA) (V : QuasiPolyVerifier) (g Λ : ℕ → ℕ)

/-- On a word that passes the length test, `log₂ |w| + 1 ≥ 2`. -/
private theorem two_le_of_lengthOk {w : List Bool} (h : lengthOk w = true) :
    2 ≤ Nat.log 2 w.length + 1 := by
  have h1 := of_decide_eq_true h
  have hz : (instOf w).length ≤ w.length :=
    (length_dropDelimited_le _).trans (length_dropDelimited_le _)
  have : 1 ≤ Nat.log 2 w.length := Nat.le_log_of_pow_le (by norm_num) (by omega)
  omega

/-- A word that does not pass the length test has certificate length zero. -/
private theorem certLength_of_not {w : List Bool} (h : ¬ lengthOk w = true) :
    (derandomizer M V g Λ).certLength w = 0 := by
  simp [TableDerandomizer.certLength, derandomizer, h]

/-- A word with at most one bit does not pass the length test. -/
private theorem not_lengthOk_of_length_le {w : List Bool} (h : w.length ≤ 1) :
    ¬ lengthOk w = true := fun hok => by
  have := two_le_of_lengthOk hok
  have : Nat.log 2 w.length = 0 := Nat.log_of_lt (by omega)
  omega

/-- **The certificates are quasi-polynomially long.** -/
private theorem exists_certLength_le :
    ∃ B' : ℕ, 1 ≤ B' ∧ ∀ w : List Bool,
      (derandomizer M V g Λ).certLength w + 1 ≤ 2 ^ (Nat.log 2 w.length + 1) ^ B' := by
  obtain ⟨B, hB⟩ := V.witnessLen_lt
  refine ⟨max (max M.k B + 1) 1 + 1, by omega, fun w => ?_⟩
  by_cases hok : lengthOk w = true
  · have hu := two_le_of_lengthOk hok
    set u := Nat.log 2 w.length + 1 with hu_def
    have hlog : ∀ y : List Bool, y.length ≤ w.length → Nat.log 2 y.length + 1 ≤ u :=
      fun y hy => Nat.add_le_add_right (Nat.log_mono_right hy) 1
    have hproof : QuasiPolyBound u (M.proofLen (instOf w).length) M.k := by
      have h1 := M.len_le (instOf w).length
      have h2 : (Nat.log 2 (instOf w).length + 1) ^ M.k ≤ u ^ M.k :=
        Nat.pow_le_pow_left
          (hlog _ ((length_dropDelimited_le _).trans (length_dropDelimited_le _))) _
      exact (le_trans (Nat.le_add_right _ _) h1).trans (Nat.pow_le_pow_right (by norm_num) h2)
    have htab : QuasiPolyBound u (2 ^ Nat.clog 2 (V.witnessLen (undelimit w))) B := by
      have h1 : V.witnessLen (undelimit w) ≤ 2 ^ u ^ B := by
        have h2 := hB (undelimit w)
        have h3 : (Nat.log 2 (undelimit w).length + 1) ^ B ≤ u ^ B :=
          Nat.pow_le_pow_left (hlog _ (length_undelimit_le w)) _
        have h4 := Nat.pow_le_pow_right (by norm_num : 0 < 2) h3
        omega
      exact Nat.pow_le_pow_right (by norm_num) (Nat.clog_le_of_le_pow h1)
    have := (hproof.add hu htab).add hu (QuasiPolyBound.const hu 1)
    simp only [TableDerandomizer.certLength, derandomizer, hok, ↓reduceIte]
    exact this
  · rw [certLength_of_not M V g Λ hok]
    exact Nat.one_le_two_pow

/-- A certificate of the right length makes the encoded pair quasi-polynomially long. -/
theorem quasiPolyBound_length_encWordCert {u B : ℕ} (hu : 2 ≤ u) (hB : 1 ≤ B) {w c : List Bool}
    (hw : w.length + 1 ≤ 2 ^ u) (hc : c.length + 1 ≤ 2 ^ u ^ B) :
    QuasiPolyBound u ((encWordCert (w, c)).length + 1) (B + 2) := by
  rw [length_encWordCert]
  have h1 : 2 ^ u ≤ 2 ^ u ^ B := Nat.pow_le_pow_right (by norm_num)
    (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ u) hB)
  have h2 : 1 ≤ 2 ^ u ^ B := Nat.one_le_two_pow
  have h3 : u ^ B + 3 ≤ u ^ (B + 2) := by
    have : 1 ≤ u ^ B := Nat.one_le_pow _ _ (by omega)
    have h4 : 4 ≤ u ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [Nat.mul_le_mul_left (u ^ B) h4]
  have h4 : 2 ^ (u ^ B + 3) = 8 * 2 ^ u ^ B := by rw [pow_add]; ring
  calc 2 * w.length + 1 + c.length + 1 ≤ 2 ^ (u ^ B + 3) := by omega
    _ ≤ 2 ^ u ^ (B + 2) := Nat.pow_le_pow_right (by norm_num) h3

/-- On a word that passes the length test, the check of the table and the enumeration of the seeds
take quasi-polynomial time. -/
private theorem exists_quasiPolyBound_run {TG : List Bool × List Bool → ℕ}
    {CG dG Cs Ds cΛ eΛ : ℕ} (B : ℕ) (hTGle : ∀ a, TG a ≤ CG * ((encWordCert a).length + 1) ^ dG)
    (hΛle : ∀ n, Λ n ≤ cΛ * (Nat.log 2 n + 1) ^ eΛ) :
    ∃ E : ℕ, ∀ w c : List Bool, 2 ≤ Nat.log 2 w.length + 1 → lengthOk w = true →
      c.length = (derandomizer M V g Λ).certLength w →
      QuasiPolyBound (Nat.log 2 w.length + 1) ((encWordCert (w, c)).length + 1) (B + 2) →
      QuasiPolyBound (Nat.log 2 w.length + 1)
        (TG (w, c) + V.time (undelimit w, ((derandomizer M V g Λ).table w c).take
            (V.witnessLen (undelimit w))) +
          Cs * 2 ^ (Ds * Λ (instOf w).length) * ((encWordCert (w, c)).length + 1) ^ Ds) E := by
  obtain ⟨CV, kV, hTV⟩ := V.time_le
  refine ⟨CG + (B + 2 + dG) + (kV + CV) + Cs + (eΛ + Ds * cΛ) + (B + 2 + Ds) + 10,
    fun w c hu2 hok hc hX => ?_⟩
  set A := derandomizer M V g Λ
  set u := Nat.log 2 w.length + 1 with hu_def
  have hlog : ∀ y : List Bool, y.length ≤ w.length → Nat.log 2 y.length + 1 ≤ u :=
    fun y hy => Nat.add_le_add_right (Nat.log_mono_right hy) 1
  -- the run of `V` on the witness in the table
  have hlenT : (A.table w c).length = 2 ^ A.tableBits w := A.length_table hok hc
  have hy : ((A.table w c).take (V.witnessLen (undelimit w))).length =
      V.witnessLen (undelimit w) := by
    rw [List.length_take, hlenT]
    exact Nat.min_eq_left (Nat.le_pow_clog (by norm_num) _)
  have tV : QuasiPolyBound u
      (V.time (undelimit w, (A.table w c).take (V.witnessLen (undelimit w)))) (kV + CV) := by
    refine QuasiPolyBound.of_le_mul hu2 ((hTV _ _ hy).trans (Nat.mul_le_mul_left _ ?_))
    exact Nat.pow_le_pow_right (by norm_num)
      (Nat.pow_le_pow_left (hlog _ (length_undelimit_le w)) _)
  have tG : QuasiPolyBound u (TG (w, c)) (max CG (B + 2 + dG) + 1) :=
    (hTGle (w, c)).trans ((QuasiPolyBound.const hu2 CG).mul hu2 (hX.pow hu2 dG))
  have hz : Λ (instOf w).length ≤ cΛ * u ^ eΛ :=
    (hΛle _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (hlog _ ((length_dropDelimited_le _).trans (length_dropDelimited_le _))) _))
  have t2a : QuasiPolyBound u (2 ^ (Ds * Λ (instOf w).length)) (eΛ + Ds * cΛ) := by
    have : Ds * Λ (instOf w).length ≤ Ds * cΛ * u ^ eΛ := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ hz
    exact Nat.pow_le_pow_right (by norm_num)
      (this.trans (Nat.mul_pow_le_pow_of_add_le hu2 (by omega)))
  have t2 := ((QuasiPolyBound.const hu2 Cs).mul hu2 t2a).mul hu2 (hX.pow hu2 Ds)
  exact QuasiPolyBound.mono hu2 ((tG.add hu2 tV).add hu2 t2) (by omega)

/-- **The verifier runs in quasi-polynomial time on certificates of the right length**, when `g`
and `Λ` are computable in unary in polynomial time, `Λ` dominates `g` and the logarithm of the
number of coins, and `Λ` is polylogarithmic. -/
private theorem exists_time_le (hg : ComputableInPolyTime g encUnary encUnary)
    (hΛ : ComputableInPolyTime Λ encUnary encUnary) (hΛS : ∀ n, g n ≤ Λ n)
    (hΛm : ∀ n, M.coinLen n ≤ 2 ^ Λ n) {cΛ eΛ : ℕ}
    (hΛle : ∀ n, Λ n ≤ cΛ * (Nat.log 2 n + 1) ^ eΛ) :
    ∃ (T' S' : List Bool × List Bool → ℕ),
      ComputableInO (fun a : List Bool × List Bool => (derandomizer M V g Λ).accepts a.1 a.2)
        encWordCert encBool T' S' ∧
      ∃ C k : ℕ, ∀ w c : List Bool, c.length = (derandomizer M V g Λ).certLength w →
        T' (w, c) ≤ C * 2 ^ (Nat.log 2 w.length + 1) ^ k := by
  set A := derandomizer M V g Λ
  have hp := computableInPolyTime_proofLen M V g Λ
  obtain ⟨TG, SG, CG, dG, hcheck, hTGle⟩ := A.exists_computableInO_check (ℓ := V.witnessLen)
    (fun _ _ => rfl) hp V.witnessLen_polyTime V.verify_computableInO
  obtain ⟨T', S', C, d, Cs, Ds, hO, hT'⟩ := A.exists_computableInO_accepts
    computableInPolyTime_lengthOk hcheck
    (A.computableInPolyTime_arthurOnCert hp (computableInPolyTime_test M V g Λ))
    (fun b σ => tableGeneratorList (min b.2 (2 ^ g (instOf b.1.1).length))
      (min b.2 (M.coinLen (instOf b.1.1).length)) (A.table b.1.1 b.1.2) σ)
    (computableInPolyTime_generator M V g Λ hg)
    (fun a σ _ => by
      simp only [A, TableDerandomizer.generator, derandomizer]
      rw [Nat.min_eq_right (Nat.pow_le_pow_right (by norm_num) (hΛS _)),
        Nat.min_eq_right (hΛm _)])
    (computableInPolyTime_seedBits M V g Λ hΛ)
  obtain ⟨B, hB1, hB⟩ := exists_certLength_le M V g Λ
  obtain ⟨E, hrun⟩ := exists_quasiPolyBound_run M V g Λ (Cs := Cs) (Ds := Ds) B hTGle hΛle
  set k := C + (B + 2 + d) + E + 20 with hk
  refine ⟨T', S', hO, C * 4 ^ d + 1, k, fun w c hc => ?_⟩
  have hT'' := hT' w c
  by_cases hu : Nat.log 2 w.length + 1 < 2
  · -- a word of at most one bit
    have hw1 : w.length ≤ 1 := by
      by_contra h
      have := Nat.log_pos (b := 2) (n := w.length) (by norm_num) (by omega)
      omega
    have hnot := not_lengthOk_of_length_le hw1
    have hc0 : c.length = 0 := by rw [hc, certLength_of_not M V g Λ hnot]
    have hX : (encWordCert (w, c)).length + 1 ≤ 4 := by
      rw [length_encWordCert]
      omega
    change T' (w, c) ≤ _ + if lengthOk w = true then _ else 0 at hT''
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, add_zero] at hT''
    have hX2 : ((encWordCert (w, c)).length + 1) ^ d ≤ 4 ^ d := Nat.pow_le_pow_left hX d
    calc T' (w, c) ≤ C * ((encWordCert (w, c)).length + 1) ^ d := hT''
      _ ≤ C * 4 ^ d := Nat.mul_le_mul_left _ hX2
      _ ≤ (C * 4 ^ d + 1) * 2 ^ (Nat.log 2 w.length + 1) ^ k := by
        have : 0 < 2 ^ (Nat.log 2 w.length + 1) ^ k := Nat.one_le_two_pow
        exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ this)
  · set u := Nat.log 2 w.length + 1 with hu_def
    have hu2 : 2 ≤ u := by omega
    have hw : w.length + 1 ≤ 2 ^ u := Nat.lt_pow_succ_log_self (by norm_num) _
    have hcB : c.length + 1 ≤ 2 ^ u ^ B := by rw [hc]; exact hB w
    have hX := quasiPolyBound_length_encWordCert hu2 hB1 hw hcB
    have t1 : QuasiPolyBound u (C * ((encWordCert (w, c)).length + 1) ^ d)
        (max C (B + 2 + d) + 1) :=
      (QuasiPolyBound.const hu2 C).mul hu2 (hX.pow hu2 d)
    have hbound : T' (w, c) ≤ 2 ^ u ^ k := by
      by_cases hok : lengthOk w = true
      · change T' (w, c) ≤ _ + if lengthOk w = true then _ else 0 at hT''
        simp only [hok, ↓reduceIte] at hT''
        exact hT''.trans (QuasiPolyBound.mono hu2
          (t1.add hu2 (hrun w c hu2 hok hc hX)) (by omega))
      · change T' (w, c) ≤ _ + if lengthOk w = true then _ else 0 at hT''
        simp only [hok, Bool.false_eq_true, ↓reduceIte, add_zero] at hT''
        exact hT''.trans (QuasiPolyBound.mono hu2 t1 (by omega))
    calc T' (w, c) ≤ 2 ^ u ^ k := hbound
      _ ≤ (C * 4 ^ d + 1) * 2 ^ u ^ k := Nat.le_mul_of_pos_left _ (by omega)

/-- **The quasi-polynomial derandomizing language is in `NQuasiP`.** Here `g` and `Λ` are
computable in unary in polynomial time, `Λ` dominates `g` and the logarithm of the number of coins
(so the generator, padded by `2 ^ Λ`, sees the whole test size and number of coins), and `Λ` is
bounded by a polynomial in `log₂ n`. -/
theorem language_mem_NQuasiP (hg : ComputableInPolyTime g encUnary encUnary)
    (hΛ : ComputableInPolyTime Λ encUnary encUnary) (hΛS : ∀ n, g n ≤ Λ n)
    (hΛm : ∀ n, M.coinLen n ≤ 2 ^ Λ n) {cΛ eΛ : ℕ}
    (hΛle : ∀ n, Λ n ≤ cΛ * (Nat.log 2 n + 1) ^ eΛ) :
    (derandomizer M V g Λ).language ∈ NQuasiP encBits := by
  obtain ⟨T', S', hO, C, k, hT'⟩ := exists_time_le M V g Λ hg hΛ hΛS hΛm hΛle
  obtain ⟨B, -, hB⟩ := exists_certLength_le M V g Λ
  let W : QuasiPolyVerifier :=
    { witnessLen := (derandomizer M V g Λ).certLength
      verify := fun a => (derandomizer M V g Λ).accepts a.1 a.2
      time := T'
      space := S'
      witnessLen_polyTime := (derandomizer M V g Λ).computableInPolyTime_certLength
        computableInPolyTime_lengthOk (computableInPolyTime_proofLen M V g Λ)
        (computableInPolyTime_tableBits M V g Λ)
      verify_computableInO := hO
      witnessLen_lt := ⟨B, hB⟩
      time_le := ⟨C, k, hT'⟩ }
  have h : (derandomizer M V g Λ).language = W.language :=
    Set.ext fun w => (W.mem_language_iff w).symm
  rw [h]
  exact W.language_mem_NQuasiP

end Cslib.Complexity.EasyWitness.QuasiPoly.Derandomizer
