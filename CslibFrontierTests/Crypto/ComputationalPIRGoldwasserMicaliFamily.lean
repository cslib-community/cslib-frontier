/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Protocols.PIR.Computational.GoldwasserMicaliFamily
import CslibFrontier.Crypto.Protocols.PIR.Computational.GoldwasserMicaliRecursiveFamily
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Growing Goldwasser–Micali Single-Server cPIR Families

External-module verification of `gmMatrixFamily`, `gmRecursiveFamily`, non-collapsing growing
`ChosenIndexAdversaryFamily` witnesses, joint correctness / communication / sublinearity /
honest-party efficiency witnesses at `N = 77`, and concrete positive/negative word-level answer
and reconstruction checks.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ComputationalPIRGoldwasserMicaliFamily

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.PIR.Computational Cslib.Probability
  Turing.MultiTapeTM

private def blumModulus77 : ModulusDesc where
  p := 7
  q := 11
  prime_p := by norm_num
  prime_q := by norm_num
  ne_pq := by decide
  two_lt_p := by decide
  two_lt_q := by decide

private theorem isBlumModulus_77 : IsBlumModulus blumModulus77.p blumModulus77.q :=
  ⟨⟨blumModulus77.prime_p, by decide⟩, ⟨blumModulus77.prime_q, by decide⟩, blumModulus77.ne_pq⟩

/-- Unconditional joint non-vacuity witness for the growing Goldwasser–Micali matrix family
(`N = 77`, side length `s n = n + 1`, database size `(n + 1) ^ 2`): perfect correctness, the
explicit communication bound, and full honest-party efficiency hold simultaneously. -/
example :
    let gen : ℕ → ProbComp ModulusDesc := fun _ => pure blumModulus77
    let P := gmMatrixFamily (GoldwasserMicali.blumKeyGen gen) (fun n => n + 1)
    P.IsCorrect ∧ P.HasCommBound (fun n => gmMatrixWireBound (n + 1) (n + 1) 4) ∧
      P.IsEfficient (fun n => encFinNat ((n + 1) ^ 2)) (fun n => encFinFn ((n + 1) ^ 2) encBool)
        (fun _ => encBool) := by
  intro gen P
  have hsupp : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d = blumModulus77 := by
    intro n d hd
    simpa [gen] using hd
  have hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q := by
    intro n d hd
    exact hsupp n d hd ▸ isBlumModulus_77
  have hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ 4 ∧ d.q.size ≤ 4 := by
    intro n d hd
    rw [hsupp n d hd]
    constructor <;> exact Nat.size_le.mpr (by decide)
  have hgen : IsPPTOn encUnary encModulusDesc gen := by
    simp only [gen]
    realize_ppt
  have hs : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary := by
    realize_ppt
  exact ⟨isCorrect_gmMatrixFamily_blum hblum _,
    hasCommBound_gmMatrixFamily_blum (sizeBound := fun _ => 4) hupper _,
    isEfficient_gmMatrixFamily (GoldwasserMicali.isPPTOn_blumKeyGen hgen) hs⟩

/-- Non-vacuity of adaptive chosen-index privacy over the growing index types
`Fin (recursiveSide m a n ^ (2 * m))`: a uniform strict-PPT adversary choosing the first and the
last index, which are distinct for every `n ≥ 1`. -/
example (m a : ℕ) (hm : 1 ≤ m) :
    ∃ A : ChosenIndexAdversaryFamily (fun n => Fin (recursiveSide m a n ^ (2 * m))),
      A.IsPPT (fun n => encFinNat (recursiveSide m a n ^ (2 * m))) ∧
      ∀ n, 1 ≤ n → ∀ c ∈ (ProbComp.eval (A.choose n)).support,
        let ((i₀, i₁), _) := c
        i₀ ≠ i₁ := by
  have hpos : ∀ n, 0 < recursiveSide m a n ^ (2 * m) := fun n =>
    Nat.pow_pos (Nat.pow_pos (Nat.succ_pos n))
  refine ⟨{ choose := fun n => pure ((⟨0, hpos n⟩,
              ⟨recursiveSide m a n ^ (2 * m) - 1, Nat.sub_lt (hpos n) Nat.one_pos⟩), [])
            guess := fun _ _ q => pure (q.headD false) }, ⟨?_, ?_⟩, ?_⟩
  · unfold Encryption.encChoiceOut
    have hpure : ∀ n, ((fun ((i₀, i₁), st) =>
          ((encFinNat (recursiveSide m a n ^ (2 * m)) i₀,
            encFinNat (recursiveSide m a n ^ (2 * m)) i₁), st)) <$>
        (pure ((⟨0, hpos n⟩, ⟨recursiveSide m a n ^ (2 * m) - 1,
          Nat.sub_lt (hpos n) Nat.one_pos⟩), []) :
          ProbComp ((Fin (recursiveSide m a n ^ (2 * m)) ×
            Fin (recursiveSide m a n ^ (2 * m))) × List Bool))) =
        pure ((encNat 0, encNat (recursiveSide m a n ^ (2 * m) - 1)), []) := fun _ => rfl
    simp only [hpure]
    have _ := computableInPolyTime_recursiveSide m a
    realize_ppt
  · unfold Encryption.encGuessInput
    realize_ppt
  · intro n hn c hc
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hc
    subst hc
    simp only [ne_eq, Fin.mk.injEq]
    have h2 : 2 ≤ recursiveSide m a n := by
      unfold recursiveSide
      calc 2 ≤ n + 1 := by omega
        _ ≤ (n + 1) ^ (2 * m * a + 1) := Nat.le_self_pow (by omega) _
    have : 2 ≤ recursiveSide m a n ^ (2 * m) :=
      h2.trans (Nat.le_self_pow (by omega) _)
    omega

/-- Unconditional joint non-vacuity witness for the asymptotic recursive Goldwasser–Micali family
(`N = 77`, `m = 2`, `a = 1`, `C = 4`, database size `recursiveSide 2 1 n ^ 4`): perfect
correctness, the explicit communication bound, strictly sublinear `O(N ^ (1 / 2))` communication,
eventual strict sublinearity `B n < N n`, and full honest-party efficiency hold simultaneously. -/
example :
    let gen : ℕ → ProbComp ModulusDesc := fun _ => pure blumModulus77
    let P := gmRecursiveFamily (GoldwasserMicali.blumKeyGen gen) (2 * 2) (recursiveSide 2 1)
    let B := fun n => gmRecursiveWireBound (2 * 2) (recursiveSide 2 1 n) (4 * (n + 1) ^ 1)
    P.IsCorrect ∧ P.HasCommBound B ∧
      (fun n => (B n : ℝ)) =O[Filter.atTop]
        (fun n => (((recursiveSide 2 1 n ^ (2 * 2) : ℕ) : ℝ)) ^ (1 / ((2 : ℕ) : ℝ))) ∧
      (∀ᶠ n in Filter.atTop, B n < recursiveSide 2 1 n ^ (2 * 2)) ∧
      P.IsEfficient (fun n => encFinNat (recursiveSide 2 1 n ^ (2 * 2)))
        (fun n => encFinFn (recursiveSide 2 1 n ^ (2 * 2)) encBool) (fun _ => encBool) := by
  intro gen P B
  have hsupp : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d = blumModulus77 := by
    intro n d hd
    simpa [gen] using hd
  have hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q := by
    intro n d hd
    exact hsupp n d hd ▸ isBlumModulus_77
  have hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ 4 * (n + 1) ^ 1 ∧ d.q.size ≤ 4 * (n + 1) ^ 1 := by
    intro n d hd
    rw [hsupp n d hd]
    have h4 : 4 ≤ 4 * (n + 1) ^ 1 := by simp
    constructor <;> exact (Nat.size_le.mpr (by decide)).trans h4
  have hgen : IsPPTOn encUnary encModulusDesc gen := by
    simp only [gen]
    realize_ppt
  exact ⟨isCorrect_gmRecursiveFamily_blum hblum _ _,
    hasCommBound_gmRecursiveFamily_blum hupper _ _,
    gmRecursiveWireBound_isBigO (by decide) fun _ => le_rfl,
    eventually_gmRecursiveWireBound_lt (by decide) fun _ => le_rfl,
    isEfficient_gmRecursiveFamily (GoldwasserMicali.isPPTOn_blumKeyGen hgen) _
      (computableInPolyTime_recursiveSide 2 1)⟩

/-- Concrete positive and negative word-level execution check on `N = 77 = 7 * 11` (`z = 76`,
Blum non-residue) over a `2 × 2` database `[false, true, true, false]` with column-1 query
`[enc 0 = 1, enc 1 = 76]`: `gmMatrixAnswerWord` produces `[76, 1]` and `gmMatrixReconstructWord`
recovers `true` for row 0 (`j = 1`) and `false` (distinct from row 0's bit) for row 1 (`j = 3`). -/
example :
    let sk := encProd encNat encNat (7, 11)
    let pk := encProd encNat encNat (77, 76)
    let q := encProd encBits encBits (pk, encList encBits [encNat 1, encNat 76])
    let ans := gmMatrixAnswerWord 2 [false, true, true, false] q
    ans = encList encBits [encNat 76, encNat 1] ∧
      gmMatrixReconstructWord 2 1 sk ans = true ∧
      gmMatrixReconstructWord 2 3 sk ans = false := by
  intro sk pk q ans
  have hans : ans = encList encBits [encNat 76, encNat 1] := by
    simp only [ans, q, pk, gmMatrixAnswerWord, undelimit_encProd, dropDelimited_encProd,
      encBits_apply, frames_encList, List.map_cons, List.map_nil, ofBits_encNat]
    rfl
  let k := GoldwasserMicali.KeyDesc.ofBlum blumModulus77 isBlumModulus_77
  have hp : k.p = 7 := rfl
  have hq : k.q = 11 := rfl
  have hmod : k.modulus = 77 := rfl
  have hz : k.z = 76 := rfl
  refine ⟨hans, ?_, ?_⟩
  · have h76 : GoldwasserMicali.ciphertext k.modulus k.z true 1 = 76 := by
      simp [GoldwasserMicali.ciphertext, hmod, hz, powMod_of_ne_zero]
    have hdec := k.decryptNat_ciphertext (r := 1) (by decide) true
    rw [h76, hp, hq] at hdec
    simpa only [gmMatrixReconstructWord, sk, hans, frames_encList, List.map_cons, List.map_nil,
      encBits_apply, show 1 / 2 = 0 from rfl, List.getD_cons_zero,
      GoldwasserMicali.decrypt_encProd] using hdec
  · have h1 : GoldwasserMicali.ciphertext k.modulus k.z false 1 = 1 := by
      simp [GoldwasserMicali.ciphertext, hmod, powMod_of_ne_zero]
    have hdec := k.decryptNat_ciphertext (r := 1) (by decide) false
    rw [h1, hp, hq] at hdec
    simpa only [gmMatrixReconstructWord, sk, hans, frames_encList, List.map_cons, List.map_nil,
      encBits_apply, show 3 / 2 = 1 from rfl, List.getD_cons_succ, List.getD_cons_zero,
      GoldwasserMicali.decrypt_encProd] using hdec

end CslibFrontierTests.Crypto.ComputationalPIRGoldwasserMicaliFamily
