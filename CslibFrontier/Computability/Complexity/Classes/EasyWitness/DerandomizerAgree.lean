/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.Derandomizer
import CslibFrontier.Foundations.Data.BitString.WordCount

/-!
# The derandomizing language agrees with Merlin–Arthur on hard tables

Let `w` be a word on which every truth table that passes the check of a derandomizer `A` has a
hard function. Then the Nisan–Wigderson generator of such a table fools Arthur's test of any proof,
by less than `1 / 6` (`Cslib.Crypto.PRG.NisanWigderson.exists_tableGenerator_fools`), and the
strict majority of the seeds gives the same answer as Arthur's two thirds
(`Cslib.Complexity.seedDecider_eq_of_boundedError`). So, if some table passes the check, `w` is in
the language of `A` exactly when Arthur accepts some proof with bounded error, provided that
otherwise he rejects every proof with bounded error
(`Cslib.Complexity.EasyWitness.TableDerandomizer.mem_language_iff`). The generator reads only the
first `tableSeedLength` bits of its seed, so enumerating more seed bits multiplies all counts by a
power of two.

## Main results

* `Cslib.Complexity.EasyWitness.TableDerandomizer.mem_language_iff`.
-/

open Turing Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean
  Cslib.Crypto.PRG.NisanWigderson Cslib.BitString Finset

public section

namespace Cslib.Complexity.EasyWitness.TableDerandomizer

variable (A : TableDerandomizer)

/-- The number of accepted coin strings of Arthur's test on the certificate `c`. -/
private theorem acceptCount_arthurOnCert (w c : List Bool) (π : BitString (A.proofLen w))
    (hπ : List.ofFn π = c.take (A.proofLen w)) (m : ℕ) :
    acceptCount (Function.uncurry (Function.uncurry A.arthurOnCert)) (w, c) m =
      #{r : Fin m → Bool | A.test w (List.ofFn π) (List.ofFn r) = true} := by
  simp only [acceptCount, Function.uncurry_apply_pair, arthurOnCert, ← hπ]

/-- Enumerating more seed bits than a test reads multiplies the count by a power of two, so the
fraction of accepted seeds is unchanged. -/
private theorem count_seeds_div {n sl : ℕ} (hle : sl ≤ n) (P : List Bool → Prop)
    [DecidablePred P] (hP : ∀ σ, P σ ↔ P (σ.take sl)) :
    (#{σ : Fin n → Bool | P (List.ofFn σ)} : ℝ) / 2 ^ n =
      #{σ : Fin sl → Bool | P (List.ofFn σ)} / 2 ^ sl := by
  have h1 : #{σ : Fin n → Bool | P (List.ofFn σ)} =
      #{σ : Fin n → Bool | P ((List.ofFn σ).take sl)} :=
    congrArg Finset.card (Finset.filter_congr fun σ _ => hP _)
  rw [h1, card_filter_take hle P]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_sub_cancel_left]
  push_cast
  have h3 : (2 : ℝ) ^ j ≠ 0 := by positivity
  rw [pow_add, mul_comm ((2 : ℝ) ^ sl) ((2 : ℝ) ^ j), mul_div_mul_left _ _ h3]

/-- **The vote of the seeds is Arthur's vote.** If the table in the certificate `c` has a hard
function, then the strict majority of Arthur's answers on the generated strings is `b` whenever
Arthur's test of the proof in `c` has bounded error towards `b`. -/
private theorem seedDecider_eq {cG : ℕ} (hfool : TableGeneratorFools cG)
    {w c : List Bool} (hok : A.domain w = true) (hc : c.length = A.certLength w)
    (hseed : tableSeedLength (A.tableBits w) (A.testSize w) (A.coinLen w) ≤ A.seedBits w)
    (hS : ∀ π : BitString (A.proofLen w),
      complexity interpretation (single fun r : BitString (A.coinLen w) =>
        A.test w (List.ofFn π) (List.ofFn r)) ≤ A.testSize w)
    (hhard : cG * (A.tableBits w + A.testSize w + A.coinLen w + 1) ^ cG <
      complexity interpretation (single (MCSP.tableFunction (A.tableBits w) (A.table w c))))
    (π : BitString (A.proofLen w)) (hπ : List.ofFn π = c.take (A.proofLen w)) (b : Bool)
    (htrue : b = true → 2 * 2 ^ A.coinLen w ≤
      3 * #{r : BitString (A.coinLen w) | A.test w (List.ofFn π) (List.ofFn r) = true})
    (hfalse : b = false → 3 * #{r : BitString (A.coinLen w) |
      A.test w (List.ofFn π) (List.ofFn r) = true} ≤ 2 ^ A.coinLen w) :
    seedDecider (Function.uncurry (Function.uncurry A.arthurOnCert))
      (Function.uncurry A.generator) (fun a => A.seedBits a.1) (w, c) = b := by
  classical
  have hT : (A.table w c).length = 2 ^ A.tableBits w := A.length_table hok hc
  have hlog : Nat.log 2 (A.table w c).length = A.tableBits w := by
    rw [hT, Nat.log_pow (by norm_num)]
  have hf := hfool (A.tableBits w) (A.testSize w) (A.coinLen w)
    (MCSP.tableFunction (A.tableBits w) (A.table w c)) hhard
    (fun r => A.test w (List.ofFn π) (List.ofFn r)) (hS π)
  refine seedDecider_eq_of_boundedError (m := A.coinLen w) ?_ ?_ _ _ ?_
  · intro hb
    rw [acceptCount_arthurOnCert A w c π hπ]
    exact htrue hb
  · intro hb
    rw [acceptCount_arthurOnCert A w c π hπ]
    exact hfalse hb
  · rw [acceptCount_arthurOnCert A w c π hπ]
    have hg : ∀ σ : List Bool, A.arthurOnCert w c (A.generator w c σ) = true ↔
        A.arthurOnCert w c (A.generator w c (σ.take (tableSeedLength (A.tableBits w)
          (A.testSize w) (A.coinLen w)))) = true := by
      intro σ
      have := tableGeneratorList_take (A.testSize w) (A.coinLen w) (A.table w c) σ
      rw [hlog] at this
      simp only [generator, this]
    have h1 := count_seeds_div hseed (fun σ => A.arthurOnCert w c (A.generator w c σ) = true) hg
    have e1 : #{σ : Fin (tableSeedLength (A.tableBits w) (A.testSize w) (A.coinLen w)) → Bool |
          A.arthurOnCert w c (A.generator w c (List.ofFn σ)) = true} =
        #{σ : Fin (tableSeedLength (A.tableBits w) (A.testSize w) (A.coinLen w)) → Bool |
          A.test w (List.ofFn π) (List.ofFn (tableGenerator (A.tableBits w) (A.testSize w)
            (A.coinLen w) (MCSP.tableFunction (A.tableBits w) (A.table w c)) σ)) = true} := by
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro σ _
      have := tableGeneratorList_eq (A.testSize w) (A.coinLen w) (A.table w c) hT (z := σ)
      simp only [arthurOnCert, generator, this, ← hπ]
    change |(#{σ : Fin (A.seedBits w) → Bool |
        A.arthurOnCert w c (A.generator w c (List.ofFn σ)) = true} : ℝ) /
        2 ^ A.seedBits w - (#{r : Fin (A.coinLen w) → Bool |
        A.test w (List.ofFn π) (List.ofFn r) = true} : ℝ) / 2 ^ A.coinLen w| < 1 / 6
    rw [h1, e1]
    exact hf

/-- **Agreement on a word with hard tables.** Let `w` be in the domain, with enough seed bits,
tests of at most `testSize w` gates, every table that passes the check hard for the generator, and
some table that passes it. If Arthur accepts some proof with bounded error when `P` holds, and
rejects every proof with bounded error when it does not, then `w` is in the language exactly when
`P` holds. -/
theorem mem_language_iff {cG : ℕ} (hfool : TableGeneratorFools cG)
    {w : List Bool} (hok : A.domain w = true)
    (hseed : tableSeedLength (A.tableBits w) (A.testSize w) (A.coinLen w) ≤ A.seedBits w)
    (hS : ∀ π : BitString (A.proofLen w),
      complexity interpretation (single fun r : BitString (A.coinLen w) =>
        A.test w (List.ofFn π) (List.ofFn r)) ≤ A.testSize w)
    (hhard : ∀ T : List Bool, T.length = 2 ^ A.tableBits w → A.check w T = true →
      cG * (A.tableBits w + A.testSize w + A.coinLen w + 1) ^ cG <
        complexity interpretation (single (MCSP.tableFunction (A.tableBits w) T)))
    (htable : ∃ T : List Bool, T.length = 2 ^ A.tableBits w ∧ A.check w T = true) {P : Prop}
    (hyes : P → ∃ π : BitString (A.proofLen w), 2 * 2 ^ A.coinLen w ≤
      3 * #{r : BitString (A.coinLen w) | A.test w (List.ofFn π) (List.ofFn r) = true})
    (hno : ¬ P → ∀ π : BitString (A.proofLen w), 3 * #{r : BitString (A.coinLen w) |
      A.test w (List.ofFn π) (List.ofFn r) = true} ≤ 2 ^ A.coinLen w) :
    w ∈ A.language ↔ P := by
  classical
  constructor
  · rintro ⟨c, hc, hacc⟩
    by_contra hP
    have hG : (A.domain w && A.check w (A.table w c)) = true := by
      by_contra hG
      simp only [accepts, hG, Bool.false_eq_true, ↓reduceIte] at hacc
    have hT := A.length_table hok hc
    have hlen : (c.take (A.proofLen w)).length = A.proofLen w := by
      have h1 : A.proofLen w ≤ c.length := by
        rw [hc]
        unfold certLength
        simp only [hok, ↓reduceIte]
        exact Nat.le_add_right _ _
      simp only [List.length_take]
      omega
    have hdec := A.seedDecider_eq hfool hok hc hseed hS
      (hhard _ hT (Bool.and_eq_true_iff.mp hG).2)
      (BitString.ofList (A.proofLen w) (c.take (A.proofLen w))) (BitString.ofFn_ofList hlen)
      false (fun h => absurd h (by simp)) (fun _ => hno hP _)
    simp only [accepts, hG, ↓reduceIte, hdec] at hacc
    exact absurd hacc (by simp)
  · intro hP
    obtain ⟨π, hπ⟩ := hyes hP
    obtain ⟨T, hTlen, hTchk⟩ := htable
    have hq : (List.ofFn π).length = A.proofLen w := List.length_ofFn
    have hc : (List.ofFn π ++ T).length = A.certLength w := by
      simp only [certLength, hok, ↓reduceIte, List.length_append, hq, hTlen]
    have htab : A.table w (List.ofFn π ++ T) = T := List.drop_left' hq
    have htake : (List.ofFn π ++ T).take (A.proofLen w) = List.ofFn π := List.take_left' hq
    have hG : (A.domain w && A.check w (A.table w (List.ofFn π ++ T))) = true := by
      rw [htab, hok, hTchk]
      rfl
    refine ⟨List.ofFn π ++ T, hc, ?_⟩
    have hdec := A.seedDecider_eq hfool hok hc hseed hS
      (hhard _ (by rw [htab]; exact hTlen) (by rw [htab]; exact hTchk)) π htake.symm true
      (fun _ => hπ) (fun h => absurd h (by simp))
    simp only [accepts, hG, ↓reduceIte, hdec]

end Cslib.Complexity.EasyWitness.TableDerandomizer
