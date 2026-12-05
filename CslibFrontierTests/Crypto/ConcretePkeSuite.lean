/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.CramerShoup.Concrete
import CslibFrontier.Crypto.Computational.GoldwasserMicali.Concrete
import CslibFrontier.Crypto.Computational.Paillier.Concrete
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontierTests.Crypto.PrimeOrderGroupFixture

/-!
# Concrete security tests for Cramer–Shoup, Paillier, and Goldwasser–Micali

Regression tests for `CslibFrontier.Crypto.Computational.Encryption.StageTime`,
`CslibFrontier.Crypto.Computational.GoldwasserMicali.Concrete`,
`CslibFrontier.Crypto.Computational.Paillier.Concrete`, and
`CslibFrontier.Crypto.Computational.CramerShoup.Concrete`:

1. Explicit `StageTime`, `gluePoly`, `seqTime`, `twoStageWrapperTime`, and scalar threshold
   arithmetic checks.
2. Checked concrete admitted-adversary instantiations of the finite IND-CPA transfers
   (`GoldwasserMicali.indcpaWithin_textbookGoldwasserMicali`,
   `GoldwasserMicali.indcpaWithin_upTo_textbookGoldwasserMicali`, `Paillier.indcpaWithin_paillier`,
   `Paillier.indcpaWithin_upTo_paillier`) — covering both constant adversaries and genuine
   ciphertext-reading adversaries (`gmFirstBitAdv`, `paillierFirstBitAdv`) whose stage-2 step
   profiles satisfy `∀ m, m ≤ T.guess m` under separate `(tChoose, tGuess)` budgets — and of the
   Cramer–Shoup conditional reduction transfer
   (`PrimeOrderGroupFamily.indcca2Within_cramerShoup_of_reduction_le`), including proved input
   length coverage for `maxLen` under bounded prime bit lengths. Every test docstring explicitly
   separates instantiated objects from still-assumed hardness/setup hypotheses.
3. Genuine finite concrete non-vacuity checks showing that `WithinDCRTime`, `WithinQRTime`, and
   `PrimeOrderGroupFamily.WithinDDHProfile` reject sub-constant concrete error functions on fixed
   parameters via explicit polynomial-time distinguishers (`isOneDistinguisher` and
   `PrimeOrderGroupFixture.identityTest`).
-/

namespace CslibFrontierTests.Crypto.ConcretePkeSuite

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Stage-time arithmetic checks -/

theorem gluePoly_two_one_three : gluePoly 2 1 3 = 8 := rfl

theorem seqTime_id_id_three : seqTime (fun m => m) (fun m => m) 3 = 13 := rfl

theorem stepEnvelope_const_five : stepEnvelope (fun _ => 5) 7 = 5 := stepEnvelope_const 5 7

theorem twoStageWrapperTime_one_one_zero :
    twoStageWrapperTime 1 1 { choose := fun _ => 0, guess := fun _ => 0 } 0 = 224 := by
  simp only [twoStageWrapperTime, callTime, seqTime, stepEnvelope_const, gluePoly]
  decide

theorem stage_lens_one_one_zero : stageChooseLen 1 1 0 = 1 ∧ stageGuessLen 1 1 0 0 = 17 := by
  simp only [stageChooseLen, stageGuessLen, callTime, stepEnvelope_const, gluePoly]
  decide

/-! ### Constant-output machine step bounds -/

private theorem exists_const_computesInTimeOn {α β : Type} (input : α ↪ List Bool)
    (output : β ↪ List Bool) (b : β) :
    ∃ t : ℕ, ComputesInTimeOn input output (fun _ => t) (fun _ => pure b) := by
  obtain ⟨t, h⟩ := Turing.MultiTapeTM.computableInTimeAndSpace_of_const (encIn := input)
    (encOut := output) b
  exact ⟨t, h.computesInTimeOn⟩

/-! ### Goldwasser–Micali checked admitted-adversary instantiations -/

/-- Constant-output single-bit IND-CPA adversary (`choose` outputs `(false, true)` and empty
state; `guess` outputs `false`). -/
private noncomputable def gmConstAdv : Encryption.Adversary where
  choose _ _ := pure ((false, true), [])
  guess _ _ _ := pure false

private theorem exists_const_withinStageTime_gmConstAdv :
    ∃ t₁ t₂ : ℕ, ∀ n, WithinStageTime encBool n
      { choose := fun _ => t₁, guess := fun _ => t₂ } gmConstAdv := by
  obtain ⟨t₁, ht₁⟩ := exists_const_computesInTimeOn (encProd encUnary encBits)
    (encChoiceOut encBool) ((false, true), [])
  obtain ⟨t₂, ht₂⟩ := exists_const_computesInTimeOn encGuessInput encBool false
  exact ⟨t₁, t₂, fun _ => ⟨ht₁, ht₂⟩⟩

/-- **Instantiated finite Goldwasser–Micali transfer (`StageTime` profile).**
- **Instantiated:** concrete adversary `gmConstAdv` and certified constant step profile
  `{ choose := fun _ => t₁, guess := fun _ => t₂ }` satisfying `WithinStageTime`.
- **Assumed:** prime-size lower bound `hsize` on `gen` and concrete QR bound `hQR`. -/
theorem goldwasserMicali_constAdv_transfer {gen : ℕ → ProbComp ModulusDesc}
    {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n)
      GoldwasserMicali.WithinQRTime ε) :
    ∃ c d t₁ t₂ : ℕ, ∀ n : ℕ, Game.advantage
      (ProbComp.eval (Encryption.game (GoldwasserMicali.textbookKeyGen gen)
        GoldwasserMicali.encrypt gmConstAdv false n))
      (ProbComp.eval (Encryption.game (GoldwasserMicali.textbookKeyGen gen)
        GoldwasserMicali.encrypt gmConstAdv true n)) ≤
      2 * ε n (twoStageWrapperTime c d { choose := fun _ => t₁, guess := fun _ => t₂ }) +
        12 / 2 ^ n := by
  obtain ⟨t₁, t₂, hT⟩ := exists_const_withinStageTime_gmConstAdv
  obtain ⟨c, d, hbound⟩ := GoldwasserMicali.indcpaWithin_textbookGoldwasserMicali hsize hQR
  exact ⟨c, d, t₁, t₂, fun n => hbound n _ gmConstAdv (hT n)⟩

private theorem length_encNat_le_of_size {x M : ℕ} (hx : x.size ≤ M) :
    (encNat x).length ≤ M := by
  simpa only [encNat_apply, ← Nat.size_eq_bits_len] using hx

/-- Encoded QR challenge length `(encQRInput (n, d.p * d.q, y)).length` is covered by
`2 * n + 6 * M + 4` whenever both primes have at most `M` bits and `y < d.p * d.q`. -/
theorem length_encQRInput_le {n : ℕ} {d : ModulusDesc} {y M : ℕ}
    (hp : d.p.size ≤ M) (hq : d.q.size ≤ M) (hy : y < d.p * d.q) :
    (encQRInput (n, d.p * d.q, y)).length ≤ 2 * n + 6 * M + 4 := by
  have hNlen : (encNat (d.p * d.q)).length ≤ 2 * M :=
    length_encNat_le_of_size ((Nat.size_mul_le d.p d.q).trans (by omega))
  have hylen : (encNat y).length ≤ 2 * M :=
    length_encNat_le_of_size ((Nat.size_le_size (le_of_lt hy)).trans
      ((Nat.size_mul_le d.p d.q).trans (by omega)))
  enc_len [encQRInput, encModulusChallengeInput]

/-- **Instantiated finite scalar Goldwasser–Micali transfer (`WithinStageTimeUpTo`).**
- **Instantiated:** concrete adversary `gmConstAdv`, concrete separate stage budgets `(t₁, t₂)`
  satisfying `WithinStageTimeUpTo` for all `n`, and explicit length cap
  `maxLen n := 2 * n + 6 * b n + 4` verified (`length_encQRInput_le`) to cover every supported
  QR tuple `(n, d.p * d.q, y)`.
- **Assumed:** prime-size bounds `hsize`, `hupper` on `gen` and scalar QR bound `hQR` up to
  `maxLen n`. -/
theorem goldwasserMicali_upTo_constAdv_transfer (b : ℕ → ℕ)
    {gen : ℕ → ProbComp ModulusDesc} {ε : ℕ → ℕ → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ b n ∧ d.q.size ≤ b n)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun n t D => WithinStepProfileUpTo encQRInput encBool
        (fun k => 2 * k + 6 * b k + 4) n t (fun x => D x.1 x.2)) ε) :
    (∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ y < d.p * d.q,
      (encQRInput (n, d.p * d.q, y)).length ≤ 2 * n + 6 * b n + 4) ∧
    ∃ c d t₁ t₂ : ℕ, ∀ n : ℕ, Game.advantage
      (ProbComp.eval (Encryption.game (GoldwasserMicali.textbookKeyGen gen)
        GoldwasserMicali.encrypt gmConstAdv false n))
      (ProbComp.eval (Encryption.game (GoldwasserMicali.textbookKeyGen gen)
        GoldwasserMicali.encrypt gmConstAdv true n)) ≤
      2 * ε n (twoStageWrapperTime c d { choose := fun _ => t₁, guess := fun _ => t₂ }
        (2 * n + 6 * b n + 4)) + 12 / 2 ^ n := by
  refine ⟨fun n d hd y hy => length_encQRInput_le (hupper n d hd).1 (hupper n d hd).2 hy, ?_⟩
  obtain ⟨t₁, t₂, hT⟩ := exists_const_withinStageTime_gmConstAdv
  obtain ⟨c, d, hbound⟩ := GoldwasserMicali.indcpaWithin_upTo_textbookGoldwasserMicali hsize hQR
  refine ⟨c, d, t₁, t₂, fun n => hbound n (t₁, t₂) gmConstAdv ?_⟩
  exact ⟨{ choose := fun _ => t₁, guess := fun _ => t₂ },
    fun _ _ => le_rfl, fun _ _ => le_rfl, hT n⟩

/-! ### Paillier checked admitted-adversary instantiations -/

/-- Constant-output `ℕ`-message IND-CPA adversary (`choose` outputs `(0, 1)` and empty state;
`guess` outputs `false`). -/
private noncomputable def paillierConstAdv : Encryption.AdversaryOf ℕ where
  choose _ _ := pure ((0, 1), [])
  guess _ _ _ := pure false

private theorem exists_const_withinStageTime_paillierConstAdv :
    ∃ t₁ t₂ : ℕ, ∀ n, WithinStageTime encNat n
      { choose := fun _ => t₁, guess := fun _ => t₂ } paillierConstAdv := by
  obtain ⟨t₁, ht₁⟩ := exists_const_computesInTimeOn (encProd encUnary encBits)
    (encChoiceOut encNat) ((0, 1), [])
  obtain ⟨t₂, ht₂⟩ := exists_const_computesInTimeOn encGuessInput encBool false
  exact ⟨t₁, t₂, fun _ => ⟨ht₁, ht₂⟩⟩

/-- **Instantiated finite Paillier transfer (`StageTime` profile).**
- **Instantiated:** concrete adversary `paillierConstAdv` and certified constant step profile
  `{ choose := fun _ => t₁, guess := fun _ => t₂ }` satisfying `WithinStageTime`.
- **Assumed:** prime-size lower bound `hsize` on `gen` and concrete DCR bound `hDCR`. -/
theorem paillier_constAdv_transfer {gen : ℕ → ProbComp BalancedModulus.Desc}
    {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (gen n))
      (dcrRandomGame fun n => ProbComp.eval (gen n)) Paillier.WithinDCRTime ε) :
    ∃ c d t₁ t₂ : ℕ, ∀ n : ℕ, Game.advantage
      (ProbComp.eval (Encryption.gameOn Paillier.validMessages (Paillier.keyGen gen)
        Paillier.encrypt paillierConstAdv false n))
      (ProbComp.eval (Encryption.gameOn Paillier.validMessages (Paillier.keyGen gen)
        Paillier.encrypt paillierConstAdv true n)) ≤
      2 * ε n (twoStageWrapperTime c d { choose := fun _ => t₁, guess := fun _ => t₂ }) +
        10 / 2 ^ n := by
  obtain ⟨t₁, t₂, hT⟩ := exists_const_withinStageTime_paillierConstAdv
  obtain ⟨c, d, hbound⟩ := Paillier.indcpaWithin_paillier hsize hDCR
  exact ⟨c, d, t₁, t₂, fun n => hbound n _ paillierConstAdv (hT n)⟩

/-- Encoded DCR challenge length `(encModulusChallengeInput (n, d.modulus, y)).length` is covered
by `2 * n + 8 * M + 4` whenever both primes have at most `M` bits and `y < d.modulus ^ 2`. -/
theorem length_encModulusChallengeInput_dcr_le {n : ℕ} {d : BalancedModulus.Desc} {y M : ℕ}
    (hp : d.p.size ≤ M) (hq : d.q.size ≤ M) (hy : y < d.modulus ^ 2) :
    (encModulusChallengeInput (n, d.modulus, y)).length ≤ 2 * n + 8 * M + 4 := by
  have hNsize : d.modulus.size ≤ 2 * M := (Nat.size_mul_le d.p d.q).trans (by omega)
  have hNlen : (encNat d.modulus).length ≤ 2 * M := length_encNat_le_of_size hNsize
  have hy2 : y.size ≤ (d.modulus * d.modulus).size := by
    rw [← sq]
    exact Nat.size_le_size (le_of_lt hy)
  have hylen : (encNat y).length ≤ 4 * M :=
    length_encNat_le_of_size (hy2.trans ((Nat.size_mul_le d.modulus d.modulus).trans (by omega)))
  enc_len [encModulusChallengeInput]

/-- **Instantiated finite scalar Paillier transfer (`WithinStageTimeUpTo`).**
- **Instantiated:** concrete adversary `paillierConstAdv`, concrete separate stage budgets
  `(t₁, t₂)` satisfying `WithinStageTimeUpTo` for all `n`, and explicit length cap
  `maxLen n := 2 * n + 8 * b n + 4` verified (`length_encModulusChallengeInput_dcr_le`) to cover
  every supported DCR tuple `(n, d.modulus, y)`.
- **Assumed:** prime-size bounds `hsize`, `hupper` on `gen` and scalar DCR bound `hDCR` up to
  `maxLen n`. -/
theorem paillier_upTo_constAdv_transfer (b : ℕ → ℕ)
    {gen : ℕ → ProbComp BalancedModulus.Desc} {ε : ℕ → ℕ → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ b n ∧ d.q.size ≤ b n)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (gen n))
      (dcrRandomGame fun n => ProbComp.eval (gen n))
      (fun n t D => WithinStepProfileUpTo encModulusChallengeInput encBool
        (fun k => 2 * k + 8 * b k + 4) n t (fun x => D x.1 x.2)) ε) :
    (∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ y < d.modulus ^ 2,
      (encModulusChallengeInput (n, d.modulus, y)).length ≤ 2 * n + 8 * b n + 4) ∧
    ∃ c d t₁ t₂ : ℕ, ∀ n : ℕ, Game.advantage
      (ProbComp.eval (Encryption.gameOn Paillier.validMessages (Paillier.keyGen gen)
        Paillier.encrypt paillierConstAdv false n))
      (ProbComp.eval (Encryption.gameOn Paillier.validMessages (Paillier.keyGen gen)
        Paillier.encrypt paillierConstAdv true n)) ≤
      2 * ε n (twoStageWrapperTime c d { choose := fun _ => t₁, guess := fun _ => t₂ }
        (2 * n + 8 * b n + 4)) + 10 / 2 ^ n := by
  refine ⟨fun n d hd y hy =>
    length_encModulusChallengeInput_dcr_le (hupper n d hd).1 (hupper n d hd).2 hy, ?_⟩
  obtain ⟨t₁, t₂, hT⟩ := exists_const_withinStageTime_paillierConstAdv
  obtain ⟨c, d, hbound⟩ := Paillier.indcpaWithin_upTo_paillier hsize hDCR
  refine ⟨c, d, t₁, t₂, fun n => hbound n (t₁, t₂) paillierConstAdv ?_⟩
  exact ⟨{ choose := fun _ => t₁, guess := fun _ => t₂ },
    fun _ _ => le_rfl, fun _ _ => le_rfl, hT n⟩

/-! ### Ciphertext-reading adversary instantiations with separate `(tChoose, tGuess)` budgets -/

private theorem exists_firstBit_guess_stepProfile :
    ∃ T₂ : ℕ → ℕ, Monotone T₂ ∧ (∀ m, m ≤ T₂ m) ∧ PolynomiallyBounded T₂ ∧
      ComputesInTimeOn encGuessInput encBool (fun x => T₂ (encGuessInput x).length)
        (fun x => pure (x.2.2.headD false)) := by
  have hguess : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.2.headD false)
      encGuessInput encBool := by
    polytime
  obtain ⟨t₂, ⟨T₀, hT₀, hle₀⟩, hc₂⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hguess.isPPTOn
  obtain ⟨c₂, d₂, -, -, hglue⟩ := exists_le_gluePoly hT₀
  refine ⟨fun m => gluePoly c₂ d₂ m + m, fun _ _ h =>
      add_le_add (gluePoly_mono le_rfl le_rfl h) h,
    fun _ => Nat.le_add_left _ _,
    (polynomiallyBounded_gluePoly c₂ d₂).add PolynomiallyBounded.id, ?_⟩
  exact hc₂.mono fun x => (hle₀ x).trans ((hglue _).trans (Nat.le_add_right _ _))

/-- Ciphertext-reading Goldwasser–Micali adversary (`choose` outputs `(false, true)`; `guess`
reads and returns the leading bit `ct.headD false` of the challenge ciphertext). -/
private noncomputable def gmFirstBitAdv : Encryption.Adversary where
  choose _ _ := pure ((false, true), [])
  guess _ _ ct := pure (ct.headD false)

/-- Ciphertext-reading Paillier adversary (`choose` outputs `(0, 1)`; `guess` reads and returns
the leading bit `ct.headD false` of the challenge ciphertext). -/
private noncomputable def paillierFirstBitAdv : Encryption.AdversaryOf ℕ where
  choose _ _ := pure ((0, 1), [])
  guess _ _ ct := pure (ct.headD false)

theorem gmFirstBitAdv_reads_ciphertext (n : ℕ) (st : List Bool) :
    gmFirstBitAdv.guess n st [false] = pure false ∧
    gmFirstBitAdv.guess n st [true] = pure true :=
  ⟨rfl, rfl⟩

/-- **Instantiated finite scalar Goldwasser–Micali transfer on ciphertext-reading
`gmFirstBitAdv` (`WithinStageTimeUpTo`).**
- **Instantiated:** non-constant ciphertext-reading adversary `gmFirstBitAdv`, certified monotone
  guess profile `T₂` with `∀ m, m ≤ T₂ m`, explicit separate stage budgets `(tChoose, tGuess n)`
  with `tGuess n := T₂ (stageGuessLen c d tChoose (2 * n + 6 * b n + 4))`, proved admission
  `WithinStageTimeUpTo` for all `n`, and input-length cap `maxLen n := 2 * n + 6 * b n + 4`.
- **Assumed:** prime-size bounds `hsize`, `hupper` on `gen` and scalar QR bound `hQR` up to
  `maxLen n`. -/
theorem goldwasserMicali_upTo_firstBitAdv_transfer (b : ℕ → ℕ)
    {gen : ℕ → ProbComp ModulusDesc} {ε : ℕ → ℕ → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ b n ∧ d.q.size ≤ b n)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun n t D => WithinStepProfileUpTo encQRInput encBool
        (fun k => 2 * k + 6 * b k + 4) n t (fun x => D x.1 x.2)) ε) :
    (∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ y < d.p * d.q,
      (encQRInput (n, d.p * d.q, y)).length ≤ 2 * n + 6 * b n + 4) ∧
    ∃ (c d tChoose : ℕ) (tGuess : ℕ → ℕ) (T₂ : ℕ → ℕ),
      (∀ m, m ≤ T₂ m) ∧
      PolynomiallyBounded T₂ ∧
      (∀ n, tGuess n = T₂ (stageGuessLen c d tChoose (2 * n + 6 * b n + 4))) ∧
      (∀ n, WithinStageTimeUpTo encBool
        (fun k => stageChooseLen c d (2 * k + 6 * b k + 4))
        (fun k t => stageGuessLen c d t (2 * k + 6 * b k + 4))
        n (tChoose, tGuess n) gmFirstBitAdv) ∧
      (∀ n, Game.advantage
        (ProbComp.eval (Encryption.game (GoldwasserMicali.textbookKeyGen gen)
          GoldwasserMicali.encrypt gmFirstBitAdv false n))
        (ProbComp.eval (Encryption.game (GoldwasserMicali.textbookKeyGen gen)
          GoldwasserMicali.encrypt gmFirstBitAdv true n)) ≤
        2 * ε n (twoStageWrapperTime c d
          { choose := fun _ => tChoose, guess := fun _ => tGuess n }
          (2 * n + 6 * b n + 4)) + 12 / 2 ^ n) := by
  obtain ⟨tChoose, htChoose⟩ := exists_const_computesInTimeOn (encProd encUnary encBits)
    (encChoiceOut encBool) ((false, true), [])
  obtain ⟨T₂, hT₂mono, hT₂ge, hT₂poly, htGuess⟩ := exists_firstBit_guess_stepProfile
  obtain ⟨c, d, hbound⟩ := GoldwasserMicali.indcpaWithin_upTo_textbookGoldwasserMicali hsize hQR
  let tGuess : ℕ → ℕ := fun n => T₂ (stageGuessLen c d tChoose (2 * n + 6 * b n + 4))
  have hadm : ∀ n, WithinStageTimeUpTo encBool
      (fun k => stageChooseLen c d (2 * k + 6 * b k + 4))
      (fun k t => stageGuessLen c d t (2 * k + 6 * b k + 4))
      n (tChoose, tGuess n) gmFirstBitAdv := fun n =>
    ⟨{ choose := fun _ => tChoose, guess := T₂ }, fun _ _ => le_rfl,
      fun m hm => hT₂mono hm, ⟨htChoose, htGuess⟩⟩
  exact ⟨fun n d hd y hy => length_encQRInput_le (hupper n d hd).1 (hupper n d hd).2 hy,
    c, d, tChoose, tGuess, T₂, hT₂ge, hT₂poly, fun _ => rfl, hadm,
    fun n => hbound n (tChoose, tGuess n) gmFirstBitAdv (hadm n)⟩

/-- **Instantiated finite scalar Paillier transfer on ciphertext-reading `paillierFirstBitAdv`
(`WithinStageTimeUpTo`).**
- **Instantiated:** non-constant ciphertext-reading adversary `paillierFirstBitAdv`, certified
  monotone guess profile `T₂` with `∀ m, m ≤ T₂ m`, explicit separate stage budgets
  `(tChoose, tGuess n)` with `tGuess n := T₂ (stageGuessLen c d tChoose (2 * n + 8 * b n + 4))`,
  proved admission `WithinStageTimeUpTo` for all `n`, and input-length cap
  `maxLen n := 2 * n + 8 * b n + 4`.
- **Assumed:** prime-size bounds `hsize`, `hupper` on `gen` and scalar DCR bound `hDCR` up to
  `maxLen n`. -/
theorem paillier_upTo_firstBitAdv_transfer (b : ℕ → ℕ)
    {gen : ℕ → ProbComp BalancedModulus.Desc} {ε : ℕ → ℕ → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ b n ∧ d.q.size ≤ b n)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (gen n))
      (dcrRandomGame fun n => ProbComp.eval (gen n))
      (fun n t D => WithinStepProfileUpTo encModulusChallengeInput encBool
        (fun k => 2 * k + 8 * b k + 4) n t (fun x => D x.1 x.2)) ε) :
    (∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ y < d.modulus ^ 2,
      (encModulusChallengeInput (n, d.modulus, y)).length ≤ 2 * n + 8 * b n + 4) ∧
    ∃ (c d tChoose : ℕ) (tGuess : ℕ → ℕ) (T₂ : ℕ → ℕ),
      (∀ m, m ≤ T₂ m) ∧
      PolynomiallyBounded T₂ ∧
      (∀ n, tGuess n = T₂ (stageGuessLen c d tChoose (2 * n + 8 * b n + 4))) ∧
      (∀ n, WithinStageTimeUpTo encNat
        (fun k => stageChooseLen c d (2 * k + 8 * b k + 4))
        (fun k t => stageGuessLen c d t (2 * k + 8 * b k + 4))
        n (tChoose, tGuess n) paillierFirstBitAdv) ∧
      (∀ n, Game.advantage
        (ProbComp.eval (Encryption.gameOn Paillier.validMessages (Paillier.keyGen gen)
          Paillier.encrypt paillierFirstBitAdv false n))
        (ProbComp.eval (Encryption.gameOn Paillier.validMessages (Paillier.keyGen gen)
          Paillier.encrypt paillierFirstBitAdv true n)) ≤
        2 * ε n (twoStageWrapperTime c d
          { choose := fun _ => tChoose, guess := fun _ => tGuess n }
          (2 * n + 8 * b n + 4)) + 10 / 2 ^ n) := by
  obtain ⟨tChoose, htChoose⟩ := exists_const_computesInTimeOn (encProd encUnary encBits)
    (encChoiceOut encNat) ((0, 1), [])
  obtain ⟨T₂, hT₂mono, hT₂ge, hT₂poly, htGuess⟩ := exists_firstBit_guess_stepProfile
  obtain ⟨c, d, hbound⟩ := Paillier.indcpaWithin_upTo_paillier hsize hDCR
  let tGuess : ℕ → ℕ := fun n => T₂ (stageGuessLen c d tChoose (2 * n + 8 * b n + 4))
  have hadm : ∀ n, WithinStageTimeUpTo encNat
      (fun k => stageChooseLen c d (2 * k + 8 * b k + 4))
      (fun k t => stageGuessLen c d t (2 * k + 8 * b k + 4))
      n (tChoose, tGuess n) paillierFirstBitAdv := fun n =>
    ⟨{ choose := fun _ => tChoose, guess := T₂ }, fun _ _ => le_rfl,
      fun m hm => hT₂mono hm, ⟨htChoose, htGuess⟩⟩
  exact ⟨fun n d hd y hy =>
      length_encModulusChallengeInput_dcr_le (hupper n d hd).1 (hupper n d hd).2 hy,
    c, d, tChoose, tGuess, T₂, hT₂ge, hT₂poly, fun _ => rfl, hadm,
    fun n => hbound n (tChoose, tGuess n) paillierFirstBitAdv (hadm n)⟩

/-! ### Cramer–Shoup checked 0-query adversary instantiation -/

/-- Constant CPA base adversary used to build the 0-query 1CCA adversary `csConstAdv`. -/
private noncomputable def csConstCPA : Encryption.WordAdversary where
  choose _ _ := pure (([], []), [])
  guess _ _ _ := pure false

/-- Concrete 0-query `WordCCA2Adversary` obtained by lifting `csConstCPA`. -/
private noncomputable def csConstAdv : Encryption.WordCCA2Adversary :=
  Encryption.CCA2AdversaryOf.ofCPA csConstCPA

private theorem csConstAdv_isPPT : csConstAdv.IsPPT where
  choose := (ComputableInPolyTime.const _).isPPTOn.isOraclePPTOn.isOraclePPT
  guess := (ComputableInPolyTime.const false).isPPTOn.isOraclePPTOn

private theorem computableInPolyTime_isElemWithKey (F : PrimeOrderGroupFamily)
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool) :
    ComputableInPolyTime (F.isElemWithKey isElem) (encProd F.withKey.encDesc encBits) encBool := by
  have hsub : ComputableInPolyTime (fun p : (F.Desc × List Bool) × List Bool => (p.1.1, p.2))
      (encProd F.withKey.encDesc encBits) (encProd F.encDesc encBits) := by polytime
  exact hisElem.comp hsub

private theorem exists_resources_csConstAdv (F : PrimeOrderGroupFamily)
    {H : F.withKey.Desc × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    (hH : ComputableInPolyTime H (encProd F.withKey.encDesc encBits) encBits)
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (setup : ℕ → PMF F.withKey.Desc) :
    ∃ r : PrimeOrderGroupFamily.CramerShoupResources,
      r.phase1Queries = 0 ∧ r.phase2Queries = 0 ∧
      PolynomiallyBounded r.ddhTime ∧ PolynomiallyBounded r.collisionTime ∧
      ∀ n, F.withKey.WithinCramerShoupResources false Prod.snd (fun _ => []) setup H
        (F.isElemWithKey isElem) n r csConstAdv.toADUnit := by
  have helemKey := computableInPolyTime_isElemWithKey F hisElem
  have hDDH (bit : Bool) := F.withKey.isPPT_cramerShoupMsgToDDHDistinguisher false
    (ComputableInPolyTime.snd F.withKey.encDesc encBits) (.const []) hH helemKey
    csConstAdv_isPPT.toADUnit bit
  have hCR (bit : Bool) := F.withKey.isPPTOn_cramerShoupMsgToCollisionFinder false
    (ComputableInPolyTime.snd F.withKey.encDesc encBits) (.const []) hH helemKey
    csConstAdv_isPPT.toADUnit bit
  obtain ⟨Td₀, hTd₀_poly, hTd₀⟩ := exists_withinStepProfile_of_isPPTOn (hDDH false)
  obtain ⟨Td₁, hTd₁_poly, hTd₁⟩ := exists_withinStepProfile_of_isPPTOn (hDDH true)
  obtain ⟨Tc₀, hTc₀_poly, hTc₀⟩ := exists_withinStepProfile_of_isPPTOn (hCR false)
  obtain ⟨Tc₁, hTc₁_poly, hTc₁⟩ := exists_withinStepProfile_of_isPPTOn (hCR true)
  let r : PrimeOrderGroupFamily.CramerShoupResources :=
    { ddhTime := fun m => max (Td₀ m) (Td₁ m)
      collisionTime := fun m => max (Tc₀ m) (Tc₁ m)
      phase1Queries := 0
      phase2Queries := 0 }
  have hddhPoly : PolynomiallyBounded r.ddhTime :=
    (hTd₀_poly.add hTd₁_poly).mono <| Filter.Eventually.of_forall fun _ =>
      Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  have hcrPoly : PolynomiallyBounded r.collisionTime :=
    (hTc₀_poly.add hTc₁_poly).mono <| Filter.Eventually.of_forall fun _ =>
      Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  have hQ := (Encryption.CCA2AdversaryOf.isQueryBounded_ofCPA csConstCPA).toADUnit
  refine ⟨r, rfl, rfl, hddhPoly, hcrPoly, fun n => ?_⟩
  refine ⟨fun _ _ _ _ _ _ => hQ.1 n _, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => hQ.2 n _ _, fun bit => ?_,
    fun bit => ?_⟩
  · cases bit
    · exact (hTd₀ n).mono fun _ => le_max_left _ _
    · exact (hTd₁ n).mono fun _ => le_max_right _ _
  · cases bit
    · exact (hTc₀ n).mono fun _ => le_max_left _ _
    · exact (hTc₁ n).mono fun _ => le_max_right _ _

/-- **Instantiated conditional Cramer–Shoup reduction transfer on `csConstAdv`.**
- **Instantiated:** concrete 0-query 1CCA adversary `csConstAdv` and certified
  `CramerShoupResources` `r` (`r.phase1Queries = 0`, `r.phase2Queries = 0`, polynomial step profiles
  `r.ddhTime` and `r.collisionTime` extracted from `csConstAdv` and `(hH, hisElem)`).
- **Assumed:** prime-order group family `F`, concrete family `d`, order lower bound `hm`/`hm0`,
  polynomial-time `(isElem, H)`, base concrete DDH bound `hDDH`, and keyed CR bound `hCR`. -/
theorem cramerShoup_constAdv_transfer (F : PrimeOrderGroupFamily)
    {H : F.withKey.Desc × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hH : ComputableInPolyTime H (encProd F.withKey.encDesc encBits) encBits)
    {d : ℕ → F.Desc} {keyLen : ℕ → ℕ} (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm : ∀ n, m n ≤ F.order (d n))
    {εD εC : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (d n))
      (F.ddhRandomGame fun n => PMF.pure (d n)) F.WithinDDHProfile εD)
    (hCR : Game.SuccWithin (collisionGameFor (F.withKeySetup (fun n => PMF.pure (d n)) keyLen)
      (F.withKey.cramerShoupHashMod H)
      fun _ => F.withKey.isCramerShoupHashInput false (F.isElemWithKey isElem))
      (WithinCollisionProfile F.withKey.encDesc) εC) :
    ∃ (c k : ℕ) (r : PrimeOrderGroupFamily.CramerShoupResources),
      r.phase1Queries = 0 ∧ r.phase2Queries = 0 ∧
      PolynomiallyBounded r.ddhTime ∧ PolynomiallyBounded r.collisionTime ∧
      ∀ n : ℕ, Game.advantage
        (ProbComp.eval (Encryption.cca2GameOn (F.cramerShoupValid isElem d) encBits
          (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupEncryptProb H d)
          (F.cramerShoupDecryptOpt H isElem d) csConstAdv false n))
        (ProbComp.eval (Encryption.cca2GameOn (F.cramerShoupValid isElem d) encBits
          (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupEncryptProb H d)
          (F.cramerShoupDecryptOpt H isElem d) csConstAdv true n)) ≤
        PrimeOrderGroupFamily.cramerShoupConcreteError
          (fun n T => εD n (seqTime (gluePoly c k) (stepEnvelope T))) εC m n r + 16 / 2 ^ n := by
  obtain ⟨r, hq1, hq2, hddh, hcr, hr⟩ :=
    exists_resources_csConstAdv F hH hisElem (F.withKeySetup (fun n => PMF.pure (d n)) keyLen)
  obtain ⟨c, k, hbound⟩ :=
    F.indcca2Within_cramerShoup_of_reduction_le hmem hkeyLen hm0 hm hDDH hCR
  exact ⟨c, k, r, hq1, hq2, hddh, hcr, fun n => hbound n r csConstAdv (hr n)⟩

/-! ### Finite concrete non-vacuity checks -/

/-- Polynomial-time fixed-modulus distinguisher accepting iff the challenge value is `1`. -/
private def isOneDistinguisher : ℕ → ℕ × ℕ → ProbComp Bool :=
  fun _ p => pure (decide (p.2 = 1))

private lemma nndist_sub_of_le {a b : ℝ≥0} (h : b ≤ a) : nndist a b = a - b := by
  apply NNReal.coe_injective
  rw [coe_nndist, NNReal.coe_sub h, NNReal.dist_eq a b,
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]

private lemma zmod_val_eq_one_iff {m : ℕ} [Fact (1 < m)] (x : ZMod m) : x.val = 1 ↔ x = 1 :=
  ⟨fun h => by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_one], fun h => by rw [h, ZMod.val_one]⟩

private theorem exists_withinStepProfile_isOneDistinguisher :
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧ ∀ n, WithinStepProfile encModulusChallengeInput
      encBool n T (fun x => isOneDistinguisher x.1 x.2) := by
  have hy : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => x.2.2) encModulusChallengeInput encNat := by
    polytime
  have h1 : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => decide (x.2.2 < 2 ∧ 0 < x.2.2))
      encModulusChallengeInput encBool :=
    ComputableInPolyTime.decide_and
      (ComputableInPolyTime.binary_lt' hy (.const 2))
      (ComputableInPolyTime.binary_lt' (.const 0) hy)
  have heq : (fun x : ℕ × ℕ × ℕ => decide (x.2.2 < 2 ∧ 0 < x.2.2)) =
      fun x => decide (x.2.2 = 1) := by
    ext x
    simp only [decide_eq_decide]
    omega
  exact exists_withinStepProfile_of_isPPTOn (heq ▸ h1).isPPTOn

/-- **Concrete `WithinDDHProfile` rejects sub-constant error bounds on a fixed group**,
instantiated with `PrimeOrderGroupFixture.identityTest`. -/
theorem not_ddhWithin_const {F : PrimeOrderGroupFamily} (d : F.Desc) (n : ℕ)
    {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hsmall : ∀ T : ℕ → ℕ, PolynomiallyBounded T →
      ε n T < (F.order d : ℝ≥0)⁻¹ - (F.order d : ℝ≥0)⁻¹ ^ 2) :
    ¬ Game.IndistinguishableWithin (F.ddhRealGame fun _ => PMF.pure d)
      (F.ddhRandomGame fun _ => PMF.pure d) F.WithinDDHProfile ε := by
  intro h
  obtain ⟨T, hTpoly, hT⟩ :=
    exists_withinStepProfile_of_isPPTOn (PrimeOrderGroupFixture.identityTest_isPPT F)
  have hadv := h n T (PrimeOrderGroupFixture.identityTest F) (hT n)
  rw [Game.advantage, PrimeOrderGroupFixture.succProbability_ddhRealGame_identityTest,
    PrimeOrderGroupFixture.succProbability_ddhRandomGame_identityTest] at hadv
  have h1 : (F.order d : ℝ≥0)⁻¹ ^ 2 ≤ (F.order d : ℝ≥0)⁻¹ := by
    have hgt : (1 : ℝ≥0) < (F.order d : ℝ≥0) := by exact_mod_cast (F.prime_order d).one_lt
    simpa only [sq, one_mul] using mul_le_mul_of_nonneg_right (inv_lt_one_of_one_lt₀ hgt).le zero_le
  rw [nndist_sub_of_le h1] at hadv
  exact absurd (hadv.trans_lt (hsmall T hTpoly)) (lt_irrefl _)

/-- **Concrete `WithinQRTime` rejects sub-constant error bounds on a fixed modulus**,
instantiated with `isOneDistinguisher`. -/
theorem not_qrWithin_const (d : ModulusDesc) (n : ℕ) {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hsmall : ∀ T : ℕ → ℕ, PolynomiallyBounded T →
      ε n T < ((quadResidueSet d.p d.q).card : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin (qrRealGame fun _ => PMF.pure d)
      (qrIdealGame fun _ => PMF.pure d) GoldwasserMicali.WithinQRTime ε := by
  intro h
  obtain ⟨T, hTpoly, hT⟩ := exists_withinStepProfile_isOneDistinguisher
  have hadv := h n T isOneDistinguisher (hT n)
  have : Fact (1 < d.p * d.q) := ⟨d.one_lt_mul⟩
  have hreal : Game.succProbability (qrRealGame (fun _ => PMF.pure d) isOneDistinguisher n) =
      ((quadResidueSet d.p d.q).card : ℝ≥0)⁻¹ := by
    have hmem : (1 : (ZMod (d.p * d.q))ˣ) ∈ quadResidueSet d.p d.q :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 1, ⟨1, (one_mul 1).symm⟩⟩
    have hun : ∀ x : quadResidueSet d.p d.q, x.val.val.val = 1 ↔ x = ⟨1, hmem⟩ := fun x => by
      rw [Subtype.ext_iff, Units.ext_iff]
      exact zmod_val_eq_one_iff x.val.val
    rw [Game.succProbability, ← ENNReal.toNNReal_natCast, ← ENNReal.toNNReal_inv]
    congr 1
    simp [qrRealGame, isOneDistinguisher, PMF.bind_apply, tsum_fintype,
      PMF.uniformOfFintype_apply, PMF.pure_apply, hun, Finset.sum_ite_eq', Fintype.card_coe]
  have hideal : Game.succProbability (qrIdealGame (fun _ => PMF.pure d) isOneDistinguisher n) =
      0 := by
    have hne : ∀ x : positiveNonresidues d.p d.q, x.val.val.val ≠ 1 := by
      intro x hval
      have hx1 : x.val = 1 := Units.ext ((zmod_val_eq_one_iff x.val.val).mp hval)
      exact (Finset.mem_filter.mp x.property).2.1 (hx1 ▸ ⟨1, (one_mul 1).symm⟩)
    simp [Game.succProbability, qrIdealGame, isOneDistinguisher, hne]
  rw [Game.advantage, hreal, hideal, nndist_sub_of_le zero_le, tsub_zero] at hadv
  exact absurd (hadv.trans_lt (hsmall T hTpoly)) (lt_irrefl _)

private lemma sum_eq_true_decide_eq {α : Type} [Fintype α] [DecidableEq α] (a₀ : α)
    (c : ENNReal) : (∑ a : α, if true = decide (a = a₀) then c else 0) = c := by
  have h : ∀ a : α, (true = decide (a = a₀)) ↔ a = a₀ := fun a => by
    rw [eq_comm, decide_eq_true_eq]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem succProbability_dcrReal_isOne (d : BalancedModulus.Desc) (n : ℕ) :
    Game.succProbability (dcrRealGame (fun _ => PMF.pure d) isOneDistinguisher n) =
      (d.totient : ℝ≥0)⁻¹ := by
  have hone : 1 < d.modulus ^ 2 := by
    have := d.one_lt_modulus
    nlinarith
  have : Fact (1 < d.modulus ^ 2) := ⟨hone⟩
  let heq := Paillier.unitsEquiv d.modulus d.coprime_totient
  have hpred : ∀ r : (ZMod d.modulus)ˣ,
      ((Paillier.powSelfHom d.modulus r : (ZMod (d.modulus ^ 2))ˣ) :
        ZMod (d.modulus ^ 2)).val = 1 ↔ r = 1 := fun r => by
    rw [zmod_val_eq_one_iff, Units.val_eq_one]
    constructor
    · intro hr
      have hpair : heq (1, r) = 1 := by
        have hdef : heq (1, r) =
            Paillier.oneAddPowHom d.modulus 1 * Paillier.powSelfHom d.modulus r := rfl
        rw [hdef, map_one, one_mul]
        exact hr
      have h1 : (1, r) = (1 : Multiplicative (ZMod d.modulus) × (ZMod d.modulus)ˣ) :=
        heq.injective (hpair.trans (map_one heq).symm)
      exact (Prod.ext_iff.mp h1).2
    · rintro rfl
      rw [map_one]
  rw [Game.succProbability, ← ENNReal.toNNReal_natCast, ← ENNReal.toNNReal_inv]
  congr 1
  simp only [dcrRealGame, Game.withSetup_pure, isOneDistinguisher, eval_dcrRealExperiment,
    ProbComp.eval_pure, PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, PMF.pure_apply,
    hpred, mul_ite, mul_one, mul_zero, d.totient_eq, ZMod.card_units_eq_totient,
    sum_eq_true_decide_eq]

private theorem succProbability_dcrRandom_isOne (d : BalancedModulus.Desc) (n : ℕ) :
    Game.succProbability (dcrRandomGame (fun _ => PMF.pure d) isOneDistinguisher n) =
      ((d.modulus * d.totient : ℕ) : ℝ≥0)⁻¹ := by
  have hone : 1 < d.modulus ^ 2 := by
    have := d.one_lt_modulus
    nlinarith
  have : Fact (1 < d.modulus ^ 2) := ⟨hone⟩
  have hcard : Fintype.card (ZMod (d.modulus ^ 2))ˣ = d.modulus * d.totient := by
    let heq := (Paillier.unitsEquiv d.modulus d.coprime_totient).toEquiv
    rw [Fintype.card_congr heq.symm, Fintype.card_prod,
      Fintype.card_congr Multiplicative.toAdd, ZMod.card, ZMod.card_units_eq_totient,
      d.totient_eq]
  have hpred : ∀ y : (ZMod (d.modulus ^ 2))ˣ, (y : ZMod (d.modulus ^ 2)).val = 1 ↔ y = 1 :=
    fun y => by rw [zmod_val_eq_one_iff, Units.val_eq_one]
  rw [Game.succProbability, ← ENNReal.toNNReal_natCast, ← ENNReal.toNNReal_inv]
  congr 1
  simp only [dcrRandomGame, Game.withSetup_pure, dcrRandomExperiment, isOneDistinguisher,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_apply, tsum_fintype,
    PMF.uniformOfFintype_apply, PMF.pure_apply, hpred, mul_ite, mul_one, mul_zero, hcard,
    sum_eq_true_decide_eq]

/-- **Concrete `WithinDCRTime` rejects sub-constant error bounds on a fixed balanced modulus**,
instantiated with `isOneDistinguisher`. -/
theorem not_dcrWithin_const (d : BalancedModulus.Desc) (n : ℕ) {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hsmall : ∀ T : ℕ → ℕ, PolynomiallyBounded T →
      ε n T < (d.totient : ℝ≥0)⁻¹ - ((d.modulus * d.totient : ℕ) : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin (dcrRealGame fun _ => PMF.pure d)
      (dcrRandomGame fun _ => PMF.pure d) Paillier.WithinDCRTime ε := by
  intro h
  obtain ⟨T, hTpoly, hT⟩ := exists_withinStepProfile_isOneDistinguisher
  have hadv := h n T isOneDistinguisher (hT n)
  have hlt : ((d.modulus * d.totient : ℕ) : ℝ≥0)⁻¹ ≤ (d.totient : ℝ≥0)⁻¹ := by
    have htot : 0 < d.totient := by
      rw [d.totient_eq]
      exact Nat.totient_pos.mpr (zero_lt_one.trans d.one_lt_modulus)
    have hmul : (d.totient : ℝ≥0) ≤ (d.modulus * d.totient : ℕ) := by
      exact_mod_cast le_mul_of_one_le_left (Nat.zero_le _) d.one_lt_modulus.le
    exact inv_anti₀ (by exact_mod_cast htot) hmul
  rw [Game.advantage, succProbability_dcrReal_isOne, succProbability_dcrRandom_isOne,
    nndist_sub_of_le hlt] at hadv
  exact absurd (hadv.trans_lt (hsmall T hTpoly)) (lt_irrefl _)

end CslibFrontierTests.Crypto.ConcretePkeSuite
