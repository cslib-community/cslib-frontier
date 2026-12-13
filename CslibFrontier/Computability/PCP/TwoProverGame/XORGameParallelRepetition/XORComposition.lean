/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.XORGameGrothendieck
public import CslibFrontier.Computability.PCP.TwoProverGame.XORGameParallelRepetition.SDPDuality
public import CslibFrontier.Foundations.Data.BitString.Sign.Parity
import CslibFrontier.Computability.PCP.TwoProverGame.TensorStrategy
import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
import CslibFrontier.Probability.PMF.Event

/-!
# XOR composition of nonlocal games and CSUU Theorem 1

This file defines strict XOR games, the entangled XOR bias `xorBias`, binary and `k`-fold XOR
composition (`xorProd`, `xorPow`, `xorParityPow`), and proves **CSUU Theorem 1**
([Cleve, Slofstra, Unger, Upadhyay][CleveSlofstraUngerUpadhyay2008]) together with operational
tensor-product and answer-relabelling strategy combinators:

* `Cslib.PCP.TwoProverGame.bilinearOpt_xorWeightMatrix`: equates the bipartite correlation SDP
  value `bilinearOpt G.xorWeightMatrix` with `G.xorBias`.
* `Cslib.PCP.TwoProverGame.xorBias_xorProd` and `Cslib.PCP.TwoProverGame.xorBias_xorPow`:
  exact multiplicativity `β*(G₁ ⊕ G₂) = β*(G₁) · β*(G₂)` and `β*(G^{⊕k}) = β*(G)^k`.
* `Cslib.PCP.QuantumStrategy.mapAnswers` and `Cslib.PCP.QuantumStrategy.xorTensor`: pushforward
  and tensor-XOR quantum strategies.
* `Cslib.PCP.TwoProverGame.quantumValue_xorParityPow`: equality of entangled value between
  single-bit `xorPow G k` and multi-bit `(Fin k → Bool)`-answer `xorParityPow G k`.

## References

* [R. Cleve, W. Slofstra, F. Unger, S. Upadhyay, *Perfect parallel repetition theorem for quantum
  XOR proof systems*][CleveSlofstraUngerUpadhyay2008]
-/

public section

namespace Cslib.PCP

open Matrix Quantum Finset Real
open Cslib.BitString (signVal signVal_xor)
open scoped Kronecker MatrixOrder ComplexOrder

namespace TwoProverGame

section StrictAndDefs

variable {X Y X₁ Y₁ X₂ Y₂ : Type*}

/-- A binary game is a **strict XOR game** when it is an XOR game with a unique winning parity on
every question pair `(x, y)`
([Cleve, Slofstra, Unger, Upadhyay, §2][CleveSlofstraUngerUpadhyay2008]). -/
@[expose] def IsStrictXORGame (G : TwoProverGame X Y Bool Bool) : Prop :=
  G.IsXORGame ∧ ∀ x y, G.accepts x y false false ↔ ¬ G.accepts x y true false

theorem isStrictXORGame_xorGame (μ : PMF (X × Y)) (f : X → Y → Bool) :
    (xorGame μ f).IsStrictXORGame := by
  refine ⟨isXORGame_xorGame μ f, fun x y => ?_⟩
  cases h : f x y <;> simp [xorGame, h]

theorem isStrictXORGame_chsh : chsh.IsStrictXORGame :=
  chsh_eq_xorGame ▸ isStrictXORGame_xorGame _ _

theorem isStrictXORGame_oddCycleGame (n : ℕ) [NeZero n] : (oddCycleGame n).IsStrictXORGame :=
  isStrictXORGame_xorGame _ _

theorem IsStrictXORGame.trivialWinProb_eq_half [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsStrictXORGame) :
    G.trivialWinProb = 1 / 2 := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  rw [trivialWinProb_eq_sum hG.1]
  have h1 (x : X) (y : Y) :
      ((if G.accepts x y false false then (1 : ℝ) else 0) +
        (if G.accepts x y true false then 1 else 0)) = 1 := by
    by_cases ht : G.accepts x y true false
    · have hf : ¬ G.accepts x y false false := fun h => (hG.2 x y).mp h ht
      simp [ht, hf]
    · have hf : G.accepts x y false false := (hG.2 x y).mpr ht
      simp [ht, hf]
  simp_rw [h1, mul_one]
  have hsum : (∑ x : X, ∑ y : Y, (G.questions (x, y)).toReal) = 1 := by
    rw [← Fintype.sum_prod_type (f := fun p => (G.questions p).toReal)]
    exact Cslib.Probability.PMF.sum_toReal G.questions
  rw [hsum, mul_one]

theorem IsStrictXORGame.xorCoeff_eq_signVal {G : TwoProverGame X Y Bool Bool}
    [∀ x y a b, Decidable (G.accepts x y a b)] (hG : G.IsStrictXORGame) (x : X) (y : Y) :
    G.xorCoeff x y = signVal (decide (G.accepts x y true false)) := by
  unfold xorCoeff
  by_cases ht : G.accepts x y true false
  · have hf : ¬ G.accepts x y false false := fun h => (hG.2 x y).mp h ht
    simp [ht, hf, signVal]
  · have hf : G.accepts x y false false := (hG.2 x y).mpr ht
    simp [ht, hf, signVal]

/-- The **entangled XOR bias** `β*(G) := 2 · (ω*(G) - τ(G))`
([Cleve, Slofstra, Unger, Upadhyay, §2][CleveSlofstraUngerUpadhyay2008]). For a strict XOR game,
`β*(G) = 2 · ω*(G) - 1`. -/
noncomputable def xorBias (G : TwoProverGame X Y Bool Bool) : ℝ :=
  2 * (G.quantumValue - G.trivialWinProb)

theorem xorBias_eq (G : TwoProverGame X Y Bool Bool) :
    G.xorBias = 2 * (G.quantumValue - G.trivialWinProb) := by
  rw [xorBias]

theorem IsStrictXORGame.xorBias_eq [Finite X] [Finite Y] {G : TwoProverGame X Y Bool Bool}
    (hG : G.IsStrictXORGame) : G.xorBias = 2 * G.quantumValue - 1 := by
  rw [xorBias, hG.trivialWinProb_eq_half]
  ring

theorem IsStrictXORGame.quantumValue_eq_half_add_half_bias [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsStrictXORGame) :
    G.quantumValue = (1 + G.xorBias) / 2 := by
  rw [hG.xorBias_eq]
  ring

theorem xorBias_nonneg [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsXORGame) :
    0 ≤ G.xorBias := by
  have h1 := trivialWinProb_le_value hG
  have h2 := G.value_le_quantumValue
  unfold xorBias
  linarith

theorem xorBias_chsh : chsh.xorBias = √2 / 2 := by
  rw [xorBias, quantumValue_sub_trivialWinProb_chsh, value_chsh, trivialWinProb_chsh]
  ring

/-- The **XOR product** `G₁ ⊕ G₂` of two binary games: independent questions `(x₁, y₁) ~ π₁` and
`(x₂, y₂) ~ π₂`, accepted when `a ^^ b` equals the XOR of the two target bits
([Cleve, Slofstra, Unger, Upadhyay, §1][CleveSlofstraUngerUpadhyay2008]). -/
noncomputable def xorProd (G₁ : TwoProverGame X₁ Y₁ Bool Bool)
    (G₂ : TwoProverGame X₂ Y₂ Bool Bool) :
    TwoProverGame (X₁ × X₂) (Y₁ × Y₂) Bool Bool where
  questions := G₁.questions.bind fun p₁ =>
    G₂.questions.map fun p₂ => ((p₁.1, p₂.1), (p₁.2, p₂.2))
  accepts x y a b := open scoped Classical in
    (a ^^ b) = (decide (G₁.accepts x.1 y.1 true false) ^^ decide (G₂.accepts x.2 y.2 true false))

@[simp] theorem xorProd_questions (G₁ : TwoProverGame X₁ Y₁ Bool Bool)
    (G₂ : TwoProverGame X₂ Y₂ Bool Bool) :
    (G₁.xorProd G₂).questions =
      G₁.questions.bind fun p₁ => G₂.questions.map fun p₂ => ((p₁.1, p₂.1), (p₁.2, p₂.2)) := by
  rw [xorProd]

theorem xorProd_accepts (G₁ : TwoProverGame X₁ Y₁ Bool Bool)
    (G₂ : TwoProverGame X₂ Y₂ Bool Bool)
    [∀ x y a b, Decidable (G₁.accepts x y a b)] [∀ x y a b, Decidable (G₂.accepts x y a b)]
    (x : X₁ × X₂) (y : Y₁ × Y₂) (a b : Bool) :
    (G₁.xorProd G₂).accepts x y a b ↔
      (a ^^ b) =
        (decide (G₁.accepts x.1 y.1 true false) ^^ decide (G₂.accepts x.2 y.2 true false)) := by
  rw [xorProd]
  convert Iff.rfl

theorem isStrictXORGame_xorProd (G₁ : TwoProverGame X₁ Y₁ Bool Bool)
    (G₂ : TwoProverGame X₂ Y₂ Bool Bool) :
    (G₁.xorProd G₂).IsStrictXORGame := by
  classical
  refine ⟨fun x y a b => ?_, fun x y => ?_⟩
  · simp [xorProd]
  · cases decide (G₁.accepts x.1 y.1 true false) ^^ decide (G₂.accepts x.2 y.2 true false) <;>
      simp [xorProd]

theorem xorProd_questions_toReal (G₁ : TwoProverGame X₁ Y₁ Bool Bool)
    (G₂ : TwoProverGame X₂ Y₂ Bool Bool) (x : X₁ × X₂) (y : Y₁ × Y₂) :
    ((G₁.xorProd G₂).questions (x, y)).toReal =
      (G₁.questions (x.1, y.1)).toReal * (G₂.questions (x.2, y.2)).toReal := by
  classical
  have hmap : (G₁.questions.bind fun p₁ =>
      G₂.questions.map fun p₂ => ((p₁.1, p₂.1), (p₁.2, p₂.2))) (x, y) =
      G₁.questions (x.1, y.1) * G₂.questions (x.2, y.2) := by
    rw [PMF.bind_apply]
    have hinner (p₁ : X₁ × Y₁) :
        (G₂.questions.map fun p₂ => ((p₁.1, p₂.1), (p₁.2, p₂.2))) (x, y) =
          if p₁ = (x.1, y.1) then G₂.questions (x.2, y.2) else 0 := by
      rw [PMF.map_apply]
      by_cases hp : p₁ = (x.1, y.1)
      · subst hp
        simp only [↓reduceIte]
        rw [tsum_eq_single (x.2, y.2)]
        · simp
        · intro p₂ hp₂
          split_ifs with h
          · exfalso
            apply hp₂
            ext
            · exact (congrArg (fun z : (X₁ × X₂) × (Y₁ × Y₂) => z.1.2) h).symm
            · exact (congrArg (fun z : (X₁ × X₂) × (Y₁ × Y₂) => z.2.2) h).symm
          · rfl
      · simp only [hp, ↓reduceIte]
        have h0 (p₂ : X₂ × Y₂) :
            (if (x, y) = ((p₁.1, p₂.1), (p₁.2, p₂.2)) then G₂.questions p₂ else 0) = 0 := by
          split_ifs with h
          · exfalso
            apply hp
            ext
            · exact (congrArg (fun z : (X₁ × X₂) × (Y₁ × Y₂) => z.1.1) h).symm
            · exact (congrArg (fun z : (X₁ × X₂) × (Y₁ × Y₂) => z.2.1) h).symm
          · rfl
        exact (tsum_congr fun p₂ => by convert h0 p₂).trans tsum_zero
    simp_rw [hinner]
    rw [tsum_eq_single (x.1, y.1)]
    · simp
    · intro p₁ hp₁
      simp [hp₁]
  rw [xorProd, hmap, ENNReal.toReal_mul]

theorem xorWeightMatrix_xorProd
    {G₁ : TwoProverGame X₁ Y₁ Bool Bool} {G₂ : TwoProverGame X₂ Y₂ Bool Bool}
    [∀ x y a b, Decidable (G₁.accepts x y a b)] [∀ x y a b, Decidable (G₂.accepts x y a b)]
    [∀ x y a b, Decidable ((G₁.xorProd G₂).accepts x y a b)]
    (h₁ : G₁.IsStrictXORGame) (h₂ : G₂.IsStrictXORGame) :
    (G₁.xorProd G₂).xorWeightMatrix = G₁.xorWeightMatrix ⊗ₖ G₂.xorWeightMatrix := by
  ext x y
  rw [xorWeightMatrix_apply, Matrix.kroneckerMap_apply, xorWeightMatrix_apply,
    xorWeightMatrix_apply, xorProd_questions_toReal,
    (isStrictXORGame_xorProd G₁ G₂).xorCoeff_eq_signVal x y, h₁.xorCoeff_eq_signVal x.1 y.1,
    h₂.xorCoeff_eq_signVal x.2 y.2]
  have hdec : decide ((G₁.xorProd G₂).accepts x y true false) =
      (decide (G₁.accepts x.1 y.1 true false) ^^ decide (G₂.accepts x.2 y.2 true false)) := by
    by_cases h1 : G₁.accepts x.1 y.1 true false <;>
      by_cases h2 : G₂.accepts x.2 y.2 true false <;>
      simp [xorProd, h1, h2]
  rw [hdec, signVal_xor]
  ring

/-- The **`k`-fold XOR composition** `G^{⊕k}` as a single-bit XOR game: the verifier draws `k`
independent question pairs via `(G.pow k).questions` and accepts iff `a ^^ b` equals the parity of
the `k` coordinate target bits
([Cleve, Slofstra, Unger, Upadhyay, §1][CleveSlofstraUngerUpadhyay2008]). -/
noncomputable def xorPow [Finite X] [Finite Y] (G : TwoProverGame X Y Bool Bool) (k : ℕ) :
    TwoProverGame (Fin k → X) (Fin k → Y) Bool Bool where
  questions := (G.pow k).questions
  accepts x y a b := open scoped Classical in
    (a ^^ b) = Cslib.parity k fun i => decide (G.accepts (x i) (y i) true false)

@[simp] theorem xorPow_questions [Finite X] [Finite Y] (G : TwoProverGame X Y Bool Bool) (k : ℕ) :
    (G.xorPow k).questions = (G.pow k).questions := by
  rw [xorPow]

theorem xorPow_accepts [Finite X] [Finite Y] (G : TwoProverGame X Y Bool Bool)
    [∀ x y a b, Decidable (G.accepts x y a b)] (k : ℕ)
    (x : Fin k → X) (y : Fin k → Y) (a b : Bool) :
    (G.xorPow k).accepts x y a b ↔
      (a ^^ b) = Cslib.parity k fun i => decide (G.accepts (x i) (y i) true false) := by
  rw [xorPow]
  convert Iff.rfl

/-- The **`k`-fold XOR composition** with `k`-bit answers `(Fin k → Bool)`: Alice and Bob each
output `k` bits, and the verifier accepts iff the overall parity of all `2k` answer bits equals the
parity of the `k` coordinate target bits. -/
noncomputable def xorParityPow [Finite X] [Finite Y] (G : TwoProverGame X Y Bool Bool) (k : ℕ) :
    TwoProverGame (Fin k → X) (Fin k → Y) (Fin k → Bool) (Fin k → Bool) where
  questions := (G.pow k).questions
  accepts x y a b := open scoped Classical in
    (Cslib.parity k a ^^ Cslib.parity k b) =
      Cslib.parity k fun i => decide (G.accepts (x i) (y i) true false)

@[simp] theorem xorParityPow_questions [Finite X] [Finite Y] (G : TwoProverGame X Y Bool Bool)
    (k : ℕ) :
    (G.xorParityPow k).questions = (G.pow k).questions := by
  rw [xorParityPow]

theorem xorParityPow_accepts [Finite X] [Finite Y] (G : TwoProverGame X Y Bool Bool)
    [∀ x y a b, Decidable (G.accepts x y a b)] (k : ℕ)
    (x : Fin k → X) (y : Fin k → Y) (a b : Fin k → Bool) :
    (G.xorParityPow k).accepts x y a b ↔
      (Cslib.parity k a ^^ Cslib.parity k b) =
        Cslib.parity k fun i => decide (G.accepts (x i) (y i) true false) := by
  rw [xorParityPow]
  convert Iff.rfl

theorem isStrictXORGame_xorPow [Finite X] [Finite Y] (G : TwoProverGame X Y Bool Bool) (k : ℕ) :
    (G.xorPow k).IsStrictXORGame := by
  classical
  refine ⟨fun x y a b => ?_, fun x y => ?_⟩
  · simp [xorPow]
  · cases Cslib.parity k fun i => decide (G.accepts (x i) (y i) true false) <;> simp [xorPow]

/-- Product-distribution formula for `k`-fold repeated question pairs `(G.pow k).questions`. -/
theorem questions_pow_apply {X Y : Type*} [Finite X] [Finite Y]
    (G : TwoProverGame X Y Bool Bool) (k : ℕ) (u : Fin k → X) (v : Fin k → Y) :
    (G.pow k).questions (u, v) = ∏ i : Fin k, G.questions (u i, v i) := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  rw [pow, PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fun i => (u i, v i))]
  · simp [Cslib.Probability.PMF.pi_apply]
  · intro a _ ha
    split_ifs with h
    · exfalso
      apply ha
      ext i
      · exact (congrFun (congrArg Prod.fst h) i).symm
      · exact (congrFun (congrArg Prod.snd h) i).symm
    · rfl
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Target-bit parity evaluation for `(G.xorPow k).accepts xs ys true false`. -/
theorem decide_xorPow_accepts_true_false {X Y : Type*} [Finite X] [Finite Y]
    (G : TwoProverGame X Y Bool Bool) [∀ x y a b, Decidable (G.accepts x y a b)]
    (k : ℕ) [∀ x y a b, Decidable ((G.xorPow k).accepts x y a b)]
    (xs : Fin k → X) (ys : Fin k → Y) :
    decide ((G.xorPow k).accepts xs ys true false) =
      Cslib.parity k fun i => decide (G.accepts (xs i) (ys i) true false) := by
  suffices h : (Cslib.parity k fun i =>
      @decide _ (Classical.propDecidable (G.accepts (xs i) (ys i) true false))) =
      Cslib.parity k fun i => decide (G.accepts (xs i) (ys i) true false) by
    simpa [xorPow] using h
  exact congrArg (Cslib.parity k) (funext fun _ => decide_eq_decide.mpr Iff.rfl)

end StrictAndDefs

section ParallelRepetition

theorem bilinearOpt_xorWeightMatrix {X Y : Type*} [Fintype X] [Fintype Y]
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsXORGame) :
    bilinearOpt G.xorWeightMatrix = G.xorBias := by
  obtain ⟨⟨x₀, y₀⟩, _⟩ := G.questions.support_nonempty
  have : Nonempty X := ⟨x₀⟩
  have : Nonempty Y := ⟨y₀⟩
  obtain ⟨u, v, hu, hv, hmax, hopt⟩ := exists_max_unit_vectors_xorGame hG
  obtain ⟨u', v', hu', hv', hopt'⟩ := exists_bilinearOpt_attained G.xorWeightMatrix
  apply le_antisymm
  · rw [← hopt']
    have hle := hmax u' v' hu' hv'
    have hq : G.xorBias =
        ∑ x : X, ∑ y : Y, G.xorWeightMatrix x y * inner ℝ (u x) (v y) := by
      rw [xorBias, hopt]
      simp only [xorWeightMatrix_apply]
      ring
    rw [hq]
    simp only [sdpPrimalObj_eq, xorWeightMatrix_apply]
    exact hle
  · rw [xorBias, hopt]
    calc 2 * ((1 / 2 : ℝ) * ∑ x : X, ∑ y : Y,
          (G.questions (x, y)).toReal * G.xorCoeff x y * inner ℝ (u x) (v y))
        = sdpPrimalObj G.xorWeightMatrix u v := by
          simp only [sdpPrimalObj_eq, xorWeightMatrix_apply]
          ring
      _ ≤ bilinearOpt G.xorWeightMatrix :=
          sdpPrimalObj_le_bilinearOpt G.xorWeightMatrix u v
            (fun x => (hu x).le) (fun y => (hv y).le)

/-- **CSUU Theorem 1 (product of two XOR games)**
([Cleve, Slofstra, Unger, Upadhyay, Theorem 1][CleveSlofstraUngerUpadhyay2008]):
the entangled XOR bias multiplies **exactly** under XOR composition:
`β*(G₁ ⊕ G₂) = β*(G₁) · β*(G₂)`. -/
theorem xorBias_xorProd {X₁ Y₁ X₂ Y₂ : Type*} [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂]
    {G₁ : TwoProverGame X₁ Y₁ Bool Bool} {G₂ : TwoProverGame X₂ Y₂ Bool Bool}
    (h₁ : G₁.IsStrictXORGame) (h₂ : G₂.IsStrictXORGame) :
    (G₁.xorProd G₂).xorBias = G₁.xorBias * G₂.xorBias := by
  classical
  let _ := Fintype.ofFinite X₁
  let _ := Fintype.ofFinite Y₁
  let _ := Fintype.ofFinite X₂
  let _ := Fintype.ofFinite Y₂
  rw [← bilinearOpt_xorWeightMatrix (isStrictXORGame_xorProd G₁ G₂).1,
    xorWeightMatrix_xorProd h₁ h₂, bilinearOpt_kronecker,
    bilinearOpt_xorWeightMatrix h₁.1, bilinearOpt_xorWeightMatrix h₂.1]

/-- Winning-probability form of `xorBias_xorProd`:
`ω*(G₁ ⊕ G₂) = (1 + (2 · ω*(G₁) - 1) · (2 · ω*(G₂) - 1)) / 2`. -/
theorem quantumValue_xorProd {X₁ Y₁ X₂ Y₂ : Type*} [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂]
    {G₁ : TwoProverGame X₁ Y₁ Bool Bool} {G₂ : TwoProverGame X₂ Y₂ Bool Bool}
    (h₁ : G₁.IsStrictXORGame) (h₂ : G₂.IsStrictXORGame) :
    (G₁.xorProd G₂).quantumValue =
      (1 + (2 * G₁.quantumValue - 1) * (2 * G₂.quantumValue - 1)) / 2 := by
  rw [(isStrictXORGame_xorProd G₁ G₂).quantumValue_eq_half_add_half_bias,
    xorBias_xorProd h₁ h₂, h₁.xorBias_eq, h₂.xorBias_eq]

private theorem xorWeightMatrix_xorPow_succ {X Y : Type*} [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsStrictXORGame) (k : ℕ)
    [∀ x y a b, Decidable ((G.xorPow (k + 1)).accepts x y a b)]
    [∀ x y a b, Decidable ((G.xorPow k).accepts x y a b)] :
    (G.xorPow (k + 1)).xorWeightMatrix.submatrix
        (fun p : (Fin k → X) × X => Fin.snoc p.1 p.2)
        (fun q : (Fin k → Y) × Y => Fin.snoc q.1 q.2) =
      (G.xorPow k).xorWeightMatrix ⊗ₖ G.xorWeightMatrix := by
  ext ⟨xs, x⟩ ⟨ys, y⟩
  simp only [Matrix.submatrix_apply, xorWeightMatrix_apply, Matrix.kroneckerMap_apply,
    (isStrictXORGame_xorPow G (k + 1)).xorCoeff_eq_signVal,
    (isStrictXORGame_xorPow G k).xorCoeff_eq_signVal, hG.xorCoeff_eq_signVal]
  change (((G.pow (k + 1)).questions (Fin.snoc xs x, Fin.snoc ys y)).toReal * _) = _
  rw [questions_pow_apply, Fin.prod_univ_castSucc]
  have hinit : (∏ i : Fin k, G.questions
      (Fin.snoc (α := fun _ => X) xs x i.castSucc,
        Fin.snoc (α := fun _ => Y) ys y i.castSucc)) =
      (G.pow k).questions (xs, ys) := by
    rw [questions_pow_apply]
    exact Finset.prod_congr rfl fun i _ => by simp
  simp only [Fin.snoc_last]
  rw [hinit, ENNReal.toReal_mul]
  have hdec1 := decide_xorPow_accepts_true_false G (k + 1) (Fin.snoc xs x) (Fin.snoc ys y)
  have hdec_snoc : (fun i : Fin (k + 1) =>
      decide (G.accepts (Fin.snoc (α := fun _ => X) xs x i)
        (Fin.snoc (α := fun _ => Y) ys y i) true false)) =
      Fin.snoc (fun i : Fin k => decide (G.accepts (xs i) (ys i) true false))
        (decide (G.accepts x y true false)) := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  have hdec2 := decide_xorPow_accepts_true_false G k xs ys
  rw [hdec1, hdec_snoc, Cslib.parity_snoc, ← hdec2, signVal_xor]
  dsimp only [xorPow]
  ring

/-- **CSUU Theorem 1 (`k`-fold XOR composition)**
([Cleve, Slofstra, Unger, Upadhyay, Theorem 1][CleveSlofstraUngerUpadhyay2008]):
`β*(G^{⊕k}) = β*(G)^k` for all `k : ℕ`. -/
theorem xorBias_xorPow {X Y : Type*} [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsStrictXORGame) (k : ℕ) :
    (G.xorPow k).xorBias = G.xorBias ^ k := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  induction k with
  | zero =>
    rw [pow_zero, (isStrictXORGame_xorPow G 0).xorBias_eq]
    have hq : (G.xorPow 0).quantumValue = 1 := by
      apply le_antisymm (G.xorPow 0 |>.quantumValue_le_one)
      let S := QuantumStrategy.ofDeterministic
        (fun _ : Fin 0 → X => false) (fun _ : Fin 0 → Y => false)
      calc (1 : ℝ) = (G.xorPow 0).winProb (fun _ => false) (fun _ => false) := by
            rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
            have huniv : {q : (Fin 0 → X) × (Fin 0 → Y) |
                (G.xorPow 0).accepts q.1 q.2 false false} = Set.univ := by
              ext ⟨x, y⟩
              simp [xorPow, Cslib.parity, Cslib.parityOn]
            rw [huniv]
            simp only [Set.mem_univ, ↓reduceIte]
            exact (Cslib.Probability.PMF.sum_toReal _).symm
        _ = (G.xorPow 0).quantumWinProb S := ((G.xorPow 0).quantumWinProb_ofDeterministic _ _).symm
        _ ≤ (G.xorPow 0).quantumValue := (G.xorPow 0).quantumWinProb_le_quantumValue S
    rw [hq]
    norm_num
  | succ k ih =>
    let eX : (Fin k → X) × X ≃ (Fin (k + 1) → X) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun f => (Fin.init f, f (Fin.last k))
        left_inv := fun ⟨xs, x⟩ => Prod.ext (by ext i; simp) (by simp)
        right_inv := fun f => Fin.snoc_init_self f }
    let eY : (Fin k → Y) × Y ≃ (Fin (k + 1) → Y) :=
      { toFun := fun q => Fin.snoc q.1 q.2
        invFun := fun g => (Fin.init g, g (Fin.last k))
        left_inv := fun ⟨ys, y⟩ => Prod.ext (by ext i; simp) (by simp)
        right_inv := fun g => Fin.snoc_init_self g }
    have heX : (⇑eX : (Fin k → X) × X → Fin (k + 1) → X) = fun p => Fin.snoc p.1 p.2 := rfl
    have heY : (⇑eY : (Fin k → Y) × Y → Fin (k + 1) → Y) = fun q => Fin.snoc q.1 q.2 := rfl
    rw [pow_succ, ← ih, ← bilinearOpt_xorWeightMatrix (isStrictXORGame_xorPow G (k + 1)).1,
      ← bilinearOpt_submatrix (G.xorPow (k + 1)).xorWeightMatrix eX eY,
      heX, heY, xorWeightMatrix_xorPow_succ hG k, bilinearOpt_kronecker,
      bilinearOpt_xorWeightMatrix (isStrictXORGame_xorPow G k).1,
      bilinearOpt_xorWeightMatrix hG.1]

/-- Winning-probability form of CSUU Theorem 1:
`ω*(G^{⊕k}) = (1 + (2 · ω*(G) - 1)^k) / 2`. -/
theorem quantumValue_xorPow {X Y : Type*} [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsStrictXORGame) (k : ℕ) :
    (G.xorPow k).quantumValue = (1 + (2 * G.quantumValue - 1) ^ k) / 2 := by
  rw [(isStrictXORGame_xorPow G k).quantumValue_eq_half_add_half_bias, xorBias_xorPow hG k,
    hG.xorBias_eq]

end ParallelRepetition

end TwoProverGame

/-! ### Operational tensor-XOR strategies and multi-bit parity equivalence -/

namespace QuantumStrategy

/-- Pushforward of a quantum strategy along answer-relabelling maps `fA : A → A'`, `fB : B → B'`,
delegating to `Cslib.Quantum.POVM.map`. -/
noncomputable def mapAnswers {X Y A B A' B' ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y A B ι κ) (fA : A → A') (fB : B → B') :
    QuantumStrategy X Y A' B' ι κ where
  state := S.state
  norm_state := S.norm_state
  alice x := (S.alice x).map fA
  bob y := (S.bob y).map fB

@[simp] theorem mapAnswers_state {X Y A B A' B' ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y A B ι κ) (fA : A → A') (fB : B → B') :
    (S.mapAnswers fA fB).state = S.state := by
  rfl

theorem answers_mapAnswers {X Y A B A' B' ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y A B ι κ) (fA : A → A') (fB : B → B') (x : X) (y : Y) :
    (S.mapAnswers fA fB).answers x y = (S.answers x y).map (Prod.map fA fB) := by
  simp only [QuantumStrategy.answers, mapAnswers, Quantum.POVM.kronecker_map,
    Quantum.POVM.measure_map]

theorem prob_mapAnswers {X Y A B A' B' ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y A B ι κ) (fA : A → A') (fB : B → B')
    (x : X) (y : Y) (a' : A') (b' : B') :
    (S.mapAnswers fA fB).prob x y a' b' =
      ∑ a ∈ Finset.univ.filter (fun a => fA a = a'),
        ∑ b ∈ Finset.univ.filter (fun b => fB b = b'), S.prob x y a b := by
  simp only [QuantumStrategy.prob, POVM.prob, mapAnswers, Quantum.POVM.kronecker_map,
    Quantum.POVM.map_effect, Matrix.sum_mulVec, _root_.dotProduct_sum, Complex.re_sum,
    Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : fA a = a'
  · simp only [ha, ↓reduceIte]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : fB b = b' <;> simp [ha, hb, Quantum.POVM.kronecker]
  · simp [ha]

/-- Pushforward of two independent quantum strategies `S₁ ⊗ S₂` along answer parity `a₁ ^^ a₂`,
providing an operational strategy for `G₁.xorProd G₂` winning with bias
`2(ω_q(S₁) - 1/2) · 2(ω_q(S₂) - 1/2)`. -/
noncomputable def xorTensor {X₁ Y₁ X₂ Y₂ ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype κ₁] [DecidableEq κ₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ₂] [DecidableEq κ₂]
    (S₁ : QuantumStrategy X₁ Y₁ Bool Bool ι₁ κ₁) (S₂ : QuantumStrategy X₂ Y₂ Bool Bool ι₂ κ₂) :
    QuantumStrategy (X₁ × X₂) (Y₁ × Y₂) Bool Bool (ι₁ × ι₂) (κ₁ × κ₂) :=
  (S₁.tensor S₂).mapAnswers (fun p => p.1 ^^ p.2) (fun p => p.1 ^^ p.2)

theorem answers_xorTensor {X₁ Y₁ X₂ Y₂ ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype κ₁] [DecidableEq κ₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ₂] [DecidableEq κ₂]
    (S₁ : QuantumStrategy X₁ Y₁ Bool Bool ι₁ κ₁) (S₂ : QuantumStrategy X₂ Y₂ Bool Bool ι₂ κ₂)
    (x : X₁ × X₂) (y : Y₁ × Y₂) :
    (S₁.xorTensor S₂).answers x y =
      (S₁.answers x.1 y.1).bind fun ab₁ =>
        (S₂.answers x.2 y.2).map fun ab₂ => (ab₁.1 ^^ ab₂.1, ab₁.2 ^^ ab₂.2) := by
  rw [xorTensor, answers_mapAnswers, answers_tensor, PMF.map_comp, PMF.map_bind]
  congr 1
  funext ab₁
  exact PMF.map_comp _ _ _

private theorem correlation_eq_sum_signVal {X Y ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y Bool Bool ι κ) (x : X) (y : Y) :
    S.correlation x y = ∑ a : Bool, ∑ b : Bool, signVal a * signVal b * S.prob x y a b := by
  rw [S.correlation_eq x y]
  simp_rw [Fintype.sum_bool]
  simp [signVal]
  ring

theorem correlation_xorTensor {X₁ Y₁ X₂ Y₂ ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype κ₁] [DecidableEq κ₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ₂] [DecidableEq κ₂]
    (S₁ : QuantumStrategy X₁ Y₁ Bool Bool ι₁ κ₁) (S₂ : QuantumStrategy X₂ Y₂ Bool Bool ι₂ κ₂)
    (x : X₁ × X₂) (y : Y₁ × Y₂) :
    (S₁.xorTensor S₂).correlation x y = S₁.correlation x.1 y.1 * S₂.correlation x.2 y.2 := by
  rw [correlation_eq_sum_signVal, correlation_eq_sum_signVal, correlation_eq_sum_signVal]
  simp [xorTensor, prob_mapAnswers, prob_tensor, Finset.sum_filter,
    Fintype.sum_prod_type, signVal]
  ring

theorem correlation_mapAnswers {X Y A B ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y A B ι κ) (fA : A → Bool) (fB : B → Bool) (x : X) (y : Y) :
    (S.mapAnswers fA fB).correlation x y =
      ∑ a : A, ∑ b : B, signVal (fA a) * signVal (fB b) * S.prob x y a b := by
  rw [correlation_eq_sum_signVal]
  have hinner (a' b' : Bool) :
      signVal a' * signVal b' * (S.mapAnswers fA fB).prob x y a' b' =
        ∑ a : A, ∑ b : B,
          if fA a = a' ∧ fB b = b' then signVal a' * signVal b' * S.prob x y a b else 0 := by
    rw [prob_mapAnswers, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by simp [ha]
    · rw [mul_zero]
      exact (Finset.sum_eq_zero fun b _ => by simp [ha]).symm
  simp_rw [hinner, Fintype.sum_bool]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  cases fA a <;> cases fB b <;> simp [signVal]

end QuantumStrategy

namespace TwoProverGame

theorem quantumWinProb_xorProd_xorTensor {X₁ Y₁ X₂ Y₂ ι₁ κ₁ ι₂ κ₂ : Type*}
    [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype κ₁] [DecidableEq κ₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ₂] [DecidableEq κ₂]
    {G₁ : TwoProverGame X₁ Y₁ Bool Bool} {G₂ : TwoProverGame X₂ Y₂ Bool Bool}
    (h₁ : G₁.IsStrictXORGame) (h₂ : G₂.IsStrictXORGame)
    (S₁ : QuantumStrategy X₁ Y₁ Bool Bool ι₁ κ₁) (S₂ : QuantumStrategy X₂ Y₂ Bool Bool ι₂ κ₂) :
    (G₁.xorProd G₂).quantumWinProb (S₁.xorTensor S₂) - 1 / 2 =
      2 * (G₁.quantumWinProb S₁ - 1 / 2) * (G₂.quantumWinProb S₂ - 1 / 2) := by
  classical
  let _ := Fintype.ofFinite X₁
  let _ := Fintype.ofFinite Y₁
  let _ := Fintype.ofFinite X₂
  let _ := Fintype.ofFinite Y₂
  have h1 := quantumWinProb_sub_trivialWinProb h₁.1 S₁
  have h2 := quantumWinProb_sub_trivialWinProb h₂.1 S₂
  have h12 := quantumWinProb_sub_trivialWinProb (isStrictXORGame_xorProd G₁ G₂).1 (S₁.xorTensor S₂)
  rw [h₁.trivialWinProb_eq_half] at h1
  rw [h₂.trivialWinProb_eq_half] at h2
  rw [(isStrictXORGame_xorProd G₁ G₂).trivialWinProb_eq_half] at h12
  rw [h12, h1, h2]
  have hW : (∑ x : X₁ × X₂, ∑ y : Y₁ × Y₂,
      ((G₁.xorProd G₂).questions (x, y)).toReal *
        (G₁.xorProd G₂).xorCoeff x y * (S₁.xorTensor S₂).correlation x y) =
      (∑ x₁ : X₁, ∑ y₁ : Y₁,
        (G₁.questions (x₁, y₁)).toReal * G₁.xorCoeff x₁ y₁ * S₁.correlation x₁ y₁) *
        (∑ x₂ : X₂, ∑ y₂ : Y₂,
          (G₂.questions (x₂, y₂)).toReal * G₂.xorCoeff x₂ y₂ * S₂.correlation x₂ y₂) := by
    simp_rw [← xorWeightMatrix_apply, xorWeightMatrix_xorProd h₁ h₂,
      QuantumStrategy.correlation_xorTensor]
    exact sum_kronecker_mul G₁.xorWeightMatrix G₂.xorWeightMatrix S₁.correlation S₂.correlation
  rw [hW]
  ring

theorem quantumWinProb_mapAnswers {X Y A B A' B' ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A'] [DecidableEq B'] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G' : TwoProverGame X Y A' B') (P : X → Y → A → B → Prop)
    (fA : A → A') (fB : B → B')
    (hiff : ∀ x y a b, P x y a b ↔ G'.accepts x y (fA a) (fB b))
    (S : QuantumStrategy X Y A B ι κ) :
    ({ questions := G'.questions, accepts := P } : TwoProverGame X Y A B).quantumWinProb S =
      G'.quantumWinProb (S.mapAnswers fA fB) := by
  let G : TwoProverGame X Y A B := { questions := G'.questions, accepts := P }
  have hmap : (G'.questions.bind fun q =>
      ((S.mapAnswers fA fB).answers q.1 q.2).map fun ab => (q, ab)) =
      (G'.questions.bind fun q => (S.answers q.1 q.2).map fun ab => (q, ab)).map
        (Prod.map id (Prod.map fA fB)) := by
    rw [PMF.map_bind]
    congr 1
    funext q
    simp only [QuantumStrategy.answers_mapAnswers, PMF.map_comp]
    rfl
  have hpre : Prod.map id (Prod.map fA fB) ⁻¹' {z | G'.AcceptsRound z} =
      {z | G.AcceptsRound z} := by
    ext ⟨⟨x, y⟩, a, b⟩
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map_apply, id_eq,
      TwoProverGame.acceptsRound_eq] using (hiff x y a b).symm
  change G.quantumWinProb S = G'.quantumWinProb (S.mapAnswers fA fB)
  rw [TwoProverGame.quantumWinProb, TwoProverGame.quantumWinProb,
    G.answersWinProb_eq, G'.answersWinProb_eq]
  dsimp only [G]
  rw [hmap, PMF.toOuterMeasure_map_apply, hpre]

/-- The multi-bit answer parity game `xorParityPow G k` (`Fin k → Bool` answers) has the **exact
same entangled value** as the single-bit XOR power game `xorPow G k`. -/
theorem quantumValue_xorParityPow {X Y : Type*} [Finite X] [Finite Y]
    (G : TwoProverGame X Y Bool Bool) (k : ℕ) :
    (G.xorParityPow k).quantumValue = (G.xorPow k).quantumValue := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  apply le_antisymm
  · refine (G.xorParityPow k).quantumValue_le ((G.xorPow k).quantumValue_nonneg)
      fun {ι κ _ _ _ _} S => ?_
    let S' := S.mapAnswers (Cslib.parity k) (Cslib.parity k)
    have hwin := quantumWinProb_mapAnswers (G.xorPow k) (G.xorParityPow k).accepts
      (Cslib.parity k) (Cslib.parity k) (fun _ _ _ _ => by simp [xorParityPow, xorPow]) S
    change (G.xorParityPow k).quantumWinProb S = (G.xorPow k).quantumWinProb S' at hwin
    exact hwin ▸ (G.xorPow k).quantumWinProb_le_quantumValue S'
  · cases k with
    | zero =>
      refine (G.xorPow 0).quantumValue_le ((G.xorParityPow 0).quantumValue_nonneg)
        fun {ι κ _ _ _ _} S => ?_
      have h1 : (G.xorPow 0).quantumWinProb S ≤ 1 := (G.xorPow 0).quantumWinProb_le_one S
      let S₀ := QuantumStrategy.ofDeterministic
        (fun _ : Fin 0 → X => fun _ : Fin 0 => false)
        (fun _ : Fin 0 → Y => fun _ : Fin 0 => false)
      have hwin0 : (G.xorParityPow 0).winProb (fun _ _ => false) (fun _ _ => false) = 1 := by
        rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        have huniv : {q : (Fin 0 → X) × (Fin 0 → Y) |
            (G.xorParityPow 0).accepts q.1 q.2 (fun _ => false) (fun _ => false)} = Set.univ := by
          ext ⟨x, y⟩
          simp [xorParityPow, Cslib.parity, Cslib.parityOn]
        rw [huniv]
        simp only [Set.mem_univ, ↓reduceIte]
        exact Cslib.Probability.PMF.sum_toReal _
      have hq0 : 1 = (G.xorParityPow 0).quantumWinProb S₀ := by
        rw [(G.xorParityPow 0).quantumWinProb_ofDeterministic _ _, hwin0]
      exact h1.trans (hq0 ▸ (G.xorParityPow 0).quantumWinProb_le_quantumValue S₀)
    | succ n =>
      refine (G.xorPow (n + 1)).quantumValue_le ((G.xorParityPow (n + 1)).quantumValue_nonneg)
        fun {ι κ _ _ _ _} S => ?_
      let emb : Bool → (Fin (n + 1) → Bool) := fun b i => if i = 0 then b else false
      have hemb (b : Bool) : Cslib.parity (n + 1) (emb b) = b := by
        simp only [Cslib.parity, Cslib.parityOn_eq_sum]
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp [emb]
        · intro i _ hi
          change (if i = 0 then b else false) = false
          split_ifs with h
          · exact (hi h).elim
          · rfl
        · intro h
          simp at h
      let S' := S.mapAnswers emb emb
      have hwin := quantumWinProb_mapAnswers (G.xorParityPow (n + 1))
        (G.xorPow (n + 1)).accepts emb emb
        (fun x y a b => by simp [xorPow, xorParityPow, hemb]) S
      change (G.xorPow (n + 1)).quantumWinProb S = (G.xorParityPow (n + 1)).quantumWinProb S'
        at hwin
      exact hwin ▸ (G.xorParityPow (n + 1)).quantumWinProb_le_quantumValue S'

/-- Explicit entangled value of the `k`-fold `(Fin k → Bool)`-answer XOR composition:
`ω*(xorParityPow G k) = (1 + (2 · ω*(G) - 1)^k) / 2`. -/
theorem quantumValue_xorParityPow_eq {X Y : Type*} [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsStrictXORGame) (k : ℕ) :
    (G.xorParityPow k).quantumValue = (1 + (2 * G.quantumValue - 1) ^ k) / 2 := by
  rw [quantumValue_xorParityPow G k, quantumValue_xorPow hG k]

end TwoProverGame

end Cslib.PCP
