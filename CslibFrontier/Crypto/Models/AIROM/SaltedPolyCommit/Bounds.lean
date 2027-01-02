/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit.Defs
public import CslibFrontier.Crypto.Negligible
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit.Reduction
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Bounds for Salted KZG Batch Polynomial Commitments

Lifts the `(P, T)`-`BF-ROM` theorems in
`CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit.Reduction` through bit-fixing presampling
(`Cslib.Crypto.AIROM.airom_to_bfrom_search_of_le` and
`Cslib.Crypto.AIROM.airom_to_bfrom_search_two_of_le`) to:

* **Unconditional batching soundness** (`airom_polyBatchSound_le`, `airom_polyBatchSound_le_two`,
  junk-free `S = 0` `rom_polyBatchSound_le`, and sharp `Filter.Eventually`
  `negligible_airom_polyBatchSound`).
* **Conditional batch evaluation binding** (`airom_polyBatchBind_le_of_singleBind_le`,
  `airom_polyBatchBind_le_two_of_singleBind_le`, junk-free `S = 0`
  `rom_polyBatchBind_le_of_singleBind_le`, and sharp `Filter.Eventually`
  `negligible_airom_polyBatchBind_of_singleBind_le`).
* **Closed `T = 1` non-vacuity examples** (`concrete_T1_polyBatchSound_lt_quarter` over `ZMod 257`
  and `asymptotic_T1_polyBatchSound_negligible` over a prime field family `ZMod (p n)`).

**Scope disclosure (intermediate reduction steps, #25914):** While all `polyBatchSound` theorems
are unconditional, the `polyBatchBind` theorems are conditional reduction steps rather than
standalone computational `t`-SDH / evaluation-binding security theorems: each assumes an explicit
bound directly on `polySingleBindGame` for every `P`-bit-fixing oracle `O` and advice string
`sigma`, with no adversary efficiency class or reduction efficiency certificate.
-/

namespace Cslib.Crypto.AIROM.SaltedPolyCommit

open Cslib.ProbOracleComp
open scoped NNReal

/-! ### Concrete `(S, T)`-`AI-ROM` and Pure-ROM (`S = 0`) Bounds -/

section ConcreteAIROM

variable {F G₁ G₂ Gₜ Salt : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]

/-- Unconditional concrete `(S, T)`-`AI-ROM` batching-soundness bound for any `1 <= P` and
`0 < slack`. -/
public theorem airom_polyBatchSound_le {d m S T P : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (srs : PolyCommitSrs G₁ G₂ d)
    (A : BatchSoundAdversary G₁ F Salt m S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (polyBatchSoundGame e g₁ g₂ srs A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (polyBatchSoundExp e g₁ g₂ srs)
    (fun _ hB => isQueryBounded_polyBatchSoundExp e g₁ g₂ srs hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_polyBatchSound_le e g₁ g₂ srs O (A.online σ) (hA.online_bounded σ)

/-- Unconditional `(S, T)`-`AI-ROM` batching-soundness specialization in the regime
`(S + slack) * (T + 1) <= P`, where the presampling multiplier is at most `2`. -/
public theorem airom_polyBatchSound_le_two {d m S T P : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (srs : PolyCommitSrs G₁ G₂ d)
    (A : BatchSoundAdversary G₁ F Salt m S) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (polyBatchSoundGame e g₁ g₂ srs A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
            (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (polyBatchSoundExp e g₁ g₂ srs)
    (fun _ hB => isQueryBounded_polyBatchSoundExp e g₁ g₂ srs hB) A hA hslack hregime fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_polyBatchSound_le e g₁ g₂ srs O (A.online σ) (hA.online_bounded σ)

/-- **Junk-free pure-ROM (`S = 0`) batching-soundness corollary.** No presampling budget `P` or
slack appears. -/
public theorem rom_polyBatchSound_le {d m T : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (srs : PolyCommitSrs G₁ G₂ d)
    (A : BatchSoundAdversary G₁ F Salt m 0) (hA : A.IsQueryBounded T) :
    (Game.succProbability (polyBatchSoundGame e g₁ g₂ srs A) : ℝ) ≤
      (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  rw [polyBatchSoundGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_polyBatchSound_le (P := 0) e g₁ g₂ srs ⟨∅, le_rfl, fun _ => 0⟩
      (A.online Fin.elim0) (hA.online_bounded Fin.elim0)

/-- Conditional reduction step (#25914): lifts `bfrom_polyBatchBind_le_of_singleBind_le` through
bit-fixing presampling for any `1 <= P` and `0 < slack`. -/
public theorem airom_polyBatchBind_le_of_singleBind_le {d m S T P : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (A : BatchBindAdversary G₁ G₂ F Salt d m S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack eps : ℝ} (hslack : 0 < slack)
    (hSingle : ∀ (O : BitFixingOracle (Salt × BatchStatement G₁ F m) F P) (σ : BitString S),
      (Game.succProbability (polySingleBindGame e g₁ g₂ O (A.online σ)) : ℝ) ≤ eps) :
    (Game.succProbability (polyBatchBindGame e g₁ g₂ A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) + eps) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (polyBatchBindExp e g₁ g₂)
    (fun _ hB => isQueryBounded_polyBatchBindExp e g₁ g₂ hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_polyBatchBind_le_of_singleBind_le e g₁ g₂ O (A.online σ)
        (hA.online_bounded σ) (hSingle O σ)

/-- Conditional reduction step (#25914): specializes `airom_polyBatchBind_le_of_singleBind_le` to
the regime `(S + slack) * (T + 1) <= P`. -/
public theorem airom_polyBatchBind_le_two_of_singleBind_le {d m S T P : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (A : BatchBindAdversary G₁ G₂ F Salt d m S) (hA : A.IsQueryBounded T)
    {slack eps : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ))
    (hSingle : ∀ (O : BitFixingOracle (Salt × BatchStatement G₁ F m) F P) (σ : BitString S),
      (Game.succProbability (polySingleBindGame e g₁ g₂ O (A.online σ)) : ℝ) ≤ eps) :
    (Game.succProbability (polyBatchBindGame e g₁ g₂ A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
            (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) + eps) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (polyBatchBindExp e g₁ g₂)
    (fun _ hB => isQueryBounded_polyBatchBindExp e g₁ g₂ hB) A hA hslack hregime fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_polyBatchBind_le_of_singleBind_le e g₁ g₂ O (A.online σ)
        (hA.online_bounded σ) (hSingle O σ)

/-- **Junk-free pure-ROM (`S = 0`) batch evaluation-binding corollary.** Conditional reduction step
(#25914) with no presampling budget `P` or slack. -/
public theorem rom_polyBatchBind_le_of_singleBind_le {d m T : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (A : BatchBindAdversary G₁ G₂ F Salt d m 0) (hA : A.IsQueryBounded T)
    {eps : ℝ}
    (hSingle : (Game.succProbability (polySingleBindGame e g₁ g₂
        ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤ eps) :
    (Game.succProbability (polyBatchBindGame e g₁ g₂ A) : ℝ) ≤
      (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) + eps := by
  rw [polyBatchBindGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_polyBatchBind_le_of_singleBind_le (P := 0) e g₁ g₂ ⟨∅, le_rfl, fun _ => 0⟩
      (A.online Fin.elim0) (hA.online_bounded Fin.elim0) hSingle

end ConcreteAIROM

/-! ### Sharp `Filter.Eventually` Asymptotic `Negligible` Lifts -/

section Asymptotic

private theorem presample_ratio_le {S T n cardSalt : ℕ} (hS : 1 ≤ S) :
    let P : ℕ := (S + n + 1) * (T + 1)
    (P : ℝ) / (cardSalt : ℝ) ≤
      (((n + 2) * (T + 1) : ℕ) : ℝ) * ((S : ℝ) / (cardSalt : ℝ)) := by
  intro P
  have hnat : P ≤ (n + 2) * (T + 1) * S := by
    dsimp only [P]
    calc (S + n + 1) * (T + 1) ≤ ((n + 2) * S) * (T + 1) :=
            Nat.mul_le_mul_right _ (by nlinarith)
      _ = (n + 2) * (T + 1) * S := by ring
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) (Nat.cast_nonneg _)

private theorem negligible_airom_batch_rhs {S T m cardSalt cardF : ℕ → ℕ} {extra : ℕ → ℝ≥0}
    (hT : PolynomiallyBounded T) (hm : PolynomiallyBounded m)
    (hSalt : Negligible fun n => (S n : ℝ≥0) / (cardSalt n : ℝ≥0))
    (hF : Negligible fun n => (1 : ℝ≥0) / (cardF n : ℝ≥0))
    (hextra : Negligible extra) :
    Negligible fun n =>
      2 * ((((n + 2) * (T n + 1) : ℕ) : ℝ≥0) * ((S n : ℝ≥0) / (cardSalt n : ℝ≥0)) +
        (((T n + 1) * m n : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / (cardF n : ℝ≥0)) + extra n) +
      ((2 : ℝ≥0) ^ (n + 1))⁻¹ := by
  have hpolySalt : PolynomiallyBounded fun n => (n + 2) * (T n + 1) := by fun_prop
  have hpolyF : PolynomiallyBounded fun n => (T n + 1) * m n := by fun_prop
  have h1 := hSalt.polynomiallyBounded_mul hpolySalt
  have h2 := hF.polynomiallyBounded_mul hpolyF
  have h3 : Negligible fun n => ((2 : ℝ≥0) ^ (n + 1))⁻¹ := by negligible
  exact (((h1.add h2).add hextra).polynomiallyBounded_mul (PolynomiallyBounded.const 2)).add h3

private theorem rom_polyBatchSound_le_of_eq_zero
    {F G₁ G₂ Gₜ Salt : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    {d m S T : ℕ} (hS : S = 0)
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (srs : PolyCommitSrs G₁ G₂ d)
    (A : BatchSoundAdversary G₁ F Salt m S) (hA : A.IsQueryBounded T) :
    (Game.succProbability (polyBatchSoundGame e g₁ g₂ srs A) : ℝ) ≤
      (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  subst hS
  exact rom_polyBatchSound_le e g₁ g₂ srs A hA

private theorem rom_polyBatchBind_le_of_eq_zero
    {F G₁ G₂ Gₜ Salt : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    {d m S T P : ℕ} (hS : S = 0)
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (A : BatchBindAdversary G₁ G₂ F Salt d m S) (hA : A.IsQueryBounded T)
    {eps : ℝ}
    (hSingle : ∀ (O : BitFixingOracle (Salt × BatchStatement G₁ F m) F P) (σ : BitString S),
      (Game.succProbability (polySingleBindGame e g₁ g₂ O (A.online σ)) : ℝ) ≤ eps) :
    (Game.succProbability (polyBatchBindGame e g₁ g₂ A) : ℝ) ≤
      (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) + eps := by
  subst hS
  have heq : polySingleBindGame e g₁ g₂ ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0) =
      polySingleBindGame e g₁ g₂ ⟨∅, Nat.zero_le P, fun _ => 0⟩ (A.online Fin.elim0) := by
    simp only [polySingleBindGame, bfromGame, evalAgainstOracle,
      BitFixingOracle.toPMF_empty_eq_uniformOracle]
  refine rom_polyBatchBind_le_of_singleBind_le e g₁ g₂ A hA ?_
  rw [heq]
  exact hSingle ⟨∅, Nat.zero_le P, fun _ => 0⟩ Fin.elim0

/-- **Sharp Asymptotic `AI-ROM` Batching-Soundness Theorem.**
Unconditionally proves `Negligible` batching-soundness failure for any polynomially bounded `T` and
`m` whenever `S n / |Salt n|` and `1 / |F n|` are negligible (no `2 ^ n <= |Salt n|`,
`2 ^ n <= |F n|`, or `PolynomiallyBounded S` hypotheses required, and pure-ROM `S n = 0` families
are included). -/
public theorem negligible_airom_polyBatchSound
    {F G₁ G₂ Gₜ Salt : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (F n) (G₁ n)]
    [∀ n, Fintype (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (F n) (G₂ n)]
    [∀ n, AddCommGroup (Gₜ n)] [∀ n, Module (F n) (Gₜ n)] [∀ n, DecidableEq (Gₜ n)]
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    {d m S T : ℕ → ℕ}
    (e : ∀ n, G₁ n →ₗ[F n] G₂ n →ₗ[F n] Gₜ n)
    (g₁ : ∀ n, G₁ n) (g₂ : ∀ n, G₂ n)
    (srs : ∀ n, PolyCommitSrs (G₁ n) (G₂ n) (d n))
    (A : ∀ n, BatchSoundAdversary (G₁ n) (F n) (Salt n) (m n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hT : PolynomiallyBounded T) (hm : PolynomiallyBounded m)
    (hSalt : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hF : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) :
    Negligible fun n =>
      Game.succProbability (polyBatchSoundGame (e n) (g₁ n) (g₂ n) (srs n) (A n)) := by
  refine negligible_of_eventually_le
    (negligible_airom_batch_rhs hT hm hSalt hF (by negligible : Negligible fun _ => (0 : ℝ≥0))) ?_
  filter_upwards [hA] with n hAn
  rcases Nat.eq_zero_or_pos (S n) with hS0 | hSpos
  · have hbd := rom_polyBatchSound_le_of_eq_zero hS0 (e n) (g₁ n) (g₂ n) (srs n) (A n) hAn
    apply NNReal.coe_le_coe.mp
    push_cast at hbd ⊢
    rw [mul_one_div]
    have hnonneg1 : 0 ≤ (((n : ℝ) + 2) * ((T n : ℝ) + 1) *
        ((S n : ℝ) / (Fintype.card (Salt n) : ℝ))) := by positivity
    have hnonneg2 : 0 ≤ ((T n : ℝ) + 1) * (m n : ℝ) / (Fintype.card (F n) : ℝ) := by positivity
    have hnonneg3 : 0 ≤ (((2 : ℝ) ^ (n + 1))⁻¹) := by positivity
    linarith
  · have hregime : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + 1 : ℕ) : ℝ) ≤
        (((S n + n + 1) * (T n + 1) : ℕ) : ℝ) := by
      apply le_of_eq
      push_cast
      ring
    have hbd := airom_polyBatchSound_le_two (e n) (g₁ n) (g₂ n) (srs n) (A n) hAn
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hregime
    have hP := presample_ratio_le (S := S n) (T := T n) (n := n)
      (cardSalt := Fintype.card (Salt n)) hSpos
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hbd
    apply NNReal.coe_le_coe.mp
    push_cast at hbd hP ⊢
    rw [mul_one_div]
    linarith

/-- **Sharp Asymptotic `AI-ROM` Batch Evaluation-Binding Reduction Step (#25914).**
Conditional reduction step lifting `airom_polyBatchBind_le_two_of_singleBind_le` with presampling
budget `P n = (S n + n + 1) * (T n + 1)`. Requires only `Negligible (S n / |Salt n|)`,
`Negligible (1 / |F n|)`, and `Negligible eps` (no `2 ^ n <= |Salt n|` or `2 ^ n <= |F n|`
hypotheses, and pure-ROM `S n = 0` families are included). -/
public theorem negligible_airom_polyBatchBind_of_singleBind_le
    {F G₁ G₂ Gₜ Salt : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (F n) (G₁ n)]
    [∀ n, Fintype (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (F n) (G₂ n)]
    [∀ n, AddCommGroup (Gₜ n)] [∀ n, Module (F n) (Gₜ n)] [∀ n, DecidableEq (Gₜ n)]
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    {d m S T : ℕ → ℕ} {eps : ℕ → ℝ≥0}
    (e : ∀ n, G₁ n →ₗ[F n] G₂ n →ₗ[F n] Gₜ n)
    (g₁ : ∀ n, G₁ n) (g₂ : ∀ n, G₂ n)
    (A : ∀ n, BatchBindAdversary (G₁ n) (G₂ n) (F n) (Salt n) (d n) (m n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hT : PolynomiallyBounded T) (hm : PolynomiallyBounded m)
    (hSalt : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hF : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (F n) : ℝ≥0))
    (heps : Negligible eps)
    (hSingle : ∀ᶠ n in Filter.atTop,
      let P : ℕ := (S n + n + 1) * (T n + 1)
      ∀ (O : BitFixingOracle (Salt n × BatchStatement (G₁ n) (F n) (m n)) (F n) P)
        (σ : BitString (S n)),
        Game.succProbability (polySingleBindGame (e n) (g₁ n) (g₂ n) O ((A n).online σ)) ≤
          eps n) :
    Negligible fun n => Game.succProbability (polyBatchBindGame (e n) (g₁ n) (g₂ n) (A n)) := by
  refine negligible_of_eventually_le (negligible_airom_batch_rhs hT hm hSalt hF heps) ?_
  filter_upwards [hA, hSingle] with n hAn hSn
  rcases Nat.eq_zero_or_pos (S n) with hS0 | hSpos
  · have hbd := rom_polyBatchBind_le_of_eq_zero hS0 (e n) (g₁ n) (g₂ n) (A n) hAn
      fun O σ => NNReal.coe_le_coe.mpr (hSn O σ)
    apply NNReal.coe_le_coe.mp
    push_cast at hbd ⊢
    rw [mul_one_div]
    have hnonneg1 : 0 ≤ (((n : ℝ) + 2) * ((T n : ℝ) + 1) *
        ((S n : ℝ) / (Fintype.card (Salt n) : ℝ))) := by positivity
    have hnonneg2 : 0 ≤ ((T n : ℝ) + 1) * (m n : ℝ) / (Fintype.card (F n) : ℝ) := by positivity
    have hnonneg3 : 0 ≤ (eps n : ℝ) := (eps n).coe_nonneg
    have hnonneg4 : 0 ≤ (((2 : ℝ) ^ (n + 1))⁻¹) := by positivity
    linarith
  · have hregime : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + 1 : ℕ) : ℝ) ≤
        (((S n + n + 1) * (T n + 1) : ℕ) : ℝ) := by
      apply le_of_eq
      push_cast
      ring
    have hbd := airom_polyBatchBind_le_two_of_singleBind_le (e n) (g₁ n) (g₂ n) (A n) hAn
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hregime
      fun O σ => NNReal.coe_le_coe.mpr (hSn O σ)
    have hP := presample_ratio_le (S := S n) (T := T n) (n := n)
      (cardSalt := Fintype.card (Salt n)) hSpos
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hbd
    apply NNReal.coe_le_coe.mp
    push_cast at hbd hP ⊢
    rw [mul_one_div]
    linarith

end Asymptotic

/-! ### Closed `T = 1` Non-Vacuity Examples -/

section NonVacuity

/-- Closed concrete `T = 1` non-vacuity example over `ZMod 257`, `Salt = BitString 16`, `S = 4`,
`d = 2`, `m = 2`, making one online random-oracle query and satisfying `< 1 / 4`. -/
public theorem concrete_T1_polyBatchSound_lt_quarter :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let srs := PolyCommitSrs.setup (F := ZMod 257) (1 : ZMod 257) (1 : ZMod 257) 2 7
    let stmt0 : BatchStatement (ZMod 257) (ZMod 257) 2 :=
      ⟨![0, 0], ![0, 0], ![1, -1], ![0, 0]⟩
    let A : BatchSoundAdversary (ZMod 257) (ZMod 257) (BitString 16) 2 4 :=
      { preprocess := fun _ _ => false
        online := fun _ a => do
          let _ ← ProbOracleComp.query (a, stmt0)
          return stmt0 }
    A.IsQueryBounded 1 ∧
      (Game.succProbability (polyBatchSoundGame (LinearMap.mul (ZMod 257) (ZMod 257))
        1 1 srs A) : ℝ) < 1 / 4 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro srs stmt0 A
  have hq : A.IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ a =>
      (IsQueryBounded.query (a, stmt0)).bind (m := 0) fun _ => .pure _ 0
  refine ⟨hq, ?_⟩
  have hbd := airom_polyBatchSound_le_two (P := 16)
    (LinearMap.mul (ZMod 257) (ZMod 257)) 1 1 srs A hq (slack := 4) (by norm_num) (by norm_num)
  refine hbd.trans_lt ?_
  rw [Real.rpow_neg zero_le_two, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ZMod.card]
  norm_num

/-- Closed asymptotic `T = 1` non-vacuity example over a prime field family `ZMod (p n)` with
`p n >= 2 ^ n`, `Salt n = BitString n`, `S n = 1`, `d n = 2`, `m n = 2`. -/
public theorem asymptotic_T1_polyBatchSound_negligible :
    ∃ (p : ℕ → ℕ) (hp : ∀ n, Fact (Nat.Prime (p n))),
      (∀ n, 2 ^ n ≤ p n) ∧
        Negligible fun n =>
          letI : Fact (Nat.Prime (p n)) := hp n
          let srs := PolyCommitSrs.setup (F := ZMod (p n)) (1 : ZMod (p n)) (1 : ZMod (p n)) 2 0
          let stmt0 : BatchStatement (ZMod (p n)) (ZMod (p n)) 2 :=
            ⟨![0, 0], ![0, 0], ![1, -1], ![0, 0]⟩
          let A : BatchSoundAdversary (ZMod (p n)) (ZMod (p n)) (BitString n) 2 1 :=
            { preprocess := fun _ _ => false
              online := fun _ a => do
                let _ ← ProbOracleComp.query (a, stmt0)
                return stmt0 }
          Game.succProbability (polyBatchSoundGame (LinearMap.mul (ZMod (p n)) (ZMod (p n)))
            1 1 srs A) := by
  let p : ℕ → ℕ := fun n => Classical.choose (Nat.exists_infinite_primes (2 ^ n))
  have hp_ge : ∀ n, 2 ^ n ≤ p n := fun n =>
    (Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).1
  have hp_prime : ∀ n, Fact (Nat.Prime (p n)) := fun n =>
    ⟨(Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).2⟩
  refine ⟨p, hp_prime, hp_ge, ?_⟩
  have := hp_prime
  have hSalt : Negligible fun n =>
      ((1 : ℕ) : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) := by
    have hpow : Negligible fun n => ((2 : ℝ≥0) ^ n)⁻¹ := by negligible
    refine negligible_of_eventually_le hpow (Filter.Eventually.of_forall fun n => ?_)
    simp [BitString, div_eq_mul_inv]
  have hF : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (ZMod (p n)) : ℝ≥0) := by
    have hpow : Negligible fun n => ((2 : ℝ≥0) ^ n)⁻¹ := by negligible
    refine negligible_of_eventually_le hpow (Filter.Eventually.of_forall fun n => ?_)
    dsimp only
    rw [ZMod.card, one_div]
    exact inv_anti₀ (by positivity) (by exact_mod_cast hp_ge n)
  exact negligible_airom_polyBatchSound
    (F := fun n => ZMod (p n)) (G₁ := fun n => ZMod (p n))
    (G₂ := fun n => ZMod (p n)) (Gₜ := fun n => ZMod (p n))
    (Salt := fun n => BitString n) (d := fun _ => 2) (m := fun _ => 2)
    (S := fun _ => 1) (T := fun _ => 1)
    (fun n => LinearMap.mul (ZMod (p n)) (ZMod (p n))) (fun _ => 1) (fun _ => 1)
    (fun n => PolyCommitSrs.setup 1 1 2 0)
    (fun n => {
      preprocess := fun _ _ => false
      online := fun _ a => do
        let _ ← ProbOracleComp.query (a, ⟨![0, 0], ![0, 0], ![1, -1], ![0, 0]⟩)
        return ⟨![0, 0], ![0, 0], ![1, -1], ![0, 0]⟩ })
    (Filter.Eventually.of_forall fun _ =>
      AIROMAdversary.isQueryBounded_of_forall fun _ a =>
        (IsQueryBounded.query (a, _)).bind (m := 0) fun _ => .pure _ 0)
    (PolynomiallyBounded.const 1) (PolynomiallyBounded.const 2) hSalt hF

end NonVacuity

end Cslib.Crypto.AIROM.SaltedPolyCommit
