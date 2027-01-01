/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAccumulator.TargetBounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedAccumulator.CollisionBounds
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.Finset.Sampling
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Hash-Tree Accumulator Soundness in `BF-ROM` and `AI-ROM`

This umbrella module re-exports the salted interval-partition hash-tree accumulator model
(`Defs`, `Comp`) and its concrete `BF-ROM` / `AI-ROM` soundness bounds (`TargetBounds`,
`CollisionBounds`), and adds:

* Asymptotic `Negligible` soundness theorems with `Filter.Eventually` hypotheses (including
  `hA : Filter.Eventually (fun lam => (A lam).IsQueryBounded (T lam)) Filter.atTop` and the tight
  scaling `S lam * 2 ^ lam <= |Salt lam| * |Out lam|`, which admits canonical `lam`-bit salts and
  outputs even at `S lam = 0` or `S lam = 2 ^ lam`).
* Zero-query unsalted (`Salt = Unit`) preprocessing attacks against target-digest membership
  soundness, empty-set membership soundness, and universal contradiction-freeness.
* Concrete `salted_vs_unsalted_accumulator_separation` witness (`>= 1/2` unsalted vs `< 1/4`
  salted) and closed non-vacuity and cheating-satisfiability witnesses.

## Main results

* `Cslib.Crypto.AIROM.SaltedAccumulator.negligible_airom_saltedAccTargetPreimage`,
  `negligible_airom_saltedAccTargetMem`, `negligible_airom_saltedAccTargetNonMem`,
  `negligible_airom_saltedAccUniversal`: asymptotic `AI-ROM` soundness bounds.
* `Cslib.Crypto.AIROM.SaltedAccumulator.unsaltedAccTargetMemAdversary`,
  `succProbability_unsaltedAccTargetMem_ge`, `half_le_succProbability_unsaltedAccTargetMem`:
  zero-query unsalted target-digest membership break.
* `Cslib.Crypto.AIROM.SaltedAccumulator.unsaltedAccSetMemEmptyAdversary`,
  `succProbability_unsaltedAccSetMemEmpty_ge`: zero-query unsalted empty-set membership break.
* `Cslib.Crypto.AIROM.SaltedAccumulator.unsaltedAccUniversalAdversary`,
  `succProbability_unsaltedAccUniversal_eq_one`: zero-query unsalted universal soundness break.
* `Cslib.Crypto.AIROM.SaltedAccumulator.salted_vs_unsalted_accumulator_separation`:
  concrete separation (`>= 1/2` unsalted vs `< 1/4` salted).
-/

public section

namespace Cslib.Crypto.AIROM.SaltedAccumulator

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Asymptotic `AI-ROM` Soundness Theorems -/

private theorem target_term_le {Salt Out : Type} [Fintype Salt] [Nonempty Salt]
    [Fintype Out] [Nonempty Out]
    (lam S k : ℕ) (hOut : 2 ^ lam ≤ Fintype.card Out)
    (hSOut : S * 2 ^ lam ≤ Fintype.card Salt * Fintype.card Out) :
    (((S + (lam + 1)) * k : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ)) +
        (k : ℝ) / (Fintype.card Out : ℝ) ≤
      (((lam + 3) * k : ℕ) : ℝ) / (2 : ℝ) ^ lam := by
  have hS_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hO_pos : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos (α := Out)
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ lam := by positivity
  have hO' : (2 : ℝ) ^ lam ≤ (Fintype.card Out : ℝ) := by exact_mod_cast hOut
  have hSO' : (S : ℝ) * (2 : ℝ) ^ lam ≤ (Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ) := by
    exact_mod_cast hSOut
  have h1 : (S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ)) ≤ 1 / (2 : ℝ) ^ lam := by
    rw [div_le_div_iff₀ (mul_pos hS_pos hO_pos) h2_pos]
    linarith
  have hSalt1 : (1 : ℝ) ≤ (Fintype.card Salt : ℝ) := by exact_mod_cast Fintype.card_pos (α := Salt)
  have h2 : ((lam + 1 : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ)) ≤
      ((lam + 1 : ℕ) : ℝ) / (2 : ℝ) ^ lam := by
    have hden : (2 : ℝ) ^ lam ≤ (Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ) := by nlinarith
    exact div_le_div_of_nonneg_left (by positivity) h2_pos hden
  have h3 : (k : ℝ) / (Fintype.card Out : ℝ) ≤ (k : ℝ) / (2 : ℝ) ^ lam := by gcongr
  have hsplit : (((S + (lam + 1)) * k : ℕ) : ℝ) /
      ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ)) =
      (k : ℝ) * ((S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ)) +
        ((lam + 1 : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ))) := by
    push_cast
    ring
  rw [hsplit]
  have hmul : (k : ℝ) * ((S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ)) +
      ((lam + 1 : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ))) ≤
      (k : ℝ) * (1 / (2 : ℝ) ^ lam + ((lam + 1 : ℕ) : ℝ) / (2 : ℝ) ^ lam) := by
    gcongr
  calc _ ≤ (k : ℝ) * (1 / (2 : ℝ) ^ lam + ((lam + 1 : ℕ) : ℝ) / (2 : ℝ) ^ lam) +
          (k : ℝ) / (2 : ℝ) ^ lam := add_le_add hmul h3
    _ = (((lam + 3) * k : ℕ) : ℝ) / (2 : ℝ) ^ lam := by
        push_cast
        ring

/-- **Asymptotic `AI-ROM` Salted Target-Preimage Soundness.** Holds for polynomially bounded `T`,
eventually `T`-bounded adversaries, `2 ^ lam <= |Out lam|`, and tight advice scaling
`S lam * 2 ^ lam <= |Salt lam| * |Out lam|` (covering `S lam = 0` and `S lam = 2 ^ lam` when
`|Salt lam| = |Out lam| = 2 ^ lam`). -/
theorem negligible_airom_saltedAccTargetPreimage
    {Salt Elem Out : ℕ → Type}
    [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)] [∀ lam, DecidableEq (Salt lam)]
    [∀ lam, Fintype (Elem lam)] [∀ lam, DecidableEq (Elem lam)]
    [∀ lam, Fintype (Out lam)] [∀ lam, Nonempty (Out lam)] [∀ lam, DecidableEq (Out lam)]
    {S T : ℕ → ℕ} (hT : PolynomiallyBounded T)
    (hOut : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (Out lam))
    (hSOut : ∀ᶠ lam in Filter.atTop,
      S lam * 2 ^ lam ≤ Fintype.card (Salt lam) * Fintype.card (Out lam))
    (A : ∀ lam, AIROMAdversary (Salt lam × AccInput (Elem lam) (Out lam)) (Out lam) (S lam)
      (Salt lam × Out lam) (AccInput (Elem lam) (Out lam)))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam => Game.succProbability (saltedAccTargetPreimageGame (A lam))) := by
  let poly : ℕ → ℕ := fun lam => 2 * ((lam + 3) * (T lam + 1))
  have hpoly : PolynomiallyBounded poly :=
    (PolynomiallyBounded.const 2).mul
      ((PolynomiallyBounded.id.add (.const 3)).mul (hT.add (.const 1)))
  have hle : ∀ᶠ lam in Filter.atTop,
      (Game.succProbability (saltedAccTargetPreimageGame (A lam)) : ℝ) ≤
        (poly lam : ℝ) / (2 : ℝ) ^ lam + ((2 : ℝ) ^ (lam + 1))⁻¹ := by
    filter_upwards [hOut, hSOut, hA] with lam hO hSO hAl
    set P : ℕ := (S lam + (lam + 1)) * (T lam + 1)
    have hreg : ((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) * ((T lam + 1 : ℕ) : ℝ) ≤ (P : ℝ) := by
      dsimp only [P]
      push_cast
      exact le_rfl
    have hb := airom_saltedAccTargetPreimage_le_two (A lam) hAl ((lam + 1 : ℕ) : ℝ) hreg
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have ht := target_term_le lam (S lam) (T lam + 1) hO hSO
    refine hb.trans ?_
    have hrhs : 2 * ((((lam + 3) * (T lam + 1) : ℕ) : ℝ) / (2 : ℝ) ^ lam) =
        (poly lam : ℝ) / (2 : ℝ) ^ lam := by
      dsimp only [poly]
      push_cast
      ring
    linarith
  negligible eventually hle

/-- **Asymptotic `AI-ROM` Target-Digest Membership Soundness.** Holds under tight scaling
`S lam * 2 ^ lam <= |Salt lam| * |Out lam|` and `2 ^ lam <= |Out lam|`. -/
theorem negligible_airom_saltedAccTargetMem
    {Salt Elem Out : ℕ → Type}
    [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)] [∀ lam, DecidableEq (Salt lam)]
    [∀ lam, Fintype (Elem lam)] [∀ lam, LinearOrder (Elem lam)]
    [∀ lam, Fintype (Out lam)] [∀ lam, Nonempty (Out lam)] [∀ lam, DecidableEq (Out lam)]
    {S maxDepth T : ℕ → ℕ} (hD : PolynomiallyBounded maxDepth) (hT : PolynomiallyBounded T)
    (hOut : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (Out lam))
    (hSOut : ∀ᶠ lam in Filter.atTop,
      S lam * 2 ^ lam ≤ Fintype.card (Salt lam) * Fintype.card (Out lam))
    (A : ∀ lam, AIROMAdversary (Salt lam × AccInput (Elem lam) (Out lam)) (Out lam) (S lam)
      (Salt lam × Out lam) (Elem lam × AccWitness (Elem lam) (Out lam)))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam =>
      Game.succProbability (saltedAccTargetMemGame (maxDepth lam) (A lam))) := by
  let poly : ℕ → ℕ := fun lam => 2 * ((lam + 3) * (T lam + maxDepth lam + 1))
  have hpoly : PolynomiallyBounded poly :=
    (PolynomiallyBounded.const 2).mul
      ((PolynomiallyBounded.id.add (.const 3)).mul ((hT.add hD).add (.const 1)))
  have hle : ∀ᶠ lam in Filter.atTop,
      (Game.succProbability (saltedAccTargetMemGame (maxDepth lam) (A lam)) : ℝ) ≤
        (poly lam : ℝ) / (2 : ℝ) ^ lam + ((2 : ℝ) ^ (lam + 1))⁻¹ := by
    filter_upwards [hOut, hSOut, hA] with lam hO hSO hAl
    set P : ℕ := (S lam + (lam + 1)) * (T lam + maxDepth lam + 1)
    have hreg : ((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) *
        ((T lam + maxDepth lam + 1 : ℕ) : ℝ) ≤ (P : ℝ) := by
      dsimp only [P]
      push_cast
      exact le_rfl
    have hb := airom_saltedAccTargetMem_le_two (maxDepth := maxDepth lam) (A lam) hAl
      ((lam + 1 : ℕ) : ℝ) hreg
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have ht := target_term_le lam (S lam) (T lam + maxDepth lam + 1) hO hSO
    refine hb.trans ?_
    have hrhs : 2 * ((((lam + 3) * (T lam + maxDepth lam + 1) : ℕ) : ℝ) / (2 : ℝ) ^ lam) =
        (poly lam : ℝ) / (2 : ℝ) ^ lam := by
      dsimp only [poly]
      push_cast
      ring
    linarith
  negligible eventually hle

/-- **Asymptotic `AI-ROM` Target-Digest Non-Membership Soundness.** Holds under tight scaling
`S lam * 2 ^ lam <= |Salt lam| * |Out lam|` and `2 ^ lam <= |Out lam|`. -/
theorem negligible_airom_saltedAccTargetNonMem
    {Salt Elem Out : ℕ → Type}
    [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)] [∀ lam, DecidableEq (Salt lam)]
    [∀ lam, Fintype (Elem lam)] [∀ lam, LinearOrder (Elem lam)]
    [∀ lam, Fintype (Out lam)] [∀ lam, Nonempty (Out lam)] [∀ lam, DecidableEq (Out lam)]
    {S maxDepth T : ℕ → ℕ} (hD : PolynomiallyBounded maxDepth) (hT : PolynomiallyBounded T)
    (hOut : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (Out lam))
    (hSOut : ∀ᶠ lam in Filter.atTop,
      S lam * 2 ^ lam ≤ Fintype.card (Salt lam) * Fintype.card (Out lam))
    (A : ∀ lam, AIROMAdversary (Salt lam × AccInput (Elem lam) (Out lam)) (Out lam) (S lam)
      (Salt lam × Out lam) (Elem lam × AccWitness (Elem lam) (Out lam)))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam =>
      Game.succProbability (saltedAccTargetNonMemGame (maxDepth lam) (A lam))) := by
  let poly : ℕ → ℕ := fun lam => 2 * ((lam + 3) * (T lam + maxDepth lam + 1))
  have hpoly : PolynomiallyBounded poly :=
    (PolynomiallyBounded.const 2).mul
      ((PolynomiallyBounded.id.add (.const 3)).mul ((hT.add hD).add (.const 1)))
  have hle : ∀ᶠ lam in Filter.atTop,
      (Game.succProbability (saltedAccTargetNonMemGame (maxDepth lam) (A lam)) : ℝ) ≤
        (poly lam : ℝ) / (2 : ℝ) ^ lam + ((2 : ℝ) ^ (lam + 1))⁻¹ := by
    filter_upwards [hOut, hSOut, hA] with lam hO hSO hAl
    set P : ℕ := (S lam + (lam + 1)) * (T lam + maxDepth lam + 1)
    have hreg : ((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) *
        ((T lam + maxDepth lam + 1 : ℕ) : ℝ) ≤ (P : ℝ) := by
      dsimp only [P]
      push_cast
      exact le_rfl
    have hb := airom_saltedAccTargetNonMem_le_two (maxDepth := maxDepth lam) (A lam) hAl
      ((lam + 1 : ℕ) : ℝ) hreg
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have ht := target_term_le lam (S lam) (T lam + maxDepth lam + 1) hO hSO
    refine hb.trans ?_
    have hrhs : 2 * ((((lam + 3) * (T lam + maxDepth lam + 1) : ℕ) : ℝ) / (2 : ℝ) ^ lam) =
        (poly lam : ℝ) / (2 : ℝ) ^ lam := by
      dsimp only [poly]
      push_cast
      ring
    linarith
  negligible eventually hle

/-- **Asymptotic `AI-ROM` Universal Accumulator Soundness.** Holds for polynomially bounded
`(S, maxDepth, T)`, eventually `T`-bounded adversaries, `2 ^ lam <= |Salt lam|`, and
`2 ^ lam <= |Out lam|`. -/
theorem negligible_airom_saltedAccUniversal
    {Salt Elem Out : ℕ → Type}
    [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)] [∀ lam, DecidableEq (Salt lam)]
    [∀ lam, Fintype (Elem lam)] [∀ lam, LinearOrder (Elem lam)]
    [∀ lam, Fintype (Out lam)] [∀ lam, Nonempty (Out lam)] [∀ lam, DecidableEq (Out lam)]
    {S maxDepth T : ℕ → ℕ} (hS : PolynomiallyBounded S) (hD : PolynomiallyBounded maxDepth)
    (hT : PolynomiallyBounded T)
    (hSalt : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (Salt lam))
    (hOut : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (Out lam))
    (A : ∀ lam, AIROMAdversary (Salt lam × AccInput (Elem lam) (Out lam)) (Out lam) (S lam)
      (Salt lam)
      (Out lam × Elem lam × AccWitness (Elem lam) (Out lam) × AccWitness (Elem lam) (Out lam)))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam =>
      Game.succProbability (saltedAccUniversalGame (maxDepth lam) (A lam))) := by
  let P : ℕ → ℕ := fun lam => (S lam + (lam + 1)) * (T lam + 2 * maxDepth lam + 2)
  let Q : ℕ → ℕ := fun lam =>
    2 * (P lam + (T lam + 2 * maxDepth lam + 3) * (T lam + 2 * maxDepth lam + 3))
  have hQ : PolynomiallyBounded Q :=
    (PolynomiallyBounded.const 2).mul
      (((hS.add (PolynomiallyBounded.id.add (.const 1))).mul
        ((hT.add ((PolynomiallyBounded.const 2).mul hD)).add (.const 2))).add
      (((hT.add ((PolynomiallyBounded.const 2).mul hD)).add (.const 3)).mul
        ((hT.add ((PolynomiallyBounded.const 2).mul hD)).add (.const 3))))
  have hle : ∀ᶠ lam in Filter.atTop,
      (Game.succProbability (saltedAccUniversalGame (maxDepth lam) (A lam)) : ℝ) ≤
        (Q lam : ℝ) / (2 : ℝ) ^ lam + ((2 : ℝ) ^ (lam + 1))⁻¹ := by
    filter_upwards [hSalt, hOut, hA] with lam hSl hOl hAl
    have hreg : ((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) *
        ((T lam + 2 * maxDepth lam + 2 : ℕ) : ℝ) ≤ (P lam : ℝ) := by
      dsimp only [P]
      push_cast
      exact le_rfl
    have hb := airom_saltedAccUniversal_le_two (maxDepth := maxDepth lam) (A lam) hAl
      ((lam + 1 : ℕ) : ℝ) hreg
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hS' : (2 : ℝ) ^ lam ≤ (Fintype.card (Salt lam) : ℝ) := by exact_mod_cast hSl
    have hO' : (2 : ℝ) ^ lam ≤ (Fintype.card (Out lam) : ℝ) := by exact_mod_cast hOl
    have hsum : (P lam : ℝ) / (Fintype.card (Salt lam) : ℝ) +
        (((T lam + 2 * maxDepth lam + 3 : ℕ) : ℝ) ^ 2) / (Fintype.card (Out lam) : ℝ) ≤
        ((P lam + (T lam + 2 * maxDepth lam + 3) *
          (T lam + 2 * maxDepth lam + 3) : ℕ) : ℝ) / (2 : ℝ) ^ lam := by
      calc _ ≤ (P lam : ℝ) / (2 : ℝ) ^ lam +
              (((T lam + 2 * maxDepth lam + 3 : ℕ) : ℝ) ^ 2) / (2 : ℝ) ^ lam := by gcongr
        _ = _ := by
          rw [← add_div]
          push_cast
          ring
    refine hb.trans ?_
    have hQeq : (Q lam : ℝ) / (2 : ℝ) ^ lam = 2 * (((P lam + (T lam + 2 * maxDepth lam + 3) *
        (T lam + 2 * maxDepth lam + 3) : ℕ) : ℝ) / (2 : ℝ) ^ lam) := by
      dsimp only [Q]
      push_cast
      ring
    linarith
  negligible eventually hle

/-! ### Unsalted (`Salt = Unit`) Zero-Query Preprocessing Attacks -/

private noncomputable def unsaltedTargetEmb {Elem Out : Type} [Fintype Elem] [Fintype Out]
    [DecidableEq Out] {S : ℕ} (hS : Fintype.card (Out → Elem) ≤ 2 ^ S) :
    (Out → Elem) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [BitString.card] using hS))

private noncomputable def unsaltedTargetTable {Elem Out : Type} [Nonempty Elem]
    (H : Unit × AccInput Elem Out → Out) : Out → Elem :=
  open scoped Classical in
  Function.extend (fun x : Elem => H ((), .leaf (x : WithBot Elem) ⊤)) id
    fun _ => Classical.choice ‹Nonempty Elem›

/-- Zero-query preprocessing adversary against unsalted (`Salt = Unit`) target-digest membership
soundness: stores a preimage table `Out -> Elem` for `x |-> H ((), leaf (some x) top)`. -/
noncomputable def unsaltedAccTargetMemAdversary {Elem Out : Type}
    [Fintype Elem] [Nonempty Elem] [Fintype Out] [DecidableEq Out] {S : ℕ}
    (hS : Fintype.card (Out → Elem) ≤ 2 ^ S) :
    AIROMAdversary (Unit × AccInput Elem Out) Out S (Unit × Out) (Elem × AccWitness Elem Out) where
  preprocess H := unsaltedTargetEmb hS (unsaltedTargetTable H)
  online σ c :=
    let x := Function.invFun (unsaltedTargetEmb hS) σ c.2
    pure (x, ⟨(x : WithBot Elem), ⊤, []⟩)

/-- `unsaltedAccTargetMemAdversary` makes zero online oracle queries. -/
theorem isQueryBounded_unsaltedAccTargetMemAdversary {Elem Out : Type}
    [Fintype Elem] [Nonempty Elem] [Fintype Out] [DecidableEq Out] {S : ℕ}
    (hS : Fintype.card (Out → Elem) ≤ 2 ^ S) :
    (unsaltedAccTargetMemAdversary hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

private theorem prob_avoid_leaf_image {Elem Out : Type}
    [Fintype Elem] [DecidableEq Elem] [Fintype Out] [Nonempty Out] [DecidableEq Out] (y : Out) :
    Pr[uniformOracle (Unit × AccInput Elem Out) Out,
      {H | ∀ x : Elem, H ((), .leaf (x : WithBot Elem) ⊤) ≠ y}] =
      (1 - 1 / (Fintype.card Out : ℝ)) ^ Fintype.card Elem := by
  let e : Fin (Fintype.card Elem) ↪ Unit × AccInput Elem Out :=
    ⟨fun i => ((), .leaf (((Fintype.equivFin Elem).symm i : Elem) : WithBot Elem) ⊤),
      fun i j hij => by
        have h1 : AccInput.leaf (Out := Out)
            (((Fintype.equivFin Elem).symm i : Elem) : WithBot Elem) ⊤ =
            .leaf (((Fintype.equivFin Elem).symm j : Elem) : WithBot Elem) ⊤ :=
          congrArg Prod.snd hij
        injection h1 with hlo _
        exact (Fintype.equivFin Elem).symm.injective (WithBot.coe_injective hlo)⟩
  have hset : {H : Unit × AccInput Elem Out → Out |
      ∀ x : Elem, H ((), .leaf (x : WithBot Elem) ⊤) ≠ y} =
      (fun H i => H (e i)) ⁻¹' {v | ∀ i, v i ∈ ({y} : Set Out)ᶜ} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun h i => h ((Fintype.equivFin Elem).symm i), fun h x => by
      have he : e (Fintype.equivFin Elem x) = ((), .leaf (x : WithBot Elem) ⊤) := by
        change ((), AccInput.leaf (((Fintype.equivFin Elem).symm (Fintype.equivFin Elem x) : Elem) :
            WithBot Elem) ⊤) = _
        rw [Equiv.symm_apply_apply]
      rw [← he]
      exact h (Fintype.equivFin Elem x)⟩
  have hprob := Probability.PMF.toOuterMeasure_iid_forall
    (PMF.uniformOfFintype Out) ({y} : Set Out)ᶜ (Fintype.card Elem)
  rw [Probability.PMF.iid_uniformOfFintype,
    ← Probability.PMF.uniformOfFintype_pi_map_comp_embedding e,
    PMF.toOuterMeasure_map_apply, ← hset] at hprob
  have hcompl : (PMF.uniformOfFintype Out).toOuterMeasure ({y} : Set Out)ᶜ =
      1 - (Fintype.card Out : ℝ≥0∞)⁻¹ := by
    have hadd := Probability.PMF.toOuterMeasure_add_compl_ennreal (PMF.uniformOfFintype Out) {y}
    rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply] at hadd
    have hne : (Fintype.card Out : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Out)))
    exact ENNReal.eq_sub_of_add_eq hne (by rwa [add_comm] at hadd)
  have hle : (Fintype.card Out : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Fintype.card_pos (α := Out))
  rw [hcompl] at hprob
  unfold uniformOracle
  rw [one_div]
  ennreal_to_real using hprob

private theorem prob_exists_leaf_image {Elem Out : Type}
    [Fintype Elem] [DecidableEq Elem] [Fintype Out] [Nonempty Out] [DecidableEq Out] (y : Out) :
    ∑ H : Unit × AccInput Elem Out → Out,
      (uniformOracle (Unit × AccInput Elem Out) Out H).toReal *
        (if ∃ x : Elem, H ((), .leaf (x : WithBot Elem) ⊤) = y then (1 : ℝ) else 0) =
      1 - (1 - 1 / (Fintype.card Out : ℝ)) ^ Fintype.card Elem := by
  classical
  have htot := Probability.PMF.sum_toReal (uniformOracle (Unit × AccInput Elem Out) Out)
  have hadd : ∑ H : Unit × AccInput Elem Out → Out,
      (uniformOracle (Unit × AccInput Elem Out) Out H).toReal *
        (if ∃ x : Elem, H ((), .leaf (x : WithBot Elem) ⊤) = y then (1 : ℝ) else 0) +
      Pr[uniformOracle (Unit × AccInput Elem Out) Out,
        {H | ∀ x : Elem, H ((), .leaf (x : WithBot Elem) ⊤) ≠ y}] = 1 := by
    rw [Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun H _ => ?_).trans htot
    by_cases h : ∃ x : Elem, H ((), .leaf (x : WithBot Elem) ⊤) = y
    · have hn : ¬ ∀ x : Elem, H ((), .leaf (x : WithBot Elem) ⊤) ≠ y := fun ha => by
        obtain ⟨x, hx⟩ := h
        exact ha x hx
      rw [ite_eq_left h, Set.mem_ofPred_eq, ite_eq_right hn, mul_one, add_zero]
    · push Not at h
      rw [ite_eq_right (fun ⟨x, hx⟩ => h x hx), Set.mem_ofPred_eq, ite_eq_left h, mul_zero,
        zero_add]
  linarith [prob_avoid_leaf_image (Elem := Elem) y]

private theorem unsaltedTargetMem_hrun {Elem Out : Type}
    [Fintype Elem] [Nonempty Elem] [LinearOrder Elem]
    [Nonempty Out] [DecidableEq Out]
    (H : Unit × AccInput Elem Out → Out) (y : Out) :
    Pr[(verifyMemBoundedComp 0 () y
      (unsaltedTargetTable H y) ⟨↑(unsaltedTargetTable (Elem := Elem) H y), ⊤, []⟩).run
      fun q => pure (H q)] =
      if ∃ x : Elem, H ((), .leaf (x : WithBot Elem) ⊤) = y then 1 else 0 := by
  classical
  rw [run_verifyMemBoundedComp]
  unfold verifyMemPure evalSteps unsaltedTargetTable
  by_cases hex : ∃ x : Elem, H ((), .leaf (x : WithBot Elem) ⊤) = y
  · simp only [Function.extend_def, dite_eq_left hex, id_eq, Classical.choose_spec hex,
      ite_eq_left hex, List.length_nil, Nat.zero_le, decide_true, Bool.true_and,
      beq_self_eq_true, ProbComp.eval_pure, PMF.pure_apply]
    simp
  · simp only [Function.extend_def, dite_eq_right hex, ite_eq_right hex, List.length_nil,
      Nat.zero_le, decide_true, Bool.true_and]
    have hne : H ((), .leaf ((Classical.choice ‹Nonempty Elem› : Elem) : WithBot Elem) ⊤) ≠ y :=
      fun h => hex ⟨Classical.choice ‹Nonempty Elem›, h⟩
    simp [hne]

/-- **Unsalted Target-Digest Membership Break.** Whenever `|Out -> Elem| <= 2 ^ S`, the
zero-query `unsaltedAccTargetMemAdversary` succeeds with probability at least
`1 - (1 - 1 / |Out|) ^ |Elem|`. -/
theorem succProbability_unsaltedAccTargetMem_ge {Elem Out : Type}
    [Fintype Elem] [Nonempty Elem] [LinearOrder Elem]
    [Fintype Out] [Nonempty Out] [DecidableEq Out] {S : ℕ}
    (hS : Fintype.card (Out → Elem) ≤ 2 ^ S) :
    1 - (1 - 1 / (Fintype.card Out : ℝ)) ^ Fintype.card Elem ≤
      (Game.succProbability (saltedAccTargetMemGame (Salt := Unit) 0
        (unsaltedAccTargetMemAdversary hS)) : ℝ) := by
  classical
  have hgame : (Game.succProbability (saltedAccTargetMemGame (Salt := Unit) 0
        (unsaltedAccTargetMemAdversary hS)) : ℝ) =
      (Fintype.card Out : ℝ)⁻¹ * ∑ y : Out,
        (1 - (1 - 1 / (Fintype.card Out : ℝ)) ^ Fintype.card Elem) := by
    rw [Game.coe_succProbability, saltedAccTargetMemGame, airomGame,
      Probability.PMF.bind_apply_toReal]
    have hstep (H : Unit × AccInput Elem Out → Out) :
        Pr[(saltedAccTargetMemExp 0
          ((unsaltedAccTargetMemAdversary hS).online
            ((unsaltedAccTargetMemAdversary hS).preprocess H))).run fun q => pure (H q)] =
          (Fintype.card Out : ℝ)⁻¹ * ∑ y : Out,
            if ∃ x : Elem, H ((), .leaf (x : WithBot Elem) ⊤) = y then 1 else 0 := by
      unfold saltedAccTargetMemExp unsaltedAccTargetMemAdversary
      simp only [run_bind, run_sample, pure_bind, ProbComp.probability_bind,
        ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique,
        Nat.cast_one, inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit,
        Finset.sum_singleton]
      have hinv : Function.invFun (unsaltedTargetEmb hS)
          (unsaltedTargetEmb hS (unsaltedTargetTable H)) = unsaltedTargetTable H :=
        (unsaltedTargetEmb hS).injective
          (Function.invFun_eq (f := unsaltedTargetEmb hS) ⟨unsaltedTargetTable H, rfl⟩)
      simp_rw [hinv, unsaltedTargetMem_hrun]
      rw [← Finset.mul_sum]
    simp_rw [hstep, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hlhs : ∑ H : Unit × AccInput Elem Out → Out,
        (uniformOracle (Unit × AccInput Elem Out) Out H).toReal *
          ((Fintype.card Out : ℝ)⁻¹ *
            if ∃ x : Elem, H ((), .leaf (x : WithBot Elem) ⊤) = y then 1 else 0) =
        (Fintype.card Out : ℝ)⁻¹ * ∑ H : Unit × AccInput Elem Out → Out,
          (uniformOracle (Unit × AccInput Elem Out) Out H).toReal *
            (if ∃ x : Elem, H ((), .leaf (x : WithBot Elem) ⊤) = y then 1 else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun H _ => by ring
    rw [hlhs, prob_exists_leaf_image]
  rw [hgame, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := Out)), one_mul]

/-- When `|Out| <= |Elem|`, `unsaltedAccTargetMemAdversary` succeeds with probability at least
`1 / 2` (using `one_sub_pow_le_half`). -/
theorem half_le_succProbability_unsaltedAccTargetMem {Elem Out : Type}
    [Fintype Elem] [Nonempty Elem] [LinearOrder Elem]
    [Fintype Out] [Nonempty Out] [DecidableEq Out] {S : ℕ}
    (hS : Fintype.card (Out → Elem) ≤ 2 ^ S) (hcard : Fintype.card Out ≤ Fintype.card Elem) :
    (1 / 2 : ℝ) ≤ (Game.succProbability (saltedAccTargetMemGame (Salt := Unit) 0
      (unsaltedAccTargetMemAdversary hS)) : ℝ) := by
  have hO_pos : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos (α := Out)
  have h1 : 1 / (Fintype.card Out : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Fintype.card_pos (α := Out)) hO_pos.le
  have hk : (1 : ℝ) ≤ (Fintype.card Elem : ℝ) * (1 / (Fintype.card Out : ℝ)) := by
    rw [mul_one_div, one_le_div hO_pos]
    exact_mod_cast hcard
  have hhalf := one_sub_pow_le_half h1 hk
  linarith [succProbability_unsaltedAccTargetMem_ge hS]

private noncomputable def unsaltedElemEmb {Elem : Type} [Fintype Elem] {S : ℕ}
    (hS : Fintype.card Elem ≤ 2 ^ S) : Elem ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [BitString.card] using hS))

/-- Zero-query preprocessing adversary forging a membership proof for the unsalted empty set
(`S = empty`) whenever `|Elem| <= 2 ^ S`. -/
noncomputable def unsaltedAccSetMemEmptyAdversary {Elem Out : Type}
    [Fintype Elem] [Nonempty Elem] {S : ℕ} (hS : Fintype.card Elem ≤ 2 ^ S) :
    AIROMAdversary (Unit × AccInput Elem Out) Out S (Unit × Out) (Elem × AccWitness Elem Out) :=
  { preprocess := fun H => unsaltedElemEmb hS (unsaltedTargetTable H (H ((), .leaf ⊥ ⊤)))
    online := fun σ _ =>
      let x := Function.invFun (unsaltedElemEmb hS) σ
      pure (x, ⟨(x : WithBot Elem), ⊤, []⟩) }

/-- `unsaltedAccSetMemEmptyAdversary` makes zero online oracle queries. -/
theorem isQueryBounded_unsaltedAccSetMemEmptyAdversary {Elem Out : Type}
    [Fintype Elem] [Nonempty Elem] {S : ℕ} (hS : Fintype.card Elem ≤ 2 ^ S) :
    (unsaltedAccSetMemEmptyAdversary (Out := Out) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

private theorem unsaltedSetMemEmpty_hrun {Elem Out : Type}
    [Fintype Elem] [Nonempty Elem] [LinearOrder Elem]
    [Nonempty Out] [DecidableEq Out] {S : ℕ}
    (hS : Fintype.card Elem ≤ 2 ^ S) (H : Unit × AccInput Elem Out → Out) :
    Pr[(saltedAccSetMemExp (∅ : Finset Elem) 0
      ((unsaltedAccSetMemEmptyAdversary (Out := Out) hS).online
        ((unsaltedAccSetMemEmptyAdversary (Out := Out) hS).preprocess H))).run
      fun q => pure (H q)] =
      if ∃ x : Elem, H ((), .leaf (x : WithBot Elem) ⊤) = H ((), .leaf ⊥ ⊤) then 1 else 0 := by
  classical
  unfold saltedAccSetMemExp unsaltedAccSetMemEmptyAdversary
  have ht : buildAccTree ⊥ ⊤ ((∅ : Finset Elem).sort (· ≤ ·)) = .leaf ⊥ ⊤ := by
    simp [Finset.sort_empty, buildAccTree_nil]
  have hinv (x : Elem) : Function.invFun (unsaltedElemEmb hS) (unsaltedElemEmb hS x) = x :=
    (unsaltedElemEmb hS).injective (Function.invFun_eq (f := unsaltedElemEmb hS) ⟨x, rfl⟩)
  simp only [ht, run_bind, run_sample, run_evalTreeComp, evalTree, pure_bind,
    ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
    one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    Finset.notMem_empty, not_false_eq_true, ↓reduceIte, hinv]
  exact unsaltedTargetMem_hrun H (H ((), .leaf ⊥ ⊤))

private theorem uniformOracle_bind_update_uniform {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] (q₀ : D) :
    (uniformOracle D R).bind
      (fun H => (PMF.uniformOfFintype R).map fun y => Function.update H q₀ y) =
      uniformOracle D R := by
  rw [uniformOracle, ← Probability.PMF.pi_uniformOfFintype]
  refine (Probability.PMF.pi_bind_update_coord
    (fun _ : D => PMF.uniformOfFintype R) q₀ fun _ => PMF.uniformOfFintype R).trans ?_
  congr 1
  exact Function.update_eq_self_iff.mpr (PMF.bind_const _ _)

/-- **Unsalted Empty-Set Membership Break.** Against the unsalted empty-set digest
`H ((), leaf bot top)`, the zero-query `unsaltedAccSetMemEmptyAdversary` succeeds with probability
at least `1 - (1 - 1 / |Out|) ^ |Elem|`. -/
theorem succProbability_unsaltedAccSetMemEmpty_ge {Elem Out : Type}
    [Fintype Elem] [Nonempty Elem] [LinearOrder Elem]
    [Fintype Out] [Nonempty Out] [DecidableEq Out] {S : ℕ}
    (hS : Fintype.card Elem ≤ 2 ^ S) :
    1 - (1 - 1 / (Fintype.card Out : ℝ)) ^ Fintype.card Elem ≤
      (Game.succProbability (saltedAccSetMemGame (Salt := Unit) (∅ : Finset Elem) 0
        (unsaltedAccSetMemEmptyAdversary (Out := Out) hS)) : ℝ) := by
  classical
  let q₀ : Unit × AccInput Elem Out := ((), .leaf ⊥ ⊤)
  have hgame : (Game.succProbability (saltedAccSetMemGame (Salt := Unit) (∅ : Finset Elem) 0
        (unsaltedAccSetMemEmptyAdversary (Out := Out) hS)) : ℝ) =
      (Fintype.card Out : ℝ)⁻¹ * ∑ y : Out,
        ∑ H : Unit × AccInput Elem Out → Out,
          (uniformOracle (Unit × AccInput Elem Out) Out H).toReal *
            (if ∃ x : Elem, H ((), .leaf (x : WithBot Elem) ⊤) = y then 1 else 0) := by
    rw [Game.coe_succProbability, saltedAccSetMemGame, airomGame]
    conv_lhs =>
      rw [← uniformOracle_bind_update_uniform (D := Unit × AccInput Elem Out) (R := Out) q₀]
    rw [PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, Probability.PMF.bind_apply_toReal,
      Probability.PMF.uniformOfFintype_apply_toReal, unsaltedSetMemEmpty_hrun]
    have hne (x : Elem) : ((), AccInput.leaf (x : WithBot Elem) ⊤) ≠
        (((), .leaf ⊥ ⊤) : Unit × AccInput Elem Out) := fun h => by
      have := congrArg Prod.snd h
      cases this
    dsimp only [q₀]
    simp_rw [Function.update_self, Function.update_of_ne (hne _), Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun H _ => by ring
  rw [hgame]
  refine le_of_eq ?_
  simp_rw [prob_exists_leaf_image (Elem := Elem)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := Out)), one_mul]

/-- Zero-query preprocessing adversary breaking unsalted (`Salt = Unit`) universal accumulator
soundness whenever `|Out| < |Elem|` and `|Out x Elem x Elem| <= 2 ^ S`. -/
@[expose] noncomputable def unsaltedAccUniversalAdversary {Elem Out : Type}
    [Fintype Elem] [Nonempty Elem] [LinearOrder Elem] [Fintype Out] [Nonempty Out] {S : ℕ}
    (hS : Fintype.card (Out × Elem × Elem) ≤ 2 ^ S) :
    AIROMAdversary (Unit × AccInput Elem Out) Out S Unit
      (Out × Elem × AccWitness Elem Out × AccWitness Elem Out) :=
  open scoped Classical in
  let emb : (Out × Elem × Elem) ↪ BitString S :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [BitString.card] using hS))
  let pick (H : Unit × AccInput Elem Out → Out) : Out × Elem × Elem :=
    if h : ∃ p : Elem × Elem, p.1 < p.2 ∧
        H ((), .leaf (p.1 : WithBot Elem) ⊤) = H ((), .leaf (p.2 : WithBot Elem) ⊤) then
      let p := Classical.choose h
      (H ((), .leaf (p.2 : WithBot Elem) ⊤), p.1, p.2)
    else (Classical.choice ‹Nonempty Out›, Classical.choice ‹Nonempty Elem›,
      Classical.choice ‹Nonempty Elem›)
  { preprocess := fun H => emb (pick H)
    online := fun σ _ =>
      let (acc, u, v) := Function.invFun emb σ
      pure (acc, v, ⟨(v : WithBot Elem), ⊤, []⟩, ⟨(u : WithBot Elem), ⊤, []⟩) }

/-- **Unsalted Universal Soundness Break.** Without salt (`Salt = Unit`), whenever `|Out| < |Elem|`
and `|Out x Elem x Elem| <= 2 ^ S`, `unsaltedAccUniversalAdversary` breaks universal soundness with
probability `1` in zero online queries. -/
theorem succProbability_unsaltedAccUniversal_eq_one {Elem Out : Type}
    [Fintype Elem] [Nonempty Elem] [LinearOrder Elem]
    [Fintype Out] [Nonempty Out] [DecidableEq Out] {S : ℕ}
    (hS : Fintype.card (Out × Elem × Elem) ≤ 2 ^ S)
    (hOE : Fintype.card Out < Fintype.card Elem) :
    Game.succProbability (saltedAccUniversalGame (Salt := Unit) 0
      (unsaltedAccUniversalAdversary hS)) = 1 := by
  classical
  let emb : (Out × Elem × Elem) ↪ BitString S :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [BitString.card] using hS))
  have hgame : saltedAccUniversalGame (Salt := Unit) 0
      (unsaltedAccUniversalAdversary hS) = PMF.pure true := by
    unfold saltedAccUniversalGame airomGame saltedAccUniversalExp unsaltedAccUniversalAdversary
    simp only [run_bind, run_sample, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ => ?_).trans
      (PMF.bind_const _ _)
    cases a
    obtain ⟨x, y, hxy, hH⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt
        (fun x : Elem => H ((), .leaf (x : WithBot Elem) ⊤)) hOE
    have hex : ∃ p : Elem × Elem, p.1 < p.2 ∧
        H ((), .leaf (p.1 : WithBot Elem) ⊤) = H ((), .leaf (p.2 : WithBot Elem) ⊤) := by
      rcases lt_or_gt_of_ne hxy with h | h
      · exact ⟨(x, y), h, hH⟩
      · exact ⟨(y, x), h, hH.symm⟩
    obtain ⟨hlt, heq⟩ := Classical.choose_spec hex
    rw [Function.leftInverse_invFun emb.injective, dite_eq_left hex]
    rw [run_verifyMemBoundedComp]
    simp only [verifyMemPure, evalSteps, List.length_nil, Nat.zero_le, decide_true,
      Bool.true_and, heq, beq_self_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
      run_verifyNonMemBoundedComp, verifyNonMemPure, WithBot.coe_lt_coe.mpr hlt,
      WithTop.coe_lt_top, and_self]
  rw [hgame]
  simp [Game.succProbability]

/-! ### Concrete Separation Witness -/

/-- **Salted vs. Unsalted Accumulator Separation.** On `Elem = Fin 16`, `Out = BitString 4`,
`S = 64`, `maxDepth = 0`, and `T = 0`: the unsalted (`Salt = Unit`) target-digest membership game
is broken with probability `>= 1 / 2` by `unsaltedAccTargetMemAdversary`, whereas every
`(64, 0)`-`AI-ROM` adversary against the salted accumulator with `Salt = BitString 8` succeeds with
probability strictly below `1 / 4`. -/
theorem salted_vs_unsalted_accumulator_separation :
    (∃ (hS : Fintype.card (BitString 4 → Fin 16) ≤ 2 ^ 64),
      (unsaltedAccTargetMemAdversary hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability (saltedAccTargetMemGame (Salt := Unit) 0
        (unsaltedAccTargetMemAdversary hS)) : ℝ)) ∧
    (∀ (A : AIROMAdversary (BitString 8 × AccInput (Fin 16) (BitString 4)) (BitString 4) 64
        (BitString 8 × BitString 4) (Fin 16 × AccWitness (Fin 16) (BitString 4))),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedAccTargetMemGame 0 A) : ℝ) < 1 / 4) := by
  constructor
  · have hS : Fintype.card (BitString 4 → Fin 16) ≤ 2 ^ 64 := by
      rw [Fintype.card_fun, BitString.card, Fintype.card_fin]
      norm_num
    have hcard : Fintype.card (BitString 4) ≤ Fintype.card (Fin 16) := by
      rw [BitString.card, Fintype.card_fin]
      norm_num
    exact ⟨hS, isQueryBounded_unsaltedAccTargetMemAdversary hS,
      half_le_succProbability_unsaltedAccTargetMem hS hcard⟩
  · intro A hA
    have h := airom_saltedAccTargetMem_le_two (maxDepth := 0) (P := 68) A hA (4 : ℝ)
      (by norm_num)
    have hSalt : Fintype.card (BitString 8) = 256 := by
      rw [BitString.card]
      norm_num
    have hOut : Fintype.card (BitString 4) = 16 := by
      rw [BitString.card]
      norm_num
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, hOut, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

/-! ### Non-Vacuity and Cheating-Satisfiability Witnesses -/

private example :
    verifyMemPure () (fun _ => (0 : Fin 4))
      (accRoot () (fun _ => (0 : Fin 4)) ({0, 2} : Finset (Fin 4)))
      0 (proveMem () (fun _ => (0 : Fin 4)) ({0, 2} : Finset (Fin 4)) 0) = true ∧
    verifyNonMemPure () (fun _ => (0 : Fin 4))
      (accRoot () (fun _ => (0 : Fin 4)) ({0, 2} : Finset (Fin 4)))
      1 (proveNonMem () (fun _ => (0 : Fin 4)) ({0, 2} : Finset (Fin 4)) 1) = true :=
  ⟨verifyMemPure_proveMem _ _ (by decide), verifyNonMemPure_proveNonMem _ _ (by decide)⟩

private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 8 × AccInput (Fin 2) (Fin 16)) (Fin 16) 2)
      (saltedAccTargetMemExp 0) fun _ => pure (0, ⟨some 0, ⊤, []⟩)) : ℝ) < 1 / 4 :=
  (bfrom_saltedAccTargetMem_le _ _ fun _ => .pure _ 0).trans_lt (by
    simp
    norm_num)

private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 16 × AccInput (Fin 2) (Fin 64)) (Fin 64) 2)
      (saltedAccUniversalExp 0)
      fun _ => pure (0, 1, ⟨some 1, ⊤, []⟩, ⟨some 0, ⊤, []⟩)) : ℝ) < 1 / 2 :=
  (bfrom_saltedAccUniversal_le _ _ fun _ => .pure _ 0).trans_lt (by
    simp
    norm_num)

private example :
    ∃ (O : BitFixingOracle (Unit × AccInput (Fin 2) (Fin 2)) (Fin 2) 2),
      Game.succProbability (bfromGame O (saltedAccTargetMemExp 0)
        fun p => pure (p.2, ⟨(p.2 : WithBot (Fin 2)), ⊤, []⟩)) = 1 := by
  let fixed : Finset (Unit × AccInput (Fin 2) (Fin 2)) :=
    {((), .leaf ((0 : Fin 2) : WithBot (Fin 2)) ⊤), ((), .leaf ((1 : Fin 2) : WithBot (Fin 2)) ⊤)}
  let vals : Unit × AccInput (Fin 2) (Fin 2) → Fin 2
    | ((), .leaf lo _) => WithBot.unbotD 0 lo
    | _ => 0
  let O : BitFixingOracle (Unit × AccInput (Fin 2) (Fin 2)) (Fin 2) 2 :=
    ⟨fixed, (Finset.card_insert_le _ _).trans (by simp), vals⟩
  let adv : Unit × Fin 2 →
      ProbOracleComp (fun _ : Unit × AccInput (Fin 2) (Fin 2) => Fin 2)
        (Fin 2 × AccWitness (Fin 2) (Fin 2)) :=
    fun p => pure (p.2, ⟨(p.2 : WithBot (Fin 2)), ⊤, []⟩)
  refine ⟨O, ?_⟩
  have h1 : ∀ H ∈ O.toPMF.support,
      ProbComp.eval ((saltedAccTargetMemExp 0 adv).run
        fun q => pure (H q)) = PMF.pure true := fun H hH => by
    have hfix := (O.mem_support_toPMF_iff H).mp hH
    unfold saltedAccTargetMemExp
    simp only [adv, run_bind, run_sample, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ => ?_).trans
      (PMF.bind_const _ _)
    cases a
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun y _ => ?_).trans
      (PMF.bind_const _ _)
    have hmem : ((), AccInput.leaf (y : WithBot (Fin 2)) ⊤) ∈ fixed := by
      fin_cases y
      · simp [fixed]
      · simp [fixed]
    rw [run_verifyMemBoundedComp]
    simp only [verifyMemPure, evalSteps, List.length_nil, Nat.zero_le, decide_true,
      Bool.true_and, hfix _ hmem]
    simp [O, vals]
  have hgame : bfromGame O (saltedAccTargetMemExp 0) adv = PMF.pure true :=
    (Probability.PMF.bind_congr_on_support O.toPMF _ (fun _ => PMF.pure true) h1).trans
      (PMF.bind_const _ _)
  rw [hgame]
  simp [Game.succProbability]

private example :
    Game.succProbability (saltedAccUniversalGame (Salt := Unit) 0
      (unsaltedAccUniversalAdversary (Elem := Fin 3) (Out := Fin 2) (S := 5) (by decide))) = 1 :=
  succProbability_unsaltedAccUniversal_eq_one _ (by decide)

private example
    (A : ∀ lam, AIROMAdversary (BitString lam × AccInput (Fin (2 ^ lam)) (BitString lam))
      (BitString lam) (2 ^ lam) (BitString lam × BitString lam)
      (Fin (2 ^ lam) × AccWitness (Fin (2 ^ lam)) (BitString lam)))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded lam) :
    Negligible (fun lam => Game.succProbability (saltedAccTargetMemGame lam (A lam))) :=
  negligible_airom_saltedAccTargetMem PolynomiallyBounded.id PolynomiallyBounded.id
    (Filter.Eventually.of_forall fun lam => by rw [BitString.card])
    (Filter.Eventually.of_forall fun lam => by rw [BitString.card]) A hA

end Cslib.Crypto.AIROM.SaltedAccumulator
