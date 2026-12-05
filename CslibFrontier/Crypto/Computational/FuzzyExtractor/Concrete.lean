/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Computational.FuzzyExtractor.Basic
public import CslibFrontier.Crypto.Computational.FuzzyExtractor.DecodeThenExtract
public import CslibFrontier.Crypto.Computational.FuzzyExtractor.Reusable
public import CslibFrontier.Crypto.Computational.FuzzyExtractor.Reusable.Encrypt

/-!
# Concrete security and attack bounds for computational fuzzy extractors

This module lifts the concrete reduction and non-reusability theorems for fuzzy extractors
(`CslibFrontier/Crypto/Computational/FuzzyExtractor/DecodeThenExtract.lean`,
`CslibFrontier/Crypto/Computational/FuzzyExtractor/Reusable.lean`, and
`CslibFrontier/Crypto/Computational/FuzzyExtractor/Reusable/Encrypt.lean`) into
`Game.IndistinguishableWithin`:

* **Conditional concrete reduction step helpers** (`#5285` / `#11120` / `#11131` finite-transfer
  scope):
  - `lweFuzzyExtractor_indistinguishableWithin_of_reduction_le` lifts
    `securityAdvantage_lweFuzzyExtractor_le` (`hardcoreKeyReduction` + `hardcoreUniformReduction`).
  - `commonMatrixWeakReuse_indistinguishableWithin_of_reduction_le` lifts
    `weakReuseAdvantage_commonMatrixFuzzyExtractor_le` (Theorem 1 reduction step).
  - `lweEncryptStrongReuse_indistinguishableWithin_of_reduction_le` lifts
    `strongReuseAdvantage_lweEncryptFuzzyExtractor_le` (`encryptRealReduction` +
    `encryptIdealReduction`) under explicit shift-query budget `Q`.
  Uniform strict PPT security remains in
  `computationallySecure_lweFuzzyExtractor_of_decisionLWEWithErrors`,
  `weaklyReusable_commonMatrixFuzzyExtractor`, and `stronglyReusable_lweEncryptFuzzyExtractor`.
* **Concrete strong-reusability break (`not_commonMatrixStrongReuse_indistinguishableWithin`)**:
  lifts `strongReuseAdvantage_commonMatrixStrongAttack_ge` against `commonMatrixFuzzyExtractor` to
  refute `Game.IndistinguishableWithin` over any `{Resource, Within}` admitting
  `commonMatrixStrongAttack decode` whenever a zero-error decoder has failure probability `δ` and
  `ε n r < 1 - δ - (q ^ k : ℝ)⁻¹`. -/

@[expose] public section

namespace Cslib.Crypto.FuzzyExtractor

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Conditional concrete reduction step helpers -/

section ConcreteReductionSteps

/-- Type of distinguishers against `lweFuzzyExtractor m n k l q decode` at parameter `n`. -/
abbrev LWEFuzzyExtractorDistinguisher (m k l q : ℕ → ℕ) : Type :=
  ∀ n, (Fin (k n) → ZMod (q n)) → DecodeHelper (m n) (k n + l n) (q n) Unit → Experiment

/-- Conditional concrete reduction step helper (explicitly documenting `#5285` / `#11120`
finite-transfer scope): lifts `securityAdvantage_lweFuzzyExtractor_le` into
`Game.IndistinguishableWithin` for `lweFuzzyExtractor` relative to a caller-supplied concrete
decisional LWE bound `hLWE` for `hardcoreKeyReduction` and `hardcoreUniformReduction`.
This helper transfers the per-parameter advantage inequality only and does not verify uniform PPT
certificates (`computationallySecure_lweFuzzyExtractor_of_decisionLWEWithErrors` in
`CslibFrontier/Crypto/Computational/FuzzyExtractor/DecodeThenExtract/Security.lean`). -/
theorem lweFuzzyExtractor_indistinguishableWithin_of_reduction_le
    {m k l q : ℕ → ℕ} [∀ n, NeZero (q n)] {Resource : Type*}
    (decode : ∀ n, Matrix (Fin (m n)) (Fin (k n + l n)) (ZMod (q n)) →
      (Fin (m n) → ZMod (q n)) → ProbComp (Option (Fin (k n + l n) → ZMod (q n))))
    (W : ∀ n, PMF (Fin (m n) → ZMod (q n)))
    (Within : ℕ → Resource → LWEFuzzyExtractorDistinguisher m k l q → Prop)
    {LWEWithin : ∀ n, Resource →
      (Matrix (Fin (m n)) (Fin (l n)) (ZMod (q n)) → (Fin (m n) → ZMod (q n)) → Experiment) →
      Prop}
    (εLWE : ℕ → Resource → ℝ≥0)
    (hLWE : ∀ n r A, LWEWithin n r A →
      Game.advantage
        (LWE.realGame (PMF.uniformOfFintype (Fin (l n) → ZMod (q n))) (W n) A)
        (LWE.randomGame A) ≤ εLWE n r)
    (hMap : ∀ n r (D : LWEFuzzyExtractorDistinguisher m k l q), Within n r D →
      LWEWithin n r (hardcoreKeyReduction (D n)) ∧
        LWEWithin n r (hardcoreUniformReduction (D n))) :
    Game.IndistinguishableWithin
      (fun D n => (lweFuzzyExtractor (m n) (k n) (l n) (q n) (decode n)).realGame (W n) (D n))
      (fun D n => (lweFuzzyExtractor (m n) (k n) (l n) (q n) (decode n)).idealGame (W n) (D n))
      Within (fun n r => 2 * εLWE n r) := by
  intro n r D hW
  have ⟨hKey, hUni⟩ := hMap n r D hW
  have h1 := hLWE n r (hardcoreKeyReduction (D n)) hKey
  have h2 := hLWE n r (hardcoreUniformReduction (D n)) hUni
  have hle := securityAdvantage_lweFuzzyExtractor_le (decode n) (W n) (D n)
  simpa [two_mul, LWE.advantage, securityAdvantage] using hle.trans (add_le_add h1 h2)

/-- Conditional concrete reduction step helper (explicitly documenting `#5285` / `#11120`
finite-transfer scope): lifts `weakReuseAdvantage_commonMatrixFuzzyExtractor_le` into
`Game.IndistinguishableWithin` for `commonMatrixFuzzyExtractor` relative to a caller-supplied
concrete decisional LWE bound `hLWE` for the simulated key and uniform reductions. Uniform strict
PPT weak reusability is `weaklyReusable_commonMatrixFuzzyExtractor` in
`CslibFrontier/Crypto/Computational/FuzzyExtractor/Reusable/Security.lean`. -/
theorem commonMatrixWeakReuse_indistinguishableWithin_of_reduction_le
    {m k l q : ℕ → ℕ} [∀ n, NeZero (q n)] {σ : ℕ → Type} {Resource : Type*}
    (decode : ∀ n, Matrix (Fin (m n)) (Fin (k n + l n)) (ZMod (q n)) →
      (Fin (m n) → ZMod (q n)) → ProbComp (Option (Fin (k n + l n) → ZMod (q n))))
    (W : ∀ n, PMF (Fin (m n) → ZMod (q n))) (t : ℕ → ℕ)
    (Within : ℕ → Resource → (∀ n, WeakReuseAdversary
      (Matrix (Fin (m n)) (Fin (k n + l n)) (ZMod (q n))) (m n) (q n)
      (Fin (k n) → ZMod (q n)) (Fin (m n) → ZMod (q n)) (σ n)) → Prop)
    (εLWE : ℕ → Resource → ℝ≥0)
    (hLWE : ∀ n r adv, Within n r adv →
      LWE.advantage (PMF.uniformOfFintype (Fin (l n) → ZMod (q n))) (W n)
        (hardcoreKeyReduction (commonMatrixSimulator (t n) (adv n))) ≤ εLWE n r ∧
      LWE.advantage (PMF.uniformOfFintype (Fin (l n) → ZMod (q n))) (W n)
        (hardcoreUniformReduction (commonMatrixSimulator (t n) (adv n))) ≤ εLWE n r) :
    Game.IndistinguishableWithin
      (fun adv n => weakReuseRealGame
        (ProbComp.uniform (Matrix (Fin (m n)) (Fin (k n + l n)) (ZMod (q n))))
        (commonMatrixFuzzyExtractor (m n) (k n) (l n) (q n) (decode n)) (W n) (t n) (adv n))
      (fun adv n => weakReuseIdealGame
        (ProbComp.uniform (Matrix (Fin (m n)) (Fin (k n + l n)) (ZMod (q n))))
        (commonMatrixFuzzyExtractor (m n) (k n) (l n) (q n) (decode n)) (W n) (t n) (adv n))
      Within (fun n r => 2 * εLWE n r) := by
  intro n r adv hW
  have ⟨h1, h2⟩ := hLWE n r adv hW
  have hle := weakReuseAdvantage_commonMatrixFuzzyExtractor_le (decode n) (W n) (t n) (adv n)
  simpa [two_mul, weakReuseAdvantage] using hle.trans (add_le_add h1 h2)

/-- Conditional concrete reduction step helper (explicitly documenting `#5285` / `#11120`
finite-transfer scope): lifts `strongReuseAdvantage_lweEncryptFuzzyExtractor_le` into
`Game.IndistinguishableWithin` for `lweEncryptFuzzyExtractor` relative to a caller-supplied
concrete LWE bound `hLWE` on `encryptRealReduction` and `encryptIdealReduction` under shift-query
budget `Q n r`. Uniform strict PPT strong reusability is `stronglyReusable_lweEncryptFuzzyExtractor`
in `CslibFrontier/Crypto/Computational/FuzzyExtractor/Reusable/Encrypt.lean`. -/
theorem lweEncryptStrongReuse_indistinguishableWithin_of_reduction_le
    {m n l q : ℕ → ℕ} [∀ κ, NeZero (q κ)] {St : ℕ → Type} {Resource : Type*}
    (E : ∀ κ, ProbComp (Fin (l κ) → ZMod (q κ)))
    (decode : ∀ κ, Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (n κ) → ZMod (q κ))))
    (W : ∀ κ, PMF (Fin (m κ) → ZMod (q κ))) (t : ℕ → ℕ) (Q : ℕ → Resource → ℕ)
    (Within : ℕ → Resource → (∀ κ, StrongReuseAdversary
      (Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (q κ))) (m κ) (q κ)
      (Fin (l κ) → Bool) (EncryptHelper (m κ) (n κ) (l κ) (q κ)) (St κ)) → Prop)
    (hQ : ∀ κ r adv, Within κ r adv →
      ∀ A pStar, ProbOracleComp.IsQueryBounded ((adv κ).query A pStar) (Q κ r))
    (εLWE : ℕ → Resource → ℝ≥0)
    (hLWE : ∀ κ r adv, Within κ r adv →
      LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ)))
        (encryptLWEErrorLaw (W κ) (ProbComp.eval (E κ)) (Q κ r))
        (encryptRealReduction (t κ) (Q κ r) (adv κ)) ≤ εLWE κ r ∧
      LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ)))
        (encryptLWEErrorLaw (W κ) (ProbComp.eval (E κ)) (Q κ r))
        (encryptIdealReduction (t κ) (Q κ r) (adv κ)) ≤ εLWE κ r) :
    Game.IndistinguishableWithin
      (fun adv κ => strongReuseRealGame
        (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (q κ))))
        (lweEncryptFuzzyExtractor (m κ) (n κ) (l κ) (q κ) (E κ) (decode κ))
        (W κ) (t κ) (adv κ))
      (fun adv κ => strongReuseIdealGame
        (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (q κ))))
        (lweEncryptFuzzyExtractor (m κ) (n κ) (l κ) (q κ) (E κ) (decode κ))
        (W κ) (t κ) (adv κ))
      Within (fun κ r => 2 * εLWE κ r) := by
  intro κ r adv hW
  have ⟨h1, h2⟩ := hLWE κ r adv hW
  have hle := strongReuseAdvantage_lweEncryptFuzzyExtractor_le (E κ) (decode κ) (W κ) (t κ)
    (Q κ r) (adv κ) (hQ κ r adv hW)
  simpa [two_mul, strongReuseAdvantage] using hle.trans (add_le_add h1 h2)

end ConcreteReductionSteps

/-! ### Unconditional concrete strong-reusability break for `commonMatrixFuzzyExtractor` -/

section StrongReuseBreak

/-- Unconditional strong-reusability refutation: whenever a decoder family `decode` has zero-error
decoding failure probability at most `δ` over uniform matrices and `commonMatrixStrongAttack decode`
is admitted at `(n, r)` (kept abstract because `commonMatrixStrongAttack` in `Reusable.lean` is not
`@[expose]` and exports no `IsQueryBounded` lemma), `commonMatrixFuzzyExtractor` fails concrete
`(Within, ε)`-strong-reusability whenever `(ε n r : ℝ) < 1 - δ - 1 / (q n : ℝ) ^ k n`. -/
theorem not_commonMatrixStrongReuse_indistinguishableWithin
    {m k l q : ℕ → ℕ} [∀ n, NeZero (q n)] {Resource : Type*}
    (decode : ∀ n, Matrix (Fin (m n)) (Fin (k n + l n)) (ZMod (q n)) →
      (Fin (m n) → ZMod (q n)) → ProbComp (Option (Fin (k n + l n) → ZMod (q n))))
    (W : ∀ n, PMF (Fin (m n) → ZMod (q n))) (t : ℕ → ℕ)
    (Within : ℕ → Resource → (∀ n, StrongReuseAdversary
      (Matrix (Fin (m n)) (Fin (k n + l n)) (ZMod (q n))) (m n) (q n)
      (Fin (k n) → ZMod (q n)) (Fin (m n) → ZMod (q n)) (Fin (k n) → ZMod (q n))) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource} {δ : ℝ≥0}
    (hdec : DecoderCorrectWithError (decode n) 0 δ)
    (hW : Within n r (fun i => commonMatrixStrongAttack (decode i)))
    (hlt : (ε n r : ℝ) < 1 - (δ : ℝ) - 1 / (q n : ℝ) ^ k n) :
    ¬ Game.IndistinguishableWithin
      (fun adv i => strongReuseRealGame
        (ProbComp.uniform (Matrix (Fin (m i)) (Fin (k i + l i)) (ZMod (q i))))
        (commonMatrixFuzzyExtractor (m i) (k i) (l i) (q i) (decode i)) (W i) (t i) (adv i))
      (fun adv i => strongReuseIdealGame
        (ProbComp.uniform (Matrix (Fin (m i)) (Fin (k i + l i)) (ZMod (q i))))
        (commonMatrixFuzzyExtractor (m i) (k i) (l i) (q i) (decode i)) (W i) (t i) (adv i))
      Within ε := by
  intro h
  have hbound : (Game.advantage
      (strongReuseRealGame
        (ProbComp.uniform (Matrix (Fin (m n)) (Fin (k n + l n)) (ZMod (q n))))
        (commonMatrixFuzzyExtractor (m n) (k n) (l n) (q n) (decode n))
        (W n) (t n) (commonMatrixStrongAttack (decode n)))
      (strongReuseIdealGame
        (ProbComp.uniform (Matrix (Fin (m n)) (Fin (k n + l n)) (ZMod (q n))))
        (commonMatrixFuzzyExtractor (m n) (k n) (l n) (q n) (decode n))
        (W n) (t n) (commonMatrixStrongAttack (decode n))) : ℝ) ≤ ε n r := by
    exact_mod_cast h n r (fun i => commonMatrixStrongAttack (decode i)) hW
  have hge := strongReuseAdvantage_commonMatrixStrongAttack_ge hdec (W n) (t n)
  rw [strongReuseAdvantage] at hge
  linarith

end StrongReuseBreak

end Cslib.Crypto.FuzzyExtractor
