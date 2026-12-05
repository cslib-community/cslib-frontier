/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Sacrifice
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import Mathlib.Algebra.Field.ZMod

/-!
# Concrete Security for Beaver Triple Sacrificing

Resource-indexed `Game.SuccWithin`, `Game.IndistinguishableWithin`, and sharpness refutations
for `CslibFrontier/Crypto/Protocols/MPC/Sacrifice.lean`:

* **Single- and `k`-fold sacrifice soundness (`sacrificeCheckAdvGame`, `sacrificeBatchCheckAdvGame`,
  `sacrificeCheck_succWithin`, `sacrificeBatchCheck_succWithin`):** Whenever `a n * b n ≠ c n`,
  any auxiliary triple distribution `A n` passes `sacrificeCheckGame` with probability at most
  `(q n : ℝ≥0)⁻¹` (`((q n : ℝ≥0)⁻¹) ^ k n` in the `k`-fold parallel game) over arbitrary
  `{Within}`. Corrupted zero triples (`sacrificeConstCheatAdv`, `sacrificeBatchConstCheatAdv`)
  attain exact probability `(q n : ℝ≥0)⁻¹` and `((q n : ℝ≥0)⁻¹) ^ k n`, refuting strictly smaller
  bounds; conversely, allowing the adversary to inspect `t` before committing `(f, g, h)`
  (`sacrificeAdaptiveTripleGame`) enables a deterministic probability-`1` break.
* **Opening & transcript simulation privacy (`sacrificeOpeningDistGame`,
  `sacrificeTranscriptRealGame`, `sacrificeTranscript_indistinguishableWithin`):**
  `sacrificeOpeningGame` is `0`-error indistinguishable across arbitrary inputs `(a₁, b₁, t₁)` and
  `(a₂, b₂, t₂)`, and `sacrificeTranscriptGame` is `0`-error indistinguishable from
  `sacrificeTranscriptSim` whenever `c n = a n * b n`. When `c n ≠ a n * b n` and `t n ≠ 0`, the
  zero-check distinguisher `sacrificeTranscriptTauDistinguisher` achieves advantage `1` on
  `sacrificeExposedTranscriptGame` vs `sacrificeZeroTauSimGame`.
* **SPDZ MAC-authenticated sacrifice check (`authSacrificeTamperGame`,
  `authSacrificeTamper_succWithin`, `not_authSacrificeTamper_succWithin_lt`):** Nonzero tampering
  on `authSacrificeTau` passes `SPDZ.AuthShare.Valid` with probability at most `(q n : ℝ≥0)⁻¹`,
  matched sharply by `(1, 0)` tampering (`authSacrificeConstTamperAdv`).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.MPC.Sacrifice

open Cslib.Probability Cslib.Crypto Cslib.ProbComp Cslib.Crypto.Protocols.MPC.SPDZ
open scoped ENNReal NNReal

/-! ### 1. Single and batched sacrificing soundness and corrupted-triple sharpness -/

/-- Concrete single-sacrifice soundness game: adversary `A n` selects an auxiliary triple
`(f, g, h)` before uniform challenge `t ← $ᵗ ZMod (q n)` is sampled in `sacrificeCheckGame`. -/
noncomputable def sacrificeCheckAdvGame (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (a b c : ∀ n, ZMod (q n))
    (A : ∀ n, ProbComp (ZMod (q n) × ZMod (q n) × ZMod (q n))) (n : ℕ) : Game :=
  ProbComp.eval do
    let ⟨f, g, h⟩ ← A n
    sacrificeCheckGame (q n) (a n) (b n) (c n) f g h

/-- Exact `(q n : ℝ≥0)⁻¹` concrete soundness for `sacrificeCheckAdvGame` over arbitrary `{Within}`
when `∀ n, a n * b n ≠ c n`. -/
theorem sacrificeCheck_succWithin {Resource : Type*}
    (q : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))] (a b c : ∀ n, ZMod (q n))
    (habc : ∀ n, a n * b n ≠ c n)
    (Within : ℕ → Resource →
      (∀ n, ProbComp (ZMod (q n) × ZMod (q n) × ZMod (q n))) → Prop) :
    Game.SuccWithin (sacrificeCheckAdvGame q a b c) Within (fun n _ => (q n : ℝ≥0)⁻¹) := by
  intro n _ A _
  have hle : (sacrificeCheckAdvGame q a b c A n) true ≤ (q n : ℝ≥0∞)⁻¹ := by
    simp only [sacrificeCheckAdvGame, ProbComp.eval_bind]
    apply Cslib.Probability.PMF.bind_apply_le_on_support
    intro ⟨f, g, h⟩ _
    exact (eval_sacrificeCheckGame_true_eq_inv_of_invalid (habc n) f g h).le
  have htop : (q n : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime (q n)).ne_zero)
  simpa only [Game.succProbability, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] using
    ENNReal.toNNReal_mono htop hle

/-- Corrupted-triple adversary picking `(0, 0, 0)` independently of the challenge. -/
def sacrificeConstCheatAdv (q : ℕ → ℕ) :
    ∀ n, ProbComp (ZMod (q n) × ZMod (q n) × ZMod (q n)) :=
  fun _ => pure (0, 0, 0)

/-- `sacrificeConstCheatAdv` survives `sacrificeCheckAdvGame` with exact probability `(q n : ℝ≥0)⁻¹`
when `a n * b n ≠ c n`. -/
theorem succProbability_sacrificeCheckAdvGame_const (q : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (a b c : ∀ n, ZMod (q n)) {n : ℕ} (habc : a n * b n ≠ c n) :
    Game.succProbability (sacrificeCheckAdvGame q a b c (sacrificeConstCheatAdv q) n) =
      (q n : ℝ≥0)⁻¹ := by
  have heval : (sacrificeCheckAdvGame q a b c (sacrificeConstCheatAdv q) n) true =
      (q n : ℝ≥0∞)⁻¹ := by
    simp only [sacrificeCheckAdvGame, sacrificeConstCheatAdv, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
    exact eval_sacrificeCheckGame_true_eq_inv_of_invalid habc 0 0 0
  rw [Game.succProbability, heval, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- Sharpness refutation for `sacrificeCheckAdvGame`: refutes any bound `< (q n : ℝ≥0)⁻¹` over
arbitrary `{Within}` when `a n * b n ≠ c n`. -/
theorem not_sacrificeCheck_succWithin_lt {Resource : Type*}
    (q : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))] (a b c : ∀ n, ZMod (q n))
    {Within : ℕ → Resource →
      (∀ n, ProbComp (ZMod (q n) × ZMod (q n) × ZMod (q n))) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource) (habc : a n * b n ≠ c n)
    (hw : Within n r (sacrificeConstCheatAdv q)) (hε : ε n r < (q n : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (sacrificeCheckAdvGame q a b c) Within ε := by
  intro hsec
  have h1 := succProbability_sacrificeCheckAdvGame_const q a b c habc
  exact absurd (h1.ge.trans (hsec n r _ hw)) (not_le_of_gt hε)

/-- Concrete `k`-fold parallel sacrifice soundness game. -/
noncomputable def sacrificeBatchCheckAdvGame (q k : ℕ → ℕ) [∀ n, NeZero (q n)]
    (a b c : ∀ n, ZMod (q n))
    (A : ∀ n, ProbComp ((Fin (k n) → ZMod (q n)) × (Fin (k n) → ZMod (q n)) ×
      (Fin (k n) → ZMod (q n)))) (n : ℕ) : Game :=
  ProbComp.eval do
    let ⟨f, g, h⟩ ← A n
    sacrificeBatchCheckGame (q n) (k n) (a n) (b n) (c n) f g h

/-- Exact `((q n : ℝ≥0)⁻¹) ^ k n` concrete soundness for `sacrificeBatchCheckAdvGame` over
arbitrary `{Within}` when `∀ n, a n * b n ≠ c n`. -/
theorem sacrificeBatchCheck_succWithin {Resource : Type*}
    (q k : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))] (a b c : ∀ n, ZMod (q n))
    (habc : ∀ n, a n * b n ≠ c n)
    (Within : ℕ → Resource →
      (∀ n, ProbComp ((Fin (k n) → ZMod (q n)) × (Fin (k n) → ZMod (q n)) ×
        (Fin (k n) → ZMod (q n)))) → Prop) :
    Game.SuccWithin (sacrificeBatchCheckAdvGame q k a b c) Within
      (fun n _ => ((q n : ℝ≥0)⁻¹) ^ k n) := by
  intro n _ A _
  have hle : (sacrificeBatchCheckAdvGame q k a b c A n) true ≤ ((q n : ℝ≥0∞)⁻¹) ^ k n := by
    simp only [sacrificeBatchCheckAdvGame, ProbComp.eval_bind]
    apply Cslib.Probability.PMF.bind_apply_le_on_support
    intro ⟨f, g, h⟩ _
    exact (eval_sacrificeBatchCheckGame_true_eq_inv_pow_of_invalid (habc n) f g h).le
  have htop : ((q n : ℝ≥0∞)⁻¹) ^ k n ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr
      (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime (q n)).ne_zero))
  simpa only [Game.succProbability, ENNReal.toNNReal_pow, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_natCast] using ENNReal.toNNReal_mono htop hle

/-- Corrupted-triple adversary choosing `(0, 0, 0)` across all `k n` parallel sacrifices. -/
def sacrificeBatchConstCheatAdv (q k : ℕ → ℕ) :
    ∀ n, ProbComp ((Fin (k n) → ZMod (q n)) × (Fin (k n) → ZMod (q n)) ×
      (Fin (k n) → ZMod (q n))) :=
  fun _ => pure (0, 0, 0)

/-- Sharpness refutation for `sacrificeBatchCheckAdvGame`: refutes any bound strictly below
`((q n : ℝ≥0)⁻¹) ^ k n` over arbitrary `{Within}` when `a n * b n ≠ c n`. -/
theorem not_sacrificeBatchCheck_succWithin_lt {Resource : Type*}
    (q k : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))] (a b c : ∀ n, ZMod (q n))
    {Within : ℕ → Resource →
      (∀ n, ProbComp ((Fin (k n) → ZMod (q n)) × (Fin (k n) → ZMod (q n)) ×
        (Fin (k n) → ZMod (q n)))) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource) (habc : a n * b n ≠ c n)
    (hw : Within n r (sacrificeBatchConstCheatAdv q k))
    (hε : ε n r < ((q n : ℝ≥0)⁻¹) ^ k n) :
    ¬ Game.SuccWithin (sacrificeBatchCheckAdvGame q k a b c) Within ε := by
  intro hsec
  have h1 : Game.succProbability
      (sacrificeBatchCheckAdvGame q k a b c (sacrificeBatchConstCheatAdv q k) n) =
      ((q n : ℝ≥0)⁻¹) ^ k n := by
    have heval : (sacrificeBatchCheckAdvGame q k a b c (sacrificeBatchConstCheatAdv q k) n) true =
        ((q n : ℝ≥0∞)⁻¹) ^ k n := by
      simp only [sacrificeBatchCheckAdvGame, sacrificeBatchConstCheatAdv, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.pure_bind]
      exact eval_sacrificeBatchCheckGame_true_eq_inv_pow_of_invalid habc 0 0 0
    rw [Game.succProbability, heval, ENNReal.toNNReal_pow, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_natCast]
  exact absurd (h1.ge.trans (hsec n r _ hw)) (not_le_of_gt hε)

/-- Counterexample baseline where adversary `A` sees challenge `t` BEFORE choosing `(f, g, h)`. -/
noncomputable def sacrificeAdaptiveTripleGame (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (a b c : ∀ n, ZMod (q n))
    (A : ∀ n, ZMod (q n) → ProbComp (ZMod (q n) × ZMod (q n) × ZMod (q n))) (n : ℕ) : Game :=
  ProbComp.eval do
    let t ← $ᵗ ZMod (q n)
    let ⟨f, g, h⟩ ← A n t
    return decide (tau t (a n) (b n) (c n) f g h = 0)

/-- Adaptive adversary choosing `h = t * (c - a * b)` with `f = g = 0` to force `τ = 0`. -/
def sacrificeAdaptiveCheatAdv (q : ℕ → ℕ) (a b c : ∀ n, ZMod (q n)) :
    ∀ n, ZMod (q n) → ProbComp (ZMod (q n) × ZMod (q n) × ZMod (q n)) :=
  fun n t => pure (0, 0, t * (c n - a n * b n))

/-- When the adversary chooses `(f, g, h)` after seeing `t`, `sacrificeAdaptiveCheatAdv` cheats
with probability `1`, refuting any `Game.SuccWithin` bound `< 1` over arbitrary `{Within}`. -/
theorem not_sacrificeAdaptiveTriple_succWithin_lt {Resource : Type*}
    (q : ℕ → ℕ) [∀ n, NeZero (q n)] (a b c : ∀ n, ZMod (q n))
    {Within : ℕ → Resource →
      (∀ n, ZMod (q n) → ProbComp (ZMod (q n) × ZMod (q n) × ZMod (q n))) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r (sacrificeAdaptiveCheatAdv q a b c)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (sacrificeAdaptiveTripleGame q a b c) Within ε := by
  intro hsec
  have h1 : Game.succProbability
      (sacrificeAdaptiveTripleGame q a b c (sacrificeAdaptiveCheatAdv q a b c) n) = 1 := by
    have hall : ∀ t : ZMod (q n),
        decide (tau t (a n) (b n) (c n) 0 0 (t * (c n - a n * b n)) = 0) = true := by
      intro t
      refine decide_eq_true ?_
      rw [sacrificeTau_eq]
      ring
    simp only [sacrificeAdaptiveTripleGame, sacrificeAdaptiveCheatAdv, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind, hall, PMF.bind_const,
      Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]
  exact absurd (h1.ge.trans (hsec n r _ hw)) (not_le_of_gt hε)

/-! ### 2. Opening uniformity and transcript simulation privacy (`Game.IndistinguishableWithin`) -/

/-- Distinguishing game over the opened pair `(ρ, σ)` from `sacrificeOpeningGame`. -/
noncomputable def sacrificeOpeningDistGame (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (a b t : ∀ n, ZMod (q n))
    (D : ∀ n, (ZMod (q n) × ZMod (q n)) → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let rs ← sacrificeOpeningGame (q n) (a n) (b n) (t n)
    D n rs

/-- Exact `0`-error opening indistinguishability across arbitrary `(a₁, b₁, t₁)` and `(a₂, b₂, t₂)`
over arbitrary `{Within}`. -/
theorem sacrificeOpening_indistinguishableWithin {Resource : Type*}
    (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (a₁ b₁ t₁ a₂ b₂ t₂ : ∀ n, ZMod (q n))
    (Within : ℕ → Resource →
      (∀ n, (ZMod (q n) × ZMod (q n)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (sacrificeOpeningDistGame q a₁ b₁ t₁)
      (sacrificeOpeningDistGame q a₂ b₂ t₂) Within (fun _ _ => 0) := by
  intro n _ D _
  have h1 : sacrificeOpeningDistGame q a₁ b₁ t₁ D n =
      (PMF.uniformOfFintype (ZMod (q n) × ZMod (q n))).bind (fun rs => ProbComp.eval (D n rs)) := by
    simp only [sacrificeOpeningDistGame, ProbComp.eval_bind, eval_sacrificeOpeningGame]
  have h2 : sacrificeOpeningDistGame q a₂ b₂ t₂ D n =
      (PMF.uniformOfFintype (ZMod (q n) × ZMod (q n))).bind (fun rs => ProbComp.eval (D n rs)) := by
    simp only [sacrificeOpeningDistGame, ProbComp.eval_bind, eval_sacrificeOpeningGame]
  rw [h1, h2]
  exact (Game.advantage_self _).le

/-- Real public sacrificing transcript distinguishing game. -/
noncomputable def sacrificeTranscriptRealGame (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (a b c t : ∀ n, ZMod (q n))
    (D : ∀ n, ((ZMod (q n) × ZMod (q n)) × ZMod (q n)) → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let tr ← sacrificeTranscriptGame (q n) (a n) (b n) (c n) (t n)
    D n tr

/-- Simulated public sacrificing transcript distinguishing game. -/
noncomputable def sacrificeTranscriptSimGame (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (D : ∀ n, ((ZMod (q n) × ZMod (q n)) × ZMod (q n)) → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let tr ← sacrificeTranscriptSim (q n)
    D n tr

/-- Exact `0`-error transcript simulation indistinguishability over arbitrary `{Within}` whenever
`∀ n, c n = a n * b n`. -/
theorem sacrificeTranscript_indistinguishableWithin {Resource : Type*}
    (q : ℕ → ℕ) [∀ n, NeZero (q n)] (a b c t : ∀ n, ZMod (q n))
    (hc : ∀ n, c n = a n * b n)
    (Within : ℕ → Resource →
      (∀ n, ((ZMod (q n) × ZMod (q n)) × ZMod (q n)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (sacrificeTranscriptRealGame q a b c t)
      (sacrificeTranscriptSimGame q) Within (fun _ _ => 0) := by
  intro n _ D _
  simp only [sacrificeTranscriptRealGame, sacrificeTranscriptSimGame, ProbComp.eval_bind,
    eval_sacrificeTranscriptGame_eq_sim (hc n) (t n)]
  exact (Game.advantage_self _).le

/-- Exposed real public sacrificing transcript game used to witness the `c ≠ a * b` separation. -/
noncomputable def sacrificeExposedTranscriptGame (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (a b c t : ∀ n, ZMod (q n))
    (D : ∀ n, ((ZMod (q n) × ZMod (q n)) × ZMod (q n)) → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let fg ← $ᵗ (ZMod (q n) × ZMod (q n))
    D n ((rho (t n) (a n) fg.1, b n - fg.2), tau (t n) (a n) (b n) (c n) fg.1 fg.2 (fg.1 * fg.2))

/-- Exposed ideal zero-check sacrificing simulator `(rs, 0)`. -/
noncomputable def sacrificeZeroTauSimGame (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (D : ∀ n, ((ZMod (q n) × ZMod (q n)) × ZMod (q n)) → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let rs ← $ᵗ (ZMod (q n) × ZMod (q n))
    D n (rs, 0)

/-- Distinguisher checking whether `τ = 0` in the public sacrificing transcript. -/
def sacrificeTranscriptTauDistinguisher (q : ℕ → ℕ) :
    ∀ n, ((ZMod (q n) × ZMod (q n)) × ZMod (q n)) → ProbComp Bool :=
  fun _ tr => pure (decide (tr.2 = 0))

/-- When `c n ≠ a n * b n` and `t n ≠ 0`, `sacrificeTranscriptTauDistinguisher` achieves advantage
`1` between `sacrificeExposedTranscriptGame` and `sacrificeZeroTauSimGame`, refuting any
`Game.IndistinguishableWithin` bound `< 1` over arbitrary `{Within}`. -/
theorem not_sacrificeTranscript_indistinguishableWithin_lt {Resource : Type*}
    (q : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))] (a b c t : ∀ n, ZMod (q n))
    {Within : ℕ → Resource →
      (∀ n, ((ZMod (q n) × ZMod (q n)) × ZMod (q n)) → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (habc : a n * b n ≠ c n) (ht : t n ≠ 0)
    (hw : Within n r (sacrificeTranscriptTauDistinguisher q)) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin (sacrificeExposedTranscriptGame q a b c t)
      (sacrificeZeroTauSimGame q) Within ε := by
  intro hsec
  have hne0 : t n * (c n - a n * b n) ≠ 0 :=
    mul_ne_zero ht (sub_ne_zero.mpr (Ne.symm habc))
  have hreal : sacrificeExposedTranscriptGame q a b c t (sacrificeTranscriptTauDistinguisher q) n =
      PMF.pure false := by
    have htau : ∀ fg : ZMod (q n) × ZMod (q n),
        decide (tau (t n) (a n) (b n) (c n) fg.1 fg.2 (fg.1 * fg.2) = 0) = false := fun fg =>
      decide_eq_false (by rw [sacrificeTau_eq]; simpa only [sub_self, sub_zero] using hne0)
    simp only [sacrificeExposedTranscriptGame, sacrificeTranscriptTauDistinguisher,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, htau, PMF.bind_const]
  have hsim : sacrificeZeroTauSimGame q (sacrificeTranscriptTauDistinguisher q) n =
      PMF.pure true := by
    simp only [sacrificeZeroTauSimGame, sacrificeTranscriptTauDistinguisher,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, decide_true, PMF.bind_const]
  have h1 : Game.advantage
      (sacrificeExposedTranscriptGame q a b c t (sacrificeTranscriptTauDistinguisher q) n)
      (sacrificeZeroTauSimGame q (sacrificeTranscriptTauDistinguisher q) n) = 1 := by
    rw [hreal, hsim, Game.advantage_pure_false_left]
    simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]
  exact absurd (h1.ge.trans (hsec n r _ hw)) (not_le_of_gt hε)

/-! ### 3. SPDZ MAC-authenticated sacrifice check (`authSacrificeTau` tampering) -/

/-- Concrete SPDZ MAC-tampering game for `authSacrificeTau`: given shares `sc, sf, sg, sh` built
from uniform MAC key `α ← $ᵗ ZMod (q n)` (via `valid_authSacrificeTau`), corrupt party `0` adds
`(δ_τ, δ_t)` to `(authSacrificeTau t ρ σ sc sf sg sh)` and wins iff `δ_τ ≠ 0` and
`AuthShare.Valid α` still passes. -/
noncomputable def authSacrificeTamperGame (q m : ℕ → ℕ) [∀ n, NeZero (q n)] [∀ n, NeZero (m n)]
    (t ρ σ : ∀ n, ZMod (q n))
    (sc sf sg sh : ∀ n, ZMod (q n) → AuthShare (q n) (m n))
    (A : ∀ n, ProbComp (ZMod (q n) × ZMod (q n))) (n : ℕ) : Game :=
  ProbComp.eval do
    let alpha ← $ᵗ ZMod (q n)
    let δ ← A n
    let tauShare := authSacrificeTau (t n) (ρ n) (σ n)
      (sc n alpha) (sf n alpha) (sg n alpha) (sh n alpha)
    return decide (δ.1 ≠ 0 ∧ (tauShare.tamperParty ⟨0, Nat.pos_of_ne_zero (NeZero.ne (m n))⟩
      δ.1 δ.2).Valid alpha)

/-- Exact `(q n : ℝ≥0)⁻¹` MAC-tampering soundness on `authSacrificeTau` over arbitrary `{Within}`
when input shares satisfy `AuthShare.Valid alpha`. -/
theorem authSacrificeTamper_succWithin {Resource : Type*}
    (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))] [∀ n, NeZero (m n)]
    (t ρ σ : ∀ n, ZMod (q n))
    (sc sf sg sh : ∀ n, ZMod (q n) → AuthShare (q n) (m n))
    (hvalid : ∀ n alpha, (sc n alpha).Valid alpha ∧ (sf n alpha).Valid alpha ∧
      (sg n alpha).Valid alpha ∧ (sh n alpha).Valid alpha)
    (Within : ℕ → Resource → (∀ n, ProbComp (ZMod (q n) × ZMod (q n))) → Prop) :
    Game.SuccWithin (authSacrificeTamperGame q m t ρ σ sc sf sg sh) Within
      (fun n _ => (q n : ℝ≥0)⁻¹) := by
  intro n _ A _
  have hle : (authSacrificeTamperGame q m t ρ σ sc sf sg sh A n) true ≤ (q n : ℝ≥0∞)⁻¹ := by
    simp only [authSacrificeTamperGame, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    rw [PMF.bind_comm]
    apply Cslib.Probability.PMF.bind_apply_le_on_support
    intro δ _
    by_cases h0 : δ.1 = 0
    · simp only [h0, ne_eq, not_true_eq_false, false_and, decide_false, PMF.bind_const,
        PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
    · have heq : ∀ alpha : ZMod (q n),
          decide (δ.1 ≠ 0 ∧ ((authSacrificeTau (t n) (ρ n) (σ n) (sc n alpha) (sf n alpha)
            (sg n alpha) (sh n alpha)).tamperParty ⟨0, Nat.pos_of_ne_zero (NeZero.ne (m n))⟩
            δ.1 δ.2).Valid alpha) = decide (alpha * δ.1 = δ.2) := by
        intro alpha
        obtain ⟨hc, hf, hg, hh⟩ := hvalid n alpha
        have htau := valid_authSacrificeTau (t n) (ρ n) (σ n) hc hf hg hh
        exact decide_eq_decide.mpr
          ((and_iff_right h0).trans (AuthShare.valid_tamperParty_iff htau _ δ.1 δ.2))
      simp_rw [heq]
      exact (eval_macKey_guess_eq h0 δ.2).le
  have htop : (q n : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime (q n)).ne_zero)
  simpa only [Game.succProbability, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] using
    ENNReal.toNNReal_mono htop hle

/-- Constant MAC-tampering adversary setting `(δ_τ, δ_t) = (1, 0)`. -/
def authSacrificeConstTamperAdv (q : ℕ → ℕ) : ∀ n, ProbComp (ZMod (q n) × ZMod (q n)) :=
  fun _ => pure (1, 0)

/-- Sharpness refutation for `authSacrificeTamperGame`: `(1, 0)` succeeds whenever `α = 0`
(exact probability `(q n : ℝ≥0)⁻¹`), refuting any bound `< (q n : ℝ≥0)⁻¹` over arbitrary `{Within}`.
-/
theorem not_authSacrificeTamper_succWithin_lt {Resource : Type*}
    (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))] [∀ n, NeZero (m n)]
    (t ρ σ : ∀ n, ZMod (q n))
    (sc sf sg sh : ∀ n, ZMod (q n) → AuthShare (q n) (m n))
    (hvalid : ∀ n alpha, (sc n alpha).Valid alpha ∧ (sf n alpha).Valid alpha ∧
      (sg n alpha).Valid alpha ∧ (sh n alpha).Valid alpha)
    {Within : ℕ → Resource → (∀ n, ProbComp (ZMod (q n) × ZMod (q n))) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r (authSacrificeConstTamperAdv q)) (hε : ε n r < (q n : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (authSacrificeTamperGame q m t ρ σ sc sf sg sh) Within ε := by
  intro hsec
  have heval : (authSacrificeTamperGame q m t ρ σ sc sf sg sh
      (authSacrificeConstTamperAdv q) n) true = (q n : ℝ≥0∞)⁻¹ := by
    have heq : ∀ alpha : ZMod (q n),
        decide ((1 : ZMod (q n)) ≠ 0 ∧ ((authSacrificeTau (t n) (ρ n) (σ n) (sc n alpha)
          (sf n alpha) (sg n alpha) (sh n alpha)).tamperParty
          ⟨0, Nat.pos_of_ne_zero (NeZero.ne (m n))⟩ 1 0).Valid alpha) =
          decide (alpha * 1 = 0) := by
      intro alpha
      obtain ⟨hc, hf, hg, hh⟩ := hvalid n alpha
      have htau := valid_authSacrificeTau (t n) (ρ n) (σ n) hc hf hg hh
      exact decide_eq_decide.mpr
        ((and_iff_right one_ne_zero).trans (AuthShare.valid_tamperParty_iff htau _ 1 0))
    simp only [authSacrificeTamperGame, authSacrificeConstTamperAdv, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]
    simp_rw [heq]
    exact eval_macKey_guess_eq (p := q n) one_ne_zero 0
  have h1 : Game.succProbability (authSacrificeTamperGame q m t ρ σ sc sf sg sh
      (authSacrificeConstTamperAdv q) n) = (q n : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, heval, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  exact absurd (h1.ge.trans (hsec n r _ hw)) (not_le_of_gt hε)

end Cslib.Crypto.Protocols.MPC.Sacrifice
