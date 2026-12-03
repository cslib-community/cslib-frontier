/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Basic
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.CorruptCommitter
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.HonestCommitter
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Choose
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# UC Bit Commitment in the Local Random-Oracle Hybrid Model

This module assembles the UC realization proofs for the single-session random-oracle bit
commitment protocol `roCommitProtocol` (`h = H(b, r)`, opening `(b, r)`) in the local
$\mathcal{F}_{\mathrm{ro}}$-hybrid model against the existing ideal commitment functionality
`fcom` (`CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment`). This provides a positive
counterpart to the plain-model impossibility results `not_realizesWithin_fcom` and
`not_realizes_fcom` (`CslibFrontier.Crypto.Protocols.UC.Impossibility.Commitment`) on the same
two-party interface `(n := 2, In := CommitmentInput, Out := CommitmentOutput)`.

The proof distinguishes the corruption sets. If both parties are corrupted, the real and the
ideal execution coincide (`eval_exec_roCommit_corruptBoth`). If only the committer is corrupted,
the bound is `advantage_roCommit_corruptCommitter` (`CorruptCommitter.lean`). If the committer is
honest, it is `advantage_roCommit_honestCommitter` (`HonestCommitter.lean`, with the games of its
proof in `HonestGames.lean` and `HonestIdealGame.lean`).

## Scope and model notes

* **Call-bounded statistical UC model** (#8377): The results are proved in this library's
  call-bounded, static-corruption, single-session, pull-based port model (`UC.Execution`,
  `UC.Emulation`, `UC.Composition`). Budgets (`PolyBounded`) count oracle calls and private coin
  draws only; local computation is unbounded. As documented in `EmulatesWithin` and `Emulates`,
  these notions are novel to this library and no implication to or from [Canetti2020]'s
  polynomial-time ITM definitions (Definitions 9, 15, 20 in the ePrint revision of 11 February
  2020) is claimed.
* **Authenticated channel**: Matching `PlainCommitmentScheme.toProtocol`, when committer `0` is
  honest (`0 ∉ C`), `deliverCommit` and `deliverOpen` accept only the exact message posted by `0`,
  modeling an authenticated channel from `0` to `1`.
* **Local vs. global random oracle**: `froDyadic` is composed as a local subroutine inside
  `roCommitProtocol` via `compose (roCommitHybrid saltBits) (froDyadic 2 _ outBits).toProtocol`.
  Hence in the ideal world against `fcom`, the simulator `roCommitSim` owns and programs the
  random-oracle cache internally. A setup that the environment can also access directly, the
  global-setup setting of [CanettiDPW2007], is not modeled here.
* **Single session**: Each `Protocol` models one fixed session, matching `fcom`. Callers needing
  explicit session identifiers can tag queries directly on `fro`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.roCommitDummyError`: the concrete error against the dummy adversary,
  the larger of the honest-committer bound and the corrupted-committer bound.
* `Cslib.Crypto.Protocols.UC.roCommitError`: the concrete error of the realization, as a function
  of the adversary budget and the environment budget.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_roCommitSim_le`: pointwise dummy-adversary distinguishing
  bound for `roCommitSim` across all four static corruption sets `C ⊆ Fin 2`.
* `Cslib.Crypto.Protocols.UC.emulatesDummyWithin_roCommit`: dummy-adversary UC emulation of `fcom`
  by `roCommitProtocol` with simulator budget `3` and concrete error `roCommitDummyError`.
* `Cslib.Crypto.Protocols.UC.realizesWithin_roCommit`: concrete UC realization of `fcom` with
  simulator overhead `compSimPoly 3` and error `roCommitError`.
* `Cslib.Crypto.Protocols.UC.negligible_roCommitDummyError`: `roCommitDummyError` is negligible
  whenever `κ ≤ saltBits κ` and `κ ≤ outBits κ` eventually.
* `Cslib.Crypto.Protocols.UC.realizes_roCommit`: asymptotic UC realization of `fcom` whenever
  `κ ≤ saltBits κ` and `κ ≤ outBits κ` eventually.
* `Cslib.Crypto.Protocols.UC.roCommitError_mono`: `roCommitError` is monotone in the adversary
  budget, as `RealizesWithin.compose_trans` asks of the error of an outer realization.

## References

These works are background for the framework and for the ideal functionality. The simulator and
the concrete bounds proved here are specific to this library's model and are not taken from them.

* [R. Canetti, *Universally Composable Security*][Canetti2020]: the UC framework (emulation,
  black-box simulation, and composition).
* [R. Canetti and M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: the
  ideal commitment functionality, and the impossibility of realizing it without setup.
* [R. Canetti, Y. Dodis, R. Pass, and S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: UC security with global setup, as context for the local oracle here.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

/-! ### Concrete error bounds -/

/-- Concrete dummy-adversary distinguishing error of `roCommitProtocol` at environment call budget
`pZ` and security parameter `κ`: the larger of the honest-committer bound
`(pZ.eval κ - 1) / 2 ^ saltBits κ` and the corrupted-committer bound
`(pZ.eval κ).choose 2 / 2 ^ outBits κ`. -/
@[expose] noncomputable def roCommitDummyError (saltBits outBits : ℕ → ℕ)
    (pZ : Polynomial ℕ) (κ : ℕ) : ℝ≥0 :=
  max (((pZ.eval κ - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ saltBits κ)
      (((pZ.eval κ).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ outBits κ)

/-- Concrete UC realization error of `roCommitProtocol` for adversary budget `pA` and environment
budget `pZ`: `roCommitDummyError` at the budget `absorbPoly pZ pA` of the environment that runs
the adversary itself. -/
@[expose] noncomputable def roCommitError (saltBits outBits : ℕ → ℕ)
    (pA pZ : Polynomial ℕ) (κ : ℕ) : ℝ≥0 :=
  roCommitDummyError saltBits outBits (absorbPoly pZ pA) κ

/-- `roCommitError` is monotone in the adversary budget. This is the hypothesis `hmono` of
`RealizesWithin.compose_trans` when `realizesWithin_roCommit` is the outer realization, that is,
when a protocol that realizes the random oracle replaces it inside `roCommitProtocol`. -/
theorem roCommitError_mono (saltBits outBits : ℕ → ℕ)
    (p p' pZ : Polynomial ℕ) (κ : ℕ) (h : ∀ κ', p.eval κ' ≤ p'.eval κ') :
    roCommitError saltBits outBits p pZ κ ≤ roCommitError saltBits outBits p' pZ κ := by
  have hab : (absorbPoly pZ p).eval κ ≤ (absorbPoly pZ p').eval κ :=
    eval_absorbPoly_mono le_rfl (h κ)
  refine max_le_max ?_ ?_
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hab 1)) (by positivity)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose 2 hab)) (by positivity)

/-! ### Realization theorems -/

/-- Pointwise dummy-adversary distinguishing bound for `roCommitSim saltBits outBits` across all
four static corruption sets `C ⊆ Fin 2` at environment call budget `pZ`. -/
theorem advantage_roCommitSim_le (saltBits outBits : ℕ → ℕ) (C : Finset (Fin 2))
    {Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR)}
    {pZ : Polynomial ℕ} (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool) :
    advantage (roCommitProtocol saltBits outBits) fcom.toProtocol
      (dummyAdversary 2 _ _) (roCommitSim saltBits outBits) C Z κ z ≤
      roCommitDummyError saltBits outBits pZ κ := by
  rcases finset_fin2_cases C with rfl | rfl | rfl | rfl
  · exact (advantage_roCommit_honestCommitter saltBits outBits (by decide) hZ κ z).trans
      (le_max_left _ _)
  · exact (advantage_roCommit_corruptCommitter saltBits outBits hZ κ z).trans (le_max_right _ _)
  · exact (advantage_roCommit_honestCommitter saltBits outBits (by decide) hZ κ z).trans
      (le_max_left _ _)
  · rw [advantage, Game.advantage, eval_exec_roCommit_corruptBoth saltBits outBits Z κ z,
      nndist_self]
    exact zero_le

/-- Concrete dummy-adversary UC emulation of `fcom` by `roCommitProtocol` across all four static
corruption sets `C ⊆ Fin 2`, with simulator budget `3` and concrete distinguishing error
`roCommitDummyError saltBits outBits`. -/
theorem emulatesDummyWithin_roCommit (saltBits outBits : ℕ → ℕ) :
    EmulatesDummyWithin (roCommitProtocol saltBits outBits) fcom.toProtocol 3
      (roCommitDummyError saltBits outBits) :=
  ⟨roCommitSim saltBits outBits, roCommitSim_polyBounded saltBits outBits,
    fun C _ _ hZ κ z => advantage_roCommitSim_le saltBits outBits C hZ κ z⟩

/-- Concrete UC realization of `fcom` by `roCommitProtocol` with simulator overhead `compSimPoly 3`
and concrete error `roCommitError saltBits outBits`. -/
theorem realizesWithin_roCommit (saltBits outBits : ℕ → ℕ) :
    RealizesWithin (roCommitProtocol saltBits outBits) fcom
      (compSimPoly 3) (roCommitError saltBits outBits) :=
  (emulatesDummyWithin_roCommit saltBits outBits).emulatesWithin

/-- `roCommitDummyError saltBits outBits pZ` is negligible whenever both the salt length
`saltBits κ` and digest length `outBits κ` grow at least as fast as `κ`. -/
theorem negligible_roCommitDummyError {saltBits outBits : ℕ → ℕ}
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltBits κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outBits κ) (pZ : Polynomial ℕ) :
    Negligible (roCommitDummyError saltBits outBits pZ) := by
  have hq : PolynomiallyBounded (fun κ => pZ.eval κ) := PolynomiallyBounded.polynomial_eval pZ
  have h1 : Negligible (fun κ => ((pZ.eval κ - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ saltBits κ) :=
    Negligible.polynomiallyBounded_div (hq.tsub fun _ => 1)
      (by simpa only [one_div] using negligible_inv_two_pow_of_eventually_le hSalt)
  have h2 : Negligible (fun κ => ((pZ.eval κ).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ outBits κ) :=
    Negligible.polynomiallyBounded_div hq.choose_two
      (by simpa only [one_div] using negligible_inv_two_pow_of_eventually_le hOut)
  exact negligible_of_le (h1.add h2) fun κ => max_le (le_add_right le_rfl) (le_add_left le_rfl)

/-- Asymptotic UC realization of `fcom` by `roCommitProtocol` in the local random-oracle hybrid
model whenever both the salt length `saltBits κ` and digest length `outBits κ` grow at least as
fast as `κ`. -/
theorem realizes_roCommit {saltBits outBits : ℕ → ℕ}
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltBits κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outBits κ) :
    Realizes (roCommitProtocol saltBits outBits) fcom :=
  (realizesWithin_roCommit saltBits outBits).emulates fun pA pZ =>
    negligible_roCommitDummyError hSalt hOut (absorbPoly pZ pA)

end Cslib.Crypto.Protocols.UC

end
