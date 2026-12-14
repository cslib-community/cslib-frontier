/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinearSigmaProtocol
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Concrete
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Interactive.Concrete
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Concrete security and algebraic attacks for fair-coin linear Sigma protocols

This module equips `PrimeOrderGroupFamily.linearProbFamily`
(`CslibFrontier.Crypto.Computational.LinearSigmaProtocol`) with concrete
`Game.IndistinguishableWithin`, `Game.SuccWithin`, and algebraic soundness-tightness theorems:

* **Special soundness transfer**: `linearProbFamily_specialSoundness` transfers
  `SigmaProtocol.linear_specialSoundness` to `F.linearProbFamily ψ u ι i` using
  `Fact (F.order i.2).Prime`.
* **Concrete Attack Game 20.4 SHVZK** (`chvzkRealGame` vs `chvzkSimGame`):
  `indistinguishableWithin_chvzkGame_linearProbFamily`,
  `indistinguishableWithin_chvzkGame_linearProbFamily_parallelRepetition`, and
  `indistinguishableWithin_chvzkGame_linearProbFamily_andProof` package single-session, `k`-fold
  parallel-repeated, and `AND`-composed fair-coin linear Sigma protocols into
  `Game.IndistinguishableWithin` over arbitrary `(Resource, Within)` with `1 / 2 ^ n` fair-coin
  nonce distance per copy.
* **Concrete witnessless `acceptanceGame` soundness**:
  `succWithin_acceptanceGame_linearProbFamily` and
  `succWithin_acceptanceGame_linearProbFamily_parallelRepetition` give `1 / |C (idx n)|` and
  `(1 / |C (idx n)|) ^ (k (idx n))` `Game.SuccWithin` bounds against `MaliciousProver` on false
  linear statements `¬ ∃ x, ψ (idx n) (y n) x = u (idx n) (y n)`.
* **Algebraic zero-response challenge-guessing attacks**: setting commitment
  `-(ι i c₀ • u i y)` and response `0` satisfies `Accepts` at `c₀` unconditionally
  (`linearProbFamily_accepts_negSmul_zero`), yielding sharp `(Fintype.card (C i) : ℝ≥0)⁻¹` plain
  soundness equality (`succProbability_soundGame_linearProbFamily_zeroGuess`) and lower-bound
  refutations for both plain `soundGame` (`not_succWithin_soundGame_linearProbFamily_lt`) and
  word-encoded parallel `acceptanceGame`
  (`not_succWithin_acceptanceGame_linearProbFamily_parallelRepetition_lt`).

## Main results

In namespace `Cslib.Crypto.PrimeOrderGroupFamily`:

* `linearProbFamily_specialSoundness`
* `indistinguishableWithin_chvzkGame_linearProbFamily`
* `indistinguishableWithin_chvzkGame_linearProbFamily_parallelRepetition`
* `indistinguishableWithin_chvzkGame_linearProbFamily_andProof`
* `succWithin_acceptanceGame_linearProbFamily`
* `succWithin_acceptanceGame_linearProbFamily_parallelRepetition`
* `linearProbFamily_accepts_negSmul_zero`
* `succProbability_soundGame_linearProbFamily_zeroGuess`,
  `not_succWithin_soundGame_linearProbFamily_lt`
* `inv_card_pow_le_acceptanceGame_linearProbFamily_zeroGuess`,
  `not_succWithin_acceptanceGame_linearProbFamily_parallelRepetition_lt`

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Theorem 19.12 and Section 20.4.2 (Attack Game 20.4).
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Protocols Protocols.SigmaProtocol Interactive
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### Special soundness and concrete Attack Game 20.4 SHVZK -/

section ConcreteSHVZK

/-- Every `F.linearProbFamily ψ u ι i` satisfies `SpecialSoundness` with extractor
`linearExtract (ι i)` using `Fact (F.order i.2).Prime`. -/
theorem linearProbFamily_specialSoundness {Y N C : ℕ × F.Desc → Type}
    [∀ i, AddCommGroup (N i)] [∀ i, Module (ZMod (F.order i.2)) (N i)] [∀ i, DecidableEq (N i)]
    (ψ : ∀ i, Y i → ZMod (F.order i.2) →ₗ[ZMod (F.order i.2)] N i)
    (u : ∀ i, Y i → N i) (ι : ∀ i : ℕ × F.Desc, C i ↪ ZMod (F.order i.2))
    (i : ℕ × F.Desc) :
    (F.linearProbFamily ψ u ι i).SpecialSoundness (fun x y => ψ i y x = u i y)
      (linearExtract (ι i)) :=
  linear_specialSoundness (ψ i) (u i) (ι i)

/-- Concrete Attack Game 20.4 indistinguishability for `F.linearProbFamily ψ u ι` over
`(setup n).map (n, ·)` against any typed simulator `sim` whose realization error `δ (n, d)` is at
most `εS n r` on `(setup n).support`: distinguishing advantage is at most `(1 / 2) ^ n + εS n r`
against every adversary admitted by `Within`. -/
theorem indistinguishableWithin_chvzkGame_linearProbFamily {Y N C : ℕ × F.Desc → Type}
    {σ : Type} {Resource : Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module (ZMod (F.order i.2)) (N i)] [∀ i, DecidableEq (N i)]
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {ψ : ∀ i, Y i → ZMod (F.order i.2) →ₗ[ZMod (F.order i.2)] N i}
    {u : ∀ i, Y i → N i} {ι : ∀ i : ℕ × F.Desc, C i ↪ ZMod (F.order i.2)}
    {R : ∀ i, ZMod (F.order i.2) → Y i → Prop}
    {simulate : ∀ i, Y i → C i → PMF (N i × ZMod (F.order i.2))}
    {sim : Simulator (ℕ × F.Desc) Y N C (fun i => ZMod (F.order i.2))}
    {δ : ℕ × F.Desc → ℝ≥0∞} {εS : ℕ → Resource → ℝ≥0}
    (setup : ℕ → PMF F.Desc)
    (hS : ∀ i, (linear (ψ i) (u i) (ι i)).SpecialHVZK (R i) (simulate i))
    (hreal : SimulatorRealizedBy simulate sim δ)
    (hδ : ∀ n r, ∀ d ∈ (setup n).support, δ (n, d) ≤ εS n r)
    {Within : ℕ → Resource → CHVZKAdversary (ℕ × F.Desc) (fun i => ZMod (F.order i.2)) Y N C
      (fun i => ZMod (F.order i.2)) σ → Prop} :
    Game.IndistinguishableWithin
      (chvzkRealGame (F.linearProbFamily ψ u ι) R (fun n => (setup n).map (n, ·)))
      (chvzkSimGame R (fun n => (setup n).map (n, ·)) sim)
      Within (fun n r => (1 / 2 : ℝ≥0) ^ n + εS n r) := by
  intro n r A _
  refine hreal.advantage_chvzkGame_le_of_closeTo_transcript
    (P := fun i => linear (ψ i) (u i) (ι i)) (P' := F.linearProbFamily ψ u ι)
    (εP := (1 / 2 : ℝ≥0) ^ n) (εS := εS n r) hS (fun i hi x y _ c => ?_)
    (fun i hi => ?_) A
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    simpa [one_div_pow] using F.closeTo_transcript_linearProbFamily ψ u ι (n, d) x y c
  · obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    exact hδ n r d hd

/-- Concrete Attack Game 20.4 indistinguishability for `k`-fold parallel repetition of
`F.linearProbFamily ψ u ι` against `parallelSimulator sim k`: when `k (n, d) ≤ K n` across
`(setup n).support` and `δ (n, d) ≤ εS n r`, the distinguishing advantage is at most
`(K n : ℝ≥0) * (1 / 2) ^ n + (K n : ℝ≥0) * εS n r`. -/
theorem indistinguishableWithin_chvzkGame_linearProbFamily_parallelRepetition
    {Y N C : ℕ × F.Desc → Type} {σ : Type} {Resource : Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module (ZMod (F.order i.2)) (N i)] [∀ i, DecidableEq (N i)]
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {ψ : ∀ i, Y i → ZMod (F.order i.2) →ₗ[ZMod (F.order i.2)] N i}
    {u : ∀ i, Y i → N i} {ι : ∀ i : ℕ × F.Desc, C i ↪ ZMod (F.order i.2)}
    {R : ∀ i, ZMod (F.order i.2) → Y i → Prop}
    {simulate : ∀ i, Y i → C i → PMF (N i × ZMod (F.order i.2))}
    {sim : Simulator (ℕ × F.Desc) Y N C (fun i => ZMod (F.order i.2))}
    {δ : ℕ × F.Desc → ℝ≥0∞} {εS : ℕ → Resource → ℝ≥0}
    (setup : ℕ → PMF F.Desc) (k : ℕ × F.Desc → ℕ) (K : ℕ → ℕ)
    (hS : ∀ i, (linear (ψ i) (u i) (ι i)).SpecialHVZK (R i) (simulate i))
    (hreal : SimulatorRealizedBy simulate sim δ)
    (hk : ∀ n, ∀ d ∈ (setup n).support, k (n, d) ≤ K n)
    (hδ : ∀ n r, ∀ d ∈ (setup n).support, δ (n, d) ≤ εS n r)
    {Within : ℕ → Resource → CHVZKAdversary (ℕ × F.Desc) (fun i => ZMod (F.order i.2)) Y
      (fun i => Fin (k i) → N i) (fun i => Fin (k i) → C i)
      (fun i => Fin (k i) → ZMod (F.order i.2)) σ → Prop} :
    Game.IndistinguishableWithin
      (chvzkRealGame (fun i => (F.linearProbFamily ψ u ι i).parallelRepetition (k i)) R
        (fun n => (setup n).map (n, ·)))
      (chvzkSimGame R (fun n => (setup n).map (n, ·)) (parallelSimulator sim k))
      Within (fun n r => (K n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n + (K n : ℝ≥0) * εS n r) := by
  refine indistinguishableWithin_chvzkGame_parallelRepetition k K hS hreal
    (fun n i hi => ?_) (fun n _ i hi x y _ c => ?_) (fun n r i hi => ?_)
  · obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    exact hk n d hd
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    simpa [one_div_pow] using F.closeTo_transcript_linearProbFamily ψ u ι (n, d) x y c
  · obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    exact hδ n r d hd

/-- Concrete Attack Game 20.4 indistinguishability for `AND`-composition of two fair-coin linear
Sigma protocol families against `andSimulator sim₀ sim₁`: distinguishing advantage is at most
`2 * (1 / 2) ^ n + (εS₀ n r + εS₁ n r)`. -/
theorem indistinguishableWithin_chvzkGame_linearProbFamily_andProof
    {Y₀ N₀ Y₁ N₁ C : ℕ × F.Desc → Type} {σ : Type} {Resource : Type*}
    [∀ i, AddCommGroup (N₀ i)] [∀ i, Module (ZMod (F.order i.2)) (N₀ i)] [∀ i, DecidableEq (N₀ i)]
    [∀ i, AddCommGroup (N₁ i)] [∀ i, Module (ZMod (F.order i.2)) (N₁ i)] [∀ i, DecidableEq (N₁ i)]
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {ψ₀ : ∀ i, Y₀ i → ZMod (F.order i.2) →ₗ[ZMod (F.order i.2)] N₀ i}
    {u₀ : ∀ i, Y₀ i → N₀ i}
    {ψ₁ : ∀ i, Y₁ i → ZMod (F.order i.2) →ₗ[ZMod (F.order i.2)] N₁ i}
    {u₁ : ∀ i, Y₁ i → N₁ i}
    {ι : ∀ i : ℕ × F.Desc, C i ↪ ZMod (F.order i.2)}
    {R₀ : ∀ i, ZMod (F.order i.2) → Y₀ i → Prop}
    {R₁ : ∀ i, ZMod (F.order i.2) → Y₁ i → Prop}
    {simulate₀ : ∀ i, Y₀ i → C i → PMF (N₀ i × ZMod (F.order i.2))}
    {simulate₁ : ∀ i, Y₁ i → C i → PMF (N₁ i × ZMod (F.order i.2))}
    {sim₀ : Simulator (ℕ × F.Desc) Y₀ N₀ C (fun i => ZMod (F.order i.2))}
    {sim₁ : Simulator (ℕ × F.Desc) Y₁ N₁ C (fun i => ZMod (F.order i.2))}
    {δ₀ δ₁ : ℕ × F.Desc → ℝ≥0∞} {εS₀ εS₁ : ℕ → Resource → ℝ≥0}
    (setup : ℕ → PMF F.Desc)
    (hS₀ : ∀ i, (linear (ψ₀ i) (u₀ i) (ι i)).SpecialHVZK (R₀ i) (simulate₀ i))
    (hS₁ : ∀ i, (linear (ψ₁ i) (u₁ i) (ι i)).SpecialHVZK (R₁ i) (simulate₁ i))
    (hreal₀ : SimulatorRealizedBy simulate₀ sim₀ δ₀)
    (hreal₁ : SimulatorRealizedBy simulate₁ sim₁ δ₁)
    (hδ₀ : ∀ n r, ∀ d ∈ (setup n).support, δ₀ (n, d) ≤ εS₀ n r)
    (hδ₁ : ∀ n r, ∀ d ∈ (setup n).support, δ₁ (n, d) ≤ εS₁ n r)
    {Within : ℕ → Resource →
      CHVZKAdversary (ℕ × F.Desc)
        (fun i => ZMod (F.order i.2) × ZMod (F.order i.2))
        (fun i => Y₀ i × Y₁ i) (fun i => N₀ i × N₁ i) C
        (fun i => ZMod (F.order i.2) × ZMod (F.order i.2)) σ → Prop} :
    Game.IndistinguishableWithin
      (chvzkRealGame
        (fun i => (F.linearProbFamily ψ₀ u₀ ι i).andProof (F.linearProbFamily ψ₁ u₁ ι i))
        (fun i x y => R₀ i x.1 y.1 ∧ R₁ i x.2 y.2) (fun n => (setup n).map (n, ·)))
      (chvzkSimGame
        (fun i x y => R₀ i x.1 y.1 ∧ R₁ i x.2 y.2) (fun n => (setup n).map (n, ·))
        (andSimulator sim₀ sim₁))
      Within (fun n r => 2 * (1 / 2 : ℝ≥0) ^ n + (εS₀ n r + εS₁ n r)) := by
  refine (indistinguishableWithin_chvzkGame_andProof (Within := Within)
    (εP₀ := fun n _ => (1 / 2 : ℝ≥0) ^ n) (εP₁ := fun n _ => (1 / 2 : ℝ≥0) ^ n)
    (εS₀ := εS₀) (εS₁ := εS₁) hS₀ hS₁ hreal₀ hreal₁
    (fun n _ i hi x y _ c => ?_) (fun n _ i hi x y _ c => ?_)
    (fun n r i hi => ?_) (fun n r i hi => ?_)).mono fun n r => ?_
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    simpa [one_div_pow] using F.closeTo_transcript_linearProbFamily ψ₀ u₀ ι (n, d) x y c
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    simpa [one_div_pow] using F.closeTo_transcript_linearProbFamily ψ₁ u₁ ι (n, d) x y c
  · obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    exact hδ₀ n r d hd
  · obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    exact hδ₁ n r d hd
  · rw [two_mul]

end ConcreteSHVZK

/-! ### Concrete acceptance soundness and algebraic zero-response attacks -/

section ConcreteSoundness

/-- Concrete soundness in `Game.SuccWithin` for single-round `acceptanceGame` of
`F.linearProbFamily ψ u ι` against `MaliciousProver (ℕ × F.Desc)` on false statements
`∀ n, ¬ ∃ x, ψ (idx n) (y n) x = u (idx n) (y n)`. -/
theorem succWithin_acceptanceGame_linearProbFamily {Y N C : ℕ × F.Desc → Type} {Resource : Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module (ZMod (F.order i.2)) (N i)] [∀ i, DecidableEq (N i)]
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (ψ : ∀ i, Y i → ZMod (F.order i.2) →ₗ[ZMod (F.order i.2)] N i)
    (u : ∀ i, Y i → N i) (ι : ∀ i : ℕ × F.Desc, C i ↪ ZMod (F.order i.2))
    (enc : Encoding (ℕ × F.Desc) Y N C fun i => ZMod (F.order i.2))
    {idx : ℕ → ℕ × F.Desc} {y : ∀ n, Y (idx n)}
    (hy : ∀ n, ¬ ∃ x, ψ (idx n) (y n) x = u (idx n) (y n))
    {Within : ℕ → Resource → MaliciousProver (ℕ × F.Desc) → Prop} :
    Game.SuccWithin
      (fun A n => acceptanceGame (F.linearProbFamily ψ u ι) enc A (idx n) (y n)
        (PMF.uniformOfFintype (C (idx n))))
      Within (fun n _ => 1 / (Fintype.card (C (idx n)) : ℝ≥0)) :=
  succWithin_acceptanceGame (F.linearProbFamily_specialSoundness ψ u ι) hy

/-- Concrete exponential soundness amplification in `Game.SuccWithin` for `k`-fold parallel
repetition of `F.linearProbFamily ψ u ι` against `MaliciousProver (ℕ × F.Desc)` on false
statements `∀ n, ¬ ∃ x, ψ (idx n) (y n) x = u (idx n) (y n)`. -/
theorem succWithin_acceptanceGame_linearProbFamily_parallelRepetition
    {Y N C : ℕ × F.Desc → Type} {Resource : Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module (ZMod (F.order i.2)) (N i)] [∀ i, DecidableEq (N i)]
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (ψ : ∀ i, Y i → ZMod (F.order i.2) →ₗ[ZMod (F.order i.2)] N i)
    (u : ∀ i, Y i → N i) (ι : ∀ i : ℕ × F.Desc, C i ↪ ZMod (F.order i.2))
    (enc : Encoding (ℕ × F.Desc) Y N C fun i => ZMod (F.order i.2))
    (k : ℕ × F.Desc → ℕ)
    {idx : ℕ → ℕ × F.Desc} {y : ∀ n, Y (idx n)}
    (hy : ∀ n, ¬ ∃ x, ψ (idx n) (y n) x = u (idx n) (y n))
    {Within : ℕ → Resource → MaliciousProver (ℕ × F.Desc) → Prop} :
    Game.SuccWithin
      (fun A n => acceptanceGame (fun i => (F.linearProbFamily ψ u ι i).parallelRepetition (k i))
        (enc.parallelRepetition k) A (idx n) (y n)
        (PMF.uniformOfFintype (Fin (k (idx n)) → C (idx n))))
      Within (fun n _ => (1 / (Fintype.card (C (idx n)) : ℝ≥0)) ^ (k (idx n))) :=
  succWithin_acceptanceGame_parallelRepetition (F.linearProbFamily_specialSoundness ψ u ι) k hy

/-- For every linear Sigma protocol `F.linearProbFamily ψ u ι i`, statement `y : Y i`, and
challenge `c₀ : C i`, the algebraic zero-response commitment `-(ι i c₀ • u i y)` paired with `0`
satisfies the verifier's acceptance condition at `c₀`. -/
@[simp] theorem linearProbFamily_accepts_negSmul_zero {Y N C : ℕ × F.Desc → Type}
    [∀ i, AddCommGroup (N i)] [∀ i, Module (ZMod (F.order i.2)) (N i)] [∀ i, DecidableEq (N i)]
    (ψ : ∀ i, Y i → ZMod (F.order i.2) →ₗ[ZMod (F.order i.2)] N i)
    (u : ∀ i, Y i → N i) (ι : ∀ i : ℕ × F.Desc, C i ↪ ZMod (F.order i.2))
    (i : ℕ × F.Desc) (y : Y i) (c₀ : C i) :
    (F.linearProbFamily ψ u ι i).Accepts y (-(ι i c₀ • u i y)) c₀ 0 := by
  change (linear (ψ i) (u i) (ι i)).Accepts y (-(ι i c₀ • u i y)) c₀ 0
  rw [linear_accepts_iff, map_zero, neg_add_cancel]

/-- **Sharp plain-model challenge-guessing soundness equality**: on any false linear statement
`y ∉ Interactive.language (Function.swap fun x y => ψ i y x = u i y)`, the algebraic zero-response
prover `interactiveFixedProver (-(ι i c₀ • u i y)) 0` wins `soundGame` with exact probability
`(Fintype.card (C i) : ℝ≥0)⁻¹`. -/
theorem succProbability_soundGame_linearProbFamily_zeroGuess {Y N C : ℕ × F.Desc → Type}
    [∀ i, AddCommGroup (N i)] [∀ i, Module (ZMod (F.order i.2)) (N i)] [∀ i, DecidableEq (N i)]
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (ψ : ∀ i, Y i → ZMod (F.order i.2) →ₗ[ZMod (F.order i.2)] N i)
    (u : ∀ i, Y i → N i) (ι : ∀ i : ℕ × F.Desc, C i ↪ ZMod (F.order i.2))
    (i : ℕ × F.Desc) {y : Y i}
    (hy : y ∉ Interactive.language (Function.swap fun x y => ψ i y x = u i y))
    (c₀ : C i) (n : ℕ) :
    Game.succProbability
        ((F.linearProbFamily ψ u ι i).soundGame y
          ((F.linearProbFamily ψ u ι i).interactiveFixedProver (-(ι i c₀ • u i y)) 0) n) =
      (Fintype.card (C i) : ℝ≥0)⁻¹ :=
  (F.linearProbFamily ψ u ι i).succProbability_soundGame_fixedProver_of_specialSoundness
    (F.linearProbFamily_specialSoundness ψ u ι i) hy
    (F.linearProbFamily_accepts_negSmul_zero ψ u ι i y c₀) n

/-- **Plain-model zero-response soundness refutation**: whenever `Within` admits
`interactiveFixedProver (-(ι i c₀ • u i (y n₀))) 0` on a false statement at `n₀`, no
`Game.SuccWithin` bound strictly below `(Fintype.card (C i) : ℝ≥0)⁻¹` can hold. -/
theorem not_succWithin_soundGame_linearProbFamily_lt {Y N C : ℕ × F.Desc → Type}
    {Resource : Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module (ZMod (F.order i.2)) (N i)] [∀ i, DecidableEq (N i)]
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (ψ : ∀ i, Y i → ZMod (F.order i.2) →ₗ[ZMod (F.order i.2)] N i)
    (u : ∀ i, Y i → N i) (ι : ∀ i : ℕ × F.Desc, C i ↪ ZMod (F.order i.2))
    {i : ℕ × F.Desc} {y : ℕ → Y i} {c₀ : C i} {n₀ : ℕ} {r₀ : Resource}
    (hy : y n₀ ∉ Interactive.language (Function.swap fun x y => ψ i y x = u i y))
    {Within : ℕ → Resource →
      (ℕ → ProbOracleComp OracleSpec.empty
        (ProverStrategy (ProbOracleComp OracleSpec.empty)
          (F.linearProbFamily ψ u ι i).interactiveSpec Unit)) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hw : Within n₀ r₀
      ((F.linearProbFamily ψ u ι i).interactiveFixedProver (-(ι i c₀ • u i (y n₀))) 0))
    (hlt : ε n₀ r₀ < (Fintype.card (C i) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (fun A n => (F.linearProbFamily ψ u ι i).soundGame (y n) A n) Within ε := by
  intro hsucc
  have hle := hsucc n₀ r₀ _ hw
  rw [F.succProbability_soundGame_linearProbFamily_zeroGuess ψ u ι i hy c₀ n₀] at hle
  exact hlt.not_ge hle

open Classical in
/-- **Encoded parallel challenge-guessing lower bound**: for any challenge tuple `c₀`,
`constantProver (enc.parallelRepetition k) (fun i j => -(ι i (c₀ i j) • u i (y_fn i)))` with
constant `0` response succeeds in `k`-fold parallel `acceptanceGame` at `idx n₀` with probability
at least `((Fintype.card (C (idx n₀)) : ℝ≥0)⁻¹) ^ (k (idx n₀))`. -/
theorem inv_card_pow_le_acceptanceGame_linearProbFamily_zeroGuess
    {Y N C : ℕ × F.Desc → Type}
    [∀ i, AddCommGroup (N i)] [∀ i, Module (ZMod (F.order i.2)) (N i)] [∀ i, DecidableEq (N i)]
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (ψ : ∀ i, Y i → ZMod (F.order i.2) →ₗ[ZMod (F.order i.2)] N i)
    (u : ∀ i, Y i → N i) (ι : ∀ i : ℕ × F.Desc, C i ↪ ZMod (F.order i.2))
    (enc : Encoding (ℕ × F.Desc) Y N C fun i => ZMod (F.order i.2))
    (k : ℕ × F.Desc → ℕ) (y_fn : ∀ i, Y i)
    (c₀ : ∀ i, Fin (k i) → C i) (i₀ : ℕ × F.Desc) :
    ((Fintype.card (C i₀) : ℝ≥0)⁻¹) ^ (k i₀) ≤
      Game.succProbability
        (acceptanceGame (fun i => (F.linearProbFamily ψ u ι i).parallelRepetition (k i))
          (enc.parallelRepetition k)
          (constantProver (enc.parallelRepetition k)
            (fun i j => -(ι i (c₀ i j) • u i (y_fn i))) (fun _ _ => 0))
          i₀ (y_fn i₀) (PMF.uniformOfFintype (Fin (k i₀) → C i₀))) := by
  let t₀ : Fin (k i₀) → N i₀ := fun j => -(ι i₀ (c₀ i₀ j) • u i₀ (y_fn i₀))
  let z₀ : Fin (k i₀) → ZMod (F.order i₀.2) := fun _ => 0
  have hacc : AcceptsWord (fun i => (F.linearProbFamily ψ u ι i).parallelRepetition (k i))
      (enc.parallelRepetition k) i₀ (y_fn i₀)
      ((enc.parallelRepetition k).commitment i₀ t₀) (c₀ i₀)
      ((enc.parallelRepetition k).response i₀ z₀) := by
    refine ⟨t₀, z₀, rfl, rfl, parallelRepetition_accepts_iff.mpr fun j => ?_⟩
    exact F.linearProbFamily_accepts_negSmul_zero ψ u ι i₀ (y_fn i₀) (c₀ i₀ j)
  have hle :
      (Fintype.card (Fin (k i₀) → C i₀) : ℝ≥0∞)⁻¹ ≤
        acceptanceGame (fun i => (F.linearProbFamily ψ u ι i).parallelRepetition (k i))
          (enc.parallelRepetition k)
          (constantProver (enc.parallelRepetition k)
            (fun i j => -(ι i (c₀ i j) • u i (y_fn i))) (fun _ _ => 0))
          i₀ (y_fn i₀) (PMF.uniformOfFintype (Fin (k i₀) → C i₀)) true := by
    simp only [acceptanceGame, constantProver_commit, constantProver_respond,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind,
      PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (c₀ i₀))
    dsimp only [t₀, z₀] at hacc
    simp [PMF.pure_apply, hacc, PMF.uniformOfFintype_apply]
  have hcard :
      ((((Fintype.card (C i₀) : ℝ≥0)⁻¹) ^ (k i₀) : ℝ≥0) : ℝ≥0∞) =
        (Fintype.card (Fin (k i₀) → C i₀) : ℝ≥0∞)⁻¹ := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.coe_pow,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast,
      ENNReal.inv_pow]
  ennreal_to_nnreal [Game.succProbability] using hcard ▸ hle

/-- **Parallel `acceptanceGame` zero-response soundness refutation**: whenever `Within` admits the
algebraic zero-response `constantProver`, no `Game.SuccWithin` bound strictly below
`((Fintype.card (C (idx n₀)) : ℝ≥0)⁻¹) ^ (k (idx n₀))` can hold. -/
theorem not_succWithin_acceptanceGame_linearProbFamily_parallelRepetition_lt
    {Y N C : ℕ × F.Desc → Type} {Resource : Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module (ZMod (F.order i.2)) (N i)] [∀ i, DecidableEq (N i)]
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (ψ : ∀ i, Y i → ZMod (F.order i.2) →ₗ[ZMod (F.order i.2)] N i)
    (u : ∀ i, Y i → N i) (ι : ∀ i : ℕ × F.Desc, C i ↪ ZMod (F.order i.2))
    (enc : Encoding (ℕ × F.Desc) Y N C fun i => ZMod (F.order i.2))
    (k : ℕ × F.Desc → ℕ) (idx : ℕ → ℕ × F.Desc) (y_fn : ∀ i, Y i)
    (c₀ : ∀ i, Fin (k i) → C i) {n₀ : ℕ} {r₀ : Resource}
    {Within : ℕ → Resource → MaliciousProver (ℕ × F.Desc) → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hw : Within n₀ r₀
      (constantProver (enc.parallelRepetition k)
        (fun i j => -(ι i (c₀ i j) • u i (y_fn i))) (fun _ _ => 0)))
    (hlt : ε n₀ r₀ < ((Fintype.card (C (idx n₀)) : ℝ≥0)⁻¹) ^ (k (idx n₀))) :
    ¬ Game.SuccWithin
        (fun A n => acceptanceGame
          (fun i => (F.linearProbFamily ψ u ι i).parallelRepetition (k i))
          (enc.parallelRepetition k) A (idx n) (y_fn (idx n))
          (PMF.uniformOfFintype (Fin (k (idx n)) → C (idx n))))
        Within ε :=
  fun hsucc =>
    hlt.not_ge
      ((F.inv_card_pow_le_acceptanceGame_linearProbFamily_zeroGuess
        ψ u ι enc k y_fn c₀ (idx n₀)).trans (hsucc n₀ r₀ _ hw))

end ConcreteSoundness

end Cslib.Crypto.PrimeOrderGroupFamily
