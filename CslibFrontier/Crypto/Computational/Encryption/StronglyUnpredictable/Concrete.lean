/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.StronglyUnpredictable
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Experiment
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete ciphertext-hit and collision bounds for strongly unpredictable encryption

Packages `CiphertextHitBound`, `CiphertextHitBound.collision_le`, and `StronglyUnpredictable` from
`CslibFrontier.Crypto.Computational.Encryption.StronglyUnpredictable` into `Game.SuccWithin`,
establishes concrete-to-asymptotic bridges, and exhibits exact `= 1` target-hit and collision
attacks whenever an encryption output distribution is a non-error point mass `PMF.pure (some c)`.
Single-parameter `Game.SuccWithin` bounds fail whenever one `(n, r)` parameter admits such a
point mass with `ε n r < 1`, whereas asymptotic `StronglyUnpredictable` fails whenever some nonzero
constant threshold `δ` is reached at arbitrarily large parameters (`∃ᶠ n in Filter.atTop`), and in
particular for point masses (`δ = 1`).

## Main definitions

* `Cslib.Crypto.Encryption.ciphertextHitGame`: concrete target-hit experiment against selector `A`.
* `Cslib.Crypto.Encryption.ciphertextCollisionGame`: concrete two-ciphertext non-error collision
  experiment against pair selector `A`.
* `Cslib.Crypto.Encryption.deterministicHitAttack`: adversary deterministically submitting
  `(pk n, m n, c n)`.
* `Cslib.Crypto.Encryption.deterministicCollisionAttack`: adversary deterministically submitting
  `((pk n, m n), (pk n, m n))`.

## Main results

* `Cslib.Crypto.Encryption.succProbability_ciphertextHitGame_of_eval_pure`,
  `Cslib.Crypto.Encryption.succProbability_ciphertextHitGame_le`,
  `Cslib.Crypto.Encryption.ciphertextHit_succWithin_of_bound`: point evaluation (for any selector
  whose evaluated law at `n` is `PMF.pure (pk, m, cStar)`) and `Game.SuccWithin` bound for
  `ciphertextHitGame`.
* `Cslib.Crypto.Encryption.succProbability_ciphertextCollisionGame_le`,
  `Cslib.Crypto.Encryption.ciphertextCollision_succWithin_of_bound`: `Game.SuccWithin` lifting of
  `CiphertextHitBound.collision_le`.
* `Cslib.Crypto.Encryption.stronglyUnpredictable_of_ciphertextHit_succWithin`,
  `Cslib.Crypto.Encryption.stronglyUnpredictable_indistinguishable_collision`:
  concrete-to-asymptotic `StronglyUnpredictable` and collision indistinguishability bridges.
* `Cslib.Crypto.Encryption.succProbability_deterministicHitAttack`,
  `Cslib.Crypto.Encryption.succProbability_deterministicCollisionAttack`,
  `Cslib.Crypto.Encryption.not_ciphertextHit_succWithin_of_deterministic`,
  `Cslib.Crypto.Encryption.not_ciphertextCollision_succWithin_of_deterministic`: exact `= 1`
  single-parameter `Game.SuccWithin` refutations when `ProbComp.eval (encrypt n (pk n) (m n))` is
  a point mass `PMF.pure (some c)`.
* `Cslib.Crypto.Encryption.not_stronglyUnpredictable_of_frequently_ge`,
  `Cslib.Crypto.Encryption.not_stronglyUnpredictable_of_frequently_pointMass`: asymptotic refutation
  whenever a nonzero ciphertext hit threshold `δ` (or a `PMF.pure (some c)` point mass) occurs at
  arbitrarily large security parameters.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section
  21.4.1 (p. 872) and Section 21.9.6 (p. 897).
-/

public section

namespace Cslib.Crypto.Encryption

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Concrete hit and collision games -/

/-- Target-hit experiment for strongly unpredictable ciphertexts: an adversary chooses
`(pk, m, cStar)` at parameter `n`, and wins iff `encrypt n pk m` outputs `some cStar`. -/
@[expose] noncomputable def ciphertextHitGame {PK Msg C : ℕ → Type} [∀ n, DecidableEq (C n)]
    (encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n)))
    (A : ∀ n, ProbComp (PK n × Msg n × C n)) (n : ℕ) : Game :=
  ProbComp.eval do
    let (pk, m, cStar) ← A n
    let c ← encrypt n pk m
    return decide (c = some cStar)

/-- Two-ciphertext collision experiment corresponding to `CiphertextHitBound.collision_le`: an
adversary chooses `((pk₁, m₁), (pk₂, m₂))` at parameter `n`, and wins iff two independent
encryptions collide on a non-error (`some`) ciphertext. -/
@[expose] noncomputable def ciphertextCollisionGame {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)]
    (encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n)))
    (A : ∀ n, ProbComp ((PK n × Msg n) × (PK n × Msg n))) (n : ℕ) : Game :=
  ProbComp.eval do
    let ((pk₁, m₁), (pk₂, m₂)) ← A n
    let c₁ ← encrypt n pk₁ m₁
    let c₂ ← encrypt n pk₂ m₂
    return decide (c₁ = c₂ ∧ c₁.isSome)

private theorem succProbability_hit_point {PK Msg C : Type} [DecidableEq C]
    (encrypt : PK → Msg → ProbComp (Option C)) (pk : PK) (m : Msg) (cStar : C) :
    Experiment.succProbability (do
      let c ← encrypt pk m
      return decide (c = some cStar)) =
      ((ProbComp.eval (encrypt pk m)) (some cStar)).toNNReal := by
  simp only [Experiment.succProbability, Game.succProbability, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_pure_decide_eq_apply_true']

/-- On any selector `A` whose evaluated law at `n` equals `PMF.pure (pk, m, cStar)`,
`ciphertextHitGame` succeeds with probability
`((ProbComp.eval (encrypt n pk m)) (some cStar)).toNNReal`. -/
theorem succProbability_ciphertextHitGame_of_eval_pure {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)]
    (encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n)))
    {A : ∀ n, ProbComp (PK n × Msg n × C n)} {n : ℕ}
    {pk : PK n} {m : Msg n} {cStar : C n}
    (hA : ProbComp.eval (A n) = PMF.pure (pk, m, cStar)) :
    Game.succProbability (ciphertextHitGame encrypt A n) =
      ((ProbComp.eval (encrypt n pk m)) (some cStar)).toNNReal := by
  unfold ciphertextHitGame
  rw [ProbComp.eval_bind, hA, PMF.pure_bind]
  dsimp only
  exact succProbability_hit_point (encrypt n) pk m cStar

/-- Every selector `A` has `ciphertextHitGame` success probability at most `ε` under
`CiphertextHitBound (encrypt n) ε`. -/
theorem succProbability_ciphertextHitGame_le {PK Msg C : ℕ → Type} [∀ n, DecidableEq (C n)]
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))} {n : ℕ} {ε : ℝ≥0}
    (hbound : CiphertextHitBound (encrypt n) ε) (A : ∀ n, ProbComp (PK n × Msg n × C n)) :
    Game.succProbability (ciphertextHitGame encrypt A n) ≤ ε := by
  refine Experiment.succProbability_bind_le_of_support (A n)
    (fun x => do let c ← encrypt n x.1 x.2.1; return decide (c = some x.2.2)) ?_
  rintro ⟨pk, m, cStar⟩ _
  exact (succProbability_hit_point (encrypt n) pk m cStar).le.trans (hbound pk m cStar)

/-- Concrete `Game.SuccWithin` bound for `ciphertextHitGame` over arbitrary `{Within}` from
`CiphertextHitBound`. -/
theorem ciphertextHit_succWithin_of_bound {PK Msg C : ℕ → Type} [∀ n, DecidableEq (C n)]
    {Resource : Type*} {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    (Within : ℕ → Resource → (∀ n, ProbComp (PK n × Msg n × C n)) → Prop)
    {ε : ℕ → ℝ≥0} (hbound : ∀ n, CiphertextHitBound (encrypt n) (ε n)) :
    Game.SuccWithin (ciphertextHitGame encrypt) Within (fun n _ => min 1 (ε n)) :=
  fun n _ A _ => le_min (Game.succProbability_le_one _) (succProbability_ciphertextHitGame_le
    (hbound n) A)

/-- Every pair selector `A` has `ciphertextCollisionGame` success probability at most `ε` under
`CiphertextHitBound (encrypt n) ε`, lifting `CiphertextHitBound.collision_le`. -/
theorem succProbability_ciphertextCollisionGame_le {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)] {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    {n : ℕ} {ε : ℝ≥0} (hbound : CiphertextHitBound (encrypt n) ε)
    (A : ∀ n, ProbComp ((PK n × Msg n) × (PK n × Msg n))) :
    Game.succProbability (ciphertextCollisionGame encrypt A n) ≤ ε := by
  refine Experiment.succProbability_bind_le_of_support (A n)
    (fun x => do
      let c₁ ← encrypt n x.1.1 x.1.2
      let c₂ ← encrypt n x.2.1 x.2.2
      return decide (c₁ = c₂ ∧ c₁.isSome)) ?_
  rintro ⟨⟨pk₁, m₁⟩, ⟨pk₂, m₂⟩⟩ _
  exact hbound.collision_le pk₁ pk₂ m₁ m₂

/-- Concrete `Game.SuccWithin` bound for `ciphertextCollisionGame` over arbitrary `{Within}` from
`CiphertextHitBound.collision_le`. -/
theorem ciphertextCollision_succWithin_of_bound {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)] {Resource : Type*}
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    (Within : ℕ → Resource → (∀ n, ProbComp ((PK n × Msg n) × (PK n × Msg n))) → Prop)
    {ε : ℕ → ℝ≥0} (hbound : ∀ n, CiphertextHitBound (encrypt n) (ε n)) :
    Game.SuccWithin (ciphertextCollisionGame encrypt) Within (fun n _ => min 1 (ε n)) :=
  fun n _ A _ => le_min (Game.succProbability_le_one _)
    (succProbability_ciphertextCollisionGame_le (hbound n) A)

/-! ### Concrete-to-asymptotic bridges for `StronglyUnpredictable` -/

/-- **Concrete-to-asymptotic bridge for `StronglyUnpredictable`:** if `ciphertextHitGame encrypt`
satisfies `Game.SuccWithin` against `Within` with error `ε`, and one resource schedule `r` gives
negligible error while `Within n (r n)` admits an execution whose evaluated output at parameter `n`
is the point mass `PMF.pure (pk, m, c)`, then `encrypt` is `StronglyUnpredictable`. -/
theorem stronglyUnpredictable_of_ciphertextHit_succWithin {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)] {Resource : Type*}
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    {Within : ℕ → Resource → (∀ n, ProbComp (PK n × Msg n × C n)) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hsucc : Game.SuccWithin (ciphertextHitGame encrypt) Within ε)
    (hsched : ∃ r : ℕ → Resource,
      Negligible (fun n => ε n (r n)) ∧
        ∀ n (pk : PK n) (m : Msg n) (c : C n),
          ∃ A, Within n (r n) A ∧ ProbComp.eval (A n) = PMF.pure (pk, m, c)) :
    StronglyUnpredictable encrypt := by
  rcases hsched with ⟨r, hneg, hwithin⟩
  refine StronglyUnpredictable.of_bound hneg fun n pk m c => ?_
  rcases hwithin n pk m c with ⟨A, hw, hA⟩
  have hs := hsucc n (r n) A hw
  rwa [succProbability_ciphertextHitGame_of_eval_pure encrypt hA] at hs

/-- Asymptotic `StronglyUnpredictable` implies `ciphertextCollisionGame` is indistinguishable from
`PMF.pure false` against arbitrary selector distributions. -/
theorem stronglyUnpredictable_indistinguishable_collision {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)] {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    (hsu : StronglyUnpredictable encrypt)
    (Admissible : (∀ n, ProbComp ((PK n × Msg n) × (PK n × Msg n))) → Prop) :
    Game.Indistinguishable (ciphertextCollisionGame encrypt) (fun _ _ => PMF.pure false)
      Admissible := by
  rcases hsu with ⟨ε, hneg, hbound⟩
  exact Game.Indistinguishable.of_negligible_succProbability fun A _ =>
    negligible_of_le hneg fun n => succProbability_ciphertextCollisionGame_le (hbound n) A

/-! ### Exact `= 1` point-mass attacks over arbitrary `{Within}` -/

/-- Target-hit attack deterministically submitting `(pk n, m n, c n)`. -/
@[expose] def deterministicHitAttack {PK Msg C : ℕ → Type}
    (pk : ∀ n, PK n) (m : ∀ n, Msg n) (c : ∀ n, C n) :
    ∀ n, ProbComp (PK n × Msg n × C n) :=
  fun n => pure (pk n, m n, c n)

/-- Collision attack deterministically submitting the identical pair `((pk n, m n), (pk n, m n))`.
-/
@[expose] def deterministicCollisionAttack {PK Msg : ℕ → Type}
    (pk : ∀ n, PK n) (m : ∀ n, Msg n) :
    ∀ n, ProbComp ((PK n × Msg n) × (PK n × Msg n)) :=
  fun n => pure ((pk n, m n), (pk n, m n))

/-- On any `(n, pk, m)` whose evaluated ciphertext distribution equals `PMF.pure (some (c n))`,
`deterministicHitAttack` hits `some (c n)` with exact probability `1`. -/
theorem succProbability_deterministicHitAttack {PK Msg C : ℕ → Type} [∀ n, DecidableEq (C n)]
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    (pk : ∀ n, PK n) (m : ∀ n, Msg n) (c : ∀ n, C n) {n : ℕ}
    (hdet : ProbComp.eval (encrypt n (pk n) (m n)) = PMF.pure (some (c n))) :
    Game.succProbability (ciphertextHitGame encrypt (deterministicHitAttack pk m c) n) = 1 := by
  have heq := succProbability_ciphertextHitGame_of_eval_pure encrypt
    (A := deterministicHitAttack pk m c) (n := n) (pk := pk n) (m := m n) (cStar := c n)
    (ProbComp.eval_pure _)
  rw [heq, hdet, PMF.pure_apply]
  simp

/-- On any `(n, pk, m)` whose evaluated ciphertext distribution equals `PMF.pure (some c₀)`,
`deterministicCollisionAttack` wins `ciphertextCollisionGame` with exact probability `1`. -/
theorem succProbability_deterministicCollisionAttack {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)] {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    (pk : ∀ n, PK n) (m : ∀ n, Msg n) {n : ℕ} {c₀ : C n}
    (hdet : ProbComp.eval (encrypt n (pk n) (m n)) = PMF.pure (some c₀)) :
    Game.succProbability (ciphertextCollisionGame encrypt (deterministicCollisionAttack pk m) n) =
      1 := by
  have hgame : ciphertextCollisionGame encrypt (deterministicCollisionAttack pk m) n =
      PMF.pure true := by
    unfold ciphertextCollisionGame deterministicCollisionAttack
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hdet]
    simp
  rw [hgame]
  simp [Game.succProbability]

/-- Exact `= 1` single-parameter hit refutation over arbitrary `{Within}` whenever
`ProbComp.eval (encrypt n (pk n) (m n))` is a point mass `PMF.pure (some (c n))`. -/
theorem not_ciphertextHit_succWithin_of_deterministic {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)] {Resource : Type*}
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    (pk : ∀ n, PK n) (m : ∀ n, Msg n) (c : ∀ n, C n)
    {Within : ℕ → Resource → (∀ n, ProbComp (PK n × Msg n × C n)) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hadm : ∃ n r,
      ProbComp.eval (encrypt n (pk n) (m n)) = PMF.pure (some (c n)) ∧
      Within n r (deterministicHitAttack pk m c) ∧ ε n r < 1) :
    ¬ Game.SuccWithin (ciphertextHitGame encrypt) Within ε := by
  intro h
  rcases hadm with ⟨n, r, hdet, hw, hlt⟩
  have hbound := h n r (deterministicHitAttack pk m c) hw
  rw [succProbability_deterministicHitAttack pk m c hdet] at hbound
  exact not_lt_of_ge hbound hlt

/-- Exact `= 1` single-parameter collision refutation over arbitrary `{Within}` whenever
`ProbComp.eval (encrypt n (pk n) (m n))` is a point mass `PMF.pure (some c₀)`. -/
theorem not_ciphertextCollision_succWithin_of_deterministic {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)] {Resource : Type*}
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    (pk : ∀ n, PK n) (m : ∀ n, Msg n)
    {Within : ℕ → Resource → (∀ n, ProbComp ((PK n × Msg n) × (PK n × Msg n))) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hadm : ∃ n r c₀,
      ProbComp.eval (encrypt n (pk n) (m n)) = PMF.pure (some c₀) ∧
      Within n r (deterministicCollisionAttack pk m) ∧ ε n r < 1) :
    ¬ Game.SuccWithin (ciphertextCollisionGame encrypt) Within ε := by
  intro h
  rcases hadm with ⟨n, r, c₀, hdet, hw, hlt⟩
  have hbound := h n r (deterministicCollisionAttack pk m) hw
  rw [succProbability_deterministicCollisionAttack pk m hdet] at hbound
  exact not_lt_of_ge hbound hlt

/-- Any scheme whose non-error ciphertext hit probability reaches a nonzero constant `δ : ℝ≥0`
at arbitrarily large parameters fails asymptotic `StronglyUnpredictable`. -/
theorem not_stronglyUnpredictable_of_frequently_ge {PK Msg C : ℕ → Type}
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    {δ : ℝ≥0} (hδ : δ ≠ 0)
    (hfreq : ∃ᶠ n in Filter.atTop,
      ∃ (pk : PK n) (m : Msg n) (c : C n),
        δ ≤ ((ProbComp.eval (encrypt n pk m)) (some c)).toNNReal) :
    ¬ StronglyUnpredictable encrypt := by
  rintro ⟨ε, hneg, hbound⟩
  exact not_negligible_of_frequently_ge hδ
    (hfreq.mono fun n ⟨pk, m, c, hle⟩ => hle.trans (hbound n pk m c)) hneg

/-- Any scheme whose evaluated ciphertext distribution equals a non-error point mass
`PMF.pure (some c)` at arbitrarily large parameters fails asymptotic `StronglyUnpredictable`. -/
theorem not_stronglyUnpredictable_of_frequently_pointMass {PK Msg C : ℕ → Type}
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    (hfreq : ∃ᶠ n in Filter.atTop,
      ∃ (pk : PK n) (m : Msg n) (c : C n),
        ProbComp.eval (encrypt n pk m) = PMF.pure (some c)) :
    ¬ StronglyUnpredictable encrypt :=
  not_stronglyUnpredictable_of_frequently_ge one_ne_zero
    (hfreq.mono fun _ ⟨pk, m, c, heval⟩ => ⟨pk, m, c, by simp [heval, PMF.pure_apply]⟩)

end Cslib.Crypto.Encryption
