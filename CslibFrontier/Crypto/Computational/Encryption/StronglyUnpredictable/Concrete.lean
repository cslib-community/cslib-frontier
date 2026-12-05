/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.StronglyUnpredictable
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic

/-!
# Concrete ciphertext-hit and collision bounds for strongly unpredictable encryption

Packages `CiphertextHitBound`, `CiphertextHitBound.collision_le`, and `StronglyUnpredictable` from
`CslibFrontier.Crypto.Computational.Encryption.StronglyUnpredictable` into `Game.SuccWithin` and
`Game.IndistinguishableWithin`, establishes concrete-to-asymptotic bridges, and exhibits exact `= 1`
target-hit and collision attacks on deterministic / constant-ciphertext encryption over arbitrary
`{Within}` resource predicates:

* **Concrete hit and collision experiments:** `ciphertextHitGame` evaluates whether a fresh
  encryption hits an adversary-chosen non-error target `(pk, m, cStar)`; `ciphertextCollisionGame`
  evaluates whether two fresh encryptions under adversary-chosen `(pk₁, m₁)` and `(pk₂, m₂)`
  collide on a non-error ciphertext.
* **Concrete bounds:** `ciphertextHit_succWithin_of_bound` and
  `ciphertextCollision_succWithin_of_bound` lift `CiphertextHitBound` and
  `CiphertextHitBound.collision_le` to `Game.SuccWithin` (and `Game.IndistinguishableWithin`
  against `PMF.pure false`) over arbitrary `{Within}`.
* **Concrete-to-asymptotic bridges:** `stronglyUnpredictable_of_ciphertextHit_succWithin` derives
  `StronglyUnpredictable` from any `Game.SuccWithin` bound whose resource schedule uniformly covers
  point selectors, and `negligible_ciphertextCollision_of_succWithin` yields negligible collision
  probability via `Game.SuccWithin.indistinguishable_pure_false`.
* **Exact `= 1` deterministic / constant-ciphertext breaks:** `deterministicHitAttack` and
  `deterministicCollisionAttack` achieve `Game.succProbability = 1`, refuting `Game.SuccWithin`
  over arbitrary `{Within}` and `StronglyUnpredictable` whenever any ciphertext is deterministic.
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

/-- On a deterministic selector `fun n => pure (pk n, m n, cStar n)`, `ciphertextHitGame` succeeds
with probability `((ProbComp.eval (encrypt n (pk n) (m n))) (some (cStar n))).toNNReal`. -/
theorem succProbability_ciphertextHitGame_pure {PK Msg C : ℕ → Type} [∀ n, DecidableEq (C n)]
    (encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n)))
    (pk : ∀ n, PK n) (m : ∀ n, Msg n) (cStar : ∀ n, C n) (n : ℕ) :
    Game.succProbability
        (ciphertextHitGame encrypt (fun k => pure (pk k, m k, cStar k)) n) =
      ((ProbComp.eval (encrypt n (pk n) (m n))) (some (cStar n))).toNNReal := by
  unfold ciphertextHitGame Game.succProbability
  rw [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_bind, PMF.bind_apply]
  have hterm : ∀ c : Option (C n),
      (ProbComp.eval (encrypt n (pk n) (m n))) c *
        (ProbComp.eval (pure (decide (c = some (cStar n))))) true =
        if c = some (cStar n) then (ProbComp.eval (encrypt n (pk n) (m n))) (some (cStar n))
        else 0 := by
    intro c
    by_cases hc : c = some (cStar n)
    · subst hc; simp [ProbComp.eval_pure, PMF.pure_apply]
    · simp [hc, ProbComp.eval_pure, PMF.pure_apply]
  simp_rw [hterm, tsum_ite_eq]

/-- Helper averaging a pointwise `ENNReal` probability bound over an arbitrary distribution `μ`. -/
private theorem bind_apply_true_le_of_pointwise {α : Type*} (μ : PMF α)
    (k : α → ProbComp Bool) {ε : ℝ≥0}
    (hle : ∀ a, ((ProbComp.eval (k a)) true).toNNReal ≤ ε) :
    ((μ.bind fun a => ProbComp.eval (k a)) true).toNNReal ≤ ε := by
  have hbound : (μ.bind fun a => ProbComp.eval (k a)) true ≤ (ε : ℝ≥0∞) := by
    rw [PMF.bind_apply]
    have hpoint : ∀ a, μ a * (ProbComp.eval (k a)) true ≤ μ a * (ε : ℝ≥0∞) := fun a => by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (ProbComp.eval (k a)) true
          = (((ProbComp.eval (k a)) true).toNNReal : ℝ≥0∞) :=
            (ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)).symm
        _ ≤ (ε : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (hle a)
    calc ∑' a, μ a * (ProbComp.eval (k a)) true
        ≤ ∑' a, μ a * (ε : ℝ≥0∞) := tsum_le_tsum hpoint
      _ = (∑' a, μ a) * (ε : ℝ≥0∞) := ENNReal.tsum_mul_right
      _ = (ε : ℝ≥0∞) := by rw [μ.tsum_coe, one_mul]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hbound).trans_eq (ENNReal.toNNReal_coe ε)

private theorem succProbability_hit_point {PK Msg C : Type} [DecidableEq C]
    (encrypt : PK → Msg → ProbComp (Option C)) (pk : PK) (m : Msg) (cStar : C) :
    ((ProbComp.eval do
      let c ← encrypt pk m
      return decide (c = some cStar)) true).toNNReal =
      ((ProbComp.eval (encrypt pk m)) (some cStar)).toNNReal := by
  rw [ProbComp.eval_bind, PMF.bind_apply]
  have hterm : ∀ c : Option C,
      (ProbComp.eval (encrypt pk m)) c * (ProbComp.eval (pure (decide (c = some cStar)))) true =
        if c = some cStar then (ProbComp.eval (encrypt pk m)) (some cStar) else 0 := by
    intro c
    by_cases hc : c = some cStar
    · subst hc; simp [ProbComp.eval_pure, PMF.pure_apply]
    · simp [hc, ProbComp.eval_pure, PMF.pure_apply]
  simp_rw [hterm, tsum_ite_eq]

/-- Every selector `A` has `ciphertextHitGame` success probability at most `ε` under
`CiphertextHitBound (encrypt n) ε`. -/
theorem succProbability_ciphertextHitGame_le {PK Msg C : ℕ → Type} [∀ n, DecidableEq (C n)]
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))} {n : ℕ} {ε : ℝ≥0}
    (hbound : CiphertextHitBound (encrypt n) ε) (A : ∀ n, ProbComp (PK n × Msg n × C n)) :
    Game.succProbability (ciphertextHitGame encrypt A n) ≤ ε := by
  unfold ciphertextHitGame Game.succProbability
  rw [ProbComp.eval_bind]
  refine bind_apply_true_le_of_pointwise (ProbComp.eval (A n))
    (fun (pk, m, cStar) => do let c ← encrypt n pk m; return decide (c = some cStar))
    fun (pk, m, cStar) => ?_
  rw [succProbability_hit_point (encrypt n) pk m cStar]
  exact hbound pk m cStar

/-- Concrete `Game.SuccWithin` bound for `ciphertextHitGame` over arbitrary `{Within}` from
`CiphertextHitBound`. -/
theorem ciphertextHit_succWithin_of_bound {PK Msg C : ℕ → Type} [∀ n, DecidableEq (C n)]
    {Resource : Type*} {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    (Within : ℕ → Resource → (∀ n, ProbComp (PK n × Msg n × C n)) → Prop)
    {ε : ℕ → ℝ≥0} (hbound : ∀ n, CiphertextHitBound (encrypt n) (ε n)) :
    Game.SuccWithin (ciphertextHitGame encrypt) Within (fun n _ => min 1 (ε n)) :=
  fun n _ A _ => le_min (Game.succProbability_le_one _) (succProbability_ciphertextHitGame_le
    (hbound n) A)

/-- Concrete `Game.IndistinguishableWithin` equivalence against `PMF.pure false` for
`ciphertextHitGame`. -/
theorem ciphertextHit_indistinguishableWithin_of_bound {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)] {Resource : Type*}
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    (Within : ℕ → Resource → (∀ n, ProbComp (PK n × Msg n × C n)) → Prop)
    {ε : ℕ → ℝ≥0} (hbound : ∀ n, CiphertextHitBound (encrypt n) (ε n)) :
    Game.IndistinguishableWithin (ciphertextHitGame encrypt) (fun _ _ => PMF.pure false)
      Within (fun n _ => min 1 (ε n)) :=
  (Game.indistinguishableWithin_pure_false_iff _ _ _).mpr
    (ciphertextHit_succWithin_of_bound Within hbound)

/-- Every pair selector `A` has `ciphertextCollisionGame` success probability at most `ε` under
`CiphertextHitBound (encrypt n) ε`, lifting `CiphertextHitBound.collision_le`. -/
theorem succProbability_ciphertextCollisionGame_le {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)] {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    {n : ℕ} {ε : ℝ≥0} (hbound : CiphertextHitBound (encrypt n) ε)
    (A : ∀ n, ProbComp ((PK n × Msg n) × (PK n × Msg n))) :
    Game.succProbability (ciphertextCollisionGame encrypt A n) ≤ ε := by
  unfold ciphertextCollisionGame Game.succProbability
  rw [ProbComp.eval_bind]
  refine bind_apply_true_le_of_pointwise (ProbComp.eval (A n))
    (fun ((pk₁, m₁), (pk₂, m₂)) => do
      let c₁ ← encrypt n pk₁ m₁
      let c₂ ← encrypt n pk₂ m₂
      return decide (c₁ = c₂ ∧ c₁.isSome)) fun ((pk₁, m₁), (pk₂, m₂)) => ?_
  simpa using hbound.collision_le pk₁ pk₂ m₁ m₂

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

/-- Concrete `Game.IndistinguishableWithin` equivalence against `PMF.pure false` for
`ciphertextCollisionGame`. -/
theorem ciphertextCollision_indistinguishableWithin_of_bound {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)] {Resource : Type*}
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    (Within : ℕ → Resource → (∀ n, ProbComp ((PK n × Msg n) × (PK n × Msg n))) → Prop)
    {ε : ℕ → ℝ≥0} (hbound : ∀ n, CiphertextHitBound (encrypt n) (ε n)) :
    Game.IndistinguishableWithin (ciphertextCollisionGame encrypt) (fun _ _ => PMF.pure false)
      Within (fun n _ => min 1 (ε n)) :=
  (Game.indistinguishableWithin_pure_false_iff _ _ _).mpr
    (ciphertextCollision_succWithin_of_bound Within hbound)

/-! ### Concrete-to-asymptotic bridges for `StronglyUnpredictable` -/

/-- **Concrete-to-asymptotic bridge for `StronglyUnpredictable`:** if `ciphertextHitGame encrypt`
satisfies `Game.SuccWithin` against `Within` with error `ε`, and one resource schedule `r` gives
negligible error while `Within n (r n)` admits an execution realizing every `(pk, m, c)` point at
parameter `n`, then `encrypt` is `StronglyUnpredictable`. -/
theorem stronglyUnpredictable_of_ciphertextHit_succWithin {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)] {Resource : Type*}
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    {Within : ℕ → Resource → (∀ n, ProbComp (PK n × Msg n × C n)) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hsucc : Game.SuccWithin (ciphertextHitGame encrypt) Within ε)
    (hsched : ∃ r : ℕ → Resource,
      Negligible (fun n => ε n (r n)) ∧
        ∀ n (pk : PK n) (m : Msg n) (c : C n),
          ∃ A, Within n (r n) A ∧ A n = pure (pk, m, c)) :
    StronglyUnpredictable encrypt := by
  rcases hsched with ⟨r, hneg, hwithin⟩
  refine StronglyUnpredictable.of_bound hneg fun n pk m c => ?_
  rcases hwithin n pk m c with ⟨A, hw, hA⟩
  have hs := hsucc n (r n) A hw
  have hhit :
      Game.succProbability (ciphertextHitGame encrypt A n) =
        ((ProbComp.eval (encrypt n pk m)) (some c)).toNNReal := by
    unfold ciphertextHitGame Game.succProbability
    rw [ProbComp.eval_bind, hA, ProbComp.eval_pure, PMF.pure_bind]
    exact succProbability_hit_point (encrypt n) pk m c
  rwa [hhit] at hs

/-- Concrete-to-asymptotic collision negligibility via
`Game.SuccWithin.indistinguishable_pure_false`. -/
theorem negligible_ciphertextCollision_of_succWithin {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)] {Resource : Type*}
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    {Within : ℕ → Resource → (∀ n, ProbComp ((PK n × Msg n) × (PK n × Msg n))) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (PolyResource : (ℕ → Resource) → Prop)
    (hsucc : Game.SuccWithin (ciphertextCollisionGame encrypt) Within ε)
    {Admissible : (∀ n, ProbComp ((PK n × Msg n) × (PK n × Msg n))) → Prop}
    (hsched : ∀ A, Admissible A →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) A)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    Game.Indistinguishable (ciphertextCollisionGame encrypt) (fun _ _ => PMF.pure false)
      Admissible :=
  hsucc.indistinguishable_pure_false PolyResource hsched hneg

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

/-! ### Exact `= 1` target-hit and collision attacks over arbitrary `{Within}` -/

/-- Target-hit attack submitting `(pk n, m n, c n)` deterministically. -/
def deterministicHitAttack {PK Msg C : ℕ → Type}
    (pk : ∀ n, PK n) (m : ∀ n, Msg n) (c : ∀ n, C n) :
    ∀ n, ProbComp (PK n × Msg n × C n) :=
  fun n => pure (pk n, m n, c n)

/-- Collision attack submitting the identical pair `((pk n, m n), (pk n, m n))`. -/
def deterministicCollisionAttack {PK Msg : ℕ → Type}
    (pk : ∀ n, PK n) (m : ∀ n, Msg n) :
    ∀ n, ProbComp ((PK n × Msg n) × (PK n × Msg n)) :=
  fun n => pure ((pk n, m n), (pk n, m n))

/-- On any `(n, pk, m)` where `encrypt n (pk n) (m n) = pure (some c₀)`, `deterministicHitAttack`
hits `some c₀` with exact probability `1`. -/
theorem succProbability_deterministicHitAttack {PK Msg C : ℕ → Type} [∀ n, DecidableEq (C n)]
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    (pk : ∀ n, PK n) (m : ∀ n, Msg n) (c : ∀ n, C n) {n : ℕ}
    (hdet : encrypt n (pk n) (m n) = pure (some (c n))) :
    Game.succProbability (ciphertextHitGame encrypt (deterministicHitAttack pk m c) n) = 1 := by
  have heq := succProbability_ciphertextHitGame_pure encrypt pk m c n
  unfold deterministicHitAttack
  rw [heq, hdet, ProbComp.eval_pure, PMF.pure_apply]
  simp

/-- On any `(n, pk, m)` where `encrypt n (pk n) (m n) = pure (some c₀)`,
`deterministicCollisionAttack` wins `ciphertextCollisionGame` with exact probability `1`. -/
theorem succProbability_deterministicCollisionAttack {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)] {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    (pk : ∀ n, PK n) (m : ∀ n, Msg n) {n : ℕ} {c₀ : C n}
    (hdet : encrypt n (pk n) (m n) = pure (some c₀)) :
    Game.succProbability (ciphertextCollisionGame encrypt (deterministicCollisionAttack pk m) n) =
      1 := by
  have hgame : ciphertextCollisionGame encrypt (deterministicCollisionAttack pk m) n =
      PMF.pure true := by
    unfold ciphertextCollisionGame deterministicCollisionAttack
    simp [hdet, ProbComp.eval_pure]
  rw [hgame]
  simp [Game.succProbability]

/-- Exact `= 1` hit refutation over arbitrary `{Within}` for deterministic/constant-ciphertext
encryption. -/
theorem not_ciphertextHit_succWithin_of_deterministic {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)] {Resource : Type*}
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    (pk : ∀ n, PK n) (m : ∀ n, Msg n) (c : ∀ n, C n)
    {Within : ℕ → Resource → (∀ n, ProbComp (PK n × Msg n × C n)) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hadm : ∃ n r,
      encrypt n (pk n) (m n) = pure (some (c n)) ∧
      Within n r (deterministicHitAttack pk m c) ∧ ε n r < 1) :
    ¬ Game.SuccWithin (ciphertextHitGame encrypt) Within ε := by
  intro h
  rcases hadm with ⟨n, r, hdet, hw, hlt⟩
  have hbound := h n r (deterministicHitAttack pk m c) hw
  rw [succProbability_deterministicHitAttack pk m c hdet] at hbound
  exact not_lt_of_ge hbound hlt

/-- Exact `= 1` collision refutation over arbitrary `{Within}` for deterministic/constant-ciphertext
encryption. -/
theorem not_ciphertextCollision_succWithin_of_deterministic {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)] {Resource : Type*}
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    (pk : ∀ n, PK n) (m : ∀ n, Msg n)
    {Within : ℕ → Resource → (∀ n, ProbComp ((PK n × Msg n) × (PK n × Msg n))) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hadm : ∃ n r c₀,
      encrypt n (pk n) (m n) = pure (some c₀) ∧
      Within n r (deterministicCollisionAttack pk m) ∧ ε n r < 1) :
    ¬ Game.SuccWithin (ciphertextCollisionGame encrypt) Within ε := by
  intro h
  rcases hadm with ⟨n, r, c₀, hdet, hw, hlt⟩
  have hbound := h n r (deterministicCollisionAttack pk m) hw
  rw [succProbability_deterministicCollisionAttack pk m hdet] at hbound
  exact not_lt_of_ge hbound hlt

/-- Any scheme that is deterministic on a sequence `(pk n, m n)` with output `some (c n)` fails
asymptotic `StronglyUnpredictable`. -/
theorem not_stronglyUnpredictable_of_deterministic {PK Msg C : ℕ → Type}
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    (pk : ∀ n, PK n) (m : ∀ n, Msg n) (c : ∀ n, C n)
    (hdet : ∀ n, encrypt n (pk n) (m n) = pure (some (c n))) :
    ¬ StronglyUnpredictable encrypt := by
  rintro ⟨ε, hneg, hbound⟩
  have hconst : ∀ n, (1 : ℝ≥0) ≤ ε n := fun n => by
    have h := hbound n (pk n) (m n) (c n)
    simpa [hdet n, ProbComp.eval_pure, PMF.pure_apply] using h
  exact not_negligible_const one_ne_zero (negligible_of_le hneg hconst)

end Cslib.Crypto.Encryption
