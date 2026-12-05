/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Computational.CollisionResistant.Birthday
public import CslibFrontier.Crypto.Computational.CollisionResistant.BruteForce
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Query-bounded collision impossibility bounds via Birthday and Brute-Force search

This module connects the oracle collision-search algorithms of
`CslibFrontier.Crypto.Computational.CollisionResistant.Birthday` and `.BruteForce` to
`Game.SuccWithin` over oracle-query budgets `(A n).IsQueryBounded q` (counting evaluations of the
target oracle, without runtime bounds):

* `oracleCollisionGame`: boolean success `Game` returning `true` iff an oracle collision finder
  run against deterministic oracle `O` outputs a valid collision in `collisionOutputs f`.
* **Concrete birthday impossibility** (`not_succWithin_oracleCollision_of_birthday`,
  `not_succWithin_oracleCollision_of_birthday_book`): for any `c`-query oracle implementation of
  `f n₀` whose outputs lie in `D : Finset (T n₀)`, `s * c ≤ q₀` queries refute `Game.SuccWithin`
  at any threshold strictly below `1 - Real.exp (-(s * (s - 1) / (2 * D.card))) - C(s, 2) / |M|`
  (and below `1 / 2` under Boneh–Shoup's `100 * D.card ≤ |M|` and `s = ⌈2 √D.card⌉₊ + 1`).
* **Concrete brute-force impossibility** (`not_succWithin_oracleCollision_of_bruteForce`,
  `not_succWithin_oracleCollision_of_bruteForceHash`): evaluating `s > D.card` distinct inputs
  (or `2 ^ ℓ + 1` `(ℓ + 1)`-bit words for `ℓ`-bit digests) refutes `Game.SuccWithin` at every
  threshold `ε n₀ q₀ < 1`.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability
open scoped ENNReal NNReal

section OracleCollision

/-- Boolean `Game` running a single oracle collision finder `a` against deterministic oracle `O`
and accepting when the output is a colliding pair `(some (m, m', d))` of `f`. -/
@[expose] noncomputable def oracleCollisionGame {Query M T : Type} {spec : Query → Type}
    [DecidableEq M] [DecidableEq T] (O : (q : Query) → spec q) (f : M → T)
    (a : ProbOracleComp spec (Option (M × M × T))) : Game :=
  (ProbComp.eval (a.run fun q => pure (O q))).map fun o =>
    match o with
    | some (m, m', d) => decide (m ≠ m' ∧ f m = d ∧ f m' = d)
    | none => false

private theorem set_collisionPred_eq_collisionOutputs {M T : Type} [DecidableEq M] [DecidableEq T]
    (f : M → T) :
    {o : Option (M × M × T) |
      (match o with
        | some (m, m', d) => decide (m ≠ m' ∧ f m = d ∧ f m' = d)
        | none => false) = true} = collisionOutputs f := by
  ext o
  cases o with
  | none => simp [collisionOutputs]
  | some x =>
    rcases x with ⟨m, m', d⟩
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq, collisionOutputs]
    constructor
    · rintro ⟨hne, rfl, hf'⟩
      exact ⟨m, m', hne, hf', rfl⟩
    · rintro ⟨m₀, m₁, hne, hf', h⟩
      rcases Option.some.inj h with h
      rcases Prod.mk.inj h with ⟨rfl, h'⟩
      rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      exact ⟨hne, rfl, hf'⟩

private theorem succProbability_oracleCollisionGame_eq_toReal {Query M T : Type}
    {spec : Query → Type} [DecidableEq M] [DecidableEq T] (O : (q : Query) → spec q) (f : M → T)
    (a : ProbOracleComp spec (Option (M × M × T))) :
    (Game.succProbability (oracleCollisionGame O f a) : ℝ) =
      ((ProbComp.eval (a.run fun q => pure (O q))).toOuterMeasure
        (collisionOutputs f)).toReal := by
  have hmap : (oracleCollisionGame O f a) true =
      (ProbComp.eval (a.run fun q => pure (O q))).toOuterMeasure (collisionOutputs f) := by
    rw [oracleCollisionGame, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    simp only [Set.preimage, Set.mem_singleton_iff]
    rw [set_collisionPred_eq_collisionOutputs]
  rw [Game.succProbability]
  conv_rhs => rw [← hmap, ← ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)]
  simp

/-- **Concrete birthday collision impossibility:** when each digest oracle call makes at most `c`
queries (`f n₀ m ∈ D`), `s` uniform samples (`s * c ≤ q₀`) refute `Game.SuccWithin` over
`IsQueryBounded` whenever `ε n₀ q₀` lies strictly below the Lemma 8.2 lower bound. -/
theorem not_succWithin_oracleCollision_of_birthday {Query M T : ℕ → Type}
    {spec : ∀ n, Query n → Type}
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (T n)]
    [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)]
    (O : ∀ n q, spec n q) (f : ∀ n, M n → T n)
    (digest : ∀ n, M n → ProbOracleComp (spec n) (T n))
    (ε : ℕ → ℕ → ℝ≥0) {n₀ q₀ s c : ℕ}
    (hc : ∀ m, ProbOracleComp.IsQueryBounded (digest n₀ m) c)
    (hdigest : ∀ m, (digest n₀ m).run (fun q => pure (O n₀ q)) = pure (f n₀ m))
    (D : Finset (T n₀)) (hf : ∀ m, f n₀ m ∈ D) (hq : s * c ≤ q₀)
    (hε : (ε n₀ q₀ : ℝ) <
      1 - Real.exp (-(s * (s - 1) / (2 * D.card))) - s.choose 2 * (Fintype.card (M n₀) : ℝ)⁻¹) :
    ¬ Game.SuccWithin
      (fun (A : ∀ n, ProbOracleComp (spec n) (Option (M n × M n × T n))) n =>
        oracleCollisionGame (O n) (f n) (A n))
      (fun n q A => (A n).IsQueryBounded q) ε := by
  classical
  intro hsucc
  let A : ∀ n, ProbOracleComp (spec n) (Option (M n × M n × T n)) := fun n =>
    if hn : n = n₀ then hn ▸ birthdayFinder (digest n₀) (ProbComp.uniform (M n₀)) s else pure none
  have hQ : (A n₀).IsQueryBounded q₀ := by
    simpa [A] using
      (isQueryBounded_birthdayFinder hc (ProbComp.uniform (M n₀)) s).mono hq
  have hprob : 1 - Real.exp (-(s * (s - 1) / (2 * D.card))) -
      s.choose 2 * (Fintype.card (M n₀) : ℝ)⁻¹ ≤
      (Game.succProbability (oracleCollisionGame (O n₀) (f n₀) (A n₀)) : ℝ) := by
    rw [succProbability_oracleCollisionGame_eq_toReal]
    simpa [A] using birthdayFinder_success (O n₀) (f n₀) hdigest D hf s
  exact not_le_of_gt hε (hprob.trans (NNReal.coe_le_coe.mpr (hsucc n₀ q₀ A hQ)))

/-- **Boneh–Shoup Lemma 8.2 concrete impossibility (`1 / 2` threshold):** when
`100 * D.card ≤ Fintype.card (M n₀)` and `(⌈2 * Real.sqrt D.card⌉₊ + 1) * c ≤ q₀`, `birthdayFinder`
refutes `Game.SuccWithin` over `IsQueryBounded` at every `ε n₀ q₀ < 1 / 2`. -/
theorem not_succWithin_oracleCollision_of_birthday_book {Query M T : ℕ → Type}
    {spec : ∀ n, Query n → Type}
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (T n)]
    [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)]
    (O : ∀ n q, spec n q) (f : ∀ n, M n → T n)
    (digest : ∀ n, M n → ProbOracleComp (spec n) (T n))
    (ε : ℕ → ℕ → ℝ≥0) {n₀ q₀ c : ℕ}
    (hc : ∀ m, ProbOracleComp.IsQueryBounded (digest n₀ m) c)
    (hdigest : ∀ m, (digest n₀ m).run (fun q => pure (O n₀ q)) = pure (f n₀ m))
    (D : Finset (T n₀)) (hf : ∀ m, f n₀ m ∈ D)
    (hM : 100 * D.card ≤ Fintype.card (M n₀))
    (hq : (⌈2 * Real.sqrt (D.card : ℝ)⌉₊ + 1) * c ≤ q₀)
    (hε : ε n₀ q₀ < 1 / 2) :
    ¬ Game.SuccWithin
      (fun (A : ∀ n, ProbOracleComp (spec n) (Option (M n × M n × T n))) n =>
        oracleCollisionGame (O n) (f n) (A n))
      (fun n q A => (A n).IsQueryBounded q) ε := by
  classical
  intro hsucc
  let A : ∀ n, ProbOracleComp (spec n) (Option (M n × M n × T n)) := fun n =>
    if hn : n = n₀ then
      hn ▸ birthdayFinder (digest n₀) (ProbComp.uniform (M n₀))
        (⌈2 * Real.sqrt (D.card : ℝ)⌉₊ + 1)
    else pure none
  have hQ : (A n₀).IsQueryBounded q₀ := by
    simpa [A] using
      (isQueryBounded_birthdayFinder hc (ProbComp.uniform (M n₀))
        (⌈2 * Real.sqrt (D.card : ℝ)⌉₊ + 1)).mono hq
  have hprob : (1 / 2 : ℝ) ≤
      (Game.succProbability (oracleCollisionGame (O n₀) (f n₀) (A n₀)) : ℝ) := by
    rw [succProbability_oracleCollisionGame_eq_toReal]
    simpa [A] using birthdayFinder_success_book (O n₀) (f n₀) hdigest D hf hM
  have hle : (1 / 2 : ℝ) ≤ (ε n₀ q₀ : ℝ) := hprob.trans (NNReal.coe_le_coe.mpr (hsucc n₀ q₀ A hQ))
  exact not_le_of_gt (by exact_mod_cast hε : (ε n₀ q₀ : ℝ) < 1 / 2) hle

/-- **Pigeonhole brute-force impossibility:** querying `s > D.card` distinct messages with digests
in `D` (`s * c ≤ q₀`) succeeds with probability `1`, refuting `Game.SuccWithin` at every
`ε n₀ q₀ < 1`. -/
theorem not_succWithin_oracleCollision_of_bruteForce {Query M T : ℕ → Type}
    {spec : ∀ n, Query n → Type}
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (T n)]
    (O : ∀ n q, spec n q) (f : ∀ n, M n → T n)
    (digest : ∀ n, M n → ProbOracleComp (spec n) (T n))
    (ε : ℕ → ℕ → ℝ≥0) {n₀ q₀ s c : ℕ} {ms : Fin s → M n₀} (hms : Function.Injective ms)
    (hc : ∀ i, ProbOracleComp.IsQueryBounded (digest n₀ (ms i)) c)
    (hdigest : ∀ i, (digest n₀ (ms i)).run (fun q => pure (O n₀ q)) = pure (f n₀ (ms i)))
    (D : Finset (T n₀)) (hf : ∀ i, f n₀ (ms i) ∈ D) (hlt : D.card < s) (hq : s * c ≤ q₀)
    (hε : ε n₀ q₀ < 1) :
    ¬ Game.SuccWithin
      (fun (A : ∀ n, ProbOracleComp (spec n) (Option (M n × M n × T n))) n =>
        oracleCollisionGame (O n) (f n) (A n))
      (fun n q A => (A n).IsQueryBounded q) ε := by
  classical
  intro hsucc
  let A : ∀ n, ProbOracleComp (spec n) (Option (M n × M n × T n)) := fun n =>
    if hn : n = n₀ then hn ▸ bruteForceFinder (digest n₀) ms else pure none
  have hQ : (A n₀).IsQueryBounded q₀ := by
    simpa [A] using (isQueryBounded_bruteForceFinder hc).mono hq
  have h1 : (Game.succProbability (oracleCollisionGame (O n₀) (f n₀) (A n₀)) : ℝ) = 1 := by
    rw [succProbability_oracleCollisionGame_eq_toReal]
    have hsuc :
        ((bruteForceFinder (digest n₀) ms).run fun q => pure (O n₀ q)).eval.toOuterMeasure
          (collisionOutputs (f n₀)) = 1 :=
      bruteForceFinder_success (O n₀) (f n₀) hms hdigest D hf hlt
    simp [A, hsuc]
  have h1nn : Game.succProbability (oracleCollisionGame (O n₀) (f n₀) (A n₀)) = 1 := by
    exact_mod_cast h1
  exact not_le_of_gt hε (h1nn ▸ hsucc n₀ q₀ A hQ)

/-- **Compressing-hash brute-force impossibility:** for every `(ℓ + 1) → ℓ`-bit compressing function
`H n₀`, `bruteForceHashFinder ℓ` makes at most `2 ^ ℓ + 1` hash oracle queries (`2 ^ ℓ + 1 ≤ q₀`)
and wins with probability `1`, refuting `Game.SuccWithin` at every `ε n₀ q₀ < 1`. -/
theorem not_succWithin_oracleCollision_of_bruteForceHash (H : ℕ → List Bool → List Bool)
    (ε : ℕ → ℕ → ℝ≥0) {n₀ q₀ ℓ : ℕ}
    (hlen : ∀ m : List Bool, m.length = ℓ + 1 → (H n₀ m).length = ℓ)
    (hq : 2 ^ ℓ + 1 ≤ q₀) (hε : ε n₀ q₀ < 1) :
    ¬ Game.SuccWithin
      (fun (A : ∀ _ : ℕ,
          ProbOracleComp (fun _ : List Bool => List Bool)
            (Option (List Bool × List Bool × List Bool))) n =>
        oracleCollisionGame (H n) (H n) (A n))
      (fun n q A => (A n).IsQueryBounded q) ε := by
  classical
  intro hsucc
  let A : ∀ _ : ℕ, ProbOracleComp (fun _ : List Bool => List Bool)
      (Option (List Bool × List Bool × List Bool)) := fun n =>
    if n = n₀ then bruteForceHashFinder ℓ else pure none
  have hQ : (A n₀).IsQueryBounded q₀ := by
    simpa [A] using (isQueryBounded_bruteForceHashFinder ℓ).mono hq
  have h1 : (Game.succProbability (oracleCollisionGame (H n₀) (H n₀) (A n₀)) : ℝ) = 1 := by
    rw [succProbability_oracleCollisionGame_eq_toReal]
    have hsuc :
        ((bruteForceHashFinder ℓ).run fun q => pure (H n₀ q)).eval.toOuterMeasure
          (collisionOutputs (H n₀)) = 1 :=
      bruteForceHashFinder_success ℓ (H n₀) hlen
    simp [A, hsuc]
  have h1nn : Game.succProbability (oracleCollisionGame (H n₀) (H n₀) (A n₀)) = 1 := by
    exact_mod_cast h1
  exact not_le_of_gt hε (h1nn ▸ hsucc n₀ q₀ A hQ)

end OracleCollision

end Cslib.Crypto
