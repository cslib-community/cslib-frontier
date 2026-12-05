/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Computational.CollisionResistant.Concrete

/-!
# Tests for concrete collision-resistance bounds and separations

Exercises `CslibFrontier/Crypto/Computational/CollisionResistant/Concrete.lean`:
* Concrete `Game.SuccWithin` transfers (`succWithin_collisionGame_mono`,
  `succWithin_collisionGame_of_extract`, `succWithin_collisionGameFor_of_map`) and concrete-to-
  asymptotic recovery (`CollisionResistantOn.of_succWithin`,
  `CollisionResistantForOn.of_succWithin`).
* Keyed word-level brute-force (`2 ^ ℓ + 1` zero-padded messages) and Boneh–Shoup §8.3 birthday
  (`⌈2 √(2 ^ ℓ)⌉ + 1` samples on `(100 * 2 ^ ℓ ≤ 2 ^ msgLen)`-bit messages) concrete impossibility
  witnesses and quantitative lower bounds.
* `Game.WithinQueries` oracle-model brute-force (`17 = 2 ^ 4 + 1` queries, `succProbability = 1`)
  and birthday (`9 = ⌈2 √16⌉ + 1` queries, `succProbability ≥ 1 / 2`) separations.
* Explicit PPT structural collision attack (`constPairCollisionFinder`) on `validCompressionInput`
  at `n = 8` for a key-dependent first-bit hash (`xorHeadCompression`), achieving `= 1`.
-/

namespace CslibFrontierTests.Crypto.ConcreteCollisionResistant

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

private def fourZeroBits (_ _ : List Bool) : List Bool :=
  [false, false, false, false]

private def xorHeadCompression (k m : List Bool) : List Bool :=
  match k, m with
  | a :: _, b :: _ => [xor a b]
  | _, _ => [false]

private lemma xorHeadCompression_zero_col (k : List Bool) :
    validCompressionInput 8 (List.replicate 16 false) = true ∧
      validCompressionInput 8 (false :: List.replicate 15 true) = true ∧
      xorHeadCompression k (List.replicate 16 false) =
        xorHeadCompression k (false :: List.replicate 15 true) := by
  refine ⟨by decide, by decide, ?_⟩
  cases k with
  | nil => rfl
  | cons a _ => rfl

/-- Domain monotonicity transfers any `Game.SuccWithin` bound on `collisionGame` down to
`validCompressionInput`. -/
theorem concrete_compression_of_unrestricted {Resource : Type*}
    {H : List Bool → List Bool → List Bool}
    {Within : ℕ → Resource → CollisionFinder → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hCR : Game.SuccWithin (fun A n => ProbComp.eval (collisionGame H (fun _ _ => true) A n))
      Within ε) :
    Game.SuccWithin (fun A n => ProbComp.eval (collisionGame H validCompressionInput A n))
      Within ε :=
  succWithin_collisionGame_mono hCR fun _ _ _ => rfl

/-- Extraction transfer for `collisionGame` combined with `CollisionResistantOn.of_succWithin`
recovers asymptotic `CollisionResistantOn`. -/
theorem asymptotic_of_succWithin_extract {Resource : Type}
    {H₁ H₂ : List Bool → List Bool → List Bool} {valid₁ valid₂ : ℕ → List Bool → Bool}
    {Within₁ : ℕ → Resource → CollisionFinder → Prop}
    {Within₂ : ℕ → Resource → CollisionFinder → Prop}
    (PolyResource : (ℕ → Resource) → Prop)
    (extract : ℕ → List Bool → List Bool → List Bool → List Bool × List Bool)
    (mapRes : ℕ → Resource → Resource) {ε : ℕ → Resource → ℝ≥0}
    (hCR : Game.SuccWithin (fun A n => ProbComp.eval (collisionGame H₂ valid₂ A n)) Within₁ ε)
    (hwithin : ∀ n r adversary, Within₂ n r adversary →
      Within₁ n (mapRes n r) fun m k => do
        let pair ← adversary m k
        return extract m k pair.1 pair.2)
    (himp : ∀ n, ∀ k, k.length = n → ∀ m₁ m₂,
      isCollision H₁ valid₁ n k m₁ m₂ = true →
      isCollision H₂ valid₂ n k (extract n k m₁ m₂).1 (extract n k m₁ m₂).2 = true)
    (hsched : ∀ adversary : CollisionFinder,
      IsPPT (Encoding.encProd Encoding.encBits Encoding.encBits) adversary →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within₂ n (r n) adversary)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible fun n => ε n (mapRes n (r n))) :
    CollisionResistantOn H₁ valid₁ :=
  CollisionResistantOn.of_succWithin PolyResource
    (succWithin_collisionGame_of_extract extract mapRes hCR hwithin himp) hsched hneg

/-- Concrete 4-bit brute-force impossibility on `collisionGame`: any `(Within, r)` admitting the
`2 ^ 4 + 1`-message zero-padded brute-force finder cannot bound collision success below `1`. -/
theorem collisionGame_fourBit_bruteForce_impossible {Resource : Type*}
    {Within : ℕ → Resource → CollisionFinder → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource)
    (hadmit : Within n r (bruteForceCollisionFinder fourZeroBits
      fun _ => (List.range (2 ^ 4 + 1)).map fun i => List.replicate i false))
    (hlt1 : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (collisionGame fourZeroBits (fun _ _ => true) A m))
      Within ε :=
  not_succWithin_collisionGame_twoPow (ℓ := fun _ => 4) (fun _ _ => rfl) n r hadmit hlt1

/-- Quantitative birthday lower bound on `oracleCollisionGame` at `|D| = 16`, `msgLen = 11`
(`2^11 = 2048`) with `s = 9` samples, instantiating `birthdayOracleFinder_success_ge`. -/
theorem oracle_fourBit_birthday_lowerBound (H : List Bool → List Bool)
    (hlen : ∀ m : BitString 11, (H (List.ofFn m)).length = 4) (s : ℕ → ℕ) (n : ℕ) :
    Real.toNNReal (1 - Real.exp (-(s n * (s n - 1) / (2 * (BitString.wordsOfLength 4).card))) -
      (s n).choose 2 * (2 ^ 11 : ℝ)⁻¹) ≤
      Game.succProbability (oracleCollisionGame H (birthdayOracleFinder (fun _ => 11) s) n) :=
  birthdayOracleFinder_success_ge H (msgLen := fun _ => 11) (s := s) (n := n)
    (BitString.wordsOfLength 4) (fun m => BitString.mem_wordsOfLength.mpr (hlen m))

/-- Concrete 4-bit birthday impossibility on `collisionGame`: with `11`-bit messages
(`100 * 2^4 = 1600 ≤ 2048 = 2^11`), any `(Within, r)` admitting the `⌈2 √16⌉ + 1 = 9`-sample
birthday finder cannot satisfy `ε n r < 1 / 2`. -/
theorem collisionGame_fourBit_birthday_impossible {Resource : Type*}
    {Within : ℕ → Resource → CollisionFinder → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource)
    (hadmit : Within n r (birthdayCollisionFinder fourZeroBits (fun _ => 11)
      fun _ => ⌈2 * Real.sqrt ((2 ^ 4 : ℕ) : ℝ)⌉₊ + 1))
    (hlthalf : ε n r < 1 / 2) :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (collisionGame fourZeroBits (fun _ _ => true) A m))
      Within ε :=
  not_succWithin_collisionGame_of_birthday (ℓ := fun _ => 4) (msgLen := fun _ => 11)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => by norm_num) n r hadmit hlthalf

/-- Concrete `Game.WithinQueries` separation for brute-force search (`2 ^ 4 + 1 = 17` queries,
success probability `1`) against any 4-bit digest hash `H`. -/
theorem oracle_fourBit_bruteForce_withinQueries (H : List Bool → List Bool)
    (hlen : ∀ m, m.length = 5 → (H m).length = 4) :
    ¬ Game.SuccWithin (oracleCollisionGame H) Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_succWithin_oracleCollision_withinQueries_bruteForce H (ℓ := 4) (n := 0) (q := 17)
    hlen le_rfl (by norm_num)

/-- Concrete `Game.WithinQueries` separation for birthday search (`⌈2 √16⌉ + 1 = 9` queries,
success probability `≥ 1 / 2`) against any 4-bit digest hash `H` on `11`-bit inputs. -/
theorem oracle_fourBit_birthday_withinQueries (H : List Bool → List Bool)
    (hlen : ∀ m : BitString 11, (H (List.ofFn m)).length = 4) :
    ¬ Game.SuccWithin (oracleCollisionGame H) Game.WithinQueries (fun _ _ => (1 / 4 : ℝ≥0)) := by
  have hsqrt : ⌈2 * Real.sqrt ((BitString.wordsOfLength 4).card : ℝ)⌉₊ + 1 ≤ 9 := by
    rw [BitString.card_wordsOfLength]
    have h4 : Real.sqrt ((2 ^ 4 : ℕ) : ℝ) = 4 := by
      rw [show ((2 ^ 4 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    norm_num
  exact not_succWithin_oracleCollision_withinQueries_birthday H (msgLen := 11) (n := 0) (q := 9)
    (BitString.wordsOfLength 4) (fun m => BitString.mem_wordsOfLength.mpr (hlen m))
    (by rw [BitString.card_wordsOfLength]; norm_num) hsqrt (by norm_num)

/-- Explicit PPT structural attack: on the key-dependent compression function
`xorHeadCompression`, `constPairCollisionFinder` finds a valid `validCompressionInput 8` collision
with probability `1`, refuting any `Game.SuccWithin` bound `< 1` admitting it. -/
theorem xorHeadCompression_constPair_breaks_n8 {Resource : Type*}
    {Within : ℕ → Resource → CollisionFinder → Prop} {ε : ℕ → Resource → ℝ≥0}
    (r : Resource)
    (hadmit : Within 8 r (constPairCollisionFinder
      (List.replicate 16 false) (false :: List.replicate 15 true)))
    (hlt1 : ε 8 r < 1) :
    ¬ Game.SuccWithin
      (fun A n => ProbComp.eval (collisionGame xorHeadCompression validCompressionInput A n))
      Within ε :=
  not_succWithin_collisionGame_of_constPair (by decide)
    (fun k _ => xorHeadCompression_zero_col k) hadmit hlt1

end CslibFrontierTests.Crypto.ConcreteCollisionResistant
