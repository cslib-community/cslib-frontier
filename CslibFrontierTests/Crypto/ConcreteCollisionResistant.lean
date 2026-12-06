/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.CollisionResistant.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Repeat
import Mathlib.Tactic.NormNum

/-!
# Tests for concrete collision-resistance bounds and separations

Exercises `CslibFrontier/Crypto/Computational/CollisionResistant/Concrete.lean` as a `module`
client with ordinary imports:
* Concrete `Game.SuccWithin` transfer steps (`succWithin_collisionGameFor_of_map`,
  `succWithin_collisionGameFor_mono`, `succWithin_collisionGame_of_extract`,
  `succWithin_collisionGame_mono`) and asymptotic recovery (`CollisionResistantForOn.of_succWithin`,
  `CollisionResistantOn.of_succWithin`) on the injective identity family `idHash` with non-`Type 0`
  resource `ULift.{1} ℕ`.
* Single-parameter brute-force (`not_succWithin_collisionGame_of_bruteForce`,
  `not_succWithin_collisionGame_twoPow`) and Boneh–Shoup §8.3 birthday
  (`not_succWithin_collisionGame_of_birthday`) refutations on a concrete key-length-dependent
  hash `fourZeroBitsAt` (`4`-bit digest at `k.length = 0`, collision-free `id` otherwise), with an
  explicit `WithinLenBound` predicate discharging `hadmit` by unfolding exposed
  `bruteForceCollisionFinder` and `birthdayCollisionFinder` under `module`.
* Explicit uniform PPT constant-pair collision attack (`constPairCollisionFinder`,
  `isPPT_constPairCollisionFinder`, `succProbability_collisionGame_constPairCollisionFinder_eq_one`,
  `not_succWithin_collisionGame_of_constPair`) on `validCompressionInput` at `n = 8` for
  `xorHeadCompression`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteCollisionResistant

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Concrete resource predicate bounding output pair lengths on `n`-bit keys, requiring `module`
exposure of finder definitions to discharge `hadmit` directly. -/
private def WithinLenBound (n b : ℕ) (A : CollisionFinder) : Prop :=
  ∀ k : List Bool, k.length = n → ∀ p ∈ (ProbComp.eval (A n k)).support,
    p.1.length ≤ b ∧ p.2.length ≤ b

private def WithinUnitTime (n : ℕ) (r : ULift.{1} ℕ) (A : CollisionFinderFor Unit) : Prop :=
  ∃ T : ℕ × Unit → ℕ, T (n, ()) ≤ r.down ∧
    ComputesInTimeOn (encProd encUnary encUnit) (encProd encBits encBits) T fun p => A p.1 p.2

private def idHash (_ m : List Bool) : List Bool := m

private def fourZeroBitsAt (target : ℕ) (k m : List Bool) : List Bool :=
  if k.length = target then [false, false, false, false] else m

private def xorHeadCompression (k m : List Bool) : List Bool :=
  match k, m with
  | a :: _, b :: _ => [xor a b]
  | _, _ => [false]

private lemma xorHeadCompression_eq_at_zero (k : List Bool) :
    xorHeadCompression k (List.replicate 16 false) =
      xorHeadCompression k (false :: List.replicate 15 true) := by
  cases k with
  | nil => rfl
  | cons a _ => rfl

private lemma idHash_collisionGameFor_succWithin :
    Game.SuccWithin (collisionGameFor (fun _ => PMF.pure ()) (fun (_ : Unit) m => m)
        (fun _ _ _ => true))
      WithinUnitTime (fun _ _ => 0) := by
  intro n r A _
  have hfalse : ∀ p : List Bool × List Bool,
      isCollisionFor (fun (_ : Unit) m => m) (fun _ _ _ => true) n () p.1 p.2 = false := by
    intro p
    by_cases hne : p.1 = p.2 <;> simp [isCollisionFor, hne]
  have hp : (collisionGameFor (fun _ => PMF.pure ()) (fun (_ : Unit) m => m)
      (fun _ _ _ => true) A n) true = 0 := by
    simp [collisionGameFor, Game.withSetup, collisionExperiment, hfalse, PMF.map_apply]
  simp [Game.succProbability, hp]

private theorem concrete_idHash_map_and_recovery :
    CollisionResistantForOn encBool (fun _ => (PMF.pure ()).map fun _ => false)
      (fun _ m => m) (fun n _ m => m.length == 2 * n) := by
  have hprep : ComputableInPolyTime (fun p : ℕ × Unit => (p.1, false))
      (encProd encUnary encUnit) (encProd encUnary encBool) :=
    (ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.const false)
  obtain ⟨tP, sP, htP, _, hcompP⟩ := hprep.exists_bounds
  obtain ⟨dP, hdP⟩ := htP
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hdP
  let baseP : ℕ := (Finset.range N).sup tP
  let stepLen : ℕ → ℕ := fun n => (encProd encUnary encUnit (n, ())).length
  let mapRes : ℕ → ULift.{1} ℕ → ULift.{1} ℕ := fun n r =>
    ULift.up (2 * (baseP + (stepLen n + 1) ^ dP) + r.down + 4)
  have hmono : Game.SuccWithin
      (collisionGameFor (fun _ => PMF.pure ()) (fun (_ : Unit) m => m)
        (fun n _ m => m.length == 2 * n))
      WithinUnitTime (fun _ _ => 0) :=
    succWithin_collisionGameFor_mono idHash_collisionGameFor_succWithin fun _ _ _ _ _ => rfl
  have hmap := succWithin_collisionGameFor_of_map (f := fun _ () => false)
    (H₂ := fun (_ : Bool) m => m) (valid₂ := fun n _ m => m.length == 2 * n)
    (Within₂ := fun n (r : ULift.{1} ℕ) (A : CollisionFinderFor Bool) =>
      ∃ t : ℕ × Bool → ℕ, t (n, false) ≤ r.down ∧
        ComputesInTimeOn (encProd encUnary encBool) (encProd encBits encBits) t fun p => A p.1 p.2)
    (mapRes := mapRes) hmono
    (fun n r A ⟨t, ht, hcomp⟩ => by
      refine ⟨fun p => 2 * tP (encProd encUnary encUnit p).length + t (p.1, false) + 4, ?_,
        hcomp.preprocess hcompP⟩
      dsimp only [mapRes, stepLen]
      have htp : tP (encProd encUnary encUnit (n, ())).length ≤
          baseP + ((encProd encUnary encUnit (n, ())).length + 1) ^ dP := by
        by_cases hm : (encProd encUnary encUnit (n, ())).length < N
        · exact le_trans (Finset.le_sup (Finset.mem_range.mpr hm)) (Nat.le_add_right _ _)
        · exact le_trans ((hN _ (le_of_not_gt hm)).trans (Nat.pow_le_pow_left (Nat.le_succ _) dP))
            (Nat.le_add_left _ _)
      omega)
    fun _ _ _ _ _ hv₁ hv₂ hH => ⟨hv₁, hv₂, hH⟩
  refine CollisionResistantForOn.of_succWithin
    (fun r : ℕ → ULift.{1} ℕ => PolynomiallyBounded fun n => (r n).down) hmap ?_ ?_
  · intro A hA
    obtain ⟨t, ht, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA
    obtain ⟨c, d, hcd⟩ := ht.exists_le
    refine ⟨fun n => ULift.up (c * ((encProd encUnary encBool (n, false)).length + 1) ^ d),
      ?_, fun n => ⟨t, hcd (n, false), hcomp⟩⟩
    have hstep : PolynomiallyBounded fun n => (encProd encUnary encBool (n, false)).length := by
      refine ⟨2, Filter.eventually_atTop.mpr ⟨(encBool false).length + 6, fun n hn => ?_⟩⟩
      have hlen : (encProd encUnary encBool (n, false)).length ≤
          2 * n + 4 + (encBool false).length := by
        simp only [length_encProd, encUnary_apply, List.length_replicate]
        omega
      dsimp only
      nlinarith
    exact (PolynomiallyBounded.const c).mul ((hstep.add (.const 1)).pow d)
  · intro _ _
    exact negligible_zero

private lemma idHash_succWithin (valid : ℕ → List Bool → Bool) :
    Game.SuccWithin (fun A n => ProbComp.eval (collisionGame idHash valid A n))
      (fun n (r : ULift.{1} ℕ) A => Game.WithinTimeUpTo (encProd encBits encBits) id n r.down A)
      (fun _ _ => 0) := by
  intro n b A _
  have hfalse : ∀ k : List Bool, ∀ p : List Bool × List Bool,
      isCollision idHash valid n k p.1 p.2 = false := by
    intro k p
    by_cases hv₁ : valid n p.1 <;> by_cases hv₂ : valid n p.2 <;>
      by_cases hne : p.1 = p.2 <;> simp [isCollision, idHash, hv₁, hv₂, hne]
  have hp : (ProbComp.eval (collisionGame idHash valid A n)) true = 0 := by
    simp [collisionGame, hfalse, PMF.map_apply]
  simp [Game.succProbability, hp]

private theorem concrete_idHash_extract_and_mono :
    CollisionResistantOn idHash validCompressionInput := by
  have hmono := succWithin_collisionGame_mono (valid₁ := validCompressionInput)
    (idHash_succWithin fun _ _ => true) fun _ _ _ => rfl
  have hextract := succWithin_collisionGame_of_extract (H₁ := idHash) (H₂ := idHash)
    (valid₁ := validCompressionInput) (valid₂ := validCompressionInput)
    (fun _ _ m₁ m₂ => (m₁, m₂)) (fun _ r => r) hmono (fun _ _ _ h => by simpa using h)
    fun _ _ _ _ _ hc => hc
  refine CollisionResistantOn.of_succWithin
    (fun r : ℕ → ULift.{1} ℕ => PolynomiallyBounded fun n => (r n).down) hextract ?_ ?_
  · intro A hA
    obtain ⟨T₀, hT₀, hcomp⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp hA
    obtain ⟨c, d, hle⟩ := hT₀.exists_le
    refine ⟨fun n => ULift.up (c * (n + n + 1) ^ d), ?_, fun n => ?_⟩
    · exact (PolynomiallyBounded.const c).mul
        (((PolynomiallyBounded.id.add PolynomiallyBounded.id).add (.const 1)).pow d)
    · exact ⟨T₀, fun m hm => by
        dsimp only [id] at hm
        exact (hle (n, m)).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)),
        hcomp⟩
  · intro _ _
    exact negligible_zero

private theorem fourZeroBitsAt_bruteForce_impossible :
    WithinLenBound 0 16 (bruteForceCollisionFinder (fourZeroBitsAt 0)
      fun _ => (List.range (2 ^ 4 + 1)).map fun i => List.replicate i false) ∧
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (collisionGame (fourZeroBitsAt 0) (fun _ _ => true) A m))
      WithinLenBound (fun _ _ => 1 / 2) := by
  have hadmit : WithinLenBound 0 16 (bruteForceCollisionFinder (fourZeroBitsAt 0)
      fun _ => (List.range (2 ^ 4 + 1)).map fun i => List.replicate i false) := by
    intro k _ p hp
    simp only [bruteForceCollisionFinder, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
    subst hp
    cases hfind : collidingPairList? (fourZeroBitsAt 0 k)
        ((List.range (2 ^ 4 + 1)).map fun i => List.replicate i false) with
    | none => simp
    | some q =>
      obtain ⟨ha, hb, _, _⟩ := collidingPairList?_eq_some hfind
      simp only [List.mem_map, List.mem_range] at ha hb
      obtain ⟨i, hi, hqi⟩ := ha
      obtain ⟨j, hj, hqj⟩ := hb
      simp only [Option.getD_some, ← hqi, ← hqj, List.length_replicate]
      omega
  refine ⟨hadmit, ?_⟩
  refine not_succWithin_collisionGame_of_bruteForce (ℓ := fun _ => 4) 0
    (fun k hk _ _ => by simp [fourZeroBitsAt, hk])
    (List.nodup_range.map fun _ _ h => by simpa using congrArg List.length h)
    (by simp) (fun _ _ => rfl) 16 hadmit (by norm_num)

private theorem fourZeroBitsAt_twoPow_impossible :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (collisionGame (fourZeroBitsAt 0) (fun _ _ => true) A m))
      WithinLenBound (fun _ _ => 1 / 2) :=
  not_succWithin_collisionGame_twoPow (ℓ := fun _ => 4) 0
    (fun k hk _ _ => by simp [fourZeroBitsAt, hk]) 16
    fourZeroBitsAt_bruteForce_impossible.1 (by norm_num)

private theorem fourZeroBitsAt_birthday_impossible :
    WithinLenBound 0 11 (birthdayCollisionFinder (fourZeroBitsAt 0) (fun _ => 11)
      fun _ => ⌈2 * Real.sqrt ((2 ^ 4 : ℕ) : ℝ)⌉₊ + 1) ∧
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (collisionGame (fourZeroBitsAt 0) (fun _ _ => true) A m))
      WithinLenBound (fun _ _ => 1 / 4) := by
  have hadmit : WithinLenBound 0 11 (birthdayCollisionFinder (fourZeroBitsAt 0) (fun _ => 11)
      fun _ => ⌈2 * Real.sqrt ((2 ^ 4 : ℕ) : ℝ)⌉₊ + 1) := by
    intro k _ p hp
    simp only [birthdayCollisionFinder, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hp
    obtain ⟨ms, hms, rfl⟩ := hp
    have hms' : ∀ w ∈ ms, w ∈ (BitString.uniformList 11).support := by
      have h := ((ProbComp.mem_support_replicate_iff _ _ _).mp hms).2
      simpa only [BitString.eval_sampleList] using h
    cases hfind : collidingPairList? (fourZeroBitsAt 0 k) ms with
    | none => simp
    | some q =>
      obtain ⟨ha, hb, _, _⟩ := collidingPairList?_eq_some hfind
      have ha' := BitString.length_of_mem_support_uniformList (hms' _ ha)
      have hb' := BitString.length_of_mem_support_uniformList (hms' _ hb)
      simp only [Option.getD_some, ha', hb', le_refl, and_self]
  refine ⟨hadmit, ?_⟩
  exact not_succWithin_collisionGame_of_birthday (ℓ := fun _ => 4) (msgLen := fun _ => 11) 0
    (fun k hk _ _ => by simp [fourZeroBitsAt, hk]) (fun _ _ => rfl) (by norm_num) 11
    hadmit (by norm_num)

private theorem xorHeadCompression_constPair_breaks_n8 :
    IsPPT (encProd encBits encBits) (constPairCollisionFinder
      (List.replicate 16 false) (false :: List.replicate 15 true)) ∧
    Game.succProbability (ProbComp.eval (collisionGame xorHeadCompression validCompressionInput
      (constPairCollisionFinder (List.replicate 16 false) (false :: List.replicate 15 true))
      8)) = 1 ∧
    WithinLenBound 8 16 (constPairCollisionFinder
      (List.replicate 16 false) (false :: List.replicate 15 true)) ∧
    ¬ Game.SuccWithin
      (fun A n => ProbComp.eval (collisionGame xorHeadCompression validCompressionInput A n))
      WithinLenBound (fun _ _ => 1 / 2) := by
  have hadmit : WithinLenBound 8 16 (constPairCollisionFinder
      (List.replicate 16 false) (false :: List.replicate 15 true)) := by
    intro k _ p hp
    simp only [constPairCollisionFinder, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
    subst hp
    simp
  refine ⟨isPPT_constPairCollisionFinder _ _, ?_, hadmit, ?_⟩
  · exact succProbability_collisionGame_constPairCollisionFinder_eq_one xorHeadCompression
      validCompressionInput (by decide) (by decide) (by decide)
      fun k _ => xorHeadCompression_eq_at_zero k
  · exact not_succWithin_collisionGame_of_constPair (by decide) (by decide) (by decide)
      (fun k _ => xorHeadCompression_eq_at_zero k) hadmit (by norm_num)

end CslibFrontierTests.Crypto.ConcreteCollisionResistant
