/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant.Concrete
public import CslibFrontier.Crypto.Computational.MerkleTree.Binding
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete bounds, converse collision reduction, and impossibility for Merkle position binding

Concrete quantitative security results, converse depth-`0` collision reduction, asymptotic
necessity, impossibility refutations, and conditional reduction steps for `merkleBindingGame`
([BonehShoup2023], Section 8.9, Attack Game 8.2 and Theorem 8.8):

* **Tight converse reduction (`collisionToBindingAdversary`,
  `eval_merkleBindingGame_collisionToBindingAdversary`, `isPPT_collisionToBindingAdversary`,
  `succWithin_collisionGame_of_merkleBinding`, `MerklePositionBinding.collisionResistantOn`)**:
  every `leafSpace`-collision pair `(a, b)` forms a valid depth-`0` opening break
  `⟨H k a, 0, ⟨a, []⟩, ⟨b, []⟩⟩` without requiring any digest-length assumption on `H`. Thus
  `CollisionResistantOn H leafSpace` reduces `1:1` to `MerklePositionBinding H leafSpace`, proving
  `MerklePositionBinding H leafSpace → CollisionResistantOn H leafSpace` when `H` is
  polynomial-time and giving full asymptotic equivalence when `leafSpace = fun _ _ => true` and
  `(H k x).length = k.length`.
* **Concrete impossibility & attacks (
  `succProbability_merkleBindingGame_const_eq_one`, `not_succWithin_merkleBindingGame_of_const`,
  `not_succWithin_merkleBindingGame_of_bruteForce`,
  `not_succWithin_merkleBindingGame_of_birthday`)**: exact `= 1` attacks for colliding leaves and
  single-parameter pigeonhole (`< 1`) and birthday (`< 1 / 2`) lower-bound refutations lifted from
  `CollisionResistant.Concrete` through `collisionToBindingAdversary`.
* **Monotonicity, recovery, and conditional Theorem 8.8 step (`succWithin_merkleBindingGame_mono`,
  `MerklePositionBinding.of_succWithin`, `succWithin_merkleBindingGame_of_reduction_within`)**:
  concrete-to-asymptotic recovery along any `PolyResource` class and polymorphic conditional
  reduction step over `{BindingWithin}` / `{CRWithin}` with explicit `hwithin`.

Note on `#5285`: `succWithin_collisionGame_of_merkleBinding` and
`succWithin_merkleBindingGame_of_reduction_within` are conditional algebraic reduction steps with
no machine halting-time or finite-control description-size certificate (`#4088`, `#5285`).

## Main definitions

* `Cslib.Crypto.collisionToBindingAdversary`: `1:1` depth-`0` binding adversary built from a
  `CollisionFinder`.

## Main results

* `Cslib.Crypto.eval_merkleBindingGame_collisionToBindingAdversary`,
  `Cslib.Crypto.isPPT_collisionToBindingAdversary`,
  `Cslib.Crypto.succWithin_collisionGame_of_merkleBinding`,
  `Cslib.Crypto.MerklePositionBinding.collisionResistantOn`,
  `Cslib.Crypto.merklePositionBinding_all_iff_collisionResistant`: tight converse reduction and
  equivalence with collision resistance on `leafSpace`.
* `Cslib.Crypto.succProbability_merkleBindingGame_const_eq_one`,
  `Cslib.Crypto.not_succWithin_merkleBindingGame_of_const`,
  `Cslib.Crypto.not_succWithin_merkleBindingGame_of_bruteForce`,
  `Cslib.Crypto.not_succWithin_merkleBindingGame_of_birthday`: concrete impossibility attacks.
* `Cslib.Crypto.succWithin_merkleBindingGame_mono`,
  `Cslib.Crypto.MerklePositionBinding.of_succWithin`,
  `Cslib.Crypto.succWithin_merkleBindingGame_of_reduction_within`: concrete monotonicity,
  asymptotic recovery, and polymorphic Theorem 8.8 conditional step.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 8.9,
  Attack Game 8.2 and Theorem 8.8 (p. 324).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Converse `1:1` reduction from `leafSpace` collision finding to position binding -/

/-- Lift any `CollisionFinder` to a depth-`0` `MerkleBindingAdversary` by emitting both halves of
its candidate pair as leaves with root `H k a`, position `0`, and empty paths `[]`. -/
@[expose] def collisionToBindingAdversary (H : List Bool → List Bool → List Bool)
    (colFinder : CollisionFinder) : MerkleBindingAdversary := fun n k => do
  let pair ← colFinder n k
  return ⟨H k pair.1, 0, ⟨pair.1, []⟩, ⟨pair.2, []⟩⟩

private theorem merkleBreaksBinding_depthZero_iff {H : List Bool → List Bool → List Bool}
    {leafSpace : ℕ → List Bool → Bool} {n : ℕ} {k a b : List Bool} :
    merkleBreaksBinding H leafSpace n k ⟨H k a, 0, ⟨a, []⟩, ⟨b, []⟩⟩ = true ↔
      isCollision H leafSpace n k a b = true := by
  simp only [merkleBreaksBinding, MerkleOpening.verify_mk, merkleVerify_eq_true_iff,
    List.length_nil, Nat.pow_zero, Nat.zero_lt_one, List.not_mem_nil, false_implies, implies_true,
    true_and, merkleRootOfPath, Bool.and_eq_true, bne_iff_ne, ne_eq, isCollision_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, _⟩, hba⟩, hne⟩
    exact ⟨h1, h2, hne, hba.symm⟩
  · rintro ⟨h1, h2, hne, hab⟩
    exact ⟨⟨⟨⟨h1, h2⟩, rfl⟩, hab.symm⟩, hne⟩

private theorem merkleBreaksBinding_depthZero {H : List Bool → List Bool → List Bool}
    {leafSpace : ℕ → List Bool → Bool} {n : ℕ} {k a b : List Bool} :
    merkleBreaksBinding H leafSpace n k ⟨H k a, 0, ⟨a, []⟩, ⟨b, []⟩⟩ =
      isCollision H leafSpace n k a b :=
  Bool.eq_iff_iff.mpr merkleBreaksBinding_depthZero_iff

/-- The binding game against `collisionToBindingAdversary H colFinder` has the law of the collision
game against `colFinder`: a depth-`0` opening pair breaks binding exactly when its two leaves
collide. There is no loss and no digest-length hypothesis on `H`. -/
theorem eval_merkleBindingGame_collisionToBindingAdversary
    (H : List Bool → List Bool → List Bool) (leafSpace : ℕ → List Bool → Bool)
    (colFinder : CollisionFinder) (n : ℕ) :
    ProbComp.eval (merkleBindingGame H leafSpace (collisionToBindingAdversary H colFinder) n) =
      ProbComp.eval (collisionGame H leafSpace colFinder n) := by
  simp only [pmf_norm, collisionGame, merkleBindingGame, collisionToBindingAdversary,
    BitString.eval_sampleList, merkleBreaksBinding_depthZero]

/-- If `H` is polynomial-time computable and `colFinder` is uniform strict PPT, then
`collisionToBindingAdversary H colFinder` is uniform strict PPT. -/
theorem isPPT_collisionToBindingAdversary {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {colFinder : CollisionFinder} (hcol : IsPPT (encProd encBits encBits) colFinder) :
    IsPPT encMerkleBindingOutput (collisionToBindingAdversary H colFinder) := by
  realize_ppt [collisionToBindingAdversary]

/-- Conditional converse step: any concrete position-binding bound `ε_bind` for
`merkleBindingGame H leafSpace` transfers `1:1` to `collisionGame H leafSpace` when
`collisionToBindingAdversary H` maps `CRWithin` into `BindingWithin`. -/
theorem succWithin_collisionGame_of_merkleBinding {CRResource BindingResource : Type*}
    {H : List Bool → List Bool → List Bool} {leafSpace : ℕ → List Bool → Bool}
    {CRWithin : ℕ → CRResource → CollisionFinder → Prop}
    {BindingWithin : ℕ → BindingResource → MerkleBindingAdversary → Prop}
    {ε_bind : ℕ → BindingResource → ℝ≥0}
    (hbind : Game.SuccWithin (fun A n => ProbComp.eval (merkleBindingGame H leafSpace A n))
      BindingWithin ε_bind)
    (mapRes : ℕ → CRResource → BindingResource)
    (hwithin : ∀ n r colFinder, CRWithin n r colFinder →
      BindingWithin n (mapRes n r) (collisionToBindingAdversary H colFinder)) :
    Game.SuccWithin (fun B n => ProbComp.eval (collisionGame H leafSpace B n))
      CRWithin (fun n r => ε_bind n (mapRes n r)) := by
  simpa using Game.SuccWithin.of_reduction hbind (collisionToBindingAdversary H) mapRes
    (fun _ _ => 1) (fun _ _ => 0) hwithin fun n _ colFinder _ => by
      simp [eval_merkleBindingGame_collisionToBindingAdversary]

/-- Position binding on `leafSpace` for polynomial-time `H` implies asymptotic collision
resistance `CollisionResistantOn H leafSpace`. -/
theorem MerklePositionBinding.collisionResistantOn {H : List Bool → List Bool → List Bool}
    {leafSpace : ℕ → List Bool → Bool} (hbind : MerklePositionBinding H leafSpace)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) :
    CollisionResistantOn H leafSpace :=
  CollisionResistantOn.of_negligible fun colFinder hcol =>
    negligible_of_le
      (hbind.negligible (collisionToBindingAdversary H colFinder)
        (isPPT_collisionToBindingAdversary hH hcol))
      fun n => (congrArg Game.succProbability
        (eval_merkleBindingGame_collisionToBindingAdversary H leafSpace colFinder n)).ge

/-- On all words (`leafSpace = fun _ _ => true`), Merkle position binding and collision resistance
are asymptotically equivalent whenever `H` is polynomial-time and outputs `k.length`-bit digests.
-/
theorem merklePositionBinding_all_iff_collisionResistant {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = k.length) :
    MerklePositionBinding H (fun _ _ => true) ↔ CollisionResistant H := by
  constructor
  · exact fun h => h.collisionResistantOn hH
  · intro hCR
    have hOn : CollisionResistantOn H (merkleHashDomain (fun _ _ => true)) :=
      CollisionResistantOn.mono hCR (.of_forall fun _ _ _ => rfl)
    exact hOn.merklePositionBinding hH hlen

/-! ### Monotonicity, asymptotic recovery, and impossibility attacks -/

/-- Monotonicity of concrete `merkleBindingGame` bounds under shrinking `leafSpace`. -/
theorem succWithin_merkleBindingGame_mono {Resource : Type*}
    {H : List Bool → List Bool → List Bool} {leafSpace₁ leafSpace₂ : ℕ → List Bool → Bool}
    {Within : ℕ → Resource → MerkleBindingAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (h : Game.SuccWithin (fun A n => ProbComp.eval (merkleBindingGame H leafSpace₂ A n))
      Within ε)
    (hsub : ∀ n m, leafSpace₁ n m = true → leafSpace₂ n m = true) :
    Game.SuccWithin (fun A n => ProbComp.eval (merkleBindingGame H leafSpace₁ A n))
      Within ε := by
  intro n r adv hw
  refine le_trans (Game.succProbability_mono ?_) (h n r adv hw)
  simp only [pmf_norm, merkleBindingGame, BitString.eval_sampleList]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun k _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  cases h1 : merkleBreaksBinding H leafSpace₁ n k out
  · simp
  · have h2 : merkleBreaksBinding H leafSpace₂ n k out = true := by
      simp only [merkleBreaksBinding, Bool.and_eq_true] at h1 ⊢
      exact ⟨⟨⟨⟨hsub n out.first.leaf h1.1.1.1.1, hsub n out.second.leaf h1.1.1.1.2⟩,
        h1.1.1.2⟩, h1.1.2⟩, h1.2⟩
    simp [h2]

/-- Concrete-to-asymptotic recovery for `MerklePositionBinding` along any polynomial resource
schedule class `PolyResource`. -/
theorem MerklePositionBinding.of_succWithin {Resource : Type*}
    {H : List Bool → List Bool → List Bool} {leafSpace : ℕ → List Bool → Bool}
    {Within : ℕ → Resource → MerkleBindingAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (PolyResource : (ℕ → Resource) → Prop)
    (hbind : Game.SuccWithin (fun A n => ProbComp.eval (merkleBindingGame H leafSpace A n))
      Within ε)
    (hsched : ∀ adversary : MerkleBindingAdversary, IsPPT encMerkleBindingOutput adversary →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) adversary)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    MerklePositionBinding H leafSpace :=
  Game.SuccWithin.indistinguishable_pure_false PolyResource hbind hsched hneg

/-- Whenever `a ≠ b` are valid leaves at `n` that collide under every `n`-bit key `k`, the
depth-`0` adversary built from `constPairCollisionFinder a b` breaks `merkleBindingGame` with
probability `1`. -/
theorem succProbability_merkleBindingGame_const_eq_one
    (H : List Bool → List Bool → List Bool) (leafSpace : ℕ → List Bool → Bool)
    {n : ℕ} {a b : List Bool} (hne : a ≠ b) (ha : leafSpace n a = true)
    (hb : leafSpace n b = true) (hcoll : ∀ k : List Bool, k.length = n → H k a = H k b) :
    Game.succProbability (ProbComp.eval (merkleBindingGame H leafSpace
      (collisionToBindingAdversary H (constPairCollisionFinder a b)) n)) = 1 := by
  rw [eval_merkleBindingGame_collisionToBindingAdversary]
  exact succProbability_collisionGame_constPairCollisionFinder_eq_one H leafSpace hne ha hb hcoll

/-- Refutation of `Game.SuccWithin` below `1` when `Within n r` admits the depth-`0` adversary
built from `constPairCollisionFinder a b` for a universal `n`-bit key collision `(a, b)`. -/
theorem not_succWithin_merkleBindingGame_of_const {Resource : Type*}
    {H : List Bool → List Bool → List Bool} {leafSpace : ℕ → List Bool → Bool}
    {Within : ℕ → Resource → MerkleBindingAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) {a b : List Bool} (hne : a ≠ b) (ha : leafSpace n a = true)
    (hb : leafSpace n b = true) (hcoll : ∀ k : List Bool, k.length = n → H k a = H k b)
    (r : Resource)
    (hadmit : Within n r (collisionToBindingAdversary H (constPairCollisionFinder a b)))
    (hlt1 : ε n r < 1) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval (merkleBindingGame H leafSpace A m)) Within ε :=
  Game.SuccWithin.not_of_lt n r _ hadmit (by
    simpa [succProbability_merkleBindingGame_const_eq_one H leafSpace hne ha hb hcoll] using hlt1)

/-- Pigeonhole impossibility: if `msgs n` has more than `2 ^ ℓ n` distinct valid leaves all mapped
to `ℓ n`-bit digests under `n`-bit keys, and `Within n r` admits the brute-force depth-`0` binding
adversary over `msgs`, then `Game.SuccWithin` fails for any `ε n r < 1`. -/
theorem not_succWithin_merkleBindingGame_of_bruteForce {Resource : Type*}
    {H : List Bool → List Bool → List Bool} {leafSpace : ℕ → List Bool → Bool}
    {ℓ : ℕ → ℕ} {msgs : ℕ → List (List Bool)}
    {Within : ℕ → Resource → MerkleBindingAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (hlen : ∀ k, k.length = n → ∀ m ∈ msgs n, (H k m).length = ℓ n)
    (hnd : (msgs n).Nodup) (hlt : 2 ^ ℓ n < (msgs n).length)
    (hvalid : ∀ m ∈ msgs n, leafSpace n m = true) (r : Resource)
    (hadmit : Within n r (collisionToBindingAdversary H (bruteForceCollisionFinder H msgs)))
    (hlt1 : ε n r < 1) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval (merkleBindingGame H leafSpace A m)) Within ε := by
  intro hbind
  have hcr := succWithin_collisionGame_of_merkleBinding hbind
    (CRWithin := fun m r' B => Within m r' (collisionToBindingAdversary H B))
    (fun _ r' => r') fun _ _ _ h => h
  exact not_succWithin_collisionGame_of_bruteForce n hlen hnd hlt hvalid r hadmit hlt1 hcr

/-- Birthday impossibility: if `100 * 2 ^ ℓ n ≤ 2 ^ msgLen n` and `Within n r` admits the
birthday depth-`0` binding adversary, then `Game.SuccWithin` fails for any `ε n r < 1 / 2`. -/
theorem not_succWithin_merkleBindingGame_of_birthday {Resource : Type*}
    {H : List Bool → List Bool → List Bool} {leafSpace : ℕ → List Bool → Bool} {ℓ msgLen : ℕ → ℕ}
    {Within : ℕ → Resource → MerkleBindingAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (hlen : ∀ k, k.length = n → ∀ m, m.length = msgLen n → (H k m).length = ℓ n)
    (hvalid : ∀ m, m.length = msgLen n → leafSpace n m = true)
    (hM : 100 * 2 ^ ℓ n ≤ 2 ^ msgLen n) (r : Resource)
    (hadmit : Within n r (collisionToBindingAdversary H
      (birthdayCollisionFinder H msgLen fun m => ⌈2 * Real.sqrt ((2 ^ ℓ m : ℕ) : ℝ)⌉₊ + 1)))
    (hlthalf : ε n r < 1 / 2) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval (merkleBindingGame H leafSpace A m)) Within ε := by
  intro hbind
  have hcr := succWithin_collisionGame_of_merkleBinding hbind
    (CRWithin := fun m r' B => Within m r' (collisionToBindingAdversary H B))
    (fun _ r' => r') fun _ _ _ h => h
  exact not_succWithin_collisionGame_of_birthday n hlen hvalid hM r hadmit hlthalf hcr

/-! ### Conditional Theorem 8.8 reduction step in `Game.SuccWithin` -/

/-- **Conditional algebraic step, not the cited theorem** (a step of [BonehShoup2023], Section
8.9.1, Attack Game 8.2 and Theorem 8.8, p. 324; open `#5285`). It lifts
`succProbability_merkleBindingGame_le` to `Game.SuccWithin`, assumes the class map `hwithin` from
`BindingWithin` into `CRWithin`, and carries no machine halting-time or finite-control
description-size certificate for `merkleCollisionFinder`.

Over arbitrary resource predicates `{BindingWithin}` and `{CRWithin}`: if `H` satisfies concrete
collision resistance `ε_cr` on `merkleHashDomain leafSpace` under `CRWithin`, outputs
`k.length`-bit digests, and `merkleCollisionFinder H` maps `BindingWithin n r` into
`CRWithin n (mapRes n r)`, then `merkleBindingGame H leafSpace` satisfies `Game.SuccWithin` with
bound `ε_cr n (mapRes n r)`. The loss is `1` by `succProbability_merkleBindingGame_le`;
instantiating with size-unbounded computational predicates does not yield an asymptotic reduction
(`#5285`). -/
theorem succWithin_merkleBindingGame_of_reduction_within
    {BindingResource CRResource : Type*}
    {H : List Bool → List Bool → List Bool} {leafSpace : ℕ → List Bool → Bool}
    (hlen : ∀ k x, (H k x).length = k.length)
    {BindingWithin : ℕ → BindingResource → MerkleBindingAdversary → Prop}
    {CRWithin : ℕ → CRResource → CollisionFinder → Prop}
    {ε_cr : ℕ → CRResource → ℝ≥0}
    (hCR : Game.SuccWithin (fun B n =>
      ProbComp.eval (collisionGame H (merkleHashDomain leafSpace) B n)) CRWithin ε_cr)
    (mapRes : ℕ → BindingResource → CRResource)
    (hwithin : ∀ n r adversary, BindingWithin n r adversary →
      CRWithin n (mapRes n r) (merkleCollisionFinder H adversary)) :
    Game.SuccWithin (fun A n => ProbComp.eval (merkleBindingGame H leafSpace A n))
      BindingWithin (fun n r => ε_cr n (mapRes n r)) := by
  simpa only [one_mul, add_zero] using
    Game.SuccWithin.of_reduction hCR (merkleCollisionFinder H) mapRes
      (fun _ _ => 1) (fun _ _ => 0) hwithin fun n _ adversary _ => by
        simpa only [one_mul, add_zero] using succProbability_merkleBindingGame_le hlen adversary n

end Cslib.Crypto
