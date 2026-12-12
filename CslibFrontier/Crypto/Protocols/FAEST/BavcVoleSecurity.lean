/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.HashFamily
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Crypto.Protocols.FAEST.BavcVole
public import Mathlib.Data.FinEnum
import CslibFrontier.Probability.HashFamily.Collisions

/-!
# Multi-Tree BAVC Exact-Width Binding, Equivocation, Malicious `c_i`, and Ideal-Leaf Hiding

Complements `CslibFrontier.Crypto.Protocols.FAEST.BavcVole` with the security properties of
FAEST v2.0 BAVC:
1. Exact FAEST commitment widths (`BavcDigest := BitVec (2λ)` = `256b`/`512b`,
   `BavcLeafCom := BitVec (8 * comBytes)` = `384b`/`768b` standard or `2λ` EM), trace-restricted
   fold collision predicate `IsFoldTraceCollision` (false on identical inputs, hence impossible by
   pigeonhole), and computable `findFoldHashCollision` extractor over `Fin n` (given decidable
   equality, while `Prop`-level binding wrappers use classical index choice).
2. All-but-one OneTree equivocation reduction: two accepted openings for the same committed root
   must agree on all shared non-challenged reconstructed leaf seeds, or yield a fold-trace hash
   collision in `combineRoot` or `combineTree`, or a salted collision in `leafCommit`.
3. Arbitrary malicious prover correction strings `c : Fin τ → BitString outLen`, proving that
   each tree yields `q_{i,j} = (u_i ⊕ c_i) · δ_{i,j} ⊕ v_{i,j}` and that `voleHash` consistency
   forces a unified effective witness `u₀` across all `τ` trees up to `C(τ, 2) * ε_v` (via
   `Cslib.Probability.IsUniversalHash.toOuterMeasure_not_injOn_le`).
4. Ideal-leaf OneTree hiding and `T_open` independence: `reconstructOneTreeSeed` reads only
   `copathSiblings` (`∉ M`), and `tOpenAccepted` depends solely on public `iDelta`, so replacing the
   `τ` challenged leaves with independent uniform strings leaves the entire verifier opening view
   invariant even conditioned on `tOpenAccepted p iDelta = true`.

These theorems are intermediate deterministic and information-theoretic building blocks toward
#4987; computational PRG/RO hiding, AES/QuickSilver circuits, and full signature reductions remain
open under #4987.

## Main definitions

* `Cslib.Crypto.FAEST.bavcFoldComPoly`, `Cslib.Crypto.FAEST.bavcFoldPrefix`,
  `Cslib.Crypto.FAEST.bavcFoldStepPair`, `Cslib.Crypto.FAEST.IsFoldTraceCollision`,
  `Cslib.Crypto.FAEST.findFoldHashCollision`, `Cslib.Crypto.FAEST.IsSaltedLeafCommitCollision`:
  trace-restricted BAVC hash-chain binding, `O(n)` accumulator collision finder, and
  opening-pinned salted leaf-commitment collision predicate.
* `Cslib.Crypto.FAEST.BavcDigest`, `Cslib.Crypto.FAEST.BavcLeafCom`,
  `Cslib.Crypto.FAEST.BavcLeafSeed`,
  `Cslib.Crypto.FAEST.BavcLeafSalt`: exact FAEST v2.0 `2λ`-bit digest and `3λ`/`2λ`-bit leaf
  commitment bit-widths.
* `Cslib.Crypto.FAEST.multiTreeBavcRootExact`, `Cslib.Crypto.FAEST.OneTreeOpening`,
  `Cslib.Crypto.FAEST.oneTreeOpeningComs`: two-level BAVC commitment root over leaf commitment
  tables
  and over OneTree co-path openings.
* `Cslib.Crypto.FAEST.multiTreeVerifierColMalicious`, `Cslib.Crypto.FAEST.effectiveWitnessRow`,
  `Cslib.Crypto.FAEST.multiTreeMaliciousCorrelation`: arbitrary adversarial `c_i` BAVC-to-VOLE view.
* `Cslib.Crypto.FAEST.oneTreeOpeningView`: verifier-visible reconstructed non-challenged OneTree
  seeds.

## Main results

* `Cslib.Crypto.FAEST.not_isFoldTraceCollision_self`,
  `Cslib.Crypto.FAEST.not_isSaltedLeafCommitCollision_self`,
  `Cslib.Crypto.FAEST.findFoldHashCollision_some_of_ne_eq`,
  `Cslib.Crypto.FAEST.bavcFoldComPoly_binding_reduction`,
  `Cslib.Crypto.FAEST.multiTreeBavcRootExact_binding_reduction`: non-pigeonhole trace-restricted
  `2λ`/`3λ` binding and `O(n)` computable collision extraction.
* `Cslib.Crypto.FAEST.oneTreeBavc_equivocation_reduction`,
  `Cslib.Crypto.FAEST.oneTreeBavc_equivocation_reduction_self`: non-vacuous all-but-one OneTree
  equivocation reduction.
* `Cslib.Crypto.FAEST.multiTreeMaliciousCorrelation_valid`,
  `Cslib.Crypto.FAEST.multiTreeMalicious_consistent_iff`,
  `Cslib.Crypto.FAEST.multiTreeMalicious_voleHash_consistency_le`: malicious `c_i` VOLE consistency.
* `Cslib.Crypto.FAEST.reconstructOneTreeSeed_eq_of_copath_agree`,
  `Cslib.Crypto.FAEST.idealLeafOneTree_hiding_and_tOpen_indep`: ideal-leaf OneTree hiding and
  `T_open` independence.

## References

* [C. Baum et al., *FAEST v2: Algorithm Specifications*][BaumEtAl2025FAEST] (locator not verified).
* `CslibFrontier.Crypto.Protocols.FAEST.BavcVole`,
  `CslibFrontier.Probability.HashFamily.Collisions`.
-/

public section

namespace Cslib.Crypto.FAEST

open Finset Cslib Cslib.Probability Cslib.Crypto.Protocols.VOLE
open scoped ENNReal

/-! ### 1. Exact-Width (`2λ` / `3λ`) Multi-Tree BAVC Binding & OneTree Equivocation -/

/-- Polymorphic hash-chain accumulator over `Fin n` leaf commitments `C` with digest `D`. -/
@[expose] def bavcFoldComPoly {D C : Type} {n : ℕ} (combine : D → C → D) (iv : D)
    (coms : Fin n → C) : D :=
  Fin.foldl n (fun acc j => combine acc (coms j)) iv

/-- Prefix fold of `bavcFoldComPoly` over the first `min k n` commitments. -/
@[expose] def bavcFoldPrefix {D C : Type} {n : ℕ} (combine : D → C → D) (iv : D)
    (coms : Fin n → C) : ℕ → D
  | 0 => iv
  | k + 1 =>
    if hk : k < n then
      combine (bavcFoldPrefix combine iv coms k) (coms ⟨k, hk⟩)
    else
      bavcFoldPrefix combine iv coms k

/-- Exact step input pair `(prefix_digest, commitment)` fed to `combine` at step `j : Fin n`. -/
@[expose] def bavcFoldStepPair {D C : Type} {n : ℕ} (combine : D → C → D) (iv : D)
    (coms : Fin n → C) (j : Fin n) : D × C :=
  (bavcFoldPrefix combine iv coms j.val, coms j)

/-- Trace-restricted collision predicate for `bavcFoldComPoly`: there exists a step `j : Fin n`
where the actual fold traces of `coms₁` and `coms₂` feed distinct input pairs that collide under
`combine`. False whenever `coms₁ = coms₂`, so it cannot hold by pigeonhole. -/
@[expose] def IsFoldTraceCollision {D C : Type} {n : ℕ} (combine : D → C → D) (iv : D)
    (coms₁ coms₂ : Fin n → C) : Prop :=
  ∃ j : Fin n,
    bavcFoldStepPair combine iv coms₁ j ≠ bavcFoldStepPair combine iv coms₂ j ∧
    combine (bavcFoldStepPair combine iv coms₁ j).1 (bavcFoldStepPair combine iv coms₁ j).2 =
      combine (bavcFoldStepPair combine iv coms₂ j).1 (bavcFoldStepPair combine iv coms₂ j).2

/-- Non-pigeonhole sanity check: identical commitment tables never satisfy
`IsFoldTraceCollision`, even for collapsing/constant combiners `combine`. -/
theorem not_isFoldTraceCollision_self {D C : Type} {n : ℕ} (combine : D → C → D) (iv : D)
    (coms : Fin n → C) :
    ¬ IsFoldTraceCollision combine iv coms coms := by
  rintro ⟨_, hne, _⟩
  exact hne rfl

/-- Opening-pinned collision witness predicate for salted BAVC leaf commitment derivation
`leafCommit salt treeIdx leafIdx seed = com` on the concrete `salt` and actual seed pair
`seedPair x` guarded by `active x`. False whenever `seedPair` pairs identical seeds, so it
cannot hold vacuously even for a constant/collapsing `leafCommit`. -/
@[expose] def IsSaltedLeafCommitCollision {Salt Node Com ι : Type}
    (leafCommit : Salt → ℕ → ℕ → Node → Com) (salt : Salt) (active : ι → Prop)
    (treeIdx leafIdx : ι → ℕ) (seedPair : ι → Node × Node) : Prop :=
  ∃ x : ι, active x ∧
    (seedPair x).1 ≠ (seedPair x).2 ∧
    leafCommit salt (treeIdx x) (leafIdx x) (seedPair x).1 =
      leafCommit salt (treeIdx x) (leafIdx x) (seedPair x).2

/-- Non-pigeonhole sanity check: identical reconstructed seed pairs never satisfy
`IsSaltedLeafCommitCollision`, even for collapsing/constant `leafCommit`. -/
theorem not_isSaltedLeafCommitCollision_self {Salt Node Com ι : Type}
    (leafCommit : Salt → ℕ → ℕ → Node → Com) (salt : Salt) (active : ι → Prop)
    (treeIdx leafIdx : ι → ℕ) (seed : ι → Node) :
    ¬ IsSaltedLeafCommitCollision leafCommit salt active treeIdx leafIdx
      (fun x => (seed x, seed x)) := by
  rintro ⟨_, _, hne, _⟩
  exact hne rfl

/-- Exact FAEST v2.0 BAVC digest width `2λ` bits (`256b` for FAEST-128s, `512b` for FAEST-256s).
-/
abbrev BavcDigest (p : FaestBavcParams) : Type := BitVec (2 * p.lambdaBits)

/-- Exact FAEST v2.0 BAVC leaf commitment width `8 * comBytes` bits (`384b`/`768b` standard or
`2λ` for EM). -/
abbrev BavcLeafCom (p : FaestBavcParams) : Type := BitVec (8 * p.comBytes)

/-- Exact FAEST v2.0 BAVC node/leaf seed width `λ` bits (`128b` / `256b`). -/
abbrev BavcLeafSeed (p : FaestBavcParams) : Type := BitVec p.lambdaBits

/-- Exact FAEST v2.0 `256`-bit commitment salt width. -/
abbrev BavcLeafSalt : Type := BitVec 256

private theorem bavcFoldPrefix_eq_foldl {D C : Type} {n : ℕ} (combine : D → C → D) (iv : D)
    (coms : Fin n → C) :
    ∀ (m : ℕ) (hm : m ≤ n),
      bavcFoldPrefix combine iv coms m =
        Fin.foldl m (fun acc (j : Fin m) => combine acc (coms ⟨j.val, lt_of_lt_of_le j.isLt hm⟩))
          iv := by
  intro m
  induction m with
  | zero =>
    intro _
    rfl
  | succ k ih =>
    intro hk1
    have hk : k < n := hk1
    dsimp only [bavcFoldPrefix]
    simp only [hk, ↓reduceDIte, Fin.foldl_succ_last]
    congr 1
    exact ih (Nat.le_of_lt hk1)

private theorem bavcFoldPrefix_n_eq {D C : Type} {n : ℕ} (combine : D → C → D) (iv : D)
    (coms : Fin n → C) :
    bavcFoldPrefix combine iv coms n = bavcFoldComPoly combine iv coms :=
  bavcFoldPrefix_eq_foldl combine iv coms n le_rfl

/-- Linear-time forward scan over remaining steps `rem` starting at index `k`, carrying running
fold accumulators `(acc₁, acc₂)` so each step takes `O(1)` time instead of recomputing prefixes. -/
@[expose] def findFoldHashCollisionAux {D C : Type} [DecidableEq D] [DecidableEq C] {n : ℕ}
    (combine : D → C → D) (coms₁ coms₂ : Fin n → C) :
    ℕ → ℕ → D → D → Option ((D × C) × (D × C))
  | 0, _, _, _ => none
  | rem + 1, k, acc₁, acc₂ =>
    if hk : k < n then
      let j : Fin n := ⟨k, hk⟩
      let p₁ : D × C := (acc₁, coms₁ j)
      let p₂ : D × C := (acc₂, coms₂ j)
      if p₁ ≠ p₂ ∧ combine p₁.1 p₁.2 = combine p₂.1 p₂.2 then
        some (p₁, p₂)
      else
        findFoldHashCollisionAux combine coms₁ coms₂ rem (k + 1)
          (combine acc₁ (coms₁ j)) (combine acc₂ (coms₂ j))
    else
      none

/-- Computable `O(n)` fold-trace collision finder returning an explicit colliding pair
`(p₁, p₂) : (D × C) × (D × C)` from the actual execution traces of `coms₁` and `coms₂`. -/
@[expose] def findFoldHashCollision {D C : Type} [DecidableEq D] [DecidableEq C] {n : ℕ}
    (combine : D → C → D) (iv : D) (coms₁ coms₂ : Fin n → C) :
    Option ((D × C) × (D × C)) :=
  findFoldHashCollisionAux combine coms₁ coms₂ n 0 iv iv

private theorem findFoldHashCollisionAux_sound {D C : Type} [DecidableEq D] [DecidableEq C]
    {n : ℕ} (combine : D → C → D) (iv : D) (coms₁ coms₂ : Fin n → C) :
    ∀ (rem k : ℕ) (acc₁ acc₂ : D) {p₁ p₂ : D × C},
      acc₁ = bavcFoldPrefix combine iv coms₁ k →
      acc₂ = bavcFoldPrefix combine iv coms₂ k →
      findFoldHashCollisionAux combine coms₁ coms₂ rem k acc₁ acc₂ = some (p₁, p₂) →
      p₁ ≠ p₂ ∧ combine p₁.1 p₁.2 = combine p₂.1 p₂.2 ∧
        ∃ j : Fin n,
          p₁ = bavcFoldStepPair combine iv coms₁ j ∧
          p₂ = bavcFoldStepPair combine iv coms₂ j
  | 0, _, _, _, _, _, _, _, hsome => by
    dsimp only [findFoldHashCollisionAux] at hsome
    cases hsome
  | rem + 1, k, acc₁, acc₂, p₁, p₂, hacc₁, hacc₂, hsome => by
    dsimp only [findFoldHashCollisionAux] at hsome
    split_ifs at hsome with hk hcol
    · have hpair := Prod.mk.inj (Option.some.inj hsome)
      have h1 : (acc₁, coms₁ ⟨k, hk⟩) = p₁ := hpair.1
      have h2 : (acc₂, coms₂ ⟨k, hk⟩) = p₂ := hpair.2
      subst h1
      subst h2
      refine ⟨hcol.1, hcol.2, ⟨k, hk⟩, ?_, ?_⟩
      · simp only [bavcFoldStepPair, hacc₁]
      · simp only [bavcFoldStepPair, hacc₂]
    · have hnext₁ : combine acc₁ (coms₁ ⟨k, hk⟩) = bavcFoldPrefix combine iv coms₁ (k + 1) := by
        dsimp only [bavcFoldPrefix]
        rw [dite_eq_left hk, hacc₁]
      have hnext₂ : combine acc₂ (coms₂ ⟨k, hk⟩) = bavcFoldPrefix combine iv coms₂ (k + 1) := by
        dsimp only [bavcFoldPrefix]
        rw [dite_eq_left hk, hacc₂]
      exact findFoldHashCollisionAux_sound combine iv coms₁ coms₂ rem (k + 1)
        (combine acc₁ (coms₁ ⟨k, hk⟩)) (combine acc₂ (coms₂ ⟨k, hk⟩)) hnext₁ hnext₂ hsome

private theorem findFoldHashCollisionAux_isSome {D C : Type} [DecidableEq D] [DecidableEq C]
    {n : ℕ} (combine : D → C → D) (iv : D) (coms₁ coms₂ : Fin n → C)
    (heq : bavcFoldPrefix combine iv coms₁ n = bavcFoldPrefix combine iv coms₂ n) :
    ∀ (rem k : ℕ) (acc₁ acc₂ : D),
      k + rem = n →
      acc₁ = bavcFoldPrefix combine iv coms₁ k →
      acc₂ = bavcFoldPrefix combine iv coms₂ k →
      (acc₁ ≠ acc₂ ∨ ∃ j : Fin n, k ≤ j.val ∧ coms₁ j ≠ coms₂ j) →
      ∃ p₁ p₂ : D × C,
        findFoldHashCollisionAux combine coms₁ coms₂ rem k acc₁ acc₂ = some (p₁, p₂)
  | 0, k, acc₁, acc₂, hkrem, hacc₁, hacc₂, hdiff => by
    exfalso
    have hkn : k = n := by omega
    subst hkn
    rcases hdiff with hne | ⟨j, hj, _⟩
    · exact hne (hacc₁.trans (heq.trans hacc₂.symm))
    · have hjlt := j.isLt
      omega
  | rem + 1, k, acc₁, acc₂, hkrem, hacc₁, hacc₂, hdiff => by
    have hk : k < n := by omega
    let j₀ : Fin n := ⟨k, hk⟩
    let p₁ : D × C := (acc₁, coms₁ j₀)
    let p₂ : D × C := (acc₂, coms₂ j₀)
    by_cases hcol : p₁ ≠ p₂ ∧ combine p₁.1 p₁.2 = combine p₂.1 p₂.2
    · refine ⟨p₁, p₂, ?_⟩
      dsimp only [findFoldHashCollisionAux]
      rw [dite_eq_left hk, ite_eq_left hcol]
    · have hnext₁ : combine acc₁ (coms₁ j₀) = bavcFoldPrefix combine iv coms₁ (k + 1) := by
        dsimp only [bavcFoldPrefix]
        rw [dite_eq_left hk, hacc₁]
      have hnext₂ : combine acc₂ (coms₂ j₀) = bavcFoldPrefix combine iv coms₂ (k + 1) := by
        dsimp only [bavcFoldPrefix]
        rw [dite_eq_left hk, hacc₂]
      have hdiff' : combine acc₁ (coms₁ j₀) ≠ combine acc₂ (coms₂ j₀) ∨
          ∃ j : Fin n, k + 1 ≤ j.val ∧ coms₁ j ≠ coms₂ j := by
        by_cases hpeq : p₁ = p₂
        · right
          have ha : acc₁ = acc₂ := congrArg Prod.fst hpeq
          have hc : coms₁ j₀ = coms₂ j₀ := congrArg Prod.snd hpeq
          rcases hdiff with hne | ⟨j, hkj, hjne⟩
          · exact False.elim (hne ha)
          · have hneq : j.val ≠ k := fun h => hjne ((Fin.ext h : j = j₀) ▸ hc)
            exact ⟨j, by omega, hjne⟩
        · left
          intro hcomb
          exact hcol ⟨hpeq, hcomb⟩
      obtain ⟨q₁, q₂, hq⟩ := findFoldHashCollisionAux_isSome combine iv coms₁ coms₂ heq
        rem (k + 1) (combine acc₁ (coms₁ j₀)) (combine acc₂ (coms₂ j₀)) (by omega)
        hnext₁ hnext₂ hdiff'
      refine ⟨q₁, q₂, ?_⟩
      dsimp only [findFoldHashCollisionAux]
      rw [dite_eq_left hk, ite_eq_right hcol]
      exact hq

/-- Soundness and completeness of `findFoldHashCollision`: whenever `coms₁ ≠ coms₂` yield the
same folded digest, `findFoldHashCollision` returns `some (p₁, p₂)` witnessing an explicit
`IsFoldTraceCollision`. -/
theorem findFoldHashCollision_some_of_ne_eq {D C : Type} [DecidableEq D] [DecidableEq C] {n : ℕ}
    (combine : D → C → D) (iv : D) (coms₁ coms₂ : Fin n → C)
    (hne : coms₁ ≠ coms₂)
    (heq : bavcFoldComPoly combine iv coms₁ = bavcFoldComPoly combine iv coms₂) :
    ∃ p₁ p₂ : D × C,
      findFoldHashCollision combine iv coms₁ coms₂ = some (p₁, p₂) ∧
      p₁ ≠ p₂ ∧ combine p₁.1 p₁.2 = combine p₂.1 p₂.2 ∧
      ∃ j : Fin n,
        p₁ = bavcFoldStepPair combine iv coms₁ j ∧
        p₂ = bavcFoldStepPair combine iv coms₂ j := by
  have heq' : bavcFoldPrefix combine iv coms₁ n = bavcFoldPrefix combine iv coms₂ n := by
    rw [bavcFoldPrefix_n_eq, bavcFoldPrefix_n_eq]
    exact heq
  have hex : ∃ j : Fin n, 0 ≤ j.val ∧ coms₁ j ≠ coms₂ j := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    exact ⟨j, Nat.zero_le _, hj⟩
  obtain ⟨p₁, p₂, hsome⟩ :=
    findFoldHashCollisionAux_isSome combine iv coms₁ coms₂ heq' n 0 iv iv (Nat.zero_add n)
      rfl rfl (Or.inr hex)
  exact ⟨p₁, p₂, hsome, findFoldHashCollisionAux_sound combine iv coms₁ coms₂ n 0 iv iv
    rfl rfl hsome⟩

/-- `Fin n` trace-collision reduction extracting an `IsFoldTraceCollision` witness via
`findFoldHashCollision_some_of_ne_eq` from two unequal commitment tables sharing a folded digest.
-/
theorem bavcFoldComPoly_binding_reduction {D C : Type} {n : ℕ}
    (combine : D → C → D) (iv : D) (coms₁ coms₂ : Fin n → C) (hne : coms₁ ≠ coms₂)
    (heq : bavcFoldComPoly combine iv coms₁ = bavcFoldComPoly combine iv coms₂) :
    IsFoldTraceCollision combine iv coms₁ coms₂ := by
  classical
  obtain ⟨_, _, _, hpne, hpcomb, j, rfl, rfl⟩ :=
    findFoldHashCollision_some_of_ne_eq combine iv coms₁ coms₂ hne heq
  exact ⟨j, hpne, hpcomb⟩

/-- Exact-width two-level `τ`-tree BAVC root hash over `BavcDigest p` (`2λ` bits) and
`BavcLeafCom p` (`3λ` or `2λ` bits). -/
@[expose] def multiTreeBavcRootExact (p : FaestBavcParams)
    (combineRoot : BavcDigest p → BavcDigest p → BavcDigest p)
    (combineTree : BavcDigest p → BavcLeafCom p → BavcDigest p)
    (ivRoot : BavcDigest p) (ivTree : Fin p.tau → BavcDigest p)
    (coms : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BavcLeafCom p) : BavcDigest p :=
  bavcFoldComPoly combineRoot ivRoot fun i => bavcFoldComPoly combineTree (ivTree i) (coms i)

/-- **Exact-width multi-tree BAVC root binding reduction**: if two distinct commitment tables
`coms₁ ≠ coms₂` produce the same `2λ`-bit BAVC root digest, there exists a trace-restricted
collision witness (`IsFoldTraceCollision`) along the actual `combineRoot` or `combineTree` fold
traces. -/
theorem multiTreeBavcRootExact_binding_reduction (p : FaestBavcParams)
    (combineRoot : BavcDigest p → BavcDigest p → BavcDigest p)
    (combineTree : BavcDigest p → BavcLeafCom p → BavcDigest p)
    (ivRoot : BavcDigest p) (ivTree : Fin p.tau → BavcDigest p)
    (coms₁ coms₂ : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BavcLeafCom p)
    (hne : coms₁ ≠ coms₂)
    (heq : multiTreeBavcRootExact p combineRoot combineTree ivRoot ivTree coms₁ =
      multiTreeBavcRootExact p combineRoot combineTree ivRoot ivTree coms₂) :
    IsFoldTraceCollision combineRoot ivRoot
        (fun i => bavcFoldComPoly combineTree (ivTree i) (coms₁ i))
        (fun i => bavcFoldComPoly combineTree (ivTree i) (coms₂ i)) ∨
      ∃ i : Fin p.tau, IsFoldTraceCollision combineTree (ivTree i) (coms₁ i) (coms₂ i) := by
  classical
  let h1 : Fin p.tau → BavcDigest p := fun i =>
    bavcFoldComPoly combineTree (ivTree i) (coms₁ i)
  let h2 : Fin p.tau → BavcDigest p := fun i =>
    bavcFoldComPoly combineTree (ivTree i) (coms₂ i)
  by_cases hroots : h1 = h2
  · right
    have hex : ∃ i : Fin p.tau, coms₁ i ≠ coms₂ i := by
      by_contra hall
      apply hne
      funext i
      by_contra hci
      exact hall ⟨i, hci⟩
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, bavcFoldComPoly_binding_reduction combineTree (ivTree i) (coms₁ i) (coms₂ i) hi
      (congrFun hroots i)⟩
  · left
    exact bavcFoldComPoly_binding_reduction combineRoot ivRoot h1 h2 hroots heq

/-- An accepted OneTree BAVC opening for challenge `iDelta`: co-path node seeds plus one
`hiddenCom i` per challenged leaf `iDelta i`. -/
structure OneTreeOpening (p : FaestBavcParams) where
  /-- Decoded non-grinding leaf indices `iDelta : ∀ i < τ, Fin (2 ^ d_i)`. -/
  iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)
  /-- Co-path node seeds supplying every node in `copathSiblings L (M(iDelta))`. -/
  copathVal : Fin (2 * p.totalLeavesL - 1) → BavcLeafSeed p
  /-- Submitted leaf commitments at the `τ` unopened positions `iDelta i`. -/
  hiddenCom : Fin p.tau → BavcLeafCom p

/-- Leaf-commitment table reconstructed by the verifier from a `OneTreeOpening`. -/
@[expose] def oneTreeOpeningComs (p : FaestBavcParams)
    (expand : BavcLeafSeed p → ℕ → BavcLeafSeed p × BavcLeafSeed p)
    (leafCommit : BavcLeafSalt → ℕ → ℕ → BavcLeafSeed p → BavcLeafCom p)
    (salt : BavcLeafSalt) (op : OneTreeOpening p) :
    ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BavcLeafCom p :=
  let M := markedSet p.totalLeavesL (challengedLeafSet p op.iDelta)
  fun i j =>
    if j = op.iDelta i then op.hiddenCom i
    else
      let sd := reconstructOneTreeSeed expand M op.copathVal (posInTreeFin p i j)
      leafCommit salt i.val j.val sd

/-- **All-but-one OneTree equivocation reduction**: if two OneTree openings `op₁` and `op₂`
yield the exact same `2λ`-bit `multiTreeBavcRootExact`, then either a trace-restricted collision
witness (`IsFoldTraceCollision`) exists in `combineRoot` or `combineTree` along the opening fold
traces, or an opening-pinned `IsSaltedLeafCommitCollision` exists at `salt` on the actual
reconstructed seeds, or the two openings reconstruct IDENTICAL leaf seeds at EVERY shared
non-challenged leaf `(i, j)` (`j ≠ op₁.iDelta i ∧ j ≠ op₂.iDelta i`). -/
theorem oneTreeBavc_equivocation_reduction (p : FaestBavcParams)
    (expand : BavcLeafSeed p → ℕ → BavcLeafSeed p × BavcLeafSeed p)
    (leafCommit : BavcLeafSalt → ℕ → ℕ → BavcLeafSeed p → BavcLeafCom p)
    (combineRoot : BavcDigest p → BavcDigest p → BavcDigest p)
    (combineTree : BavcDigest p → BavcLeafCom p → BavcDigest p)
    (ivRoot : BavcDigest p) (ivTree : Fin p.tau → BavcDigest p)
    (salt : BavcLeafSalt) (op₁ op₂ : OneTreeOpening p)
    (hroot :
      multiTreeBavcRootExact p combineRoot combineTree ivRoot ivTree
        (oneTreeOpeningComs p expand leafCommit salt op₁) =
      multiTreeBavcRootExact p combineRoot combineTree ivRoot ivTree
        (oneTreeOpeningComs p expand leafCommit salt op₂)) :
    IsFoldTraceCollision combineRoot ivRoot
        (fun i => bavcFoldComPoly combineTree (ivTree i)
          (oneTreeOpeningComs p expand leafCommit salt op₁ i))
        (fun i => bavcFoldComPoly combineTree (ivTree i)
          (oneTreeOpeningComs p expand leafCommit salt op₂ i)) ∨
      (∃ i : Fin p.tau,
        IsFoldTraceCollision combineTree (ivTree i)
          (oneTreeOpeningComs p expand leafCommit salt op₁ i)
          (oneTreeOpeningComs p expand leafCommit salt op₂ i)) ∨
      IsSaltedLeafCommitCollision leafCommit salt
        (fun q : Σ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) =>
          q.2 ≠ op₁.iDelta q.1 ∧ q.2 ≠ op₂.iDelta q.1)
        (fun q => q.1.val) (fun q => q.2.val)
        (fun q =>
          (reconstructOneTreeSeed expand
             (markedSet p.totalLeavesL (challengedLeafSet p op₁.iDelta))
             op₁.copathVal (posInTreeFin p q.1 q.2),
           reconstructOneTreeSeed expand
             (markedSet p.totalLeavesL (challengedLeafSet p op₂.iDelta))
             op₂.copathVal (posInTreeFin p q.1 q.2))) ∨
      (∀ (i : Fin p.tau) (j : Fin (2 ^ p.treeDepth i.val)),
        j ≠ op₁.iDelta i → j ≠ op₂.iDelta i →
          reconstructOneTreeSeed expand (markedSet p.totalLeavesL (challengedLeafSet p op₁.iDelta))
            op₁.copathVal (posInTreeFin p i j) =
          reconstructOneTreeSeed expand (markedSet p.totalLeavesL (challengedLeafSet p op₂.iDelta))
            op₂.copathVal (posInTreeFin p i j)) := by
  by_cases hct : ∀ (i : Fin p.tau) (j : Fin (2 ^ p.treeDepth i.val)),
      oneTreeOpeningComs p expand leafCommit salt op₁ i j =
        oneTreeOpeningComs p expand leafCommit salt op₂ i j
  · by_cases hsd : ∀ (i : Fin p.tau) (j : Fin (2 ^ p.treeDepth i.val)),
        j ≠ op₁.iDelta i → j ≠ op₂.iDelta i →
          reconstructOneTreeSeed expand (markedSet p.totalLeavesL (challengedLeafSet p op₁.iDelta))
            op₁.copathVal (posInTreeFin p i j) =
          reconstructOneTreeSeed expand (markedSet p.totalLeavesL (challengedLeafSet p op₂.iDelta))
            op₂.copathVal (posInTreeFin p i j)
    · exact Or.inr (Or.inr (Or.inr hsd))
    · right
      right
      left
      push Not at hsd
      obtain ⟨i, j, hj1, hj2, hne⟩ := hsd
      have hceq := hct i j
      dsimp only [oneTreeOpeningComs] at hceq
      simp only [hj1, hj2, ↓reduceIte] at hceq
      exact ⟨⟨i, j⟩, ⟨hj1, hj2⟩, hne, hceq⟩
  · have hneComs : oneTreeOpeningComs p expand leafCommit salt op₁ ≠
        oneTreeOpeningComs p expand leafCommit salt op₂ :=
      fun h => hct fun i j => congrFun (congrFun h i) j
    rcases multiTreeBavcRootExact_binding_reduction p combineRoot combineTree ivRoot ivTree
        (oneTreeOpeningComs p expand leafCommit salt op₁)
        (oneTreeOpeningComs p expand leafCommit salt op₂) hneComs hroot with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)

/-- Zero-vacuity check for `oneTreeBavc_equivocation_reduction`: when `op₁ = op₂`, all three
collision disjuncts (`combineRoot`, `combineTree`, and `IsSaltedLeafCommitCollision`) are
provably false regardless of the hash/commitment functions. -/
theorem oneTreeBavc_equivocation_reduction_self (p : FaestBavcParams)
    (expand : BavcLeafSeed p → ℕ → BavcLeafSeed p × BavcLeafSeed p)
    (leafCommit : BavcLeafSalt → ℕ → ℕ → BavcLeafSeed p → BavcLeafCom p)
    (combineRoot : BavcDigest p → BavcDigest p → BavcDigest p)
    (combineTree : BavcDigest p → BavcLeafCom p → BavcDigest p)
    (ivRoot : BavcDigest p) (ivTree : Fin p.tau → BavcDigest p)
    (salt : BavcLeafSalt) (op : OneTreeOpening p) :
    ¬ IsFoldTraceCollision combineRoot ivRoot
        (fun i => bavcFoldComPoly combineTree (ivTree i)
          (oneTreeOpeningComs p expand leafCommit salt op i))
        (fun i => bavcFoldComPoly combineTree (ivTree i)
          (oneTreeOpeningComs p expand leafCommit salt op i)) ∧
      (∀ i : Fin p.tau,
        ¬ IsFoldTraceCollision combineTree (ivTree i)
          (oneTreeOpeningComs p expand leafCommit salt op i)
          (oneTreeOpeningComs p expand leafCommit salt op i)) ∧
      ¬ IsSaltedLeafCommitCollision leafCommit salt
        (fun q : Σ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) =>
          q.2 ≠ op.iDelta q.1 ∧ q.2 ≠ op.iDelta q.1)
        (fun q => q.1.val) (fun q => q.2.val)
        (fun q =>
          (reconstructOneTreeSeed expand
             (markedSet p.totalLeavesL (challengedLeafSet p op.iDelta))
             op.copathVal (posInTreeFin p q.1 q.2),
           reconstructOneTreeSeed expand
             (markedSet p.totalLeavesL (challengedLeafSet p op.iDelta))
             op.copathVal (posInTreeFin p q.1 q.2))) :=
  ⟨not_isFoldTraceCollision_self _ _ _,
   fun _ => not_isFoldTraceCollision_self _ _ _,
   not_isSaltedLeafCommitCollision_self _ _ _ _ _ _⟩

/-! ### 2. Malicious Prover Correction Strings `c_i` and `VOLEHash` Consistency -/

/-- Effective witness row induced by tree `i` under arbitrary prover-chosen correction string
`c i : BitString outLen`: `u_eff i = u_i ⊕ c_i`. -/
@[expose] def effectiveWitnessRow (p : FaestBavcParams) {outLen : ℕ}
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen)
    (c : Fin p.tau → BitString outLen) (i : Fin p.tau) : BitString outLen :=
  (convertExpandedRows (p.treeDepth i.val) (rows i)).u + c i

/-- Multi-tree verifier adjusted VOLE column under ARBITRARY prover-chosen correction strings
`c : Fin τ → BitString outLen`: `q_{i,j} = qtmp_{i,j} ⊕ δ_{i,j} · c_i`. -/
@[expose] def multiTreeVerifierColMalicious (p : FaestBavcParams) {outLen : ℕ}
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen)
    (c : Fin p.tau → BitString outLen) (i : Fin p.tau)
    (delta : Fin (2 ^ p.treeDepth i.val)) (j : Fin (p.treeDepth i.val)) : BitString outLen :=
  (convertExpandedRows (p.treeDepth i.val) (verifierRows (rows i) delta)).columns j +
    fun k => (BitString.equivFin (p.treeDepth i.val)).symm delta j * c i k

/-- Malicious-`c_i` VOLE correlation for repetition `i < τ` and level `j < d_i`, relating
verifier column `q_{i,j}` to effective witness `u_i ⊕ c_i`. -/
@[expose] def multiTreeMaliciousCorrelation (p : FaestBavcParams) {outLen : ℕ}
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen)
    (c : Fin p.tau → BitString outLen) (i : Fin p.tau)
    (delta : Fin (2 ^ p.treeDepth i.val)) (j : Fin (p.treeDepth i.val)) :
    VOLECorrelation Bool outLen where
  u := effectiveWitnessRow p rows c i
  v := (convertExpandedRows (p.treeDepth i.val) (rows i)).columns j
  delta := (BitString.equivFin (p.treeDepth i.val)).symm delta j
  w := multiTreeVerifierColMalicious p rows c i delta j

/-- **Malicious-`c_i` BAVC-to-VOLE algebraic identity**: for ANY adversarial correction vector
`c : Fin τ → BitString outLen`, `q_{i,j} = (u_i ⊕ c_i) · δ_{i,j} ⊕ v_{i,j}` holds unconditionally.
-/
theorem multiTreeMaliciousCorrelation_valid (p : FaestBavcParams) {outLen : ℕ}
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen)
    (c : Fin p.tau → BitString outLen) (i : Fin p.tau)
    (delta : Fin (2 ^ p.treeDepth i.val)) (j : Fin (p.treeDepth i.val)) :
    (multiTreeMaliciousCorrelation p rows c i delta j).Valid := by
  intro k
  have hsingle := congrFun (convertExpandedRows_correlation (rows i) delta j) k
  simp only [multiTreeMaliciousCorrelation, multiTreeVerifierColMalicious, effectiveWitnessRow,
    Pi.add_apply] at hsingle ⊢
  rw [hsingle]
  cases (convertExpandedRows (p.treeDepth i.val) (rows i)).columns j k <;>
  cases (BitString.equivFin (p.treeDepth i.val)).symm delta j <;>
  cases c i k <;>
  cases (convertExpandedRows (p.treeDepth i.val) (rows i)).u k <;> rfl

/-- All `τ` trees induce the SAME effective witness `u₀ = multiTreeU0 p rows` under arbitrary `c`
if and only if `c` equals the honest correction vector `multiTreeCorrection p rows`. -/
theorem multiTreeMalicious_consistent_iff (p : FaestBavcParams) {outLen : ℕ}
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen)
    (c : Fin p.tau → BitString outLen) :
    (∀ i : Fin p.tau, effectiveWitnessRow p rows c i = multiTreeU0 p rows) ↔
      (∀ i : Fin p.tau, c i = multiTreeCorrection p rows i) := by
  constructor
  · intro heff i
    have h0 := heff i
    dsimp only [effectiveWitnessRow] at h0
    dsimp only [multiTreeCorrection]
    have hadd := congrArg ((convertExpandedRows (p.treeDepth i.val) (rows i)).u + ·) h0
    rw [BitString.add_cancel_left, add_comm] at hadd
    exact hadd
  · intro hc i
    dsimp only [effectiveWitnessRow]
    rw [hc i]
    dsimp only [multiTreeCorrection]
    rw [add_comm (multiTreeU0 p rows)]
    exact BitString.add_cancel_left _ _

/-- **Multi-tree universal-hash consistency bound under malicious `c_i`**: if an `ε`-universal hash
family `H` checks equality of `H k (effectiveWitnessRow rows c i)` across all `i < τ`, any
inconsistency `effectiveWitnessRow rows c i ≠ effectiveWitnessRow rows c j` collides with
probability at most `τ.choose 2 * ε`. -/
theorem multiTreeMalicious_voleHash_consistency_le {ι Y : Type} {μ : PMF ι}
    {p : FaestBavcParams} {outLen : ℕ} {H : ι → BitString outLen → Y} {ε : ℝ≥0∞}
    (hU : IsUniversalHash μ H ε)
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen)
    (c : Fin p.tau → BitString outLen) :
    μ.toOuterMeasure
        {k | ∃ i j : Fin p.tau, i < j ∧
          effectiveWitnessRow p rows c i ≠ effectiveWitnessRow p rows c j ∧
          H k (effectiveWitnessRow p rows c i) = H k (effectiveWitnessRow p rows c j)} ≤
      (p.tau.choose 2 : ℝ≥0∞) * ε := by
  classical
  let f := effectiveWitnessRow p rows c
  let S : Finset (BitString outLen) := Finset.univ.image f
  have hsub : {k | ∃ i j : Fin p.tau, i < j ∧ f i ≠ f j ∧ H k (f i) = H k (f j)} ⊆
      {k | ¬ Set.InjOn (H k) S} := by
    rintro k ⟨i, j, _, hne, heq⟩ hinj
    exact hne (hinj (Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i)))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ j))) heq)
  have hcard : S.card ≤ p.tau :=
    (Finset.card_image_le).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
  refine (MeasureTheory.measure_mono hsub).trans
    ((IsUniversalHash.toOuterMeasure_not_injOn_le hU S).trans ?_)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose 2 hcard)) bot_le

/-! ### 3. Ideal-Leaf OneTree Hiding and `T_open` Independence -/

/-- **OneTree co-path localization**: for any nonempty leaf subset `S` (`hS`) and `M := markedSet`,
`reconstructOneTreeSeed` at EVERY unmarked node `α ∉ M` depends ONLY on `copathVal` values at
`copathSiblings L M` (and is completely independent of all marked/challenged nodes in `M`). -/
theorem reconstructOneTreeSeed_eq_of_copath_agree {Seed : Type} {L : ℕ}
    (expand : Seed → ℕ → Seed × Seed)
    {S : Finset (Fin (2 * L - 1))} (hS : ∀ x ∈ S, L - 1 ≤ x.val) (hne : S.Nonempty)
    (c₁ c₂ : Fin (2 * L - 1) → Seed)
    (hcop : ∀ x ∈ copathSiblings L (markedSet L S), c₁ x = c₂ x) :
    ∀ α : Fin (2 * L - 1), α ∉ markedSet L S →
      reconstructOneTreeSeed expand (markedSet L S) c₁ α =
        reconstructOneTreeSeed expand (markedSet L S) c₂ α := by
  let M := markedSet L S
  have hroot := root_mem_of_isMarkedClosure (isMarkedClosure_markedSet hS) hne
  have hstrong : ∀ (n : ℕ) (α : Fin (2 * L - 1)), α.val ≤ n → α ∉ M →
      reconstructOneTreeSeed expand M c₁ α = reconstructOneTreeSeed expand M c₂ α := by
    intro n
    induction n with
    | zero =>
      intro α hle hnm
      exfalso
      exact hnm ((Fin.ext (Nat.le_zero.mp hle) : α = ⟨0, by
        have := α.isLt
        omega⟩) ▸ hroot)
    | succ m ih =>
      intro α hle hnm
      by_cases h0 : α.val = 0
      · exfalso
        exact hnm ((Fin.ext h0 : α = ⟨0, by
          have := α.isLt
          omega⟩) ▸ hroot)
      · rw [reconstructOneTreeSeed, reconstructOneTreeSeed]
        simp only [h0, ↓reduceIte]
        by_cases hpm : oneTreeParent α ∈ M
        · simp only [hpm, ↓reduceIte]
          exact hcop α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hnm, hpm⟩)
        · simp only [hpm, ↓reduceIte]
          have hrec := ih (oneTreeParent α) (by
            dsimp only [oneTreeParent]
            omega) hpm
          rw [hrec]
  intro α hnm
  exact hstrong α.val α le_rfl hnm

/-- Verifier-visible OneTree opening view `(iDelta, tOpenOk, nonChallengedSeeds)` reconstructed
exclusively from the co-path sibling table `copathVal`. -/
@[expose] def oneTreeOpeningView (p : FaestBavcParams)
    (expand : BavcLeafSeed p → ℕ → BavcLeafSeed p × BavcLeafSeed p)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (copathVal : Fin (2 * p.totalLeavesL - 1) → BavcLeafSeed p) :
    Bool × (∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → Option (BavcLeafSeed p)) :=
  let M := markedSet p.totalLeavesL (challengedLeafSet p iDelta)
  (tOpenAccepted p iDelta,
   fun i j =>
     if j = iDelta i then none
     else some (reconstructOneTreeSeed expand M copathVal (posInTreeFin p i j)))

/-- **Ideal-leaf OneTree hiding and `T_open` independence**:
for any fixed challenge `iDelta`, any co-path seed distribution `copathDist`, and ANY distribution
`hiddenDist` over the `τ` challenged leaf seeds (`Fin τ → BavcLeafSeed p`), replacing `hiddenDist`
by independent uniform seeds leaves the verifier's entire `(tOpenAccepted, nonChallengedSeeds)`
view distribution **identically distributed** (total variation distance `0`, with zero leakage from
`tOpenAccepted p iDelta = true` because `tOpenAccepted` depends solely on `iDelta`). -/
theorem idealLeafOneTree_hiding_and_tOpen_indep (p : FaestBavcParams)
    (expand : BavcLeafSeed p → ℕ → BavcLeafSeed p × BavcLeafSeed p)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (copathDist : PMF (Fin (2 * p.totalLeavesL - 1) → BavcLeafSeed p))
    (hiddenDist : PMF (Fin p.tau → BavcLeafSeed p))
    (overrideHidden :
      (Fin (2 * p.totalLeavesL - 1) → BavcLeafSeed p) → (Fin p.tau → BavcLeafSeed p) →
        Fin (2 * p.totalLeavesL - 1) → BavcLeafSeed p)
    (hpres : ∀ c h (x : Fin (2 * p.totalLeavesL - 1)),
      x ∈ copathSiblings p.totalLeavesL (markedSet p.totalLeavesL (challengedLeafSet p iDelta)) →
        overrideHidden c h x = c x) :
    (do
      let c ← copathDist
      let h ← hiddenDist
      return oneTreeOpeningView p expand iDelta (overrideHidden c h)) =
    (do
      let c ← copathDist
      let h ← PMF.uniformOfFintype (Fin p.tau → BavcLeafSeed p)
      return oneTreeOpeningView p expand iDelta (overrideHidden c h)) := by
  have hleaves : ∀ x ∈ challengedLeafSet p iDelta, p.totalLeavesL - 1 ≤ x.val := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (posInTree_bounds p i (iDelta i)).1
  have hne : (challengedLeafSet p iDelta).Nonempty :=
    Finset.card_pos.mp (by rw [card_challengedLeafSet]; exact p.chal.repetitions_pos)
  have hconst : ∀ c (h : Fin p.tau → BavcLeafSeed p),
      oneTreeOpeningView p expand iDelta (overrideHidden c h) =
        oneTreeOpeningView p expand iDelta c := by
    intro c h
    dsimp only [oneTreeOpeningView]
    congr 1
    funext i j
    split_ifs with hji
    · rfl
    · congr 1
      have hnm : posInTreeFin p i j ∉
          markedSet p.totalLeavesL (challengedLeafSet p iDelta) := by
        have hM := isMarkedClosure_markedSet hleaves
        rw [hM.leafMem _ (posInTree_bounds p i j).1]
        intro hin
        obtain ⟨i', _, heq⟩ := Finset.mem_image.mp hin
        have hval : posInTree p i' (iDelta i') = posInTree p i j := congrArg Fin.val heq
        have hsig := posInTree_injective p (a₁ := ⟨i', iDelta i'⟩) (a₂ := ⟨i, j⟩) hval
        obtain ⟨rfl, hj⟩ := Sigma.ext_iff.mp hsig
        exact hji (eq_of_heq hj).symm
      exact reconstructOneTreeSeed_eq_of_copath_agree expand hleaves hne
        (overrideHidden c h) c (hpres c h) _ hnm
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, hconst]
  refine congrArg (PMF.bind copathDist) (funext fun c => ?_)
  rw [PMF.bind_const, PMF.bind_const]

-- Concrete `findFoldHashCollision` extraction witness on a colliding parity combiner over `Fin 2`.
private example :
    let combine : ℕ → ℕ → ℕ := fun acc x => (acc + x) % 2
    let c₁ : Fin 2 → ℕ := ![0, 1]
    let c₂ : Fin 2 → ℕ := ![2, 1]
    bavcFoldComPoly combine 0 c₁ = bavcFoldComPoly combine 0 c₂ ∧
    findFoldHashCollision combine 0 c₁ c₂ = some ((0, 0), (0, 2)) := by
  decide

end Cslib.Crypto.FAEST
