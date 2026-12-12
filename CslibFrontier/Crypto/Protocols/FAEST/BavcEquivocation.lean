/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.FAEST.BavcVole
public import CslibFrontier.Probability.HashFamily
import CslibFrontier.Probability.HashFamily.Collisions

/-!
# Deterministic Sequential-Fold Collision Extraction and OneTree Opening Consistency

Complements `CslibFrontier.Crypto.Protocols.FAEST.BavcVole` with deterministic algebraic and
collision-disjunction helpers toward #4987:

1. **Sequential-fold collision extraction** (`bavcFoldComPoly`, `IsFoldTraceCollision`,
   `findFoldHashCollision`): for an abstract sequential left-fold combiner `combine : D → C → D`,
   an `O(n)` accumulator scan extracts an explicit trace-restricted colliding input pair whenever
   two distinct commitment tables yield the same digest.
2. **Two-level OneTree opening consistency** (`multiTreeBavcRootExact`, `OneTreeOpening`,
   `oneTreeOpeningComs`, `oneTreeBavc_opening_collision_or_agree`): two syntactic OneTree openings
   sharing the same sequential-fold root digest either agree on every shared non-challenged
   reconstructed leaf seed or witness a fold-trace collision in `combineRoot`/`combineTree` or a
   salted leaf-commitment collision in `leafCommit`.
3. **Linear `voleHashCore` image and pairwise universal-hash collision corollary**
   (`voleHashCore_multiTreeMalicious_eq`, `effectiveWitnessRow_pairwise_collision_le`): lifts
   `multiTreeMaliciousCorrelation_valid` through `voleHashCore` linearity and bounds pairwise
   universal-hash collisions on `effectiveWitnessRow` via
   `Cslib.Probability.IsUniversalHash.toOuterMeasure_not_injOn_le`.
4. **Deterministic opening-view co-path localization** (`oneTreeOpeningView`,
   `oneTreeOpeningView_eq_of_copath_agree`): `oneTreeOpeningView` depends solely on `copathVal`
   values on `copathSiblings` (independent of marked/challenged nodes).

## Scope and Abstractions

This module proves deterministic collision-disjunction lemmas and an abstract universal-hash union
bound — NOT computational or game-based binding/hiding security (no `IsPPT`, adversary game, or
computational PRG/RO assumptions). In particular:
* `multiTreeBavcRootExact` models tree/root hashing via a sequential left fold `bavcFoldComPoly`
  rather than single multi-input `H₁` calls, and `oneTreeOpeningComs` takes an abstract
  `leafCommit salt i j sd` rather than joint `(sd, com)` derivation with tweak `i + L - 1`.
* `OneTreeOpening` is a syntactic opening record without embedding
  `tOpenAccepted p op.iDelta = true`.
* `effectiveWitnessRow_pairwise_collision_le` bounds pairwise collisions of an abstract
  `ε`-universal hash on per-tree `effectiveWitnessRow` values (whereas full FAEST v2.0 checks the
  linear `VOLEHash` relation across verifier columns `Q` and `ũ`).

## Main definitions

* `Cslib.Crypto.FAEST.bavcFoldComPoly`, `Cslib.Crypto.FAEST.bavcFoldPrefix`,
  `Cslib.Crypto.FAEST.bavcFoldStepPair`, `Cslib.Crypto.FAEST.IsFoldTraceCollision`,
  `Cslib.Crypto.FAEST.findFoldHashCollision`, `Cslib.Crypto.FAEST.IsSaltedLeafCommitCollision`:
  trace-restricted sequential-fold collision predicates and `O(n)` collision extractor.
* `Cslib.Crypto.FAEST.BavcDigest`, `Cslib.Crypto.FAEST.BavcLeafCom`,
  `Cslib.Crypto.FAEST.BavcLeafSeed`, `Cslib.Crypto.FAEST.BavcLeafSalt`: FAEST v2.0 `2λ`-bit digest,
  `3λ`/`2λ`-bit leaf commitment, `λ`-bit seed, and `128`-bit (`16`-byte) salt bit-widths.
* `Cslib.Crypto.FAEST.multiTreeBavcRootExact`, `Cslib.Crypto.FAEST.OneTreeOpening`,
  `Cslib.Crypto.FAEST.oneTreeOpeningComs`, `Cslib.Crypto.FAEST.oneTreeOpeningView`: two-level
  sequential-fold commitment root, syntactic OneTree opening record, and verifier opening view.

## Main results

* `Cslib.Crypto.FAEST.findFoldHashCollision_some_of_ne_eq`,
  `Cslib.Crypto.FAEST.bavcFoldComPoly_collision_of_ne_eq`,
  `Cslib.Crypto.FAEST.multiTreeBavcRootExact_collision_of_ne_eq`: deterministic `O(n)` fold-trace
  collision extraction.
* `Cslib.Crypto.FAEST.oneTreeBavc_opening_collision_or_agree`: deterministic OneTree opening
  collision-or-agreement disjunction.
* `Cslib.Crypto.FAEST.voleHashCore_multiTreeMalicious_eq`,
  `Cslib.Crypto.FAEST.effectiveWitnessRow_pairwise_collision_le`: linear `voleHashCore` identity on
  malicious-correction VOLE columns and abstract pairwise universal-hash collision bound.
* `Cslib.Crypto.FAEST.oneTreeOpeningView_eq_of_copath_agree`: deterministic co-path localization of
  `oneTreeOpeningView`.

## References

* [C. Baum et al., *FAEST v2: Algorithm Specifications*][BaumEtAl2025FAEST] (locator not verified).
* `CslibFrontier.Crypto.Protocols.FAEST.BavcVole`, `CslibFrontier.Crypto.Protocols.FAEST.VoleHash`,
  `CslibFrontier.Probability.HashFamily.Collisions`.
-/

public section

namespace Cslib.Crypto.FAEST

open Finset Cslib Cslib.Probability Cslib.Crypto.Protocols.VOLE
open scoped ENNReal

/-! ### 1. Deterministic Sequential-Fold Collision Extraction and OneTree Opening Consistency -/

/-- Polymorphic sequential left-fold accumulator over `Fin n` leaf commitments `C` with digest `D`.
-/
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

/-- Identical commitment tables never satisfy `IsFoldTraceCollision`, even for constant combiners.
-/
theorem not_isFoldTraceCollision_self {D C : Type} {n : ℕ} (combine : D → C → D) (iv : D)
    (coms : Fin n → C) :
    ¬ IsFoldTraceCollision combine iv coms coms := by
  rintro ⟨_, hne, _⟩
  exact hne rfl

/-- Opening-pinned collision witness predicate for salted leaf commitment derivation
`leafCommit salt treeIdx leafIdx seed = com` on `salt` and actual seed pair `seedPair x` guarded
by `active x`. False whenever `seedPair` pairs identical seeds. -/
@[expose] def IsSaltedLeafCommitCollision {Salt Node Com ι : Type}
    (leafCommit : Salt → ℕ → ℕ → Node → Com) (salt : Salt) (active : ι → Prop)
    (treeIdx leafIdx : ι → ℕ) (seedPair : ι → Node × Node) : Prop :=
  ∃ x : ι, active x ∧
    (seedPair x).1 ≠ (seedPair x).2 ∧
    leafCommit salt (treeIdx x) (leafIdx x) (seedPair x).1 =
      leafCommit salt (treeIdx x) (leafIdx x) (seedPair x).2

/-- Identical reconstructed seed pairs never satisfy `IsSaltedLeafCommitCollision`. -/
theorem not_isSaltedLeafCommitCollision_self {Salt Node Com ι : Type}
    (leafCommit : Salt → ℕ → ℕ → Node → Com) (salt : Salt) (active : ι → Prop)
    (treeIdx leafIdx : ι → ℕ) (seed : ι → Node) :
    ¬ IsSaltedLeafCommitCollision leafCommit salt active treeIdx leafIdx
      (fun x => (seed x, seed x)) := by
  rintro ⟨_, _, hne, _⟩
  exact hne rfl

/-- FAEST v2.0 BAVC digest width `2λ` bits (`256b` for FAEST-128s, `512b` for FAEST-256s). -/
abbrev BavcDigest (p : FaestBavcParams) : Type := BitVec (2 * p.lambdaBits)

/-- FAEST v2.0 BAVC leaf commitment width `8 * comBytes` bits (`384b`/`768b` standard or `2λ` EM).
-/
abbrev BavcLeafCom (p : FaestBavcParams) : Type := BitVec (8 * p.comBytes)

/-- FAEST v2.0 BAVC node/leaf seed width `λ` bits (`128b` / `256b`). -/
abbrev BavcLeafSeed (p : FaestBavcParams) : Type := BitVec p.lambdaBits

/-- FAEST v2.0 `128`-bit (`16`-byte) commitment salt/iv width matching `expectedSigBytes`. -/
abbrev BavcLeafSalt : Type := BitVec 128

private theorem bavcFoldPrefix_succ_of_lt {D C : Type} {n : ℕ} (combine : D → C → D) (iv : D)
    (coms : Fin n → C) {k : ℕ} (hk : k < n) :
    bavcFoldPrefix combine iv coms (k + 1) =
      combine (bavcFoldPrefix combine iv coms k) (coms ⟨k, hk⟩) := by
  dsimp only [bavcFoldPrefix]
  rw [dite_eq_left hk]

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
    rw [bavcFoldPrefix_succ_of_lt combine iv coms hk1, Fin.foldl_succ_last, ih (Nat.le_of_lt hk1)]
    rfl

private def findFoldHashCollisionAux {D C : Type} [DecidableEq D] [DecidableEq C] {n : ℕ}
    (combine : D → C → D) (coms₁ coms₂ : Fin n → C) :
    ℕ → ℕ → D → D → Option ((D × C) × (D × C))
  | 0, _, _, _ => none
  | rem + 1, k, acc₁, acc₂ =>
    if hk : k < n then
      let p₁ : D × C := (acc₁, coms₁ ⟨k, hk⟩)
      let p₂ : D × C := (acc₂, coms₂ ⟨k, hk⟩)
      if p₁ ≠ p₂ ∧ combine p₁.1 p₁.2 = combine p₂.1 p₂.2 then
        some (p₁, p₂)
      else
        findFoldHashCollisionAux combine coms₁ coms₂ rem (k + 1)
          (combine acc₁ (coms₁ ⟨k, hk⟩)) (combine acc₂ (coms₂ ⟨k, hk⟩))
    else
      none

/-- Computable `O(n)` fold-trace collision finder returning an explicit colliding pair
`(p₁, p₂) : (D × C) × (D × C)` from the execution traces of `coms₁` and `coms₂`. -/
def findFoldHashCollision {D C : Type} [DecidableEq D] [DecidableEq C] {n : ℕ}
    (combine : D → C → D) (iv : D) (coms₁ coms₂ : Fin n → C) :
    Option ((D × C) × (D × C)) :=
  findFoldHashCollisionAux combine coms₁ coms₂ n 0 iv iv

private theorem findFoldHashCollisionAux_spec {D C : Type} [DecidableEq D] [DecidableEq C] {n : ℕ}
    (combine : D → C → D) (iv : D) (coms₁ coms₂ : Fin n → C)
    (heq : bavcFoldPrefix combine iv coms₁ n = bavcFoldPrefix combine iv coms₂ n) :
    ∀ (rem k : ℕ) (acc₁ acc₂ : D),
      k + rem = n →
      acc₁ = bavcFoldPrefix combine iv coms₁ k →
      acc₂ = bavcFoldPrefix combine iv coms₂ k →
      (acc₁ ≠ acc₂ ∨ ∃ j : Fin n, k ≤ j.val ∧ coms₁ j ≠ coms₂ j) →
      ∃ p₁ p₂ : D × C,
        findFoldHashCollisionAux combine coms₁ coms₂ rem k acc₁ acc₂ = some (p₁, p₂) ∧
        p₁ ≠ p₂ ∧ combine p₁.1 p₁.2 = combine p₂.1 p₂.2 ∧
        ∃ j : Fin n,
          p₁ = bavcFoldStepPair combine iv coms₁ j ∧ p₂ = bavcFoldStepPair combine iv coms₂ j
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
    · refine ⟨p₁, p₂, ?_, hcol.1, hcol.2, j₀, ?_, ?_⟩
      · dsimp only [findFoldHashCollisionAux]
        rw [dite_eq_left hk, ite_eq_left hcol]
      · simp only [p₁, bavcFoldStepPair, hacc₁, j₀]
      · simp only [p₂, bavcFoldStepPair, hacc₂, j₀]
    · have hdiff' : combine acc₁ (coms₁ j₀) ≠ combine acc₂ (coms₂ j₀) ∨
          ∃ j : Fin n, k + 1 ≤ j.val ∧ coms₁ j ≠ coms₂ j := by
        by_cases hpeq : p₁ = p₂
        · right
          rcases hdiff with hne | ⟨j, hkj, hjne⟩
          · exact False.elim (hne (congrArg Prod.fst hpeq))
          · have hneq : j.val ≠ k := fun h => hjne ((Fin.ext h : j = j₀) ▸ congrArg Prod.snd hpeq)
            exact ⟨j, by omega, hjne⟩
        · exact Or.inl fun hcomb => hcol ⟨hpeq, hcomb⟩
      obtain ⟨q₁, q₂, hsome, hrest⟩ := findFoldHashCollisionAux_spec combine iv coms₁ coms₂ heq
        rem (k + 1) (combine acc₁ (coms₁ j₀)) (combine acc₂ (coms₂ j₀)) (by omega)
        (by rw [bavcFoldPrefix_succ_of_lt _ _ _ hk, hacc₁])
        (by rw [bavcFoldPrefix_succ_of_lt _ _ _ hk, hacc₂]) hdiff'
      refine ⟨q₁, q₂, ?_, hrest⟩
      dsimp only [findFoldHashCollisionAux]
      rw [dite_eq_left hk, ite_eq_right hcol]
      exact hsome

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
    rw [bavcFoldPrefix_eq_foldl _ _ _ n le_rfl, bavcFoldPrefix_eq_foldl _ _ _ n le_rfl]
    exact heq
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  exact findFoldHashCollisionAux_spec combine iv coms₁ coms₂ heq' n 0 iv iv (Nat.zero_add n)
    rfl rfl (Or.inr ⟨j, Nat.zero_le _, hj⟩)

/-- Deterministic trace-collision disjunction for `bavcFoldComPoly`: two distinct commitment tables
sharing a folded digest yield an `IsFoldTraceCollision` witness. -/
theorem bavcFoldComPoly_collision_of_ne_eq {D C : Type} {n : ℕ}
    (combine : D → C → D) (iv : D) (coms₁ coms₂ : Fin n → C) (hne : coms₁ ≠ coms₂)
    (heq : bavcFoldComPoly combine iv coms₁ = bavcFoldComPoly combine iv coms₂) :
    IsFoldTraceCollision combine iv coms₁ coms₂ := by
  classical
  obtain ⟨_, _, _, hpne, hpcomb, j, rfl, rfl⟩ :=
    findFoldHashCollision_some_of_ne_eq combine iv coms₁ coms₂ hne heq
  exact ⟨j, hpne, hpcomb⟩

/-- Two-level sequential-fold `τ`-tree BAVC root hash over `BavcDigest p` (`2λ` bits) and
`BavcLeafCom p` (`3λ` or `2λ` bits). -/
@[expose] def multiTreeBavcRootExact (p : FaestBavcParams)
    (combineRoot : BavcDigest p → BavcDigest p → BavcDigest p)
    (combineTree : BavcDigest p → BavcLeafCom p → BavcDigest p)
    (ivRoot : BavcDigest p) (ivTree : Fin p.tau → BavcDigest p)
    (coms : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BavcLeafCom p) : BavcDigest p :=
  bavcFoldComPoly combineRoot ivRoot fun i => bavcFoldComPoly combineTree (ivTree i) (coms i)

/-- Deterministic two-level sequential-fold collision disjunction: two distinct commitment tables
sharing a `2λ`-bit `multiTreeBavcRootExact` yield an `IsFoldTraceCollision` in either `combineRoot`
or `combineTree`. -/
theorem multiTreeBavcRootExact_collision_of_ne_eq (p : FaestBavcParams)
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
    exact ⟨i, bavcFoldComPoly_collision_of_ne_eq combineTree (ivTree i) (coms₁ i) (coms₂ i) hi
      (congrFun hroots i)⟩
  · left
    exact bavcFoldComPoly_collision_of_ne_eq combineRoot ivRoot h1 h2 hroots heq

/-- Syntactic OneTree BAVC opening payload for challenge `iDelta`: co-path node seeds plus one
`hiddenCom i` per challenged leaf `iDelta i` (does not embed `tOpenAccepted p iDelta = true`). -/
structure OneTreeOpening (p : FaestBavcParams) where
  /-- Decoded non-grinding leaf indices `iDelta : ∀ i < τ, Fin (2 ^ d_i)`. -/
  iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)
  /-- Co-path node seeds supplying every node in `copathSiblings L (M(iDelta))`. -/
  copathVal : Fin (2 * p.totalLeavesL - 1) → BavcLeafSeed p
  /-- Submitted leaf commitments at the `τ` unopened positions `iDelta i`. -/
  hiddenCom : Fin p.tau → BavcLeafCom p

/-- Leaf-commitment table reconstructed by the verifier from a `OneTreeOpening` under abstract
`leafCommit salt i j sd`. -/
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

/-- Deterministic OneTree opening collision-or-agreement disjunction: if two `OneTreeOpening`
payloads `op₁` and `op₂` yield the same sequential-fold `multiTreeBavcRootExact`, then either an
`IsFoldTraceCollision` exists in `combineRoot` or `combineTree`, or an
`IsSaltedLeafCommitCollision` exists in `leafCommit` at `salt`, or both openings reconstruct
identical leaf seeds at every shared non-challenged leaf `(i, j)`. -/
theorem oneTreeBavc_opening_collision_or_agree (p : FaestBavcParams)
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
    rcases multiTreeBavcRootExact_collision_of_ne_eq p combineRoot combineTree ivRoot ivTree
        (oneTreeOpeningComs p expand leafCommit salt op₁)
        (oneTreeOpeningComs p expand leafCommit salt op₂) hneComs hroot with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)

/-! ### 2. Linear `voleHashCore` Image and Pairwise Universal-Hash Corollary -/

/-- Applying `voleHashCore` to the verifier's arbitrary-correction VOLE column `q_{i,j}` preserves
the linear IT-MAC identity against `effectiveWitnessRow p rows c i`. -/
theorem voleHashCore_multiTreeMalicious_eq
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    {w₁ w₂ outLen : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B) (key : VoleHashKey F₁ F₂)
    (p : FaestBavcParams)
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen)
    (c : Fin p.tau → BitString outLen) (i : Fin p.tau)
    (delta : Fin (2 ^ p.treeDepth i.val)) (j : Fin (p.treeDepth i.val)) :
    voleHashCore enc₁ enc₂ emb trunc key (multiTreeVerifierColMalicious p rows c i delta j) =
      (if (BitString.equivFin (p.treeDepth i.val)).symm delta j then
          voleHashCore enc₁ enc₂ emb trunc key (effectiveWitnessRow p rows c i)
        else 0) +
      voleHashCore enc₁ enc₂ emb trunc key
        ((convertExpandedRows (p.treeDepth i.val) (rows i)).columns j) :=
  voleHash_preserves_voleCorrelation enc₁ enc₂ emb trunc key
    (multiTreeMaliciousCorrelation p rows c i delta j)
    (multiTreeMaliciousCorrelation_valid p rows c i delta j)

/-- Abstract pairwise universal-hash collision corollary on `effectiveWitnessRow`: for any
`ε`-universal hash `H`, the probability that two distinct `effectiveWitnessRow` entries across
`Fin p.tau` collide under `H` is at most `p.tau.choose 2 * ε`. -/
theorem effectiveWitnessRow_pairwise_collision_le {ι Y : Type} {μ : PMF ι}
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

/-! ### 3. Deterministic OneTree Opening-View Co-Path Localization -/

/-- Verifier-visible OneTree opening view `(tOpenOk, nonChallengedSeeds)` reconstructed from the
co-path sibling table `copathVal` (omits `hiddenCom` and root digest). -/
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

/-- Deterministic co-path localization of `oneTreeOpeningView`: two co-path seed tables that agree
on `copathSiblings` produce identical `oneTreeOpeningView` outputs regardless of entries at
marked/challenged nodes. -/
theorem oneTreeOpeningView_eq_of_copath_agree (p : FaestBavcParams)
    (expand : BavcLeafSeed p → ℕ → BavcLeafSeed p × BavcLeafSeed p)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (c₁ c₂ : Fin (2 * p.totalLeavesL - 1) → BavcLeafSeed p)
    (hcop : ∀ x ∈ copathSiblings p.totalLeavesL
      (markedSet p.totalLeavesL (challengedLeafSet p iDelta)), c₁ x = c₂ x) :
    oneTreeOpeningView p expand iDelta c₁ = oneTreeOpeningView p expand iDelta c₂ := by
  have hleaves := challengedLeafSet_leaves p iDelta
  have hne := challengedLeafSet_nonempty p iDelta
  have hM := isMarkedClosure_markedSet hleaves
  dsimp only [oneTreeOpeningView]
  congr 1
  funext i j
  split_ifs with hji
  · rfl
  · congr 1
    have hnm : posInTreeFin p i j ∉ markedSet p.totalLeavesL (challengedLeafSet p iDelta) := by
      rw [hM.leafMem _ (posInTree_bounds p i j).1]
      intro hin
      obtain ⟨i', _, heq⟩ := Finset.mem_image.mp hin
      have hval : posInTree p i' (iDelta i') = posInTree p i j := congrArg Fin.val heq
      have hsig := posInTree_injective p (a₁ := ⟨i', iDelta i'⟩) (a₂ := ⟨i, j⟩) hval
      obtain ⟨rfl, hj⟩ := Sigma.ext_iff.mp hsig
      exact hji (eq_of_heq hj).symm
    exact reconstructOneTreeSeed_eq_of_copath_agree expand hM hne c₁ c₂ hcop _ hnm

-- Concrete `findFoldHashCollision` extraction witness on a colliding parity combiner over `Fin 2`.
private example :
    let combine : ℕ → ℕ → ℕ := fun acc x => (acc + x) % 2
    let c₁ : Fin 2 → ℕ := ![0, 1]
    let c₂ : Fin 2 → ℕ := ![2, 1]
    bavcFoldComPoly combine 0 c₁ = bavcFoldComPoly combine 0 c₂ ∧
    findFoldHashCollision combine 0 c₁ c₂ = some ((0, 0), (0, 2)) := by
  decide

-- Non-vacuity check: when `op₁ = op₂`, all three collision disjuncts in
-- `oneTreeBavc_opening_collision_or_agree` are provably false regardless of the combiners.
private example (p : FaestBavcParams)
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

end Cslib.Crypto.FAEST
