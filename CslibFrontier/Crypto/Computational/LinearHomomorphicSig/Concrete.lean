/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinearHomomorphicSig
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Algebraic Subspace-Auth Games and Boundary Attacks for Linearly Homomorphic Signatures

Packages deterministic algebraic properties of `Cslib.Crypto.LinearHomomorphicSig` into `0`-error
`Game.SuccWithin` bounds over arbitrary resource predicates `{Within}`, paired with probability-`1`
boundary refutations on the same games demonstrating necessity of every algebraic hypothesis:

1. **Concrete `0`-error homomorphic closure & span authentication (`lhsClosure_succWithin`):**
   combined basis signatures `combine α basisSigs` always verify on `combineVec α basisVecs` and
   their payload lies in `Submodule.span (ZMod q) (Set.range basis)`.
2. **Concrete `0`-error cross-subspace replay rejection (`lhsCrossId_succWithin`):** under
   `[∀ n, Fact (q n).Prime]`, when every supported `CrossIdInstance` satisfies `inst.sk ≠ 0` and
   nontrivial weighted tag pairing `P.pair (∑ j, inst.tv.coeff j • (P.H inst.id₂ j - P.H inst.id₁
   j)) P.g₂ ≠ 0`, verbatim replay `σ' = σ` from `id₂` under `id₁` fails with probability `0`. When
   `inst.sk • P.pair (∑ j, ...) P.g₂ = 0` (colliding identifiers, `sk = 0`, or composite-order
   zero divisors), `lhsWrongIdAttacker` wins `lhsCrossIdGame` with probability `1`.
3. **Concrete `0`-error out-of-span combine-collision separation
   (`lhsOutOfSpanCombine_succWithin`):** under `[∀ n, Fact (q n).Prime]`, left nondegeneracy
   `hnd`, and `(instDist n).support` hypotheses
   `inst.sk ≠ 0` and `LinearIndependent (ZMod (q n)) (Sum.elim P.g (P.H inst.id))`, no adversary
   can produce a valid out-of-span signature equal to `combine α basisSigs`. When either
   `inst.sk • P.pair (hashVec ...) P.g₂ = 0` (`lhsOutOfSpanZeroAttacker`) or `(g, H id)` admits an
   out-of-span `hashVec` collision (`lhsOutOfSpanCollisionAttacker`, e.g. in 1D pairing groups), the
   attacker wins `lhsOutOfSpanCombineGame` with probability `1`.

## Main definitions

* `Cslib.Crypto.LinearHomomorphicSig.Setup`: pairing parameter bundle for concrete algebraic
  linearly homomorphic signature games.
* `Cslib.Crypto.LinearHomomorphicSig.SubspaceInstance`,
  `Cslib.Crypto.LinearHomomorphicSig.CrossIdInstance`,
  `Cslib.Crypto.LinearHomomorphicSig.CombineCollisionAttempt`: named sampling and adversary
  submission records.
* `Cslib.Crypto.LinearHomomorphicSig.lhsClosureGame`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsCrossIdGame`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsOutOfSpanCombineGame`: concrete algebraic `Game`s.
* `Cslib.Crypto.LinearHomomorphicSig.lhsWrongIdAttacker`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsOutOfSpanZeroAttacker`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsOutOfSpanCollisionAttacker`: explicit probability-`1`
  boundary attackers.

## Main results

* `Cslib.Crypto.LinearHomomorphicSig.lhsClosure_succWithin`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsCrossId_succWithin`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsOutOfSpanCombine_succWithin`: `0`-error `Game.SuccWithin`
  algebraic separation bounds.
* `Cslib.Crypto.LinearHomomorphicSig.succProbability_lhsCrossIdGame_wrongId_eq_one`,
  `Cslib.Crypto.LinearHomomorphicSig.not_lhsCrossId_succWithin_of_admits`,
  `Cslib.Crypto.LinearHomomorphicSig.succProbability_lhsOutOfSpanCombineGame_zeroSig_eq_one`,
  `Cslib.Crypto.LinearHomomorphicSig.not_lhsOutOfSpanCombine_annihilated_succWithin_of_admits`,
  `Cslib.Crypto.LinearHomomorphicSig.succProbability_lhsOutOfSpanCombineGame_collision_eq_one`,
  `Cslib.Crypto.LinearHomomorphicSig.not_lhsOutOfSpanCombine_collision_succWithin_of_admits`:
  probability-`1` boundary equalities and `Game.SuccWithin` refutations over admitting `{Within}`.

## Scope

This module packages **deterministic algebraic properties** of `Cslib.Crypto.LinearHomomorphicSig`
into `Game.SuccWithin`; it does **not** prove computational BFKW09 subspace unforgeability
(co-CDH in the random oracle model; tracked under `#4088`, `#5285`, `#11047`). In particular:

* `lhsCrossIdGame` restricts only **verbatim signature replay** (`σ' = σ`), not forging a fresh
  signature `σ'` under `id₁`.
* `lhsOutOfSpanCombineGame` restricts only **literal combine collisions** (`res.sig = combine
  res.coeff basisSigs`) and relies on `LinearIndependent (ZMod (q n)) (Sum.elim P.g (P.H id))`,
  which requires `dim G₁ ≥ d + m` and fails in 1-dimensional cyclic pairing groups.
* `instDist` and `Within` are unconstrained parameters; fixed-instance distributions or
  non-size-bounded machine classes collapse asymptotic `Game.SuccWithin` bounds (`#5285`).

## References

* D. Boneh, D. Freeman, J. Katz, and B. Waters, *Signing a Linear Subspace: Signature Schemes for
  Network Coding*, PKC 2009.
-/

public section

namespace Cslib.Crypto.LinearHomomorphicSig

open Cslib.Probability
open scoped NNReal

/-! ### Pairing setup and named instance records -/

/-- Pairing setup for concrete algebraic games over `Cslib.Crypto.LinearHomomorphicSig`. -/
structure Setup (q d m : ℕ) (Id : Type) where
  /-- Signature group. -/
  G₁ : Type
  /-- Verification-key group. -/
  G₂ : Type
  /-- Pairing target group. -/
  GT : Type
  [instAdd₁ : AddCommGroup G₁]
  [instAdd₂ : AddCommGroup G₂]
  [instAddT : AddCommGroup GT]
  [instMod₁ : Module (ZMod q) G₁]
  [instMod₂ : Module (ZMod q) G₂]
  [instModT : Module (ZMod q) GT]
  /-- Scheme public parameters `(g, g₂, pair, H)`. -/
  params : Params G₁ G₂ GT q d m Id

attribute [instance] Setup.instAdd₁ Setup.instAdd₂ Setup.instAddT Setup.instMod₁
  Setup.instMod₂ Setup.instModT

/-- Sampling instance for basis-subspace games: secret key, subspace identifier, and `m` basis
payload vectors in `(ZMod q)^d`. -/
structure SubspaceInstance (q d m : ℕ) (Id : Type) where
  /-- Signing secret key `sk : ZMod q`. -/
  sk : ZMod q
  /-- Subspace / file identifier. -/
  id : Id
  /-- Basis of `m` payload vectors in `(ZMod q)^d`. -/
  basis : Fin m → Fin d → ZMod q

/-- Sampling instance for cross-subspace replay games: secret key, target identifier `id₁`, source
identifier `id₂`, and augmented packet vector `tv`. -/
structure CrossIdInstance (q d m : ℕ) (Id : Type) where
  /-- Signing secret key `sk : ZMod q`. -/
  sk : ZMod q
  /-- Target subspace identifier tested for replay rejection. -/
  id₁ : Id
  /-- Source subspace identifier under which `tv` is honestly signed. -/
  id₂ : Id
  /-- Augmented packet vector signed under `id₂`. -/
  tv : TaggedVec q d m

/-- Submission returned by `OutOfSpanCombineAdversary`, bundling a candidate tagged vector `tv`,
combining coefficients `coeff`, and signature `sig`. -/
structure CombineCollisionAttempt (q d m : ℕ) (G₁ : Type) where
  /-- Candidate augmented packet `(w, α')`. -/
  tv : TaggedVec q d m
  /-- Combining coefficients `α` for honest basis signatures. -/
  coeff : Fin m → ZMod q
  /-- Candidate signature claimed to verify for `tv` and equal `combine coeff basisSigs`. -/
  sig : G₁

/-! ### Homomorphic closure, cross-subspace replay, and out-of-span combine games -/

/-- Adversary family choosing combining coefficients `α : Fin m → ZMod q` given `(pk, id,
basis, basisSigs)`. -/
abbrev ClosureAdversary {q d m : ℕ → ℕ} {Id : ℕ → Type} (S : ∀ n, Setup (q n) (d n) (m n) (Id n)) :
    Type :=
  ∀ n, (S n).G₂ → Id n → (Fin (m n) → Fin (d n) → ZMod (q n)) → (Fin (m n) → (S n).G₁) →
    ProbComp (Fin (m n) → ZMod (q n))

/-- Concrete homomorphic-closure & span-membership failure game: adversary wins iff combining
honest basis signatures fails `Verify` or yields a payload outside `span basis`. -/
@[expose] noncomputable def lhsClosureGame {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (SubspaceInstance (q n) (d n) (m n) (Id n)))
    (A : ClosureAdversary S) (n : ℕ) : Game :=
  (instDist n).bind fun inst =>
    let pk := pkGen (S n).params inst.sk
    let basisVecs := fun j : Fin (m n) => ⟨inst.basis j, Pi.single j 1⟩
    let basisSigs := fun j : Fin (m n) => signBasis (S n).params inst.sk inst.id inst.basis j
    (ProbComp.eval (A n pk inst.id inst.basis basisSigs)).map fun α =>
      let tv := combineVec α basisVecs
      let σ := combine α basisSigs
      @decide (¬ Verify (S n).params pk inst.id tv σ ∨
        tv.data ∉ Submodule.span (ZMod (q n)) (Set.range inst.basis))
        (Classical.propDecidable _)

/-- `0`-error homomorphic closure and span containment (`Game.SuccWithin`) over arbitrary
resource predicates `{Within}`. -/
theorem lhsClosure_succWithin {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (SubspaceInstance (q n) (d n) (m n) (Id n)))
    {Resource : Type*} (Within : ℕ → Resource → ClosureAdversary S → Prop) :
    Game.SuccWithin (lhsClosureGame S instDist) Within (fun _ _ => 0) := by
  intro n _ A _
  have hpure : lhsClosureGame S instDist A n = PMF.pure false := by
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun inst _ => ?_
    rw [Cslib.Probability.PMF.map_eq_pure_iff]
    intro α _
    have hv : Verify (S n).params (pkGen (S n).params inst.sk) inst.id
        (combineVec α (fun j : Fin (m n) => ⟨inst.basis j, Pi.single j 1⟩))
        (combine α (fun j : Fin (m n) =>
          signBasis (S n).params inst.sk inst.id inst.basis j)) := by
      rw [combineVec_basis]
      exact verify_combine_signBasis (S n).params inst.sk inst.id inst.basis α
    have hmem := data_mem_span_of_combine_basis α inst.basis
    exact @decide_eq_false _ (Classical.propDecidable _)
      (not_or.mpr ⟨not_not.mpr hv, not_not.mpr hmem⟩)
  simp [Game.succProbability, hpure]

/-- Adversary family attempting verbatim cross-subspace signature replay from `id₂` to `id₁`. -/
abbrev CrossIdAdversary {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n)) : Type :=
  ∀ n, (S n).G₂ → Id n → Id n → TaggedVec (q n) (d n) (m n) → (S n).G₁ → ProbComp (S n).G₁

/-- Concrete cross-subspace verbatim-replay game: given `(pk, id₁, id₂, tv, σ)` where `σ` verifies
under `id₂`, adversary outputs `σ'` and wins iff `σ' = σ` and `σ'` verifies under `id₁`. -/
@[expose] noncomputable def lhsCrossIdGame {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (CrossIdInstance (q n) (d n) (m n) (Id n)))
    (A : CrossIdAdversary S) (n : ℕ) : Game :=
  (instDist n).bind fun inst =>
    let pk := pkGen (S n).params inst.sk
    let σ := sign (S n).params inst.sk inst.id₂ inst.tv
    (ProbComp.eval (A n pk inst.id₁ inst.id₂ inst.tv σ)).map fun σ' =>
      @decide (σ' = σ ∧ Verify (S n).params pk inst.id₁ inst.tv σ')
        (Classical.propDecidable _)

/-- `0`-error cross-subspace verbatim-replay rejection (`Game.SuccWithin`) over arbitrary `{Within}`
when `[∀ n, Fact (q n).Prime]` and every supported `CrossIdInstance` satisfies `inst.sk ≠ 0` and
nontrivial weighted tag pairing `P.pair (∑ j, inst.tv.coeff j • (P.H inst.id₂ j - P.H inst.id₁
j)) P.g₂ ≠ 0`. -/
theorem lhsCrossId_succWithin {q d m : ℕ → ℕ} {Id : ℕ → Type} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (CrossIdInstance (q n) (d n) (m n) (Id n)))
    {Resource : Type*} (Within : ℕ → Resource → CrossIdAdversary S → Prop)
    (hsk : ∀ n, ∀ inst ∈ (instDist n).support, inst.sk ≠ 0)
    (hpair : ∀ n, ∀ inst ∈ (instDist n).support,
      (S n).params.pair
        (∑ j : Fin (m n), inst.tv.coeff j •
          ((S n).params.H inst.id₂ j - (S n).params.H inst.id₁ j))
        (S n).params.g₂ ≠ 0) :
    Game.SuccWithin (lhsCrossIdGame S instDist) Within (fun _ _ => 0) := by
  intro n _ A _
  have hpure : lhsCrossIdGame S instDist A n = PMF.pure false := by
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun inst hmem => ?_
    rw [Cslib.Probability.PMF.map_eq_pure_iff]
    intro σ' _
    refine @decide_eq_false _ (Classical.propDecidable _) ?_
    rintro ⟨rfl, h₁⟩
    exact not_verify_cross_id (verify_sign (S n).params inst.sk inst.id₂ inst.tv)
      (hsk n inst hmem) (hpair n inst hmem) h₁
  simp [Game.succProbability, hpure]

/-- Cross-subspace forwarding attacker returning `σ` verbatim from `id₂` to `id₁`. -/
@[expose] def lhsWrongIdAttacker {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n)) : CrossIdAdversary S :=
  fun _ _ _ _ _ σ => pure σ

/-- Whenever `inst.sk • P.pair (∑ j, inst.tv.coeff j • (P.H inst.id₂ j - P.H inst.id₁ j)) P.g₂ =
0` across `(instDist n).support` (covering colliding identifiers, `sk = 0`, and composite-order
zero divisors), `lhsWrongIdAttacker` wins `lhsCrossIdGame` with probability `1`. -/
theorem succProbability_lhsCrossIdGame_wrongId_eq_one {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (CrossIdInstance (q n) (d n) (m n) (Id n)))
    {n : ℕ}
    (hcoll : ∀ inst ∈ (instDist n).support,
      inst.sk • (S n).params.pair
        (∑ j : Fin (m n), inst.tv.coeff j •
          ((S n).params.H inst.id₂ j - (S n).params.H inst.id₁ j))
        (S n).params.g₂ = 0) :
    Game.succProbability (lhsCrossIdGame S instDist (lhsWrongIdAttacker S) n) = 1 := by
  have hpure : lhsCrossIdGame S instDist (lhsWrongIdAttacker S) n = PMF.pure true := by
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun inst hmem => ?_
    simp only [lhsWrongIdAttacker, pmf_norm]
    refine congrArg PMF.pure (@decide_eq_true _ (Classical.propDecidable _) ?_)
    refine ⟨rfl, ?_⟩
    have hdiff : hashVec (S n).params inst.id₂ inst.tv - hashVec (S n).params inst.id₁ inst.tv =
        ∑ j : Fin (m n), inst.tv.coeff j •
          ((S n).params.H inst.id₂ j - (S n).params.H inst.id₁ j) := by
      simp only [hashVec, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← smul_sub]
    have hp : (S n).params.pair (hashVec (S n).params inst.id₁ inst.tv)
          (pkGen (S n).params inst.sk) =
        (S n).params.pair (hashVec (S n).params inst.id₂ inst.tv)
          (pkGen (S n).params inst.sk) := by
      have hsub : (S n).params.pair (hashVec (S n).params inst.id₂ inst.tv)
            (pkGen (S n).params inst.sk) -
          (S n).params.pair (hashVec (S n).params inst.id₁ inst.tv)
            (pkGen (S n).params inst.sk) = 0 := by
        rw [pkGen, LinearMap.map_smul, LinearMap.map_smul, ← smul_sub,
          ← LinearMap.sub_apply, ← map_sub, hdiff, hcoll inst hmem]
      exact (sub_eq_zero.mp hsub).symm
    rw [Verify, hp]
    exact verify_sign (S n).params inst.sk inst.id₂ inst.tv
  simp [Game.succProbability, hpure]

/-- Whenever `inst.sk • P.pair (∑ j, ...) P.g₂ = 0` on `(instDist n).support`,
`lhsWrongIdAttacker` achieves probability `1`, refuting sub-`1` `Game.SuccWithin (lhsCrossIdGame S
instDist)` over any `{Within}` admitting `lhsWrongIdAttacker`. -/
theorem not_lhsCrossId_succWithin_of_admits {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (CrossIdInstance (q n) (d n) (m n) (Id n)))
    {Resource : Type*} (Within : ℕ → Resource → CrossIdAdversary S → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hcoll : ∀ inst ∈ (instDist n).support,
      inst.sk • (S n).params.pair
        (∑ j : Fin (m n), inst.tv.coeff j •
          ((S n).params.H inst.id₂ j - (S n).params.H inst.id₁ j))
        (S n).params.g₂ = 0)
    (hA : Within n r (lhsWrongIdAttacker S)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (lhsCrossIdGame S instDist) Within ε := by
  intro hsucc
  have hle := hsucc n r (lhsWrongIdAttacker S) hA
  rw [succProbability_lhsCrossIdGame_wrongId_eq_one S instDist hcoll] at hle
  exact absurd hle hlt.not_ge

/-- Out-of-span combine-separation adversary given `(pk, id, basis, basisSigs)` and outputting a
`CombineCollisionAttempt`. -/
abbrev OutOfSpanCombineAdversary {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n)) : Type :=
  ∀ n, (S n).G₂ → Id n → (Fin (m n) → Fin (d n) → ZMod (q n)) → (Fin (m n) → (S n).G₁) →
    ProbComp (CombineCollisionAttempt (q n) (d n) (m n) (S n).G₁)

/-- Concrete out-of-span combine-collision game: adversary outputs `res : CombineCollisionAttempt`
and wins iff `res.tv.data ∉ Submodule.span (ZMod (q n)) (Set.range inst.basis)`, `Verify ...
res.tv res.sig`, and `res.sig = combine res.coeff basisSigs`. -/
@[expose] noncomputable def lhsOutOfSpanCombineGame {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (SubspaceInstance (q n) (d n) (m n) (Id n)))
    (A : OutOfSpanCombineAdversary S) (n : ℕ) : Game :=
  (instDist n).bind fun inst =>
    let pk := pkGen (S n).params inst.sk
    let basisSigs := fun j : Fin (m n) => signBasis (S n).params inst.sk inst.id inst.basis j
    (ProbComp.eval (A n pk inst.id inst.basis basisSigs)).map fun res =>
      @decide (res.tv.data ∉ Submodule.span (ZMod (q n)) (Set.range inst.basis) ∧
        Verify (S n).params pk inst.id res.tv res.sig ∧
        res.sig = combine res.coeff basisSigs)
        (Classical.propDecidable _)

/-- `0`-error out-of-span combine-collision separation (`Game.SuccWithin`) over arbitrary
`{Within}` when `[∀ n, Fact (q n).Prime]`, left nondegeneracy `hnd` holds, and every supported
`SubspaceInstance` satisfies `inst.sk ≠ 0` and `LinearIndependent (ZMod (q n)) (Sum.elim P.g
(P.H inst.id))` (via `ne_combine_of_not_mem_span`). -/
theorem lhsOutOfSpanCombine_succWithin {q d m : ℕ → ℕ} {Id : ℕ → Type} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (hnd : ∀ n (a : (S n).G₁), (S n).params.pair a (S n).params.g₂ = 0 → a = 0)
    (instDist : ∀ n, PMF (SubspaceInstance (q n) (d n) (m n) (Id n)))
    {Resource : Type*} (Within : ℕ → Resource → OutOfSpanCombineAdversary S → Prop)
    (hsk : ∀ n, ∀ inst ∈ (instDist n).support, inst.sk ≠ 0)
    (hgh : ∀ n, ∀ inst ∈ (instDist n).support,
      LinearIndependent (ZMod (q n)) (Sum.elim (S n).params.g ((S n).params.H inst.id))) :
    Game.SuccWithin (lhsOutOfSpanCombineGame S instDist) Within (fun _ _ => 0) := by
  intro n _ A _
  have hpure : lhsOutOfSpanCombineGame S instDist A n = PMF.pure false := by
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun inst hmem => ?_
    rw [Cslib.Probability.PMF.map_eq_pure_iff]
    intro res _
    refine @decide_eq_false _ (Classical.propDecidable _) ?_
    rintro ⟨hw, hσ, heq⟩
    have hsigs : ∀ j : Fin (m n), Verify (S n).params (pkGen (S n).params inst.sk) inst.id
        ⟨inst.basis j, Pi.single j 1⟩ (signBasis (S n).params inst.sk inst.id inst.basis j) :=
      fun j => verify_sign (S n).params inst.sk inst.id _
    exact ne_combine_of_not_mem_span (hnd n) (hgh n inst hmem) (hsk n inst hmem) hw hσ hsigs heq
  simp [Game.succProbability, hpure]

/-- Zero-signature combine-collision attacker returning `⟨tvChoice n, 0, 0⟩` (`combine 0 basisSigs
= 0`). -/
@[expose] def lhsOutOfSpanZeroAttacker {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (tvChoice : ∀ n, TaggedVec (q n) (d n) (m n)) : OutOfSpanCombineAdversary S :=
  fun n _ _ _ _ => pure ⟨tvChoice n, 0, 0⟩

/-- Whenever `(tvChoice n).data ∉ span basis` and `inst.sk • P.pair (hashVec P inst.id
(tvChoice n)) P.g₂ = 0` on `(instDist n).support` (covering `sk = 0`, left-kernel degeneracy, and
composite-order zero divisors), `lhsOutOfSpanZeroAttacker` wins `lhsOutOfSpanCombineGame` with
probability `1`. -/
theorem succProbability_lhsOutOfSpanCombineGame_zeroSig_eq_one {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (SubspaceInstance (q n) (d n) (m n) (Id n)))
    (tvChoice : ∀ n, TaggedVec (q n) (d n) (m n)) {n : ℕ}
    (hpair : ∀ inst ∈ (instDist n).support,
      inst.sk • (S n).params.pair (hashVec (S n).params inst.id (tvChoice n))
        (S n).params.g₂ = 0)
    (hout : ∀ inst ∈ (instDist n).support,
      (tvChoice n).data ∉ Submodule.span (ZMod (q n)) (Set.range inst.basis)) :
    Game.succProbability
      (lhsOutOfSpanCombineGame S instDist (lhsOutOfSpanZeroAttacker S tvChoice) n) = 1 := by
  have hpure : lhsOutOfSpanCombineGame S instDist
      (lhsOutOfSpanZeroAttacker S tvChoice) n = PMF.pure true := by
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun inst hmem => ?_
    simp only [lhsOutOfSpanZeroAttacker, pmf_norm]
    refine congrArg PMF.pure (@decide_eq_true _ (Classical.propDecidable _) ?_)
    refine ⟨hout inst hmem, ?_, ?_⟩
    · simp only [Verify, pkGen, map_zero, LinearMap.zero_apply, LinearMap.map_smul,
        (hpair inst hmem).symm]
    · simp only [combine, Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  simp [Game.succProbability, hpure]

/-- At the `sk = 0` or pairing-annihilated boundary, `lhsOutOfSpanZeroAttacker` achieves probability
`1` in `lhsOutOfSpanCombineGame`, refuting sub-`1` `Game.SuccWithin` over any admitting
`{Within}`. -/
theorem not_lhsOutOfSpanCombine_annihilated_succWithin_of_admits {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (SubspaceInstance (q n) (d n) (m n) (Id n)))
    (tvChoice : ∀ n, TaggedVec (q n) (d n) (m n))
    {Resource : Type*} (Within : ℕ → Resource → OutOfSpanCombineAdversary S → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hpair : ∀ inst ∈ (instDist n).support,
      inst.sk • (S n).params.pair (hashVec (S n).params inst.id (tvChoice n))
        (S n).params.g₂ = 0)
    (hout : ∀ inst ∈ (instDist n).support,
      (tvChoice n).data ∉ Submodule.span (ZMod (q n)) (Set.range inst.basis))
    (hA : Within n r (lhsOutOfSpanZeroAttacker S tvChoice)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (lhsOutOfSpanCombineGame S instDist) Within ε := by
  intro hsucc
  have hle := hsucc n r (lhsOutOfSpanZeroAttacker S tvChoice) hA
  rw [succProbability_lhsOutOfSpanCombineGame_zeroSig_eq_one S instDist tvChoice hpair hout] at hle
  exact absurd hle hlt.not_ge

/-- Out-of-span `hashVec`-collision attacker returning `⟨tvChoice n, αChoice n, combine (αChoice n)
basisSigs⟩`. -/
@[expose] def lhsOutOfSpanCollisionAttacker {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (tvChoice : ∀ n, TaggedVec (q n) (d n) (m n))
    (αChoice : ∀ n, Fin (m n) → ZMod (q n)) : OutOfSpanCombineAdversary S :=
  fun n _ _ _ basisSigs => pure ⟨tvChoice n, αChoice n, combine (αChoice n) basisSigs⟩

/-- Whenever `(tvChoice n).data ∉ span basis` and `hashVec P inst.id (tvChoice n)` collides with
`hashVec P inst.id (combineVec (αChoice n) basisVecs)` (e.g. when `LinearIndependent (Sum.elim g
(H id))` fails in 1D pairing groups), `lhsOutOfSpanCollisionAttacker` wins `lhsOutOfSpanCombineGame`
with probability `1`. -/
theorem succProbability_lhsOutOfSpanCombineGame_collision_eq_one {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (SubspaceInstance (q n) (d n) (m n) (Id n)))
    (tvChoice : ∀ n, TaggedVec (q n) (d n) (m n))
    (αChoice : ∀ n, Fin (m n) → ZMod (q n)) {n : ℕ}
    (hcoll : ∀ inst ∈ (instDist n).support,
      hashVec (S n).params inst.id (tvChoice n) =
        hashVec (S n).params inst.id
          (combineVec (αChoice n) (fun j => ⟨inst.basis j, Pi.single j 1⟩)))
    (hout : ∀ inst ∈ (instDist n).support,
      (tvChoice n).data ∉ Submodule.span (ZMod (q n)) (Set.range inst.basis)) :
    Game.succProbability
      (lhsOutOfSpanCombineGame S instDist
        (lhsOutOfSpanCollisionAttacker S tvChoice αChoice) n) = 1 := by
  have hpure : lhsOutOfSpanCombineGame S instDist
      (lhsOutOfSpanCollisionAttacker S tvChoice αChoice) n = PMF.pure true := by
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun inst hmem => ?_
    simp only [lhsOutOfSpanCollisionAttacker, pmf_norm]
    refine congrArg PMF.pure (@decide_eq_true _ (Classical.propDecidable _) ?_)
    refine ⟨hout inst hmem, ?_, rfl⟩
    have hsig : combine (αChoice n)
          (fun j : Fin (m n) => signBasis (S n).params inst.sk inst.id inst.basis j) =
        sign (S n).params inst.sk inst.id (tvChoice n) := by
      rw [combine_signBasis_eq, ← combineVec_basis]
      simp only [sign, hcoll inst hmem]
    rw [hsig]
    exact verify_sign (S n).params inst.sk inst.id (tvChoice n)
  simp [Game.succProbability, hpure]

/-- Whenever `hashVec P inst.id (tvChoice n)` collides with `hashVec P inst.id (combineVec
(αChoice n) basisVecs)` outside `span basis`, `lhsOutOfSpanCollisionAttacker` achieves probability
`1`, refuting sub-`1` `Game.SuccWithin (lhsOutOfSpanCombineGame S instDist)` over admitting
`{Within}`. -/
theorem not_lhsOutOfSpanCombine_collision_succWithin_of_admits {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (SubspaceInstance (q n) (d n) (m n) (Id n)))
    (tvChoice : ∀ n, TaggedVec (q n) (d n) (m n))
    (αChoice : ∀ n, Fin (m n) → ZMod (q n))
    {Resource : Type*} (Within : ℕ → Resource → OutOfSpanCombineAdversary S → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hcoll : ∀ inst ∈ (instDist n).support,
      hashVec (S n).params inst.id (tvChoice n) =
        hashVec (S n).params inst.id
          (combineVec (αChoice n) (fun j => ⟨inst.basis j, Pi.single j 1⟩)))
    (hout : ∀ inst ∈ (instDist n).support,
      (tvChoice n).data ∉ Submodule.span (ZMod (q n)) (Set.range inst.basis))
    (hA : Within n r (lhsOutOfSpanCollisionAttacker S tvChoice αChoice)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (lhsOutOfSpanCombineGame S instDist) Within ε := by
  intro hsucc
  have hle := hsucc n r (lhsOutOfSpanCollisionAttacker S tvChoice αChoice) hA
  rw [succProbability_lhsOutOfSpanCombineGame_collision_eq_one S instDist tvChoice αChoice
    hcoll hout] at hle
  exact absurd hle hlt.not_ge

end Cslib.Crypto.LinearHomomorphicSig
