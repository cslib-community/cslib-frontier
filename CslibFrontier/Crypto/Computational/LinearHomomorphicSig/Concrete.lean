/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinearHomomorphicSig
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Subspace-Unforgeability Games and Boundary Attacks for Linearly Homomorphic Signatures

Packages `Cslib.Crypto.LinearHomomorphicSig` into `Game.SuccWithin` concrete authentication,
cross-subspace, and out-of-span unforgeability games over arbitrary resource predicates `Within`,
paired with exact `= 1` attacks demonstrating necessity of each algebraic boundary:

1. **Concrete `0`-error homomorphic closure & span authentication (`lhsClosure_succWithin`):**
   combined basis signatures `combine α sigs` always verify on `combineVec α (basisVecs)` and
   their payload lies in `Submodule.span (ZMod q) (Set.range basis)`.
2. **Concrete `0`-error cross-subspace rejection (`lhsCrossId_succWithin`):** under
   `[Fact (q n).Prime]`, `sk ≠ 0`, and nontrivial weighted tag pairing
   `P.pair (∑ j, tv.coeff j • (P.H id₂ j - P.H id₁ j)) P.g₂ ≠ 0`, directly reusing a valid
   signature from `id₂` under `id₁` fails with probability `0`.
3. **Concrete `0`-error out-of-span combine separation (`lhsOutOfSpanCombine_succWithin`):**
   under `[Fact (q n).Prime]`, left nondegeneracy `hnd`, `sk ≠ 0`, and
   `LinearIndependent (ZMod (q n)) (Sum.elim P.g (P.H id))`, no adversary can produce a valid
   out-of-span signature colliding with `combine α sigs`.
4. **Exact `= 1` boundary attacks:**
   - `lhsLinearCombAttacker`: linear combinations `combine α sigs` forge on any in-span vector
     fresh relative to the basis vectors (`verify_combine_signBasis`).
   - `lhsZeroSigAttacker`: at the `sk = 0` boundary
     (`not_lhsSubspaceForge_zeroKey_succWithin_of_admits`), `σ = 0` verifies for arbitrary
     out-of-span vectors and arbitrary identifiers `id`.
   - `lhsWrongIdAttacker`: when `∑ j, tv.coeff j • (P.H id₂ j - P.H id₁ j)` pairs trivially
     with `P.g₂`, cross-subspace forwarding succeeds with probability `1`.
   - `lhsZeroSigAttacker`: when `P.pair · P.g₂ = 0`
     (`not_lhsSubspaceForge_degeneratePair_succWithin_of_admits`), any out-of-span forgery with
     `σ = 0` verifies with probability `1`.

## Main definitions

* `Cslib.Crypto.LinearHomomorphicSig.Setup`: pairing parameter bundle for BFKW09 concrete games.
* `Cslib.Crypto.LinearHomomorphicSig.lhsClosureGame`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsCrossIdGame`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsOutOfSpanCombineGame`: `0`-error concrete games.
* `Cslib.Crypto.LinearHomomorphicSig.lhsBasisFreshForgeGame`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsSubspaceForgeGame`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsCrossIdUncheckedGame`: boundary forgery games.
* `Cslib.Crypto.LinearHomomorphicSig.lhsLinearCombAttacker`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsZeroSigAttacker`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsWrongIdAttacker`: explicit exact-`1` attackers.

## Main results

* `Cslib.Crypto.LinearHomomorphicSig.lhsClosure_succWithin`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsCrossId_succWithin`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsOutOfSpanCombine_succWithin`: `0`-error `Game.SuccWithin`.
* `Cslib.Crypto.LinearHomomorphicSig.not_lhsBasisFreshForge_succWithin_of_admits`,
  `Cslib.Crypto.LinearHomomorphicSig.not_lhsSubspaceForge_zeroKey_succWithin_of_admits`,
  `Cslib.Crypto.LinearHomomorphicSig.not_lhsCrossIdUnchecked_succWithin_of_admits`,
  `Cslib.Crypto.LinearHomomorphicSig.not_lhsSubspaceForge_degeneratePair_succWithin_of_admits`:
  exact `= 1` boundary refutations over arbitrary admitting `{Within}`.

## References

* D. Boneh, D. Freeman, J. Katz, and B. Waters, *Signing a Linear Subspace: Signature Schemes for
  Network Coding*, PKC 2009.
-/

public section

namespace Cslib.Crypto.LinearHomomorphicSig

open Cslib.Probability
open scoped NNReal

/-! ### Pairing setup -/

/-- Pairing setup for the BFKW09 linearly homomorphic signature scheme. -/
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
  [instDec₁ : DecidableEq G₁]
  [instDec₂ : DecidableEq G₂]
  [instDecT : DecidableEq GT]
  /-- Scheme public parameters `(g, g₂, pair, H)`. -/
  params : Params G₁ G₂ GT q d m Id

attribute [instance] Setup.instAdd₁ Setup.instAdd₂ Setup.instAddT Setup.instMod₁
  Setup.instMod₂ Setup.instModT Setup.instDec₁ Setup.instDec₂ Setup.instDecT

private noncomputable def propDecide (p : Prop) : Bool :=
  @decide p (Classical.propDecidable p)

private theorem propDecide_eq_true {p : Prop} : propDecide p = true ↔ p := by
  simp only [propDecide, decide_eq_true_eq]

private theorem propDecide_eq_false {p : Prop} : propDecide p = false ↔ ¬ p := by
  simp only [propDecide, decide_eq_false_iff_not]

private theorem succProbability_bind_pure_false {α : Type*} (d : PMF α) (f : α → PMF Bool)
    (hf : ∀ a ∈ d.support, f a = PMF.pure false) :
    Game.succProbability (d.bind f) = 0 := by
  rw [PMF.bind_eq_pure_of_forall_mem_support hf]
  simp [Game.succProbability]

private theorem succProbability_bind_pure_true {α : Type*} (d : PMF α) (f : α → PMF Bool)
    (hf : ∀ a ∈ d.support, f a = PMF.pure true) :
    Game.succProbability (d.bind f) = 1 := by
  rw [PMF.bind_eq_pure_of_forall_mem_support hf]
  simp [Game.succProbability]

private theorem eval_bind_pure_const {α : Type} (c : ProbComp α) (p : α → Bool) (b : Bool)
    (hp : ∀ a ∈ (ProbComp.eval c).support, p a = b) :
    ProbComp.eval (do let a ← c; return p a) = PMF.pure b := by
  rw [ProbComp.eval_bind]
  exact PMF.bind_eq_pure_of_forall_mem_support fun a ha => by rw [ProbComp.eval_pure, hp a ha]

/-! ### Concrete `0`-error homomorphic closure, cross-id, and out-of-span games -/

/-- Adversary family choosing combining coefficients `α : Fin m → ZMod q` given `(pk, id,
basis, basisSigs)`. -/
abbrev ClosureAdversary {q d m : ℕ → ℕ} {Id : ℕ → Type} (S : ∀ n, Setup (q n) (d n) (m n) (Id n)) :
    Type :=
  ∀ n, (S n).G₂ → Id n → (Fin (m n) → Fin (d n) → ZMod (q n)) → (Fin (m n) → (S n).G₁) →
    ProbComp (Fin (m n) → ZMod (q n))

/-- Concrete homomorphic-closure & span-membership failure game: adversary wins iff combining
honest basis signatures fails `Verify` or yields a payload outside `span basis`. -/
noncomputable def lhsClosureGame {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (ZMod (q n) × Id n × (Fin (m n) → Fin (d n) → ZMod (q n))))
    (A : ClosureAdversary S) (n : ℕ) : Game :=
  (instDist n).bind fun inst =>
    let (sk, id, basis) := inst
    let pk := pkGen (S n).params sk
    let basisVecs := fun j : Fin (m n) => ⟨basis j, Pi.single j 1⟩
    let basisSigs := fun j : Fin (m n) => signBasis (S n).params sk id basis j
    ProbComp.eval do
      let α ← A n pk id basis basisSigs
      let tv := combineVec α basisVecs
      let σ := combine α basisSigs
      return propDecide (¬ Verify (S n).params pk id tv σ ∨
        tv.data ∉ Submodule.span (ZMod (q n)) (Set.range basis))

/-- Exact `0`-error homomorphic closure and span containment (`Game.SuccWithin`) over arbitrary
resource predicates `Within`. -/
theorem lhsClosure_succWithin {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (ZMod (q n) × Id n × (Fin (m n) → Fin (d n) → ZMod (q n))))
    {Resource : Type*} (Within : ℕ → Resource → ClosureAdversary S → Prop) :
    Game.SuccWithin (lhsClosureGame S instDist) Within (fun _ _ => 0) := by
  intro n _ A _
  refine (succProbability_bind_pure_false (instDist n) _ fun inst _ => ?_).le
  refine eval_bind_pure_const _ _ false fun α _ => ?_
  rw [propDecide_eq_false]
  have hv : Verify (S n).params (pkGen (S n).params inst.1) inst.2.1
      (combineVec α (fun j : Fin (m n) => ⟨inst.2.2 j, Pi.single j 1⟩))
      (combine α (fun j : Fin (m n) => signBasis (S n).params inst.1 inst.2.1 inst.2.2 j)) := by
    rw [combineVec_basis]
    exact verify_combine_signBasis (S n).params inst.1 inst.2.1 inst.2.2 α
  have hmem := data_mem_span_of_combine_basis α inst.2.2
  push Not
  exact ⟨hv, hmem⟩

/-- Adversary family attempting cross-subspace signature reuse from `id₂` to `id₁`. -/
abbrev CrossIdAdversary {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n)) : Type :=
  ∀ n, (S n).G₂ → Id n → Id n → TaggedVec (q n) (d n) (m n) → (S n).G₁ → ProbComp (S n).G₁

/-- Concrete cross-subspace reuse game: given `(pk, id₁, id₂, tv, σ)` where `σ` verifies under
`id₂`, `sk ≠ 0`, and the weighted tag difference pairs nontrivially with `g₂`, adversary wins if
`σ' = σ` verifies under `id₁`. -/
noncomputable def lhsCrossIdGame {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (ZMod (q n) × Id n × Id n × TaggedVec (q n) (d n) (m n)))
    (A : CrossIdAdversary S) (n : ℕ) : Game :=
  (instDist n).bind fun inst =>
    let (sk, id₁, id₂, tv) := inst
    let pk := pkGen (S n).params sk
    let σ := sign (S n).params sk id₂ tv
    ProbComp.eval do
      let σ' ← A n pk id₁ id₂ tv σ
      return propDecide
        (sk ≠ 0 ∧
          (S n).params.pair
            (∑ j : Fin (m n), tv.coeff j • ((S n).params.H id₂ j - (S n).params.H id₁ j))
            (S n).params.g₂ ≠ 0 ∧
          σ' = σ ∧ Verify (S n).params pk id₁ tv σ')

/-- Exact `0`-error cross-subspace rejection (`Game.SuccWithin`) for `[Fact (q n).Prime]` over
arbitrary resource predicates `Within`. -/
theorem lhsCrossId_succWithin {q d m : ℕ → ℕ} {Id : ℕ → Type} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (ZMod (q n) × Id n × Id n × TaggedVec (q n) (d n) (m n)))
    {Resource : Type*} (Within : ℕ → Resource → CrossIdAdversary S → Prop) :
    Game.SuccWithin (lhsCrossIdGame S instDist) Within (fun _ _ => 0) := by
  intro n _ A _
  refine (succProbability_bind_pure_false (instDist n) _ fun inst _ => ?_).le
  refine eval_bind_pure_const _ _ false fun σ' _ => ?_
  rw [propDecide_eq_false]
  rintro ⟨hsk, hpair, rfl, h₁⟩
  exact not_verify_cross_id (verify_sign (S n).params inst.1 inst.2.2.1 inst.2.2.2)
    hsk hpair h₁

/-- Out-of-span combine-separation adversary given `(pk, id, basis, basisSigs)` and outputting a
candidate forgery `(w, α', α, σStar)`. -/
abbrev OutOfSpanCombineAdversary {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n)) : Type :=
  ∀ n, (S n).G₂ → Id n → (Fin (m n) → Fin (d n) → ZMod (q n)) → (Fin (m n) → (S n).G₁) →
    ProbComp ((Fin (d n) → ZMod (q n)) × (Fin (m n) → ZMod (q n)) ×
      (Fin (m n) → ZMod (q n)) × (S n).G₁)

/-- Concrete out-of-span combine-separation game: adversary wins if it produces a valid signature
`σStar` on `⟨w, α'⟩` with `w ∉ span basis` equal to `combine α basisSigs`, under `sk ≠ 0` and
`LinearIndependent (Sum.elim g (H id))`. -/
noncomputable def lhsOutOfSpanCombineGame {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (ZMod (q n) × Id n × (Fin (m n) → Fin (d n) → ZMod (q n))))
    (A : OutOfSpanCombineAdversary S) (n : ℕ) : Game :=
  (instDist n).bind fun inst =>
    let (sk, id, basis) := inst
    let pk := pkGen (S n).params sk
    let basisSigs := fun j : Fin (m n) => signBasis (S n).params sk id basis j
    ProbComp.eval do
      let (w, α', α, σStar) ← A n pk id basis basisSigs
      return propDecide
        (sk ≠ 0 ∧
          LinearIndependent (ZMod (q n)) (Sum.elim (S n).params.g ((S n).params.H id)) ∧
          w ∉ Submodule.span (ZMod (q n)) (Set.range basis) ∧
          Verify (S n).params pk id ⟨w, α'⟩ σStar ∧
          σStar = combine α basisSigs)

/-- Exact `0`-error out-of-span combine separation (`Game.SuccWithin`) over arbitrary `{Within}`
under left nondegeneracy `hnd`, via `ne_combine_of_not_mem_span`. -/
theorem lhsOutOfSpanCombine_succWithin {q d m : ℕ → ℕ} {Id : ℕ → Type} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (hnd : ∀ n (a : (S n).G₁), (S n).params.pair a (S n).params.g₂ = 0 → a = 0)
    (instDist : ∀ n, PMF (ZMod (q n) × Id n × (Fin (m n) → Fin (d n) → ZMod (q n))))
    {Resource : Type*} (Within : ℕ → Resource → OutOfSpanCombineAdversary S → Prop) :
    Game.SuccWithin (lhsOutOfSpanCombineGame S instDist) Within (fun _ _ => 0) := by
  intro n _ A _
  refine (succProbability_bind_pure_false (instDist n) _ fun inst _ => ?_).le
  refine eval_bind_pure_const _ _ false fun ⟨w, α', α, σStar⟩ _ => ?_
  rw [propDecide_eq_false]
  rintro ⟨hsk, hgh, hw, hσ, heq⟩
  have hsigs : ∀ j : Fin (m n), Verify (S n).params (pkGen (S n).params inst.1) inst.2.1
      ⟨inst.2.2 j, Pi.single j 1⟩ (signBasis (S n).params inst.1 inst.2.1 inst.2.2 j) :=
    fun j => verify_sign (S n).params inst.1 inst.2.1 _
  exact ne_combine_of_not_mem_span (hnd n) hgh hsk hw hσ hsigs heq

/-! ### General subspace unforgeability game and exact `= 1` boundary attacks -/

/-- General signature-forgery adversary receiving `(pk, id, basis, basisSigs)` and outputting a
candidate `(tv, σ)`. -/
abbrev LhsForger {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n)) : Type :=
  ∀ n, (S n).G₂ → Id n → (Fin (m n) → Fin (d n) → ZMod (q n)) → (Fin (m n) → (S n).G₁) →
    ProbComp (TaggedVec (q n) (d n) (m n) × (S n).G₁)

/-- Concrete basis-freshness forgery game (omitting out-of-span exclusion): adversary wins iff
`(tv, σ)` verifies and `tv` is not identically equal to any single basis vector `⟨basis j,
Pi.single j 1⟩`. -/
noncomputable def lhsBasisFreshForgeGame {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (ZMod (q n) × Id n × (Fin (m n) → Fin (d n) → ZMod (q n))))
    (A : LhsForger S) (n : ℕ) : Game :=
  (instDist n).bind fun inst =>
    let (sk, id, basis) := inst
    let pk := pkGen (S n).params sk
    let basisSigs := fun j : Fin (m n) => signBasis (S n).params sk id basis j
    ProbComp.eval do
      let (tv, σ) ← A n pk id basis basisSigs
      return propDecide (Verify (S n).params pk id tv σ ∧
        ∀ j : Fin (m n), tv ≠ ⟨basis j, Pi.single j 1⟩)

/-- Explicit homomorphic linear-combination attacker outputting `(combineVec α basisVecs, combine
α basisSigs)`. -/
def lhsLinearCombAttacker {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n)) (αChoice : ∀ n, Fin (m n) → ZMod (q n)) :
    LhsForger S :=
  fun n _ _ basis basisSigs =>
    pure (combineVec (αChoice n) (fun j => ⟨basis j, Pi.single j 1⟩),
      combine (αChoice n) basisSigs)

/-- When `αChoice n` is not a standard basis vector `Pi.single j 1` (e.g. a sum of two basis
vectors), `lhsLinearCombAttacker` wins `lhsBasisFreshForgeGame` with exact probability `1`,
refuting sub-`1` `Game.SuccWithin` when freshness is checked only against individual basis
vectors instead of `Submodule.span`. -/
theorem not_lhsBasisFreshForge_succWithin_of_admits {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (ZMod (q n) × Id n × (Fin (m n) → Fin (d n) → ZMod (q n))))
    (αChoice : ∀ n, Fin (m n) → ZMod (q n))
    {Resource : Type*} (Within : ℕ → Resource → LhsForger S → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hnotsingle : ∀ j : Fin (m n), αChoice n ≠ Pi.single j 1)
    (hA : Within n r (lhsLinearCombAttacker S αChoice)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (lhsBasisFreshForgeGame S instDist) Within ε := by
  intro hsucc
  have heq : Game.succProbability
      (lhsBasisFreshForgeGame S instDist (lhsLinearCombAttacker S αChoice) n) = 1 := by
    refine succProbability_bind_pure_true (instDist n) _ fun inst _ => ?_
    refine eval_bind_pure_const _ _ true fun res hres => ?_
    simp only [lhsLinearCombAttacker, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    subst hres
    refine propDecide_eq_true.mpr ⟨?_, fun j hj => hnotsingle j ?_⟩
    · rw [combineVec_basis]
      exact verify_combine_signBasis (S n).params inst.1 inst.2.1 inst.2.2 (αChoice n)
    · have hc := congrArg TaggedVec.coeff hj
      rw [combineVec_basis] at hc
      exact hc
  have hle := hsucc n r (lhsLinearCombAttacker S αChoice) hA
  rw [heq] at hle
  exact absurd hle hlt.not_ge

/-- Concrete out-of-span subspace-unforgeability game: adversary wins iff `(tv, σ)` verifies
and `tv.data ∉ Submodule.span (ZMod (q n)) (Set.range basis)`. -/
noncomputable def lhsSubspaceForgeGame {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (ZMod (q n) × Id n × (Fin (m n) → Fin (d n) → ZMod (q n))))
    (A : LhsForger S) (n : ℕ) : Game :=
  (instDist n).bind fun inst =>
    let (sk, id, basis) := inst
    let pk := pkGen (S n).params sk
    let basisSigs := fun j : Fin (m n) => signBasis (S n).params sk id basis j
    ProbComp.eval do
      let (tv, σ) ← A n pk id basis basisSigs
      return propDecide (Verify (S n).params pk id tv σ ∧
        tv.data ∉ Submodule.span (ZMod (q n)) (Set.range basis))

/-- Zero-key / zero-signature attacker outputting `(tvChoice n, 0)`. -/
def lhsZeroSigAttacker {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (tvChoice : ∀ n, TaggedVec (q n) (d n) (m n)) : LhsForger S :=
  fun n _ _ _ _ => pure (tvChoice n, 0)

private theorem not_lhsSubspaceForge_of_verify_zero {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (ZMod (q n) × Id n × (Fin (m n) → Fin (d n) → ZMod (q n))))
    (tvChoice : ∀ n, TaggedVec (q n) (d n) (m n))
    {Resource : Type*} (Within : ℕ → Resource → LhsForger S → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hverify : ∀ inst ∈ (instDist n).support,
      let (sk, id, _) := inst
      Verify (S n).params (pkGen (S n).params sk) id (tvChoice n) 0)
    (hout : ∀ inst ∈ (instDist n).support,
      let (_, _, basis) := inst
      (tvChoice n).data ∉ Submodule.span (ZMod (q n)) (Set.range basis))
    (hA : Within n r (lhsZeroSigAttacker S tvChoice)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (lhsSubspaceForgeGame S instDist) Within ε := by
  intro hsucc
  have heq : Game.succProbability
      (lhsSubspaceForgeGame S instDist (lhsZeroSigAttacker S tvChoice) n) = 1 := by
    refine succProbability_bind_pure_true (instDist n) _ fun inst hmem => ?_
    refine eval_bind_pure_const _ _ true fun res hres => ?_
    simp only [lhsZeroSigAttacker, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    subst hres
    exact propDecide_eq_true.mpr ⟨hverify inst hmem, hout inst hmem⟩
  have hle := hsucc n r (lhsZeroSigAttacker S tvChoice) hA
  rw [heq] at hle
  exact absurd hle hlt.not_ge

/-- At the `sk = 0` boundary (excluded by `hsk : sk ≠ 0` in `not_verify_cross_id` and
`ne_combine_of_not_mem_span`), `lhsZeroSigAttacker` wins `lhsSubspaceForgeGame` with exact
probability `1` whenever `(tvChoice n).data ∉ span basis`. -/
theorem not_lhsSubspaceForge_zeroKey_succWithin_of_admits {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (ZMod (q n) × Id n × (Fin (m n) → Fin (d n) → ZMod (q n))))
    (tvChoice : ∀ n, TaggedVec (q n) (d n) (m n))
    {Resource : Type*} (Within : ℕ → Resource → LhsForger S → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hzero : ∀ inst ∈ (instDist n).support, inst.1 = 0)
    (hout : ∀ inst ∈ (instDist n).support,
      let (_, _, basis) := inst
      (tvChoice n).data ∉ Submodule.span (ZMod (q n)) (Set.range basis))
    (hA : Within n r (lhsZeroSigAttacker S tvChoice)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (lhsSubspaceForgeGame S instDist) Within ε :=
  not_lhsSubspaceForge_of_verify_zero S instDist tvChoice Within
    (fun inst hmem => by
      simp only [Verify, pkGen, hzero inst hmem, zero_smul, map_zero, LinearMap.zero_apply])
    hout hA hlt

/-- Cross-subspace forwarding attacker returning `σ` verbatim from `id₂` to `id₁`. -/
def lhsWrongIdAttacker {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n)) : CrossIdAdversary S :=
  fun _ _ _ _ _ σ => pure σ

/-- Unconstrained cross-subspace game (dropping the nontrivial pairing check on `P.H id₂ - P.H
id₁`): when `P.pair (∑ j, tv.coeff j • (P.H id₂ j - P.H id₁ j)) P.g₂ = 0`, `lhsWrongIdAttacker`
forges under `id₁` with probability `1`. -/
noncomputable def lhsCrossIdUncheckedGame {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (ZMod (q n) × Id n × Id n × TaggedVec (q n) (d n) (m n)))
    (A : CrossIdAdversary S) (n : ℕ) : Game :=
  (instDist n).bind fun inst =>
    let (sk, id₁, id₂, tv) := inst
    let pk := pkGen (S n).params sk
    let σ := sign (S n).params sk id₂ tv
    ProbComp.eval do
      let σ' ← A n pk id₁ id₂ tv σ
      return propDecide (σ' = σ ∧ Verify (S n).params pk id₁ tv σ')

/-- When `P.H` collides along `tv.coeff` (specifically `P.pair (∑ j, tv.coeff j • (P.H id₂ j -
P.H id₁ j)) P.g₂ = 0`), `lhsWrongIdAttacker` achieves exact probability `1`, refuting sub-`1`
`Game.SuccWithin` over arbitrary admitting `{Within}`. -/
theorem not_lhsCrossIdUnchecked_succWithin_of_admits {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (ZMod (q n) × Id n × Id n × TaggedVec (q n) (d n) (m n)))
    {Resource : Type*} (Within : ℕ → Resource → CrossIdAdversary S → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hcoll : ∀ inst ∈ (instDist n).support,
      let (_, id₁, id₂, tv) := inst
      (S n).params.pair
        (∑ j : Fin (m n), tv.coeff j • ((S n).params.H id₂ j - (S n).params.H id₁ j))
        (S n).params.g₂ = 0)
    (hA : Within n r (lhsWrongIdAttacker S)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (lhsCrossIdUncheckedGame S instDist) Within ε := by
  intro hsucc
  have heq : Game.succProbability
      (lhsCrossIdUncheckedGame S instDist (lhsWrongIdAttacker S) n) = 1 := by
    refine succProbability_bind_pure_true (instDist n) _ fun inst hmem => ?_
    refine eval_bind_pure_const _ _ true fun σ' hres => ?_
    simp only [lhsWrongIdAttacker, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    subst hres
    rcases inst with ⟨sk, id₁, id₂, tv⟩
    have hdiff : hashVec (S n).params id₂ tv - hashVec (S n).params id₁ tv =
        ∑ j : Fin (m n), tv.coeff j • ((S n).params.H id₂ j - (S n).params.H id₁ j) := by
      simp only [hashVec, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← smul_sub]
    have hp : (S n).params.pair (hashVec (S n).params id₁ tv) (pkGen (S n).params sk) =
        (S n).params.pair (hashVec (S n).params id₂ tv) (pkGen (S n).params sk) := by
      have h0 : (S n).params.pair
          (hashVec (S n).params id₂ tv - hashVec (S n).params id₁ tv)
          (S n).params.g₂ = 0 := by
        rw [hdiff]
        exact hcoll (sk, id₁, id₂, tv) hmem
      have hsub : (S n).params.pair (hashVec (S n).params id₂ tv) (pkGen (S n).params sk) -
          (S n).params.pair (hashVec (S n).params id₁ tv) (pkGen (S n).params sk) = 0 := by
        rw [pkGen, LinearMap.map_smul, LinearMap.map_smul, ← smul_sub,
          ← LinearMap.sub_apply, ← map_sub, h0, smul_zero]
      exact (sub_eq_zero.mp hsub).symm
    have hv : Verify (S n).params (pkGen (S n).params sk) id₁ tv (sign (S n).params sk id₂ tv) := by
      rw [Verify, hp]
      exact verify_sign (S n).params sk id₂ tv
    exact propDecide_eq_true.mpr ⟨rfl, hv⟩
  have hle := hsucc n r (lhsWrongIdAttacker S) hA
  rw [heq] at hle
  exact absurd hle hlt.not_ge

/-- When `params.pair · params.g₂ = 0` (degenerate pairing), `lhsZeroSigAttacker` achieves exact
probability `1` in `lhsSubspaceForgeGame` for any `sk` and any out-of-span `tvChoice n`. -/
theorem not_lhsSubspaceForge_degeneratePair_succWithin_of_admits {q d m : ℕ → ℕ} {Id : ℕ → Type}
    (S : ∀ n, Setup (q n) (d n) (m n) (Id n))
    (instDist : ∀ n, PMF (ZMod (q n) × Id n × (Fin (m n) → Fin (d n) → ZMod (q n))))
    (tvChoice : ∀ n, TaggedVec (q n) (d n) (m n))
    {Resource : Type*} (Within : ℕ → Resource → LhsForger S → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hdeg : ∀ a : (S n).G₁, (S n).params.pair a (S n).params.g₂ = 0)
    (hout : ∀ inst ∈ (instDist n).support,
      let (_, _, basis) := inst
      (tvChoice n).data ∉ Submodule.span (ZMod (q n)) (Set.range basis))
    (hA : Within n r (lhsZeroSigAttacker S tvChoice)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (lhsSubspaceForgeGame S instDist) Within ε :=
  not_lhsSubspaceForge_of_verify_zero S instDist tvChoice Within
    (fun _ _ => by simp only [Verify, pkGen, LinearMap.map_smul, hdeg _, smul_zero])
    hout hA hlt

end Cslib.Crypto.LinearHomomorphicSig
