/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete Uniqueness, Pseudorandomness, and `1 / |GT|` Zero-Test Attack for Dodis–Yampolskiy VRF

Packages the pairing-based Dodis–Yampolskiy Verifiable Random Function
(`CslibFrontier/Crypto/Computational/DodisYampolskiyVRF.lean`) into `Game.SuccWithin` and
`Game.IndistinguishableWithin` concrete bounds:

1. **Concrete `0`-error uniqueness & consistency soundness (`Game.SuccWithin` with `ε = 0`):**
   `dyVRFUniquenessGame` and `dyVRFConsistencyGame` package `Params.verify_unique` and
   `Params.verify_iff_evalWithProof` into unconditional `0`-error `Game.SuccWithin` bounds over
   arbitrary resource predicates `Within`.
2. **Concrete `0`-error single-point pseudorandomness (`Game.IndistinguishableWithin` with
   `ε = 0`):** `dyVRFRealGame` matches `dyVRFIdealNonzeroGame` (uniform over
   `Params.nonzeroTargetSpan`) identically via `Params.map_eval_validSecrets` and
   `Params.map_eval_validInputs`.
3. **Exact `1 / |GT|` full-group separation attack:** `zeroTargetDistinguisher` tests `y = 0` and
   achieves exact advantage `(Fintype.card (S n).GT : ℝ≥0)⁻¹` (`= 1 / |GT n|`) separating
   `dyVRFRealGame` from uniform over all of `GT` (`dyVRFFullGroupIdealGame`) via
   `Params.nonzeroTargetSpan_eq_erase_zero`, refuting `Game.IndistinguishableWithin` strictly below
   `1 / |GT n|` over arbitrary resource predicates `Within` admitting `zeroTargetDistinguisher`
   (`hD`).

## References

* Y. Dodis and A. Yampolskiy, *A Verifiable Random Function with Short Proofs and Keys*,
  Public Key Cryptography (PKC 2005).
-/

@[expose] public section

namespace Cslib.Crypto.DodisYampolskiyVRF

open Cslib.Probability
open scoped NNReal ENNReal

/-! ### Prime-order VRF pairing setup -/

/-- Prime-order Dodis–Yampolskiy VRF setup with left non-degeneracy and non-zero target
generator `params.target ≠ 0`. -/
structure Setup (q : ℕ) [Fact q.Prime] where
  /-- First source group. -/
  G₁ : Type
  /-- Second source group. -/
  G₂ : Type
  /-- Target group. -/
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
  /-- Underlying `Params` instance. -/
  params : Params q G₁ G₂ GT
  /-- Left non-degeneracy with respect to `params.g₂`. -/
  hnd : params.LeftNondegenerate
  /-- Non-zero target generator `params.target ≠ 0`. -/
  hz : params.target ≠ 0

attribute [instance] Setup.instAdd₁ Setup.instAdd₂ Setup.instAddT Setup.instMod₁
  Setup.instMod₂ Setup.instModT Setup.instDec₁ Setup.instDec₂ Setup.instDecT

/-! ### Concrete `0`-error uniqueness soundness (`Game.SuccWithin`) -/

/-- Uniqueness adversary family receiving `pk : G₂` and outputting `(x, (y₁, π₁), (y₂, π₂))`. -/
abbrev VRFUniquenessAdversary {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n)) :
    Type :=
  ∀ n, (S n).G₂ → ProbComp (ZMod (q n) × (S n).GT × (S n).G₁ × (S n).GT × (S n).G₁)

/-- Concrete uniqueness soundness game: adversary wins iff it outputs two distinct verifying
`(value, proof)` pairs for the same input `x` under honest key `pk s`. -/
noncomputable def dyVRFUniquenessGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (ZMod (q n)))
    (A : VRFUniquenessAdversary S) (n : ℕ) : Game :=
  (keyDist n).bind fun s =>
    ProbComp.eval do
      let (x, y₁, π₁, y₂, π₂) ← A n ((S n).params.pk s)
      return decide
        ((S n).params.verify ((S n).params.pk s) x y₁ π₁ ∧
          (S n).params.verify ((S n).params.pk s) x y₂ π₂ ∧
          (y₁ ≠ y₂ ∨ π₁ ≠ π₂))

private theorem succProbability_bind_pure_false {α : Type*} (d : PMF α) (f : α → PMF Bool)
    (hf : ∀ a ∈ d.support, f a = PMF.pure false) :
    Game.succProbability (d.bind f) = 0 := by
  have hzero : (d.bind f) = PMF.pure false := by
    ext b
    rw [PMF.bind_apply]
    calc
      ∑' a, d a * f a b = ∑' a, d a * PMF.pure false b := by
          refine tsum_congr fun a => ?_
          by_cases ha : a ∈ d.support
          · rw [hf a ha]
          · simp [(PMF.apply_eq_zero_iff d a).mpr ha]
      _ = PMF.pure false b := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hzero]
  simp [Game.succProbability]

/-- Exact `0`-error uniqueness soundness packaged as `Game.SuccWithin` over arbitrary `Within`. -/
theorem dyVRFUniqueness_succWithin {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (ZMod (q n)))
    {Resource : Type*} (Within : ℕ → Resource → VRFUniquenessAdversary S → Prop) :
    Game.SuccWithin (dyVRFUniquenessGame S keyDist) Within (fun _ _ => 0) := by
  intro n _ A _
  exact (succProbability_bind_pure_false (keyDist n) _ fun s _ => by
    rw [← PMF.bind_const (ProbComp.eval (A n ((S n).params.pk s))) (PMF.pure false)]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    ext b
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun ⟨x, y₁, π₁, y₂, π₂⟩ => ?_
    have hf :
        decide ((S n).params.verify ((S n).params.pk s) x y₁ π₁ ∧
          (S n).params.verify ((S n).params.pk s) x y₂ π₂ ∧
          (y₁ ≠ y₂ ∨ π₁ ≠ π₂)) = false := by
      rw [decide_eq_false_iff_not]
      rintro ⟨hv₁, hv₂, hne⟩
      have hu := (S n).params.verify_unique (S n).hnd (S n).hz s x hv₁ hv₂
      rcases hne with hy | hπ
      · exact hy hu.1
      · exact hπ hu.2
    simp only [hf]).le

/-- Consistency adversary family receiving `pk` and outputting `(x, y, π)`. -/
abbrev VRFConsistencyAdversary {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n)) :
    Type :=
  ∀ n, (S n).G₂ → ProbComp (ZMod (q n) × (S n).GT × (S n).G₁)

/-- Concrete consistency game: adversary wins iff `(y, π)` verifies on `x` yet disagrees with
`params.evalWithProof s x`. -/
noncomputable def dyVRFConsistencyGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (ZMod (q n)))
    (A : VRFConsistencyAdversary S) (n : ℕ) : Game :=
  (keyDist n).bind fun s =>
    ProbComp.eval do
      let (x, y, π) ← A n ((S n).params.pk s)
      return decide ((S n).params.verify ((S n).params.pk s) x y π ∧
        (S n).params.evalWithProof s x ≠ some ⟨y, π⟩)

/-- Exact `0`-error consistency soundness (`verify_iff_evalWithProof`) over arbitrary `Within`. -/
theorem dyVRFConsistency_succWithin {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (ZMod (q n)))
    {Resource : Type*} (Within : ℕ → Resource → VRFConsistencyAdversary S → Prop) :
    Game.SuccWithin (dyVRFConsistencyGame S keyDist) Within (fun _ _ => 0) := by
  intro n _ A _
  exact (succProbability_bind_pure_false (keyDist n) _ fun s _ => by
    rw [← PMF.bind_const (ProbComp.eval (A n ((S n).params.pk s))) (PMF.pure false)]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    ext b
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun ⟨x, y, π⟩ => ?_
    have hf :
        decide ((S n).params.verify ((S n).params.pk s) x y π ∧
          (S n).params.evalWithProof s x ≠ some ⟨y, π⟩) = false := by
      rw [decide_eq_false_iff_not]
      rintro ⟨hv, hne⟩
      exact hne (((S n).params.verify_iff_evalWithProof (S n).hnd (S n).hz s x y π).mp hv)
    simp only [hf]).le

/-! ### Concrete `0`-error single-point pseudorandomness and `1 / |GT|` full-group attack -/

/-- Single-point VRF target distinguisher: picks challenge point `x` and inspects candidate value
`y : (S n).GT`. -/
structure VRFPointDistinguisher {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n)) where
  /-- Stage 1: choose target input point `x : ZMod (q n)`. -/
  choose : ∀ n, ProbComp (ZMod (q n))
  /-- Stage 2: guess whether `(x, y)` came from the real VRF evaluation or ideal sampler. -/
  dist : ∀ n, ZMod (q n) → (S n).GT → ProbComp Bool

/-- Real single-point VRF game: samples admissible secret `s ← validInputs x` (`s + x ≠ 0`) and
hands `(x, params.eval s x)` to `D`. -/
noncomputable def dyVRFRealGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n))
    (D : VRFPointDistinguisher S) (n : ℕ) : Game :=
  (ProbComp.eval (D.choose n)).bind fun x =>
    (PMF.uniformOfFinset (validInputs x) (validInputs_nonempty x)).bind fun s =>
      ProbComp.eval (D.dist n x ((S n).params.eval s x))

/-- Ideal single-point game sampling `y` uniformly from `params.nonzeroTargetSpan`. -/
noncomputable def dyVRFIdealNonzeroGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (D : VRFPointDistinguisher S) (n : ℕ) : Game :=
  (ProbComp.eval (D.choose n)).bind fun x =>
    (PMF.uniformOfFinset (S n).params.nonzeroTargetSpan
      (S n).params.nonzeroTargetSpan_nonempty).bind fun y =>
        ProbComp.eval (D.dist n x y)

/-- Concrete `0`-error single-point VRF pseudorandomness against uniform `nonzeroTargetSpan`
(`Params.map_eval_validSecrets`) over arbitrary `Within`. -/
theorem dyVRFPointPR_indistinguishableWithin_nonzeroSpan {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) {Resource : Type*}
    (Within : ℕ → Resource → VRFPointDistinguisher S → Prop) :
    Game.IndistinguishableWithin (dyVRFRealGame S) (dyVRFIdealNonzeroGame S) Within
      (fun _ _ => 0) := by
  intro n _ D _
  have heq : dyVRFRealGame S D n = dyVRFIdealNonzeroGame S D n := by
    rw [dyVRFRealGame, dyVRFIdealNonzeroGame]
    refine congrArg (PMF.bind (ProbComp.eval (D.choose n))) (funext fun x => ?_)
    rw [← (S n).params.map_eval_validSecrets (S n).hz x, PMF.bind_map]
    rfl
  rw [heq, Game.advantage_self]

/-- Dual input-uniform `0`-error single-point VRF game over uniform admissible `x ← validInputs s`
at a fixed secret key `s`. -/
noncomputable def dyVRFInputRealGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (sk : ∀ n, ZMod (q n))
    (D : ∀ n, (S n).GT → ProbComp Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFinset (validInputs (sk n)) (validInputs_nonempty (sk n))).bind fun x =>
    ProbComp.eval (D n ((S n).params.eval (sk n) x))

/-- Ideal target distribution on `nonzeroTargetSpan` for `dyVRFInputRealGame`. -/
noncomputable def dyVRFInputIdealNonzeroGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (D : ∀ n, (S n).GT → ProbComp Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFinset (S n).params.nonzeroTargetSpan
    (S n).params.nonzeroTargetSpan_nonempty).bind fun y =>
      ProbComp.eval (D n y)

/-- Concrete `0`-error output pseudorandomness over uniform admissible inputs `validInputs (sk n)`
against uniform `nonzeroTargetSpan` (`Params.map_eval_validInputs`). -/
theorem dyVRFInputPR_indistinguishableWithin_nonzeroSpan {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (sk : ∀ n, ZMod (q n)) {Resource : Type*}
    (Within : ℕ → Resource → (∀ n, (S n).GT → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (dyVRFInputRealGame S sk) (dyVRFInputIdealNonzeroGame S)
      Within (fun _ _ => 0) := by
  intro n _ D _
  have heq : dyVRFInputRealGame S sk D n = dyVRFInputIdealNonzeroGame S D n := by
    rw [dyVRFInputRealGame, dyVRFInputIdealNonzeroGame,
      ← (S n).params.map_eval_validInputs (S n).hz (sk n), PMF.bind_map]
    rfl
  rw [heq, Game.advantage_self]

/-- Full-group ideal VRF game sampling `y` uniformly from all of `(S n).GT` (including `0`). -/
noncomputable def dyVRFFullGroupIdealGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) [∀ n, Fintype (S n).GT]
    (D : VRFPointDistinguisher S) (n : ℕ) : Game :=
  (ProbComp.eval (D.choose n)).bind fun x =>
    (PMF.uniformOfFintype (S n).GT).bind fun y =>
      ProbComp.eval (D.dist n x y)

/-- Explicit `0`-test distinguisher separating `nonzeroTargetSpan = GT \ {0}` from uniform on `GT`
by returning `decide (y = 0)`. -/
def zeroTargetDistinguisher {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] (S : ∀ n, Setup (q n)) :
    VRFPointDistinguisher S where
  choose _ := pure 0
  dist _ _ y := pure (decide (y = 0))

/-- Exact `0` success probability of `zeroTargetDistinguisher` in `dyVRFRealGame` when
`Fintype.card (S n).GT = q n`. -/
theorem succProbability_dyVRFReal_zeroTarget {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) [∀ n, Fintype (S n).GT]
    (hq : ∀ n, Fintype.card (S n).GT = q n) (n : ℕ) :
    Game.succProbability (dyVRFRealGame S (zeroTargetDistinguisher S) n) = 0 := by
  have heq : dyVRFRealGame S (zeroTargetDistinguisher S) n =
      (PMF.uniformOfFinset (S n).params.nonzeroTargetSpan
        (S n).params.nonzeroTargetSpan_nonempty).bind fun y => PMF.pure (decide (y = 0)) := by
    rw [dyVRFRealGame, zeroTargetDistinguisher]
    simp only [ProbComp.eval_pure, PMF.pure_bind, ← (S n).params.map_eval_validSecrets (S n).hz 0,
      PMF.bind_map]
    rfl
  have hspan : (S n).params.nonzeroTargetSpan = (Finset.univ : Finset (S n).GT).erase 0 :=
    (S n).params.nonzeroTargetSpan_eq_erase_zero (hq n) (S n).hz
  refine heq ▸ succProbability_bind_pure_false _ _ fun y hy => ?_
  rw [PMF.mem_support_uniformOfFinset_iff, hspan, Finset.mem_erase] at hy
  simp [hy.1]

/-- Exact `(Fintype.card (S n).GT : ℝ≥0)⁻¹` success probability of `zeroTargetDistinguisher` in
`dyVRFFullGroupIdealGame`. -/
theorem succProbability_dyVRFFullGroupIdeal_zeroTarget {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) [∀ n, Fintype (S n).GT] (n : ℕ) :
    Game.succProbability (dyVRFFullGroupIdealGame S (zeroTargetDistinguisher S) n) =
      (Fintype.card (S n).GT : ℝ≥0)⁻¹ := by
  have heq : (dyVRFFullGroupIdealGame S (zeroTargetDistinguisher S) n) true =
      (Fintype.card (S n).GT : ℝ≥0∞)⁻¹ := by
    rw [dyVRFFullGroupIdealGame, zeroTargetDistinguisher]
    simp only [ProbComp.eval_pure, PMF.pure_bind]
    rw [PMF.bind_apply, tsum_eq_single (0 : (S n).GT)]
    · simp [PMF.uniformOfFintype_apply]
    · intro y hy
      simp [hy]
  rw [Game.succProbability, heq, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- Exact `(Fintype.card (S n).GT : ℝ≥0)⁻¹` (`= 1 / |GT n|`) distinguishing advantage achieved by
`zeroTargetDistinguisher` between `dyVRFRealGame` and `dyVRFFullGroupIdealGame`. -/
theorem advantage_dyVRF_zeroTargetDistinguisher {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) [∀ n, Fintype (S n).GT]
    (hq : ∀ n, Fintype.card (S n).GT = q n) (n : ℕ) :
    Game.advantage (dyVRFRealGame S (zeroTargetDistinguisher S) n)
        (dyVRFFullGroupIdealGame S (zeroTargetDistinguisher S) n) =
      (Fintype.card (S n).GT : ℝ≥0)⁻¹ := by
  rw [Game.advantage, succProbability_dyVRFReal_zeroTarget S hq n,
    succProbability_dyVRFFullGroupIdeal_zeroTarget S n]
  simp [NNReal.nndist_eq]

/-- Any resource predicate `Within` admitting `zeroTargetDistinguisher` refutes full-group
`Game.IndistinguishableWithin` strictly below `(Fintype.card (S n).GT : ℝ≥0)⁻¹`
(`= 1 / |GT n|`). -/
theorem not_dyVRF_indistinguishableWithin_fullGroup_of_admits {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) [∀ n, Fintype (S n).GT]
    (hq : ∀ n, Fintype.card (S n).GT = q n) {Resource : Type*}
    (Within : ℕ → Resource → VRFPointDistinguisher S → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hD : Within n r (zeroTargetDistinguisher S))
    (hlt : ε n r < (Fintype.card (S n).GT : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin (dyVRFRealGame S) (dyVRFFullGroupIdealGame S) Within ε := by
  intro hind
  have heq := advantage_dyVRF_zeroTargetDistinguisher S hq n
  have hle := hind n r (zeroTargetDistinguisher S) hD
  rw [heq] at hle
  exact absurd hle hlt.not_ge

end Cslib.Crypto.DodisYampolskiyVRF
