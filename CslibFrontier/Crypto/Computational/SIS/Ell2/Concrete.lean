/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.Ell2
public import CslibFrontier.Crypto.Computational.SIS.Ajtai.Concrete
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete `ℓ₂`-SIS Security, Norm Transfers, and Pigeonhole Refutations

This module lifts the Euclidean (`ℓ₂`) short integer solution bounds of
`CslibFrontier/Crypto/Computational/SIS/Ell2.lean` to concrete resource-indexed games
(`Game.SuccWithin`), proving zero-overhead `ℓ_∞`/`ℓ₂` norm transfers, a conditional `ℓ₂`-SIS to
Ajtai CRHF step helper, and unconditional boundary refutations pinning Micciancio–Regev Lemma 5.2
(`√m · q^{n/m} ≤ β`).

## Main definitions

* `Cslib.Crypto.sisEll2FixedGame`, `Cslib.Crypto.sisEll2ConcreteGame`: fixed-dimension (arbitrary
  real `β`) and parameter-family `ℓ₂`-SIS `Game` experiments.

## Main results

* `Cslib.Crypto.sisEll2Fixed_succWithin_mono`, `Cslib.Crypto.sisEll2Concrete_succWithin_mono`:
  concrete monotonicity in the Euclidean norm bound.
* `Cslib.Crypto.sisEll2Concrete_succWithin_of_sis`,
  `Cslib.Crypto.sisConcrete_succWithin_of_sisEll2`: zero-overhead concrete `Game.SuccWithin`
  transfers between `ℓ_∞`-SIS and `ℓ₂`-SIS.
* `Cslib.Crypto.ajtaiWordHash_succWithin_of_sisEll2_reduction_le`: conditional concrete `ℓ₂`-SIS
  to Ajtai CRHF reduction step helper (`√(P.m κ) ≤ P.β κ`).
* `Cslib.Crypto.not_sisEll2Fixed_succWithin_of_pigeonhole`: unconditional MR07 Lemma 5.2 threshold
  refutation (`succProbability = 1` when `√m · q^{n/m} ≤ β`).

## References

* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007]
-/

public section

namespace Cslib.Crypto

open Probability
open scoped _root_.Matrix NNReal ENNReal

/-! ### Concrete `ℓ₂`-SIS games and norm-transfer bounds -/

section ConcreteEll2

/-- Fixed-dimension `ℓ₂`-SIS experiment with real Euclidean bound `β : ℝ`, packaged as a
`Game`. -/
@[expose] noncomputable def sisEll2FixedGame (q n m : ℕ) [NeZero q] (β : ℝ)
    (S : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ)) (_ : ℕ) : Game :=
  ProbComp.eval (sisEll2Experiment q β S)

/-- Family-indexed `ℓ₂`-SIS experiment packaged as a `Game` at security parameter `κ`. -/
@[expose] noncomputable def sisEll2ConcreteGame (P : SISParams) (S : P.Solver) (κ : ℕ) : Game :=
  sisEll2FixedGame (P.q κ) (P.n κ) (P.m κ) (P.β κ : ℝ) (S κ) κ

/-- Monotonicity of fixed-dimension `ℓ₂`-SIS `Game.SuccWithin` in the Euclidean bound `β ≤ β'`. -/
theorem sisEll2Fixed_succWithin_mono {q n m : ℕ} [NeZero q] {β β' : ℝ} (hβ : β ≤ β')
    {Resource : Type*} {Within : ℕ → Resource →
      (Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ)) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (h : Game.SuccWithin (sisEll2FixedGame q n m β') Within ε) :
    Game.SuccWithin (sisEll2FixedGame q n m β) Within ε :=
  fun κ r S hw =>
    le_trans (sisEll2Advantage_mono q hβ S) (h κ r S hw)

/-- Monotonicity of family-indexed `ℓ₂`-SIS `Game.SuccWithin` under `β ≤ β'`. -/
theorem sisEll2Concrete_succWithin_mono (P : SISParams) {β' : ℕ → ℕ}
    (hβ : ∀ κ, P.β κ ≤ β' κ)
    {Resource : Type*} {Within : ℕ → Resource → P.Solver → Prop} {ε : ℕ → Resource → ℝ≥0}
    (h : Game.SuccWithin (sisEll2ConcreteGame { P with β := β' }) Within ε) :
    Game.SuccWithin (sisEll2ConcreteGame P) Within ε :=
  fun κ r S hw =>
    le_trans (sisEll2Advantage_mono (P.q κ) (by exact_mod_cast hβ κ) (S κ)) (h κ r S hw)

/-- Every concrete `ℓ_∞`-SIS security bound implies concrete `ℓ₂`-SIS security at the same norm
bound `P.β` and exact same resource predicate `Within`. -/
theorem sisEll2Concrete_succWithin_of_sis (P : SISParams)
    {Resource : Type*} {Within : ℕ → Resource → P.Solver → Prop} {ε : ℕ → Resource → ℝ≥0}
    (h : Game.SuccWithin (sisConcreteGame P) Within ε) :
    Game.SuccWithin (sisEll2ConcreteGame P) Within ε :=
  fun κ r S hw =>
    le_trans (sisEll2Advantage_le_sisAdvantage (P.q κ) (P.β κ) (S κ)) (h κ r S hw)

/-- Whenever `√(P.m κ) · β₁ κ ≤ P.β κ`, concrete `ℓ₂`-SIS security for `P` implies concrete
`ℓ_∞`-SIS security for `{ P with β := β₁ }` at the exact same resource predicate `Within`. -/
theorem sisConcrete_succWithin_of_sisEll2 (P : SISParams) {β₁ : ℕ → ℕ}
    (hβ : ∀ κ, Real.sqrt (P.m κ) * (β₁ κ : ℝ) ≤ (P.β κ : ℝ))
    {Resource : Type*} {Within : ℕ → Resource → P.Solver → Prop} {ε : ℕ → Resource → ℝ≥0}
    (h : Game.SuccWithin (sisEll2ConcreteGame P) Within ε) :
    Game.SuccWithin (sisConcreteGame { P with β := β₁ }) Within ε :=
  fun κ r S hw =>
    le_trans (sisAdvantage_le_sisEll2Advantage (P.q κ) (hβ κ) (S κ)) (h κ r S hw)

end ConcreteEll2

/-! ### Conditional `ℓ₂`-SIS to Ajtai transfer and boundary refutations -/

section RefutationsAndBridge

/-- Conditional concrete step helper transferring `ℓ₂`-SIS hardness (`√(P.m κ) ≤ P.β κ`) to
Ajtai word-hash collision resistance under matching `Within` and `mapRes`. Makes no PPT or
description-size claim on arbitrary `Within` (`#5285`, `#11120`). -/
theorem ajtaiWordHash_succWithin_of_sisEll2_reduction_le (P : SISParams)
    (hβ : ∀ κ, Real.sqrt (P.m κ) ≤ (P.β κ : ℝ))
    {ResourceF ResourceS : Type*}
    {WithinF : ℕ → ResourceF → CollisionFinderFor P.Input → Prop}
    {WithinS : ℕ → ResourceS → P.Solver → Prop}
    (mapRes : ℕ → ResourceF → ResourceS)
    {ε : ℕ → ResourceS → ℝ≥0}
    (hred : ∀ κ r F, WithinF κ r F → WithinS κ (mapRes κ r) (ajtaiWordCollisionToSIS P F))
    (hEll2 : Game.SuccWithin (sisEll2ConcreteGame P) WithinS ε) :
    Game.SuccWithin (ajtaiWordCollisionGame P) WithinF (fun κ r => ε κ (mapRes κ r)) := by
  intro κ r F hw
  let P1 : SISParams := { P with β := fun _ => 1 }
  let F1 : CollisionFinderFor P1.Input := fun κ' x => F κ' ⟨x.secParam, x.matrix⟩
  have hgame : ajtaiWordCollisionGame P F κ = ajtaiWordCollisionGame P1 F1 κ := by
    simp only [ajtaiWordCollisionGame, collisionGameFor, Game.withSetup, collisionExperiment,
      ajtaiSetup, ajtaiWordHash, isCollisionFor, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_map, Function.comp_def, P1, F1]
    rfl
  have hcol1 : Game.succProbability (ajtaiWordCollisionGame P F κ) ≤
      sisAdvantage (P.q κ) 1 (ajtaiWordCollisionToSIS P F κ) := by
    rw [hgame]
    exact succProbability_collisionGameFor_ajtaiWordHash_le F1 (show 1 ≤ P1.β κ from le_rfl)
  have hβ1 : Real.sqrt (P.m κ) * ((1 : ℕ) : ℝ) ≤ (P.β κ : ℝ) := by
    simpa only [Nat.cast_one, mul_one] using hβ κ
  have hnorm : sisAdvantage (P.q κ) 1 (ajtaiWordCollisionToSIS P F κ) ≤
      sisEll2Advantage (P.q κ) (P.β κ) (ajtaiWordCollisionToSIS P F κ) :=
    sisAdvantage_le_sisEll2Advantage (P.q κ) hβ1 (ajtaiWordCollisionToSIS P F κ)
  exact (hcol1.trans hnorm).trans
    (hEll2 κ (mapRes κ r) (ajtaiWordCollisionToSIS P F) (hred κ r F hw))

/-- **MR07 Lemma 5.2 threshold refutation:** whenever `0 < m` and `√m · q^{n/m} ≤ β`, every matrix
`A` admits an `ℓ₂`-SIS solution by `SIS.exists_isEll2Solution`, so an unbounded searcher achieves
`succProbability = 1` and refutes any bound `ε < 1`. -/
theorem not_sisEll2Fixed_succWithin_of_pigeonhole {q n m : ℕ} [NeZero q] (hm : 0 < m)
    {β : ℝ} (hβ : Real.sqrt m * (q : ℝ) ^ ((n : ℝ) / m) ≤ β)
    {ε : ℝ≥0} (hε : ε < 1) :
    ¬ Game.SuccWithin (sisEll2FixedGame q n m β) (fun _ (_ : Unit) _ => True)
        (fun _ _ => ε) := by
  intro h
  classical
  let witness : Matrix (Fin n) (Fin m) (ZMod q) → Fin m → ℤ := fun A =>
    Classical.choose (SIS.exists_isEll2Solution hm A hβ)
  have hwit : ∀ A, SIS.IsEll2Solution A β (witness A) := fun A =>
    Classical.choose_spec (SIS.exists_isEll2Solution hm A hβ)
  have h1 : Game.succProbability (sisEll2FixedGame q n m β (fun A => pure (witness A)) 0) = 1 := by
    rw [sisEll2FixedGame, sisEll2Experiment, Game.succProbability]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    have hev : (ProbComp.eval (ProbComp.uniform (Matrix (Fin n) (Fin m) (ZMod q)))).bind
        (fun A => PMF.pure (@decide (SIS.IsEll2Solution A β (witness A))
          (Classical.propDecidable _))) = PMF.pure true := by
      trans ((ProbComp.eval (ProbComp.uniform (Matrix (Fin n) (Fin m) (ZMod q)))).bind
        fun _ => PMF.pure true)
      · congr 1
        funext A
        simp [hwit A]
      · exact PMF.bind_const _ (PMF.pure true)
    rw [hev, PMF.pure_apply]
    simp
  have hle := h 0 () (fun A => pure (witness A)) trivial
  rw [h1] at hle
  exact not_lt_of_ge hle hε

end RefutationsAndBridge

end Cslib.Crypto
