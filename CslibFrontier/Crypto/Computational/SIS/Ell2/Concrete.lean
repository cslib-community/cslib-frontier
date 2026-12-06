/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.Ell2
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.SIS.Ajtai.Concrete
import CslibFrontier.Crypto.Game.Order

/-!
# Concrete `ℓ₂`-SIS Games and Unconditional Boundary Refutations

Packages the Euclidean (`ℓ₂`) short integer solution experiment of
`CslibFrontier/Crypto/Computational/SIS/Ell2.lean` as fixed-dimension and family-indexed `Game`s
(`sisEll2FixedGame`, `sisEll2ConcreteGame`), exposes the Micciancio–Regev Lemma 5.2 pigeonhole
solver (`pigeonholeEll2FixedSolver`, `pigeonholeEll2Solver`), and proves unconditional boundary
refutations:

* **MR07 Lemma 5.2 threshold (`√m · q^{n/m} ≤ β`, `0 < m`)**: the pigeonhole solver succeeds with
  probability `1` (`succProbability_sisEll2FixedGame_pigeonhole`,
  `succProbability_sisEll2ConcreteGame_pigeonhole`), refuting `Game.SuccWithin` for any
  `(Within, ε)` admitting it with `ε κ r < 1`.
* **Trivial norm regime (`q ≤ β`, `0 < m`)**: `qBasisSolver` (`q · e₀` has `‖q · e₀‖₂ = q ≤ β`)
  refutes asymptotic `SISEll2 P` whenever `P.m` (in unary) and `P.q` (in binary) are computable
  in polynomial time and `0 < P.m κ ∧ P.q κ ≤ P.β κ` holds infinitely often
  (`not_sisEll2_of_q_le_beta`).

## Main definitions

* `Cslib.Crypto.sisEll2FixedGame`, `Cslib.Crypto.sisEll2ConcreteGame`: fixed-dimension (real
  bound `β : ℝ`) and parameter-family `ℓ₂`-SIS `Game` experiments.
* `Cslib.Crypto.pigeonholeEll2FixedSolver`, `Cslib.Crypto.pigeonholeEll2Solver`: explicit
  MR07 Lemma 5.2 pigeonhole solvers.

## Main results

* `Cslib.Crypto.succProbability_sisEll2FixedGame_pigeonhole`,
  `Cslib.Crypto.not_sisEll2Fixed_succWithin_of_pigeonhole`: fixed-dimension MR07 probability-`1`
  law and `Game.SuccWithin` refutation.
* `Cslib.Crypto.succProbability_sisEll2ConcreteGame_pigeonhole`,
  `Cslib.Crypto.not_sisEll2Concrete_succWithin_of_pigeonhole`: family-level MR07 probability-`1`
  law and `Game.SuccWithin` refutation.
* `Cslib.Crypto.not_sisEll2_of_q_le_beta`: asymptotic `¬ SISEll2 P` converse when `q ≤ β` holds
  infinitely often.

## References

* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007] (§5.1, Lemma 5.2, p. 17)
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped _root_.Matrix NNReal

section ConcreteEll2

/-- Fixed-dimension `ℓ₂`-SIS experiment with real Euclidean bound `β : ℝ`, packaged as a
`Game`. -/
@[expose] noncomputable def sisEll2FixedGame (q n m : ℕ) [NeZero q] (β : ℝ)
    (S : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ)) (_ : ℕ) : Game :=
  ProbComp.eval (sisEll2Experiment q β S)

/-- Family-indexed `ℓ₂`-SIS experiment packaged as a `Game` at security parameter `κ`. -/
@[expose] noncomputable def sisEll2ConcreteGame (P : SISParams) (S : P.Solver) (κ : ℕ) : Game :=
  sisEll2FixedGame (P.q κ) (P.n κ) (P.m κ) (P.β κ : ℝ) (S κ) κ

/-- Explicit fixed-dimension MR07 Lemma 5.2 pigeonhole solver returning an `ℓ₂`-SIS solution when
`0 < m` and `√m · q^{n/m} ≤ β`, and `0` otherwise. -/
@[expose] noncomputable def pigeonholeEll2FixedSolver (q n m : ℕ) [NeZero q] (β : ℝ) :
    Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ) :=
  fun A => by
    classical
    exact pure <|
      if h : 0 < m ∧ Real.sqrt m * (q : ℝ) ^ ((n : ℝ) / m) ≤ β then
        Classical.choose (SIS.exists_isEll2Solution h.1 A h.2)
      else
        0

/-- Family-indexed MR07 Lemma 5.2 pigeonhole solver. -/
@[expose] noncomputable def pigeonholeEll2Solver (P : SISParams) : P.Solver :=
  fun κ => pigeonholeEll2FixedSolver (P.q κ) (P.n κ) (P.m κ) (P.β κ : ℝ)

private theorem succProbability_sisEll2FixedGame_pure_of_forall {q n m : ℕ} [NeZero q] {β : ℝ}
    (wit : Matrix (Fin n) (Fin m) (ZMod q) → Fin m → ℤ)
    (h : ∀ A, SIS.IsEll2Solution A β (wit A)) (κ : ℕ) :
    Game.succProbability (sisEll2FixedGame q n m β (fun A => pure (wit A)) κ) = 1 := by
  rw [sisEll2FixedGame, sisEll2Experiment]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  simpa using Game.succProbability_bind_eq_one_of_forall
    (ProbComp.eval (ProbComp.uniform (Matrix (Fin n) (Fin m) (ZMod q))))
    (fun A => PMF.pure (wit A))
    (fun A z => SIS.IsEll2Solution A β z)
    fun A _ z hz => by
      rw [(PMF.mem_support_pure_iff _ _).mp hz]
      exact h A

/-- **MR07 Lemma 5.2 probability-`1` law**: whenever `0 < m` and `√m · q^{n/m} ≤ β`,
`pigeonholeEll2FixedSolver` wins `sisEll2FixedGame` with probability `1` at every `κ`. -/
theorem succProbability_sisEll2FixedGame_pigeonhole {q n m : ℕ} [NeZero q] (hm : 0 < m)
    {β : ℝ} (hβ : Real.sqrt m * (q : ℝ) ^ ((n : ℝ) / m) ≤ β) (κ : ℕ) :
    Game.succProbability
      (sisEll2FixedGame q n m β (pigeonholeEll2FixedSolver q n m β) κ) = 1 := by
  classical
  let wit : Matrix (Fin n) (Fin m) (ZMod q) → Fin m → ℤ :=
    fun A => Classical.choose (SIS.exists_isEll2Solution hm A hβ)
  have heq : pigeonholeEll2FixedSolver q n m β = fun A => pure (wit A) := by
    funext A
    simp [pigeonholeEll2FixedSolver, hm, hβ, wit]
  rw [heq]
  exact succProbability_sisEll2FixedGame_pure_of_forall wit
    (fun A => Classical.choose_spec (SIS.exists_isEll2Solution hm A hβ)) κ

/-- **MR07 Lemma 5.2 fixed-dimension refutation**: for any `(Within, ε)` admitting
`pigeonholeEll2FixedSolver q n m β` at `(κ, r)` with `ε κ r < 1`, `Game.SuccWithin` fails. -/
theorem not_sisEll2Fixed_succWithin_of_pigeonhole {q n m : ℕ} [NeZero q] {Resource : Type*}
    {Within : ℕ → Resource → (Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource) (hm : 0 < m)
    {β : ℝ} (hβ : Real.sqrt m * (q : ℝ) ^ ((n : ℝ) / m) ≤ β)
    (hadmit : Within κ r (pigeonholeEll2FixedSolver q n m β)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (sisEll2FixedGame q n m β) Within ε := by
  intro h
  have hle := h κ r (pigeonholeEll2FixedSolver q n m β) hadmit
  rw [succProbability_sisEll2FixedGame_pigeonhole hm hβ κ] at hle
  exact not_lt_of_ge hle hε

/-- **MR07 Lemma 5.2 family probability-`1` law**: whenever `0 < P.m κ` and
`√(P.m κ) · (P.q κ)^{P.n κ / P.m κ} ≤ P.β κ`, `pigeonholeEll2Solver P` succeeds in
`sisEll2ConcreteGame P` with probability `1` at `κ`. -/
theorem succProbability_sisEll2ConcreteGame_pigeonhole (P : SISParams) (κ : ℕ)
    (hm : 0 < P.m κ)
    (hβ : Real.sqrt (P.m κ) * (P.q κ : ℝ) ^ ((P.n κ : ℝ) / P.m κ) ≤ (P.β κ : ℝ)) :
    Game.succProbability (sisEll2ConcreteGame P (pigeonholeEll2Solver P) κ) = 1 :=
  succProbability_sisEll2FixedGame_pigeonhole hm hβ κ

/-- **MR07 Lemma 5.2 family refutation**: for any `(Within, ε)` admitting `pigeonholeEll2Solver P`
at `(κ, r)` with `ε κ r < 1` and `√(P.m κ) · (P.q κ)^{P.n κ / P.m κ} ≤ P.β κ`, `Game.SuccWithin`
fails. -/
theorem not_sisEll2Concrete_succWithin_of_pigeonhole (P : SISParams) {Resource : Type*}
    {Within : ℕ → Resource → P.Solver → Prop} {ε : ℕ → Resource → ℝ≥0}
    (κ : ℕ) (r : Resource) (hm : 0 < P.m κ)
    (hβ : Real.sqrt (P.m κ) * (P.q κ : ℝ) ^ ((P.n κ : ℝ) / P.m κ) ≤ (P.β κ : ℝ))
    (hadmit : Within κ r (pigeonholeEll2Solver P)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (sisEll2ConcreteGame P) Within ε := by
  intro h
  have hle := h κ r (pigeonholeEll2Solver P) hadmit
  rw [succProbability_sisEll2ConcreteGame_pigeonhole P κ hm hβ] at hle
  exact not_lt_of_ge hle hε

/-- **Asymptotic `q ≤ β` converse (`¬ SISEll2 P`)**: because `‖q · e₀‖₂ = q`, `qBasisSolver P`
solves `ℓ₂`-SIS with probability `1` whenever `0 < P.m κ ∧ P.q κ ≤ P.β κ`, refuting `SISEll2 P`
when `P.m` (unary) and `P.q` (binary) are polytime and `q ≤ β` holds infinitely often. -/
theorem not_sisEll2_of_q_le_beta (P : SISParams)
    (hm : ComputableInPolyTime P.m encUnary encUnary)
    (hq : ComputableInPolyTime P.q encUnary encNat)
    (hfreq : ∃ᶠ κ in Filter.atTop, 0 < P.m κ ∧ P.q κ ≤ P.β κ) :
    ¬ SISEll2 P := by
  intro hSIS
  have hev : ∀ᶠ κ in Filter.atTop,
      sisEll2Advantage (P.q κ) (P.β κ : ℝ) (qBasisSolver P κ) < 1 := by
    simpa using (hSIS (qBasisSolver P) (isPPT_qBasisSolver P hm hq) 0).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1))
  obtain ⟨κ, ⟨hmκ, hqβ⟩, hlt1⟩ := (hfreq.and_eventually hev).exists
  have hsol : ∀ A : Matrix (Fin (P.n κ)) (Fin (P.m κ)) (ZMod (P.q κ)),
      SIS.IsEll2Solution A (P.β κ : ℝ) (qBasisVec (P.q κ) (P.m κ)) := by
    intro A
    have hinf := isSolution_qBasisVec hmκ hqβ A
    refine ⟨hinf.1, ?_, hinf.2.2⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq]
    have hsum : (∑ i : Fin (P.m κ), ‖(qBasisVec (P.q κ) (P.m κ) i : ℝ)‖ ^ 2) =
        (P.q κ : ℝ) ^ 2 := by
      have hite : (∑ i : Fin (P.m κ), if i = ⟨0, hmκ⟩ then (P.q κ : ℝ) ^ 2 else 0) =
          (P.q κ : ℝ) ^ 2 := by simp
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hite
      by_cases hi : i.val = 0 <;> simp [qBasisVec, hi, Fin.ext_iff]
    rw [hsum]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hqβ) 2
  have h1 : sisEll2Advantage (P.q κ) (P.β κ : ℝ) (qBasisSolver P κ) = 1 :=
    succProbability_sisEll2FixedGame_pure_of_forall (fun _ => qBasisVec (P.q κ) (P.m κ)) hsol κ
  rw [h1] at hlt1
  exact lt_irrefl 1 hlt1

end ConcreteEll2

end Cslib.Crypto
