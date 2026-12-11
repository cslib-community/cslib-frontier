/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.Commuting
public import CslibFrontier.Foundations.Quantum.Algebra.MaxEntangled
public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.Pauli
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.Quantum.Algebra.JointMeasurement
import CslibFrontier.Probability.PMF.Event

/-!
# The magic square game

The **magic square game** in the row–column form of
[Brassard, Broadbent and Tapp, §5.1–5.3][BrassardBroadbentTapp2005] (arXiv:quant-ph/0407221v3,
PDF pp. 21–23): the referee picks a row `r` and a column `c` of a `3 × 3` grid uniformly. Alice
fills row `r` with three bits of even parity, Bob fills column `c` with three bits of odd parity,
and they win when they agree on the shared cell `(r, c)` (`Cslib.PCP.TwoProverGame.magicSquare`).
The square of two-qubit Pauli observables behind it is due to [Mermin][Mermin1990] and
[Peres][Peres1990], who used it for the contextuality of a single system;
[Aravind, §2–3][Aravind2004] made it a game for two observers who are each asked one of all six
lines.

No classical strategy wins with certainty: a grid whose rows have even parity has an even total,
and one whose columns have odd parity has an odd total, so every deterministic strategy loses on
some question. The classical value is exactly `8/9`
(`Cslib.PCP.TwoProverGame.value_magicSquare`).

Entangled provers win with certainty. An *operator solution* replaces the bits by `±1`
observables: self-adjoint involutions `X_{rc}` that commute along each row and each column, whose
rows multiply to `1` and whose columns multiply to `-1`. If Bob holds observables `Y_{rc}` that
commute with Alice's and agree with them perfectly in the shared state, `X_{rc} ≈ Y_{rc}` with error
`0`, then measuring the rows and columns jointly wins with probability `1`
(`Cslib.PCP.TwoProverGame.MagicSquareSolution.commutingWinProb_strategy`). This holds in every
commuting-operator model. It is an algebraic formulation, for this row–column game, of the
direction "operator solution ⇒ perfect strategy" that
[Cleve and Mittal, §2][CleveMittal2014] (arXiv:1209.2729v1, pp. 2–3) prove for
constraint–variable games with the finite-dimensional maximally entangled transpose strategy. The
two-qubit Pauli square of Mermin and Peres is an operator solution, and two EPR pairs make the
agreement perfect, so the entangled value of the magic square is `1`
(`Cslib.PCP.TwoProverGame.quantumValue_magicSquare`).

## Main definitions

* `Cslib.PCP.TwoProverGame.magicSquare`: the magic square game.
* `Cslib.PCP.TwoProverGame.MagicSquareSolution`: operator solutions.
* `Cslib.PCP.TwoProverGame.pauliSolution`: the Mermin–Peres square of two-qubit Pauli observables.
* `Cslib.PCP.TwoProverGame.magicSquareStrategy`: the perfect strategy on two EPR pairs.

## Main results

* `Cslib.PCP.TwoProverGame.value_magicSquare`: the classical value is `8/9`.
* `Cslib.PCP.TwoProverGame.MagicSquareSolution.commutingWinProb_strategy`: operator solutions
  with perfect agreement win with certainty.
* `Cslib.PCP.TwoProverGame.quantumValue_magicSquare`: the entangled value is `1`.
* `Cslib.PCP.TwoProverGame.value_magicSquare_lt_quantumValue`: entanglement strictly helps.

## References

* [G. Brassard, A. Broadbent and A. Tapp, *Quantum pseudo-telepathy*][BrassardBroadbentTapp2005]
* [N. D. Mermin, *Simple unified form for the major no-hidden-variables theorems*][Mermin1990]
* [A. Peres, *Incompatible results of quantum measurements*][Peres1990]
* [P. K. Aravind, *Quantum mysteries revisited again*][Aravind2004]
* [R. Cleve and R. Mittal, *Characterization of binary constraint system
  games*][CleveMittal2014]
-/

@[expose] public section

namespace Cslib.PCP

namespace TwoProverGame

/-- The parity `a₀ ⊕ a₁ ⊕ a₂` of three bits. -/
def xor₃ : Bool × Bool × Bool → Bool
  | (a₀, a₁, a₂) => (a₀ ^^ a₁) ^^ a₂

/-- The entry `i` of three bits. -/
def entry₃ : Bool × Bool × Bool → Fin 3 → Bool
  | (a₀, a₁, a₂) => ![a₀, a₁, a₂]

/-- The **magic square game**: uniform row `r` and column `c`; Alice answers a row of even parity
and Bob a column of odd parity, and they win when they agree on the cell `(r, c)`. -/
noncomputable def magicSquare :
    TwoProverGame (Fin 3) (Fin 3) (Bool × Bool × Bool) (Bool × Bool × Bool) where
  questions := Cslib.Probability.PMF.uniformOfFintype (Fin 3 × Fin 3)
  accepts r c a b := xor₃ a = false ∧ xor₃ b = true ∧ entry₃ a c = entry₃ b r

instance (r c : Fin 3) (a b : Bool × Bool × Bool) : Decidable (magicSquare.accepts r c a b) :=
  inferInstanceAs (Decidable (xor₃ a = false ∧ xor₃ b = true ∧ entry₃ a c = entry₃ b r))

theorem magicSquare_questions_apply (r c : Fin 3) :
    (magicSquare.questions (r, c)).toReal = 1 / 9 := by
  simp only [magicSquare, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod,
    Fintype.card_fin, Nat.reduceMul, ENNReal.toReal_inv, Nat.cast_ofNat, ENNReal.toReal_ofNat,
    one_div]

/-- Every deterministic strategy loses on some question: rows of even parity and columns of odd
parity cannot agree on all nine cells. -/
theorem exists_not_accepts_magicSquare (ha hb : Fin 3 → Bool × Bool × Bool) :
    ∃ r c, ¬ magicSquare.accepts r c (ha r) (hb c) := by
  by_contra! h
  have hxor : ∀ x : Bool × Bool × Bool, ((entry₃ x 0 ^^ entry₃ x 1) ^^ entry₃ x 2) = xor₃ x
    | (_, _, _) => rfl
  let g (r c : Fin 3) : Bool := entry₃ (ha r) c
  have hrow (r : Fin 3) : ((g r 0 ^^ g r 1) ^^ g r 2) = false :=
    let ⟨heven, _, _⟩ := h r 0; (hxor _).trans heven
  have hcol (c : Fin 3) : ((g 0 c ^^ g 1 c) ^^ g 2 c) = true := by
    obtain ⟨_, hodd, h0⟩ := h 0 c
    obtain ⟨_, _, h1⟩ := h 1 c
    obtain ⟨_, _, h2⟩ := h 2 c
    simp only [g, h0, h1, h2]
    exact (hxor _).trans hodd
  have htot :
      ((((g 0 0 ^^ g 0 1) ^^ g 0 2) ^^ ((g 1 0 ^^ g 1 1) ^^ g 1 2)) ^^
        ((g 2 0 ^^ g 2 1) ^^ g 2 2)) =
      ((((g 0 0 ^^ g 1 0) ^^ g 2 0) ^^ ((g 0 1 ^^ g 1 1) ^^ g 2 1)) ^^
        ((g 0 2 ^^ g 1 2) ^^ g 2 2)) := by
    have : Std.Commutative xor := ⟨Bool.xor_comm⟩; ac_rfl
  simp only [hrow, hcol, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
    Bool.false_eq_true] at htot

/-- Every deterministic strategy wins the magic square with probability at most `8/9`. -/
theorem winProb_magicSquare_le (ha hb : Fin 3 → Bool × Bool × Bool) :
    magicSquare.winProb ha hb ≤ 8 / 9 := by
  obtain ⟨r, c, hrc⟩ := exists_not_accepts_magicSquare ha hb
  rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (r, c)), ite_eq_right (by simpa using hrc),
    zero_add]
  calc _ ≤ ∑ _q ∈ Finset.univ.erase (r, c), (1 / 9 : ℝ) := Finset.sum_le_sum fun (r', c') _ => by
          split_ifs
          · rw [magicSquare_questions_apply]
          · norm_num
    _ = 8 / 9 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      norm_num

/-- A deterministic strategy that loses only on the cell `(2, 2)`. -/
theorem winProb_magicSquare_eq :
    magicSquare.winProb (fun r => if r = 2 then (true, true, false) else (false, false, false))
      (fun _ => (false, false, true)) = 8 / 9 := by
  rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  simp only [Set.mem_ofPred_eq, magicSquare, Cslib.Probability.PMF.uniformOfFintype_apply,
    Fintype.card_prod, Fintype.card_fin, Nat.reduceMul, ENNReal.toReal_inv, Nat.cast_ofNat,
    ENNReal.toReal_ofNat, Fintype.sum_prod_type, Fin.sum_univ_three, xor₃, entry₃, Fin.reduceEq,
    ↓reduceIte, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, and_self, and_false]
  norm_num

/-- The classical value of the magic square is at most `8/9`. -/
theorem value_magicSquare_le : magicSquare.value ≤ 8 / 9 :=
  ciSup_le fun ha => ciSup_le fun hb => winProb_magicSquare_le ha hb

/-- The classical value of the magic square is `8/9`. -/
theorem value_magicSquare : magicSquare.value = 8 / 9 :=
  le_antisymm value_magicSquare_le (winProb_magicSquare_eq ▸ magicSquare.winProb_le_value _ _)

end TwoProverGame

/-! ### Operator solutions -/

section Operator

open Quantum TwoProverGame
open BitString (signVal)

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]

omit [Algebra ℂ 𝒜] in
private theorem mul₃_comm_rev {a b c : 𝒜} (hab : Commute a b) (hac : Commute a c)
    (hbc : Commute b c) : a * b * c = c * b * a := by
  rw [hab.eq, mul_assoc, hac.eq, ← mul_assoc, hbc.eq]

private theorem jointProj_fin3 (O : Fin 3 → 𝒜) (hO : ∀ i j, Commute (O i) (O j))
    (a : Bool × Bool × Bool) :
    jointProj O hO (entry₃ a) = signProj₃ (O 0) (O 1) (O 2) a := by
  have := isMulCommutative_jointAlg O hO
  obtain ⟨a₀, a₁, a₂⟩ := a
  simp only [jointProj, Fin.prod_univ_three, map_mul, val_jointSignProj, signProj₃, entry₃,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private theorem jointProd_fin3 (O : Fin 3 → 𝒜) (hO : ∀ i j, Commute (O i) (O j)) :
    jointProd O hO = O 0 * O 1 * O 2 := by
  have := isMulCommutative_jointAlg O hO
  simp only [jointProd, Fin.prod_univ_three, map_mul, Subalgebra.coe_val]

/-- The joint projection onto outcomes whose sign differs from the product of three commuting
involutions vanishes: if `O₀O₁O₂ = σ_t`, then `P_{a₀}P_{a₁}P_{a₂} = 0` unless `a₀ ⊕ a₁ ⊕ a₂ = t`. -/
theorem signProj₃_eq_zero {O₀ O₁ O₂ : 𝒜} (h₀ : O₀ * O₀ = 1) (h₁ : O₁ * O₁ = 1)
    (h₂ : O₂ * O₂ = 1) (c₀₁ : Commute O₀ O₁) (c₀₂ : Commute O₀ O₂) (c₁₂ : Commute O₁ O₂)
    {t : Bool} (hprod : O₀ * O₁ * O₂ = (signVal t : ℂ) • 1) {a : Bool × Bool × Bool}
    (ha : xor₃ a ≠ t) : signProj₃ O₀ O₁ O₂ a = 0 := by
  let O : Fin 3 → 𝒜 := ![O₀, O₁, O₂]
  have hO : ∀ i j, Commute (O i) (O j) := fun i j => by
    fin_cases i <;> fin_cases j <;>
      first | exact Commute.refl _ | exact c₀₁ | exact c₀₂ | exact c₁₂ |
        exact c₀₁.symm | exact c₀₂.symm | exact c₁₂.symm
  rw [show signProj₃ O₀ O₁ O₂ a = jointProj O hO (entry₃ a) from (jointProj_fin3 O hO a).symm]
  refine jointProj_eq_zero O hO (fun i => by fin_cases i <;> assumption)
    (by rw [jointProd_fin3]; exact hprod) fun h => ?_
  obtain ⟨a₀, a₁, a₂⟩ := a
  simp only [Fin.prod_univ_three, entry₃, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ← Complex.ofReal_mul, ← BitString.signVal_xor] at h
  cases h1 : (a₀ ^^ a₁) ^^ a₂ <;> cases t <;>
    simp [xor₃, signVal, h1] at ha h <;> norm_num at h

end Operator

namespace TwoProverGame

open Quantum

/-- An **operator solution** of the magic square: `±1` observables commuting along each row and
each column, the rows multiplying to `1` and the columns to `-1`. -/
structure MagicSquareSolution (𝒜 : Type*) [Ring 𝒜] [StarRing 𝒜] where
  /-- The observable in row `r` and column `c`. -/
  op : Fin 3 → Fin 3 → 𝒜
  isSelfAdjoint : ∀ r c, IsSelfAdjoint (op r c)
  mul_self : ∀ r c, op r c * op r c = 1
  commute_row : ∀ r c c', Commute (op r c) (op r c')
  commute_col : ∀ r r' c, Commute (op r c) (op r' c)
  row_mul : ∀ r, op r 0 * op r 1 * op r 2 = 1
  col_mul : ∀ c, op 0 c * op 1 c * op 2 c = -1

namespace MagicSquareSolution

variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [Algebra ℂ 𝒜]
  [StarModule ℂ 𝒜] (X : MagicSquareSolution 𝒜)

/-- The joint measurement of the observables of row `r`. -/
noncomputable def rowMeasurement (r : Fin 3) : Measurement (Bool × Bool × Bool) 𝒜 :=
  Measurement.ofInvolution₃ (X.isSelfAdjoint r 0) (X.isSelfAdjoint r 1) (X.isSelfAdjoint r 2)
    (X.mul_self r 0) (X.mul_self r 1) (X.mul_self r 2) (X.commute_row r 0 1)
    (X.commute_row r 0 2) (X.commute_row r 1 2)

/-- The joint measurement of the observables of column `c`. -/
noncomputable def colMeasurement (c : Fin 3) : Measurement (Bool × Bool × Bool) 𝒜 :=
  Measurement.ofInvolution₃ (X.isSelfAdjoint 0 c) (X.isSelfAdjoint 1 c) (X.isSelfAdjoint 2 c)
    (X.mul_self 0 c) (X.mul_self 1 c) (X.mul_self 2 c) (X.commute_col 0 1 c)
    (X.commute_col 0 2 c) (X.commute_col 1 2 c)

theorem rowMeasurement_effect (r : Fin 3) (a : Bool × Bool × Bool) :
    (X.rowMeasurement r).effect a = signProj₃ (X.op r 0) (X.op r 1) (X.op r 2) a :=
  rfl

theorem colMeasurement_effect (c : Fin 3) (b : Bool × Bool × Bool) :
    (X.colMeasurement c).effect b = signProj₃ (X.op 0 c) (X.op 1 c) (X.op 2 c) b :=
  rfl

/-- A row is measured with even parity: the other outcomes have effect `0`. -/
theorem rowMeasurement_effect_eq_zero {r : Fin 3} {a : Bool × Bool × Bool}
    (ha : xor₃ a ≠ false) : (X.rowMeasurement r).effect a = 0 :=
  signProj₃_eq_zero (X.mul_self r 0) (X.mul_self r 1) (X.mul_self r 2) (X.commute_row r 0 1)
    (X.commute_row r 0 2) (X.commute_row r 1 2)
    (by rw [X.row_mul, BitString.signVal_false, Complex.ofReal_one, one_smul]) ha

/-- A column is measured with odd parity: the other outcomes have effect `0`. -/
theorem colMeasurement_effect_eq_zero {c : Fin 3} {b : Bool × Bool × Bool}
    (hb : xor₃ b ≠ true) : (X.colMeasurement c).effect b = 0 :=
  signProj₃_eq_zero (X.mul_self 0 c) (X.mul_self 1 c) (X.mul_self 2 c) (X.commute_col 0 1 c)
    (X.commute_col 0 2 c) (X.commute_col 1 2 c)
    (by rw [X.col_mul, BitString.signVal_true, Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_smul]) hb

/-- The commuting-operator strategy of two operator solutions: Alice measures the rows of `X`,
Bob the columns of `Y`, in the state `φ`; Alice's observables commute with Bob's. -/
noncomputable def strategy (Y : MagicSquareSolution 𝒜) (φ : AlgState 𝒜)
    (hXY : ∀ r c r' c', Commute (X.op r c) (Y.op r' c')) :
    CommutingStrategy (Fin 3) (Fin 3) (Bool × Bool × Bool) (Bool × Bool × Bool) 𝒜 where
  state := φ
  alice := X.rowMeasurement
  bob := Y.colMeasurement
  commute r c := fun (a₀, a₁, a₂) (b₀, b₁, b₂) => by
    have hl : ∀ j b, Commute (signProj₃ (X.op r 0) (X.op r 1) (X.op r 2) (a₀, a₁, a₂))
        (signProj (Y.op j c) b) := fun j b =>
      (((hXY r 0 j c).signProj a₀ b).mul_left ((hXY r 1 j c).signProj a₁ b)).mul_left
        ((hXY r 2 j c).signProj a₂ b)
    exact ((hl 0 b₀).mul_right (hl 1 b₁)).mul_right (hl 2 b₂)

variable [SelfAdjointDecompose 𝒜]

/-- **Transfer of a column**: if Bob's observables `Y_i` agree perfectly in the state with Alice's
`X_i` and commute with them, Bob's joint projection can be replaced by Alice's, in reverse order. -/
theorem apply_mul_signProj₃_eq (φ : AlgState 𝒜) {Xc Yc : Fin 3 → 𝒜}
    (h : ∀ i, Xc i ≈[φ; 0] Yc i) (hc : ∀ i j, Commute (Yc i) (Xc j)) (E : 𝒜)
    (b : Bool × Bool × Bool) :
    φ (E * signProj₃ (Yc 0) (Yc 1) (Yc 2) b) = φ (E * (signProj (Xc 2) (entry₃ b 2) *
      signProj (Xc 1) (entry₃ b 1) * signProj (Xc 0) (entry₃ b 0))) := by
  obtain ⟨b₀, b₁, b₂⟩ := b
  have t : ∀ C i x, φ (C * signProj (Yc i) x) = φ (C * signProj (Xc i) x) := fun C i x =>
    AlgState.apply_mul_signProj_eq_of_approx_zero (h i).symm C x
  have d : ∀ i j x y, Commute (signProj (Yc i) x) (signProj (Xc j) y) := fun i j x y =>
    (hc i j).signProj x y
  simp only [signProj₃, entry₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← mul_assoc, ← mul_assoc, t _ 2, mul_assoc (E * _), (d 1 2 _ _).eq, ← mul_assoc, t _ 1,
    mul_assoc E, (d 0 2 _ _).eq, ← mul_assoc, mul_assoc (E * _), (d 0 1 _ _).eq, ← mul_assoc,
    t _ 0]
  simp only [mul_assoc]

/-- In the strategy of two perfectly agreeing operator solutions, the answers are rejected with
probability `0`. -/
theorem apply_effect_mul_effect_eq_zero (Y : MagicSquareSolution 𝒜) (φ : AlgState 𝒜)
    (hXY : ∀ r c r' c', Commute (X.op r c) (Y.op r' c'))
    (hagree : ∀ r c, X.op r c ≈[φ; 0] Y.op r c) {r c : Fin 3} {a b : Bool × Bool × Bool}
    (hrej : ¬ magicSquare.accepts r c a b) :
    φ ((X.rowMeasurement r).effect a * (Y.colMeasurement c).effect b) = 0 := by
  simp only [magicSquare, not_and] at hrej
  by_cases ha : xor₃ a = false
  · by_cases hb : xor₃ b = true
    · rw [colMeasurement_effect, apply_mul_signProj₃_eq φ (Xc := (X.op · c))
        (Yc := (Y.op · c)) (hagree · c) (fun i j => (hXY j c i c).symm)]
      have hRc : ∀ i j, Commute (signProj (X.op i c) (entry₃ b i))
          (signProj (X.op j c) (entry₃ b j)) := fun i j => (X.commute_col i j c).signProj _ _
      have hrev : signProj (X.op 2 c) (entry₃ b 2) * signProj (X.op 1 c) (entry₃ b 1) *
          signProj (X.op 0 c) (entry₃ b 0) =
          jointProj (X.op · c) (X.commute_col · · c) (entry₃ b) := by
        rw [jointProj_fin3, mul₃_comm_rev (hRc 2 1) (hRc 2 0) (hRc 1 0)]
        obtain ⟨b₀, b₁, b₂⟩ := b; rfl
      obtain ⟨M, -, hM⟩ :=
        exists_jointProj_eq_mul (X.op · c) (X.commute_col · · c) (entry₃ b) r
      rw [hrev, rowMeasurement_effect, ← jointProj_fin3 (X.op r) (X.commute_row r), hM,
        ← mul_assoc, jointProj_mul_signProj_of_ne _ _ (X.mul_self r) (hrej ha hb),
        zero_mul, map_zero]
    · rw [Y.colMeasurement_effect_eq_zero hb, mul_zero, map_zero]
  · rw [X.rowMeasurement_effect_eq_zero ha, zero_mul, map_zero]

variable [TopologicalSpace 𝒜] [ContinuousFunctionalCalculus ℝ 𝒜 IsSelfAdjoint]

/-- **Operator solutions win the magic square with certainty**: if Alice measures the rows of an
operator solution `X` and Bob the columns of an operator solution `Y`, with Alice's observables
commuting with Bob's and agreeing with them perfectly in the shared state, they win with
probability `1`. This generalizes the transpose strategy of [Cleve and Mittal, §2][CleveMittal2014]
from finite dimensions to any commuting-operator model. -/
theorem commutingWinProb_strategy (Y : MagicSquareSolution 𝒜) (φ : AlgState 𝒜)
    (hXY : ∀ r c r' c', Commute (X.op r c) (Y.op r' c'))
    (hagree : ∀ r c, X.op r c ≈[φ; 0] Y.op r c) :
    magicSquare.commutingWinProb (X.strategy Y φ hXY) = 1 := by
  set S := X.strategy Y φ hXY
  have hsum : ∀ r c, (∑ a, ∑ b, if magicSquare.accepts r c a b then S.prob r c a b else 0) = 1 :=
    fun r c => by
      rw [← S.sum_prob r c]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs with h
      · rfl
      · have := X.apply_effect_mul_effect_eq_zero Y φ hXY hagree h
        simp only [CommutingStrategy.prob]
        change 0 = (φ ((X.rowMeasurement r).effect a * (Y.colMeasurement c).effect b)).re
        rw [this, Complex.zero_re]
  rw [commutingWinProb_eq_sum]
  simp only [hsum, magicSquare_questions_apply, mul_one, Fin.sum_univ_three]
  norm_num

end MagicSquareSolution

end TwoProverGame

/-! ### The Pauli square -/

namespace TwoProverGame

namespace MagicSquareSolution

open Quantum Matrix

/-- The image of an operator solution under a star-algebra homomorphism. -/
noncomputable def map {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Ring B] [StarRing B]
    [Algebra ℂ B] (f : A →⋆ₐ[ℂ] B) (X : MagicSquareSolution A) : MagicSquareSolution B where
  op r c := f (X.op r c)
  isSelfAdjoint r c := (X.isSelfAdjoint r c).map f
  mul_self r c := by rw [← map_mul, X.mul_self, map_one]
  commute_row r c c' := (X.commute_row r c c').map f
  commute_col r r' c := (X.commute_col r r' c).map f
  row_mul r := by rw [← map_mul, ← map_mul, X.row_mul, map_one]
  col_mul c := by rw [← map_mul, ← map_mul, X.col_mul, map_neg, map_one]

/-- The transpose of an operator solution in a matrix algebra. -/
def transpose {n : Type*} [Fintype n] [DecidableEq n] (X : MagicSquareSolution (Matrix n n ℂ)) :
    MagicSquareSolution (Matrix n n ℂ) where
  op r c := (X.op r c)ᵀ
  isSelfAdjoint r c := by
    change (X.op r c)ᵀᴴ = (X.op r c)ᵀ
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]
    exact congrArg Matrix.transpose (X.isSelfAdjoint r c)
  mul_self r c := by rw [← Matrix.transpose_mul, X.mul_self, Matrix.transpose_one]
  commute_row r c c' := by
    change _ * _ = _ * _
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, (X.commute_row r c c').eq]
  commute_col r r' c := by
    change _ * _ = _ * _
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, (X.commute_col r r' c).eq]
  row_mul r := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← mul_assoc,
      ← mul₃_comm_rev (X.commute_row r 0 1) (X.commute_row r 0 2) (X.commute_row r 1 2),
      X.row_mul, Matrix.transpose_one]
  col_mul c := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← mul_assoc,
      ← mul₃_comm_rev (X.commute_col 0 1 c) (X.commute_col 0 2 c) (X.commute_col 1 2 c),
      X.col_mul, Matrix.transpose_neg, Matrix.transpose_one]

end MagicSquareSolution

open Matrix Quantum
open scoped Kronecker MatrixOrder ComplexOrder

private theorem pauliX_mul_pauliX_mul (M : Matrix Bool Bool ℂ) : pauliX * (pauliX * M) = M := by
  rw [← Matrix.mul_assoc, pauliX_mul_self, Matrix.one_mul]

private theorem pauliZ_mul_pauliZ_mul (M : Matrix Bool Bool ℂ) : pauliZ * (pauliZ * M) = M := by
  rw [← Matrix.mul_assoc, pauliZ_mul_self, Matrix.one_mul]

private theorem pauliZ_mul_pauliX_mul (M : Matrix Bool Bool ℂ) :
    pauliZ * (pauliX * M) = -(pauliX * (pauliZ * M)) := by
  rw [← Matrix.mul_assoc, pauliZ_mul_pauliX, Matrix.neg_mul, Matrix.mul_assoc]

/-- The **Mermin–Peres square** of two-qubit Pauli observables: its rows multiply to `1` and its
columns to `-1`. -/
noncomputable def pauliSquare : Fin 3 → Fin 3 → Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  ![![pauliX ⊗ₖ 1, 1 ⊗ₖ pauliX, pauliX ⊗ₖ pauliX],
    ![1 ⊗ₖ pauliZ, pauliZ ⊗ₖ 1, pauliZ ⊗ₖ pauliZ],
    ![(-pauliX) ⊗ₖ pauliZ, (-pauliZ) ⊗ₖ pauliX, (pauliZ * pauliX) ⊗ₖ (pauliX * pauliZ)]]

attribute [local simp] pauliX_mul_self pauliZ_mul_self pauliZ_mul_pauliX pauliX_mul_pauliX_mul
  pauliZ_mul_pauliZ_mul pauliZ_mul_pauliX_mul Matrix.mul_assoc Matrix.neg_mul Matrix.mul_neg
  neg_neg Matrix.one_mul Matrix.mul_one one_kronecker_one neg_kronecker kronecker_neg pauliSquare
  conjTranspose_kronecker conjTranspose_one conjTranspose_neg conjTranspose_mul

/-- The Mermin–Peres square is an operator solution of the magic square. -/
noncomputable def pauliSolution : MagicSquareSolution (Matrix (Bool × Bool) (Bool × Bool) ℂ) where
  op := pauliSquare
  isSelfAdjoint r c := by
    have hX := pauliX_isHermitian.eq
    have hZ := pauliZ_isHermitian.eq
    change (pauliSquare r c)ᴴ = pauliSquare r c
    fin_cases r <;> fin_cases c <;> simp [hX, hZ]
  mul_self r c := by fin_cases r <;> fin_cases c <;> simp [← mul_kronecker_mul]
  commute_row r c c' := by
    wlog hlt : c < c' generalizing c c'
    · exact (eq_or_lt_of_le (not_lt.mp hlt)).elim (· ▸ Commute.refl _) fun h => (this c' c h).symm
    fin_cases r <;> fin_cases c <;> fin_cases c' <;>
      first | exact absurd hlt (by decide) | simp [Commute, SemiconjBy, ← mul_kronecker_mul]
  commute_col r r' c := by
    wlog hlt : r < r' generalizing r r'
    · exact (eq_or_lt_of_le (not_lt.mp hlt)).elim (· ▸ Commute.refl _) fun h => (this r' r h).symm
    fin_cases r <;> fin_cases r' <;> fin_cases c <;>
      first | exact absurd hlt (by decide) | simp [Commute, SemiconjBy, ← mul_kronecker_mul]
  row_mul r := by fin_cases r <;> simp [← mul_kronecker_mul]
  col_mul c := by fin_cases c <;> simp [← mul_kronecker_mul]

/-- The **perfect strategy** for the magic square: Alice and Bob share two EPR pairs, Alice
measures the rows of the Mermin–Peres square and Bob the columns of its transpose. -/
noncomputable def magicSquareStrategy :
    QuantumStrategy (Fin 3) (Fin 3) (Bool × Bool × Bool) (Bool × Bool × Bool) (Bool × Bool)
      (Bool × Bool) where
  state := maxEntangled (Bool × Bool)
  norm_state := norm_maxEntangled
  alice r := (pauliSolution.rowMeasurement r).toPOVM
  bob c := (pauliSolution.transpose.colMeasurement c).toPOVM

/-- The perfect strategy is the strategy of the Mermin–Peres square, embedded in Alice's and Bob's
halves, and its transpose. -/
theorem toCommuting_magicSquareStrategy :
    magicSquareStrategy.toCommuting =
      (pauliSolution.map (kroneckerOne (ι := Bool × Bool) (κ := Bool × Bool))).strategy
        (pauliSolution.transpose.map (oneKronecker (ι := Bool × Bool) (κ := Bool × Bool)))
        (AlgState.vector (maxEntangled (Bool × Bool)) norm_maxEntangled)
        (fun _ _ _ _ => commute_kroneckerOne_oneKronecker _ _) := by
  refine CommutingStrategy.ext rfl
    (funext fun r => Measurement.ext fun (a₀, a₁, a₂) => ?_)
    (funext fun c => Measurement.ext fun (b₀, b₁, b₂) => ?_)
  · change (signProj₃ _ _ _ (a₀, a₁, a₂)) ⊗ₖ 1 = signProj₃ _ _ _ (a₀, a₁, a₂)
    simp only [← kroneckerOne_apply, signProj₃, map_mul, map_signProj]; rfl
  · change 1 ⊗ₖ (signProj₃ _ _ _ (b₀, b₁, b₂)) = signProj₃ _ _ _ (b₀, b₁, b₂)
    simp only [← oneKronecker_apply, signProj₃, map_mul, map_signProj]; rfl

/-- The perfect strategy wins the magic square with certainty. -/
theorem quantumWinProb_magicSquareStrategy :
    magicSquare.quantumWinProb magicSquareStrategy = 1 := by
  rw [← commutingWinProb_toCommuting, toCommuting_magicSquareStrategy]
  refine MagicSquareSolution.commutingWinProb_strategy _ _ _ _ fun r c => ?_
  exact AlgState.kroneckerOne_approx_oneKronecker_transpose (pauliSolution.isSelfAdjoint r c)
    (pauliSolution.mul_self r c)

/-- **The entangled value of the magic square is `1`**: two EPR pairs win with certainty. -/
theorem quantumValue_magicSquare : magicSquare.quantumValue = 1 :=
  le_antisymm (quantumValue_le_one _)
    (quantumWinProb_magicSquareStrategy ▸ quantumWinProb_le_quantumValue _ _)

/-- **Quantum pseudo-telepathy**: entanglement wins the magic square with certainty, while every
classical strategy loses with probability at least `1/9`. -/
theorem value_magicSquare_lt_quantumValue : magicSquare.value < magicSquare.quantumValue := by
  rw [quantumValue_magicSquare]
  linarith [value_magicSquare_le]

end TwoProverGame

end Cslib.PCP
