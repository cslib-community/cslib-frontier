/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Quantum.DensityMatrix.QRACApplications

/-!
# Smoke tests for `CslibFrontier.Foundations.Quantum.DensityMatrix.QRACApplications`

Validates the classical `(2, 1)` 1-bit RAC upper bound (and its `3 / 4` achievability), explicit
`2 ↦ 1` and `3 ↦ 1` single-qubit QRAC separations, entanglement-assisted `2m`-qubit QRAC bounds
(with a concrete superdense-coding witness), and Kraus-automaton / measure-once unitary
INDEX-language dimension bounds (with concrete permutation-automaton and DFA witnesses).
-/

set_option linter.privateModule false

open Cslib.Quantum Cslib.BitString
open scoped Matrix Kronecker ComplexOrder

section

/-- Check explicit `2 ↦ 1` QRAC state validity and exact `cos²(π / 8)` success probability. -/
example (x : Fin 2 → Bool) (i : Fin 2) :
    IsDensityMatrix (qrac2States x) ∧
      qracProb (Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Bool))
          qrac2States qrac2POVMs i = (2 + Real.sqrt 2) / 4 ∧
      qracProb (Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Bool))
          qrac2States qrac2POVMs i = Real.cos (Real.pi / 8) ^ 2 :=
  ⟨isDensityMatrix_qrac2States x, qrac2_successProb_eq i, qrac2_successProb_eq_cos_sq i⟩

/-- Check explicit `3 ↦ 1` QRAC state validity and exact `(1 + 1 / √3) / 2` success probability. -/
example (x : Fin 3 → Bool) (i : Fin 3) :
    IsDensityMatrix (qrac3States x) ∧
      qracProb (Cslib.Probability.PMF.uniformOfFintype (Fin 3 → Bool))
          qrac3States qrac3POVMs i = (1 + 1 / Real.sqrt 3) / 2 :=
  ⟨isDensityMatrix_qrac3States x, qrac3_successProb_eq i⟩

/-- Check concrete classical `(2, 1)` protocol (`send bit 0`, `guess m`) achieves at most `3 / 4`
and is strictly beaten by `2 ↦ 1` and `3 ↦ 1` single-qubit QRACs. -/
example (E₂ : (Fin 2 → Bool) → PMF Bool) (D₂ : Fin 2 → Bool → PMF Bool)
    (E₃ : (Fin 3 → Bool) → PMF Bool) (D₃ : Fin 3 → Bool → PMF Bool) {p₃ : ℝ}
    (hpt : ∀ x : Fin 3 → Bool, ∀ i : Fin 3, p₃ ≤ classicalRACBitProb E₃ D₃ x i)
    (x₂ : Fin 2 → Bool) (i₂ : Fin 2) (x₃ : Fin 3 → Bool) (i₃ : Fin 3) :
    classicalRACAvgProb E₂ D₂ ≤ 3 / 4 ∧
      classicalRACAvgProb E₂ D₂ < (qrac2POVMs i₂).densityProb (qrac2States x₂) (x₂ i₂) ∧
      p₃ < (qrac3POVMs i₃).densityProb (qrac3States x₃) (x₃ i₃) :=
  ⟨classicalRAC2AvgProb_le E₂ D₂,
    by
      have h := qrac2_strictly_beats_classical (PMF.pure ()) (fun _ => E₂) (fun _ => D₂) x₂ i₂
      simpa only [classicalRACSharedAvgProb, tsum_fintype, Fintype.sum_unique, PMF.pure_apply,
        ↓reduceIte, ENNReal.toReal_one, one_mul] using h,
    qrac3_strictly_beats_classical E₃ D₃ hpt x₃ i₃⟩

/-- Concrete witness that sending `x 0` achieves `3 / 4` for the classical `(2, 1)` RAC bound. -/
example :
    classicalRACAvgProb (fun x : Fin 2 → Bool => PMF.pure (x 0)) (fun _ m => PMF.pure m) =
      3 / 4 := by
  have hsum : ∀ x : Fin 2 → Bool,
      ∑ i : Fin 2, classicalRACBitProb (fun y : Fin 2 → Bool => PMF.pure (y 0))
        (fun _ m => PMF.pure m) x i =
      if x 0 = x 1 then 2 else 1 := by
    intro x
    rw [Fin.sum_univ_two]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp only [classicalRACBitProb, hx0, hx1, Fintype.sum_bool, PMF.pure_apply, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false, ENNReal.toReal_one, ENNReal.toReal_zero,
        mul_one, mul_zero, zero_add, add_zero, one_add_one_eq_two]
  rw [classicalRACAvgProb]
  have hcard : (Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2 → Bool) = 8 := by norm_num
  rw [hcard]
  have htot : (∑ x : Fin 2 → Bool, ∑ i : Fin 2,
      classicalRACBitProb (fun y : Fin 2 → Bool => PMF.pure (y 0))
        (fun _ m => PMF.pure m) x i) = 6 := by
    simp only [hsum]
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun x => (x 0, x 1)
        invFun := fun p i => if i = 0 then p.1 else p.2
        left_inv := fun x => by ext i; fin_cases i <;> rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e (fun x : Fin 2 → Bool => if x 0 = x 1 then (2 : ℝ) else 1)
      (fun p : Bool × Bool => if p.1 = p.2 then (2 : ℝ) else 1) (fun _ => rfl)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false]
    norm_num
  rw [htot]
  norm_num

/-- Check worst-case Nayak QRAC dimension bound and concrete positivity for `p = 3 / 4`. -/
example {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    {ρ : (Fin n → Bool) → Matrix P P ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x))
    (M : Fin n → POVM Bool P) {p : ℝ} (hp : 1 / 2 ≤ p)
    (hpt : ∀ x : Fin n → Bool, ∀ i : Fin n, p ≤ (M i).densityProb (ρ x) (x i)) :
    0 < 1 - Real.binEntropy (3 / 4) / Real.log 2 ∧
      (2 : ℝ) ^ ((1 - Real.binEntropy p / Real.log 2) * n) ≤ (Fintype.card P : ℝ) :=
  ⟨one_sub_binEntropy_div_log_two_pos (by norm_num),
    by simpa only [Fintype.card_fin] using nayak_qrac_dim_ge hρ M hp hpt⟩

/-- Concrete 4-state (`Bool × Bool`) measure-once unitary permutation automaton satisfying the
`n = 2`, `p = 1` promise hypotheses of `unitaryQFA_indexWord_dim_ge` (tight: `4 ≤ 4`). Starting
from `(false, false)`, reading `w 0, w 1, #, i` lands in `(w i, w (!i))`. -/
private def indexPerm2 : (Bool ⊕ Option (Fin 2)) → Equiv.Perm (Bool × Bool)
  | Sum.inl b =>
      { toFun := fun p => (p.2, xor p.1 b)
        invFun := fun p => (xor p.2 b, p.1)
        left_inv := fun ⟨a, c⟩ => by cases a <;> cases b <;> rfl
        right_inv := fun ⟨x, y⟩ => by cases y <;> cases b <;> rfl }
  | Sum.inr none => Equiv.refl _
  | Sum.inr (some 0) => Equiv.refl _
  | Sum.inr (some 1) => Equiv.prodComm Bool Bool

private def permMat (σ : Equiv.Perm (Bool × Bool)) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun i j => if i = σ j then 1 else 0

private theorem permMat_conj_single (σ : Equiv.Perm (Bool × Bool)) (q : Bool × Bool) :
    permMat σ * Matrix.single q q (1 : ℂ) * (permMat σ)ᴴ = Matrix.single (σ q) (σ q) 1 := by
  have hL : permMat σ * Matrix.single q q (1 : ℂ) = Matrix.single (σ q) q 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single q]
    · by_cases hi : i = σ q <;> by_cases hj : j = q <;>
        simp [permMat, Matrix.single_apply, hi, hj, eq_comm]
    · intro l _ hl; simp [Ne.symm hl]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hL]
  ext i k
  rw [Matrix.mul_apply, Finset.sum_eq_single q]
  · by_cases hi : i = σ q <;> by_cases hk : k = σ q <;>
      simp [permMat, Matrix.conjTranspose_apply, hi, hk, eq_comm]
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

private noncomputable def indexInit2 : EuclideanSpace ℂ (Bool × Bool) :=
  EuclideanSpace.single (false, false) (1 : ℂ)

private theorem indexInit2_norm : ‖indexInit2‖ = 1 := by
  simp [indexInit2]

private def indexUnitaries2 (a : Bool ⊕ Option (Fin 2)) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  permMat (indexPerm2 a)

private theorem indexUnitaries2_mem_unitaryGroup (a : Bool ⊕ Option (Fin 2)) :
    indexUnitaries2 a ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single ((indexPerm2 a).symm i)]
  · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, indexUnitaries2, permMat,
      Matrix.of_apply, ← Equiv.symm_apply_eq, ↓reduceIte, one_mul]
    by_cases h : i = k
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro j _ hj
    simp only [indexUnitaries2, permMat, Matrix.of_apply, ← Equiv.symm_apply_eq, Ne.symm hj,
      ↓reduceIte, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private def firstCoordPOVM : POVM Bool (Bool × Bool) where
  effect b := Matrix.diagonal fun p : Bool × Bool => if p.1 = b then (1 : ℂ) else 0
  posSemidef b := Matrix.PosSemidef.diagonal fun p => by split_ifs <;> norm_num
  sum_effect := by
    ext p q
    simp only [Matrix.sum_apply, Fintype.sum_bool, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq; cases p.1 <;> simp
    · simp [hpq]

private noncomputable abbrev indexQFA2 : OneWayQFA (Bool ⊕ Option (Fin 2)) Unit (Bool × Bool) :=
  OneWayQFA.ofUnitary indexInit2_norm indexUnitaries2 indexUnitaries2_mem_unitaryGroup
    firstCoordPOVM

private theorem indexQFA2_acceptProb (w : Fin 2 → Bool) (i : Fin 2) :
    indexQFA2.acceptProb (indexWord w i) = if w i = true then 1 else 0 := by
  have hinit : pureState indexInit2 = Matrix.single (false, false) (false, false) (1 : ℂ) := by
    ext a b
    simp only [pureState_apply, indexInit2, EuclideanSpace.single, Matrix.single_apply]
    by_cases ha : (false, false) = a <;> by_cases hb : (false, false) = b <;>
      simp [ha, hb, eq_comm]
  have hrunFrom : ∀ (u : List (Bool ⊕ Option (Fin 2))) (q : Bool × Bool),
      indexQFA2.runFrom (Matrix.single q q 1) u =
        Matrix.single (u.foldl (fun s a => indexPerm2 a s) q)
          (u.foldl (fun s a => indexPerm2 a s) q) 1 := by
    intro u
    induction u with
    | nil => intro q; rfl
    | cons a rest ih =>
        intro q
        simp only [OneWayQFA.runFrom, List.foldl_cons, indexQFA2, OneWayQFA.ofUnitary, krausApply,
          Finset.sum_singleton, indexUnitaries2] at ih ⊢
        rw [permMat_conj_single (indexPerm2 a) q, ih]
  have hread : ∀ q : Bool × Bool,
      firstCoordPOVM.densityProb (Matrix.single q q 1) true = if q.1 = true then 1 else 0 := by
    intro q
    simp only [POVM.densityProb, firstCoordPOVM, Matrix.trace, Matrix.diag_apply,
      Matrix.diagonal_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single q]
    · cases q.1 <;> simp
    · intro p _ hp; simp [hp.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hword : indexWord w i =
      [Sum.inl (w 0), Sum.inl (w 1), Sum.inr none, Sum.inr (some i)] := by
    simp [indexWord, List.ofFn_succ, Fin.succ_zero_eq_one]
  rw [OneWayQFA.acceptProb, OneWayQFA.run, show indexQFA2.initial = pureState indexInit2 from rfl,
    hinit, hrunFrom, show indexQFA2.accept = firstCoordPOVM from rfl, hread, hword]
  fin_cases i <;> simp [indexPerm2]

example :
    (∀ w : Fin 2 → Bool, ∀ i : Fin 2,
      indexQFA2.acceptProb (indexWord w i) = if w i = true then 1 else 0) ∧
      (2 : ℝ) ^ ((1 - Real.binEntropy 1 / Real.log 2) * (2 : ℕ)) ≤
        (Fintype.card (Bool × Bool) : ℝ) := by
  refine ⟨indexQFA2_acceptProb,
    unitaryQFA_indexWord_dim_ge indexInit2_norm indexUnitaries2 indexUnitaries2_mem_unitaryGroup
      firstCoordPOVM (p := 1) (by norm_num) ?_ ?_⟩
  · intro w i hwi; rw [indexQFA2_acceptProb w i, hwi]; simp
  · intro w i hwi; rw [indexQFA2_acceptProb w i, hwi]; simp

/-- Concrete 5-state Kraus-channel DFA witness satisfying the total-language hypothesis `hDec` of
`krausAutomaton_indexLanguage_dim_ge` for `n = 1`, `p = 1`. -/
private def dfaStepFn : (Bool ⊕ Option (Fin 1)) → Fin 5 → Fin 5
  | Sum.inl true, 0 => 1
  | Sum.inr none, 1 => 2
  | Sum.inr (some _), 2 => 3
  | _, _ => 4

private theorem dfaStepFn_foldl_eq_three_iff (u : List (Bool ⊕ Option (Fin 1))) :
    u.foldl (fun s a => dfaStepFn a s) 0 = 3 ↔
      u = [Sum.inl true, Sum.inr none, Sum.inr (some 0)] := by
  have hsink : ∀ v : List (Bool ⊕ Option (Fin 1)), v.foldl (fun s a => dfaStepFn a s) 4 = 4 := by
    intro v
    induction v with
    | nil => rfl
    | cons a rest ih =>
        have h4 : dfaStepFn a 4 = 4 := by rcases a with (_ | _) | (_ | _) <;> rfl
        simpa only [List.foldl_cons, h4] using ih
  constructor
  · intro h
    match u with
    | [] => exact absurd h (by decide)
    | [a] =>
        rcases a with (_ | _) | (_ | i) <;>
          first | exact absurd h (by decide) | (fin_cases i; exact absurd h (by decide))
    | [a, b] =>
        rcases a with (_ | _) | (_ | i) <;> rcases b with (_ | _) | (_ | j) <;>
          first
          | exact absurd h (by decide)
          | (fin_cases i; exact absurd h (by decide))
          | (fin_cases j; exact absurd h (by decide))
          | (fin_cases i; fin_cases j; exact absurd h (by decide))
    | [a, b, c] =>
        rcases a with (_ | _) | (_ | i) <;> rcases b with (_ | _) | (_ | j) <;>
          rcases c with (_ | _) | (_ | k)
        all_goals
          try fin_cases i
          try fin_cases j
          try fin_cases k
          first | rfl | exact absurd h (by decide)
    | a :: b :: c :: d :: rest =>
        have h4 : dfaStepFn d (dfaStepFn c (dfaStepFn b (dfaStepFn a 0))) = 4 := by
          rcases a with (_ | _) | (_ | i) <;> rcases b with (_ | _) | (_ | j) <;>
            rcases c with (_ | _) | (_ | k) <;> rcases d with (_ | _) | (_ | l) <;> rfl
        simp only [List.foldl_cons, h4, hsink] at h
        exact absurd h (by decide)
  · rintro rfl; rfl

private def dfaAcceptPOVM : POVM Bool (Fin 5) where
  effect b := Matrix.diagonal fun q : Fin 5 => if decide (q = 3) = b then (1 : ℂ) else 0
  posSemidef b := Matrix.PosSemidef.diagonal fun q => by split_ifs <;> norm_num
  sum_effect := by
    ext p q
    simp only [Matrix.sum_apply, Fintype.sum_bool, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq; cases decide (p = 3) <;> simp
    · simp [hpq]

private noncomputable def dfaWitness : OneWayQFA (Bool ⊕ Option (Fin 1)) (Fin 5) (Fin 5) where
  krausIndex := Finset.univ
  initial := Matrix.single 0 0 1
  isDensityMatrix_initial := by
    have hψ : ‖(EuclideanSpace.single (0 : Fin 5) (1 : ℂ))‖ = 1 := by simp
    have heq : pureState (EuclideanSpace.single (0 : Fin 5) (1 : ℂ)) =
        Matrix.single 0 0 1 := by
      ext i j
      simp only [pureState_apply, EuclideanSpace.single, Matrix.single_apply]
      by_cases hi : (0 : Fin 5) = i <;> by_cases hj : (0 : Fin 5) = j <;>
        simp [hi, hj, eq_comm]
    exact heq ▸ isDensityMatrix_pureState hψ
  step a q := Matrix.single (dfaStepFn a q) q 1
  step_complete a := by
    have hterm (q : Fin 5) :
        (Matrix.single (dfaStepFn a q) q (1 : ℂ))ᴴ * Matrix.single (dfaStepFn a q) q 1 =
          Matrix.single q q 1 := by
      rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul]
    simp only [hterm, Matrix.sum_single_one]
  accept := dfaAcceptPOVM

private theorem dfaWitness_acceptProb (u : List (Bool ⊕ Option (Fin 1))) :
    dfaWitness.acceptProb u = if u.foldl (fun s a => dfaStepFn a s) 0 = 3 then 1 else 0 := by
  have hstep : ∀ (a : Bool ⊕ Option (Fin 1)) (q : Fin 5),
      krausApply dfaWitness.krausIndex (dfaWitness.step a) (Matrix.single q q 1) =
        Matrix.single (dfaStepFn a q) (dfaStepFn a q) 1 := by
    intro a q
    simp only [krausApply, dfaWitness]
    rw [Finset.sum_eq_single q]
    · rw [Matrix.single_mul_single_same, one_mul, Matrix.conjTranspose_single, star_one,
        Matrix.single_mul_single_same, one_mul]
    · intro q' _ hne
      rw [Matrix.single_mul_single_of_ne _ _ _ _ hne, Matrix.zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrunFrom : ∀ (v : List (Bool ⊕ Option (Fin 1))) (q : Fin 5),
      dfaWitness.runFrom (Matrix.single q q 1) v =
        Matrix.single (v.foldl (fun s a => dfaStepFn a s) q)
          (v.foldl (fun s a => dfaStepFn a s) q) 1 := by
    intro v
    induction v with
    | nil => intro q; rfl
    | cons a rest ih =>
        intro q
        simp only [OneWayQFA.runFrom, List.foldl_cons] at ih ⊢
        rw [hstep a q, ih]
  rw [OneWayQFA.acceptProb, OneWayQFA.run, show dfaWitness.initial = Matrix.single 0 0 1 from rfl,
    hrunFrom u 0, show dfaWitness.accept = dfaAcceptPOVM from rfl]
  set q := u.foldl (fun s a => dfaStepFn a s) 0
  simp only [POVM.densityProb, dfaAcceptPOVM, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
    Matrix.single_apply]
  rw [Finset.sum_eq_single q]
  · by_cases hq : q = 3 <;> simp [hq]
  · intro p _ hp
    have hqp : q ≠ p := hp.symm
    simp [hqp]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem indexLanguage_one_iff (u : List (Bool ⊕ Option (Fin 1))) :
    indexLanguage 1 u ↔ u = [Sum.inl true, Sum.inr none, Sum.inr (some 0)] := by
  refine ⟨?_, fun h => h ▸ ⟨fun _ => true, 0, by simp [indexWord, List.ofFn_succ], rfl⟩⟩
  rintro ⟨w, i, rfl, hwi⟩
  fin_cases i
  dsimp only [Fin.zero_eta] at hwi ⊢
  simp [indexWord, List.ofFn_succ, hwi]

example :
    (∀ u : List (Bool ⊕ Option (Fin 1)),
      (indexLanguage 1 u → (1 : ℝ) ≤ dfaWitness.acceptProb u) ∧
        (¬ indexLanguage 1 u → dfaWitness.acceptProb u ≤ 1 - 1)) ∧
      (2 : ℝ) ^ ((1 - Real.binEntropy 1 / Real.log 2) * (1 : ℕ)) ≤ (Fintype.card (Fin 5) : ℝ) := by
  have hDec : ∀ u : List (Bool ⊕ Option (Fin 1)),
      (indexLanguage 1 u → (1 : ℝ) ≤ dfaWitness.acceptProb u) ∧
        (¬ indexLanguage 1 u → dfaWitness.acceptProb u ≤ 1 - 1) := by
    intro u
    rw [indexLanguage_one_iff u, dfaWitness_acceptProb u, ← dfaStepFn_foldl_eq_three_iff u]
    by_cases h : u.foldl (fun s a => dfaStepFn a s) 0 = 3 <;> simp [h]
  exact ⟨hDec, krausAutomaton_indexLanguage_dim_ge dfaWitness (p := 1) (by norm_num) hDec⟩

/-- Concrete superdense-coding witness (`n = 2`, `m = 1`, `p = 1`, tight `2 ≤ 2 · 1`)
instantiating `entanglementAssisted_qrac_qubits_worstCase_le`. -/
private def boolEquivFin1 : Bool ≃ (Fin 1 → Bool) where
  toFun b _ := b
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := funext fun i => by fin_cases i; rfl

private noncomputable def bellVec : EuclideanSpace ℂ (Bool × Bool) :=
  WithLp.toLp 2 fun p : Bool × Bool =>
    if p.1 = p.2 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0

private theorem isDensityMatrix_bellState : IsDensityMatrix (pureState bellVec) := by
  refine isDensityMatrix_pureState ?_
  have hsq : ‖bellVec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [bellVec, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, norm_zero, zero_pow two_ne_zero, add_zero, zero_add]
    norm_num
  nlinarith [norm_nonneg bellVec]

private noncomputable def superdenseAliceU (x : Fin 2 → Bool) : Matrix Bool Bool ℂ :=
  (if x 0 then pauliZ else 1) * (if x 1 then pauliX else 1)

private noncomputable def superdenseKraus (x : Fin 2 → Bool) (_ : Unit) :
    Matrix (Fin 1 → Bool) Bool ℂ :=
  (superdenseAliceU x).submatrix boolEquivFin1.symm id

private theorem superdenseKraus_complete (x : Fin 2 → Bool) :
    ∑ j ∈ ({()} : Finset Unit), (superdenseKraus x j)ᴴ * superdenseKraus x j = 1 := by
  rw [Finset.sum_singleton]
  have hU : superdenseAliceU x ∈ Matrix.unitaryGroup Bool ℂ := by
    refine (Matrix.unitaryGroup Bool ℂ).mul_mem ?_ ?_
    · split_ifs
      · exact pauliZ_mem_unitaryGroup
      · exact one_mem _
    · split_ifs
      · exact pauliX_mem_unitaryGroup
      · exact one_mem _
  have hUU : (superdenseAliceU x)ᴴ * superdenseAliceU x = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  ext i j
  have hij := congrArg (fun M : Matrix Bool Bool ℂ => M i j) hUU
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
    superdenseKraus]
  rw [← hij, Matrix.mul_apply]
  exact Fintype.sum_equiv boolEquivFin1.symm _ _ fun _ => rfl

private def superdensePairEquiv : (Bool × Bool) ≃ ((Fin 1 → Bool) × Bool) :=
  Equiv.prodCongr boolEquivFin1 (Equiv.refl Bool)

private theorem isHermitian_pauliXX : (pauliX ⊗ₖ pauliX).IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Matrix.conjTranspose_apply, pauliX_apply]

private theorem isHermitian_pauliZZ : (pauliZ ⊗ₖ pauliZ).IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Matrix.conjTranspose_apply, pauliZ_apply]

private noncomputable def superdensePOVM : Fin 2 → POVM Bool ((Fin 1 → Bool) × Bool)
  | 0 => (POVM.ofObservable (pauliX ⊗ₖ pauliX) isHermitian_pauliXX
      (by rw [← Matrix.mul_kronecker_mul, pauliX_mul_self, Matrix.one_kronecker_one])).reindex
        superdensePairEquiv
  | 1 => (POVM.ofObservable (pauliZ ⊗ₖ pauliZ) isHermitian_pauliZZ
      (by rw [← Matrix.mul_kronecker_mul, pauliZ_mul_self, Matrix.one_kronecker_one])).reindex
        superdensePairEquiv

private theorem superdense_state_eq (x : Fin 2 → Bool) :
    (∑ j ∈ ({()} : Finset Unit),
      (superdenseKraus x j ⊗ₖ (1 : Matrix Bool Bool ℂ)) * pureState bellVec *
        (superdenseKraus x j ⊗ₖ (1 : Matrix Bool Bool ℂ))ᴴ) =
      (pureState (WithLp.toLp 2 fun p : Bool × Bool =>
        if p.1 = xor p.2 (x 1) then
          (if x 0 && p.1 then -((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ)⁻¹ : ℂ))
        else 0)).submatrix superdensePairEquiv.symm superdensePairEquiv.symm := by
  have hconjPure : ∀ (A : Matrix (Bool × Bool) (Bool × Bool) ℂ)
      (v : EuclideanSpace ℂ (Bool × Bool)),
      A * pureState v * Aᴴ = pureState (WithLp.toLp 2 (A *ᵥ v.ofLp)) := by
    intro A v
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState_apply,
      Matrix.mulVec, dotProduct, star_sum, star_mul']
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hvec : WithLp.toLp 2 ((superdenseAliceU x ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ bellVec.ofLp) =
      (WithLp.toLp 2 fun p : Bool × Bool =>
        if p.1 = xor p.2 (x 1) then
          (if x 0 && p.1 then -((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ)⁻¹ : ℂ))
        else 0) := by
    ext ⟨a, b⟩
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases a <;> cases b <;>
      simp [superdenseAliceU, bellVec, hx0, hx1, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Matrix.mul_apply, pauliX_apply, pauliZ_apply, Matrix.one_apply]
  rw [← hvec, ← hconjPure, Finset.sum_singleton]
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, superdenseKraus, superdensePairEquiv, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply, id_eq]

private theorem superdense_decode_eq_one (x : Fin 2 → Bool) (i : Fin 2) :
    (superdensePOVM i).densityProb (∑ j ∈ ({()} : Finset Unit),
      (superdenseKraus x j ⊗ₖ (1 : Matrix Bool Bool ℂ)) * pureState bellVec *
        (superdenseKraus x j ⊗ₖ (1 : Matrix Bool Bool ℂ))ᴴ)
      (x i) = 1 := by
  have htr : ∀ (N : POVM Bool (Bool × Bool))
      (A : Matrix (Bool × Bool) (Bool × Bool) ℂ) (b : Bool),
      (N.reindex superdensePairEquiv).densityProb
          (A.submatrix superdensePairEquiv.symm superdensePairEquiv.symm) b =
        N.densityProb A b := by
    intro N A b
    simp only [POVM.densityProb, POVM.reindex, Matrix.trace, Matrix.diag_apply]
    apply congrArg Complex.re
    refine Fintype.sum_equiv superdensePairEquiv.symm _ _ fun p => ?_
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv superdensePairEquiv.symm _ _ fun _ => rfl
  rw [superdense_state_eq]
  fin_cases i
  · change (POVM.reindex _ superdensePairEquiv).densityProb _ (x 0) = 1
    rw [htr, POVM.densityProb_pureState]
    cases x 0 <;> cases x 1
    all_goals
      simp only [POVM.prob, POVM.ofObservable_effect, dotProduct, Matrix.mulVec,
        Fintype.sum_prod_type, Fintype.sum_bool, Matrix.smul_apply, Matrix.add_apply,
        Matrix.sub_apply, Matrix.one_apply, Matrix.kroneckerMap_apply, pauliX_apply, Pi.star_apply,
        smul_eq_mul, Bool.cond_false, Bool.cond_true, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
        Bool.xor_false, Bool.xor_true, Complex.star_def, mul_zero, add_zero, zero_add, mul_neg,
        mul_one]
      norm_num
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
  · change (POVM.reindex _ superdensePairEquiv).densityProb _ (x 1) = 1
    rw [htr, POVM.densityProb_pureState]
    cases x 0 <;> cases x 1
    all_goals
      simp only [POVM.prob, POVM.ofObservable_effect, dotProduct, Matrix.mulVec,
        Fintype.sum_prod_type, Fintype.sum_bool, Matrix.smul_apply, Matrix.add_apply,
        Matrix.sub_apply, Matrix.one_apply, Matrix.kroneckerMap_apply, pauliZ_apply, Pi.star_apply,
        smul_eq_mul, Bool.cond_false, Bool.cond_true, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true,
        Complex.star_def, mul_zero, add_zero, zero_add, mul_neg, neg_neg, mul_one]
      norm_num
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      norm_num

example :
    (∀ (x : Fin 2 → Bool) (i : Fin 2),
      (superdensePOVM i).densityProb (∑ j ∈ ({()} : Finset Unit),
        (superdenseKraus x j ⊗ₖ (1 : Matrix Bool Bool ℂ)) * pureState bellVec *
          (superdenseKraus x j ⊗ₖ (1 : Matrix Bool Bool ℂ))ᴴ)
        (x i) = 1) ∧
      (Fintype.card (Fin 2) : ℝ) * (1 - Real.binEntropy 1 / Real.log 2) ≤ 2 * (1 : ℕ) :=
  ⟨superdense_decode_eq_one,
    entanglementAssisted_qrac_qubits_worstCase_le ({()} : Finset Unit) superdenseKraus
      superdenseKraus_complete isDensityMatrix_bellState superdensePOVM (p := 1) (by norm_num)
      fun x i => (superdense_decode_eq_one x i).ge⟩

end
