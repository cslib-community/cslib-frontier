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

example :
    let ψ : EuclideanSpace ℂ (Bool × Bool) := EuclideanSpace.single (false, false) (1 : ℂ)
    let hψ : ‖ψ‖ = 1 := by simp [ψ]
    let U : (Bool ⊕ Option (Fin 2)) → Matrix (Bool × Bool) (Bool × Bool) ℂ :=
      fun a => permMat (indexPerm2 a)
    let hU : ∀ a, U a ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := fun a => by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i k
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single ((indexPerm2 a).symm i)]
      · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, U, permMat,
          Matrix.of_apply, ← Equiv.symm_apply_eq, ↓reduceIte, one_mul]
        by_cases h : i = k
        · subst h; simp
        · simp [h, Ne.symm h]
      · intro j _ hj
        simp only [U, permMat, Matrix.of_apply, ← Equiv.symm_apply_eq, Ne.symm hj, ↓reduceIte,
          zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    let firstCoordPOVM : POVM Bool (Bool × Bool) :=
      { effect := fun b => Matrix.diagonal fun p : Bool × Bool => if p.1 = b then (1 : ℂ) else 0
        posSemidef := fun b => Matrix.PosSemidef.diagonal fun p => by split_ifs <;> norm_num
        sum_effect := by
          ext p q
          simp only [Matrix.sum_apply, Fintype.sum_bool, Matrix.diagonal_apply, Matrix.one_apply]
          by_cases hpq : p = q
          · subst hpq; cases p.1 <;> simp
          · simp [hpq] }
    let qfa := OneWayQFA.ofUnitary hψ U hU firstCoordPOVM
    (∀ w : Fin 2 → Bool, ∀ i : Fin 2,
      qfa.acceptProb (indexWord w i) = if w i = true then 1 else 0) ∧
      (2 : ℝ) ^ ((1 - Real.binEntropy 1 / Real.log 2) * (2 : ℕ)) ≤
        (Fintype.card (Bool × Bool) : ℝ) := by
  intro ψ hψ U hU firstCoordPOVM qfa
  have hinit : pureState ψ = Matrix.single (false, false) (false, false) (1 : ℂ) := by
    ext i j
    simp only [pureState_apply, ψ, EuclideanSpace.single, Matrix.single_apply]
    by_cases hi : (false, false) = i <;> by_cases hj : (false, false) = j <;>
      simp [hi, hj, eq_comm]
  have hrunFrom : ∀ (u : List (Bool ⊕ Option (Fin 2))) (q : Bool × Bool),
      qfa.runFrom (Matrix.single q q 1) u =
        Matrix.single (u.foldl (fun s a => indexPerm2 a s) q)
          (u.foldl (fun s a => indexPerm2 a s) q) 1 := by
    intro u
    induction u with
    | nil => intro q; rfl
    | cons a rest ih =>
        intro q
        simp only [OneWayQFA.runFrom, List.foldl_cons, qfa, OneWayQFA.ofUnitary, krausApply,
          Finset.sum_singleton, U] at ih ⊢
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
  have hprob : ∀ (w : Fin 2 → Bool) (i : Fin 2),
      qfa.acceptProb (indexWord w i) = if w i = true then 1 else 0 := by
    intro w i
    have hword : indexWord w i =
        [Sum.inl (w 0), Sum.inl (w 1), Sum.inr none, Sum.inr (some i)] := by
      simp [indexWord, List.ofFn_succ, Fin.succ_zero_eq_one]
    rw [OneWayQFA.acceptProb, OneWayQFA.run, show qfa.initial = pureState ψ from rfl, hinit,
      hrunFrom, show qfa.accept = firstCoordPOVM from rfl, hread, hword]
    fin_cases i <;> simp [indexPerm2]
  refine ⟨hprob, unitaryQFA_indexWord_dim_ge hψ U hU firstCoordPOVM (p := 1) (by norm_num) ?_ ?_⟩
  · intro w i hwi; rw [hprob w i, hwi]; simp
  · intro w i hwi; rw [hprob w i, hwi]; simp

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

example :
    let acceptPOVM : POVM Bool (Fin 5) :=
      { effect := fun b =>
          Matrix.diagonal fun q : Fin 5 => if decide (q = 3) = b then (1 : ℂ) else 0
        posSemidef := fun b => Matrix.PosSemidef.diagonal fun q => by split_ifs <;> norm_num
        sum_effect := by
          ext p q
          simp only [Matrix.sum_apply, Fintype.sum_bool, Matrix.diagonal_apply, Matrix.one_apply]
          by_cases hpq : p = q
          · subst hpq; cases decide (p = 3) <;> simp
          · simp [hpq] }
    let dfa : OneWayQFA (Bool ⊕ Option (Fin 1)) (Fin 5) (Fin 5) :=
      { krausIndex := Finset.univ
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
        step := fun a q => Matrix.single (dfaStepFn a q) q 1
        step_complete := fun a => by
          have hterm (q : Fin 5) :
              (Matrix.single (dfaStepFn a q) q (1 : ℂ))ᴴ * Matrix.single (dfaStepFn a q) q 1 =
                Matrix.single q q 1 := by
            rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul]
          simp only [hterm, Matrix.sum_single_one]
        accept := acceptPOVM }
    (∀ u : List (Bool ⊕ Option (Fin 1)),
      (indexLanguage 1 u → (1 : ℝ) ≤ dfa.acceptProb u) ∧
        (¬ indexLanguage 1 u → dfa.acceptProb u ≤ 1 - 1)) ∧
      (2 : ℝ) ^ ((1 - Real.binEntropy 1 / Real.log 2) * (1 : ℕ)) ≤ (Fintype.card (Fin 5) : ℝ) := by
  intro acceptPOVM dfa
  have hstep : ∀ (a : Bool ⊕ Option (Fin 1)) (q : Fin 5),
      krausApply dfa.krausIndex (dfa.step a) (Matrix.single q q 1) =
        Matrix.single (dfaStepFn a q) (dfaStepFn a q) 1 := by
    intro a q
    simp only [krausApply, dfa]
    rw [Finset.sum_eq_single q]
    · rw [Matrix.single_mul_single_same, one_mul, Matrix.conjTranspose_single, star_one,
        Matrix.single_mul_single_same, one_mul]
    · intro q' _ hne
      rw [Matrix.single_mul_single_of_ne _ _ _ _ hne, Matrix.zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrunFrom : ∀ (u : List (Bool ⊕ Option (Fin 1))) (q : Fin 5),
      dfa.runFrom (Matrix.single q q 1) u =
        Matrix.single (u.foldl (fun s a => dfaStepFn a s) q)
          (u.foldl (fun s a => dfaStepFn a s) q) 1 := by
    intro u
    induction u with
    | nil => intro q; rfl
    | cons a rest ih =>
        intro q
        simp only [OneWayQFA.runFrom, List.foldl_cons] at ih ⊢
        rw [hstep a q, ih]
  have hlang : ∀ u : List (Bool ⊕ Option (Fin 1)),
      indexLanguage 1 u ↔ u = [Sum.inl true, Sum.inr none, Sum.inr (some 0)] := by
    intro u
    refine ⟨?_, fun h => h ▸ ⟨fun _ => true, 0, by simp [indexWord, List.ofFn_succ], rfl⟩⟩
    rintro ⟨w, i, rfl, hwi⟩
    fin_cases i
    dsimp only [Fin.zero_eta] at hwi ⊢
    simp [indexWord, List.ofFn_succ, hwi]
  have hprob : ∀ u : List (Bool ⊕ Option (Fin 1)),
      dfa.acceptProb u = if u.foldl (fun s a => dfaStepFn a s) 0 = 3 then 1 else 0 := by
    intro u
    rw [OneWayQFA.acceptProb, OneWayQFA.run, show dfa.initial = Matrix.single 0 0 1 from rfl,
      hrunFrom u 0, show dfa.accept = acceptPOVM from rfl]
    set q := u.foldl (fun s a => dfaStepFn a s) 0
    simp only [POVM.densityProb, acceptPOVM, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
      Matrix.single_apply]
    rw [Finset.sum_eq_single q]
    · by_cases hq : q = 3 <;> simp [hq]
    · intro p _ hp
      have hqp : q ≠ p := hp.symm
      simp [hqp]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hDec : ∀ u : List (Bool ⊕ Option (Fin 1)),
      (indexLanguage 1 u → (1 : ℝ) ≤ dfa.acceptProb u) ∧
        (¬ indexLanguage 1 u → dfa.acceptProb u ≤ 1 - 1) := by
    intro u
    rw [hlang u, hprob u, ← dfaStepFn_foldl_eq_three_iff u]
    by_cases h : u.foldl (fun s a => dfaStepFn a s) 0 = 3 <;> simp [h]
  exact ⟨hDec, krausAutomaton_indexLanguage_dim_ge dfa (p := 1) (by norm_num) hDec⟩

/-- Concrete superdense-coding witness (`n = 2`, `m = 1`, `p = 1`, tight `2 ≤ 2 · 1`)
instantiating `entanglementAssisted_qrac_qubits_worstCase_le`. -/
example :
    let e : Bool ≃ (Fin 1 → Bool) :=
      { toFun := fun b _ => b
        invFun := fun f => f 0
        left_inv := fun _ => rfl
        right_inv := fun f => funext fun i => by fin_cases i; rfl }
    let bellVec : EuclideanSpace ℂ (Bool × Bool) :=
      WithLp.toLp 2 fun p : Bool × Bool =>
        if p.1 = p.2 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0
    let σ : Matrix (Bool × Bool) (Bool × Bool) ℂ := pureState bellVec
    let aliceU (x : Fin 2 → Bool) : Matrix Bool Bool ℂ :=
      (if x 0 then pauliZ else 1) * (if x 1 then pauliX else 1)
    let K (x : Fin 2 → Bool) (_ : Unit) : Matrix (Fin 1 → Bool) Bool ℂ :=
      (aliceU x).submatrix e.symm id
    let ep : (Bool × Bool) ≃ ((Fin 1 → Bool) × Bool) := Equiv.prodCongr e (Equiv.refl Bool)
    let hXX_H : (pauliX ⊗ₖ pauliX).IsHermitian := by
      ext ⟨a, b⟩ ⟨c, d⟩
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp [Matrix.conjTranspose_apply, pauliX_apply]
    let hZZ_H : (pauliZ ⊗ₖ pauliZ).IsHermitian := by
      ext ⟨a, b⟩ ⟨c, d⟩
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp [Matrix.conjTranspose_apply, pauliZ_apply]
    let hXX_sq : (pauliX ⊗ₖ pauliX) * (pauliX ⊗ₖ pauliX) = 1 := by
      rw [← Matrix.mul_kronecker_mul, pauliX_mul_self, Matrix.one_kronecker_one]
    let hZZ_sq : (pauliZ ⊗ₖ pauliZ) * (pauliZ ⊗ₖ pauliZ) = 1 := by
      rw [← Matrix.mul_kronecker_mul, pauliZ_mul_self, Matrix.one_kronecker_one]
    let M : Fin 2 → POVM Bool ((Fin 1 → Bool) × Bool)
      | 0 => (POVM.ofObservable (pauliX ⊗ₖ pauliX) hXX_H hXX_sq).reindex ep
      | 1 => (POVM.ofObservable (pauliZ ⊗ₖ pauliZ) hZZ_H hZZ_sq).reindex ep
    (∀ (x : Fin 2 → Bool) (i : Fin 2),
      (M i).densityProb (∑ j ∈ ({()} : Finset Unit),
        (K x j ⊗ₖ (1 : Matrix Bool Bool ℂ)) * σ * (K x j ⊗ₖ (1 : Matrix Bool Bool ℂ))ᴴ)
        (x i) = 1) ∧
      (Fintype.card (Fin 2) : ℝ) * (1 - Real.binEntropy 1 / Real.log 2) ≤ 2 * (1 : ℕ) := by
  intro e bellVec σ aliceU K ep hXX_H hZZ_H hXX_sq hZZ_sq M
  have hσ : IsDensityMatrix σ := by
    refine isDensityMatrix_pureState ?_
    have hsq : ‖bellVec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [bellVec, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, norm_zero, zero_pow two_ne_zero, add_zero, zero_add]
      norm_num
    nlinarith [norm_nonneg bellVec]
  have hK : ∀ x, ∑ j ∈ ({()} : Finset Unit), (K x j)ᴴ * K x j = 1 := by
    intro x
    rw [Finset.sum_singleton]
    have hU : aliceU x ∈ Matrix.unitaryGroup Bool ℂ := by
      refine (Matrix.unitaryGroup Bool ℂ).mul_mem ?_ ?_
      · split_ifs
        · exact pauliZ_mem_unitaryGroup
        · exact one_mem _
      · split_ifs
        · exact pauliX_mem_unitaryGroup
        · exact one_mem _
    have hUU : (aliceU x)ᴴ * aliceU x = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    ext i j
    have hij := congrArg (fun M : Matrix Bool Bool ℂ => M i j) hUU
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq, K]
    rw [← hij, Matrix.mul_apply]
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  have hdec : ∀ (x : Fin 2 → Bool) (i : Fin 2),
      (M i).densityProb (∑ j ∈ ({()} : Finset Unit),
        (K x j ⊗ₖ (1 : Matrix Bool Bool ℂ)) * σ * (K x j ⊗ₖ (1 : Matrix Bool Bool ℂ))ᴴ)
        (x i) = 1 := by
    intro x i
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
    have hstate : (∑ j ∈ ({()} : Finset Unit),
        (K x j ⊗ₖ (1 : Matrix Bool Bool ℂ)) * σ * (K x j ⊗ₖ (1 : Matrix Bool Bool ℂ))ᴴ) =
        ((aliceU x ⊗ₖ (1 : Matrix Bool Bool ℂ)) * σ *
          (aliceU x ⊗ₖ (1 : Matrix Bool Bool ℂ))ᴴ).submatrix ep.symm ep.symm := by
      rw [Finset.sum_singleton]
      ext ⟨p1, p2⟩ ⟨q1, q2⟩
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, K, ep, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
        Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply, id_eq]
    have htr : ∀ (N : POVM Bool (Bool × Bool))
        (A : Matrix (Bool × Bool) (Bool × Bool) ℂ) (b : Bool),
        (N.reindex ep).densityProb (A.submatrix ep.symm ep.symm) b = N.densityProb A b := by
      intro N A b
      simp only [POVM.densityProb, POVM.reindex, Matrix.trace, Matrix.diag_apply]
      apply congrArg Complex.re
      refine Fintype.sum_equiv ep.symm _ _ fun p => ?_
      simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact Fintype.sum_equiv ep.symm _ _ fun _ => rfl
    let bellOut : EuclideanSpace ℂ (Bool × Bool) :=
      WithLp.toLp 2 fun p : Bool × Bool =>
        if p.1 = xor p.2 (x 1) then
          (if x 0 && p.1 then -((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ)⁻¹ : ℂ))
        else 0
    have hvec : WithLp.toLp 2 ((aliceU x ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ bellVec.ofLp) =
        bellOut := by
      ext ⟨a, b⟩
      cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases a <;> cases b <;>
        simp [aliceU, bellVec, bellOut, hx0, hx1, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          Matrix.mul_apply, pauliX_apply, pauliZ_apply, Matrix.one_apply]
    rw [hstate]
    fin_cases i
    · change ((POVM.ofObservable (pauliX ⊗ₖ pauliX) hXX_H hXX_sq).reindex ep).densityProb _
        (x 0) = 1
      rw [htr, hconjPure, hvec, POVM.densityProb_pureState]
      cases hx0 : x 0 <;> cases hx1 : x 1 <;>
        (simp only [POVM.prob, POVM.ofObservable_effect, bellOut, hx0, hx1, dotProduct,
          Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.smul_apply,
          Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.kroneckerMap_apply,
          pauliX_apply, Pi.star_apply, smul_eq_mul, Bool.cond_false, Bool.cond_true, ↓reduceIte,
          Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true,
          Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true, Complex.star_def,
          mul_zero, add_zero, zero_add, mul_neg, mul_one];
          norm_num;
          ring_nf;
          rw [Real.sq_sqrt (by norm_num)];
          norm_num)
    · change ((POVM.ofObservable (pauliZ ⊗ₖ pauliZ) hZZ_H hZZ_sq).reindex ep).densityProb _
        (x 1) = 1
      rw [htr, hconjPure, hvec, POVM.densityProb_pureState]
      cases hx0 : x 0 <;> cases hx1 : x 1 <;>
        (simp only [POVM.prob, POVM.ofObservable_effect, bellOut, hx0, hx1, dotProduct,
          Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.smul_apply,
          Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.kroneckerMap_apply,
          pauliZ_apply, Pi.star_apply, smul_eq_mul, Bool.cond_false, Bool.cond_true, ↓reduceIte,
          Bool.false_eq_true, Bool.true_eq_false, Bool.false_and, Bool.true_and, Bool.xor_false,
          Bool.xor_true, Complex.star_def, mul_zero, add_zero, zero_add, mul_neg, neg_neg,
          mul_one];
          norm_num;
          ring_nf;
          rw [Real.sq_sqrt (by norm_num)];
          norm_num)
  refine ⟨hdec, entanglementAssisted_qrac_qubits_worstCase_le ({()} : Finset Unit) K hK hσ M
    (p := 1) (by norm_num) fun x i => (hdec x i).ge⟩

end
