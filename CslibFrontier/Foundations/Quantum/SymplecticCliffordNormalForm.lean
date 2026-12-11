/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.StabilizerNullity
import CslibFrontier.Foundations.Quantum.PauliStoneVonNeumann
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symplectic Clifford Normal Form for Hyperbolic Pauli Pairs

This module proves the symplectic Clifford normal form for families of `K` pairwise-commuting
hyperbolic Pauli pairs on `n` qubits: every such family `(P₁, P₂)` satisfies `K ≤ n` and admits
a Clifford unitary `U : unitaryGroup (Fin n → Bool) ℂ` mapping `(hermPauliOp (P₁ i), hermPauliOp
(P₂ i))` with **exact `+1` unsigned signs** to either canonical single-qubit `(X_i, Z_i)` pairs
(`Cslib.Quantum.exists_clifford_hyperbolic_XZ`) or canonical single-qubit `(X_i, Y_i)` pairs
(`Cslib.Quantum.exists_clifford_hyperbolic_XY`) on the first `K` qubits.

## Proof overview

1. **Symplectic basis completion (`Cslib.Quantum.exists_symplectic_basis_extension`):**
   Using the isotropic centralizer dimension bound (`K ≤ n`) and `𝔽₂`-linear symplectic projection,
   any `K` pairwise-commuting hyperbolic pairs in `(PauliVec n, pauliSymp)` extend to a full
   symplectic basis `(Xvec, Zvec) : Fin n → PauliVec n`.
2. **Clifford unitary via Pauli Stone–von Neumann:**
   Given a full symplectic basis `(Xvec, Zvec)` and signed Hermitian Pauli generators
   `A_j = ± hermPauliOp (Xvec j)`, `B_j = ± hermPauliOp (Zvec j)`, their ordered products form a
   `PauliRep (Fin n) (Fin n → Bool)`. Applying `PauliRep.exists_unitary_eq_pauli` yields a
   multiplicity-1 unitary `U` conjugating `A_j ↦ X_j` and `B_j ↦ Z_j` with exact `+1` signs.
   Because `(Xvec, Zvec)` spans `PauliVec n`, every Pauli operator is conjugated to a signed Pauli
   operator, certifying `IsCliffordUnitary U`.
3. **Canonical `(X, Z)` and `(X, Y)` normal forms:**
   Setting `A_j = hermPauliOp (Xvec j)` and `B_j = hermPauliOp (Zvec j)` yields
   `exists_clifford_hyperbolic_XZ`; replacing the first `K` generators `B_i` with
   `(-i) • (hermPauliOp (P₁ i) * hermPauliOp (P₂ i))` yields `exists_clifford_hyperbolic_XY`.

## Main results

* `Cslib.Quantum.exists_symplectic_basis_extension`:
  symplectic basis completion for `K` pairwise-commuting hyperbolic pairs in `PauliVec n`.
* `Cslib.Quantum.exists_clifford_hyperbolic_XZ`:
  Clifford unitary mapping `K` commuting hyperbolic pairs to canonical `(X_i, Z_i)` with `+1`
  signs on the first `K` qubits.
* `Cslib.Quantum.exists_clifford_hyperbolic_XY`:
  Clifford unitary mapping `K` commuting hyperbolic pairs to canonical `(X_i, Y_i)` with `+1`
  signs on the first `K` qubits.
-/

public section

namespace Cslib.Quantum

open Matrix Finset BitString
open scoped Kronecker

/-! ### 1. Symplectic bilinear form helpers and basis completion -/

private lemma pauliSymp_sum_left' {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → PauliVec N)
    (q : PauliVec N) : pauliSymp (∑ i ∈ s, f i) q = ∑ i ∈ s, pauliSymp (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, pauliSymp_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pauliSymp_add_left, ih]

private lemma hyperbolic_card_le {n K : ℕ} (P₁ P₂ : Fin K → PauliVec n)
    (hpair : ∀ i, pauliSymp (P₁ i) (P₂ i) = 1)
    (hcomm : ∀ i j, i ≠ j →
      pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 ∧ pauliSymp (P₂ i) (P₂ j) = 0) :
    K ≤ n := by
  have h := isotropic_centralizer_dim_le P₁ P₂ hpair
    (fun i j hij => ⟨(hcomm i j hij).1, (hcomm i j hij).2.1⟩) ⊥
    (fun p hp _ _ => by rw [(Submodule.mem_bot (ZMod 2)).mp hp, pauliSymp_zero_left])
    Finset.univ (fun i _ q hq => by
      rw [(Submodule.mem_bot (ZMod 2)).mp hq, pauliSymp_zero_left, pauliSymp_zero_left]
      exact ⟨rfl, rfl⟩)
  rw [finrank_bot, zero_add, Finset.card_univ, Fintype.card_fin] at h
  exact h

private lemma exists_nonzero_symp_orth {n K : ℕ} (hKlt : K < n) (P₁ P₂ : Fin K → PauliVec n) :
    ∃ u : PauliVec n, u ≠ 0 ∧ ∀ i : Fin K, pauliSymp u (P₁ i) = 0 ∧ pauliSymp u (P₂ i) = 0 := by
  let Φ : PauliVec n →ₗ[ZMod 2] (Fin K → ZMod 2) × (Fin K → ZMod 2) :=
    { toFun := fun p => (fun i => pauliSymp p (P₁ i), fun i => pauliSymp p (P₂ i))
      map_add' := fun p q => Prod.ext
        (funext fun i => pauliSymp_add_left p q (P₁ i))
        (funext fun i => pauliSymp_add_left p q (P₂ i))
      map_smul' := fun c p => Prod.ext
        (funext fun i => pauliSymp_smul_left c p (P₁ i))
        (funext fun i => pauliSymp_smul_left c p (P₂ i)) }
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
    intro hbot
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hbot, finrank_bot, add_zero, Module.finrank_prod, Module.finrank_pi,
      Fintype.card_fin] at hrk
    have hle : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ 2 * K := by
      calc Module.finrank (ZMod 2) (LinearMap.range Φ)
          ≤ Module.finrank (ZMod 2) ((Fin K → ZMod 2) × (Fin K → ZMod 2)) := Submodule.finrank_le _
        _ = 2 * K := by rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]; omega
    omega
  obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨u, hu_ne, fun i => ?_⟩
  have h0 := LinearMap.mem_ker.mp hu_ker
  exact ⟨congrFun (congrArg Prod.fst h0) i, congrFun (congrArg Prod.snd h0) i⟩

private lemma exists_hyperbolic_step {n K : ℕ} (hKlt : K < n) (P₁ P₂ : Fin K → PauliVec n)
    (hpair : ∀ i, pauliSymp (P₁ i) (P₂ i) = 1)
    (hcomm : ∀ i j, i ≠ j →
      pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 ∧ pauliSymp (P₂ i) (P₂ j) = 0) :
    ∃ u v : PauliVec n, pauliSymp u v = 1 ∧
      ∀ i : Fin K, pauliSymp u (P₁ i) = 0 ∧ pauliSymp u (P₂ i) = 0 ∧
        pauliSymp v (P₁ i) = 0 ∧ pauliSymp v (P₂ i) = 0 := by
  obtain ⟨u, hu_ne, hu_orth⟩ := exists_nonzero_symp_orth hKlt P₁ P₂
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : PauliVec n, pauliSymp u v₀ = 1 := by
    by_contra hall
    push Not at hall
    exact hu_ne (pauliSymp_nondeg fun q => by
      have hq := hall q
      generalize pauliSymp u q = c at hq ⊢
      fin_cases c <;> first | rfl | exact absurd rfl hq)
  let v : PauliVec n :=
    v₀ + (∑ i : Fin K, pauliSymp v₀ (P₂ i) • P₁ i) + ∑ i : Fin K, pauliSymp v₀ (P₁ i) • P₂ i
  have hsum_zero : ∀ (c : Fin K → ZMod 2) (V : Fin K → PauliVec n) (w : PauliVec n),
      (∀ i, pauliSymp (V i) w = 0) →
      (∑ i : Fin K, pauliSymp (c i • V i) w) = 0 := fun c V w hw =>
    Finset.sum_eq_zero fun i _ => by rw [pauliSymp_smul_left, hw i, mul_zero]
  have hsum_diag : ∀ (c : Fin K → ZMod 2) (V : Fin K → PauliVec n) (j : Fin K) (w : PauliVec n),
      pauliSymp (V j) w = 1 → (∀ i, i ≠ j → pauliSymp (V i) w = 0) →
      (∑ i : Fin K, pauliSymp (c i • V i) w) = c j := fun c V j w h1 h0 => by
    rw [Finset.sum_eq_single j]
    · rw [pauliSymp_smul_left, h1, mul_one]
    · intro i _ hij
      rw [pauliSymp_smul_left, h0 i hij, mul_zero]
    · intro hm
      exact absurd (Finset.mem_univ j) hm
  have hv_P1 : ∀ j : Fin K, pauliSymp v (P₁ j) = 0 := fun j => by
    dsimp only [v]
    rw [pauliSymp_add_left, pauliSymp_add_left, pauliSymp_sum_left', pauliSymp_sum_left',
      hsum_zero _ P₁ (P₁ j) (fun i => by
        by_cases hij : i = j
        · exact hij ▸ pauliSymp_self _
        · exact (hcomm i j hij).1),
      add_zero,
      hsum_diag _ P₂ j (P₁ j) (by rw [pauliSymp_comm, hpair j])
        (fun i hij => by rw [pauliSymp_comm, (hcomm j i hij.symm).2.1]),
      CharTwo.add_self_eq_zero _]
  have hv_P2 : ∀ j : Fin K, pauliSymp v (P₂ j) = 0 := fun j => by
    dsimp only [v]
    rw [pauliSymp_add_left, pauliSymp_add_left, pauliSymp_sum_left', pauliSymp_sum_left',
      hsum_diag _ P₁ j (P₂ j) (hpair j) (fun i hij => (hcomm i j hij).2.1),
      hsum_zero _ P₂ (P₂ j) (fun i => by
        by_cases hij : i = j
        · exact hij ▸ pauliSymp_self _
        · exact (hcomm i j hij).2.2),
      add_zero, CharTwo.add_self_eq_zero _]
  have huv : pauliSymp u v = 1 := by
    dsimp only [v]
    rw [pauliSymp_add_right, pauliSymp_add_right,
      pauliSymp_comm u (∑ i : Fin K, pauliSymp v₀ (P₂ i) • P₁ i), pauliSymp_sum_left',
      pauliSymp_comm u (∑ i : Fin K, pauliSymp v₀ (P₁ i) • P₂ i), pauliSymp_sum_left',
      hsum_zero _ P₁ u (fun i => by rw [pauliSymp_comm, (hu_orth i).1]),
      hsum_zero _ P₂ u (fun i => by rw [pauliSymp_comm, (hu_orth i).2]),
      add_zero, add_zero, hv₀]
  exact ⟨u, v, huv, fun i => ⟨(hu_orth i).1, (hu_orth i).2, hv_P1 i, hv_P2 i⟩⟩

private lemma exists_symplectic_basis_aux {n : ℕ} :
    ∀ d K : ℕ, ∀ (hK : K + d = n) (P₁ P₂ : Fin K → PauliVec n),
      (∀ i, pauliSymp (P₁ i) (P₂ i) = 1) →
      (∀ i j, i ≠ j →
        pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 ∧ pauliSymp (P₂ i) (P₂ j) = 0) →
      ∃ (Xvec Zvec : Fin n → PauliVec n),
        (∀ i : Fin K, Xvec ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩ = P₁ i ∧
          Zvec ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩ = P₂ i) ∧
        (∀ j : Fin n, pauliSymp (Xvec j) (Zvec j) = 1) ∧
        (∀ j k : Fin n, j ≠ k →
          pauliSymp (Xvec j) (Xvec k) = 0 ∧ pauliSymp (Xvec j) (Zvec k) = 0 ∧
            pauliSymp (Zvec j) (Zvec k) = 0) := by
  intro d
  induction d with
  | zero =>
    intro K hK P₁ P₂ hpair hcomm
    have hKn : K = n := by omega
    subst hKn
    exact ⟨P₁, P₂, fun i => ⟨rfl, rfl⟩, hpair, hcomm⟩
  | succ d ih =>
    intro K hK P₁ P₂ hpair hcomm
    obtain ⟨u, v, huv, horth⟩ := exists_hyperbolic_step (by omega : K < n) P₁ P₂ hpair hcomm
    let P₁' : Fin (K + 1) → PauliVec n := fun i => if h : i.val < K then P₁ ⟨i.val, h⟩ else u
    let P₂' : Fin (K + 1) → PauliVec n := fun i => if h : i.val < K then P₂ ⟨i.val, h⟩ else v
    have hpair' : ∀ i : Fin (K + 1), pauliSymp (P₁' i) (P₂' i) = 1 := fun i => by
      dsimp only [P₁', P₂']
      split_ifs with h
      · exact hpair ⟨i.val, h⟩
      · exact huv
    have hcomm' : ∀ i j : Fin (K + 1), i ≠ j →
        pauliSymp (P₁' i) (P₁' j) = 0 ∧ pauliSymp (P₁' i) (P₂' j) = 0 ∧
          pauliSymp (P₂' i) (P₂' j) = 0 := fun i j hij => by
      dsimp only [P₁', P₂']
      split_ifs with hi hj hj
      · have hne : (⟨i.val, hi⟩ : Fin K) ≠ ⟨j.val, hj⟩ := fun h =>
          hij (Fin.ext (congrArg (Fin.val : Fin K → ℕ) h))
        exact hcomm ⟨i.val, hi⟩ ⟨j.val, hj⟩ hne
      · refine ⟨by rw [pauliSymp_comm]; exact (horth ⟨i.val, hi⟩).1,
          by rw [pauliSymp_comm]; exact (horth ⟨i.val, hi⟩).2.2.1,
          by rw [pauliSymp_comm]; exact (horth ⟨i.val, hi⟩).2.2.2⟩
      · exact ⟨(horth ⟨j.val, hj⟩).1, (horth ⟨j.val, hj⟩).2.1, (horth ⟨j.val, hj⟩).2.2.2⟩
      · exact absurd (Fin.ext (by omega)) hij
    obtain ⟨Xvec, Zvec, hext, hbp, hbc⟩ := ih (K + 1) (by omega) P₁' P₂' hpair' hcomm'
    refine ⟨Xvec, Zvec, fun i => ?_, hbp, hbc⟩
    have h1 := hext ⟨i.val, by omega⟩
    dsimp only [P₁', P₂'] at h1
    simpa only [i.isLt, ↓reduceDIte] using h1

/-- **Symplectic Basis Completion:** Every family of `K` pairwise-commuting hyperbolic Pauli pairs
on `n` qubits satisfies `K ≤ n` and extends to a full symplectic basis `(Xvec, Zvec)` of
`PauliVec n`. -/
theorem exists_symplectic_basis_extension {n K : ℕ} (P₁ P₂ : Fin K → PauliVec n)
    (hpair : ∀ i, pauliSymp (P₁ i) (P₂ i) = 1)
    (hcomm : ∀ i j, i ≠ j →
      pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 ∧ pauliSymp (P₂ i) (P₂ j) = 0) :
    ∃ (hKn : K ≤ n) (Xvec Zvec : Fin n → PauliVec n),
      (∀ i : Fin K, Xvec ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKn⟩ = P₁ i ∧
        Zvec ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKn⟩ = P₂ i) ∧
      (∀ j : Fin n, pauliSymp (Xvec j) (Zvec j) = 1) ∧
      (∀ j k : Fin n, j ≠ k →
        pauliSymp (Xvec j) (Xvec k) = 0 ∧ pauliSymp (Xvec j) (Zvec k) = 0 ∧
          pauliSymp (Zvec j) (Zvec k) = 0) := by
  have hKn : K ≤ n := hyperbolic_card_le P₁ P₂ hpair hcomm
  obtain ⟨Xvec, Zvec, hext, hbp, hbc⟩ :=
    exists_symplectic_basis_aux (n - K) K (by omega) P₁ P₂ hpair hcomm
  exact ⟨hKn, Xvec, Zvec, hext, hbp, hbc⟩

/-! ### 2. Ordered Pauli products and Clifford unitary from a symplectic Pauli representation -/

private noncomputable def listProd {n : ℕ}
    (M : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (a : Fin n → Bool) : List (Fin n) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | [] => 1
  | j :: js => (if a j then M j else 1) * listProd M a js

private lemma listProd_zero {n : ℕ} (M : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (l : List (Fin n)) : listProd M 0 l = 1 := by
  induction l with
  | nil => rfl
  | cons j js ih =>
    change (if (false : Bool) then M j else 1) * listProd M 0 js = 1
    rw [ite_eq_right Bool.false_ne_true, Matrix.one_mul, ih]

private lemma listProd_comm_mat {n : ℕ} {M : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (a : Fin n → Bool) (l : List (Fin n))
    (hcomm : ∀ j ∈ l, N * M j = M j * N) :
    N * listProd M a l = listProd M a l * N := by
  induction l with
  | nil => simp only [listProd, Matrix.mul_one, Matrix.one_mul]
  | cons j js ih =>
    simp only [listProd]
    have hj : N * (if a j then M j else 1) = (if a j then M j else 1) * N := by
      cases a j
      · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.mul_one, Matrix.one_mul]
      · simp only [↓reduceIte]; exact hcomm j List.mem_cons_self
    have hjs := ih fun k hk => hcomm k (List.mem_cons_of_mem j hk)
    calc N * ((if a j then M j else 1) * listProd M a js)
        = (N * (if a j then M j else 1)) * listProd M a js := by rw [Matrix.mul_assoc]
      _ = (if a j then M j else 1) * (N * listProd M a js) := by rw [hj, Matrix.mul_assoc]
      _ = (if a j then M j else 1) * listProd M a js * N := by rw [hjs, Matrix.mul_assoc]

private lemma listProd_isHermitian {n : ℕ} {M : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hH : ∀ j, (M j).IsHermitian) (hC : ∀ j k, M j * M k = M k * M j)
    (a : Fin n → Bool) (l : List (Fin n)) : (listProd M a l).IsHermitian := by
  induction l with
  | nil => exact Matrix.isHermitian_one
  | cons j js ih =>
    rw [listProd, IsHermitian, conjTranspose_mul, ih.eq]
    have hH1 : (if a j then M j else (1 : Matrix _ _ ℂ))ᴴ = if a j then M j else 1 := by
      cases a j
      · simp only [Bool.false_eq_true, ↓reduceIte, conjTranspose_one]
      · simp only [↓reduceIte, (hH j).eq]
    rw [hH1]
    exact (listProd_comm_mat a js fun k _ => by
      cases a j
      · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_mul, Matrix.mul_one]
      · simp only [↓reduceIte]; exact hC j k).symm

private lemma listProd_mul {n : ℕ} {M : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hC : ∀ j k, M j * M k = M k * M j) (hsq : ∀ j, M j * M j = 1)
    (a a' : Fin n → Bool) (l : List (Fin n)) :
    listProd M a l * listProd M a' l = listProd M (a + a') l := by
  induction l with
  | nil => simp only [listProd, Matrix.mul_one]
  | cons j js ih =>
    simp only [listProd]
    have hcomm : listProd M a js * (if a' j then M j else 1) =
        (if a' j then M j else 1) * listProd M a js :=
      (listProd_comm_mat a js fun k _ => by
        cases a' j
        · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_mul, Matrix.mul_one]
        · simp only [↓reduceIte]; exact hC j k).symm
    have hstep : (if a j then M j else 1) * (if a' j then M j else 1) =
        if (a + a') j then M j else 1 := by
      change (if a j then M j else 1) * (if a' j then M j else 1) =
        if (a j ^^ a' j) then M j else 1
      cases a j <;> cases a' j <;>
        simp only [Bool.false_eq_true, Bool.xor_false, Bool.xor_true, Bool.not_true,
          Bool.not_false, ↓reduceIte, Matrix.one_mul, Matrix.mul_one, hsq j]
    calc (if a j then M j else 1) * listProd M a js *
          ((if a' j then M j else 1) * listProd M a' js)
        = (if a j then M j else 1) * (listProd M a js * (if a' j then M j else 1)) *
          listProd M a' js := by noncomm_ring
      _ = ((if a j then M j else 1) * (if a' j then M j else 1)) *
          (listProd M a js * listProd M a' js) := by rw [hcomm]; noncomm_ring
      _ = (if (a + a') j then M j else 1) * listProd M (a + a') js := by rw [hstep, ih]

private lemma listProd_single {n : ℕ} (M : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (k : Fin n) (l : List (Fin n)) (hnodup : l.Nodup) (hk : k ∈ l) :
    listProd M (Pi.single k true) l = M k := by
  have hsingle_ne : ∀ {r s : Fin n}, r ≠ s → (Pi.single s true : Fin n → Bool) r = false :=
    fun {r s} hrs => (Pi.single_eq_of_ne (M := fun _ => Bool) hrs true).trans rfl
  induction l with
  | nil => exact absurd hk List.not_mem_nil
  | cons j js ih =>
    rw [List.nodup_cons] at hnodup
    simp only [listProd]
    by_cases hjk : j = k
    · subst hjk
      have hrest : listProd M (Pi.single j true) js = 1 := by
        have hzero : ∀ l' : List (Fin n), j ∉ l' → listProd M (Pi.single j true) l' = 1 := by
          intro l'
          induction l' with
          | nil => intro _; rfl
          | cons r rs ihr =>
            intro hnr
            simp only [listProd]
            have hrj : r ≠ j := fun h => hnr (h ▸ List.mem_cons_self)
            rw [hsingle_ne hrj, ite_eq_right Bool.false_ne_true, Matrix.one_mul,
              ihr fun h => hnr (List.mem_cons_of_mem r h)]
        exact hzero js hnodup.1
      rw [Pi.single_eq_same, ite_eq_left rfl, hrest, Matrix.mul_one]
    · have hkjs : k ∈ js := (List.mem_cons.mp hk).resolve_left (Ne.symm hjk)
      rw [hsingle_ne hjk, ite_eq_right Bool.false_ne_true, Matrix.one_mul, ih hnodup.2 hkjs]

private lemma mat_mul_listProd_sign {n : ℕ} {M : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (k : Fin n)
    (hanti : ∀ j, N * M j = (if j = k then (-1 : ℂ) else 1) • (M j * N))
    (a : Fin n → Bool) (l : List (Fin n)) (hnodup : l.Nodup) :
    N * listProd M a l =
      (signVal (if k ∈ l then a k else false) : ℂ) • (listProd M a l * N) := by
  induction l with
  | nil =>
    simp only [listProd, List.not_mem_nil, ↓reduceIte, signVal_false, Complex.ofReal_one,
      one_smul, Matrix.mul_one, Matrix.one_mul]
  | cons j js ih =>
    rw [List.nodup_cons] at hnodup
    simp only [listProd]
    have hstep : N * (if a j then M j else 1) =
        (if j = k ∧ a j = true then (-1 : ℂ) else 1) • ((if a j then M j else 1) * N) := by
      cases haj : a j
      · simp only [Bool.false_eq_true, and_false, ↓reduceIte, one_smul, Matrix.mul_one,
          Matrix.one_mul]
      · simp only [and_true, ↓reduceIte]; exact hanti j
    calc N * ((if a j then M j else 1) * listProd M a js)
        = (N * (if a j then M j else 1)) * listProd M a js := by rw [Matrix.mul_assoc]
      _ = (if j = k ∧ a j = true then (-1 : ℂ) else 1) •
            ((if a j then M j else 1) * (N * listProd M a js)) := by
          rw [hstep, Matrix.smul_mul, Matrix.mul_assoc]
      _ = ((if j = k ∧ a j = true then (-1 : ℂ) else 1) *
            (signVal (if k ∈ js then a k else false) : ℂ)) •
            ((if a j then M j else 1) * listProd M a js * N) := by
          rw [ih hnodup.2, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = (signVal (if k ∈ j :: js then a k else false) : ℂ) •
            ((if a j then M j else 1) * listProd M a js * N) := by
          congr 1
          by_cases hjk : j = k
          · subst hjk
            rw [ite_eq_right hnodup.1, ite_eq_left List.mem_cons_self, signVal_false,
              Complex.ofReal_one, mul_one]
            cases a j <;> simp only [Bool.false_eq_true, and_false, and_true, ↓reduceIte,
              signVal_false, signVal_true, Complex.ofReal_one, Complex.ofReal_neg]
          · have hmem : (k ∈ j :: js) ↔ (k ∈ js) := by
              rw [List.mem_cons]; exact ⟨fun h => h.resolve_left (Ne.symm hjk), Or.inr⟩
            simp only [hjk, false_and, ↓reduceIte, one_mul, hmem]

private lemma listProd_mul_listProd_sign {n : ℕ}
    {A B : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hanti : ∀ k j, B k * A j = (if j = k then (-1 : ℂ) else 1) • (A j * B k))
    (a b : Fin n → Bool) :
    listProd B b (List.finRange n) * listProd A a (List.finRange n) =
      (signVal (a ⬝ᵥ b) : ℂ) •
        (listProd A a (List.finRange n) * listProd B b (List.finRange n)) := by
  have hB : ∀ k : Fin n, B k * listProd A a (List.finRange n) =
      (signVal (a k) : ℂ) • (listProd A a (List.finRange n) * B k) := fun k => by
    have h := mat_mul_listProd_sign k (hanti k) a (List.finRange n) (List.nodup_finRange n)
    rwa [ite_eq_left (List.mem_finRange k)] at h
  have haux : ∀ l : List (Fin n),
      listProd B b l * listProd A a (List.finRange n) =
        (signVal (l.foldr (fun k acc => (a k && b k) ^^ acc) false) : ℂ) •
          (listProd A a (List.finRange n) * listProd B b l) := fun l => by
    induction l with
    | nil =>
      simp only [listProd, List.foldr_nil, signVal_false, Complex.ofReal_one, one_smul,
        Matrix.one_mul, Matrix.mul_one]
    | cons k ks ih =>
      simp only [listProd, List.foldr_cons]
      have hstep : (if b k then B k else 1) * listProd A a (List.finRange n) =
          (signVal (a k && b k) : ℂ) •
            (listProd A a (List.finRange n) * (if b k then B k else 1)) := by
        cases b k
        · simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte, signVal_false,
            Complex.ofReal_one, one_smul, Matrix.one_mul, Matrix.mul_one]
        · simp only [Bool.and_true, ↓reduceIte]; exact hB k
      calc (if b k then B k else 1) * listProd B b ks * listProd A a (List.finRange n)
          = (if b k then B k else 1) * (listProd B b ks * listProd A a (List.finRange n)) := by
              rw [Matrix.mul_assoc]
        _ = (signVal (ks.foldr (fun k acc => (a k && b k) ^^ acc) false) : ℂ) •
              ((if b k then B k else 1) * listProd A a (List.finRange n) * listProd B b ks) := by
              rw [ih, Matrix.mul_smul, Matrix.mul_assoc]
        _ = ((signVal (ks.foldr (fun k acc => (a k && b k) ^^ acc) false) : ℂ) *
              (signVal (a k && b k) : ℂ)) •
              (listProd A a (List.finRange n) * ((if b k then B k else 1) * listProd B b ks)) := by
              rw [hstep, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
        _ = _ := by
              congr 1; rw [mul_comm]
              exact_mod_cast (signVal_xor (a k && b k) _).symm
  have hfold : (List.finRange n).foldr (fun k acc => (a k && b k) ^^ acc) false = a ⬝ᵥ b := by
    have hsum : ∀ l : List (Fin n), l.Nodup →
        l.foldr (fun k acc => (a k && b k) ^^ acc) false = ∑ k ∈ l.toFinset, a k * b k := by
      intro l
      induction l with
      | nil => intro _; simp only [List.foldr_nil, List.toFinset_nil, Finset.sum_empty]; rfl
      | cons k ks ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        rw [List.foldr_cons, List.toFinset_cons,
          Finset.sum_insert (by simpa only [List.mem_toFinset] using hnd.1), ih hnd.2]; rfl
    rw [hsum (List.finRange n) (List.nodup_finRange n), List.toFinset_finRange]; rfl
  rw [haux (List.finRange n), hfold]

private lemma listProd_exists_pauli_phase {n : ℕ}
    {M : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (v : Fin n → PauliVec n)
    (hM : ∀ j, ∃ s : Bool, M j = (if s then (-1 : ℂ) else 1) • hermPauliOp (v j))
    (a : Fin n → Bool) (l : List (Fin n)) :
    ∃ c : ℂ, c ≠ 0 ∧ listProd M a l =
        c • hermPauliOp (l.foldr (fun j acc => (if a j then v j else 0) + acc) 0) := by
  induction l with
  | nil =>
    exact ⟨1, one_ne_zero, by simp only [listProd, List.foldr_nil, hermPauliOp_zero, one_smul]⟩
  | cons j js ih =>
    obtain ⟨c₂, hc₂, hjs⟩ := ih
    simp only [listProd, List.foldr_cons]
    cases haj : a j
    · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_mul, zero_add]
      exact ⟨c₂, hc₂, hjs⟩
    · simp only [↓reduceIte]
      obtain ⟨s, hs⟩ := hM j
      obtain ⟨c₁, hc₁4, _, hmul⟩ := hermPauliOp_mul_exists_phase (v j)
        (js.foldr (fun j acc => (if a j then v j else 0) + acc) 0)
      have hs_ne : (if s then (-1 : ℂ) else 1) ≠ 0 := by cases s <;> norm_num
      have hc₁_ne : c₁ ≠ 0 := by
        rcases hc₁4 with rfl | rfl | rfl | rfl <;> norm_num [Complex.I_ne_zero]
      refine ⟨(if s then (-1 : ℂ) else 1) * c₂ * c₁, mul_ne_zero (mul_ne_zero hs_ne hc₂) hc₁_ne, ?_⟩
      rw [hs, hjs, Matrix.smul_mul, Matrix.mul_smul, hmul, smul_smul, smul_smul]

private lemma symplectic_basis_span_top {n : ℕ} (Xvec Zvec : Fin n → PauliVec n)
    (hbp : ∀ j : Fin n, pauliSymp (Xvec j) (Zvec j) = 1)
    (hbc : ∀ j k : Fin n, j ≠ k →
      pauliSymp (Xvec j) (Xvec k) = 0 ∧ pauliSymp (Xvec j) (Zvec k) = 0 ∧
        pauliSymp (Zvec j) (Zvec k) = 0) :
    Submodule.span (ZMod 2) (Set.range (Sum.elim Xvec Zvec)) = ⊤ := by
  have hli : LinearIndependent (ZMod 2) (Sum.elim Xvec Zvec) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x
    have hsplit : (∑ y : Fin n ⊕ Fin n, c y • Sum.elim Xvec Zvec y) =
        (∑ j : Fin n, c (Sum.inl j) • Xvec j) + ∑ j : Fin n, c (Sum.inr j) • Zvec j := by
      rw [Fintype.sum_sum_type]
      rfl
    rw [hsplit] at hc
    have hpair_vanish : ∀ (c₁ c₂ : Fin n → ZMod 2) (V W : Fin n → PauliVec n) (k : Fin n),
        (∑ j : Fin n, c₁ j • V j) + (∑ j : Fin n, c₂ j • W j) = 0 →
        pauliSymp (V k) (W k) = 1 →
        (∀ j, j ≠ k → pauliSymp (V j) (W k) = 0) →
        (∀ j, pauliSymp (W j) (W k) = 0) →
        c₁ k = 0 := by
      intro c₁ c₂ V W k hsum h1 hVW hWW
      have h0 : pauliSymp ((∑ j, c₁ j • V j) + ∑ j, c₂ j • W j) (W k) = 0 := by
        rw [hsum, pauliSymp_zero_left]
      rw [pauliSymp_add_left, pauliSymp_sum_left', pauliSymp_sum_left'] at h0
      have h2 : (∑ j : Fin n, pauliSymp (c₂ j • W j) (W k)) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [pauliSymp_smul_left, hWW j, mul_zero]
      rw [h2, add_zero, Finset.sum_eq_single k] at h0
      · simpa only [pauliSymp_smul_left, h1, mul_one] using h0
      · intro j _ hjk
        rw [pauliSymp_smul_left, hVW j hjk, mul_zero]
      · intro hm
        exact absurd (Finset.mem_univ k) hm
    cases x with
    | inl k =>
      exact hpair_vanish (fun j => c (Sum.inl j)) (fun j => c (Sum.inr j)) Xvec Zvec k hc (hbp k)
        (fun j hjk => (hbc j k hjk).2.1)
        (fun j => if hjk : j = k then hjk ▸ pauliSymp_self _ else (hbc j k hjk).2.2)
    | inr k =>
      exact hpair_vanish (fun j => c (Sum.inr j)) (fun j => c (Sum.inl j)) Zvec Xvec k
        (by rw [add_comm]; exact hc) (by rw [pauliSymp_comm, hbp k])
        (fun j hjk => by rw [pauliSymp_comm, (hbc k j hjk.symm).2.1])
        (fun j => if hjk : j = k then hjk ▸ pauliSymp_self _ else (hbc j k hjk).1)
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card hli, Fintype.card_sum, Fintype.card_fin, Module.finrank_prod,
    Module.finrank_pi, Fintype.card_fin]

private lemma foldr_add_eq_sum {n : ℕ} (f : Fin n → PauliVec n) (l : List (Fin n)) (hnd : l.Nodup) :
    l.foldr (fun j acc => f j + acc) 0 = ∑ j ∈ l.toFinset, f j := by
  induction l with
  | nil => simp only [List.foldr_nil, List.toFinset_nil, Finset.sum_empty]
  | cons j js ih =>
    rw [List.nodup_cons] at hnd
    rw [List.foldr_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa only [List.mem_toFinset] using hnd.1), ih hnd.2]

private lemma pauliVec_symplectic_decomp {n : ℕ} (Xvec Zvec : Fin n → PauliVec n)
    (hbp : ∀ j : Fin n, pauliSymp (Xvec j) (Zvec j) = 1)
    (hbc : ∀ j k : Fin n, j ≠ k →
      pauliSymp (Xvec j) (Xvec k) = 0 ∧ pauliSymp (Xvec j) (Zvec k) = 0 ∧
        pauliSymp (Zvec j) (Zvec k) = 0)
    (p : PauliVec n) :
    let a : Fin n → Bool := fun j => decide (pauliSymp p (Zvec j) ≠ 0)
    let b : Fin n → Bool := fun j => decide (pauliSymp p (Xvec j) ≠ 0)
    p = (List.finRange n).foldr (fun j acc => (if a j then Xvec j else 0) + acc) 0 +
        (List.finRange n).foldr (fun j acc => (if b j then Zvec j else 0) + acc) 0 := by
  intro a b
  rw [foldr_add_eq_sum _ (List.finRange n) (List.nodup_finRange n),
    foldr_add_eq_sum _ (List.finRange n) (List.nodup_finRange n), List.toFinset_finRange]
  let rhs : PauliVec n :=
    (∑ j : Fin n, if a j then Xvec j else 0) + ∑ j : Fin n, if b j then Zvec j else 0
  let d : PauliVec n := p + rhs
  have hzero_sum : ∀ (c : Fin n → Bool) (V : Fin n → PauliVec n) (w : PauliVec n),
      (∀ j : Fin n, pauliSymp (V j) w = 0) →
      (∑ j : Fin n, pauliSymp (if c j then V j else 0) w) = 0 := fun c V w hw =>
    Finset.sum_eq_zero fun j _ => by
      cases c j <;> simp only [Bool.false_eq_true, ↓reduceIte, pauliSymp_zero_left, hw j]
  have hdiag_sum : ∀ (V W : Fin n → PauliVec n) (k : Fin n),
      pauliSymp (V k) (W k) = 1 → (∀ j : Fin n, j ≠ k → pauliSymp (V j) (W k) = 0) →
      (∑ j : Fin n, pauliSymp (if decide (pauliSymp p (W j) ≠ 0) then V j else 0) (W k)) =
        pauliSymp p (W k) := fun V W k h1 h0 => by
    rw [Finset.sum_eq_single k]
    · by_cases hpk : pauliSymp p (W k) = 0
      · rw [ite_eq_right (by simp only [hpk, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, not_false_eq_true]), pauliSymp_zero_left, hpk]
      · rw [ite_eq_left (by simp only [ne_eq, hpk, not_false_eq_true, decide_true]), h1]
        generalize pauliSymp p (W k) = c at hpk ⊢
        fin_cases c <;> first | exact absurd rfl hpk | rfl
    · intro j _ hjk
      cases decide (pauliSymp p (W j) ≠ 0) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, pauliSymp_zero_left, h0 j hjk]
    · intro hm
      exact absurd (Finset.mem_univ k) hm
  have hd_X : ∀ k : Fin n, pauliSymp d (Xvec k) = 0 := fun k => by
    dsimp only [d, rhs]
    rw [pauliSymp_add_left, pauliSymp_add_left, pauliSymp_sum_left', pauliSymp_sum_left',
      hzero_sum a Xvec (Xvec k) (fun j =>
        if h : j = k then h ▸ pauliSymp_self _ else (hbc j k h).1),
      zero_add,
      hdiag_sum Zvec Xvec k (by rw [pauliSymp_comm, hbp k])
        (fun j hjk => by rw [pauliSymp_comm, (hbc k j hjk.symm).2.1]),
      CharTwo.add_self_eq_zero _]
  have hd_Z : ∀ k : Fin n, pauliSymp d (Zvec k) = 0 := fun k => by
    dsimp only [d, rhs]
    rw [pauliSymp_add_left, pauliSymp_add_left, pauliSymp_sum_left', pauliSymp_sum_left',
      hdiag_sum Xvec Zvec k (hbp k) (fun j hjk => (hbc j k hjk).2.1),
      hzero_sum b Zvec (Zvec k) (fun j =>
        if h : j = k then h ▸ pauliSymp_self _ else (hbc j k h).2.2),
      add_zero, CharTwo.add_self_eq_zero _]
  have hd0 : d = 0 := pauliSymp_nondeg fun q => by
    have hq : q ∈ Submodule.span (ZMod 2) (Set.range (Sum.elim Xvec Zvec)) := by
      rw [symplectic_basis_span_top Xvec Zvec hbp hbc]
      exact Submodule.mem_top
    refine Submodule.span_induction (fun y hy => ?_) (by rw [pauliSymp_comm, pauliSymp_zero_left])
      (fun x y _ _ hx hy => by rw [pauliSymp_add_right, hx, hy, add_zero])
      (fun c x _ hx => by rw [pauliSymp_comm, pauliSymp_smul_left, pauliSymp_comm, hx, mul_zero])
      hq
    rcases hy with ⟨j | j, rfl⟩
    · exact hd_X j
    · exact hd_Z j
  have hadd := congrArg (· + rhs) hd0
  dsimp only [d] at hadd
  rw [pauliVec_add_cancel_right, zero_add] at hadd
  exact hadd

private lemma exists_unitary_of_pauliRep_fin {n : ℕ} (R : PauliRep (Fin n) (Fin n → Bool)) :
    ∃ U : unitaryGroup (Fin n → Bool) ℂ,
      (∀ a : Fin n → Bool, U.val * R.X a * U.valᴴ = pauliXPow a) ∧
      (∀ b : Fin n → Bool, U.val * R.Z b * U.valᴴ = pauliZPow b) := by
  obtain ⟨L, Φ, hΦ1, hΦ2, hRX, hRZ⟩ := R.exists_unitary_eq_pauli
  have hLcard : L.card = 1 := by
    have htr1 : (Φ * Φᴴ).trace = ((2 ^ n : ℕ) : ℂ) := by
      rw [hΦ2, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have htr2 : (Φᴴ * Φ).trace = ((2 ^ n * L.card : ℕ) : ℂ) := by
      rw [hΦ1, Matrix.trace_one, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Fintype.card_coe]
    have heq : ((2 ^ n : ℕ) : ℂ) = ((2 ^ n * L.card : ℕ) : ℂ) := by
      rw [← htr1, ← htr2, Matrix.trace_mul_comm]
    have hnat : 2 ^ n = 2 ^ n * L.card := Nat.cast_injective heq
    have h2pos : 0 < 2 ^ n := Nat.pos_of_ne_zero (pow_ne_zero n two_ne_zero)
    exact (Nat.mul_right_inj h2pos.ne').mp (by omega)
  obtain ⟨l₀_val, hL_eq⟩ := Finset.card_eq_one.mp hLcard
  let l₀ : L := ⟨l₀_val, hL_eq ▸ Finset.mem_singleton_self l₀_val⟩
  have hl_uniq : ∀ l : L, l = l₀ := fun l =>
    Subtype.ext (Finset.mem_singleton.mp (hL_eq ▸ l.property))
  let V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := fun x y => Φ x (y, l₀)
  have hVhV : Vᴴ * V = 1 := by
    ext x y
    have h := congrFun (congrFun hΦ1 (x, l₀)) (y, l₀)
    rw [Matrix.mul_apply, Matrix.one_apply] at h ⊢
    simp only [Matrix.conjTranspose_apply, V, Prod.mk.injEq, and_true] at h ⊢
    exact h
  let U : unitaryGroup (Fin n → Bool) ℂ :=
    ⟨Vᴴ, Matrix.mem_unitaryGroup_iff.mpr (by
      rw [star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, hVhV])⟩
  have hconj_eq : ∀ (M N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      M = Φ * (N ⊗ₖ (1 : Matrix L L ℂ)) * Φᴴ → U.val * M * U.valᴴ = N := by
    intro M N hM
    have hMV : M = V * N * Vᴴ := by
      rw [hM]; ext x y
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.conjTranspose_apply, V]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single l₀ (fun l _ hl => absurd (hl_uniq l) hl)
        (fun hm => absurd (Finset.mem_univ l₀) hm)]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_eq_single l₀ (fun l _ hl => absurd (hl_uniq l) hl)
        (fun hm => absurd (Finset.mem_univ l₀) hm), ite_eq_left rfl, mul_one]
    change Vᴴ * M * Vᴴᴴ = N
    rw [Matrix.conjTranspose_conjTranspose, hMV]
    calc Vᴴ * (V * N * Vᴴ) * V = (Vᴴ * V) * N * (Vᴴ * V) := by noncomm_ring
      _ = N := by rw [hVhV, Matrix.one_mul, Matrix.mul_one]
  exact ⟨U, fun a => hconj_eq (R.X a) (pauliXPow a) (hRX a),
    fun b => hconj_eq (R.Z b) (pauliZPow b) (hRZ b)⟩

private lemma isCliffordUnitary_of_symplectic_pauliRep {n : ℕ}
    (Xvec Zvec : Fin n → PauliVec n)
    (hbp : ∀ j : Fin n, pauliSymp (Xvec j) (Zvec j) = 1)
    (hbc : ∀ j k : Fin n, j ≠ k →
      pauliSymp (Xvec j) (Xvec k) = 0 ∧ pauliSymp (Xvec j) (Zvec k) = 0 ∧
        pauliSymp (Zvec j) (Zvec k) = 0)
    (A B : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hA : ∀ j, ∃ s : Bool, A j = (if s then (-1 : ℂ) else 1) • hermPauliOp (Xvec j))
    (hB : ∀ j, ∃ s : Bool, B j = (if s then (-1 : ℂ) else 1) • hermPauliOp (Zvec j))
    {U : unitaryGroup (Fin n → Bool) ℂ}
    (hUX : ∀ a : Fin n → Bool, U.val * listProd A a (List.finRange n) * U.valᴴ = pauliXPow a)
    (hUZ : ∀ b : Fin n → Bool, U.val * listProd B b (List.finRange n) * U.valᴴ = pauliZPow b) :
    IsCliffordUnitary U := by
  have hU1 : U.valᴴ * U.val = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
  have hU2 : U.val * U.valᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.property
  intro p
  let a : Fin n → Bool := fun j => decide (pauliSymp p (Zvec j) ≠ 0)
  let b : Fin n → Bool := fun j => decide (pauliSymp p (Xvec j) ≠ 0)
  obtain ⟨c₁, hc₁, hXa⟩ := listProd_exists_pauli_phase Xvec hA a (List.finRange n)
  obtain ⟨c₂, hc₂, hZb⟩ := listProd_exists_pauli_phase Zvec hB b (List.finRange n)
  obtain ⟨c₃, hc₃4, _, hmul⟩ := hermPauliOp_mul_exists_phase
    ((List.finRange n).foldr (fun j acc => (if a j then Xvec j else 0) + acc) 0)
    ((List.finRange n).foldr (fun j acc => (if b j then Zvec j else 0) + acc) 0)
  rw [← pauliVec_symplectic_decomp Xvec Zvec hbp hbc p] at hmul
  have hprod : listProd A a (List.finRange n) * listProd B b (List.finRange n) =
      (c₁ * c₂ * c₃) • hermPauliOp p := by
    rw [hXa, hZb, Matrix.smul_mul, Matrix.mul_smul, hmul, smul_smul, smul_smul]
  have hc₃ : c₃ ≠ 0 := by rcases hc₃4 with rfl | rfl | rfl | rfl <;> norm_num [Complex.I_ne_zero]
  have hc_ne : c₁ * c₂ * c₃ ≠ 0 := mul_ne_zero (mul_ne_zero hc₁ hc₂) hc₃
  let q : PauliVec n := (toZModSpace (Fin n) a, toZModSpace (Fin n) b)
  have hUprod : U.val * (listProd A a (List.finRange n) * listProd B b (List.finRange n)) * U.valᴴ =
      (-Complex.I) ^ yCount q • hermPauliOp q := by
    have hsplit :
        U.val * (listProd A a (List.finRange n) * listProd B b (List.finRange n)) * U.valᴴ =
          (U.val * listProd A a (List.finRange n) * U.valᴴ) *
          (U.val * listProd B b (List.finRange n) * U.valᴴ) := by
      calc _ = U.val * listProd A a (List.finRange n) * (U.valᴴ * U.val) *
              listProd B b (List.finRange n) * U.valᴴ := by rw [hU1, Matrix.mul_one]; noncomm_ring
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hsplit, hUX a, hUZ b, hermPauliOp, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, smul_smul]
    have hI : (-Complex.I) ^ yCount q * Complex.I ^ yCount q = 1 := by
      rw [← mul_pow]; simp only [neg_mul, Complex.I_mul_I, neg_neg, one_pow]
    rw [hI, one_smul]
  set μ : ℂ := (c₁ * c₂ * c₃)⁻¹ * (-Complex.I) ^ yCount q
  have hconj_p : U.val * hermPauliOp p * U.valᴴ = μ • hermPauliOp q := by
    rw [hprod, Matrix.mul_smul, Matrix.smul_mul] at hUprod
    have h := congrArg (fun M => (c₁ * c₂ * c₃)⁻¹ • M) hUprod
    simp only [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at h
    exact h
  have hμsq : μ * μ = 1 := by
    have hsqL : (U.val * hermPauliOp p * U.valᴴ) * (U.val * hermPauliOp p * U.valᴴ) = 1 := by
      calc _ = U.val * hermPauliOp p * (U.valᴴ * U.val) * hermPauliOp p * U.valᴴ := by noncomm_ring
        _ = U.val * (hermPauliOp p * hermPauliOp p) * U.valᴴ := by
              rw [hU1, Matrix.mul_one]; noncomm_ring
        _ = 1 := by rw [hermPauliOp_mul_self, Matrix.mul_one, hU2]
    rw [hconj_p, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hermPauliOp_mul_self] at hsqL
    have h00 := congrFun (congrFun hsqL 0) 0
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using h00
  have h0 : (μ - 1) * (μ + 1) = 0 := by linear_combination hμsq
  rcases mul_eq_zero.mp h0 with h1 | h2
  · exact ⟨q, false, by rw [hconj_p, sub_eq_zero.mp h1]; simp only [Bool.false_eq_true, ↓reduceIte]⟩
  · exact ⟨q, true, by rw [hconj_p, eq_neg_of_add_eq_zero_left h2]; simp only [↓reduceIte]⟩

private lemma toZModSpace_single_true {n : ℕ} (j : Fin n) :
    toZModSpace (Fin n) (Pi.single j true) = Pi.single j (1 : ZMod 2) := by
  funext k
  by_cases hkj : k = j
  · subst hkj; simp only [toZModSpace_apply, Pi.single_eq_same, bitEquiv_symm_true]
  · simp only [toZModSpace_apply, Pi.single_eq_of_ne hkj]; rfl

private lemma exists_clifford_of_symplectic_paulis {n : ℕ}
    (Xvec Zvec : Fin n → PauliVec n)
    (hbp : ∀ j : Fin n, pauliSymp (Xvec j) (Zvec j) = 1)
    (hbc : ∀ j k : Fin n, j ≠ k →
      pauliSymp (Xvec j) (Xvec k) = 0 ∧ pauliSymp (Xvec j) (Zvec k) = 0 ∧
        pauliSymp (Zvec j) (Zvec k) = 0)
    (A B : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hA : ∀ j, ∃ s : Bool, A j = (if s then (-1 : ℂ) else 1) • hermPauliOp (Xvec j))
    (hB : ∀ j, ∃ s : Bool, B j = (if s then (-1 : ℂ) else 1) • hermPauliOp (Zvec j)) :
    ∃ U : unitaryGroup (Fin n → Bool) ℂ, IsCliffordUnitary U ∧
      ∀ j : Fin n,
        U.val * A j * U.valᴴ = hermPauliOp (Pi.single j 1, 0) ∧
        U.val * B j * U.valᴴ = hermPauliOp (0, Pi.single j 1) := by
  have hprops : ∀ (F : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (V : Fin n → PauliVec n),
      (∀ j, ∃ s : Bool, F j = (if s then (-1 : ℂ) else 1) • hermPauliOp (V j)) →
      (∀ j k, j ≠ k → pauliSymp (V j) (V k) = 0) →
      (∀ j, (F j).IsHermitian) ∧ (∀ j, F j * F j = 1) ∧ (∀ j k, F j * F k = F k * F j) :=
    fun F V hF hV =>
      ⟨fun j => by
        obtain ⟨s, hs⟩ := hF j
        rw [hs, IsHermitian, conjTranspose_smul, (hermPauliOp_isHermitian _).eq]
        congr 1; cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, star_neg, star_one],
       fun j => by
        obtain ⟨s, hs⟩ := hF j
        rw [hs, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hermPauliOp_mul_self]
        cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, mul_neg, neg_neg, one_mul,
          one_smul],
       fun j k => by
        by_cases hjk : j = k
        · subst hjk; rfl
        · obtain ⟨s₁, hs₁⟩ := hF j; obtain ⟨s₂, hs₂⟩ := hF k
          rw [hs₁, hs₂, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, smul_smul, mul_comm (if s₁ then (-1 : ℂ) else 1), hermPauliOp_mul_comm_iff,
            hV j k hjk, ite_eq_left rfl, one_smul]⟩
  obtain ⟨hAH, hAsq, hAC⟩ := hprops A Xvec hA (fun j k hjk => (hbc j k hjk).1)
  obtain ⟨hBH, hBsq, hBC⟩ := hprops B Zvec hB (fun j k hjk => (hbc j k hjk).2.2)
  have hBA : ∀ k j, B k * A j = (if j = k then (-1 : ℂ) else 1) • (A j * B k) := fun k j => by
    obtain ⟨s₁, hs₁⟩ := hB k; obtain ⟨s₂, hs₂⟩ := hA j
    rw [hs₁, hs₂, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, smul_smul, hermPauliOp_mul_comm_iff, pauliSymp_comm]
    by_cases hjk : j = k
    · subst hjk
      rw [hbp j, ite_eq_right one_ne_zero, ite_eq_left rfl, smul_smul]; congr 1; ring
    · rw [(hbc j k hjk).2.1, ite_eq_left rfl, ite_eq_right hjk, one_smul, one_mul, mul_comm]
  let R : PauliRep (Fin n) (Fin n → Bool) :=
    { X := fun a => listProd A a (List.finRange n)
      Z := fun b => listProd B b (List.finRange n)
      isHermitian_X := fun a => listProd_isHermitian hAH hAC a (List.finRange n)
      isHermitian_Z := fun b => listProd_isHermitian hBH hBC b (List.finRange n)
      X_mul := fun a a' => listProd_mul hAC hAsq a a' (List.finRange n)
      Z_mul := fun b b' => listProd_mul hBC hBsq b b' (List.finRange n)
      X_zero := listProd_zero A (List.finRange n)
      Z_zero := listProd_zero B (List.finRange n)
      Z_mul_X := fun a b => listProd_mul_listProd_sign hBA a b }
  obtain ⟨U, hUX, hUZ⟩ := exists_unitary_of_pauliRep_fin R
  refine ⟨U, isCliffordUnitary_of_symplectic_pauliRep Xvec Zvec hbp hbc A B hA hB hUX hUZ,
    fun j => ?_⟩
  have hAj : A j = R.X (Pi.single j true) :=
    (listProd_single A j (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j)).symm
  have hBj : B j = R.Z (Pi.single j true) :=
    (listProd_single B j (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j)).symm
  rw [hAj, hBj, hUX, hUZ, ← toZModSpace_single_true j, hermPauliOp_of_X, hermPauliOp_of_Z]
  exact ⟨rfl, rfl⟩

/-! ### 3. Canonical `(X, Z)` and `(X, Y)` Clifford normal forms -/

/-- **Symplectic Clifford Normal Form `(X, Z)`:**
Every `K` pairwise-commuting hyperbolic Pauli pairs `(P₁, P₂)` on `n` qubits satisfy `K ≤ n` and
are mapped by a Clifford unitary `U` to canonical `(X_i, Z_i)` on the first `K` qubits with exact
`+1` unsigned signs. -/
theorem exists_clifford_hyperbolic_XZ {n K : ℕ} (P₁ P₂ : Fin K → PauliVec n)
    (hpair : ∀ i, pauliSymp (P₁ i) (P₂ i) = 1)
    (hcomm : ∀ i j, i ≠ j →
      pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 ∧ pauliSymp (P₂ i) (P₂ j) = 0) :
    ∃ (hKn : K ≤ n) (U : unitaryGroup (Fin n → Bool) ℂ), IsCliffordUnitary U ∧
      ∀ i : Fin K,
        U.val * hermPauliOp (P₁ i) * U.valᴴ = hermPauliOp (Pi.single ⟨i.val, by omega⟩ 1, 0) ∧
        U.val * hermPauliOp (P₂ i) * U.valᴴ = hermPauliOp (0, Pi.single ⟨i.val, by omega⟩ 1) := by
  obtain ⟨hKn, Xvec, Zvec, hext, hbp, hbc⟩ := exists_symplectic_basis_extension P₁ P₂ hpair hcomm
  obtain ⟨U, hU, hact⟩ := exists_clifford_of_symplectic_paulis Xvec Zvec hbp hbc
    (fun j => hermPauliOp (Xvec j)) (fun j => hermPauliOp (Zvec j))
    (fun _ => ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte, one_smul]⟩)
    (fun _ => ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte, one_smul]⟩)
  refine ⟨hKn, U, hU, fun i => ?_⟩
  have h1 := hact ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKn⟩
  rw [(hext i).1, (hext i).2] at h1
  exact h1

private lemma negI_mul_anticomm_pauli_signed {n : ℕ} {p q : PauliVec n}
    (hpq : pauliSymp p q = 1) :
    ∃ s : Bool, (-Complex.I) • (hermPauliOp p * hermPauliOp q) =
      (if s then (-1 : ℂ) else 1) • hermPauliOp (p + q) := by
  obtain ⟨c, _, _, hmul⟩ := hermPauliOp_mul_exists_phase p q
  have hanti : hermPauliOp q * hermPauliOp p = -(hermPauliOp p * hermPauliOp q) := by
    rw [hermPauliOp_mul_comm_iff, pauliSymp_comm, hpq, ite_eq_right one_ne_zero, neg_one_smul]
  have hsq : ((-Complex.I) • (hermPauliOp p * hermPauliOp q)) *
      ((-Complex.I) • (hermPauliOp p * hermPauliOp q)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hI : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
    rw [hI, neg_one_smul]
    calc -(hermPauliOp p * hermPauliOp q * (hermPauliOp p * hermPauliOp q))
        = -(hermPauliOp p * (hermPauliOp q * hermPauliOp p) * hermPauliOp q) := by noncomm_ring
      _ = (hermPauliOp p * hermPauliOp p) * (hermPauliOp q * hermPauliOp q) := by
            rw [hanti]; noncomm_ring
      _ = 1 := by rw [hermPauliOp_mul_self, hermPauliOp_mul_self, Matrix.mul_one]
  rw [hmul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hermPauliOp_mul_self] at hsq
  have h00 := congrFun (congrFun hsq 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  have h0 : (-Complex.I * c - 1) * (-Complex.I * c + 1) = 0 := by linear_combination h00
  rw [hmul, smul_smul]
  rcases mul_eq_zero.mp h0 with h1 | h2
  · exact ⟨false, by rw [sub_eq_zero.mp h1]; simp only [Bool.false_eq_true, ↓reduceIte]⟩
  · exact ⟨true, by rw [eq_neg_of_add_eq_zero_left h2]; simp only [↓reduceIte]⟩

private lemma single_Y_eq_I_mul_XZ {n : ℕ} (j : Fin n) :
    Complex.I • (hermPauliOp (Pi.single j 1, 0) * hermPauliOp (0, Pi.single j 1)) =
      hermPauliOp (Pi.single j 1, Pi.single j 1) := by
  have hy1 : yCount (Pi.single j (1 : ZMod 2), Pi.single j (1 : ZMod 2)) = 1 := by
    unfold yCount
    have hfilt : (Finset.univ.filter fun k : Fin n =>
        (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) k = 1 ∧
        (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) k = 1) = {j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_self, Finset.mem_singleton]
      constructor
      · intro hk; by_contra hne; rw [Pi.single_eq_of_ne hne] at hk; exact zero_ne_one hk
      · rintro rfl; exact Pi.single_eq_same k 1
    rw [hfilt, Finset.card_singleton]
  conv_rhs => rw [hermPauliOp, hy1, pow_one, ← toZModSpace_single_true j,
    LinearEquiv.symm_apply_apply]
  rw [← toZModSpace_single_true j, hermPauliOp_of_X, hermPauliOp_of_Z]

/-- **Symplectic Clifford Normal Form `(X, Y)`:**
Every `K` pairwise-commuting hyperbolic Pauli pairs `(P₁, P₂)` on `n` qubits satisfy `K ≤ n` and
are mapped by a Clifford unitary `U` to canonical `(X_i, Y_i)` on the first `K` qubits with exact
`+1` unsigned signs. -/
theorem exists_clifford_hyperbolic_XY {n K : ℕ} (P₁ P₂ : Fin K → PauliVec n)
    (hpair : ∀ i, pauliSymp (P₁ i) (P₂ i) = 1)
    (hcomm : ∀ i j, i ≠ j →
      pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 ∧ pauliSymp (P₂ i) (P₂ j) = 0) :
    ∃ (hKn : K ≤ n) (U : unitaryGroup (Fin n → Bool) ℂ), IsCliffordUnitary U ∧
      ∀ i : Fin K,
        U.val * hermPauliOp (P₁ i) * U.valᴴ = hermPauliOp (Pi.single ⟨i.val, by omega⟩ 1, 0) ∧
        U.val * hermPauliOp (P₂ i) * U.valᴴ =
          hermPauliOp (Pi.single ⟨i.val, by omega⟩ 1, Pi.single ⟨i.val, by omega⟩ 1) := by
  let P₂' : Fin K → PauliVec n := fun i => P₁ i + P₂ i
  have hpair' : ∀ i, pauliSymp (P₁ i) (P₂' i) = 1 := fun i => by
    dsimp only [P₂']; rw [pauliSymp_add_right, pauliSymp_self, zero_add, hpair i]
  have hcomm' : ∀ i j, i ≠ j →
      pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂' j) = 0 ∧
        pauliSymp (P₂' i) (P₂' j) = 0 := fun i j hij => by
    dsimp only [P₂']
    refine ⟨(hcomm i j hij).1, ?_, ?_⟩
    · rw [pauliSymp_add_right, (hcomm i j hij).1, (hcomm i j hij).2.1, add_zero]
    · rw [pauliSymp_add_left, pauliSymp_add_right, pauliSymp_add_right,
        (hcomm i j hij).1, (hcomm i j hij).2.1, pauliSymp_comm (P₂ i) (P₁ j),
        (hcomm j i hij.symm).2.1, (hcomm i j hij).2.2]; simp only [add_zero]
  obtain ⟨hKn, Xvec, Zvec, hext, hbp, hbc⟩ :=
    exists_symplectic_basis_extension P₁ P₂' hpair' hcomm'
  let A : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ := fun j => hermPauliOp (Xvec j)
  let B : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ := fun j =>
    if h : j.val < K then
      (-Complex.I) • (hermPauliOp (P₁ ⟨j.val, h⟩) * hermPauliOp (P₂ ⟨j.val, h⟩))
    else hermPauliOp (Zvec j)
  have hB_signed : ∀ j : Fin n,
      ∃ s : Bool, B j = (if s then (-1 : ℂ) else 1) • hermPauliOp (Zvec j) := fun j => by
    dsimp only [B]
    split_ifs with hj
    · rw [(hext ⟨j.val, hj⟩).2]; exact negI_mul_anticomm_pauli_signed (hpair ⟨j.val, hj⟩)
    · exact ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte, one_smul]⟩
  obtain ⟨U, hU, hact⟩ := exists_clifford_of_symplectic_paulis Xvec Zvec hbp hbc A B
    (fun _ => ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte, one_smul]; rfl⟩) hB_signed
  have hU1 : U.valᴴ * U.val = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
  refine ⟨hKn, U, hU, fun i => ?_⟩
  let i' : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKn⟩
  obtain ⟨hAi, hBi⟩ := hact i'
  have hP1 : A i' = hermPauliOp (P₁ i) := by dsimp only [A]; rw [(hext i).1]
  have hP2_eq : hermPauliOp (P₂ i) = Complex.I • (A i' * B i') := by
    dsimp only [B, i']
    rw [dite_eq_left i.isLt, hP1, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc,
      hermPauliOp_mul_self, Matrix.one_mul]
    have hI : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    rw [hI, one_smul]
  refine ⟨by rwa [← hP1], ?_⟩
  rw [hP2_eq, Matrix.mul_smul, Matrix.smul_mul]
  have hsplit : U.val * (A i' * B i') * U.valᴴ =
      (U.val * A i' * U.valᴴ) * (U.val * B i' * U.valᴴ) := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ, hU1, Matrix.one_mul]
  rw [hsplit, hAi, hBi, single_Y_eq_I_mul_XZ]

end Cslib.Quantum
