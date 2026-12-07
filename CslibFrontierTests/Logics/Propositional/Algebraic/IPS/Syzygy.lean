/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (test)

import CslibFrontier.Logics.Propositional.Algebraic.IPS.Syzygy
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring

/-!
# Concrete checks and boundary witnesses for `IPS.Syzygy`

Verified witnesses via strict `module` import:
* Multiplier-tuple round-trip (`linearLift` / `linearCoeff`), syzygy-module membership and coset
  shift on `[X 0, 1 - X 0]` over `ℚ`, `RefutableInLinearSize.append_right`, and finite generation
  (`syzygySubmodule_fg`).
* General `IPS` zero-certificate ideal membership (`y₀ · (y₁ - (1 - x)) ∈ zeroCertificateIdeal`)
  and `zeroCertificateIdeal_eq_inf`.
* Geometric `IPS` positive witness (`P(y₀, y₁) = 1 - y₀ - y₁` refuting `[X 0, 1 - X 0]` over `ℚ`),
  embedding into general `IPS`, and **negative boundary witness** [GrochowPitassi2018]:
  `[X 0 * X 1 - 1, X 0 ^ 2 * X 1]` has an explicit `IPS_LIN` refutation over `ℚ` yet **no**
  geometric `IPS` refutation polynomial over `ℚ` (since `(0, 0)` lies in the Zariski closure of its
  image along `(t, t⁻¹)`).
* Duplicate-literal boundary check showing why `c.Nodup` is needed in
  `toBoolPoly_dvd_indicatorPoly_iff`: `[(0, true), (0, true)]` has polynomial `(1 - X 0)^2`, which
  does not divide `indicatorPoly (fun _ => false) = 1 - X 0` over `ℚ`.
* Greedy Boolean-cube `IPS_LIN` refutation (without `boolAxioms`) of the unsatisfiable 2-clause
  CNF `[[(0, true)], [(0, false)]]` over `ℤ` (a non-field commutative ring) and `VNP ℚ` membership
  of the constant-width unsatisfiable CNF family.
-/

-- Regression tests intentionally export no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.IPSSyzygy

open MvPolynomial Cslib.Logic.PL Cslib.BitString Cslib.Circuits.Arithmetic

/-! ### 1. Syzygy coset and finite generation on `[X 0, 1 - X 0]` over `ℚ` -/

example :
    let F : List (MvPolynomial (Fin 1) ℚ) := [X 0, 1 - X 0]
    let G₀ : Fin F.length → MvPolynomial (Fin 1) ℚ := ![1, 1]
    let S : Fin F.length → MvPolynomial (Fin 1) ℚ := ![1 - X 0, -X 0]
    NS.IsProof F G₀ 1 ∧
      S ∈ IPS.syzygySubmodule F ∧
      NS.IsProof F (G₀ + S) 1 ∧
      (IPS.syzygySubmodule F).FG ∧
      (IPS.zeroCertificateIdeal F).FG := by
  let F : List (MvPolynomial (Fin 1) ℚ) := [X 0, 1 - X 0]
  let G₀ : Fin F.length → MvPolynomial (Fin 1) ℚ := ![1, 1]
  let S : Fin F.length → MvPolynomial (Fin 1) ℚ := ![1 - X 0, -X 0]
  have hG₀ : NS.IsProof F G₀ 1 := by
    simp [NS.IsProof, F, G₀, Fin.sum_univ_two]
  have hS : S ∈ IPS.syzygySubmodule F := by
    simp only [IPS.mem_syzygySubmodule_iff]
    change ∑ i : Fin 2, F.get i * S i = 0
    rw [Fin.sum_univ_two]
    simp [F, S]
    ring
  have hadd : NS.IsProof F (G₀ + S) 1 :=
    (IPS.ns_isProof_iff_sub_mem_syzygySubmodule hG₀).2
      (by simpa only [add_sub_cancel_left] using hS)
  exact ⟨hG₀, hS, hadd, IPS.syzygySubmodule_fg F, IPS.zeroCertificateIdeal_fg F⟩

/-- Concrete nonlinear zero-certificate `y₀ * (y₁ - (1 - x₀))` lies in `zeroCertificateIdeal` and
therefore in `placeholderIdeal ⊓ axiomRelationIdeal`. -/
example :
    let F : List (MvPolynomial (Fin 1) ℚ) := [X 0, 1 - X 0]
    let Z : MvPolynomial (Fin 1 ⊕ Fin F.length) ℚ :=
      X (Sum.inr 0) * (X (Sum.inr 1) - (1 - X (Sum.inl 0)))
    Z ∈ IPS.zeroCertificateIdeal F ∧
      Z ∈ IPS.placeholderIdeal (Fin 1) ℚ F.length ⊓ IPS.axiomRelationIdeal F := by
  let F : List (MvPolynomial (Fin 1) ℚ) := [X 0, 1 - X 0]
  let Z : MvPolynomial (Fin 1 ⊕ Fin F.length) ℚ :=
    X (Sum.inr 0) * (X (Sum.inr 1) - (1 - X (Sum.inl 0)))
  have hZ : Z ∈ IPS.zeroCertificateIdeal F := by
    rw [IPS.mem_zeroCertificateIdeal_iff]
    constructor
    · simp [Z, IPS.substZero]
    · simp [Z, F, IPS.substAxioms]
  exact ⟨hZ, (IPS.zeroCertificateIdeal_eq_inf F) ▸ hZ⟩

/-- Weakening via `RefutableInLinearSize.append_right`: adjoining `boolAxioms` preserves the
`IPS_LIN` refutation size budget on `[X 0, 1 - X 0]` over `ℚ`. -/
example :
    let F : List (MvPolynomial (Fin 1) ℚ) := [X 0, 1 - X 0]
    IPS.RefutableInLinearSize (F ++ Algebraic.boolAxioms (Fin 1) ℚ) 9 := by
  let F : List (MvPolynomial (Fin 1) ℚ) := [X 0, 1 - X 0]
  let G₀ : Fin F.length → MvPolynomial (Fin 1) ℚ := ![1, 1]
  have hG₀ : NS.IsProof F G₀ 1 := by
    simp [NS.IsProof, F, G₀, Fin.sum_univ_two]
  have hcw : ComputedWithin (IPS.linearLift G₀) 9 := by
    have h1 : ∀ i : Fin F.length, ComputedWithin (G₀ i) 1 := fun i => by
      fin_cases i <;> simpa [G₀] using computedWithin_C (σ := Fin 1) (1 : ℚ)
    exact IPS.computedWithin_linearLift h1
  have href : IPS.RefutableInLinearSize F 9 :=
    (IPS.refutableInLinearSize_iff_exists_syzygy hG₀ 9).2
      ⟨0, Submodule.zero_mem _, by simpa only [add_zero] using hcw⟩
  exact href.append_right

/-! ### 2. Geometric `IPS`: positive witness and separation from general `IPS` -/

/-- `P(y₀, y₁) = 1 - y₀ - y₁` is a geometric `IPS` refutation of `[X 0, 1 - X 0]` over `ℚ`. -/
example :
    IPS.IsGeometricRefutationPoly ([X 0, 1 - X 0] : List (MvPolynomial (Fin 1) ℚ))
      (1 - X 0 - X 1) := by
  constructor
  · simp
  · simp

private theorem eval_aeval_zero_X (P : MvPolynomial (Fin 2) ℚ) (t : ℚ) :
    (MvPolynomial.aeval ![0, Polynomial.X] P).eval t = MvPolynomial.eval ![0, t] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => simp only [map_add, Polynomial.eval_add, ih₁, ih₂]
  | mul_X p₁ i ih => fin_cases i <;> simp [ih]

/-- Separation of geometric `IPS` from `IPS_LIN` [GrochowPitassi2018]: `[x y - 1, x² y]` over `ℚ`
admits a Hilbert-like `IPS` refutation `(-1 - x y) y₀ + y y₁` (hence has no common zero), yet
admits **no** geometric `IPS` refutation polynomial over `ℚ`. -/
example :
    let F : List (MvPolynomial (Fin 2) ℚ) := [X 0 * X 1 - 1, X 0 ^ 2 * X 1]
    (∃ G : Fin F.length → MvPolynomial (Fin 2) ℚ, NS.IsProof F G 1) ∧
      ∀ P : MvPolynomial (Fin F.length) ℚ, ¬ IPS.IsGeometricRefutationPoly F P := by
  let F : List (MvPolynomial (Fin 2) ℚ) := [X 0 * X 1 - 1, X 0 ^ 2 * X 1]
  refine ⟨⟨![-1 - X 0 * X 1, X 1], ?_⟩, fun P hP => ?_⟩
  · simp only [NS.IsProof]
    change ∑ i : Fin 2, F.get i * (![-1 - X 0 * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ) i = 1
    rw [Fin.sum_univ_two]
    simp [F]
    ring
  · let q : Polynomial ℚ := MvPolynomial.aeval ![0, Polynomial.X] P
    have hq_root : ∀ t : ℚ, t ≠ 0 → q.eval t = 0 := by
      intro t ht
      rw [eval_aeval_zero_X P t]
      have hmem : P ∈ IPS.geometricSyzygyIdeal F := IPS.mem_geometricSyzygyIdeal_iff.2 hP.2
      have him := IPS.eval_eq_zero_of_mem_geometricSyzygyIdeal hmem ![t, t⁻¹]
      have hvec :
          (fun i : Fin F.length => MvPolynomial.eval ![t, t⁻¹] (F.get i)) = ![0, t] := by
        funext i
        fin_cases i
        · simp only [F, List.get_eq_getElem, List.getElem_cons_zero, map_sub, map_mul, eval_X,
            map_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          exact sub_eq_zero.2 (mul_inv_cancel₀ ht)
        · simp only [F, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero,
            map_mul, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          rw [sq, mul_assoc, mul_inv_cancel₀ ht, mul_one]
          rfl
      rwa [hvec] at him
    have hq_zero : q = 0 := by
      by_contra hne
      let S : Finset ℚ := (Finset.range (q.roots.card + 1)).image (fun k : ℕ => ((k + 1 : ℕ) : ℚ))
      have hS_sub : S ⊆ q.roots.toFinset := by
        intro t ht
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 ht
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
        exact hq_root _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero k))
      have hS_card : S.card = q.roots.card + 1 := by
        rw [Finset.card_image_of_injective _ (fun a b h => by
              exact Nat.succ.inj (Nat.cast_injective h)),
          Finset.card_range]
      have hle : q.roots.card + 1 ≤ q.roots.card := by
        calc q.roots.card + 1 = S.card := hS_card.symm
          _ ≤ q.roots.toFinset.card := Finset.card_le_card hS_sub
          _ ≤ q.roots.card := Multiset.toFinset_card_le q.roots
      omega
    have h0 : MvPolynomial.eval (0 : Fin F.length → ℚ) P = 0 := by
      have h0eq : (0 : Fin F.length → ℚ) = ![0, 0] := by
        funext i
        fin_cases i <;> rfl
      rw [h0eq, ← eval_aeval_zero_X P 0]
      change q.eval 0 = 0
      rw [hq_zero, Polynomial.eval_zero]
    exact one_ne_zero (hP.1.symm.trans h0)

/-! ### 3. Duplicate-literal boundary witness for `toBoolPoly_dvd_indicatorPoly_iff` -/

/-- A clause with a repeated literal `[(0, true), (0, true)]` yields `(1 - X 0)^2`, which does not
divide `indicatorPoly (fun _ => false) = 1 - X 0` in `MvPolynomial (Fin 1) ℚ` (confirming that
`c.Nodup` is not redundant without `boolAxioms`). -/
example :
    ¬ (Clause.toBoolPoly ℚ ([((0 : Fin 1), true), ((0 : Fin 1), true)] : Clause (Fin 1)) ∣
        (indicatorPoly (fun _ : Fin 1 => false) : MvPolynomial (Fin 1) ℚ)) := by
  rintro ⟨q, hq⟩
  have h1 : (indicatorPoly (fun _ : Fin 1 => false) : MvPolynomial (Fin 1) ℚ) = 1 - X 0 := by
    simp [indicatorPoly]
  have h2 : Clause.toBoolPoly ℚ ([((0 : Fin 1), true), ((0 : Fin 1), true)] : Clause (Fin 1)) =
      (1 - X 0) ^ 2 := by
    simp [Clause.toBoolPoly_cons, Literal.truthPoly, sq]
  rw [h1, h2] at hq
  have hne : (1 - X 0 : MvPolynomial (Fin 1) ℚ) ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (0 : Fin 1 → ℚ)) h0
    simp at this
  have hq' : (1 - X 0 : MvPolynomial (Fin 1) ℚ) * 1 = (1 - X 0) * ((1 - X 0) * q) := by
    simpa only [mul_one, sq, mul_assoc] using hq
  have hunit := mul_left_cancel₀ hne hq'
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (1 : ℚ))) hunit
  simp at hev

/-! ### 4. Greedy Boolean-cube refutation over `ℤ` (without Boolean axioms) and `VNP` family -/

/-- Over the non-field ring `ℤ`, `IPS.greedyCertificatePoly` refutes `[[(0, true)], [(0, false)]]`
without adjoining `boolAxioms`. -/
example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    IPS.IsLinearInAxioms (IPS.greedyCertificatePoly (R := ℤ) φ) ∧
      IPS.substAxioms (φ.toBoolPolys ℤ) (IPS.greedyCertificatePoly (R := ℤ) φ) = 1 := by
  let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
  have hnd : ∀ c ∈ φ, c.Nodup := by
    intro c hc
    simp only [φ, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp
  have hunsat : ¬ φ.Satisfiable := by
    rintro ⟨σ, hσ⟩
    cases h : σ 0 <;> simp [φ, CNF.eval, Clause.eval, Literal.eval, h] at hσ
  exact ⟨IPS.isLinearInAxioms_greedyCertificatePoly φ,
    IPS.substAxioms_greedyCertificatePoly_eq_one hnd hunsat⟩

/-- Non-vacuity witness for `CNF.greedyCertificateFamily_mem_VNP` on a family of unsatisfiable
duplicate-free CNFs on `n + 1` variables. -/
example :
    CNF.greedyCertificateFamily ℚ
        (fun n => ([[(⟨0, Nat.zero_lt_succ n⟩, true)], [(⟨0, Nat.zero_lt_succ n⟩, false)]] :
          CNF (Fin (n + 1)))) ∈
      VNP ℚ := by
  refine CNF.greedyCertificateFamily_mem_VNP ℚ _ ?_ ?_ ?_
  · refine ⟨2, Filter.eventually_atTop.2 ⟨2, fun n hn => ?_⟩⟩
    dsimp only
    calc n + 1 ≤ 2 * n := by omega
      _ ≤ n * n := Nat.mul_le_mul_right n hn
      _ = n ^ 2 := (sq n).symm
  · refine ⟨2, Filter.eventually_atTop.2 ⟨2, fun n hn => ?_⟩⟩
    dsimp only [List.length_cons, List.length_nil]
    calc 2 ≤ 2 * 2 := by decide
      _ ≤ n * n := Nat.mul_le_mul hn hn
      _ = n ^ 2 := (sq n).symm
  · intro n c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp

end CslibFrontierTests.IPSSyzygy
