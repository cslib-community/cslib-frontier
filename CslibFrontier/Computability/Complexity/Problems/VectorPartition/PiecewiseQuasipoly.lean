/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Piecewise Quasipolynomials on `ℤ^d` and Closure under Ray Summation

This module formalizes piecewise quasipolynomials on `ℤ^d` (`AffineIneq`, `QuasiPiece`,
`PiecewiseQuasipoly`), proves Faulhaber's power-sum formula via binomial telescoping, and proves
closure of piecewise quasipolynomials under scaling, linear substitution, and nonnegative ray
summation `b ↦ ∑_{k ≥ 0} Q.eval (b - k • v)`.
-/

public section

namespace Cslib.Complexity.VectorPartition

open Finset MvPolynomial

/-! ### Power-sum polynomials (Faulhaber via binomial telescoping) -/

/-- For every `e : ℕ`, there exists a rational polynomial `F : Polynomial ℚ` such that
`∑ k ∈ Finset.range n, (k : ℚ) ^ e = F.eval (n : ℚ)` for all `n : ℕ`. -/
theorem exists_powerSumPoly (e : ℕ) :
    ∃ F : Polynomial ℚ, ∀ n : ℕ, ∑ k ∈ Finset.range n, (k : ℚ) ^ e = F.eval (n : ℚ) := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    choose G hG using fun j (hj : j < e) => ih j hj
    let c : ℚ := (e + 1 : ℚ)
    have hc : c ≠ 0 := by positivity
    let F : Polynomial ℚ :=
      c⁻¹ • (Polynomial.X ^ (e + 1) -
        ∑ j ∈ (Finset.range e).attach, ((Nat.choose (e +
          1) j.val : ℚ) • G j.val (Finset.mem_range.mp j.property)))
    refine ⟨F, fun n => ?_⟩
    -- Binomial telescoping: `n^(e+1) = ∑_{k < n} ((k+1)^(e+1) - k^(e+1)) = ∑_{j ≤ e} C(e+1, j) ∑_{k
    -- < n} k^j`.
    have htele : (n : ℚ) ^ (e + 1) =
        ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℚ) ^ (e + 1) - (k : ℚ) ^ (e + 1)) := by
      have h := Finset.sum_range_sub (fun k : ℕ => (k : ℚ) ^ (e + 1)) n
      simpa using h.symm
    have hbinom : ∀ k : ℕ, (((k + 1 : ℕ) : ℚ) ^ (e + 1) - (k : ℚ) ^ (e + 1)) =
        ∑ j ∈ Finset.range (e + 1), (Nat.choose (e + 1) j : ℚ) * (k : ℚ) ^ j := by
      intro k
      have hadd : (((k + 1 : ℕ) : ℚ)) ^ (e + 1) = ((k : ℚ) + 1) ^ (e + 1) := by push_cast; rfl
      rw [hadd, add_pow, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hsum : (n : ℚ) ^ (e + 1) =
        c * (∑ k ∈ Finset.range n, (k : ℚ) ^ e) +
        ∑ j ∈ (Finset.range e).attach,
          (Nat.choose (e +
            1) j.val : ℚ) * (G j.val (Finset.mem_range.mp j.property)).eval (n : ℚ) := by
      rw [htele]
      simp_rw [hbinom]
      rw [Finset.sum_comm, Finset.sum_range_succ, add_comm]
      congr 1
      · rw [← Finset.mul_sum, Nat.choose_succ_self_right]
        simp only [c, Nat.cast_add, Nat.cast_one]
      · rw [← Finset.sum_attach (Finset.range e)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, hG j.val (Finset.mem_range.mp j.property) n]
    have hFeval : F.eval (n : ℚ) =
        c⁻¹ * ((n : ℚ) ^ (e + 1) -
          ∑ j ∈ (Finset.range e).attach,
            (Nat.choose (e +
              1) j.val : ℚ) * (G j.val (Finset.mem_range.mp j.property)).eval (n : ℚ)) := by
      change (Polynomial.evalRingHom (n : ℚ)) F = _
      simp only [F, Algebra.smul_def, Polynomial.algebraMap_eq, map_mul, map_sub, map_pow,
        map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
    rw [hFeval, hsum]
    field_simp [hc]
    ring

/-! ### Piecewise quasipolynomial definitions -/

/-- An affine linear inequality `∑ i, coeffs i * b i + const ≥ 0` on `ℤ^d`. -/
structure AffineIneq (d : ℕ) where
  /-- Linear coefficient vector of the affine form. -/
  coeffs : Fin d → ℤ
  /-- Constant offset of the affine form. -/
  const : ℤ

/-- Evaluation of the affine form `∑ i, coeffs i * b i + const`. -/
@[expose] def AffineIneq.eval {d : ℕ} (ineq : AffineIneq d) (b : Fin d → ℤ) : ℤ :=
  (∑ i : Fin d, ineq.coeffs i * b i) + ineq.const

/-- Satisfaction predicate `0 ≤ ineq.eval b`. -/
@[expose] def AffineIneq.holds {d : ℕ} (ineq : AffineIneq d) (b : Fin d → ℤ) : Prop :=
  0 ≤ ineq.eval b

instance instDecidableAffineIneqHolds {d : ℕ} (ineq : AffineIneq d) (b : Fin d → ℤ) :
    Decidable (ineq.holds b) :=
  inferInstanceAs (Decidable (0 ≤ ineq.eval b))

/-- A single quasipolynomial piece on `ℤ^d`:
a finite conjunction of affine inequalities, a congruence condition `b i % M = res i` for a
positive modulus `M`, and a rational multivariate polynomial `poly`. -/
structure QuasiPiece (d : ℕ) where
  /-- Defining affine linear inequalities of the piece's chamber. -/
  ineqs : List (AffineIneq d)
  /-- Positive period modulus for coordinate congruences. -/
  modulus : ℕ
  modulus_pos : 0 < modulus
  /-- Prescribed residue class for each coordinate modulo `modulus`. -/
  res : Fin d → ℕ
  /-- Rational multivariate polynomial evaluated on inputs matching this piece. -/
  poly : MvPolynomial (Fin d) ℚ

/-- Whether `b : Fin d → ℤ` matches all affine inequalities and congruences of `pc`. -/
@[expose] def QuasiPiece.matches {d : ℕ} (pc : QuasiPiece d) (b : Fin d → ℤ) : Prop :=
  (∀ ineq ∈ pc.ineqs, ineq.holds b) ∧
    ∀ i : Fin d, b i % (pc.modulus : ℤ) = (pc.res i : ℤ)

instance instDecidableQuasiPieceMatches {d : ℕ} (pc : QuasiPiece d) (b : Fin d → ℤ) :
    Decidable (pc.matches b) :=
  inferInstanceAs (Decidable ((∀ ineq ∈ pc.ineqs, ineq.holds b) ∧
    ∀ i : Fin d, b i % (pc.modulus : ℤ) = (pc.res i : ℤ)))

/-- Rational value contributed by `pc` at `b`: `pc.poly(b)` if `pc.matches b`, else `0`. -/
@[expose] noncomputable def QuasiPiece.eval {d : ℕ} (pc : QuasiPiece d) (b : Fin d → ℤ) : ℚ :=
  if pc.matches b then MvPolynomial.eval (fun i => (b i : ℚ)) pc.poly else 0

/-- A piecewise quasipolynomial on `ℤ^d` is a finite list of `QuasiPiece d`s evaluated by
summing all matching piece contributions. -/
abbrev PiecewiseQuasipoly (d : ℕ) : Type := List (QuasiPiece d)

/-- Evaluate a `PiecewiseQuasipoly d` at `b : Fin d → ℤ` by summing over all pieces. -/
@[expose] noncomputable def PiecewiseQuasipoly.eval {d : ℕ} (Q : PiecewiseQuasipoly d)
    (b : Fin d → ℤ) : ℚ :=
  (Q.map fun pc => pc.eval b).sum

/-- Explicit sum formula for `AffineIneq.eval`. -/
theorem AffineIneq.eval_eq {d : ℕ} (ineq : AffineIneq d) (b : Fin d → ℤ) :
    ineq.eval b = (∑ i : Fin d, ineq.coeffs i * b i) + ineq.const := rfl

/-- Satisfaction of an affine inequality expressed as `0 ≤ ineq.eval b`. -/
theorem AffineIneq.holds_iff {d : ℕ} (ineq : AffineIneq d) (b : Fin d → ℤ) :
    ineq.holds b ↔ 0 ≤ ineq.eval b := Iff.rfl

/-- Characterization of `QuasiPiece.matches`. -/
theorem QuasiPiece.matches_iff {d : ℕ} (pc : QuasiPiece d) (b : Fin d → ℤ) :
    pc.matches b ↔
      (∀ ineq ∈ pc.ineqs, ineq.holds b) ∧
        ∀ i : Fin d, b i % (pc.modulus : ℤ) = (pc.res i : ℤ) := Iff.rfl

/-- Piecewise evaluation formula for `QuasiPiece.eval`. -/
theorem QuasiPiece.eval_eq {d : ℕ} (pc : QuasiPiece d) (b : Fin d → ℤ) :
    pc.eval b = if pc.matches b then MvPolynomial.eval (fun i => (b i : ℚ)) pc.poly else 0 := rfl

/-- Evaluation of a `PiecewiseQuasipoly` expressed as a list sum. -/
theorem PiecewiseQuasipoly.eval_eq_sum {d : ℕ} (Q : PiecewiseQuasipoly d) (b : Fin d → ℤ) :
    PiecewiseQuasipoly.eval Q b = (Q.map fun pc => pc.eval b).sum := rfl

theorem PiecewiseQuasipoly.eval_nil {d : ℕ} (b : Fin d → ℤ) :
    PiecewiseQuasipoly.eval ([] : PiecewiseQuasipoly d) b = 0 := rfl

theorem PiecewiseQuasipoly.eval_cons {d : ℕ} (pc : QuasiPiece d) (Q : PiecewiseQuasipoly d)
    (b : Fin d → ℤ) :
    PiecewiseQuasipoly.eval (pc :: Q) b = pc.eval b + PiecewiseQuasipoly.eval Q b := rfl

theorem PiecewiseQuasipoly.eval_append {d : ℕ} (Q₁ Q₂ : PiecewiseQuasipoly d) (b : Fin d → ℤ) :
    PiecewiseQuasipoly.eval (Q₁ ++ Q₂) b =
      PiecewiseQuasipoly.eval Q₁ b + PiecewiseQuasipoly.eval Q₂ b := by
  simp [PiecewiseQuasipoly.eval]

theorem PiecewiseQuasipoly.eval_flatMap {α : Type*} {d : ℕ} (l : List α)
    (f : α → PiecewiseQuasipoly d) (b : Fin d → ℤ) :
    PiecewiseQuasipoly.eval (l.flatMap f) b =
      (l.map fun a => PiecewiseQuasipoly.eval (f a) b).sum := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    rw [List.flatMap_cons, PiecewiseQuasipoly.eval_append, ih, List.map_cons, List.sum_cons]

/-- Scale a `PiecewiseQuasipoly d` by a rational constant `c`. -/
@[expose] noncomputable def PiecewiseQuasipoly.scale {d : ℕ} (c : ℚ)
    (Q : PiecewiseQuasipoly d) : PiecewiseQuasipoly d :=
  Q.map fun pc => { pc with poly := c • pc.poly }

theorem PiecewiseQuasipoly.eval_scale {d : ℕ} (c : ℚ) (Q : PiecewiseQuasipoly d)
    (b : Fin d → ℤ) :
    PiecewiseQuasipoly.eval (Q.scale c) b = c * PiecewiseQuasipoly.eval Q b := by
  induction Q with
  | nil => simp [PiecewiseQuasipoly.scale, PiecewiseQuasipoly.eval]
  | cons pc tl ih =>
    rw [PiecewiseQuasipoly.scale, List.map_cons, PiecewiseQuasipoly.eval_cons,
      PiecewiseQuasipoly.eval_cons, mul_add, ← ih]
    congr 1
    simp only [QuasiPiece.eval]
    split_ifs with h1 h2 h2
    · simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C]
    · exact absurd h1 h2
    · exact absurd h2 h1
    · simp

private theorem mvPoly_eval_aeval {d e : ℕ} (g : Fin e → ℚ) (f : Fin d → MvPolynomial (Fin e) ℚ)
    (p : MvPolynomial (Fin d) ℚ) :
    MvPolynomial.eval g (MvPolynomial.aeval f p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval g (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X p i ih => simp [map_mul, ih]

private theorem int_modEq_sum {ι : Type*} (s : Finset ι) (f g : ι → ℤ) (m : ℤ)
    (h : ∀ x ∈ s, f x ≡ g x [ZMOD m]) :
    ∑ x ∈ s, f x ≡ ∑ x ∈ s, g x [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

/-- Precompose a `PiecewiseQuasipoly d` with an integer linear map `A : Fin d → Fin e → ℤ`. -/
noncomputable def PiecewiseQuasipoly.compLinear {d e : ℕ} (A : Fin d → Fin e → ℤ)
    (Q : PiecewiseQuasipoly d) : PiecewiseQuasipoly e :=
  Q.flatMap fun pc =>
    let M := pc.modulus
    -- Enumerate all residue vectors `ρ : Fin e → Fin M` satisfying `A ρ ≡ pc.res (mod M)`.
    (Fintype.elems (α := Fin e → Fin M)).toList.filterMap fun ρ =>
      if ∀ i : Fin d, (∑ j : Fin e, A i j * (ρ j : ℤ)) % (M : ℤ) = (pc.res i : ℤ) then
        some
          { ineqs := pc.ineqs.map fun ineq =>
              { coeffs := fun j => ∑ i : Fin d, ineq.coeffs i * A i j
                const := ineq.const }
            modulus := M
            modulus_pos := pc.modulus_pos
            res := fun j => (ρ j).val
            poly := MvPolynomial.aeval
              (fun i : Fin d => ∑ j : Fin e, ((A i j : ℚ) • MvPolynomial.X j)) pc.poly }
      else none

theorem PiecewiseQuasipoly.eval_compLinear {d e : ℕ} (A : Fin d → Fin e → ℤ)
    (Q : PiecewiseQuasipoly d) (b : Fin e → ℤ) :
    PiecewiseQuasipoly.eval (Q.compLinear A) b =
      PiecewiseQuasipoly.eval Q (fun i => ∑ j : Fin e, A i j * b j) := by
  induction Q with
  | nil => rfl
  | cons pc tl ih =>
    have hstep : PiecewiseQuasipoly.compLinear A (pc :: tl) =
        ((Fintype.elems (α := Fin e → Fin pc.modulus)).toList.filterMap fun ρ =>
          if ∀ i : Fin d,
              (∑ j : Fin e, A i j * (ρ j : ℤ)) % (pc.modulus : ℤ) = (pc.res i : ℤ) then
            some
              { ineqs := pc.ineqs.map fun ineq =>
                  { coeffs := fun j => ∑ i : Fin d, ineq.coeffs i * A i j
                    const := ineq.const }
                modulus := pc.modulus
                modulus_pos := pc.modulus_pos
                res := fun j => (ρ j).val
                poly := MvPolynomial.aeval
                  (fun i : Fin d => ∑ j : Fin e, ((A i j : ℚ) • MvPolynomial.X j)) pc.poly }
          else none) ++ PiecewiseQuasipoly.compLinear A tl := rfl
    rw [hstep, PiecewiseQuasipoly.eval_append, PiecewiseQuasipoly.eval_cons, ih]
    congr 1
    set M := pc.modulus
    have hMpos : (0 : ℤ) < M := Nat.cast_pos.mpr pc.modulus_pos
    let ρ₀ : Fin e → Fin M := fun j =>
      ⟨(b j % (M : ℤ)).toNat, by
        have hlt := Int.emod_lt_of_pos (b j) hMpos
        have hnn := Int.emod_nonneg (b j) (ne_of_gt hMpos)
        omega⟩
    have hρ₀_eq : ∀ j : Fin e, ((ρ₀ j).val : ℤ) = b j % (M : ℤ) := fun j => by
      have hnn := Int.emod_nonneg (b j) (ne_of_gt hMpos)
      exact Int.toNat_of_nonneg hnn
    have hmod_A : ∀ i : Fin d,
        (∑ j : Fin e, A i j * (ρ₀ j : ℤ)) % (M : ℤ) =
        (∑ j : Fin e, A i j * b j) % (M : ℤ) := by
      intro i
      have hcongr : ∀ j : Fin e, A i j * (ρ₀ j : ℤ) ≡ A i j * b j [ZMOD (M : ℤ)] := fun j =>
        Int.ModEq.mul_left (A i j) (by rw [Int.ModEq, hρ₀_eq j, Int.emod_emod])
      exact int_modEq_sum Finset.univ _ _ (M : ℤ) fun j _ => hcongr j
    -- Only the unique residue vector `ρ₀` can match `b`!
    have hfilt : ∀ l : List (Fin e → Fin M), l.Nodup →
        PiecewiseQuasipoly.eval (l.filterMap fun ρ =>
          if ∀ i : Fin d, (∑ j : Fin e, A i j * (ρ j : ℤ)) % (M : ℤ) = (pc.res i : ℤ) then
            some
              { ineqs := pc.ineqs.map fun ineq =>
                  { coeffs := fun j => ∑ i : Fin d, ineq.coeffs i * A i j
                    const := ineq.const }
                modulus := M
                modulus_pos := pc.modulus_pos
                res := fun j => (ρ j).val
                poly := MvPolynomial.aeval
                  (fun i : Fin d => ∑ j : Fin e, ((A i j : ℚ) • MvPolynomial.X j)) pc.poly }
          else none) b =
        if ρ₀ ∈ l then pc.eval (fun i => ∑ j : Fin e, A i j * b j) else 0 := by
      intro l hnd
      induction l with
      | nil => simp [PiecewiseQuasipoly.eval]
      | cons ρ rest ih_l =>
        rw [List.nodup_cons] at hnd
        rw [List.filterMap_cons]
        have hnot_eq : ∀ ρ', ρ' ≠ ρ₀ →
            ¬(∀ j : Fin e, b j % (M : ℤ) = ((ρ' j).val : ℤ)) := by
          intro ρ' hne hall
          apply hne; funext j; apply Fin.ext
          have := hall j; rw [← hρ₀_eq j] at this; omega
        by_cases hρ : ρ = ρ₀
        · subst hρ
          have hnot_rest : ρ₀ ∉ rest := hnd.1
          simp only [List.mem_cons, true_or, ↓reduceIte]
          by_cases hres : ∀ i : Fin d, (∑ j : Fin e, A i j * (ρ₀ j : ℤ)) % (M : ℤ) = (pc.res i : ℤ)
          · simp only [hres, implies_true, ↓reduceIte, PiecewiseQuasipoly.eval_cons, ih_l hnd.2,
              hnot_rest, add_zero]
            -- Evaluate this single matching piece.
            have hineq_iff : (∀ q ∈ pc.ineqs.map (fun ineq =>
                ({ coeffs := fun j => ∑ i : Fin d, ineq.coeffs i * A i j
                   const := ineq.const } : AffineIneq e)), q.holds b) ↔
                ∀ ineq ∈ pc.ineqs, ineq.holds (fun i => ∑ j : Fin e, A i j * b j) := by
              simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
                AffineIneq.holds, AffineIneq.eval]
              refine forall₂_congr fun ineq _ => ?_
              have hswap : ∑ j : Fin e, (∑ i : Fin d, ineq.coeffs i * A i j) * b j =
                  ∑ i : Fin d, ineq.coeffs i * ∑ j : Fin e, A i j * b j := by
                simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
                exact Finset.sum_comm
              rw [hswap]
            have hres' : ∀ i : Fin d, (∑ j : Fin e, A i j * b j) % (M : ℤ) = (pc.res i : ℤ) :=
              fun i => (hmod_A i).symm.trans (hres i)
            let q₀ : QuasiPiece e :=
              { ineqs := pc.ineqs.map fun ineq =>
                  { coeffs := fun j => ∑ i : Fin d, ineq.coeffs i * A i j
                    const := ineq.const }
                modulus := M
                modulus_pos := pc.modulus_pos
                res := fun j => (ρ₀ j).val
                poly := MvPolynomial.aeval
                  (fun i : Fin d => ∑ j : Fin e, ((A i j : ℚ) • MvPolynomial.X j)) pc.poly }
            have hmatch : q₀.matches b ↔
                pc.matches (fun i => ∑ j : Fin e, A i j * b j) := by
              simp only [q₀, QuasiPiece.matches, hineq_iff]
              exact ⟨fun ⟨h1, _⟩ => ⟨h1, hres'⟩, fun ⟨h1, _⟩ => ⟨h1, fun j => (hρ₀_eq j).symm⟩⟩
            change q₀.eval b = _
            simp only [QuasiPiece.eval, hmatch]
            split_ifs
            · dsimp only [q₀]
              rw [mvPoly_eval_aeval]
              refine congrArg (fun g => MvPolynomial.eval g pc.poly) (funext fun i => ?_)
              simp only [map_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
                MvPolynomial.eval_C, MvPolynomial.eval_X]
              push_cast; rfl
            · rfl
          · simp only [hres, ↓reduceIte, ih_l hnd.2, hnot_rest]
            have hnot_m : ¬pc.matches (fun i => ∑ j : Fin e, A i j * b j) := fun hm =>
              hres fun i => (hmod_A i).trans (hm.2 i)
            simp [QuasiPiece.eval, hnot_m]
        · have hmem_iff : ρ₀ ∈ ρ :: rest ↔ ρ₀ ∈ rest := by simp [Ne.symm hρ]
          simp only [hmem_iff]
          by_cases hres : ∀ i : Fin d,
              (∑ j : Fin e, A i j * (ρ j : ℤ)) % (M : ℤ) = (pc.res i : ℤ)
          · simp only [hres, implies_true, ↓reduceIte, PiecewiseQuasipoly.eval_cons, ih_l hnd.2]
            let q₁ : QuasiPiece e :=
              { ineqs := pc.ineqs.map fun ineq =>
                  { coeffs := fun j => ∑ i : Fin d, ineq.coeffs i * A i j
                    const := ineq.const }
                modulus := M
                modulus_pos := pc.modulus_pos
                res := fun j => (ρ j).val
                poly := MvPolynomial.aeval
                  (fun i : Fin d => ∑ j : Fin e, ((A i j : ℚ) • MvPolynomial.X j)) pc.poly }
            have hzero : q₁.eval b = 0 := by
              have hnm : ¬ q₁.matches b := fun hm => hnot_eq ρ hρ hm.2
              simp only [QuasiPiece.eval, hnm, ↓reduceIte]
            change q₁.eval b + _ = _
            rw [hzero, zero_add]
          · simp only [hres, ↓reduceIte, ih_l hnd.2]
    rw [hfilt _ (Finset.nodup_toList _)]
    simp only [Finset.mem_toList, Fintype.complete, ↓reduceIte]

/-! ### Single-piece nonnegative ray summation `b ↦ ∑_{k ≥ 0} pc.eval (b - k • v)` -/

/-- Exact affine-polynomial substitution for `b ↦ b - (M * q + s) • v`. -/
private noncomputable def substPolyVar {d : ℕ} (P : MvPolynomial (Fin d) ℚ)
    (v : Fin d → ℕ) (M s : ℕ) : Polynomial (MvPolynomial (Fin d) ℚ) :=
  MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
    (fun i : Fin d => Polynomial.C (MvPolynomial.X i - MvPolynomial.C ((s * v i : ℕ) : ℚ)) -
      Polynomial.C (MvPolynomial.C ((M * v i : ℕ) : ℚ)) * Polynomial.X)
    P

private theorem eval_substPolyVar {d : ℕ} (P : MvPolynomial (Fin d) ℚ)
    (v : Fin d → ℕ) (M s : ℕ) (b : Fin d → ℤ) (q : ℕ) :
    ((substPolyVar P v M s).map (MvPolynomial.eval (fun i => (b i : ℚ)))).eval (q : ℚ) =
      MvPolynomial.eval (fun i => ((b i - ((M * q + s : ℕ) : ℤ) * (v i : ℤ) : ℤ) : ℚ)) P := by
  unfold substPolyVar
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [Polynomial.map_C]
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [MvPolynomial.eval₂_add, map_add, Polynomial.map_add, Polynomial.eval_add, ih₁, ih₂]
  | mul_X p i ih =>
    simp only [MvPolynomial.eval₂_mul, map_mul, MvPolynomial.eval₂_X, Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X,
      MvPolynomial.eval_sub, MvPolynomial.eval_C, ih]
    congr 1
    push_cast
    ring

/-- Given `F : Polynomial (MvPolynomial (Fin d) ℚ)`, build `S : MvPolynomial (Fin (d + 2)) ℚ`
evaluating `∑_{q ∈ Icc L U} F(b)(q)` whenever `0 ≤ L ≤ U` (`L, U : ℕ`), where variables `0..d-1`
are `b`, variable `d` is `L`, and variable `d + 1` is `U`. -/
private noncomputable def intervalSumPoly {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℚ)) :
    MvPolynomial (Fin (d + 2)) ℚ :=
  let liftB : MvPolynomial (Fin d) ℚ →ₐ[ℚ] MvPolynomial (Fin (d + 2)) ℚ :=
    MvPolynomial.rename (fun i : Fin d => ⟨i.val, by omega⟩)
  let XL : MvPolynomial (Fin (d + 2)) ℚ := MvPolynomial.X ⟨d, by omega⟩
  let XU : MvPolynomial (Fin (d + 2)) ℚ := MvPolynomial.X ⟨d + 1, by omega⟩
  ∑ e ∈ F.support,
    liftB (F.coeff e) *
      (Polynomial.aeval (XU + 1) (exists_powerSumPoly e).choose -
        Polynomial.aeval XL (exists_powerSumPoly e).choose)

private theorem eval_intervalSumPoly {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℚ))
    (b : Fin d → ℤ) {L U : ℕ} (hLU : L ≤ U) :
    MvPolynomial.eval (fun j : Fin (d + 2) =>
        if h : j.val < d then (b ⟨j.val, h⟩ : ℚ)
        else if j.val = d then (L : ℚ) else (U : ℚ))
      (intervalSumPoly F) =
      ∑ q ∈ Finset.Icc L U, ((F.map (MvPolynomial.eval (fun i => (b i : ℚ)))).eval (q : ℚ)) := by
  let env : Fin (d + 2) → ℚ := fun j =>
    if h : j.val < d then (b ⟨j.val, h⟩ : ℚ) else if j.val = d then (L : ℚ) else (U : ℚ)
  have hlift : ∀ p : MvPolynomial (Fin d) ℚ,
      MvPolynomial.eval env (MvPolynomial.rename (fun i : Fin d => (⟨i.val, by omega⟩ : Fin (d +
        2))) p) =
      MvPolynomial.eval (fun i => (b i : ℚ)) p := by
    intro p
    rw [MvPolynomial.eval_rename]
    refine congrArg (fun g => MvPolynomial.eval g p) (funext fun i => by simp [env, i.isLt])
  have hXL : MvPolynomial.eval env (MvPolynomial.X ⟨d, by omega⟩) = (L : ℚ) := by
    simp [env]
  have hXU : MvPolynomial.eval env (MvPolynomial.X ⟨d + 1, by omega⟩) = (U : ℚ) := by
    simp [env]
  have hpow : ∀ e : ℕ,
      ∑ q ∈ Finset.Icc L U, (q : ℚ) ^ e =
        (exists_powerSumPoly e).choose.eval ((U : ℚ) + 1) -
        (exists_powerSumPoly e).choose.eval (L : ℚ) := by
    intro e
    have hspec := (exists_powerSumPoly e).choose_spec
    have hsplit : Finset.range (U + 1) = Finset.range L ∪ Finset.Icc L U := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range L) (Finset.Icc L U) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    have h1 := hspec (U + 1)
    have h2 := hspec L
    rw [hsplit, Finset.sum_union hdisj, h2] at h1
    push_cast at h1
    linarith
  simp only [intervalSumPoly, map_sum, map_mul, map_sub]
  have hterm : ∀ e ∈ F.support,
      MvPolynomial.eval env (MvPolynomial.rename (fun i : Fin d => ⟨i.val, by omega⟩) (F.coeff e)) *
        (MvPolynomial.eval env (Polynomial.aeval (MvPolynomial.X ⟨d + 1, by omega⟩ + 1)
          (exists_powerSumPoly e).choose) -
         MvPolynomial.eval env (Polynomial.aeval (MvPolynomial.X ⟨d, by omega⟩)
          (exists_powerSumPoly e).choose)) =
      MvPolynomial.eval (fun i => (b i : ℚ)) (F.coeff e) *
        ∑ q ∈ Finset.Icc L U, (q : ℚ) ^ e := by
    intro e _
    rw [hlift, hpow e]
    congr 1
    have haeval : ∀ (P : Polynomial ℚ) (x : MvPolynomial (Fin (d + 2)) ℚ),
        MvPolynomial.eval env (Polynomial.aeval x P) = P.eval (MvPolynomial.eval env x) := by
      intro P x
      rw [← MvPolynomial.aeval_eq_eval, ← Polynomial.aeval_algHom_apply]
      rfl
    rw [haeval, haeval, map_add, map_one, hXU, hXL]
  rw [Finset.sum_congr rfl hterm]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Polynomial.eval_eq_sum_range' (n := F.natDegree + 1)
    (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
  -- Rewrite RHS as sum over `F.support`.
  have hsupp : ∑ e ∈ F.support, MvPolynomial.eval (fun i => (b i : ℚ)) (F.coeff e) * (q : ℚ) ^ e =
      ∑ e ∈ Finset.range (F.natDegree + 1),
        (F.map (MvPolynomial.eval (fun i => (b i : ℚ)))).coeff e * (q : ℚ) ^ e := by
    rw [← Finset.sum_subset (fun e he => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp e he)))]
    · refine Finset.sum_congr rfl fun e _ => by rw [Polynomial.coeff_map]
    · intro e _ he
      rw [Polynomial.coeff_map, Polynomial.notMem_support_iff.mp he, map_zero, zero_mul]
  exact hsupp

/-- Rational affine function `(coeffs · b + const) / denom` (`denom > 0`), guaranteed exact on
any residue class modulo `denom`. -/
private structure RatAffine (d : ℕ) where
  coeffs : Fin d → ℤ
  const : ℤ
  denom : ℕ
  denom_pos : 0 < denom

private noncomputable def RatAffine.toPoly {d : ℕ} (L : RatAffine d) : MvPolynomial (Fin d) ℚ :=
  ((L.denom : ℚ)⁻¹) • ((∑ i : Fin d, (L.coeffs i : ℚ) • MvPolynomial.X i) +
    MvPolynomial.C (L.const : ℚ))

private theorem RatAffine.eval_toPoly {d : ℕ} (L : RatAffine d) (b : Fin d → ℤ) :
    MvPolynomial.eval (fun i => (b i : ℚ)) L.toPoly =
      (((∑ i : Fin d, L.coeffs i * b i) + L.const : ℤ) : ℚ) / (L.denom : ℚ) := by
  simp only [RatAffine.toPoly, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, map_add,
    map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C, div_eq_inv_mul]
  congr 1; push_cast; rfl

/-- Compare two `RatAffine d` functions via cross-multiplied integer inequality:
`L₁(b) ≤ L₂(b) ↔ 0 ≤ L₁.denom * (L₂.num b) - L₂.denom * (L₁.num b)`. -/
private def RatAffine.leIneq {d : ℕ} (L₁ L₂ : RatAffine d) : AffineIneq d where
  coeffs := fun i => (L₁.denom : ℤ) * L₂.coeffs i - (L₂.denom : ℤ) * L₁.coeffs i
  const := (L₁.denom : ℤ) * L₂.const - (L₂.denom : ℤ) * L₁.const

private def RatAffine.ltIneq {d : ℕ} (L₁ L₂ : RatAffine d) : AffineIneq d where
  coeffs := fun i => (L₁.denom : ℤ) * L₂.coeffs i - (L₂.denom : ℤ) * L₁.coeffs i
  const := (L₁.denom : ℤ) * L₂.const - (L₂.denom : ℤ) * L₁.const - 1

private theorem RatAffine.leIneq_holds_iff {d : ℕ} (L₁ L₂ : RatAffine d) (b : Fin d → ℤ)
    {v₁ v₂ : ℤ} (h1 : (L₁.denom : ℤ) * v₁ = (∑ i : Fin d, L₁.coeffs i * b i) + L₁.const)
    (h2 : (L₂.denom : ℤ) * v₂ = (∑ i : Fin d, L₂.coeffs i * b i) + L₂.const) :
    (L₁.leIneq L₂).holds b ↔ v₁ ≤ v₂ := by
  have hd1 : (0 : ℤ) < L₁.denom := Nat.cast_pos.mpr L₁.denom_pos
  have hd2 : (0 : ℤ) < L₂.denom := Nat.cast_pos.mpr L₂.denom_pos
  have hev : (L₁.leIneq L₂).eval b = (L₁.denom : ℤ) * (L₂.denom : ℤ) * (v₂ - v₁) := by
    simp only [RatAffine.leIneq, AffineIneq.eval, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
    have h1' : (L₂.denom : ℤ) * ((∑ i : Fin d, L₁.coeffs i * b i) + L₁.const) =
        (L₂.denom : ℤ) * ((L₁.denom : ℤ) * v₁) := congrArg _ h1.symm
    have h2' : (L₁.denom : ℤ) * ((∑ i : Fin d, L₂.coeffs i * b i) + L₂.const) =
        (L₁.denom : ℤ) * ((L₂.denom : ℤ) * v₂) := congrArg _ h2.symm
    linarith
  rw [AffineIneq.holds, hev]
  have hprod : (0 : ℤ) < (L₁.denom : ℤ) * (L₂.denom : ℤ) := mul_pos hd1 hd2
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

private theorem RatAffine.ltIneq_holds_iff {d : ℕ} (L₁ L₂ : RatAffine d) (b : Fin d → ℤ)
    {v₁ v₂ : ℤ} (h1 : (L₁.denom : ℤ) * v₁ = (∑ i : Fin d, L₁.coeffs i * b i) + L₁.const)
    (h2 : (L₂.denom : ℤ) * v₂ = (∑ i : Fin d, L₂.coeffs i * b i) + L₂.const) :
    (L₁.ltIneq L₂).holds b ↔ v₁ < v₂ := by
  have hd1 : (0 : ℤ) < L₁.denom := Nat.cast_pos.mpr L₁.denom_pos
  have hd2 : (0 : ℤ) < L₂.denom := Nat.cast_pos.mpr L₂.denom_pos
  have hev : (L₁.ltIneq L₂).eval b = (L₁.denom : ℤ) * (L₂.denom : ℤ) * (v₂ - v₁) - 1 := by
    simp only [RatAffine.ltIneq, AffineIneq.eval, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
    have h1' : (L₂.denom : ℤ) * ((∑ i : Fin d, L₁.coeffs i * b i) + L₁.const) =
        (L₂.denom : ℤ) * ((L₁.denom : ℤ) * v₁) := congrArg _ h1.symm
    have h2' : (L₁.denom : ℤ) * ((∑ i : Fin d, L₂.coeffs i * b i) + L₂.const) =
        (L₁.denom : ℤ) * ((L₂.denom : ℤ) * v₂) := congrArg _ h2.symm
    linarith
  rw [AffineIneq.holds, hev]
  have hprod : (0 : ℤ) < (L₁.denom : ℤ) * (L₂.denom : ℤ) := mul_pos hd1 hd2
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- For a single piece `pc` whose matches are supported on `b i₀ ≥ 0` (so `k` is finitely bounded
for `v i₀ > 0`), the nonnegative ray sum `b ↦ ∑_{k = 0}^{B(b)} pc.eval (b - k • v)` is itself
represented by a `PiecewiseQuasipoly d`! -/
theorem QuasiPiece.exists_raySum {d : ℕ} (pc : QuasiPiece d) (v : Fin d → ℕ)
    {i₀ : Fin d} (hv₀ : 0 < v i₀)
    (hsupp : ∀ b : Fin d → ℤ, pc.matches b → 0 ≤ b i₀) :
    ∃ Q : PiecewiseQuasipoly d, ∀ b : Fin d → ℤ,
      PiecewiseQuasipoly.eval Q b =
        if 0 ≤ b i₀ then
          ∑ k ∈ Finset.range ((b i₀).toNat + 1),
            pc.eval (fun i => b i - (k : ℤ) * (v i : ℤ))
        else 0 := by
  -- Add the explicit support inequality `b i₀ ≥ 0` to `pc.ineqs` (no-op on `pc.matches`).
  let baseIneq : AffineIneq d := { coeffs := fun i => if i = i₀ then 1 else 0, const := 0 }
  let ineqs : List (AffineIneq d) := baseIneq :: pc.ineqs
  have hineqs_iff : ∀ y : Fin d → ℤ,
      ((∀ q ∈ ineqs, q.holds y) ∧ ∀ i, y i % (pc.modulus : ℤ) = (pc.res i : ℤ)) ↔
      pc.matches y := fun y => by
    simp only [ineqs, List.mem_cons, forall_eq_or_imp, QuasiPiece.matches, baseIneq,
      AffineIneq.holds, AffineIneq.eval, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, add_zero]
    exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨hsupp y ⟨h1, h2⟩, h1⟩, h2⟩⟩
  let M := pc.modulus
  have hMpos : 0 < M := pc.modulus_pos
  -- Common refined modulus `L` divisible by `M` and every nonzero `|M * (a · v)|`.
  let slope (q : AffineIneq d) : ℤ := (M : ℤ) * ∑ i : Fin d, q.coeffs i * (v i : ℤ)
  let L : ℕ := M * (ineqs.map fun q => if slope q = 0 then 1 else (slope q).natAbs).prod
  have hLpos : 0 < L := by
    refine Nat.mul_pos hMpos ?_
    have hprod_pos : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → 0 < l.prod := by
      intro l
      induction l with
      | nil => intro _; exact Nat.zero_lt_one
      | cons a tl ih =>
        intro h
        rw [List.prod_cons]
        exact Nat.mul_pos (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))
    refine hprod_pos _ fun x hx => ?_
    simp only [List.mem_map] at hx
    rcases hx with ⟨q, _, rfl⟩
    split_ifs with hz
    · exact Nat.zero_lt_one
    · exact Int.natAbs_pos.mpr hz
  have hM_dvd_L : M ∣ L := dvd_mul_right M _
  have hslope_dvd_L : ∀ q ∈ ineqs, slope q ≠ 0 → (slope q).natAbs ∣ L := by
    intro q hq hne
    refine dvd_mul_of_dvd_right ?_ M
    have hmem : (slope q).natAbs ∈ ineqs.map fun q => if slope q =
      0 then 1 else (slope q).natAbs := by
      refine List.mem_map.mpr ⟨q, hq, by simp [hne]⟩
    exact List.dvd_prod hmem
  -- For each residue `s : Fin M` and each residue class `ρ : Fin d → Fin L`, construct the
  -- chamber pieces for `k = M * q + s`.
  let buildChamber (s : Fin M) (ρ : Fin d → Fin L) : PiecewiseQuasipoly d :=
    if ∀ i : Fin d, ((ρ i : ℤ) - (s.val : ℤ) * (v i : ℤ)) % (M : ℤ) = (pc.res i : ℤ) then
      -- Static inequalities (slope = 0)
      let staticIneqs : List (AffineIneq d) :=
        ineqs.filterMap fun q =>
          if slope q = 0 then
            some { coeffs := q.coeffs, const :=
              q.const - (s.val : ℤ) * ∑ i : Fin d, q.coeffs i * (v i : ℤ) }
          else none
      -- Lower-bound affine functions for `q` (starting with `0`, plus every `slope q < 0`):
      -- `q ≥ ⌈(-q.eval(b) + s*(a·v)) / (-slope q)⌉`
      -- On `b ≡ ρ (mod L)`, let `num(b) = (-q.eval(b) + s*(a·v)) + ((-slope q) - 1)` so
      -- `⌈x / β⌉ = ⌊(x + β - 1) / β⌋ = ((x + β - 1) - ((x(ρ) + β - 1) % β)) / β`.
      let zeroLB : RatAffine d := { coeffs := fun _ => 0, const := 0, denom := 1, denom_pos :=
        Nat.zero_lt_one }
      let extraLBs : List (RatAffine d) :=
        ineqs.filterMap fun q =>
          if hlt : slope q < 0 then
            let β : ℕ := (-slope q).natAbs
            have hβ : 0 < β := Int.natAbs_pos.mpr (by omega)
            let c0 : ℤ := -q.const + (s.val : ℤ) * (∑ i : Fin d, q.coeffs i * (v i : ℤ)) +
              ((β : ℤ) - 1)
            let rem : ℤ := ((∑ i : Fin d, (-q.coeffs i) * (ρ i : ℤ)) + c0) % (β : ℤ)
            some { coeffs := fun i => -q.coeffs i, const := c0 - rem, denom := β, denom_pos := hβ }
          else none
      let LBs : List (RatAffine d) := zeroLB :: extraLBs
      -- Upper-bound affine functions for `q` (every `slope q > 0`; nonempty via `baseIneq`!):
      -- `q ≤ ⌊(q.eval(b) - s*(a·v)) / slope q⌋ = ((q.eval(b) - s*(a·v)) - rem) / α`.
      let UBs : List (RatAffine d) :=
        ineqs.filterMap fun q =>
          if hgt : 0 < slope q then
            let α : ℕ := (slope q).natAbs
            have hα : 0 < α := Int.natAbs_pos.mpr (by omega)
            let c0 : ℤ := q.const - (s.val : ℤ) * (∑ i : Fin d, q.coeffs i * (v i : ℤ))
            let rem : ℤ := ((∑ i : Fin d, q.coeffs i * (ρ i : ℤ)) + c0) % (α : ℤ)
            some { coeffs := q.coeffs, const := c0 - rem, denom := α, denom_pos := hα }
          else none
      let F := substPolyVar pc.poly v M s.val
      let S := intervalSumPoly F
      -- Enumerate chambers `(iL, iU)` where `LBs[iL]` is the unique first-maximizer of `LBs`,
      -- `UBs[iU]` is the unique first-minimizer of `UBs`, and `LBs[iL] ≤ UBs[iU]`.
      (List.range LBs.length).flatMap fun iL =>
        (List.range UBs.length).flatMap fun iU =>
          let LB := LBs.getD iL zeroLB
          let UB := UBs.getD iU zeroLB
          let lbCh := (List.range LBs.length).filterMap fun j =>
            if j < iL then some ((LBs.getD j zeroLB).ltIneq LB)
            else if iL < j then some ((LBs.getD j zeroLB).leIneq LB)
            else none
          let ubCh := (List.range UBs.length).filterMap fun j =>
            if j < iU then some (UB.ltIneq (UBs.getD j zeroLB))
            else if iU < j then some (UB.leIneq (UBs.getD j zeroLB))
            else none
          let polyCh : MvPolynomial (Fin d) ℚ :=
            MvPolynomial.aeval (fun k : Fin (d + 2) =>
              if h : k.val < d then MvPolynomial.X ⟨k.val, h⟩
              else if k.val = d then LB.toPoly
              else UB.toPoly) S
          [{ ineqs := staticIneqs ++ (LB.leIneq UB :: (lbCh ++ ubCh))
             modulus := L
             modulus_pos := hLpos
             res := fun i => (ρ i).val
             poly := polyCh }]
    else []
  let Q : PiecewiseQuasipoly d :=
    (Fintype.elems (α := Fin M)).toList.flatMap fun s =>
      (Fintype.elems (α := Fin d → Fin L)).toList.flatMap fun ρ =>
        buildChamber s ρ
  refine ⟨Q, fun b => ?_⟩
  -- Identify the unique residue class `ρ₀` of `b mod L`.
  have hLposZ : (0 : ℤ) < L := Nat.cast_pos.mpr hLpos
  let ρ₀ : Fin d → Fin L := fun i =>
    ⟨(b i % (L : ℤ)).toNat, by
      have := Int.emod_lt_of_pos (b i) hLposZ
      have := Int.emod_nonneg (b i) (ne_of_gt hLposZ); omega⟩
  have hρ₀ : ∀ i : Fin d, ((ρ₀ i).val : ℤ) = b i % (L : ℤ) := fun i =>
    Int.toNat_of_nonneg (Int.emod_nonneg (b i) (ne_of_gt hLposZ))
  -- For any `s : Fin M`, `buildChamber s ρ` evaluates to `0` if `ρ ≠ ρ₀`, and for `ρ = ρ₀`
  -- evaluates to the exact sum of `pc.eval (b - (M q + s) v)` over matching `q : ℕ`.
  have hbuild_ne : ∀ (s : Fin M) (ρ : Fin d → Fin L), ρ ≠ ρ₀ →
      PiecewiseQuasipoly.eval (buildChamber s ρ) b = 0 := by
    intro s ρ hne
    have hnot : ¬(∀ i : Fin d, b i % (L : ℤ) = ((ρ i).val : ℤ)) := fun hall =>
      hne (funext fun i => Fin.ext (by have := hall i; rw [← hρ₀ i] at this; omega))
    simp only [buildChamber]
    split_ifs
    · rw [PiecewiseQuasipoly.eval_flatMap]
      refine List.sum_eq_zero fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨iL, _, rfl⟩
      rw [PiecewiseQuasipoly.eval_flatMap]
      refine List.sum_eq_zero fun y hy => ?_
      rcases List.mem_map.mp hy with ⟨iU, _, rfl⟩
      simp [PiecewiseQuasipoly.eval, QuasiPiece.eval, QuasiPiece.matches, hnot]
    · rfl
  -- Prove that for `s : Fin M`, `buildChamber s ρ₀` evaluates to the sum over `q` with `M*q + s ≤
  -- B`.
  have hbuild_eq : ∀ s : Fin M,
      PiecewiseQuasipoly.eval (buildChamber s ρ₀) b =
        if 0 ≤ b i₀ then
          ∑ k ∈ (Finset.range ((b i₀).toNat + 1)).filter (fun k => k % M = s.val),
            pc.eval (fun i => b i - (k : ℤ) * (v i : ℤ))
        else 0 := by
    intro s
    have hmod_M : ∀ i : Fin d,
        ((ρ₀ i : ℤ) - (s.val : ℤ) * (v i : ℤ)) % (M : ℤ) =
        (b i - (s.val : ℤ) * (v i : ℤ)) % (M : ℤ) := by
      intro i
      have hMdvd : (M : ℤ) ∣ (L : ℤ) := Int.ofNat_dvd.mpr hM_dvd_L
      have hcongr : (ρ₀ i : ℤ) ≡ b i [ZMOD (M : ℤ)] := by
        rw [Int.ModEq, hρ₀ i, Int.emod_emod_of_dvd _ hMdvd]
      exact hcongr.sub_right _
    have hmod_k : ∀ (q : ℕ) (i : Fin d),
        (b i - ((M * q + s.val : ℕ) : ℤ) * (v i : ℤ)) % (M : ℤ) =
        ((ρ₀ i : ℤ) - (s.val : ℤ) * (v i : ℤ)) % (M : ℤ) := by
      intro q i
      rw [hmod_M i]
      have hrewrite : b i - ((M * q + s.val : ℕ) : ℤ) * (v i : ℤ) =
          (b i - (s.val : ℤ) * (v i : ℤ)) + (M : ℤ) * (-(q : ℤ) * (v i : ℤ)) := by
        push_cast; ring
      rw [hrewrite, Int.add_mul_emod_self_left]
    by_cases hcong : ∀ i : Fin d,
        ((ρ₀ i : ℤ) - (s.val : ℤ) * (v i : ℤ)) % (M : ℤ) = (pc.res i : ℤ)
    · -- Congruences hold for every `k = M * q + s`.
      -- Identify the exact integer lower/upper bounds for `q` on `b ≡ ρ₀ (mod L)`.
      let zeroLB : RatAffine d := { coeffs := fun _ => 0, const := 0, denom := 1, denom_pos :=
        Nat.zero_lt_one }
      let extraLBs : List (RatAffine d) :=
        ineqs.filterMap fun q =>
          if hlt : slope q < 0 then
            let β : ℕ := (-slope q).natAbs
            have hβ : 0 < β := Int.natAbs_pos.mpr (by omega)
            let c0 : ℤ := -q.const + (s.val : ℤ) * (∑ i : Fin d, q.coeffs i * (v i : ℤ)) +
              ((β : ℤ) - 1)
            let rem : ℤ := ((∑ i : Fin d, (-q.coeffs i) * (ρ₀ i : ℤ)) + c0) % (β : ℤ)
            some { coeffs := fun i => -q.coeffs i, const := c0 - rem, denom := β, denom_pos := hβ }
          else none
      let LBs : List (RatAffine d) := zeroLB :: extraLBs
      let UBs : List (RatAffine d) :=
        ineqs.filterMap fun q =>
          if hgt : 0 < slope q then
            let α : ℕ := (slope q).natAbs
            have hα : 0 < α := Int.natAbs_pos.mpr (by omega)
            let c0 : ℤ := q.const - (s.val : ℤ) * (∑ i : Fin d, q.coeffs i * (v i : ℤ))
            let rem : ℤ := ((∑ i : Fin d, q.coeffs i * (ρ₀ i : ℤ)) + c0) % (α : ℤ)
            some { coeffs := q.coeffs, const := c0 - rem, denom := α, denom_pos := hα }
          else none
      -- `UBs` is nonempty because `baseIneq` has `slope baseIneq = M * v i₀ > 0`.
      have hUB_ne : 0 < UBs.length := by
        have hsb : 0 < slope baseIneq := by
          simp only [slope, baseIneq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          exact mul_pos (Nat.cast_pos.mpr hMpos) (Nat.cast_pos.mpr hv₀)
        have hmem : baseIneq ∈ ineqs := List.mem_cons_self
        have hne : UBs ≠ [] := by
          intro hemp
          have : ∃ x, x ∈ UBs := by
            let α : ℕ := (slope baseIneq).natAbs
            have hα : 0 < α := Int.natAbs_pos.mpr (by omega)
            let c0 : ℤ := baseIneq.const -
              (s.val : ℤ) * (∑ i : Fin d, baseIneq.coeffs i * (v i : ℤ))
            let rem : ℤ := ((∑ i : Fin d, baseIneq.coeffs i * (ρ₀ i : ℤ)) + c0) % (α : ℤ)
            let x₀ : RatAffine d :=
              { coeffs := baseIneq.coeffs, const := c0 - rem, denom := α, denom_pos := hα }
            refine ⟨x₀, ?_⟩
            simp only [UBs, List.mem_filterMap]
            exact ⟨baseIneq, hmem, by simp only [hsb, ↓reduceDIte, x₀, α, c0, rem]⟩
          rcases this with ⟨x, hx⟩; rw [hemp] at hx; simp at hx
        exact List.length_pos_iff.mpr hne
      -- Every `ra ∈ LBs` and every `ra ∈ UBs` has exact integer value `valInt ra` at `b`!
      have hdiv_exact : ∀ (ra : RatAffine d),
          (ra ∈ LBs ∨ ra ∈ UBs) →
          ∃ val : ℤ, (ra.denom : ℤ) * val = (∑ i : Fin d, ra.coeffs i * b i) + ra.const := by
        intro ra hmem
        have hmod_dvd : ∀ (β : ℕ), β ∣ L → ∀ (cs : Fin d → ℤ) (c0 : ℤ),
            ∃ val : ℤ, (β : ℤ) * val =
              (∑ i : Fin d, cs i * b i) + (c0 - (((∑ i : Fin d, cs i * (ρ₀ i : ℤ)) +
                c0) % (β : ℤ))) := by
          intro β hβd cs c0
          have hβZ : (β : ℤ) ∣ (L : ℤ) := Int.ofNat_dvd.mpr hβd
          have hcongr : (∑ i : Fin d, cs i * b i) + c0 ≡
              (∑ i : Fin d, cs i * (ρ₀ i : ℤ)) + c0 [ZMOD (β : ℤ)] := by
            refine Int.ModEq.add_right c0 (int_modEq_sum Finset.univ _ _ (β : ℤ) fun i _ => ?_)
            refine Int.ModEq.mul_left (cs i) ?_
            rw [Int.ModEq, hρ₀ i, Int.emod_emod_of_dvd _ hβZ]
          have hdvd : (β : ℤ) ∣ ((∑ i : Fin d, cs i * b i) + c0) -
              (((∑ i : Fin d, cs i * (ρ₀ i : ℤ)) + c0) % (β : ℤ)) := by
            rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hcongr, Int.emod_emod, sub_self,
              Int.zero_emod]
          rcases hdvd with ⟨val, hval⟩
          exact ⟨val, by linarith⟩
        rcases hmem with hL | hU
        · rcases List.mem_cons.mp hL with rfl | hEx
          · exact ⟨0, by simp [zeroLB]⟩
          · simp only [extraLBs, List.mem_filterMap] at hEx
            rcases hEx with ⟨q, hq, hsome⟩
            split_ifs at hsome with hlt
            simp only [Option.some.injEq] at hsome
            subst hsome
            have hne : slope q ≠ 0 := ne_of_lt hlt
            have hdvd : (-slope q).natAbs ∣ L := by
              rw [Int.natAbs_neg]; exact hslope_dvd_L q hq hne
            exact hmod_dvd _ hdvd _ _
        · simp only [UBs, List.mem_filterMap] at hU
          rcases hU with ⟨q, hq, hsome⟩
          split_ifs at hsome with hgt
          simp only [Option.some.injEq] at hsome
          subst hsome
          exact hmod_dvd _ (hslope_dvd_L q hq (ne_of_gt hgt)) _ _
      -- Define exact integer values of `LBs` and `UBs` at `b`.
      let valLB (j : ℕ) : ℤ :=
        if hj : j < LBs.length then
          (hdiv_exact (LBs.getD j zeroLB) (Or.inl (by
            rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj))).choose
        else 0
      have hvalLB : ∀ j (hj : j < LBs.length),
          ((LBs.getD j zeroLB).denom : ℤ) * valLB j =
            (∑ i : Fin d, (LBs.getD j zeroLB).coeffs i * b i) + (LBs.getD j zeroLB).const := by
        intro j hj; simp only [valLB, hj, ↓reduceDIte]
        exact (hdiv_exact (LBs.getD j zeroLB)
          (Or.inl (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj))).choose_spec
      let valUB (j : ℕ) : ℤ :=
        if hj : j < UBs.length then
          (hdiv_exact (UBs.getD j zeroLB) (Or.inr (by
            rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj))).choose
        else 0
      have hvalUB : ∀ j (hj : j < UBs.length),
          ((UBs.getD j zeroLB).denom : ℤ) * valUB j =
            (∑ i : Fin d, (UBs.getD j zeroLB).coeffs i * b i) + (UBs.getD j zeroLB).const := by
        intro j hj; simp only [valUB, hj, ↓reduceDIte]
        exact (hdiv_exact (UBs.getD j zeroLB)
          (Or.inr (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj))).choose_spec
      -- Show `∀ q : ℕ, (∀ ineq ∈ ineqs, ineq.holds (b - (M*q+s)*v)) ↔ (static holds ∧ ∀ j, valLB j
      -- ≤ q ∧ ∀ j, q ≤ valUB j)`.
      let staticIneqs : List (AffineIneq d) :=
        ineqs.filterMap fun q =>
          if slope q = 0 then
            some { coeffs := q.coeffs, const :=
              q.const - (s.val : ℤ) * ∑ i : Fin d, q.coeffs i * (v i : ℤ) }
          else none
      have hq_iff : ∀ q : ℕ,
          (∀ ineq ∈ ineqs, ineq.holds (fun i => b i - ((M * q + s.val : ℕ) : ℤ) * (v i : ℤ))) ↔
          (∀ st ∈ staticIneqs, st.holds b) ∧
          (∀ j < LBs.length, valLB j ≤ (q : ℤ)) ∧
          (∀ j < UBs.length, (q : ℤ) ≤ valUB j) := by
        intro q
        have hstep_eval : ∀ ineq : AffineIneq d,
            ineq.eval (fun i => b i - ((M * q + s.val : ℕ) : ℤ) * (v i : ℤ)) =
              (∑ i : Fin d, ineq.coeffs i * b i) +
                (ineq.const - (s.val : ℤ) * ∑ i : Fin d, ineq.coeffs i * (v i : ℤ)) -
                (q : ℤ) * slope ineq := by
          intro ineq
          simp only [AffineIneq.eval, slope, mul_sub, Finset.sum_sub_distrib]
          push_cast
          have : ∑ i : Fin d, ineq.coeffs i * (((M : ℤ) * (q : ℤ) + (s.val : ℤ)) * (v i : ℤ)) =
              (s.val : ℤ) * (∑ i : Fin d, ineq.coeffs i * (v i : ℤ)) +
              (q : ℤ) * ((M : ℤ) * ∑ i : Fin d, ineq.coeffs i * (v i : ℤ)) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          linarith
        -- Helper: exact floor/ceiling equivalence on `valLB` and `valUB`.
        have hLB0 : valLB 0 = 0 := by
          have h := hvalLB 0 (by simp [LBs])
          simp [LBs, zeroLB] at h; omega
        have hLB_eq : ∀ ineq ∈ ineqs, ∀ hlt : slope ineq < 0,
            ∀ j (hj : j < LBs.length),
              LBs.getD j zeroLB =
                { coeffs := fun i => -ineq.coeffs i
                  const := (-ineq.const + (s.val : ℤ) * (∑ i : Fin d, ineq.coeffs i * (v i : ℤ)) +
                    (((-slope ineq).natAbs : ℤ) - 1)) -
                    (((∑ i : Fin d, (-ineq.coeffs i) * (ρ₀ i : ℤ)) +
                      (-ineq.const + (s.val : ℤ) * (∑ i : Fin d, ineq.coeffs i * (v i : ℤ)) +
                        (((-slope ineq).natAbs : ℤ) - 1))) % ((-slope ineq).natAbs : ℤ))
                  denom := (-slope ineq).natAbs
                  denom_pos := Int.natAbs_pos.mpr (by omega) } →
              (valLB j ≤ (q : ℤ) ↔
                0 ≤ ineq.eval (fun i => b i - ((M * q + s.val : ℕ) : ℤ) * (v i : ℤ))) := by
          intro ineq hmem hlt j hj hget
          have hve := hvalLB j hj
          rw [hget] at hve
          set β : ℕ := (-slope ineq).natAbs
          have hβ_eq : (β : ℤ) = -slope ineq := Int.natAbs_of_nonneg (by omega)
          have hβpos : (0 : ℤ) < β := by omega
          set c0 : ℤ := -ineq.const + (s.val : ℤ) * (∑ i : Fin d, ineq.coeffs i * (v i : ℤ)) +
            ((β : ℤ) - 1)
          set rem : ℤ := ((∑ i : Fin d, (-ineq.coeffs i) * (ρ₀ i : ℤ)) + c0) % (β : ℤ)
          have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ (ne_of_gt hβpos)
          have hrem_lt : rem < (β : ℤ) := Int.emod_lt_of_pos _ hβpos
          have hsum_neg : ∑ i : Fin d, (-ineq.coeffs i) * b i =
            -∑ i : Fin d, ineq.coeffs i * b i := by
            simp [Finset.sum_neg_distrib]
          rw [hstep_eval ineq]
          simp only [neg_mul] at hve
          have hve' : (β : ℤ) * valLB j =
              -((∑ i : Fin d, ineq.coeffs i * b i) +
                (ineq.const - (s.val : ℤ) * ∑ i : Fin d, ineq.coeffs i * (v i : ℤ))) +
              ((β : ℤ) - 1) - rem := by
            have := hsum_neg; simp only [neg_mul] at this; linarith
          constructor
          · intro hle
            have : (β : ℤ) * valLB j ≤ (β : ℤ) * (q : ℤ) := mul_le_mul_of_nonneg_left hle hβpos.le
            nlinarith
          · intro hge
            have : (β : ℤ) * valLB j < (β : ℤ) * ((q : ℤ) + 1) := by nlinarith
            have : valLB j < (q : ℤ) + 1 := by nlinarith
            omega
        have hUB_eq : ∀ ineq ∈ ineqs, ∀ hgt : 0 < slope ineq,
            ∀ j (hj : j < UBs.length),
              UBs.getD j zeroLB =
                { coeffs := ineq.coeffs
                  const := (ineq.const - (s.val : ℤ) * (∑ i : Fin d, ineq.coeffs i * (v i : ℤ))) -
                    (((∑ i : Fin d, ineq.coeffs i * (ρ₀ i : ℤ)) +
                      (ineq.const - (s.val : ℤ) * (∑ i : Fin d, ineq.coeffs i * (v i : ℤ)))) %
                      ((slope ineq).natAbs : ℤ))
                  denom := (slope ineq).natAbs
                  denom_pos := Int.natAbs_pos.mpr (by omega) } →
              ((q : ℤ) ≤ valUB j ↔
                0 ≤ ineq.eval (fun i => b i - ((M * q + s.val : ℕ) : ℤ) * (v i : ℤ))) := by
          intro ineq hmem hgt j hj hget
          have hve := hvalUB j hj
          rw [hget] at hve
          set α : ℕ := (slope ineq).natAbs
          have hα_eq : (α : ℤ) = slope ineq := Int.natAbs_of_nonneg (by omega)
          have hαpos : (0 : ℤ) < α := by omega
          set c0 : ℤ := ineq.const - (s.val : ℤ) * (∑ i : Fin d, ineq.coeffs i * (v i : ℤ))
          set rem : ℤ := ((∑ i : Fin d, ineq.coeffs i * (ρ₀ i : ℤ)) + c0) % (α : ℤ)
          have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ (ne_of_gt hαpos)
          have hrem_lt : rem < (α : ℤ) := Int.emod_lt_of_pos _ hαpos
          rw [hstep_eval ineq]
          constructor
          · intro hle
            have : (α : ℤ) * (q : ℤ) ≤ (α : ℤ) * valUB j := mul_le_mul_of_nonneg_left hle hαpos.le
            nlinarith
          · intro hge
            have : (α : ℤ) * (q : ℤ) < (α : ℤ) * (valUB j + 1) := by nlinarith
            have : (q : ℤ) < valUB j + 1 := by nlinarith
            omega
        constructor
        · intro hall
          refine ⟨?_, ?_, ?_⟩
          · intro st hst
            simp only [staticIneqs, List.mem_filterMap] at hst
            rcases hst with ⟨ineq, hineq, hsome⟩
            split_ifs at hsome with h0
            simp only [Option.some.injEq] at hsome; subst hsome
            have h1 := hall ineq hineq
            rw [AffineIneq.holds, hstep_eval ineq, h0, mul_zero, sub_zero] at h1
            exact h1
          · intro j hj
            cases j with
            | zero => rw [hLB0]; exact Int.natCast_nonneg q
            | succ j' =>
              have hj' : j' < extraLBs.length := by simpa [LBs] using hj
              have hmem : extraLBs[j'] ∈ extraLBs := List.getElem_mem hj'
              simp only [extraLBs, List.mem_filterMap] at hmem
              rcases hmem with ⟨ineq, hineq, hsome⟩
              split_ifs at hsome with hlt
              simp only [Option.some.injEq] at hsome
              have hget : LBs.getD (j' + 1) zeroLB = extraLBs[j'] := by
                rw [List.getD_eq_getElem _ _ hj]; rfl
              exact (hLB_eq ineq hineq hlt (j' +
                1) hj (hget.trans hsome.symm)).mpr (hall ineq hineq)
          · intro j hj
            have hmem : UBs[j] ∈ UBs := List.getElem_mem hj
            simp only [UBs, List.mem_filterMap] at hmem
            rcases hmem with ⟨ineq, hineq, hsome⟩
            split_ifs at hsome with hgt
            simp only [Option.some.injEq] at hsome
            have hget : UBs.getD j zeroLB = UBs[j] := List.getD_eq_getElem _ _ hj
            exact (hUB_eq ineq hineq hgt j hj (hget.trans hsome.symm)).mpr (hall ineq hineq)
        · rintro ⟨hstat, hlb, hub⟩ ineq hineq
          rcases lt_trichotomy (slope ineq) 0 with hlt | h0 | hgt
          · let ra : RatAffine d :=
              { coeffs := fun i => -ineq.coeffs i
                const := (-ineq.const + (s.val : ℤ) * (∑ i : Fin d, ineq.coeffs i * (v i : ℤ)) +
                  (((-slope ineq).natAbs : ℤ) - 1)) -
                  (((∑ i : Fin d, (-ineq.coeffs i) * (ρ₀ i : ℤ)) +
                    (-ineq.const + (s.val : ℤ) * (∑ i : Fin d, ineq.coeffs i * (v i : ℤ)) +
                      (((-slope ineq).natAbs : ℤ) - 1))) % ((-slope ineq).natAbs : ℤ))
                denom := (-slope ineq).natAbs
                denom_pos := Int.natAbs_pos.mpr (by omega) }
            have hmem : ra ∈ LBs := by
              refine List.mem_cons_of_mem _ ?_
              simp only [extraLBs, List.mem_filterMap]
              exact ⟨ineq, hineq, by simp [hlt, ra]⟩
            obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
            exact (hLB_eq ineq hineq hlt j hj
              ((List.getD_eq_getElem _ _ hj).trans hget)).mp (hlb j hj)
          · let st : AffineIneq d :=
              { coeffs := ineq.coeffs
                const := ineq.const - (s.val : ℤ) * ∑ i : Fin d, ineq.coeffs i * (v i : ℤ) }
            have hmem : st ∈ staticIneqs := by
              simp only [staticIneqs, List.mem_filterMap]
              exact ⟨ineq, hineq, by simp [h0, st]⟩
            have h1 := hstat _ hmem
            rw [AffineIneq.holds, hstep_eval ineq, h0, mul_zero, sub_zero]
            exact h1
          · let ra : RatAffine d :=
              { coeffs := ineq.coeffs
                const := (ineq.const - (s.val : ℤ) * (∑ i : Fin d, ineq.coeffs i * (v i : ℤ))) -
                  (((∑ i : Fin d, ineq.coeffs i * (ρ₀ i : ℤ)) +
                    (ineq.const - (s.val : ℤ) * (∑ i : Fin d, ineq.coeffs i * (v i : ℤ)))) %
                    ((slope ineq).natAbs : ℤ))
                denom := (slope ineq).natAbs
                denom_pos := Int.natAbs_pos.mpr (by omega) }
            have hmem : ra ∈ UBs := by
              simp only [UBs, List.mem_filterMap]
              exact ⟨ineq, hineq, by simp [hgt, ra]⟩
            obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
            exact (hUB_eq ineq hineq hgt j hj
              ((List.getD_eq_getElem _ _ hj).trans hget)).mp (hub j hj)
      -- Now evaluate `buildChamber s ρ₀`: at most ONE chamber `(iL, iU)` matches `b`, namely
      -- the unique first-maximizer of `valLB` and first-minimizer of `valUB` (when `static` holds
      -- and `Lmax ≤ Umin`), and in that chamber it evaluates to the exact `Icc Lmax Umin` sum!
      have hLBs_pos : 0 < LBs.length := by simp [LBs]
      -- Find the unique first maximizer `iL₀` of `valLB` on `0 .. LBs.length - 1`.
      have hex_max : ∃ iL₀ < LBs.length,
          (∀ j < iL₀, valLB j < valLB iL₀) ∧ (∀ j < LBs.length, valLB j ≤ valLB iL₀) := by
        have hne : (Finset.range LBs.length).Nonempty := ⟨0, Finset.mem_range.mpr hLBs_pos⟩
        obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.range LBs.length) valLB hne
        have hex_att : ∃ j, j < LBs.length ∧ valLB j = valLB m :=
          ⟨m, Finset.mem_range.mp hm_mem, rfl⟩
        let iL₀ := Nat.find hex_att
        have hiL₀ := Nat.find_spec hex_att
        refine ⟨iL₀, hiL₀.1, fun j hj => ?_, fun j hj => ?_⟩
        · have hle : valLB j ≤ valLB iL₀ := by
            rw [hiL₀.2]; exact hm_max j (Finset.mem_range.mpr (lt_trans hj hiL₀.1))
          have hne' : valLB j ≠ valLB iL₀ := fun heq =>
            Nat.find_min hex_att hj ⟨lt_trans hj hiL₀.1, heq.trans hiL₀.2⟩
          omega
        · rw [hiL₀.2]; exact hm_max j (Finset.mem_range.mpr hj)
      obtain ⟨iL₀, hiL₀_lt, hiL₀_strict, hiL₀_max⟩ := hex_max
      have hex_min : ∃ iU₀ < UBs.length,
          (∀ j < iU₀, valUB iU₀ < valUB j) ∧ (∀ j < UBs.length, valUB iU₀ ≤ valUB j) := by
        have hne : (Finset.range UBs.length).Nonempty := ⟨0, Finset.mem_range.mpr hUB_ne⟩
        obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image (Finset.range UBs.length) valUB hne
        have hex_att : ∃ j, j < UBs.length ∧ valUB j = valUB m :=
          ⟨m, Finset.mem_range.mp hm_mem, rfl⟩
        let iU₀ := Nat.find hex_att
        have hiU₀ := Nat.find_spec hex_att
        refine ⟨iU₀, hiU₀.1, fun j hj => ?_, fun j hj => ?_⟩
        · have hle : valUB iU₀ ≤ valUB j := by
            rw [hiU₀.2]; exact hm_min j (Finset.mem_range.mpr (lt_trans hj hiU₀.1))
          have hne' : valUB j ≠ valUB iU₀ := fun heq =>
            Nat.find_min hex_att hj ⟨lt_trans hj hiU₀.1, heq.trans hiU₀.2⟩
          omega
        · rw [hiU₀.2]; exact hm_min j (Finset.mem_range.mpr hj)
      obtain ⟨iU₀, hiU₀_lt, hiU₀_strict, hiU₀_min⟩ := hex_min
      -- Show `valLB iL₀ ≥ 0`.
      have hLB_nonneg : 0 ≤ valLB iL₀ := by
        have h0 : valLB 0 = 0 := by
          have h := hvalLB 0 hLBs_pos; simp [LBs, zeroLB] at h; omega
        have := hiL₀_max 0 hLBs_pos; omega
      -- Characterize chamber matching for `(iL, iU)`.
      have hch_match : ∀ iL < LBs.length, ∀ iU < UBs.length,
          let LB := LBs.getD iL zeroLB
          let UB := UBs.getD iU zeroLB
          let lbCh := (List.range LBs.length).filterMap fun j =>
            if j < iL then some ((LBs.getD j zeroLB).ltIneq LB)
            else if iL < j then some ((LBs.getD j zeroLB).leIneq LB)
            else none
          let ubCh := (List.range UBs.length).filterMap fun j =>
            if j < iU then some (UB.ltIneq (UBs.getD j zeroLB))
            else if iU < j then some (UB.leIneq (UBs.getD j zeroLB))
            else none
          ((∀ q ∈ staticIneqs ++ (LB.leIneq UB :: (lbCh ++ ubCh)), q.holds b) ∧
            ∀ i : Fin d, b i % (L : ℤ) = ((ρ₀ i).val : ℤ)) ↔
          (iL = iL₀ ∧ iU = iU₀ ∧ (∀ st ∈ staticIneqs, st.holds b) ∧ valLB iL₀ ≤ valUB iU₀) := by
        intro iL hiL iU hiU LB UB lbCh ubCh
        have hmod_ok : ∀ i : Fin d, b i % (L : ℤ) = ((ρ₀ i).val : ℤ) := fun i => (hρ₀ i).symm
        simp only [hmod_ok, implies_true, and_true, List.mem_append, List.mem_cons]
        have hle_LU : (LB.leIneq UB).holds b ↔ valLB iL ≤ valUB iU :=
          RatAffine.leIneq_holds_iff LB UB b (hvalLB iL hiL) (hvalUB iU hiU)
        have hlb_iff : (∀ q ∈ lbCh, q.holds b) ↔ iL = iL₀ := by
          constructor
          · intro hall
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · -- `iL < iL₀`: `j = iL₀` gives `leIneq` in `lbCh`, so `valLB iL₀ ≤ valLB iL`,
              -- contradicting `hiL₀_strict iL hlt : valLB iL < valLB iL₀`!
              have hm : (LBs.getD iL₀ zeroLB).leIneq LB ∈ lbCh := by
                simp only [lbCh, List.mem_filterMap, List.mem_range]
                exact ⟨iL₀, hiL₀_lt, by simp [not_lt.mpr hlt.le, hlt]⟩
              have hle := (RatAffine.leIneq_holds_iff _ LB b (hvalLB iL₀ hiL₀_lt)
                (hvalLB iL hiL)).mp (hall _ hm)
              have := hiL₀_strict iL hlt; omega
            · -- `iL₀ < iL`: `j = iL₀` gives `ltIneq` in `lbCh`, so `valLB iL₀ < valLB iL`,
              -- contradicting `hiL₀_max iL hiL`!
              have hm : (LBs.getD iL₀ zeroLB).ltIneq LB ∈ lbCh := by
                simp only [lbCh, List.mem_filterMap, List.mem_range]
                exact ⟨iL₀, hiL₀_lt, by simp [hgt]⟩
              have hlt' := (RatAffine.ltIneq_holds_iff _ LB b (hvalLB iL₀ hiL₀_lt)
                (hvalLB iL hiL)).mp (hall _ hm)
              have := hiL₀_max iL hiL; omega
          · rintro rfl q hq
            simp only [lbCh, List.mem_filterMap, List.mem_range] at hq
            rcases hq with ⟨j, hj, hsome⟩
            split_ifs at hsome with hlt hgt
            · simp only [Option.some.injEq] at hsome; subst hsome
              exact (RatAffine.ltIneq_holds_iff _ LB b (hvalLB j hj)
                (hvalLB iL hiL₀_lt)).mpr (hiL₀_strict j hlt)
            · simp only [Option.some.injEq] at hsome; subst hsome
              exact (RatAffine.leIneq_holds_iff _ LB b (hvalLB j hj)
                (hvalLB iL hiL₀_lt)).mpr (hiL₀_max j hj)
        have hub_iff : (∀ q ∈ ubCh, q.holds b) ↔ iU = iU₀ := by
          constructor
          · intro hall
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hm : UB.leIneq (UBs.getD iU₀ zeroLB) ∈ ubCh := by
                simp only [ubCh, List.mem_filterMap, List.mem_range]
                exact ⟨iU₀, hiU₀_lt, by simp [not_lt.mpr hlt.le, hlt]⟩
              have hle := (RatAffine.leIneq_holds_iff UB _ b (hvalUB iU hiU)
                (hvalUB iU₀ hiU₀_lt)).mp (hall _ hm)
              have := hiU₀_strict iU hlt; omega
            · have hm : UB.ltIneq (UBs.getD iU₀ zeroLB) ∈ ubCh := by
                simp only [ubCh, List.mem_filterMap, List.mem_range]
                exact ⟨iU₀, hiU₀_lt, by simp [hgt]⟩
              have hlt' := (RatAffine.ltIneq_holds_iff UB _ b (hvalUB iU hiU)
                (hvalUB iU₀ hiU₀_lt)).mp (hall _ hm)
              have := hiU₀_min iU hiU; omega
          · rintro rfl q hq
            simp only [ubCh, List.mem_filterMap, List.mem_range] at hq
            rcases hq with ⟨j, hj, hsome⟩
            split_ifs at hsome with hlt hgt
            · simp only [Option.some.injEq] at hsome; subst hsome
              exact (RatAffine.ltIneq_holds_iff UB _ b (hvalUB iU hiU₀_lt)
                (hvalUB j hj)).mpr (hiU₀_strict j hlt)
            · simp only [Option.some.injEq] at hsome; subst hsome
              exact (RatAffine.leIneq_holds_iff UB _ b (hvalUB iU hiU₀_lt)
                (hvalUB j hj)).mpr (hiU₀_min j hj)
        constructor
        · intro hall
          have hst : ∀ st ∈ staticIneqs, st.holds b := fun st h => hall st (Or.inl h)
          have hlu : valLB iL ≤ valUB iU := hle_LU.mp (hall _ (Or.inr (Or.inl rfl)))
          have hiL_eq : iL = iL₀ := hlb_iff.mp fun q h => hall q (Or.inr (Or.inr (Or.inl h)))
          have hiU_eq : iU = iU₀ := hub_iff.mp fun q h => hall q (Or.inr (Or.inr (Or.inr h)))
          subst hiL_eq; subst hiU_eq
          exact ⟨rfl, rfl, hst, hlu⟩
        · rintro ⟨rfl, rfl, hst, hlu⟩ q (hq | rfl | hq | hq)
          · exact hst q hq
          · exact hle_LU.mpr hlu
          · exact hlb_iff.mpr rfl q hq
          · exact hub_iff.mpr rfl q hq
      -- Collapse the double sum over `(iL, iU)` to the single term `(iL₀, iU₀)`!
      have hlist_sum_single : ∀ (n k : ℕ) (hk : k < n) (f : ℕ → ℚ),
          (∀ j < n, j ≠ k → f j = 0) → ((List.range n).map f).sum = f k := by
        intro n k hk f hf
        have hsum : ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
          clear hf hk; induction n with
          | zero => simp
          | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton, ih, Finset.sum_range_succ]
        rw [hsum, Finset.sum_eq_single k (fun j hj hne => hf j (Finset.mem_range.mp hj) hne)
          (fun hnot => absurd (Finset.mem_range.mpr hk) hnot)]
      let mkChamberPiece (iL iU : ℕ) : QuasiPiece d :=
        let LB := LBs.getD iL zeroLB
        let UB := UBs.getD iU zeroLB
        let lbCh := (List.range LBs.length).filterMap fun j =>
          if j < iL then some ((LBs.getD j zeroLB).ltIneq LB)
          else if iL < j then some ((LBs.getD j zeroLB).leIneq LB)
          else none
        let ubCh := (List.range UBs.length).filterMap fun j =>
          if j < iU then some (UB.ltIneq (UBs.getD j zeroLB))
          else if iU < j then some (UB.leIneq (UBs.getD j zeroLB))
          else none
        let polyCh : MvPolynomial (Fin d) ℚ :=
          MvPolynomial.aeval (fun k : Fin (d + 2) =>
            if h : k.val < d then MvPolynomial.X ⟨k.val, h⟩
            else if k.val = d then LB.toPoly
            else UB.toPoly) (intervalSumPoly (substPolyVar pc.poly v M s.val))
        { ineqs := staticIneqs ++ (LB.leIneq UB :: (lbCh ++ ubCh))
          modulus := L
          modulus_pos := hLpos
          res := fun i => (ρ₀ i).val
          poly := polyCh }
      have hLHS : PiecewiseQuasipoly.eval (buildChamber s ρ₀) b =
          if (∀ st ∈ staticIneqs, st.holds b) ∧ valLB iL₀ ≤ valUB iU₀ then
            ∑ q ∈ Finset.Icc (valLB iL₀).toNat (valUB iU₀).toNat,
              MvPolynomial.eval (fun i => ((b i - ((M * q +
                s.val : ℕ) : ℤ) * (v i : ℤ) : ℤ) : ℚ)) pc.poly
          else 0 := by
        simp only [buildChamber, hcong, implies_true, ↓reduceIte]
        change PiecewiseQuasipoly.eval
          ((List.range LBs.length).flatMap fun iL =>
            (List.range UBs.length).flatMap fun iU => [mkChamberPiece iL iU]) b = _
        rw [PiecewiseQuasipoly.eval_flatMap]
        rw [hlist_sum_single LBs.length iL₀ hiL₀_lt _ (fun iL hiL hne => by
          rw [PiecewiseQuasipoly.eval_flatMap]
          refine List.sum_eq_zero fun y hy => ?_
          rcases List.mem_map.mp hy with ⟨iU, hiU, rfl⟩
          simp only [PiecewiseQuasipoly.eval, List.map_singleton, List.sum_singleton,
            QuasiPiece.eval]
          have hnm : ¬ (mkChamberPiece iL iU).matches b :=
            fun hm => hne ((hch_match iL hiL iU (List.mem_range.mp hiU)).mp hm).1
          simp only [hnm, ↓reduceIte])]
        rw [PiecewiseQuasipoly.eval_flatMap]
        rw [hlist_sum_single UBs.length iU₀ hiU₀_lt _ (fun iU hiU hne => by
          simp only [PiecewiseQuasipoly.eval, List.map_singleton, List.sum_singleton,
            QuasiPiece.eval]
          have hnm : ¬ (mkChamberPiece iL₀ iU).matches b :=
            fun hm => hne ((hch_match iL₀ hiL₀_lt iU hiU).mp hm).2.1
          simp only [hnm, ↓reduceIte])]
        simp only [PiecewiseQuasipoly.eval, List.map_singleton, List.sum_singleton, QuasiPiece.eval]
        have hm_iff := hch_match iL₀ hiL₀_lt iU₀ hiU₀_lt
        split_ifs with hm hcond hcond
        · have hcond' := hm_iff.mp hm
          have hLU : (valLB iL₀).toNat ≤ (valUB iU₀).toNat := by omega
          have hL_cast : ((valLB iL₀).toNat : ℚ) =
              MvPolynomial.eval (fun i => (b i : ℚ)) (LBs.getD iL₀ zeroLB).toPoly := by
            rw [RatAffine.eval_toPoly, ← hvalLB iL₀ hiL₀_lt]
            have hd : ((LBs.getD iL₀ zeroLB).denom : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (ne_of_gt (LBs.getD iL₀ zeroLB).denom_pos)
            have hnn : ((valLB iL₀).toNat : ℤ) = valLB iL₀ := Int.toNat_of_nonneg hLB_nonneg
            have hnum : ((((LBs.getD iL₀ zeroLB).denom : ℤ) * valLB iL₀ : ℤ) : ℚ) =
                ((LBs.getD iL₀ zeroLB).denom : ℚ) * ((valLB iL₀).toNat : ℚ) := by
              rw [← hnn]; push_cast; rfl
            rw [hnum, mul_div_cancel_left₀ _ hd]
          have hU_cast : ((valUB iU₀).toNat : ℚ) =
              MvPolynomial.eval (fun i => (b i : ℚ)) (UBs.getD iU₀ zeroLB).toPoly := by
            rw [RatAffine.eval_toPoly, ← hvalUB iU₀ hiU₀_lt]
            have hd : ((UBs.getD iU₀ zeroLB).denom : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (ne_of_gt (UBs.getD iU₀ zeroLB).denom_pos)
            have hnn : ((valUB iU₀).toNat : ℤ) = valUB iU₀ := Int.toNat_of_nonneg (by omega)
            have hnum : ((((UBs.getD iU₀ zeroLB).denom : ℤ) * valUB iU₀ : ℤ) : ℚ) =
                ((UBs.getD iU₀ zeroLB).denom : ℚ) * ((valUB iU₀).toNat : ℚ) := by
              rw [← hnn]; push_cast; rfl
            rw [hnum, mul_div_cancel_left₀ _ hd]
          dsimp only [mkChamberPiece]
          rw [mvPoly_eval_aeval]
          have henv : (fun k : Fin (d + 2) => MvPolynomial.eval (fun i => (b i : ℚ))
                (if h : k.val < d then MvPolynomial.X ⟨k.val, h⟩
                else if k.val = d then (LBs.getD iL₀ zeroLB).toPoly
                else (UBs.getD iU₀ zeroLB).toPoly)) =
              (fun k : Fin (d + 2) =>
                if h : k.val < d then (b ⟨k.val, h⟩ : ℚ)
                else if k.val = d then ((valLB iL₀).toNat : ℚ) else ((valUB iU₀).toNat : ℚ)) := by
            funext k; split_ifs <;> simp [hL_cast, hU_cast]
          rw [henv]
          rw [eval_intervalSumPoly _ b hLU]
          refine Finset.sum_congr rfl fun q _ => eval_substPolyVar pc.poly v M s.val b q
        · exact absurd (hm_iff.mp hm).2.2 hcond
        · exact absurd (hm_iff.mpr ⟨rfl, rfl, hcond.1, hcond.2⟩) hm
        · rfl
      rw [hLHS]
      -- Now match the RHS sum over `k ∈ range (b i₀ + 1)` with `k % M = s`!
      by_cases hb₀ : 0 ≤ b i₀
      · simp only [hb₀, ↓reduceIte]
        -- Filter the RHS sum to those `k` where `pc.matches (b - k • v)`!
        have hRHS_filt : ∑ k ∈ (Finset.range ((b i₀).toNat + 1)).filter (fun k => k % M = s.val),
            pc.eval (fun i => b i - (k : ℤ) * (v i : ℤ)) =
            ∑ k ∈ ((Finset.range ((b i₀).toNat + 1)).filter (fun k => k % M = s.val)).filter
              (fun k : ℕ => pc.matches (fun i => b i - (k : ℤ) * (v i : ℤ))),
              MvPolynomial.eval (fun i => ((b i - (k : ℤ) * (v i : ℤ) : ℤ) : ℚ)) pc.poly := by
          symm
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => by simp [QuasiPiece.eval]
        rw [hRHS_filt]
        split_ifs with hcond
        · refine Finset.sum_nbij (fun q => M * q + s.val) ?_ ?_ ?_ ?_
          · intro q hq
            simp only [Finset.mem_Icc] at hq
            have hq_lb : ∀ j < LBs.length, valLB j ≤ (q : ℤ) := fun j hj =>
              le_trans (hiL₀_max j hj) (by omega)
            have hq_ub : ∀ j < UBs.length, (q : ℤ) ≤ valUB j := fun j hj =>
              le_trans (by omega) (hiU₀_min j hj)
            have hineq_ok := (hq_iff q).mpr ⟨hcond.1, hq_lb, hq_ub⟩
            have hmatch : pc.matches (fun i => b i - ((M * q + s.val : ℕ) : ℤ) * (v i : ℤ)) :=
              (hineqs_iff _).mp ⟨hineq_ok, fun i => (hmod_k q i).trans (hcong i)⟩
            have hbd : 0 ≤ b i₀ - ((M * q + s.val : ℕ) : ℤ) * (v i₀ : ℤ) := hsupp _ hmatch
            have hkle : M * q + s.val ≤ (b i₀).toNat := by
              have h1 : (M * q + s.val : ℕ) * v i₀ ≤ (b i₀).toNat := by omega
              exact le_trans (Nat.le_mul_of_pos_right _ hv₀) h1
            simp only [Finset.mem_filter, Finset.mem_range]
            refine ⟨⟨by omega, ?_⟩, hmatch⟩
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
          · intro q₁ _ q₂ _ heq
            dsimp only at heq
            have h1 : M * q₁ = M * q₂ := by omega
            exact Nat.eq_of_mul_eq_mul_left hMpos h1
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
            rcases hk with ⟨⟨hk_lt, hk_mod⟩, hmatch⟩
            let q := k / M
            have hkq : M * q + s.val = k := by
              have := Nat.div_add_mod k M; rw [hk_mod] at this; exact this
            have hineq_ok : ∀ ineq ∈ ineqs,
                ineq.holds (fun i => b i - ((M * q + s.val : ℕ) : ℤ) * (v i : ℤ)) := by
              rw [hkq]; exact ((hineqs_iff _).mpr hmatch).1
            have hq_all := (hq_iff q).mp hineq_ok
            have hqL : valLB iL₀ ≤ (q : ℤ) := hq_all.2.1 iL₀ hiL₀_lt
            have hqU : (q : ℤ) ≤ valUB iU₀ := hq_all.2.2 iU₀ hiU₀_lt
            exact ⟨q, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), hkq⟩
          · intro q _; rfl
        · symm
          refine Finset.sum_eq_zero fun k hk => ?_
          exfalso
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          rcases hk with ⟨⟨_, hk_mod⟩, hmatch⟩
          let q := k / M
          have hkq : M * q + s.val = k := by
            have := Nat.div_add_mod k M; rw [hk_mod] at this; exact this
          have hineq_ok : ∀ ineq ∈ ineqs,
              ineq.holds (fun i => b i - ((M * q + s.val : ℕ) : ℤ) * (v i : ℤ)) := by
            rw [hkq]; exact ((hineqs_iff _).mpr hmatch).1
          have hq_all := (hq_iff q).mp hineq_ok
          exact hcond ⟨hq_all.1, le_trans (hq_all.2.1 iL₀ hiL₀_lt) (hq_all.2.2 iU₀ hiU₀_lt)⟩
      · simp only [hb₀, ↓reduceIte]
        split_ifs with hcond
        · exfalso
          -- If `static` holds and `valLB iL₀ ≤ valUB iU₀`, then `q = valLB iL₀ ≥ 0` satisfies
          -- `baseIneq`, hence `0 ≤ b i₀ - (M*q+s)*v i₀ ≤ b i₀`, contradicting `¬(0 ≤ b i₀)`!
          let q := (valLB iL₀).toNat
          have hq_cast : (q : ℤ) = valLB iL₀ := Int.toNat_of_nonneg hLB_nonneg
          have hineq_ok := (hq_iff q).mpr ⟨hcond.1,
            fun j hj => by rw [hq_cast]; exact hiL₀_max j hj,
            fun j hj => by rw [hq_cast]; exact le_trans hcond.2 (hiU₀_min j hj)⟩
          have hb_ok := hineq_ok baseIneq List.mem_cons_self
          simp only [baseIneq, AffineIneq.holds, AffineIneq.eval, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero] at hb_ok
          have hnn : (0 : ℤ) ≤ ((M * q + s.val : ℕ) : ℤ) * (v i₀ : ℤ) := by positivity
          omega
        · rfl
    · -- Congruences fail: `buildChamber s ρ₀ = []` and every term in the RHS sum is `0`!
      simp only [buildChamber, hcong, ↓reduceIte, PiecewiseQuasipoly.eval_nil]
      split_ifs with hb₀
      · symm
        refine Finset.sum_eq_zero fun k hk => ?_
        simp only [Finset.mem_filter] at hk
        have hnot : ¬pc.matches (fun i => b i - (k : ℤ) * (v i : ℤ)) := by
          intro hm
          apply hcong; intro i
          have hkq : M * (k / M) + s.val = k := by
            have := Nat.div_add_mod k M; rw [hk.2] at this; exact this
          have := hm.2 i
          rw [← hkq, hmod_k (k / M) i] at this
          exact this
        simp [QuasiPiece.eval, hnot]
      · rfl
  -- Sum over all `s : Fin M` and `ρ : Fin d → Fin L`!
  change PiecewiseQuasipoly.eval
    ((Finset.univ : Finset (Fin M)).toList.flatMap fun s =>
      (Finset.univ : Finset (Fin d → Fin L)).toList.flatMap fun ρ =>
        buildChamber s ρ) b = _
  rw [PiecewiseQuasipoly.eval_flatMap]
  have hinner : ∀ s : Fin M,
      PiecewiseQuasipoly.eval ((Finset.univ : Finset (Fin d → Fin L)).toList.flatMap
        fun ρ => buildChamber s ρ) b = PiecewiseQuasipoly.eval (buildChamber s ρ₀) b := by
    intro s
    rw [PiecewiseQuasipoly.eval_flatMap]
    have hsum_eq : ∀ l : List (Fin d → Fin L), l.Nodup →
        (l.map fun ρ => PiecewiseQuasipoly.eval (buildChamber s ρ) b).sum =
          if ρ₀ ∈ l then PiecewiseQuasipoly.eval (buildChamber s ρ₀) b else 0 := by
      intro l hnd
      induction l with
      | nil => simp
      | cons ρ rest ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.sum_cons, ih hnd.2]
        by_cases h : ρ = ρ₀
        · subst h; simp [hnd.1]
        · rw [hbuild_ne s ρ h, zero_add]; simp [Ne.symm h]
    rw [hsum_eq _ (Finset.nodup_toList _)]
    simp
  simp_rw [hinner, hbuild_eq]
  by_cases hb₀ : 0 ≤ b i₀
  · simp only [hb₀, ↓reduceIte]
    have hsum_fin : ∀ (l : List (Fin M)), l.Nodup →
        (l.map fun s : Fin M => ∑ k ∈ (Finset.range ((b i₀).toNat + 1)).filter (fun k => k % M =
          s.val),
          pc.eval (fun i => b i - (k : ℤ) * (v i : ℤ))).sum =
        ∑ s ∈ l.toFinset, ∑ k ∈ (Finset.range ((b i₀).toNat + 1)).filter (fun k => k % M = s.val),
          pc.eval (fun i => b i - (k : ℤ) * (v i : ℤ)) := by
      intro l hnd
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.sum_cons, ih hnd.2, List.toFinset_cons,
          Finset.sum_insert (by simpa using hnd.1)]
    rw [hsum_fin _ (Finset.nodup_toList _)]
    simp only [Finset.toList_toFinset]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => (⟨k % M, Nat.mod_lt k hMpos⟩ : Fin M))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
  · simp only [hb₀, ↓reduceIte]
    exact List.sum_eq_zero fun x hx => by
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl


end Cslib.Complexity.VectorPartition
