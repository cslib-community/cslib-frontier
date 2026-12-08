/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
import CslibFrontier.Foundations.Data.MvPolynomial.LowDegreeRoot
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import CslibFrontier.Foundations.Data.Polynomial.InterpolationCoeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort

/-!
# Arithmetic circuits for polynomial roots in characteristic zero

Over a field `K` of characteristic zero, if a nonzero polynomial `Q : MvPolynomial (Fin (k + 1)) K`
of total degree at most `D` is computed by an arithmetic circuit (`Cslib.Circuits.Circuit` over
`arithSignature K`) with at most `s` gates, and `g : MvPolynomial (Fin k) K` is a polynomial root
of `Q` in its last variable (`aeval (Fin.lastCases g X) Q = 0`), then `g` is computed by an
arithmetic circuit with at most `(s + D + 2) ^ 18` gates (`exists_circuit_of_root`), independently
of the ambient number of variables `k`.

This formalizes the polynomial-root case of Kaltofen's straight-line factorization theorem
[Kaltofen1989; Burgisser2000]—the exact root-extraction step needed by the Kabanets–Impagliazzo
hardness-to-hitting-set argument [KabanetsImpagliazzo2004]—parallel to the bounded-depth formula
theorem `Cslib.Circuits.Arithmetic.SPFormula.exists_formula_of_root`. General multivariate
factorization into arbitrary-degree irreducible factors is not formalized here.

## Proof overview

1. **Automatic root-degree bound (`MvPolynomial.totalDegree_root_le`).** Because the monic linear
   polynomial `y - g(x)` divides `Q(x, y)` in `K[x][y]`, `g.totalDegree ≤ Q.totalDegree ≤ D`.
2. **Active-prefix variable reduction (`k` → `m ≤ s + 1`, zero extra gates).** Every binary gate
   has fan-in at most `2`, so `Circuit.card_inputSupport_le_size` shows that at most `m ≤ s + 1`
   prefix variables `S_act ⊆ Fin k` belong to `c.inputSupport`. Rewiring unread prefix inputs to
   the last input via `Circuit.wiring` yields `Q_small` in `m + 1` variables with `HasCircuit
   Q_small s`, `Q_small ≠ 0`, and `Q = rename liftEmb Q_small`. Along every line varying inactive
   coordinates over an active point where `(lastVariableEquiv K m Q_small).leadingCoeff ≠ 0`,
   `Polynomial.natDegree_comp` forces `g` to be constant on inactive coordinates, proving
   `g = rename emb g_small` for the restriction `g_small` of `g` to `S_act`.
3. **Output-level Lagrange interpolation and Lagrange inversion.** Evaluating `c_small` directly at
   polynomial substitutions (`Circuit.aeval_polynomial_mvPolynomial`) avoids gate-by-gate Strassen
   homogenization regardless of internal gate degrees. Combining the closed Lagrange-inversion root
   formula `MvPolynomial.exists_shift_eq_truncate_sum_of_aeval_lastCases` [BhattacharjeeEtAl2025]
   with last-variable coefficient interpolation and scaling-based degree truncation builds a circuit
   for `g_small` of size at most `(s + D + 2) ^ 18`, which rewires along `emb` at zero gate cost to
   compute `g`. The explicit exponent `18` is original and not optimized.

## Main definitions

* `Cslib.Circuits.Arithmetic.HasCircuit`: formal computation of a multivariate polynomial by a
  single-output arithmetic circuit within a gate budget.

## Main results

* `Cslib.Circuits.Arithmetic.HasCircuit.aeval`,
  `Cslib.Circuits.Arithmetic.HasCircuit.rename`,
  `Cslib.Circuits.Arithmetic.HasCircuit.shift`,
  `Cslib.Circuits.Arithmetic.HasCircuit.ofSparse`: closure of `HasCircuit` under polynomial
  substitution, variable renaming, constant shifts, and sparse monomial expansion.
* `Cslib.Circuits.Arithmetic.exists_circuit_of_root`: unconditional `(s + D + 2) ^ 18` circuit-size
  bound for any polynomial root of a nonzero circuit in characteristic zero.

## References

* [E. Kaltofen, *Factorization of Polynomials Given by Straight-Line Programs*][Kaltofen1989]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
* [V. Kabanets, R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving Circuit
  Lower Bounds*][KabanetsImpagliazzo2004]
* [S. Bhattacharjee, M. Kumar, S. Rai, V. Ramanathan, R. Saptharishi, S. Saraf, *Closure under
  factorization from a result of Furstenberg*][BhattacharjeeEtAl2025]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial

universe u

/-- `p` is computed as a formal polynomial by a single-output arithmetic circuit over `K`
(binary addition and multiplication gates and scalar constant gates, all counted in `size`)
with at most `s` gates.

Unlike `Cslib.Circuits.Arithmetic.ComputedWithin`, which bounds input-plus-gate node count
(`n + c.size ≤ s`), `HasCircuit` counts only internal and constant gates (`c.size ≤ s`) on a fixed
input arity `Fin n`, matching `VP` and `exists_circuit_det` (where input wires cost zero gates). -/
@[expose] def HasCircuit {K : Type u} [CommSemiring K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) (s : ℕ) : Prop :=
  ∃ c : Circuit (arithSignature K) n 1, c.polynomial 0 = p ∧ c.size ≤ s

/-! ### Closure combinators for `HasCircuit` -/

section Combinators

variable {K : Type u} [CommSemiring K]

/-- Enlarging the gate budget preserves `HasCircuit`. -/
theorem HasCircuit.mono {n s t : ℕ} {p : MvPolynomial (Fin n) K} (h : HasCircuit p s)
    (hst : s ≤ t) : HasCircuit p t :=
  let ⟨c, hc, hs⟩ := h
  ⟨c, hc, hs.trans hst⟩

/-- An input variable requires zero gates. -/
theorem HasCircuit.X {n : ℕ} (i : Fin n) :
    HasCircuit (MvPolynomial.X i : MvPolynomial (Fin n) K) 0 :=
  ⟨Circuit.wiring (arithSignature K) fun _ => i, rfl, le_rfl⟩

/-- A scalar constant requires one constant gate. -/
theorem HasCircuit.C {n : ℕ} (a : K) :
    HasCircuit (MvPolynomial.C a : MvPolynomial (Fin n) K) 1 := by
  refine ⟨Circuit.oneGate (σ := arithSignature K) (.const a) Fin.elim0, ?_, le_rfl⟩
  simp [Circuit.polynomial, Circuit.eval_oneGate, arithInterpretationWith]

/-- Adding two circuits costs their sizes plus one addition gate. -/
theorem HasCircuit.add {n s₁ s₂ : ℕ} {p₁ p₂ : MvPolynomial (Fin n) K}
    (h₁ : HasCircuit p₁ s₁) (h₂ : HasCircuit p₂ s₂) :
    HasCircuit (p₁ + p₂) (s₁ + s₂ + 1) := by
  obtain ⟨c₁, hc₁, hs₁⟩ := h₁
  obtain ⟨c₂, hc₂, hs₂⟩ := h₂
  let top : Circuit (arithSignature K) 2 1 := Circuit.oneGate .add id
  let c : Circuit (arithSignature K) n 1 := top.comp (Circuit.pi ![c₁, c₂])
  refine ⟨c, ?_, ?_⟩
  · change c.eval (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X 0 = p₁ + p₂
    simp only [c, top, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi,
      arithInterpretationWith, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact congrArg₂ (· + ·) hc₁ hc₂
  · simp only [c, top, Circuit.size_comp, Circuit.size_pi, Circuit.size_oneGate,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

/-- Multiplying two circuits costs their sizes plus one multiplication gate. -/
theorem HasCircuit.mul {n s₁ s₂ : ℕ} {p₁ p₂ : MvPolynomial (Fin n) K}
    (h₁ : HasCircuit p₁ s₁) (h₂ : HasCircuit p₂ s₂) :
    HasCircuit (p₁ * p₂) (s₁ + s₂ + 1) := by
  obtain ⟨c₁, hc₁, hs₁⟩ := h₁
  obtain ⟨c₂, hc₂, hs₂⟩ := h₂
  let top : Circuit (arithSignature K) 2 1 := Circuit.oneGate .mul id
  let c : Circuit (arithSignature K) n 1 := top.comp (Circuit.pi ![c₁, c₂])
  refine ⟨c, ?_, ?_⟩
  · change c.eval (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X 0 = p₁ * p₂
    simp only [c, top, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi,
      arithInterpretationWith, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact congrArg₂ (· * ·) hc₁ hc₂
  · simp only [c, top, Circuit.size_comp, Circuit.size_pi, Circuit.size_oneGate,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

/-- Substituting `M` polynomials of circuit size at most `b` into a circuit of size `s` yields a
circuit of size at most `s + M * b`. -/
theorem HasCircuit.aeval {M N s b : ℕ} {p : MvPolynomial (Fin M) K}
    (hp : HasCircuit p s) (sub : Fin M → MvPolynomial (Fin N) K)
    (hsub : ∀ i : Fin M, HasCircuit (sub i) b) :
    HasCircuit (MvPolynomial.aeval sub p) (s + M * b) := by
  obtain ⟨c, rfl, hc_size⟩ := hp
  choose cs hcs_poly hcs_size using hsub
  let d : Circuit (arithSignature K) N 1 := c.comp (Circuit.pi cs)
  refine ⟨d, ?_, ?_⟩
  · change d.eval (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X 0 =
      MvPolynomial.aeval sub (c.polynomial 0)
    simp only [d, Circuit.eval_comp, Circuit.eval_pi]
    have hfun :
        (fun j : Fin M => (cs j).eval (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X 0) =
          sub :=
      funext hcs_poly
    rw [hfun, c.aeval_polynomial_mvPolynomial sub 0]
  · simp only [d, Circuit.size_comp, Circuit.size_pi]
    have hsum : (∑ i : Fin M, (cs i).size) ≤ M * b := by
      calc ∑ i : Fin M, (cs i).size
          ≤ ∑ _i : Fin M, b := sum_le_sum fun i _ => hcs_size i
        _ = M * b := by simp
    omega

/-- Renaming variables rewires inputs at zero gate cost. -/
theorem HasCircuit.rename {M N s : ℕ} {p : MvPolynomial (Fin M) K}
    (f : Fin M → Fin N) (hp : HasCircuit p s) :
    HasCircuit (MvPolynomial.rename f p) s := by
  rw [rename_eq_aeval]
  simpa only [Nat.mul_zero, Nat.add_zero] using hp.aeval (MvPolynomial.X ∘ f) fun i => .X (f i)

private theorem hasCircuit_monomial {n : ℕ} (c : K) :
    ∀ (k : ℕ) (μ : Fin n →₀ ℕ), μ.degree = k → HasCircuit (monomial μ c) (k + 1)
  | 0, μ, hμ => by
    rw [(Finsupp.degree_eq_zero_iff μ).1 hμ, monomial_zero']
    exact HasCircuit.C c
  | k + 1, μ, hμ => by
    obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
      by_contra! h
      rw [show μ = 0 from Finsupp.ext h, map_zero] at hμ
      omega
    obtain ⟨μ', rfl⟩ : ∃ μ', μ = μ' + Finsupp.single i 1 :=
      ⟨μ - Finsupp.single i 1, (tsub_add_cancel_of_le
        (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm⟩
    rw [map_add, Finsupp.degree_single] at hμ
    rw [monomial_add_single, pow_one]
    exact ((hasCircuit_monomial c k μ' (by omega)).mul (HasCircuit.X i)).mono (by omega)

private theorem hasCircuit_finset_sum {ι : Type*} {n b : ℕ} (t : Finset ι) (ht : t.Nonempty)
    (f : ι → MvPolynomial (Fin n) K) (h : ∀ i ∈ t, HasCircuit (f i) b) :
    HasCircuit (∑ i ∈ t, f i) (#t * (b + 1)) := by
  classical
  induction ht using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa only [sum_singleton, card_singleton, one_mul] using
      (h i (mem_singleton_self i)).mono (Nat.le_succ b)
  | cons i t hi ht ih =>
    rw [sum_cons, card_cons]
    have hhead := h i (mem_cons_self i t)
    have htail := ih fun j hj => h j (mem_cons_of_mem hj)
    exact (hhead.add htail).mono (by ring_nf; omega)

/-- A sparse polynomial with at most `M ≥ 1` monomials and total degree at most `t` has an
arithmetic circuit with at most `M * (t + 2)` gates. -/
theorem HasCircuit.ofSparse {n M t : ℕ} (q : MvPolynomial (Fin n) K)
    (hM : #q.support ≤ M) (ht : q.totalDegree ≤ t) (hM1 : 1 ≤ M) :
    HasCircuit q (M * (t + 2)) := by
  classical
  rcases q.support.eq_empty_or_nonempty with h0 | hne
  · rw [support_eq_empty.1 h0, ← C_0]
    exact (HasCircuit.C 0).mono (by nlinarith)
  · conv_lhs => rw [q.as_sum]
    refine (hasCircuit_finset_sum q.support hne _ fun μ hμ => ?_).mono
      (Nat.mul_le_mul_right (t + 2) hM)
    have hdeg : μ.degree ≤ t := (le_totalDegree hμ).trans ht
    exact (hasCircuit_monomial (q.coeff μ) μ.degree μ rfl).mono (by omega)

private theorem hasCircuit_smul {n s : ℕ} (a : K) {p : MvPolynomial (Fin n) K}
    (hp : HasCircuit p s) : HasCircuit (a • p) (s + 2) := by
  rw [smul_eq_C_mul]
  exact ((HasCircuit.C a).mul hp).mono (by omega)

private theorem hasCircuit_pow {n b : ℕ} {p : MvPolynomial (Fin n) K} (hp : HasCircuit p b) :
    ∀ e : ℕ, HasCircuit (p ^ e) (1 + e * (b + 1))
  | 0 => by
    rw [pow_zero, ← C_1]
    exact (HasCircuit.C 1).mono (by omega)
  | e + 1 => by
    rw [pow_succ]
    exact ((hasCircuit_pow hp e).mul hp).mono (by ring_nf; omega)

private theorem hasCircuit_sum_smul {n b : ℕ} (coef : ℕ → K)
    (p : ℕ → MvPolynomial (Fin n) K) :
    ∀ r : ℕ, (∀ j ∈ range r, HasCircuit (p j) b) →
      HasCircuit (∑ j ∈ range r, coef j • p j) (1 + r * (b + 3))
  | 0, _ => by
    rw [range_zero, sum_empty, ← C_0]
    exact (HasCircuit.C 0).mono (by omega)
  | r + 1, h => by
    rw [sum_range_succ]
    have hprev := hasCircuit_sum_smul coef p r fun j hj =>
      h j (mem_range.mpr ((mem_range.mp hj).trans (Nat.lt_succ_self r)))
    have hlast := hasCircuit_smul (coef r) (h r (mem_range.mpr (Nat.lt_succ_self r)))
    exact (hprev.add hlast).mono (by ring_nf; omega)

/-- Shifting all variables by a constant vector `a : Fin n → K` costs at most `2 * n` gates. -/
theorem HasCircuit.shift {n s : ℕ} (a : Fin n → K) {p : MvPolynomial (Fin n) K}
    (hp : HasCircuit p s) : HasCircuit (MvPolynomial.shift a p) (s + 2 * n) := by
  have hsub (i : Fin n) :
      HasCircuit (MvPolynomial.X i + MvPolynomial.C (a i) : MvPolynomial (Fin n) K) 2 :=
    ((HasCircuit.X i).add (HasCircuit.C (a i))).mono (by omega)
  simpa only [MvPolynomial.shift, Nat.mul_comm n 2] using hp.aeval _ hsub

end Combinators

section RingCombinators

variable {K : Type u} [CommRing K]

private theorem hasCircuit_sub {n s₁ s₂ : ℕ} {p₁ p₂ : MvPolynomial (Fin n) K}
    (h₁ : HasCircuit p₁ s₁) (h₂ : HasCircuit p₂ s₂) :
    HasCircuit (p₁ - p₂) (s₁ + s₂ + 3) := by
  have hneg : p₁ - p₂ = p₁ + (-1 : K) • p₂ := by rw [sub_eq_add_neg, neg_one_smul]
  rw [hneg]
  exact (h₁.add (hasCircuit_smul (-1) h₂)).mono (by omega)

end RingCombinators

/-! ### Output-level Lagrange interpolation in characteristic zero -/

section Interpolation

variable {K : Type u} [Field K] [CharZero K]

private theorem hasCircuit_coeff_lastVariableEquiv {m s r : ℕ}
    {p : MvPolynomial (Fin (m + 1)) K} (hp : HasCircuit p s)
    (hr : (lastVariableEquiv K m p).natDegree ≤ r) (i : ℕ) :
    HasCircuit ((lastVariableEquiv K m p).coeff i) (1 + (r + 1) * (s + m + 4)) ∧
      ((lastVariableEquiv K m p).coeff i).totalDegree ≤ p.totalDegree := by
  have hlag := Lagrange.coeff_eq_sum_coeff_basis_smul_eval
    (v := fun j : ℕ => (j : K)) (s := range (r + 1)) Nat.cast_injective.injOn
    (by rw [card_range]; exact Nat.lt_succ_of_le hr) i
  simp only [algebraMap_eq, eval_lastVariableEquiv] at hlag
  constructor
  · rw [hlag]
    refine hasCircuit_sum_smul
      (fun j => (Lagrange.basis (range (r + 1)) (fun j : ℕ => (j : K)) j).coeff i)
      (fun j => MvPolynomial.aeval (Fin.lastCases (MvPolynomial.C (j : K)) MvPolynomial.X) p)
      (r + 1) fun j _ => ?_
    have hsub (u : Fin (m + 1)) :
        HasCircuit (Fin.lastCases (MvPolynomial.C (j : K)) MvPolynomial.X u :
          MvPolynomial (Fin m) K) 1 := by
      refine Fin.lastCases ?_ (fun v => ?_) u
      · rw [Fin.lastCases_last]
        exact HasCircuit.C (j : K)
      · rw [Fin.lastCases_castSucc]
        exact (HasCircuit.X v).mono (Nat.zero_le 1)
    exact (hp.aeval _ hsub).mono (by omega)
  · rw [hlag]
    refine totalDegree_finsetSum_le fun j _ => ?_
    refine (totalDegree_smul_le _ _).trans ?_
    refine totalDegree_aeval_le (fun u => ?_) p
    refine Fin.lastCases ?_ (fun v => ?_) u
    · rw [Fin.lastCases_last, totalDegree_C]
      exact Nat.zero_le 1
    · rw [Fin.lastCases_castSucc]
      exact (totalDegree_X v).le

private theorem hasCircuit_truncateTotalDegree {m s r : ℕ} {p : MvPolynomial (Fin m) K}
    (hp : HasCircuit p s) (hr : p.totalDegree ≤ r) (d : ℕ) :
    HasCircuit (truncateTotalDegree d p) (1 + (r + 1) * (s + 2 * m + 3)) := by
  rw [← sum_homogeneousComponent_eq_truncateTotalDegree,
    sum_homogeneousComponent_eq_sum_lagrange_scale hr]
  refine hasCircuit_sum_smul _ _ (r + 1) fun j _ => ?_
  have hsub (i : Fin m) :
      HasCircuit (MvPolynomial.C (j : K) * MvPolynomial.X i : MvPolynomial (Fin m) K) 2 :=
    ((HasCircuit.C (j : K)).mul (HasCircuit.X i)).mono (by omega)
  simpa only [Nat.mul_comm m 2] using hp.aeval (fun i => MvPolynomial.C (j : K) * MvPolynomial.X i)
    hsub

private theorem hasCircuit_derivLast {m s D : ℕ} {Q : MvPolynomial (Fin (m + 1)) K}
    (hQ : HasCircuit Q s) (hdeg : Q.totalDegree ≤ D) (j : ℕ) :
    ∃ q_der : MvPolynomial (Fin (m + 1)) K,
      lastVariableEquiv K m q_der = Polynomial.derivative^[j] (lastVariableEquiv K m Q) ∧
      q_der.totalDegree ≤ D ∧
      HasCircuit q_der (1 + (D + 1) * (s + 2 * m + 6) + 2) := by
  let addSub : Fin (m + 1) → MvPolynomial (Fin (m + 2)) K :=
    Fin.lastCases (MvPolynomial.X (Fin.last m).castSucc + MvPolynomial.X (Fin.last (m + 1)))
      fun k => MvPolynomial.X k.castSucc.castSucc
  let q_add : MvPolynomial (Fin (m + 2)) K := MvPolynomial.aeval addSub Q
  have hsub_circ (u : Fin (m + 1)) : HasCircuit (addSub u) 1 := by
    refine Fin.lastCases ?_ (fun k => ?_) u
    · simpa [addSub] using
        ((HasCircuit.X (Fin.last m).castSucc).add (HasCircuit.X (Fin.last (m + 1)))).mono
          (by omega)
    · simpa [addSub] using (HasCircuit.X k.castSucc.castSucc).mono (Nat.zero_le 1)
  have hq_add_circ : HasCircuit q_add (s + (m + 1)) := by
    simpa only [q_add, Nat.mul_one] using hQ.aeval addSub hsub_circ
  have hq_add_deg : q_add.totalDegree ≤ D := by
    refine (totalDegree_aeval_le (fun u => ?_) Q).trans hdeg
    refine Fin.lastCases ?_ (fun k => ?_) u
    · dsimp only [addSub]
      rw [Fin.lastCases_last]
      exact (totalDegree_add _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
    · dsimp only [addSub]
      rw [Fin.lastCases_castSucc]
      exact (totalDegree_X _).le
  have hq_add_natDeg : (lastVariableEquiv K (m + 1) q_add).natDegree ≤ D := by
    rw [natDegree_lastVariableEquiv]
    exact (degreeOf_le_totalDegree _ _).trans hq_add_deg
  obtain ⟨hc_circ, hc_deg⟩ :=
    hasCircuit_coeff_lastVariableEquiv hq_add_circ hq_add_natDeg j
  refine ⟨(j.factorial : K) • (lastVariableEquiv K (m + 1) q_add).coeff j,
    lastVariableEquiv_factorial_smul_coeff_of_addLast Fin.lastCases_last
      (fun k => Fin.lastCases_castSucc k) j Q,
    (totalDegree_smul_le _ _).trans (hc_deg.trans hq_add_deg),
    (hasCircuit_smul (j.factorial : K) hc_circ).mono (by ring_nf; omega)⟩

end Interpolation

/-! ### Root compilation on `m ≤ s + 1` active variables -/

private def sG0 (m s D : ℕ) : ℕ := (1 + (D + 1) * (s + 2 * m + 6) + 2 + 2 * (m + 1)) + 5
private def rDeg (D : ℕ) : ℕ := 2 * (D + 1) ^ 2
private def sPow (m s D : ℕ) : ℕ := 1 + 2 * (D + 1) * (sG0 m s D + 1)
private def sCoeff (m s D : ℕ) : ℕ := 1 + (rDeg D + 1) * (sPow m s D + m + 4)
private def sSum (m s D : ℕ) : ℕ := 1 + 2 * (D + 1) * (sCoeff m s D + 3)
private def sTrunc (m s D : ℕ) : ℕ := 1 + (rDeg D + 1) * (sSum m s D + 2 * m + 3)
private def sFinal (m s D : ℕ) : ℕ := (1 + sTrunc m s D + 1) + 2 * m

private theorem root_budget_le_sCoeff {m s D B : ℕ} (hm : m ≤ s + 1) (hB : s + D + 2 = B) :
    rDeg D + 1 ≤ 3 * B ^ 2 ∧ sCoeff m s D ≤ 67 * B ^ 5 := by
  have hB1 : 1 ≤ B := by omega
  have hB2 : 2 ≤ B := by omega
  have hBpow (e : ℕ) : 1 ≤ B ^ e := Nat.one_le_pow e B hB1
  have hB_le_pow {e : ℕ} (he : 1 ≤ e) : B ≤ B ^ e := by
    simpa only [pow_one] using Nat.pow_le_pow_right hB1 he
  have hsg0 : sG0 m s D ≤ 8 * B ^ 2 := by
    have hmul : (D + 1) * (s + 2 * m + 6) ≤ B * (5 * B) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hlin : 2 * (m + 1) + 8 ≤ 3 * (2 * B) := by omega
    have hquad : 3 * (2 * B) ≤ 3 * (B * B) :=
      Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right B hB2)
    calc sG0 m s D
        = (D + 1) * (s + 2 * m + 6) + (2 * (m + 1) + 8) := by unfold sG0; ring
      _ ≤ B * (5 * B) + 3 * (B * B) := Nat.add_le_add hmul (hlin.trans hquad)
      _ = 8 * B ^ 2 := by ring
  have hspow : sPow m s D ≤ 19 * B ^ 3 := by
    have h1 : sG0 m s D + 1 ≤ 9 * B ^ 2 := by
      calc sG0 m s D + 1 ≤ 8 * B ^ 2 + B ^ 2 := Nat.add_le_add hsg0 (hBpow 2)
        _ = 9 * B ^ 2 := by ring
    have hmul : (2 * (D + 1)) * (sG0 m s D + 1) ≤ (2 * B) * (9 * B ^ 2) :=
      Nat.mul_le_mul (by omega) h1
    calc sPow m s D
        = 1 + (2 * (D + 1)) * (sG0 m s D + 1) := by unfold sPow; ring
      _ ≤ B ^ 3 + (2 * B) * (9 * B ^ 2) := Nat.add_le_add (hBpow 3) hmul
      _ = 19 * B ^ 3 := by ring
  have hrdeg : rDeg D + 1 ≤ 3 * B ^ 2 := by
    have hsq : 2 * (D + 1) ^ 2 ≤ 2 * B ^ 2 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2)
    calc rDeg D + 1
        = 2 * (D + 1) ^ 2 + 1 := rfl
      _ ≤ 2 * B ^ 2 + B ^ 2 := Nat.add_le_add hsq (hBpow 2)
      _ = 3 * B ^ 2 := by ring
  refine ⟨hrdeg, ?_⟩
  have hm4 : m + 4 ≤ 3 * B ^ 3 :=
    (show m + 4 ≤ 3 * B by omega).trans (Nat.mul_le_mul_left 3 (hB_le_pow (by decide)))
  have h1 : sPow m s D + m + 4 ≤ 22 * B ^ 3 := by
    calc sPow m s D + m + 4
        = sPow m s D + (m + 4) := by ring
      _ ≤ 19 * B ^ 3 + 3 * B ^ 3 := Nat.add_le_add hspow hm4
      _ = 22 * B ^ 3 := by ring
  calc sCoeff m s D
      = 1 + (rDeg D + 1) * (sPow m s D + m + 4) := rfl
    _ ≤ B ^ 5 + (3 * B ^ 2) * (22 * B ^ 3) :=
        Nat.add_le_add (hBpow 5) (Nat.mul_le_mul hrdeg h1)
    _ = 67 * B ^ 5 := by ring

private theorem root_budget_le {m s D B : ℕ} (hm : m ≤ s + 1) (hB : s + D + 2 = B) :
    sFinal m s D ≤ B ^ 18 := by
  have hB1 : 1 ≤ B := by omega
  have hB2 : 2 ≤ B := by omega
  have hBpow (e : ℕ) : 1 ≤ B ^ e := Nat.one_le_pow e B hB1
  have hB_le_pow {e : ℕ} (he : 1 ≤ e) : B ≤ B ^ e := by
    simpa only [pow_one] using Nat.pow_le_pow_right hB1 he
  obtain ⟨hrdeg, hscoeff⟩ := root_budget_le_sCoeff hm hB
  have hsS : sSum m s D ≤ 141 * B ^ 6 := by
    have h3 : 3 ≤ 3 * B ^ 5 := by simpa using Nat.mul_le_mul_left 3 (hBpow 5)
    have h1 : sCoeff m s D + 3 ≤ 70 * B ^ 5 := by
      calc sCoeff m s D + 3 ≤ 67 * B ^ 5 + 3 * B ^ 5 := Nat.add_le_add hscoeff h3
        _ = 70 * B ^ 5 := by ring
    have hmul : (2 * (D + 1)) * (sCoeff m s D + 3) ≤ (2 * B) * (70 * B ^ 5) :=
      Nat.mul_le_mul (by omega) h1
    calc sSum m s D
        = 1 + (2 * (D + 1)) * (sCoeff m s D + 3) := by unfold sSum; ring
      _ ≤ B ^ 6 + (2 * B) * (70 * B ^ 5) := Nat.add_le_add (hBpow 6) hmul
      _ = 141 * B ^ 6 := by ring
  have hstrunc : sTrunc m s D ≤ 433 * B ^ 8 := by
    have hm3 : 2 * m + 3 ≤ 3 * B ^ 6 :=
      (show 2 * m + 3 ≤ 3 * B by omega).trans (Nat.mul_le_mul_left 3 (hB_le_pow (by decide)))
    have h1 : sSum m s D + 2 * m + 3 ≤ 144 * B ^ 6 := by
      calc sSum m s D + 2 * m + 3
          = sSum m s D + (2 * m + 3) := by ring
        _ ≤ 141 * B ^ 6 + 3 * B ^ 6 := Nat.add_le_add hsS hm3
        _ = 144 * B ^ 6 := by ring
    calc sTrunc m s D
        = 1 + (rDeg D + 1) * (sSum m s D + 2 * m + 3) := rfl
      _ ≤ B ^ 8 + (3 * B ^ 2) * (144 * B ^ 6) :=
          Nat.add_le_add (hBpow 8) (Nat.mul_le_mul hrdeg h1)
      _ = 433 * B ^ 8 := by ring
  have hm2 : 2 * m + 2 ≤ 2 * B ^ 8 :=
    (show 2 * m + 2 ≤ 2 * B by omega).trans (Nat.mul_le_mul_left 2 (hB_le_pow (by decide)))
  have hsfinal : sFinal m s D ≤ 435 * B ^ 8 := by
    calc sFinal m s D
        = sTrunc m s D + (2 * m + 2) := by unfold sFinal; ring
      _ ≤ 433 * B ^ 8 + 2 * B ^ 8 := Nat.add_le_add hstrunc hm2
      _ = 435 * B ^ 8 := by ring
  have h435 : 435 ≤ B ^ 10 :=
    (by decide : 435 ≤ 2 ^ 10).trans (Nat.pow_le_pow_left hB2 10)
  calc sFinal m s D
      ≤ 435 * B ^ 8 := hsfinal
    _ ≤ B ^ 10 * B ^ 8 := Nat.mul_le_mul_right (B ^ 8) h435
    _ = B ^ 18 := by rw [← pow_add]

private theorem hasCircuit_lagrange_sum {K : Type u} [Field K] [CharZero K] {m s D : ℕ}
    {g₀ : MvPolynomial (Fin (m + 1)) K} (hg₀_deg : g₀.totalDegree ≤ D + 1)
    (hg₀_circ : HasCircuit g₀ (sG0 m s D)) :
    let S_poly := ∑ n ∈ range (2 * (D + 1)),
      ((n : K) + 1)⁻¹ • (lastVariableEquiv K m (g₀ ^ (n + 1))).coeff n
    HasCircuit S_poly (sSum m s D) ∧ S_poly.totalDegree ≤ rDeg D := by
  have hcoeff_each : ∀ n ∈ range (2 * (D + 1)),
      HasCircuit ((lastVariableEquiv K m (g₀ ^ (n + 1))).coeff n) (sCoeff m s D) ∧
        ((lastVariableEquiv K m (g₀ ^ (n + 1))).coeff n).totalDegree ≤ rDeg D := by
    intro n hn
    have hn_le : n + 1 ≤ 2 * (D + 1) := mem_range.mp hn
    have hpow_circ : HasCircuit (g₀ ^ (n + 1)) (sPow m s D) := by
      refine (hasCircuit_pow hg₀_circ (n + 1)).mono ?_
      unfold sPow
      exact Nat.add_le_add_left (Nat.mul_le_mul_right (sG0 m s D + 1) hn_le) 1
    have hpow_deg : (g₀ ^ (n + 1)).totalDegree ≤ rDeg D := by
      calc (g₀ ^ (n + 1)).totalDegree
          ≤ (n + 1) * g₀.totalDegree := totalDegree_pow g₀ (n + 1)
        _ ≤ (2 * (D + 1)) * (D + 1) := Nat.mul_le_mul hn_le hg₀_deg
        _ = rDeg D := by unfold rDeg; ring
    have hpow_natDeg : (lastVariableEquiv K m (g₀ ^ (n + 1))).natDegree ≤ rDeg D := by
      rw [natDegree_lastVariableEquiv]
      exact (degreeOf_le_totalDegree _ _).trans hpow_deg
    obtain ⟨hc, hd⟩ := hasCircuit_coeff_lastVariableEquiv hpow_circ hpow_natDeg n
    exact ⟨hc, hd.trans hpow_deg⟩
  refine ⟨hasCircuit_sum_smul (fun n => ((n : K) + 1)⁻¹)
      (fun n => (lastVariableEquiv K m (g₀ ^ (n + 1))).coeff n) (2 * (D + 1))
      (fun n hn => (hcoeff_each n hn).1),
    totalDegree_finsetSum_le fun n hn => (totalDegree_smul_le _ _).trans (hcoeff_each n hn).2⟩

private theorem exists_hasCircuit_of_root_small {K : Type u} [Field K] [CharZero K]
    {m s D : ℕ} (hm : m ≤ s + 1) {Q : MvPolynomial (Fin (m + 1)) K} {g : MvPolynomial (Fin m) K}
    (hQ0 : Q ≠ 0) (hQc : HasCircuit Q s) (hQd : Q.totalDegree ≤ D) (hgd : g.totalDegree ≤ D)
    (hroot : aeval (Fin.lastCases g MvPolynomial.X) Q = 0) :
    HasCircuit g ((s + D + 2) ^ 18) := by
  classical
  obtain ⟨j, x₀, -, hshift_eq⟩ := exists_shift_eq_truncate_sum_of_aeval_lastCases hQ0 hroot
  set α : K := eval x₀ g
  set Q_tay : Polynomial (MvPolynomial (Fin m) K) :=
    Polynomial.taylor (MvPolynomial.C α)
      ((Polynomial.derivative^[j] (lastVariableEquiv K m Q)).map (shift x₀ : _ →ₐ[K] _).toRingHom)
  set c_der : K := constantCoeff (Q_tay.coeff 1)
  obtain ⟨q_der, hq_der_eq, hq_der_deg, hq_der_circ⟩ := hasCircuit_derivLast hQc hQd j
  let u₀ : Fin (m + 1) → K := Fin.lastCases α x₀
  let q_shift : MvPolynomial (Fin (m + 1)) K := shift u₀ q_der
  have hq_shift_eq : lastVariableEquiv K m q_shift = Q_tay := by
    dsimp only [q_shift, u₀]
    rw [lastVariableEquiv_shift, hq_der_eq]
  have hq_shift_deg : q_shift.totalDegree ≤ D := (totalDegree_shift_le u₀ q_der).trans hq_der_deg
  have hq_shift_circ := hq_der_circ.shift u₀
  let g₀ : MvPolynomial (Fin (m + 1)) K := MvPolynomial.X (Fin.last m) - c_der⁻¹ • q_shift
  have hg₀_eq : lastVariableEquiv K m g₀ =
      Polynomial.X - Polynomial.C (MvPolynomial.C c_der⁻¹) * Q_tay := by
    dsimp only [g₀]
    rw [smul_eq_C_mul, map_sub, map_mul, lastVariableEquiv_X_last, lastVariableEquiv_C,
      hq_shift_eq]
  have hg₀_deg : g₀.totalDegree ≤ D + 1 := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_X _).le.trans (Nat.le_add_left 1 D)
    · exact ((totalDegree_smul_le _ _).trans hq_shift_deg).trans (Nat.le_succ D)
  have hg₀_circ : HasCircuit g₀ (sG0 m s D) := by
    unfold sG0
    exact (hasCircuit_sub (HasCircuit.X (Fin.last m))
      (hasCircuit_smul c_der⁻¹ hq_shift_circ)).mono (by omega)
  obtain ⟨hS_circ, hS_deg⟩ := hasCircuit_lagrange_sum hg₀_deg hg₀_circ
  let S_poly := ∑ n ∈ range (2 * (D + 1)),
    ((n : K) + 1)⁻¹ • (lastVariableEquiv K m (g₀ ^ (n + 1))).coeff n
  have hS_eq : S_poly = ∑ n ∈ range (2 * (D + 1)),
      ((n : K) + 1)⁻¹ •
        ((Polynomial.X - Polynomial.C (MvPolynomial.C c_der⁻¹) * Q_tay) ^ (n + 1)).coeff n :=
    sum_congr rfl fun n _ => by rw [map_pow, hg₀_eq]
  have htrunc_circ : HasCircuit (truncateTotalDegree D S_poly) (sTrunc m s D) :=
    hasCircuit_truncateTotalDegree hS_circ hS_deg D
  have hg_recover :
      g = shift (fun i => -x₀ i) (MvPolynomial.C α + truncateTotalDegree D S_poly) := by
    have hshift_g : shift x₀ g = MvPolynomial.C α + truncateTotalDegree D S_poly := by
      rw [hshift_eq D hgd, ← hS_eq]
    rw [← hshift_g, shift_neg_shift]
  have hg_circ : HasCircuit g (sFinal m s D) := by
    rw [hg_recover]
    exact ((HasCircuit.C α).add htrunc_circ).shift (fun i => -x₀ i)
  exact hg_circ.mono (root_budget_le hm rfl)

/-! ### Active-prefix variable reduction and main theorem -/

private theorem eval_eq_of_active_root {K : Type u} [Field K] [Infinite K] {k m : ℕ}
    (S_act : Finset (Fin k)) (iso : Fin m ≃ S_act)
    {Q_small : MvPolynomial (Fin (m + 1)) K} {g : MvPolynomial (Fin k) K}
    (hroot : MvPolynomial.aeval (Fin.lastCases g MvPolynomial.X)
      (MvPolynomial.rename
        (Fin.lastCases (Fin.last k) fun j : Fin m => (iso j).val.castSucc) Q_small) = 0)
    (hdY_pos : 1 ≤ (lastVariableEquiv K m Q_small).natDegree)
    {x : Fin k → K}
    (hx_lead : eval (x ∘ fun j => (iso j).val) (lastVariableEquiv K m Q_small).leadingCoeff ≠ 0) :
    eval x g = eval (x ∘ fun j => (iso j).val)
      (MvPolynomial.aeval (fun i => if hi : i ∈ S_act then MvPolynomial.X (iso.symm ⟨i, hi⟩) else 0)
        g) := by
  classical
  let emb : Fin m → Fin k := fun j => (iso j).val
  let proj : Fin k → MvPolynomial (Fin m) K := fun i =>
    if hi : i ∈ S_act then MvPolynomial.X (iso.symm ⟨i, hi⟩) else 0
  set P_sm : Polynomial (MvPolynomial (Fin m) K) := lastVariableEquiv K m Q_small
  set q_x : Polynomial K := P_sm.map (eval (x ∘ emb))
  have hqx_deg : 1 ≤ q_x.natDegree :=
    hdY_pos.trans (Polynomial.le_natDegree_of_ne_zero
      (by simpa [q_x, Polynomial.coeff_map, Polynomial.coeff_natDegree] using hx_lead))
  let xt (t : K) (i : Fin k) : K := if i ∈ S_act then x i else x i * t
  let lineSub (i : Fin k) : Polynomial K :=
    if i ∈ S_act then Polynomial.C (x i) else Polynomial.C (x i) * Polynomial.X
  let g_line : Polynomial K := MvPolynomial.aeval lineSub g
  have hg_line_eval (t : K) : g_line.eval t = eval (xt t) g := by
    dsimp only [g_line]
    rw [eval_polynomial_aeval]
    exact congrArg (fun f => eval f g) (funext fun i => by
      dsimp only [lineSub, xt]
      split_ifs <;> simp)
  have hcomp_zero : q_x.comp g_line = 0 := by
    refine Polynomial.zero_of_eval_zero _ fun t => ?_
    have hev : q_x.eval (eval (xt t) g) =
        eval (x ∘ emb) (P_sm.eval (MvPolynomial.C (eval (xt t) g))) := by
      rw [Polynomial.eval_map, ← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id, eval_C]
    rw [Polynomial.eval_comp, hg_line_eval t, hev, eval_lastVariableEquiv, ← aeval_eq_eval,
      comp_aeval_apply]
    have hev0 := congrArg (MvPolynomial.aeval (xt t)) hroot
    rw [map_zero, aeval_rename, comp_aeval_apply] at hev0
    refine Eq.trans ?_ hev0
    exact congrArg (fun f => MvPolynomial.aeval f Q_small) (funext fun u => by
      refine Fin.lastCases ?_ (fun j => ?_) u
      · simp [aeval_eq_eval]
      · simp [xt, emb, (iso j).property])
  have hg_deg0 : g_line.natDegree = 0 := by
    by_contra hpos
    have hmul_deg : 1 ≤ (q_x.comp g_line).natDegree := by
      rw [Polynomial.natDegree_comp]
      exact Nat.mul_le_mul hqx_deg (Nat.pos_of_ne_zero hpos)
    rw [hcomp_zero, Polynomial.natDegree_zero] at hmul_deg
    omega
  have hev10 : eval (xt 1) g = eval (xt 0) g := by
    rw [← hg_line_eval 1, ← hg_line_eval 0, Polynomial.eq_C_of_natDegree_eq_zero hg_deg0,
      Polynomial.eval_C, Polynomial.eval_C]
  have hxt1 : xt 1 = x := funext fun i => by dsimp only [xt]; split_ifs <;> simp
  have hxt0 : eval (xt 0) g = eval (x ∘ emb) (MvPolynomial.aeval proj g) := by
    rw [← aeval_eq_eval, ← aeval_eq_eval, comp_aeval_apply]
    exact congrArg (fun f => MvPolynomial.aeval f g) (funext fun i => by
      dsimp only [proj, xt]
      by_cases hi : i ∈ S_act
      · simp only [hi, ↓reduceDIte, aeval_X, Function.comp_apply]
        exact (congrArg (fun p : S_act => x p.val) (iso.apply_symm_apply ⟨i, hi⟩)).symm
      · simp [hi])
  rwa [hxt1, hxt0] at hev10

private theorem root_eq_rename_active {K : Type u} [Field K] [Infinite K] {k m : ℕ}
    (S_act : Finset (Fin k)) (iso : Fin m ≃ S_act)
    {Q_small : MvPolynomial (Fin (m + 1)) K} (hQ_ne : Q_small ≠ 0)
    {g : MvPolynomial (Fin k) K}
    (hroot : MvPolynomial.aeval (Fin.lastCases g MvPolynomial.X)
      (MvPolynomial.rename
        (Fin.lastCases (Fin.last k) fun j : Fin m => (iso j).val.castSucc) Q_small) = 0) :
    let emb : Fin m → Fin k := fun j => (iso j).val
    let proj : Fin k → MvPolynomial (Fin m) K := fun i =>
      if hi : i ∈ S_act then MvPolynomial.X (iso.symm ⟨i, hi⟩) else 0
    g = MvPolynomial.rename emb (MvPolynomial.aeval proj g) := by
  classical
  intro emb proj
  have hproj_emb (j : Fin m) : proj (emb j) = MvPolynomial.X j := by
    simp only [proj, emb, (iso j).property, ↓reduceDIte]
    exact congrArg MvPolynomial.X (iso.symm_apply_apply j)
  set P_sm : Polynomial (MvPolynomial (Fin m) K) := lastVariableEquiv K m Q_small
  have hP_sm_ne : P_sm ≠ 0 := fun h =>
    hQ_ne ((lastVariableEquiv K m).injective (h.trans (map_zero _).symm))
  have hP_sm_root : P_sm.eval (MvPolynomial.aeval proj g) = 0 := by
    have h0 := congrArg (MvPolynomial.aeval proj) hroot
    rw [map_zero, aeval_rename, comp_aeval_apply] at h0
    rw [eval_lastVariableEquiv]
    refine Eq.trans ?_ h0
    exact congrArg (fun f => MvPolynomial.aeval f Q_small) (funext fun u => by
      refine Fin.lastCases ?_ (fun j => ?_) u
      · simp only [Function.comp_apply, Fin.lastCases_last]
      · simp only [Function.comp_apply, Fin.lastCases_castSucc, aeval_X]
        exact (hproj_emb j).symm)
  have hdY_pos : 1 ≤ P_sm.natDegree := by
    by_contra h0
    have hC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : P_sm.natDegree = 0)
    rw [hC, Polynomial.eval_C] at hP_sm_root
    exact hP_sm_ne (hC.trans (by rw [hP_sm_root, map_zero]))
  have hren_lead_ne : MvPolynomial.rename emb P_sm.leadingCoeff ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.aeval proj) h0
    rw [map_zero, aeval_rename, show proj ∘ emb = MvPolynomial.X from funext hproj_emb,
      aeval_X_left_apply] at h1
    exact Polynomial.leadingCoeff_ne_zero.mpr hP_sm_ne h1
  have hprod_zero :
      MvPolynomial.rename emb P_sm.leadingCoeff *
        (g - MvPolynomial.rename emb (MvPolynomial.aeval proj g)) = 0 := by
    rw [MvPolynomial.funext_iff]
    intro x
    rw [map_zero, eval_mul, eval_sub, eval_rename]
    by_cases hx_lead : eval (x ∘ emb) P_sm.leadingCoeff = 0
    · rw [hx_lead, zero_mul]
    · rw [eval_rename, eval_eq_of_active_root S_act iso hroot hdY_pos hx_lead, sub_self, mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod_zero).resolve_left hren_lead_ne)

private theorem totalDegree_le_of_rename_active {K : Type u} [Field K] {k m : ℕ}
    (S_act : Finset (Fin k)) (iso : Fin m ≃ S_act)
    {Q_small : MvPolynomial (Fin (m + 1)) K} {Q : MvPolynomial (Fin (k + 1)) K}
    (hrename : MvPolynomial.rename
      (Fin.lastCases (Fin.last k) fun j : Fin m => (iso j).val.castSucc) Q_small = Q) :
    Q_small.totalDegree ≤ Q.totalDegree := by
  classical
  let projAll : Fin (k + 1) → MvPolynomial (Fin (m + 1)) K :=
    Fin.lastCases (MvPolynomial.X (Fin.last m)) fun i =>
      if hi : i ∈ S_act then MvPolynomial.X (iso.symm ⟨i, hi⟩).castSucc else 0
  have hretr : MvPolynomial.aeval projAll Q = Q_small := by
    rw [← hrename, aeval_rename]
    have hfun : projAll ∘ (Fin.lastCases (Fin.last k) fun j : Fin m => (iso j).val.castSucc) =
        MvPolynomial.X := funext fun u => by
      refine Fin.lastCases (by simp [projAll]) (fun j => ?_) u
      simp only [Function.comp_apply, Fin.lastCases_castSucc, projAll,
        (iso j).property, ↓reduceDIte]
      congr 2
      exact iso.symm_apply_apply j
    rw [hfun, aeval_X_left_apply]
  rw [← hretr]
  refine totalDegree_aeval_le (fun v => ?_) Q
  refine Fin.lastCases (by simp [projAll]) (fun i => ?_) v
  dsimp only [projAll]
  rw [Fin.lastCases_castSucc]
  split_ifs
  · exact (totalDegree_X _).le
  · simp

private theorem exists_active_circuit_restriction {K : Type u} [Field K] {k s D : ℕ}
    {Q : MvPolynomial (Fin (k + 1)) K} (hQc : HasCircuit Q s) (hQd : Q.totalDegree ≤ D) :
    ∃ (S_act : Finset (Fin k)) (m : ℕ) (iso : Fin m ≃ S_act)
      (Q_small : MvPolynomial (Fin (m + 1)) K),
      m ≤ s + 1 ∧ HasCircuit Q_small s ∧ Q_small.totalDegree ≤ D ∧
      MvPolynomial.rename
        (Fin.lastCases (Fin.last k) fun j : Fin m => (iso j).val.castSucc) Q_small = Q := by
  classical
  obtain ⟨c, hc_poly, hc_size⟩ := hQc
  have hsup_card : c.inputSupport.card ≤ s + 1 := by
    have h := c.card_inputSupport_le_size c.fanInAtMost_two_arith
    omega
  let S_act : Finset (Fin k) := univ.filter (fun i : Fin k => i.castSucc ∈ c.inputSupport)
  let m : ℕ := S_act.card
  have hm_le : m ≤ s + 1 := by
    have hinj :
        (S_act.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩).card ≤ c.inputSupport.card := by
      refine card_le_card fun v hv => ?_
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hv
      exact (mem_filter.mp hi).2
    rw [card_map] at hinj
    exact hinj.trans hsup_card
  let iso : Fin m ≃ S_act := (S_act.orderIsoOfFin rfl).toEquiv
  let liftEmb : Fin (m + 1) → Fin (k + 1) :=
    Fin.lastCases (Fin.last k) fun j => (iso j).val.castSucc
  let wireMap : Fin (k + 1) → Fin (m + 1) :=
    Fin.lastCases (Fin.last m) fun i =>
      if hi : i ∈ S_act then (iso.symm ⟨i, hi⟩).castSucc else Fin.last m
  let c_small : Circuit (arithSignature K) (m + 1) 1 :=
    c.comp (Circuit.wiring (arithSignature K) wireMap)
  let Q_small : MvPolynomial (Fin (m + 1)) K := c_small.polynomial 0
  have hrename_Q : MvPolynomial.rename liftEmb Q_small = Q := by
    rw [rename_eq_aeval]
    dsimp only [Q_small]
    rw [c_small.aeval_polynomial_mvPolynomial]
    simp only [c_small, Circuit.eval_comp, Circuit.eval_wiring]
    have hagree : ∀ v ∈ c.inputSupport,
        (MvPolynomial.X ∘ liftEmb) (wireMap v) =
          (MvPolynomial.X v : MvPolynomial (Fin (k + 1)) K) := by
      intro v
      refine Fin.lastCases (fun _ => by simp [wireMap, liftEmb]) (fun i hv => ?_) v
      have hi : i ∈ S_act := mem_filter.mpr ⟨mem_univ i, hv⟩
      simp only [Function.comp_apply, wireMap, Fin.lastCases_castSucc, hi, ↓reduceDIte, liftEmb]
      congr 2
      exact congrArg Subtype.val (iso.apply_symm_apply ⟨i, hi⟩)
    exact (congrFun (c.dependsOn_eval (arithInterpretationWith K MvPolynomial.C) hagree) 0).trans
      hc_poly
  exact ⟨S_act, m, iso, Q_small, hm_le,
    ⟨c_small, rfl, by simp only [c_small, Circuit.size_comp, Circuit.size_wiring]; omega⟩,
    (totalDegree_le_of_rename_active S_act iso hrename_Q).trans hQd, hrename_Q⟩

/-- **Arithmetic circuits for polynomial roots in characteristic zero**
(polynomial-root case of [Kaltofen1989; Burgisser2000]; explicit variable-free bound original).
Over a field `K` of characteristic zero, if a nonzero polynomial `Q : MvPolynomial (Fin (k + 1)) K`
of total degree at most `D` has an arithmetic circuit of size at most `s`, and
`g : MvPolynomial (Fin k) K` satisfies `aeval (Fin.lastCases g X) Q = 0`, then `g` has an
arithmetic circuit of size at most `(s + D + 2) ^ 18`, independently of `k`. -/
theorem exists_circuit_of_root {K : Type u} [Field K] [CharZero K] {k s D : ℕ}
    {Q : MvPolynomial (Fin (k + 1)) K} (hQ0 : Q ≠ 0) (hQc : HasCircuit Q s)
    (hQd : Q.totalDegree ≤ D) {g : MvPolynomial (Fin k) K}
    (hroot : MvPolynomial.aeval (Fin.lastCases g MvPolynomial.X) Q = 0) :
    HasCircuit g ((s + D + 2) ^ 18) := by
  classical
  have hgd : g.totalDegree ≤ D := (totalDegree_root_le hQ0 hroot).trans hQd
  obtain ⟨S_act, m, iso, Q_small, hm_le, hQc_small, hQ_small_deg, hrename_Q⟩ :=
    exists_active_circuit_restriction hQc hQd
  let emb (j : Fin m) : Fin k := (iso j).val
  let liftEmb : Fin (m + 1) → Fin (k + 1) :=
    Fin.lastCases (Fin.last k) fun j => (emb j).castSucc
  have hQ_small_ne : Q_small ≠ 0 := fun h0 => hQ0 (by rw [← hrename_Q, h0, map_zero])
  let projPrefix : Fin k → MvPolynomial (Fin m) K := fun i =>
    if hi : i ∈ S_act then MvPolynomial.X (iso.symm ⟨i, hi⟩) else 0
  have hproj_emb (j : Fin m) : projPrefix (emb j) = MvPolynomial.X j := by
    simp only [projPrefix, emb, (iso j).property, ↓reduceDIte]
    exact congrArg MvPolynomial.X (iso.symm_apply_apply j)
  let g_small : MvPolynomial (Fin m) K := MvPolynomial.aeval projPrefix g
  have hg_small_deg : g_small.totalDegree ≤ D := by
    refine (totalDegree_aeval_le (fun i => ?_) g).trans hgd
    dsimp only [projPrefix]
    split_ifs
    · exact (totalDegree_X _).le
    · simp
  have hroot_small : MvPolynomial.aeval (Fin.lastCases g_small MvPolynomial.X) Q_small = 0 := by
    have h0 := congrArg (MvPolynomial.aeval projPrefix) hroot
    rw [map_zero, ← hrename_Q, aeval_rename, comp_aeval_apply] at h0
    have hfun : (fun u : Fin (m + 1) =>
        MvPolynomial.aeval projPrefix ((Fin.lastCases g MvPolynomial.X ∘ liftEmb) u)) =
          Fin.lastCases g_small MvPolynomial.X := funext fun u => by
      refine Fin.lastCases (by simp [liftEmb, g_small]) (fun j => ?_) u
      simp [liftEmb, hproj_emb j]
    rwa [hfun] at h0
  have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  have hg_eq : g = MvPolynomial.rename emb g_small :=
    root_eq_rename_active S_act iso hQ_small_ne (hrename_Q.symm ▸ hroot)
  rw [hg_eq]
  exact (exists_hasCircuit_of_root_small hm_le hQ_small_ne hQc_small hQ_small_deg hg_small_deg
    hroot_small).rename emb

end Cslib.Circuits.Arithmetic
