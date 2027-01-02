/-
Copyright (c) 2027 Anthropic, PBC, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordEquations.Basic
public import CslibFrontier.Computability.WordEquations.Descent
public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic systems define multiplication

This is Definition 5.1 and Proposition 5.2 of [AnthropicCryptoNotes2026WordEquations], and is
still about numbers only. An *arithmetic system* defines a relation between natural numbers from
linear equations, divisibility and admissibility of affine expressions, by conjunction and by
projecting away an unknown (`Arithmetic`). Such systems define the relation `Bound`, hence large
squares (Lemma 5.4), hence all squares, hence products (`Arithmetic.product`), hence the zeros of
a polynomial (`Arithmetic.zeros`, Proposition 5.2 without its algorithm).

## Main definitions

* `Cslib.WordEquations.Affine`: a function given by an affine form with integer coefficients.
* `Cslib.WordEquations.Divides`: the divisibility condition `1 ≤ u ∧ 0 ≤ v ∧ u ∣ v`.
* `Cslib.WordEquations.Arithmetic`: the relations that arithmetic systems define
  (Definition 5.1).

## Main results

* `Cslib.WordEquations.Arithmetic.product`: an arithmetic system defines multiplication.
* `Cslib.WordEquations.Arithmetic.zeros`: an arithmetic system defines the zeros of a polynomial
  (Proposition 5.2).

## References

* [Anthropic, *Word equations with length constraints are undecidable*, note 000192 of
  crypto-notes][AnthropicCryptoNotes2026WordEquations], Section 5
-/

public section

namespace Cslib.WordEquations

/-! ### Affine functions -/

/-- The function `f` is given by an affine form with integer coefficients. -/
@[expose] def Affine {ι : Type*} (f : (ι → ℕ) → ℤ) : Prop :=
  ∃ F : AffineForm ι, ∀ x, F.eval x = f x

namespace Affine

variable {ι κ : Type*} {f g : (ι → ℕ) → ℤ}

theorem unknown (i : ι) : Affine fun x => x i := ⟨.unknown i, by simp⟩

theorem const (c : ℤ) : Affine fun _ : ι → ℕ => c := ⟨⟨[], c⟩, by simp⟩

theorem rename (hf : Affine f) (φ : ι → κ) : Affine fun x => f fun i => x (φ i) :=
  let ⟨F, hF⟩ := hf
  ⟨F.rename φ, by simp [hF]⟩

theorem sub : Affine f → Affine g → Affine fun x => f x - g x
  | ⟨F, hF⟩, ⟨G, hG⟩ => ⟨F.sub G, by simp [hF, hG]⟩

theorem add (hf : Affine f) (hg : Affine g) : Affine fun x => f x + g x := by
  simpa using hf.sub ((const 0).sub hg)

theorem const_mul (c : ℤ) (hf : Affine f) : Affine fun x => c * f x := by
  induction c using Int.induction_on with
  | zero => simpa using const 0
  | succ n ih => simpa [add_mul] using ih.add hf
  | pred n ih => simpa [sub_mul] using ih.sub hf

end Affine

/-- Proves that a function is affine from its shape, and from the given facts. -/
scoped macro "affine" "[" hs:term,* "]" : tactic =>
  `(tactic| repeat' with_reducible first
    | exact Affine.unknown _ | exact Affine.const _ $[| exact $hs]* $[| exact Affine.rename $hs _]*
    | refine Affine.add ?_ ?_ | refine Affine.sub ?_ ?_ | refine Affine.const_mul _ ?_)

/-! ### Arithmetic systems -/

/-- A condition of divisibility. -/
@[expose] def Divides (u v : ℤ) : Prop := 1 ≤ u ∧ 0 ≤ v ∧ u ∣ v

/-- **Definition 5.1.** The relations between natural numbers `ξ i` that arithmetic systems
define. They are built from three kinds of condition on affine forms, by conjunction and by
projecting away an unknown. -/
inductive Arithmetic : {ι : Type} → ((ι → ℕ) → Prop) → Prop
  | eq {ι} {f g : (ι → ℕ) → ℤ} : Affine f → Affine g → Arithmetic fun ξ => f ξ = g ξ
  | divides {ι} {u v : (ι → ℕ) → ℤ} :
    Affine u → Affine v → Arithmetic fun ξ => Divides (u ξ) (v ξ)
  | admissible {ι} {m : (ι → ℕ) → ℤ} {P : (ι → ℕ) → Triple} :
    Affine m → (∀ i, Affine fun ξ => P ξ i) → Arithmetic fun ξ => Admissible (m ξ) (P ξ)
  | and {ι} {R R' : (ι → ℕ) → Prop} :
    Arithmetic R → Arithmetic R' → Arithmetic fun ξ => R ξ ∧ R' ξ
  | project {ι} {R : (ι → ℕ) → ℕ → Prop} :
    (Arithmetic fun ξ : ι ⊕ Unit → ℕ => R (fun i => ξ (.inl i)) (ξ (.inr ()))) →
      Arithmetic fun ξ => ∃ n, R ξ n

namespace Arithmetic

variable {ι : Type} {R R' : (ι → ℕ) → Prop} {m u v w : (ι → ℕ) → ℤ}

theorem congr (h : Arithmetic R) (iff : ∀ ξ, R' ξ ↔ R ξ) : Arithmetic R' :=
  (funext fun ξ => propext (iff ξ) : R' = R) ▸ h

/-- A finite conjunction. -/
private theorem forall_lt {R : ℕ → (ι → ℕ) → Prop} (n : ℕ) (h : ∀ j, Arithmetic (R j)) :
    Arithmetic fun ξ => ∀ j < n, R j ξ := by
  induction n with
  | zero => exact (eq (.const 0) (.const 0)).congr (by simp)
  | succ n ih => exact (ih.and (h n)).congr fun _ => Nat.forall_lt_succ_right

/-- An inequality is an equation with a new unknown. -/
private theorem le (hu : Affine u) (hv : Affine v) : Arithmetic fun ξ => u ξ ≤ v ξ := by
  have : Arithmetic fun ξ => ∃ n : ℕ, u ξ + n = v ξ :=
    project (eq (by affine [hu]) (by affine [hv]))
  exact this.congr fun _ => ⟨Int.le.dest, fun ⟨_, _⟩ => by omega⟩

private theorem linked {P : (ι → ℕ) → Triple} (hm : Affine m) (hP : ∀ i, Affine fun ξ => P ξ i) :
    Arithmetic fun ξ => Linked (Admissible (m ξ)) (P ξ) := by
  refine (admissible hm hP).and ((admissible hm fun i => ?_).and (admissible hm fun i => ?_)) <;>
    fin_cases i <;>
    simp only [link₁_eq, link₂_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    affine [hP _]

private theorem bound (hu : Affine u) (hv : Affine v) : Arithmetic fun ξ => Bound (u ξ) (v ξ) := by
  refine project <| project <| project <| and (le ?_ ?_) <|
    forall_lt 3 fun j => linked ?_ fun i => ?entry
  case entry => exact .add (by fin_cases i <;> exact .unknown _) (.const _)
  affine [hu, hv]

/-- Squares of numbers from `K` on, by Lemma 5.4. -/
private theorem large_square (hu : Affine u) (hv : Affine v) (large : ∀ ξ, K ≤ u ξ)
    (nonneg : ∀ ξ, 0 ≤ v ξ) : Arithmetic fun ξ => v ξ = u ξ ^ 2 := by
  have : Arithmetic fun ξ => Bound (u ξ) (v ξ) ∧
      ∀ j : ℕ, j < 4 → Divides (u ξ + j) (v ξ + j * u ξ) :=
    (bound hu hv).and (forall_lt 4 fun j => divides (by affine [hu]) (by affine [hu, hv]))
  refine this.congr fun ξ => (eq_sq_iff (large ξ) (nonneg ξ)).trans
    (and_congr_right' (forall₂_congr fun j _ => ?_))
  have : 1 ≤ u ξ := le_trans (by decide) (large ξ)
  have : 0 ≤ v ξ + j * u ξ := add_nonneg (nonneg ξ) (mul_nonneg (by omega) (by omega))
  exact ⟨fun h => ⟨by omega, this, h⟩, fun h => h.2.2⟩

/-- Any square is half the second difference of three large squares. -/
private theorem square (hu : Affine u) (hv : Affine v) (nonneg : ∀ ξ, 0 ≤ u ξ) :
    Arithmetic fun ξ => v ξ = u ξ ^ 2 := by
  have : Arithmetic fun ξ => ∃ a b c : ℕ, (a : ℤ) = K ^ 2 ∧ b = (K + u ξ) ^ 2 ∧
      c = (K + 2 * u ξ) ^ 2 ∧ 2 * v ξ = c - 2 * b + a := by
    refine project <| project <| project <| and (large_square ?_ ?_ ?_ ?_) <|
      and (large_square ?_ ?_ ?_ ?_) <| and (large_square ?_ ?_ ?_ ?_) (eq ?_ ?_)
    all_goals affine [hu, hv]
    all_goals simp [nonneg]
  refine this.congr fun ξ => ⟨fun h => ?_, fun ⟨a, b, c, ha, hb, hc, h⟩ => by linarith⟩
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (nonneg ξ)
  rw [h, hn]
  exact ⟨K ^ 2, (K + n) ^ 2, (K + 2 * n) ^ 2, by simp, by simp, by simp, by push_cast; ring⟩

/-- **An arithmetic system defines multiplication**, because `2uv = (u + v)² − u² − v²`. -/
theorem product (u v w : ι) : Arithmetic fun ξ : ι → ℕ => ξ w = ξ u * ξ v := by
  have : Arithmetic fun ξ : ι → ℕ => ∃ a b c : ℕ, (a : ℤ) = ξ u ^ 2 ∧ (b : ℤ) = ξ v ^ 2 ∧
      (c : ℤ) = (ξ u + ξ v) ^ 2 ∧ 2 * (ξ w : ℤ) = c - a - b := by
    refine project <| project <| project <| and (square ?_ ?_ ?_) <| and (square ?_ ?_ ?_) <|
      and (square ?_ ?_ ?_) (eq ?_ ?_)
    all_goals affine []
    all_goals exact fun _ => by omega
  refine this.congr fun ξ => ⟨fun h => ?_,
    fun ⟨a, b, c, ha, hb, hc, h⟩ => Int.ofNat_inj.1 (by push_cast; linarith)⟩
  exact ⟨ξ u ^ 2, ξ v ^ 2, (ξ u + ξ v) ^ 2, by simp, by simp, by simp, by push_cast [h]; ring⟩

/-! ### Polynomials -/

/-- Arithmetic systems express that an affine form has the value of `F` at some of the
unknowns. -/
private def Evaluates {d : ℕ} (F : (Fin d → ℕ) → ℤ) : Prop :=
  ∀ (ι : Type) (x : Fin d → ι) (v : (ι → ℕ) → ℤ), Affine v →
    Arithmetic fun ξ => v ξ = F fun i => ξ (x i)

section

variable {d : ℕ} {F G : (Fin d → ℕ) → ℤ}

/-- An integer is a difference of two unknowns. -/
private theorem exists_difference (z : ℤ) : ∃ p n : ℕ, (p : ℤ) - n = z :=
  ⟨z.toNat, (-z).toNat, by omega⟩

private theorem Evaluates.add (hF : Evaluates F) (hG : Evaluates G) :
    Evaluates fun ξ => F ξ + G ξ := by
  intro ι x v hv
  beta_reduce
  have : Arithmetic fun ξ => ∃ p n : ℕ, ((p : ℤ) - n = F fun i => ξ (x i)) ∧
      v ξ - (p - n) = G fun i => ξ (x i) := by
    refine project <| project <| and (hF _ (fun i => Sum.inl (Sum.inl (x i))) _ ?_)
      (hG _ (fun i => Sum.inl (Sum.inl (x i))) _ ?_)
    affine [hv]
  refine this.congr fun ξ => ⟨fun h => ?_, fun ⟨p, n, hF, hG⟩ => by omega⟩
  obtain ⟨p, n, value⟩ := exists_difference (F fun i => ξ (x i))
  exact ⟨p, n, value, by omega⟩

private theorem Evaluates.mul_unknown (hF : Evaluates F) (k : Fin d) :
    Evaluates fun ξ => F ξ * ξ k := by
  intro ι x v hv
  beta_reduce
  have : Arithmetic fun ξ => ∃ p n a b : ℕ, ((p : ℤ) - n = F fun i => ξ (x i)) ∧
      a = p * ξ (x k) ∧ b = n * ξ (x k) ∧ v ξ = a - b := by
    refine project <| project <| project <| project <|
      and (hF _ (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (x i))))) _ ?_) <|
      and (product ..) <| and (product ..) (eq ?_ ?_)
    affine [hv]
  refine this.congr fun ξ => ⟨fun h => ?_, fun ⟨p, n, a, b, hF, ha, hb, h⟩ => by
    rw [h, ha, hb, ← hF]; push_cast; ring⟩
  obtain ⟨p, n, value⟩ := exists_difference (F fun i => ξ (x i))
  exact ⟨p, n, _, _, value, rfl, rfl, by rw [h, ← value]; push_cast; ring⟩

private theorem evaluates_polynomial (f : MvPolynomial (Fin d) ℤ) :
    Evaluates fun ξ => f.eval fun i => (ξ i : ℤ) := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C, Evaluates] using fun _ _ _ hv => eq hv (.const a)
  | add f g hf hg => simpa only [map_add] using hf.add hg
  | mul_X f k hf => simpa only [map_mul, MvPolynomial.eval_X] using hf.mul_unknown k

/-- **Proposition 5.2**, without its algorithm: an arithmetic system defines the zeros of a
polynomial. -/
theorem zeros (f : MvPolynomial (Fin d) ℤ) :
    Arithmetic fun ξ : Fin d → ℕ => f.eval (fun i => (ξ i : ℤ)) = 0 :=
  (evaluates_polynomial f _ id _ (.const 0)).congr fun _ => eq_comm

end

end Arithmetic

end Cslib.WordEquations
