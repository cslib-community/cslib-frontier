/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.FirstOrder
public import CslibFrontier.Computability.Circuit.Boolean.Nondeterminism
public import CslibFrontier.Logics.SecondOrder.Existential

/-!
# Existential second-order sentences as nondeterministic circuits of constant depth

An existential second-order sentence chooses relations and then checks a first-order sentence. On a
universe of `n` elements, a relation of arity `a` is a table of `n ^ a` bits, and the first-order
check is a formula of constant depth and polynomial size. So the whole sentence is one such formula
with nondeterministic input bits (`Cslib.Circuits.Boolean.existsGuess`), and the arities of the
relation variables determine their number, `∑ i, n ^ Φ.arity i`.

As for first-order sentences, a wiring `Atom L n → Fin N ⊕ Bool` says which atomic facts are read
from the `N` ordinary input bits and which are constants
(`Cslib.Circuits.Boolean.ModelChecking.SpecMatches`). The language may have function symbols. Their
interpretation is fixed, so a term with given values of its variables names a fixed element, and
the compiler `Cslib.Circuits.Boolean.ModelChecking.toUnbounded` for relational languages needs a
change only at the atomic formulas.

## Main results

* `Cslib.Circuits.Boolean.ModelChecking.exists_formula_existsGuess_iff_realize`: existential
  second-order sentences are decided by nondeterministic formulas of constant depth and polynomial
  size, with one guessed bit for each relation variable and each tuple of its arity.

## References

* [R. Fagin, *Generalized first-order spectra and polynomial-time recognizable sets*][Fagin1974]
* [N. Immerman, *Descriptive Complexity*][Immerman1999]
-/

public section

namespace Cslib.Circuits.Boolean.ModelChecking

open FirstOrder FirstOrder.Language
open Cslib.BitString Cslib.Logic Cslib.Logic.FO

variable {L : Language} {n N : ℕ}

/-- First-order formulas as formulas of constant depth, when the functions `g` of the structures
are fixed: the terms of an atomic formula then name fixed elements. -/
private theorem exists_formula_iff_realize (spec : Atom L n → Fin N ⊕ Bool)
    (g : ∀ l, L.Functions l → (Fin l → Fin n) → Fin n) {k : ℕ} (φ : L.BoundedFormula Empty k)
    (xs : Fin k → Fin n) :
    ∃ F : Circuits.Formula Unbounded.signature N,
      F.depth ≤ foDepth φ ∧ F.size ≤ foSize φ * (n + 2) ^ foSize φ ∧
      ∀ (x : BitString N) [L.Structure (Fin n)], SpecMatches spec x →
        (∀ l (f : L.Functions l), Structure.funMap f = g l f) →
        (F.eval Unbounded.interpretation x = true ↔ φ.Realize Empty.elim xs) := by
  let val {m} (t : L.Term (Empty ⊕ Fin m)) (xs : Fin m → Fin n) : Fin n :=
    letI : L.Structure (Fin n) := ⟨fun {l} => g l, fun _ _ => False⟩
    t.realize (Sum.elim Empty.elim xs)
  have hval {m} (t : L.Term (Empty ⊕ Fin m)) (xs : Fin m → Fin n) [L.Structure (Fin n)]
      (hg : ∀ l (f : L.Functions l), Structure.funMap f = g l f) :
      t.realize (Sum.elim Empty.elim xs) = val t xs := by
    induction t with
    | var => rfl
    | func f ts ih => exact (congrArg _ (funext ih)).trans (congrFun (hg _ f) _)
  induction φ with
  | falsum => exact ⟨constUnbounded false, by simp [foDepth], by simp [foSize], fun _ _ _ _ => by
      simp [BoundedFormula.Realize]⟩
  | equal t₁ t₂ =>
    exact ⟨constUnbounded (decide (val t₁ xs = val t₂ xs)), by simp [foDepth], by simp [foSize],
      fun _ _ _ hg => by simp [BoundedFormula.Realize, hval _ _ hg]⟩
  | rel R ts =>
    obtain ⟨w, hw⟩ : ∃ w, spec ⟨⟨_, R⟩, fun i => val (ts i) xs⟩ = w := ⟨_, rfl⟩
    refine ⟨w.elim .input constUnbounded, by cases w <;> simp [foDepth],
      by cases w <;> simp [foSize], fun x _ hs hg => ?_⟩
    simp only [BoundedFormula.Realize, hval _ _ hg, hs R, hw]
    cases w <;> simp
  | imp φ ψ ihφ ihψ =>
    obtain ⟨A, hAd, hAs, hA⟩ := ihφ xs
    obtain ⟨B, hBd, hBs, hB⟩ := ihψ xs
    exact ⟨_, depth_imp_le hAd hBd, size_imp_le hAs hBs, fun x _ hs hg =>
      (eval_imp_iff A B x).trans (imp_congr (hA x hs hg) (hB x hs hg))⟩
  | all φ ih =>
    choose A hAd hAs hA using fun a => ih (Fin.snoc xs a)
    exact ⟨_, depth_all_le hAd, size_all_le (foSize_pos φ) hAs, fun x _ hs hg =>
      (eval_all_iff A x).trans (forall_congr' fun a => hA a x hs hg)⟩

/-- **Existential second-order sentences are decided by nondeterministic formulas of constant
depth.** Let the wiring `spec` read the relations of a structure on `Fin n` from `N` input bits or
from constants, and let `g` be its functions. Then some unbounded fan-in formula with these `N`
inputs and `∑ i, n ^ Φ.arity i` guessed bits, one for each relation variable `i` of `Φ` and each
tuple of its arity, is true for some guess exactly when `Φ` holds. Its depth is bounded
independently of `n`, and its size is polynomial in `n`. -/
theorem exists_formula_existsGuess_iff_realize (Φ : ESO.Sentence L) [Fintype Φ.Var]
    (spec : Atom L n → Fin N ⊕ Bool) (g : ∀ l, L.Functions l → (Fin l → Fin n) → Fin n) :
    ∃ F : Circuits.Formula Unbounded.signature (N + ∑ i, n ^ Φ.arity i),
      F.depth ≤ foDepth Φ.matrix ∧
      F.size ≤ foSize Φ.matrix * (n + 2) ^ foSize Φ.matrix ∧
      ∀ (x : BitString N) [L.Structure (Fin n)], SpecMatches spec x →
        (∀ l (f : L.Functions l), Structure.funMap f = g l f) →
        (existsGuess (F.eval Unbounded.interpretation) x = true ↔ Φ.Realize (Fin n)) := by
  classical
  let e : (Σ i, Fin (Φ.arity i) → Fin n) ≃ Fin (∑ i, n ^ Φ.arity i) :=
    Fintype.equivFinOfCardEq (by simp)
  let specE : Atom (L.sum (ESO.varLanguage Φ.arity)) n → Fin (N + ∑ i, n ^ Φ.arity i) ⊕ Bool
    | ⟨⟨l, .inl Q⟩, t⟩ => (spec ⟨⟨l, Q⟩, t⟩).map (Fin.castAdd _) id
    | ⟨⟨_, .inr q⟩, t⟩ => .inl (Fin.natAdd N (e ⟨q.val, t ∘ Fin.cast q.property⟩))
  obtain ⟨F, hFd, hFs, hF⟩ := exists_formula_iff_realize specE
    (fun l => Sum.elim (g l) fun f => isEmptyElim f) Φ.matrix Fin.elim0
  refine ⟨F, hFd, hFs, fun x _ hspec hg => ?_⟩
  -- A guess `y` is the same as the relations `R` with the truth tables in `y`.
  have heval (y) (R : ∀ i, Set (Fin (Φ.arity i) → Fin n))
      (hR : ∀ i t, y (e ⟨i, t⟩) = true ↔ t ∈ R i) :
      F.eval Unbounded.interpretation (Fin.append x y) = true ↔
        letI := ESO.varLanguage.structure R; Fin n ⊨ Φ.matrix := by
    let := ESO.varLanguage.structure R
    refine (hF _ (fun {l} Q t => ?_) fun l f => ?_).trans ?_
    · cases Q with
      | inl Q =>
        refine (hspec Q t).trans ?_
        simp only [specE]
        cases spec ⟨⟨l, Q⟩, t⟩ <;> simp
      | inr q =>
        change t ∘ Fin.cast q.property ∈ R q.val ↔ Fin.append x y (Fin.natAdd N _) = true
        rw [Fin.append_right, hR]
    · exact f.casesOn (hg l) fun f => isEmptyElim f
    · exact iff_of_eq (congrArg₂ (BoundedFormula.Realize (M := Fin n) Φ.matrix)
        (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  rw [existsGuess, decide_eq_true_iff]
  exact ⟨fun ⟨y, hy⟩ => ⟨fun i => {t | y (e ⟨i, t⟩) = true}, (heval y _ fun _ _ => Iff.rfl).1 hy⟩,
    fun ⟨R, hR⟩ => ⟨fun j => decide ((e.symm j).2 ∈ R (e.symm j).1), (heval _ R fun i t => by
      rw [decide_eq_true_iff, Equiv.symm_apply_apply]).2 hR⟩⟩

end Cslib.Circuits.Boolean.ModelChecking
