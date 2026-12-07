/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal-Start DFA Word Separation, Horner Automata, and Lower Bound

Given two distinct equal-length words `x, y : List α` over an alphabet `α`, the *universal-start
separating-word problem* [DemaineEisenstatShallitWilson2011; Tran2023; cf. Robson1989] asks for the
smallest number of states of a deterministic finite automaton (`DFA α σ`) ending in distinct states
on `x` and `y` from *every* start state `q : σ` (`ForallSeparates`). Following [Tran2023], Sections
3.1–3.2, this module formalizes:

* **Existential and universal-start DFA word separation** (`ExistsSeparates`, `ForallSeparates`,
  `forallSepDist`, `maxForallSepDist`; [Tran2023], Definition 2).
* **Binary-word polynomials and Horner automata** (`binaryPoly`, `hornerDFA`, `evalFrom_hornerDFA`,
  `hornerDist`, `hornerSepDist`; [Tran2023], Section 3.1, Lemma 1 and Definition 3): `hornerDFA b m`
  acts on `Fin m` via `(i, a) ↦ (i * b + a) mod m`, evaluating to `(i * b ^ n + s(b)) mod m` so that
  existential and universal-start separation coincide on equal-length words
  (`hornerDFA_forallSeparates_iff_existsSeparates`).
* **Linear upper bound and Horner characterization** (`horner_separation_tfae`,
  `hornerDist_le_two_mul`, `hornerSepDist_le_two_mul`; [Tran2023], Section 3.1): two equal-length
  binary words are distinct iff they are existentially (equivalently, universally) separated by some
  `hornerDFA b m` with `0 ≤ b < m ≤ 2 * n`.
* **Alphabet-size independence** (`maxForallSepDist_le_hornerSepDist`, `maxForallSepDist_eq_bool`;
  [DemaineEisenstatShallitWilson2011; Tran2023]): for every nontrivial alphabet `α` (finite or
  infinite), `maxForallSepDist α n = maxForallSepDist Bool n ≤ hornerSepDist n`.
* **Information-theoretic counting lower bound** (`hornerSepDist_lower_bound`,
  `hornerSepDist_isBigOmega`; [Tran2023], Section 3.2):
  `hornerSepDist n ∈ Ω(√(n / log₂ n))` as `n → ∞` (with explicit constant `√(4 ln 2 / 27)` against
  `√(n / ln n)` for all `n ≥ 2`).

## Main definitions

* `Cslib.Automata.ExistsSeparates`, `Cslib.Automata.ForallSeparates`,
  `Cslib.Automata.forallSepDist`, `Cslib.Automata.maxForallSepDist`: existential and universal-start
  DFA separation predicates and extremal universal-start state counts ([Tran2023], Definition 2).
* `Cslib.Automata.binaryPoly`: integer polynomial `∑_{j < n} s_j X^(n - 1 - j) ∈ ℤ[X]` of a binary
  word `s : List Bool`.
* `Cslib.Automata.hornerDFA`, `Cslib.Automata.hornerDist`, `Cslib.Automata.hornerSepDist`: Horner
  automaton on `Fin m`, pairwise Horner distance, and worst-case length-`n` Horner separation
  distance ([Tran2023], Section 3.1, Definition 3).

## Main results

* `Cslib.Automata.evalFrom_hornerDFA`: Horner evaluation identity ([Tran2023], Lemma 1).
* `Cslib.Automata.horner_separation_tfae`: equivalence of distinctness, existential Horner
  separation, and universal-start Horner separation with `m ≤ 2 * n` ([Tran2023], Section 3.1).
* `Cslib.Automata.hornerDist_le_two_mul`, `Cslib.Automata.hornerSepDist_le_two_mul`: linear `2 * n`
  upper bound on Horner separation distance ([Tran2023], Section 3.1).
* `Cslib.Automata.maxForallSepDist_le_hornerSepDist`, `Cslib.Automata.maxForallSepDist_eq_bool`:
  reduction to `hornerSepDist` and alphabet-size independence for nontrivial alphabets
  ([DemaineEisenstatShallitWilson2011; Tran2023]).
* `Cslib.Automata.hornerSepDist_lower_bound`, `Cslib.Automata.hornerSepDist_isBigOmega`: counting
  lower bound `hornerSepDist n ∈ Ω(√(n / log₂ n))` ([Tran2023], Section 3.2).

## References

* [E. D. Demaine, S. Eisenstat, J. Shallit, D. A. Wilson, *Remarks on Separating
  Words*][DemaineEisenstatShallitWilson2011].
* [J. M. Robson, *Separating strings with small automata*][Robson1989].
* [N. Q. Tran, *Separating Words from Every Start State with Horner Automata*][Tran2023],
  Sections 3.1–3.2 (Definitions 2–3, Lemma 1).
-/

public section

open Asymptotics Filter Polynomial

namespace Cslib.Automata

section Separation

/-- A DFA `M` existentially separates words `x` and `y` if `M.evalFrom q x ≠ M.evalFrom q y` for
some state `q`. -/
@[expose] def ExistsSeparates {α : Type*} {σ : Type*} (M : DFA α σ) (x y : List α) : Prop :=
  ∃ q : σ, M.evalFrom q x ≠ M.evalFrom q y

/-- A DFA `M` universally separates words `x` and `y` if `M.evalFrom q x ≠ M.evalFrom q y` for
every state `q` ([Tran2023], Definition 2). -/
@[expose] def ForallSeparates {α : Type*} {σ : Type*} (M : DFA α σ) (x y : List α) : Prop :=
  ∀ q : σ, M.evalFrom q x ≠ M.evalFrom q y

theorem ForallSeparates.existsSeparates {α : Type*} {σ : Type*} {M : DFA α σ} {x y : List α}
    (h : ForallSeparates M x y) : ExistsSeparates M x y :=
  ⟨M.start, h M.start⟩

theorem ExistsSeparates.ne {α : Type*} {σ : Type*} {M : DFA α σ} {x y : List α}
    (h : ExistsSeparates M x y) : x ≠ y := by
  rintro rfl
  rcases h with ⟨_, hq⟩
  exact hq rfl

theorem ForallSeparates.ne {α : Type*} {σ : Type*} {M : DFA α σ} {x y : List α}
    (h : ForallSeparates M x y) : x ≠ y :=
  h.existsSeparates.ne

theorem forallSeparates_comap_iff {α α' : Type*} {σ : Type*} (f : α' → α) (M : DFA α σ)
    (x y : List α') :
    ForallSeparates (M.comap f) x y ↔ ForallSeparates M (x.map f) (y.map f) := by
  simp only [ForallSeparates, DFA.evalFrom_comap]

private theorem two_le_card_of_existsSeparates {α : Type*} {σ : Type*} [Fintype σ] {M : DFA α σ}
    {x y : List α} (h : ExistsSeparates M x y) : 2 ≤ Fintype.card σ := by
  rcases h with ⟨q, hq⟩
  have h1 : 1 < Fintype.card σ := Fintype.one_lt_card_iff.mpr ⟨_, _, hq⟩
  omega

/-- Minimum number of states of a DFA that universally separates `x` and `y` (`0` if none). -/
noncomputable def forallSepDist {α : Type*} (x y : List α) : ℕ :=
  sInf {m : ℕ | ∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ),
    Fintype.card σ = m ∧ ForallSeparates M x y}

/-- Maximum universal-start separation distance over all distinct length-`n` words over `α`. -/
noncomputable def maxForallSepDist (α : Type*) (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ x y : List α, x.length = n ∧ y.length = n ∧ x ≠ y ∧ forallSepDist x y = m}

@[simp]
theorem forallSepDist_self {α : Type*} (x : List α) : forallSepDist x x = 0 := by
  have hempty : {m : ℕ | ∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ),
      Fintype.card σ = m ∧ ForallSeparates M x x} = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro _ _ _ h
    exact h.2.ne rfl
  rw [forallSepDist, hempty, Nat.sInf_empty]

private def reindexDFA {α σ τ : Type*} (M : DFA α σ) (e : σ ≃ τ) : DFA α τ where
  step q a := e (M.step (e.symm q) a)
  start := e M.start
  accept := e.symm ⁻¹' M.accept

private theorem evalFrom_reindexDFA {α σ τ : Type*} (M : DFA α σ) (e : σ ≃ τ)
    (q : τ) (w : List α) :
    (reindexDFA M e).evalFrom q w = e (M.evalFrom (e.symm q) w) := by
  induction w generalizing q with
  | nil => simp [DFA.evalFrom_nil]
  | cons a w ih =>
    simp only [DFA.evalFrom_cons]
    change (reindexDFA M e).evalFrom (e (M.step (e.symm q) a)) w = _
    rw [ih, e.symm_apply_apply]

theorem forallSepDist_le_of_forallSeparates {α : Type*} {σ : Type*} [Fintype σ] {M : DFA α σ}
    {x y : List α} (h : ForallSeparates M x y) : forallSepDist x y ≤ Fintype.card σ := by
  let e : σ ≃ Fin (Fintype.card σ) := (Fintype.equivFin σ)
  refine Nat.sInf_le ⟨Fin (Fintype.card σ), inferInstance, reindexDFA M e, Fintype.card_fin _, ?_⟩
  intro q heq
  rw [evalFrom_reindexDFA, evalFrom_reindexDFA] at heq
  exact h (e.symm q) (e.injective heq)

private theorem forallSepDist_map_le {α β : Type*} (f : α → β) {x y : List α}
    (hsep : ∃ (σ : Type) (_ : Fintype σ) (M : DFA β σ),
      ForallSeparates M (x.map f) (y.map f)) :
    forallSepDist x y ≤ forallSepDist (x.map f) (y.map f) := by
  rcases hsep with ⟨σ₀, inst₀, M₀, hM₀⟩
  have hne : {m : ℕ | ∃ (σ : Type) (_ : Fintype σ) (M : DFA β σ),
      Fintype.card σ = m ∧ ForallSeparates M (x.map f) (y.map f)}.Nonempty :=
    ⟨Fintype.card σ₀, σ₀, inst₀, M₀, rfl, hM₀⟩
  rcases Nat.sInf_mem hne with ⟨σ, inst, M, hcard, hM⟩
  conv_rhs => unfold forallSepDist
  rw [← hcard]
  exact forallSepDist_le_of_forallSeparates ((forallSeparates_comap_iff f M x y).mpr hM)

theorem maxForallSepDist_le {α : Type*} {n k : ℕ}
    (hk : ∀ x y : List α, x.length = n → y.length = n → x ≠ y → forallSepDist x y ≤ k) :
    maxForallSepDist α n ≤ k := by
  by_cases hne : {m : ℕ | ∃ x y : List α,
      x.length = n ∧ y.length = n ∧ x ≠ y ∧ forallSepDist x y = m}.Nonempty
  · refine csSup_le hne ?_
    rintro m ⟨x, y, hx, hy, hxy, rfl⟩
    exact hk x y hx hy hxy
  · rw [maxForallSepDist, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le k

@[simp]
theorem maxForallSepDist_zero (α : Type*) : maxForallSepDist α 0 = 0 := by
  simp [maxForallSepDist]

end Separation

section BinaryPolynomials

/-- Integer polynomial $\sum_{j=0}^{n-1} s_j X^{n-1-j} \in \mathbb{Z}[X]$ associated to a binary
word `s : List Bool`. -/
noncomputable def binaryPoly (s : List Bool) : ℤ[X] :=
  s.foldl (fun p b ↦ p * X + if b then 1 else 0) 0

@[simp]
theorem binaryPoly_nil : binaryPoly [] = 0 := by
  simp [binaryPoly]

@[simp]
theorem binaryPoly_append_singleton (s : List Bool) (a : Bool) :
    binaryPoly (s ++ [a]) = binaryPoly s * X + if a then 1 else 0 := by
  simp [binaryPoly, List.foldl_append]

@[simp]
theorem binaryPoly_singleton (a : Bool) :
    binaryPoly [a] = if a then 1 else 0 := by
  simpa using binaryPoly_append_singleton [] a

theorem binaryPoly_eq_sum (s : List Bool) :
    binaryPoly s =
      ∑ j : Fin s.length, (if s[j] then (1 : ℤ[X]) else 0) * X ^ (s.length - 1 - j.val) := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s a ih =>
    rw [binaryPoly_append_singleton, ih]
    have hlen : (s ++ [a]).length = s.length + 1 := by simp
    let e : Fin (s.length + 1) ≃ Fin (s ++ [a]).length := finCongr hlen.symm
    have he_val : ∀ k : Fin (s.length + 1), (e k).val = k.val := fun _ ↦ rfl
    symm
    rw [← e.sum_comp, Fin.sum_univ_castSucc]
    simp only [Fin.getElem_fin, he_val, Fin.val_last, hlen, Nat.add_sub_cancel, tsub_self,
      pow_zero, mul_one]
    have hlast : (s ++ [a])[s.length]'(by omega) = a := by simp
    rw [hlast, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.val < s.length := j.isLt
    have hget : (s ++ [a])[j.val]'(by omega) = s[j.val] := List.getElem_append_left hj
    have hpow : s.length - 1 - j.val + 1 = s.length - j.val := by omega
    simp only [Fin.val_castSucc, hget, mul_assoc]
    rw [← pow_succ, hpow]

theorem binaryPoly_coeff_of_lt (s : List Bool) {k : ℕ} (hk : k < s.length) :
    (binaryPoly s).coeff k = if s[s.length - 1 - k] then 1 else 0 := by
  rw [binaryPoly_eq_sum, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply]
  have hterm : ∀ j : Fin s.length,
      ((if s[j] then (1 : ℤ[X]) else 0) * X ^ (s.length - 1 - j.val)).coeff k =
        if j.val = s.length - 1 - k then (if s[j] then (1 : ℤ) else 0) else 0 := by
    intro j
    by_cases hb : s[j]
    · simp only [hb, ↓reduceIte, one_mul, coeff_X_pow]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; omega
      · exfalso; omega
      · rfl
    · simp [hb]
  simp only [hterm]
  have hmem : (⟨s.length - 1 - k, by omega⟩ : Fin s.length) ∈
      (Finset.univ : Finset (Fin s.length)) := Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨s.length - 1 - k, by omega⟩]
  · simp
  · intro j _ hj
    rw [ite_eq_right]
    intro heq
    exact (hj (Fin.ext heq)).elim
  · intro habs
    exact (habs hmem).elim

theorem binaryPoly_coeff_of_le (s : List Bool) {k : ℕ} (hk : s.length ≤ k) :
    (binaryPoly s).coeff k = 0 := by
  rw [binaryPoly_eq_sum, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj : s.length - 1 - j.val ≠ k := by omega
  by_cases hb : s[j]
  · simp [hb, hj.symm]
  · simp [hb]

theorem natDegree_binaryPoly_le (s : List Bool) :
    (binaryPoly s).natDegree ≤ s.length - 1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  exact binaryPoly_coeff_of_le s (by omega)

theorem binaryPoly_coeff_mem (s : List Bool) (k : ℕ) :
    (binaryPoly s).coeff k = 0 ∨ (binaryPoly s).coeff k = 1 := by
  by_cases hk : k < s.length
  · rw [binaryPoly_coeff_of_lt s hk]
    split_ifs <;> simp
  · rw [binaryPoly_coeff_of_le s (le_of_not_gt hk)]
    exact Or.inl rfl

theorem abs_coeff_sub_binaryPoly_le_one (s t : List Bool) (k : ℕ) :
    |(binaryPoly s - binaryPoly t).coeff k| ≤ 1 := by
  rw [coeff_sub]
  rcases binaryPoly_coeff_mem s k with hs | hs <;>
    rcases binaryPoly_coeff_mem t k with ht | ht <;>
    simp [hs, ht]

theorem binaryPoly_injective_of_length_eq {s t : List Bool} (hlen : s.length = t.length)
    (hpoly : binaryPoly s = binaryPoly t) : s = t := by
  refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
  have hk : s.length - 1 - i < s.length := by omega
  have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff (s.length - 1 - i)) hpoly
  rw [binaryPoly_coeff_of_lt s hk, binaryPoly_coeff_of_lt t (hlen ▸ hk)] at hcoeff
  have hidx1 : s.length - 1 - (s.length - 1 - i) = i := by omega
  have hidx2 : t.length - 1 - (s.length - 1 - i) = i := by omega
  simp only [hidx1, hidx2] at hcoeff
  cases hs : s[i] <;> cases ht : t[i] <;> simp_all

private theorem binaryPoly_eval_two_bounds (s : List Bool) :
    0 ≤ (binaryPoly s).eval 2 ∧ (binaryPoly s).eval 2 < (2 : ℤ) ^ s.length := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s a ih =>
    simp only [binaryPoly_append_singleton, eval_add, eval_mul, eval_X, apply_ite (eval (2 : ℤ)),
      eval_one, eval_zero, List.length_append, List.length_singleton, pow_succ]
    cases a <;> simp <;> omega

end BinaryPolynomials

section HornerAutomata

/-- The Horner automaton $H_{b, m}$ on `m` states `Fin m` (`0 < m`) over `Bool`, with transition
function $\delta(i, a) = (ib + a) \bmod m$ ([Tran2023], Section 3.1). -/
@[expose] def hornerDFA (b m : ℕ) (hm : 0 < m) : DFA Bool (Fin m) where
  step i a := ⟨(i.val * b + a.toNat) % m, Nat.mod_lt _ hm⟩
  start := ⟨0, hm⟩
  accept := {⟨0, hm⟩}

@[simp]
theorem hornerDFA_step (b m : ℕ) (hm : 0 < m) (i : Fin m) (a : Bool) :
    ((hornerDFA b m hm).step i a).val = (i.val * b + a.toNat) % m :=
  rfl

/-- Starting from state `i : Fin m`, the Horner automaton `hornerDFA b m hm` ends in state
$(ib^n + s(b)) \bmod m$ after reading a binary word `s` of length `n` ([Tran2023], Lemma 1). -/
theorem evalFrom_hornerDFA (b m : ℕ) (hm : 0 < m) (i : Fin m) (s : List Bool) :
    (((hornerDFA b m hm).evalFrom i s).val : ℤ) =
      ((i.val : ℤ) * (b : ℤ) ^ s.length + (binaryPoly s).eval (b : ℤ)) % (m : ℤ) := by
  induction s using List.reverseRecOn with
  | nil =>
    simp only [DFA.evalFrom_nil, List.length_nil, pow_zero, mul_one, binaryPoly_nil, eval_zero,
      add_zero]
    exact (Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast i.isLt)).symm
  | append_singleton s a ih =>
    rw [DFA.evalFrom_append_singleton, hornerDFA_step, Int.natCast_emod, Nat.cast_add, Nat.cast_mul,
      ih]
    have hmod_mul_add :
        (((i.val : ℤ) * (b : ℤ) ^ s.length + (binaryPoly s).eval (b : ℤ)) % (m : ℤ) * (b : ℤ) +
          (a.toNat : ℤ)) % (m : ℤ) =
        (((i.val : ℤ) * (b : ℤ) ^ s.length + (binaryPoly s).eval (b : ℤ)) * (b : ℤ) +
          (a.toNat : ℤ)) % (m : ℤ) := by
      rw [Int.add_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
    rw [hmod_mul_add]
    simp only [List.length_append, List.length_singleton, binaryPoly_append_singleton, eval_add,
      eval_mul, eval_X, apply_ite (eval (b : ℤ)), eval_one, eval_zero]
    have ha : (if a then (1 : ℤ) else 0) = (a.toNat : ℤ) := by cases a <;> simp
    rw [ha, pow_succ]
    congr 1
    ring

theorem hornerDFA_evalFrom_eq_iff (b m : ℕ) (hm : 0 < m) (i : Fin m) {s t : List Bool}
    (hlen : s.length = t.length) :
    (hornerDFA b m hm).evalFrom i s = (hornerDFA b m hm).evalFrom i t ↔
      (binaryPoly s).eval (b : ℤ) ≡ (binaryPoly t).eval (b : ℤ) [ZMOD m] := by
  rw [← Fin.val_inj, ← Nat.cast_inj (R := ℤ), evalFrom_hornerDFA, evalFrom_hornerDFA, hlen]
  change _ ≡ _ [ZMOD m] ↔ _
  constructor
  · intro h
    have hdiff : (m : ℤ) ∣ (binaryPoly t).eval (b : ℤ) - (binaryPoly s).eval (b : ℤ) := by
      convert Int.modEq_iff_dvd.mp h using 1
      ring
    exact Int.modEq_iff_dvd.mpr hdiff
  · intro h
    exact Int.ModEq.add_left ((i.val : ℤ) * (b : ℤ) ^ t.length) h

theorem hornerDFA_existsSeparates_iff (b m : ℕ) (hm : 0 < m) {s t : List Bool}
    (hlen : s.length = t.length) :
    ExistsSeparates (hornerDFA b m hm) s t ↔
      ¬ ((binaryPoly s).eval (b : ℤ) ≡ (binaryPoly t).eval (b : ℤ) [ZMOD m]) := by
  constructor
  · rintro ⟨i, hi⟩ heq
    exact hi ((hornerDFA_evalFrom_eq_iff b m hm i hlen).mpr heq)
  · intro hne
    refine ⟨⟨0, hm⟩, fun h ↦ hne ((hornerDFA_evalFrom_eq_iff b m hm ⟨0, hm⟩ hlen).mp h)⟩

theorem hornerDFA_forallSeparates_iff_existsSeparates (b m : ℕ) (hm : 0 < m) {s t : List Bool}
    (hlen : s.length = t.length) :
    ForallSeparates (hornerDFA b m hm) s t ↔ ExistsSeparates (hornerDFA b m hm) s t := by
  constructor
  · exact ForallSeparates.existsSeparates
  · intro hex i heq
    rw [hornerDFA_existsSeparates_iff b m hm hlen] at hex
    exact hex ((hornerDFA_evalFrom_eq_iff b m hm i hlen).mp heq)

/-- Minimum number of states `m` of a Horner automaton $H_{b, m}$ (`0 ≤ b < m`) separating binary
words `s` and `t` ([Tran2023], Definition 3). -/
noncomputable def hornerDist (s t : List Bool) : ℕ :=
  sInf {m : ℕ | ∃ (hm : 0 < m) (b : ℕ), b < m ∧ ExistsSeparates (hornerDFA b m hm) s t}

/-- Maximum Horner separation distance $D_H(n)$ over distinct binary words of length `n`
([Tran2023], Definition 3). -/
noncomputable def hornerSepDist (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ s t : List Bool, s.length = n ∧ t.length = n ∧ s ≠ t ∧ hornerDist s t = m}

@[simp]
theorem hornerDist_self (s : List Bool) : hornerDist s s = 0 := by
  have hempty : {m : ℕ | ∃ (hm : 0 < m) (b : ℕ),
      b < m ∧ ExistsSeparates (hornerDFA b m hm) s s} = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro _ _ h
    exact h.2.ne rfl
  rw [hornerDist, hempty, Nat.sInf_empty]

theorem hornerDist_le_of_existsSeparates {b m : ℕ} (hm : 0 < m) (hbm : b < m) {s t : List Bool}
    (h : ExistsSeparates (hornerDFA b m hm) s t) : hornerDist s t ≤ m :=
  Nat.sInf_le ⟨hm, b, hbm, h⟩

private theorem hornerDist_mem_of_nonempty {s t : List Bool}
    (hnonempty : {m : ℕ | ∃ (hm : 0 < m) (b : ℕ), b < m ∧
      ExistsSeparates (hornerDFA b m hm) s t}.Nonempty) :
    ∃ (hm : 0 < hornerDist s t) (b : ℕ),
      b < hornerDist s t ∧ ExistsSeparates (hornerDFA b (hornerDist s t) hm) s t :=
  Nat.sInf_mem hnonempty

theorem hornerSepDist_le {n k : ℕ}
    (hk : ∀ s t : List Bool, s.length = n → t.length = n → s ≠ t → hornerDist s t ≤ k) :
    hornerSepDist n ≤ k := by
  by_cases hne : {m : ℕ | ∃ s t : List Bool,
      s.length = n ∧ t.length = n ∧ s ≠ t ∧ hornerDist s t = m}.Nonempty
  · refine csSup_le hne ?_
    rintro m ⟨s, t, hs, ht, hst, rfl⟩
    exact hk s t hs ht hst
  · rw [hornerSepDist, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le k

@[simp]
theorem hornerSepDist_zero : hornerSepDist 0 = 0 := by
  simp [hornerSepDist]

end HornerAutomata

section LinearUpperBound

private theorem exists_prime_nonroot_sub_binaryPoly {s t : List Bool}
    (hlen : s.length = t.length) (hne : s ≠ t) (hn2 : 2 ≤ s.length) :
    ∃ p : ℕ, p.Prime ∧ ∃ b : ℕ,
      b < p ∧ p ≤ 2 * s.length ∧
        ¬ (binaryPoly s).eval (b : ℤ) ≡ (binaryPoly t).eval (b : ℤ) [ZMOD (p : ℤ)] := by
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul s.length (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  set P : ℤ[X] := binaryPoly s - binaryPoly t
  have hP_ne : P ≠ 0 := fun h0 ↦ hne (binaryPoly_injective_of_length_eq hlen (sub_eq_zero.mp h0))
  have hP_deg : P.natDegree ≤ s.length - 1 :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_binaryPoly_le s)
      (by simpa [hlen] using natDegree_binaryPoly_le t))
  set Pbar : (ZMod p)[X] := P.map (Int.castRingHom (ZMod p))
  have hPbar_ne : Pbar ≠ 0 := by
    intro h0
    have hlc : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hP_ne
    have habs := abs_le.mp (show |P.coeff P.natDegree| ≤ 1 by
      simpa [P] using abs_coeff_sub_binaryPoly_le_one s t P.natDegree)
    have hc0 := congrArg (fun q : (ZMod p)[X] ↦ q.coeff P.natDegree) h0
    rw [coeff_map, coeff_zero] at hc0
    rcases (show P.coeff P.natDegree = -1 ∨ P.coeff P.natDegree = 0 ∨ P.coeff P.natDegree = 1
        by omega) with hcv | hcv | hcv
    · exact (one_ne_zero (α := ZMod p)) (neg_eq_zero.mp (by simp [hcv] at hc0))
    · exact hlc hcv
    · exact (one_ne_zero (α := ZMod p)) (by simp [hcv] at hc0)
  have hex : ∃ x : ZMod p, Pbar.eval x ≠ 0 := by
    by_contra h_all; push Not at h_all
    have hsub : (Finset.univ : Finset (ZMod p)) ⊆ Pbar.roots.toFinset := fun x _ ↦
      Multiset.mem_toFinset.mpr ((mem_roots hPbar_ne).mpr (h_all x))
    have hcard : p ≤ Pbar.roots.card := by
      calc p = (Finset.univ : Finset (ZMod p)).card := (ZMod.card p).symm
        _ ≤ Pbar.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Pbar.roots.card := Multiset.toFinset_card_le _
    have := card_roots' Pbar
    have : Pbar.natDegree ≤ P.natDegree := natDegree_map_le
    omega
  obtain ⟨x, hx⟩ := hex
  refine ⟨p, hp, x.val, ZMod.val_lt x, hp2n, fun hmod ↦ hx ?_⟩
  have hcast : Int.castRingHom (ZMod p) (P.eval (x.val : ℤ)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      (by simpa [P, eval_sub] using Int.modEq_iff_dvd.mp hmod.symm)
  rwa [← show Int.castRingHom (ZMod p) (x.val : ℤ) = x by simp, Polynomial.eval_map_apply]

private theorem exists_hornerDFA_existsSeparates_of_ne_aux {s t : List Bool}
    (hlen : s.length = t.length) (hne : s ≠ t) :
    ∃ (m : ℕ) (hm : 0 < m) (b : ℕ),
      b < m ∧ m ≤ 2 * s.length ∧ ExistsSeparates (hornerDFA b m hm) s t := by
  cases s with
  | nil => exact absurd (List.eq_nil_of_length_eq_zero hlen.symm).symm hne
  | cons a s' =>
    cases s' with
    | nil =>
      cases t with
      | nil => cases hlen
      | cons c t' =>
        have ht' : t' = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
        subst ht'
        refine ⟨2, by decide, 1, by decide, le_rfl, ?_⟩
        rw [hornerDFA_existsSeparates_iff 1 2 (by decide) (by rfl : [a].length = [c].length)]
        cases a <;> cases c <;> simp_all [binaryPoly_singleton, Int.ModEq]
    | cons _ _ =>
      obtain ⟨p, hp, b, hbp, hp2n, hnmod⟩ :=
        exists_prime_nonroot_sub_binaryPoly hlen hne (by simp)
      exact ⟨p, hp.pos, b, hbp, hp2n,
        (hornerDFA_existsSeparates_iff b p hp.pos hlen).mpr hnmod⟩

private theorem exists_hornerDFA_existsSeparates_of_length_ne {s t : List Bool}
    (hlen : s.length ≠ t.length) :
    ∃ (m : ℕ) (hm : 0 < m) (b : ℕ), b < m ∧ ExistsSeparates (hornerDFA b m hm) s t := by
  let m : ℕ := 2 ^ (max s.length t.length + 1)
  have hmax : 1 ≤ max s.length t.length := by omega
  have hm4 : 4 ≤ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (max s.length t.length + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm : 0 < m := by omega
  refine ⟨m, hm, 2, by omega, ⟨⟨1, by omega⟩, fun heq ↦ ?_⟩⟩
  have hval := congrArg (fun x : Fin m ↦ (x.val : ℤ)) heq
  rw [evalFrom_hornerDFA, evalFrom_hornerDFA] at hval
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hval
  obtain ⟨hs0, hs1⟩ := binaryPoly_eval_two_bounds s
  obtain ⟨ht0, ht1⟩ := binaryPoly_eval_two_bounds t
  have hspow : (2 : ℤ) ^ (s.length + 1) ≤ (m : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (le_max_left _ _))
  have htpow : (2 : ℤ) ^ (t.length + 1) ≤ (m : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (le_max_right _ _))
  have hs_lt : (2 : ℤ) ^ s.length + (binaryPoly s).eval 2 < (m : ℤ) := by
    rw [pow_succ] at hspow; omega
  have ht_lt : (2 : ℤ) ^ t.length + (binaryPoly t).eval 2 < (m : ℤ) := by
    rw [pow_succ] at htpow; omega
  have hs_nn : 0 ≤ (2 : ℤ) ^ s.length + (binaryPoly s).eval 2 := by positivity
  have ht_nn : 0 ≤ (2 : ℤ) ^ t.length + (binaryPoly t).eval 2 := by positivity
  rw [Int.emod_eq_of_lt hs_nn hs_lt, Int.emod_eq_of_lt ht_nn ht_lt] at hval
  rcases lt_or_gt_of_ne hlen with hlt | hgt
  · have hpow : (2 : ℤ) ^ (s.length + 1) ≤ (2 : ℤ) ^ t.length := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hlt)
    rw [pow_succ] at hpow; omega
  · have hpow : (2 : ℤ) ^ (t.length + 1) ≤ (2 : ℤ) ^ s.length := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hgt)
    rw [pow_succ] at hpow; omega

/-- Characterization of distinct equal-length binary words via Horner automaton separation of
size at most `2n` ([Tran2023], Section 3.1). -/
theorem horner_separation_tfae {s t : List Bool} (hlen : s.length = t.length) :
    List.TFAE [
      s ≠ t,
      ∃ (m : ℕ) (hm : 0 < m) (b : ℕ),
        b < m ∧ m ≤ 2 * s.length ∧ ExistsSeparates (hornerDFA b m hm) s t,
      ∃ (m : ℕ) (hm : 0 < m) (b : ℕ),
        b < m ∧ m ≤ 2 * s.length ∧ ForallSeparates (hornerDFA b m hm) s t
    ] := by
  tfae_have 1 → 2 := exists_hornerDFA_existsSeparates_of_ne_aux hlen
  tfae_have 2 → 3 := by
    rintro ⟨m, hm, b, hbm, hm2n, hsep⟩
    exact ⟨m, hm, b, hbm, hm2n,
      (hornerDFA_forallSeparates_iff_existsSeparates b m hm hlen).mpr hsep⟩
  tfae_have 3 → 1 := by
    rintro ⟨m, hm, b, _, _, hsep⟩
    exact hsep.ne
  tfae_finish

private theorem hornerDist_nonempty_of_ne {s t : List Bool} (hne : s ≠ t) :
    {m : ℕ | ∃ (hm : 0 < m) (b : ℕ), b < m ∧ ExistsSeparates (hornerDFA b m hm) s t}.Nonempty := by
  by_cases hlen : s.length = t.length
  · obtain ⟨m, hm, b, hbm, _, hsep⟩ := exists_hornerDFA_existsSeparates_of_ne_aux hlen hne
    exact ⟨m, hm, b, hbm, hsep⟩
  · obtain ⟨m, hm, b, hbm, hsep⟩ := exists_hornerDFA_existsSeparates_of_length_ne hlen
    exact ⟨m, hm, b, hbm, hsep⟩

theorem hornerDist_le_two_mul {s t : List Bool} (hlen : s.length = t.length) :
    hornerDist s t ≤ 2 * s.length := by
  by_cases hne : s = t
  · subst hne; simp
  · obtain ⟨m, hm, b, hbm, hm2n, hsep⟩ := exists_hornerDFA_existsSeparates_of_ne_aux hlen hne
    exact (hornerDist_le_of_existsSeparates hm hbm hsep).trans hm2n

theorem two_le_hornerDist {s t : List Bool} (hne : s ≠ t) :
    2 ≤ hornerDist s t := by
  rcases hornerDist_mem_of_nonempty (hornerDist_nonempty_of_ne hne) with ⟨hm, b, _, hsep⟩
  exact (two_le_card_of_existsSeparates hsep).trans_eq (Fintype.card_fin _)

theorem hornerDist_spec {s t : List Bool} (hne : s ≠ t) :
    ∃ (hm : 0 < hornerDist s t) (b : ℕ),
      b < hornerDist s t ∧ ExistsSeparates (hornerDFA b (hornerDist s t) hm) s t :=
  hornerDist_mem_of_nonempty (hornerDist_nonempty_of_ne hne)

theorem eval_modEq_of_lt_hornerDist {s t : List Bool}
    {b m : ℕ} (hm : 0 < m) (hbm : b < m) (hlt : m < hornerDist s t) :
    (binaryPoly s).eval (b : ℤ) ≡ (binaryPoly t).eval (b : ℤ) [ZMOD m] := by
  by_contra hne
  have hsep : ExistsSeparates (hornerDFA b m hm) s t := by
    refine ⟨⟨0, hm⟩, fun heq ↦ hne ?_⟩
    have hval := congrArg (fun x : Fin m ↦ (x.val : ℤ)) heq
    rw [evalFrom_hornerDFA, evalFrom_hornerDFA] at hval
    simpa [Int.ModEq] using hval
  exact absurd (hornerDist_le_of_existsSeparates hm hbm hsep) (not_le_of_gt hlt)

theorem forallSepDist_le_hornerDist {s t : List Bool} (hlen : s.length = t.length) :
    forallSepDist s t ≤ hornerDist s t := by
  by_cases hne : s = t
  · subst hne; simp
  · rcases hornerDist_spec hne with ⟨hm, b, _, hsep⟩
    have hforall : ForallSeparates (hornerDFA b (hornerDist s t) hm) s t :=
      (hornerDFA_forallSeparates_iff_existsSeparates b (hornerDist s t) hm hlen).mpr hsep
    exact (forallSepDist_le_of_forallSeparates hforall).trans_eq (Fintype.card_fin _)

private theorem replicate_ne_of_ne {α : Type*} {n : ℕ} (hn : 1 ≤ n) {a b : α} (hab : a ≠ b) :
    List.replicate n a ≠ List.replicate n b := by
  cases n with
  | zero => omega
  | succ _ => simp [hab]

private theorem hornerSepDist_set_nonempty {n : ℕ} (hn : 1 ≤ n) :
    {m : ℕ | ∃ s t : List Bool,
      s.length = n ∧ t.length = n ∧ s ≠ t ∧ hornerDist s t = m}.Nonempty :=
  ⟨_, _, _, List.length_replicate, List.length_replicate,
    replicate_ne_of_ne hn Bool.false_ne_true, rfl⟩

private theorem hornerSepDist_set_bddAbove (n : ℕ) :
    BddAbove {m : ℕ | ∃ s t : List Bool,
      s.length = n ∧ t.length = n ∧ s ≠ t ∧ hornerDist s t = m} := by
  refine ⟨2 * n, ?_⟩
  rintro m ⟨s, t, hs, ht, _, rfl⟩
  rw [← hs]
  exact hornerDist_le_two_mul (hs.trans ht.symm)

theorem hornerDist_le_hornerSepDist {s t : List Bool} (hlen : s.length = t.length) :
    hornerDist s t ≤ hornerSepDist s.length := by
  by_cases hne : s = t
  · subst hne; simp
  · exact le_csSup (hornerSepDist_set_bddAbove s.length) ⟨s, t, rfl, hlen.symm, hne, rfl⟩

theorem hornerSepDist_le_two_mul (n : ℕ) : hornerSepDist n ≤ 2 * n :=
  hornerSepDist_le fun _ _ hs ht _ ↦ hs ▸ hornerDist_le_two_mul (hs.trans ht.symm)

theorem two_le_hornerSepDist {n : ℕ} (hn : 1 ≤ n) : 2 ≤ hornerSepDist n := by
  obtain ⟨m, s, t, hs, ht, hne, rfl⟩ := hornerSepDist_set_nonempty hn
  exact (two_le_hornerDist hne).trans
    (by simpa [hs] using hornerDist_le_hornerSepDist (hs.trans ht.symm))

end LinearUpperBound

section AlphabetIndependence

private lemma exists_bool_proj_ne {α : Type*} {x y : List α}
    (hlen : x.length = y.length) (hne : x ≠ y) :
    ∃ f : α → Bool, x.map f ≠ y.map f := by
  classical
  have hex_idx : ∃ i : ℕ, ∃ (hi1 : i < x.length) (hi2 : i < y.length), x[i] ≠ y[i] := by
    by_contra h_all
    apply hne
    refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
    by_contra hneq
    exact h_all ⟨i, hi1, hi2, hneq⟩
  rcases hex_idx with ⟨i, hi1, hi2, hxy⟩
  refine ⟨fun a ↦ decide (a = x[i]), fun heq ↦ ?_⟩
  have hget := congrArg (fun l : List Bool ↦ l[i]?) heq
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
    Option.map_some, Option.some.injEq, decide_true,
    decide_eq_false_iff_not.mpr (Ne.symm hxy)] at hget
  exact Bool.noConfusion hget

private theorem exists_forallSep_of_length_ne {α : Type*} {x y : List α}
    (hlen : x.length ≠ y.length) :
    ∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ), ForallSeparates M x y := by
  let m : ℕ := max x.length y.length + 1
  let M : DFA α (Fin m) :=
    { step := fun q _ ↦ ⟨(q.val + 1) % m, Nat.mod_lt _ (Nat.succ_pos _)⟩
      start := ⟨0, Nat.succ_pos _⟩
      accept := ∅ }
  have heval : ∀ (w : List α) (q : Fin m), (M.evalFrom q w).val = (q.val + w.length) % m := by
    intro w
    induction w with
    | nil => intro q; simp [DFA.evalFrom_nil, Nat.mod_eq_of_lt q.isLt]
    | cons a w ih =>
      intro q
      rw [DFA.evalFrom_cons, ih]
      change ((q.val + 1) % m + w.length) % m = (q.val + (w.length + 1)) % m
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 w.length]
  refine ⟨Fin m, inferInstance, M, fun q heq ↦ hlen ?_⟩
  have hval : q.val + x.length ≡ q.val + y.length [MOD m] := by
    simpa [Nat.ModEq, heval] using congrArg Fin.val heq
  have hmod := Nat.ModEq.add_left_cancel' q.val hval
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod

private theorem exists_forallSep_of_length_eq_ne {α : Type*} {x y : List α}
    (hlen : x.length = y.length) (hne : x ≠ y) :
    ∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ),
      Fintype.card σ ≤ 2 * x.length ∧ ForallSeparates M x y := by
  obtain ⟨f, hmap_ne⟩ := exists_bool_proj_ne hlen hne
  have hmap_len : (x.map f).length = (y.map f).length := by simp [hlen]
  obtain ⟨m, hm, b, _, hm2n, hsep⟩ := ((horner_separation_tfae hmap_len).out 1 3).mp hmap_ne
  refine ⟨Fin m, inferInstance, (hornerDFA b m hm).comap f, ?_, ?_⟩
  · simpa [Fintype.card_fin] using hm2n
  · exact (forallSeparates_comap_iff f (hornerDFA b m hm) x y).mpr hsep

theorem forallSepDist_spec {α : Type*} {x y : List α} (hne : x ≠ y) :
    ∃ M : DFA α (Fin (forallSepDist x y)), ForallSeparates M x y := by
  have hne_set : {m : ℕ | ∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ),
      Fintype.card σ = m ∧ ForallSeparates M x y}.Nonempty := by
    by_cases hlen : x.length = y.length
    · obtain ⟨σ, inst, M, _, hM⟩ := exists_forallSep_of_length_eq_ne hlen hne
      exact ⟨Fintype.card σ, σ, inst, M, rfl, hM⟩
    · obtain ⟨σ, inst, M, hM⟩ := exists_forallSep_of_length_ne hlen
      exact ⟨Fintype.card σ, σ, inst, M, rfl, hM⟩
  obtain ⟨σ, inst, M, hcard, hM⟩ := Nat.sInf_mem hne_set
  let e : σ ≃ Fin (forallSepDist x y) := (Fintype.equivFin σ).trans (finCongr hcard)
  refine ⟨reindexDFA M e, fun q heq ↦ ?_⟩
  rw [evalFrom_reindexDFA, evalFrom_reindexDFA] at heq
  exact hM (e.symm q) (e.injective heq)

theorem two_le_forallSepDist {α : Type*} {x y : List α} (hne : x ≠ y) :
    2 ≤ forallSepDist x y := by
  obtain ⟨M, hM⟩ := forallSepDist_spec hne
  exact (two_le_card_of_existsSeparates hM.existsSeparates).trans_eq (Fintype.card_fin _)

theorem forallSepDist_le_hornerSepDist {α : Type*} {x y : List α}
    (hlen : x.length = y.length) :
    forallSepDist x y ≤ hornerSepDist x.length := by
  by_cases hne : x = y
  · subst hne; simp
  · obtain ⟨f, hmap_ne⟩ := exists_bool_proj_ne hlen hne
    have hmap_len : (x.map f).length = (y.map f).length := by simp [hlen]
    obtain ⟨m, hm, b, _, _, hsep⟩ := ((horner_separation_tfae hmap_len).out 1 3).mp hmap_ne
    have hle_map := forallSepDist_map_le f ⟨Fin m, inferInstance, hornerDFA b m hm, hsep⟩
    have hle_hd := forallSepDist_le_hornerDist hmap_len
    have hle_hs := hornerDist_le_hornerSepDist hmap_len
    simp only [List.length_map] at hle_hs
    exact hle_map.trans (hle_hd.trans hle_hs)

theorem maxForallSepDist_le_hornerSepDist (α : Type*) (n : ℕ) :
    maxForallSepDist α n ≤ hornerSepDist n :=
  maxForallSepDist_le fun _ _ hx hy _ ↦
    hx ▸ forallSepDist_le_hornerSepDist (hx.trans hy.symm)

private theorem sepDist_set_bddAbove (β : Type*) (n : ℕ) :
    BddAbove {m : ℕ | ∃ x y : List β,
      x.length = n ∧ y.length = n ∧ x ≠ y ∧ forallSepDist x y = m} :=
  ⟨2 * n, fun _ ⟨_, _, hx, hy, _, hm⟩ ↦ hm ▸
    (forallSepDist_le_hornerSepDist (hx.trans hy.symm)).trans
      (hx ▸ hornerSepDist_le_two_mul n)⟩

theorem forallSepDist_le_maxForallSepDist {α : Type*} {x y : List α}
    (hlen : x.length = y.length) :
    forallSepDist x y ≤ maxForallSepDist α x.length := by
  by_cases hne : x = y
  · subst hne; simp
  · exact le_csSup (sepDist_set_bddAbove α x.length) ⟨x, y, rfl, hlen.symm, hne, rfl⟩

/-- Independence of alphabet size ([DemaineEisenstatShallitWilson2011; Tran2023]): for
any nontrivial alphabet `α`, `maxForallSepDist α n = maxForallSepDist Bool n`. -/
theorem maxForallSepDist_eq_bool (α : Type*) [Nontrivial α] (n : ℕ) :
    maxForallSepDist α n = maxForallSepDist Bool n := by
  obtain ⟨a₀, a₁, ha⟩ := exists_pair_ne α
  refine le_antisymm
    (maxForallSepDist_le fun x y hx hy hxy ↦ ?_)
    (maxForallSepDist_le fun s t hs ht hst ↦ ?_)
  · obtain ⟨f, hmap_ne⟩ := exists_bool_proj_ne (hx.trans hy.symm) hxy
    have hmap_len : (x.map f).length = (y.map f).length := by simp [hx, hy]
    obtain ⟨σ, inst, M, _, hM⟩ := exists_forallSep_of_length_eq_ne hmap_len hmap_ne
    exact (forallSepDist_map_le f ⟨σ, inst, M, hM⟩).trans
      (by simpa [hx] using forallSepDist_le_maxForallSepDist hmap_len)
  · let g : Bool → α := fun b ↦ if b then a₁ else a₀
    have hg_inj : Function.Injective g := fun b₁ b₂ hb ↦ by
      cases b₁ <;> cases b₂ <;> simp_all [g, ha.symm]
    have hmap_ne : s.map g ≠ t.map g := fun heq ↦ hst (List.map_injective_iff.mpr hg_inj heq)
    have hmap_len : (s.map g).length = (t.map g).length := by simp [hs, ht]
    obtain ⟨σ, inst, M, _, hM⟩ := exists_forallSep_of_length_eq_ne hmap_len hmap_ne
    exact (forallSepDist_map_le g ⟨σ, inst, M, hM⟩).trans
      (by simpa [hs] using forallSepDist_le_maxForallSepDist hmap_len)

end AlphabetIndependence

section LowerBound

/-- Residue-table counting inequality for `hornerSepDist` ([Tran2023], Section 3.2): since every
pair of distinct length-`n` binary words is distinguished by `(b, m)` with
`0 ≤ b < m ≤ hornerSepDist n`, `2 ^ n ≤ (hornerSepDist n + 1) ^ (hornerSepDist n + 1) ^ 2`. -/
private theorem two_pow_le_hornerSepDist_succ_pow (n : ℕ) :
    2 ^ n ≤ (hornerSepDist n + 1) ^ ((hornerSepDist n + 1) * (hornerSepDist n + 1)) := by
  set M := hornerSepDist n
  let sig : (Fin n → Bool) → (Fin (M + 1) → Fin (M + 1) → Fin (M + 1)) := fun f m b ↦
    if hm : 2 ≤ m.val ∧ b.val < m.val then
      ⟨(((binaryPoly (List.ofFn f)).eval (b.val : ℤ)) % (m.val : ℤ)).toNat, by
        have hm_pos : (0 : ℤ) < m.val := by omega
        have := Int.emod_lt_of_pos ((binaryPoly (List.ofFn f)).eval (b.val : ℤ)) hm_pos
        have := Int.emod_nonneg ((binaryPoly (List.ofFn f)).eval (b.val : ℤ)) hm_pos.ne'
        exact (show _ < m.val by omega).trans m.isLt⟩
    else ⟨0, Nat.succ_pos M⟩
  have hsig_inj : Function.Injective sig := fun f g hfg ↦ by
    by_contra hne_fg
    have hne_list : List.ofFn f ≠ List.ofFn g := fun heq ↦ hne_fg (List.ofFn_injective heq)
    have hlen_eq : (List.ofFn f).length = (List.ofFn g).length := by simp
    obtain ⟨hm, b, hbm, hsep⟩ := hornerDist_spec hne_list
    have hd2 := two_le_hornerDist hne_list
    have hdM : hornerDist (List.ofFn f) (List.ofFn g) ≤ M := by
      simpa [M] using hornerDist_le_hornerSepDist hlen_eq
    let mFin : Fin (M + 1) := ⟨hornerDist (List.ofFn f) (List.ofFn g), by omega⟩
    let bFin : Fin (M + 1) := ⟨b, by omega⟩
    have hm_cond : 2 ≤ mFin.val ∧ bFin.val < mFin.val := ⟨hd2, hbm⟩
    have hpt := congrArg (fun k ↦ k mFin bFin) hfg
    simp only [sig, hm_cond, ↓reduceDIte, and_self, Fin.ext_iff] at hpt
    have hm_pos : (0 : ℤ) < mFin.val := by exact_mod_cast hm
    have hptz := congrArg ((↑) : ℕ → ℤ) hpt
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hm_pos.ne'),
      Int.toNat_of_nonneg (Int.emod_nonneg _ hm_pos.ne')] at hptz
    exact (hornerDFA_existsSeparates_iff b mFin.val hm hlen_eq).mp hsep hptz
  simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.pow_mul] using
    Fintype.card_le_of_injective sig hsig_inj

/-- Quantitative lower bound `hornerSepDist n ≥ c * √(n / ln n)` for `2 ≤ n` (with explicit constant
`c = √(4 ln 2 / 27)`; [Tran2023], Section 3.2). -/
theorem hornerSepDist_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      c * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ (hornerSepDist n : ℝ) := by
  refine ⟨Real.sqrt (4 * Real.log 2 / 27),
    Real.sqrt_pos.mpr (by positivity [Real.log_pos one_lt_two]), fun n hn ↦ ?_⟩
  set M := hornerSepDist n
  have hM2 : 2 ≤ M := two_le_hornerSepDist (by omega)
  have hM2n : M ≤ 2 * n := hornerSepDist_le_two_mul n
  have hcard_real : (2 : ℝ) ^ n ≤ ((M : ℝ) + 1) ^ ((M + 1) * (M + 1)) := by
    exact_mod_cast two_pow_le_hornerSepDist_succ_pow n
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlog_card : (n : ℝ) * Real.log 2 ≤ ((M : ℝ) + 1) ^ 2 * Real.log ((M : ℝ) + 1) := by
    have h1 := Real.log_le_log (by positivity) hcard_real
    rw [Real.log_pow, Real.log_pow] at h1
    simpa [sq, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc] using h1
  have hM1_le_3M : (M : ℝ) + 1 ≤ 3 / 2 * (M : ℝ) := by cast_linarith
  have hlog_M1 : Real.log ((M : ℝ) + 1) ≤ 3 * Real.log (n : ℝ) := by
    have hM1_le_n3 : (M : ℝ) + 1 ≤ (n : ℝ) ^ 3 := by
      have hn2sq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by cast_nlinarith
      cast_nlinarith
    calc Real.log ((M : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 3) :=
          Real.log_le_log (by positivity) hM1_le_n3
      _ = 3 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
  have hineq : (n : ℝ) * Real.log 2 ≤ (27 / 4 : ℝ) * (M : ℝ) ^ 2 * Real.log (n : ℝ) := by
    calc (n : ℝ) * Real.log 2 ≤ ((M : ℝ) + 1) ^ 2 * Real.log ((M : ℝ) + 1) := hlog_card
      _ ≤ (3 / 2 * (M : ℝ)) ^ 2 * (3 * Real.log (n : ℝ)) := by
          gcongr
          exact Real.log_nonneg (by cast_linarith)
      _ = (27 / 4 : ℝ) * (M : ℝ) ^ 2 * Real.log (n : ℝ) := by ring
  have hM_sq : (4 * Real.log 2 / 27) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (M : ℝ) ^ 2 := by
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    linarith
  calc Real.sqrt (4 * Real.log 2 / 27) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))
      = Real.sqrt ((4 * Real.log 2 / 27) * ((n : ℝ) / Real.log (n : ℝ))) := by
        rw [← Real.sqrt_mul (by positivity)]
    _ ≤ Real.sqrt ((M : ℝ) ^ 2) := Real.sqrt_le_sqrt hM_sq
    _ = (M : ℝ) := Real.sqrt_sq (Nat.cast_nonneg M)

/-- Counting lower bound `hornerSepDist n ∈ Ω(√(n / log₂ n))` as `n → ∞`
([Tran2023], Section 3.2). -/
theorem hornerSepDist_isBigOmega :
    (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / Real.logb 2 (n : ℝ))) =O[atTop]
      (fun n : ℕ ↦ (hornerSepDist n : ℝ)) := by
  obtain ⟨c, hc, hbound⟩ := hornerSepDist_lower_bound
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine IsBigO.of_bound (Real.sqrt (Real.log 2) / c) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlogb_eq : Real.logb 2 (n : ℝ) = Real.log (n : ℝ) / Real.log 2 := rfl
  have hsqrt_eq : Real.sqrt ((n : ℝ) / Real.logb 2 (n : ℝ)) =
      Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
    rw [hlogb_eq, div_div_eq_mul_div, mul_comm (n : ℝ) (Real.log 2), mul_div_assoc,
      Real.sqrt_mul hlog2_pos.le]
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    hsqrt_eq]
  have h1 := hbound n hn
  calc Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))
      = (Real.sqrt (Real.log 2) / c) * (c * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))) := by
        field_simp [hc.ne']
    _ ≤ (Real.sqrt (Real.log 2) / c) * (hornerSepDist n : ℝ) := by gcongr

end LowerBound

end Cslib.Automata
