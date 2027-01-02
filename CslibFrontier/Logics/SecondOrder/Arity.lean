/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.SecondOrder.Existential
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Computability.Circuit.Boolean.FirstOrder.Existential
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.NondeterministicParity
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log

/-!
# Parity of a relation needs relation variables of at least the same arity

Let `P` be a relation symbol of arity `k + 1`. **Ajtai's theorem** [Ajtai1983] says that no
existential second-order sentence whose relation variables have arity at most `k` holds in exactly
those finite structures in which `P` has an even number of tuples. Two forms are proved.

* `Cslib.Logic.ESO.eventually_forall_exists_not_realize_iff_card_modEq` is the negative half of
  [Ajtai, Theorem 2.1(A), p. 14][Ajtai1983]. The sentence may use other relations and functions,
  such as an order or an addition. For every large `n` it fails for every choice `N` of these on
  `Fin n`: some interpretation of `P` gives a wrong answer. The same holds for "odd" in place of
  "even", which is the statement for universal second-order sentences.
* `Cslib.Logic.ESO.not_forall_realize_iff_even_card` is the form over all finite structures of
  [Fagin, Theorem 7.5, p. 25][Fagin1993] and [Libkin, Exercise 9.13(b), p. 176][Libkin2004].

Ajtai states the theorem for a `k`-ary `P` with `k > 1`: "`|P|` is even" is "not weakly
`Σ¹_{1,k-1}` or `Π¹_{1,k-1}`". Here `P` has arity `k + 1`, so his index is shifted by one. "Not
weakly" means that no sentence is right for infinitely many interpretations of the other symbols
(p. 4). A sentence uses finitely many symbols, and these have finitely many interpretations on `n`
elements, so every sentence is wrong for all large `n` and every interpretation. In the notation of
this file, his relation variables have arity exactly `k ≥ 1`. Here the arity is at most `k`, and
`k = 0` is allowed. The positive half of his theorem, that relation variables of arity `k + 1`
suffice for `k ≥ 1`, is not proved here.

The arity of `P` must be positive. For a symbol `P` of arity `0` no relation variable has smaller
arity, but the first-order sentence `¬ P` says that `P` has an even number of tuples. An example in
this file checks this.

## Proof

The plan is Ajtai's (p. 14), with a bound for nondeterministic circuits in place of his Theorem 1.2′
on the sets that a first-order sentence defines (p. 13). Fix a sentence with `v` relation variables
and a universe of `n` elements. To choose the relations is to guess at most `v n ^ k` bits. The
first-order part is then a formula of constant depth and polynomial size that reads the
`n ^ (k + 1)` facts about `P` and the guessed bits, because the other symbols are fixed
(`Cslib.Circuits.Boolean.ModelChecking.exists_formula_existsGuess_iff_realize`). A circuit of this
kind for the parity of `m` bits needs at least `m / (log m) ^ O(1)` guessed bits
(`Cslib.Circuits.Boolean.Unbounded.lt_of_existsGuess_eq_parity`). For `m = n ^ (k + 1)` and large
`n` this is more than `v n ^ k`.

The case `k = 0` for sentences without relation variables contains the theorem that parity is not
first-order definable, `Cslib.Circuits.Boolean.ModelChecking.not_forall_realize_iff_even_card`. That
theorem has its own proof, which needs only a worst-case lower bound on the size of circuits for
parity.

## Main results

* `Cslib.Logic.ESO.eventually_forall_exists_not_realize_iff_card_modEq`: with relation variables of
  arity at most `k`, every existential second-order sentence is wrong about the parity of a
  `(k + 1)`-ary relation, for all large `n` and every interpretation of the other symbols.
* `Cslib.Logic.ESO.not_forall_realize_iff_even_card`: no such sentence defines "`P` has an even
  number of tuples" over the finite structures.

## References

* [M. Ajtai, *Σ¹₁-formulae on finite structures*][Ajtai1983]
* [R. Fagin, *Finite-model theory—a personal perspective*][Fagin1993]
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004]
-/

public section

namespace Cslib.Logic.ESO

open FirstOrder FirstOrder.Language Finset Filter
open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.ModelChecking
open Cslib.Logic.FO (Atom)

variable {L : Language} {k : ℕ}

/-- **Ajtai's theorem, negative half** ([Ajtai, Theorem 2.1(A), p. 14][Ajtai1983]): parity of a
`(k + 1)`-ary relation needs a relation variable of arity at least `k + 1`, whatever the other
relations are. Let `P` be a relation symbol of arity `k + 1` in a language `L`, and let `Φ` be an
existential second-order sentence of `L` whose relation variables have arity at most `k`. For all
large `n` and every structure `N` on `Fin n`, one can change the interpretation of `P` in `N` and
obtain a structure `A` on which `Φ` gives the wrong answer to the question whether the number of
tuples of `P` is congruent to `b` modulo `2`.

For `b = 0` this says that `Φ` does not define "`P` has an even number of tuples". The case `b = 1`
is the same statement for universal second-order sentences, because these are the negations of the
existential ones. -/
theorem eventually_forall_exists_not_realize_iff_card_modEq (P : L.Relations (k + 1))
    (Φ : Sentence L) (hΦ : ∀ i, Φ.arity i ≤ k) (b : ℕ) :
    ∀ᶠ n in atTop, ∀ N : L.Structure (Fin n), ∃ A : L.Structure (Fin n),
      (∀ {l} (f : L.Functions l), A.funMap f = N.funMap f) ∧
      (∀ {l} (R : L.Relations l), (⟨l, R⟩ : Σ l, L.Relations l) ≠ ⟨k + 1, P⟩ →
        A.RelMap R = N.RelMap R) ∧
      ¬ ((letI := A; Φ.Realize (Fin n)) ↔
        Nat.card {t : Fin (k + 1) → Fin n // A.RelMap P t} ≡ b [MOD 2]) := by
  classical
  have := Fintype.ofFinite Φ.Var
  set s := foSize Φ.matrix
  set D := foDepth Φ.matrix
  have hpoly : PolynomiallyBounded fun n => s * (n + 2) ^ s := by fun_prop
  obtain ⟨e, he⟩ := hpoly.exists_clog_le_mul_log
  let c := 544 * (340 * (e + 1)) ^ (D - 1) * (Fintype.card Φ.Var + D + 1)
  filter_upwards [eventually_ge_atTop 1, (Nat.tendsto_log_atTop one_lt_two).eventually
    (Nat.eventually_mul_add_one_pow_le_pow c (D - 1) one_lt_two)] with n hn hc N
  by_contra! h
  -- The facts about `P` are the input bits, and all other facts are constants.
  let spec : Atom L n → Fin (n ^ (k + 1)) ⊕ Bool := fun ⟨⟨l, Q⟩, t⟩ =>
    if hQ : (⟨l, Q⟩ : Σ l, L.Relations l) = ⟨k + 1, P⟩ then
      .inl (finFunctionFinEquiv (t ∘ Fin.cast (congrArg Sigma.fst hQ).symm))
    else .inr (decide (N.RelMap Q t))
  obtain ⟨F, hFd, hFs, hF⟩ := exists_formula_existsGuess_iff_realize Φ spec
    fun _ f => N.funMap f
  refine (Unbounded.lt_of_existsGuess_eq_parity (b := decide (b % 2 = 0)) F.toCircuit
    ((F.depthWith_toCircuit_le _).trans ((F.depthWith_le_depth Unbounded.andOrCost_le_one).trans
      hFd)) (by simpa using hFs) fun x => ?_).not_ge ?_
  · let A : L.Structure (Fin n) :=
      ⟨fun f => N.funMap f, fun {l} R t => Sum.elim x id (spec ⟨⟨l, R⟩, t⟩) = true⟩
    have hspec : SpecMatches spec x := fun {l} R t => by
      change Sum.elim x id (spec ⟨⟨l, R⟩, t⟩) = true ↔ _
      cases spec ⟨⟨l, R⟩, t⟩ <;> rfl
    have hcard : Nat.card {t : Fin (k + 1) → Fin n // A.RelMap P t} = #{i | x i = true} := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (finFunctionFinEquiv.subtypeEquiv fun t => by
        simpa [spec, Function.comp_def] using hspec P t)
    simp only [Formula.eval_toCircuit]
    rw [Bool.eq_iff_iff, hF x hspec fun _ _ => rfl, h A (fun _ => rfl) fun R hR => funext fun t =>
      propext ((hspec R t).trans (by simp only [spec, dite_eq_right hR, decide_eq_true_iff])),
      hcard, Nat.ModEq, parity, parityOn]
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [hb]
  · calc
      _ ≤ 544 * (340 * ((e + 1) * (Nat.log 2 n + 1))) ^ (D - 1) *
          ((Fintype.card Φ.Var + D + 1) * n ^ k) := by
        refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
          (max_le (by nlinarith) ((he n).trans (Nat.mul_le_mul_right _ e.le_succ)))) _)) ?_
        have hsum : ∑ i, n ^ Φ.arity i ≤ Fintype.card Φ.Var * n ^ k :=
          sum_le_card_nsmul _ _ _ fun i _ => Nat.pow_le_pow_right hn (hΦ i)
        nlinarith [Nat.one_le_pow k n hn]
      _ = c * (Nat.log 2 n + 1) ^ (D - 1) * n ^ k := by simp only [c, mul_pow]; ring
      _ ≤ n * n ^ k := Nat.mul_le_mul_right _ (hc.trans (Nat.pow_log_le_self 2 (by omega)))
      _ = n ^ (k + 1) := (pow_succ' n k).symm

/-- **Ajtai's theorem over finite structures** [Ajtai1983], in the form of
[Fagin, Theorem 7.5, p. 25][Fagin1993] and [Libkin, Exercise 9.13(b), p. 176][Libkin2004]. Let `P`
be a relation symbol of arity `k + 1` in a language `L`. No existential second-order sentence of `L`
whose relation variables have arity at most `k` holds, among the finite structures with at least
`n₀` elements, in exactly those in which `P` has an even number of tuples. -/
theorem not_forall_realize_iff_even_card (P : L.Relations (k + 1)) (Φ : Sentence L)
    (hΦ : ∀ i, Φ.arity i ≤ k) (n₀ : ℕ) :
    ¬ ∀ (M : Type) [L.Structure M] [Finite M], n₀ ≤ Nat.card M →
      (Φ.Realize M ↔
        Even (Nat.card {t : Fin (k + 1) → M // Structure.RelMap P t})) := fun h => by
  obtain ⟨n, hn, hN⟩ := ((eventually_ge_atTop (n₀ + 1)).and
    (eventually_forall_exists_not_realize_iff_card_modEq P Φ hΦ 0)).exists
  obtain ⟨A, -, -, hA⟩ := hN ⟨fun _ _ => ⟨0, by omega⟩, fun _ _ => False⟩
  exact hA ((h (Fin n) (by simpa using by omega)).trans Nat.even_iff)

/-- The arity of `P` must be positive: if `P` has arity `0`, then the first-order sentence `¬ P`
defines "`P` has an even number of tuples". -/
private example (P : L.Relations 0) : ∃ Φ : Sentence L, IsEmpty Φ.Var ∧
    ∀ (M : Type) [L.Structure M], Φ.Realize M ↔
      Even (Nat.card {t : Fin 0 → M // Structure.RelMap P t}) := by
  refine ⟨.ofSentence (∼(P.formula default)), inferInstanceAs (IsEmpty Empty), fun M _ => ?_⟩
  rw [Sentence.realize_ofSentence, Language.Sentence.Realize, Formula.realize_not,
    Formula.realize_rel, Subsingleton.elim (fun i => _) (default : Fin 0 → M)]
  by_cases hP : Structure.RelMap P (default : Fin 0 → M)
  · have : Unique {t : Fin 0 → M // Structure.RelMap P t} :=
      ⟨⟨⟨_, hP⟩⟩, fun _ => Subsingleton.elim _ _⟩
    simp [hP]
  · have : IsEmpty {t : Fin 0 → M // Structure.RelMap P t} :=
      ⟨fun t => hP (Subsingleton.elim t.val default ▸ t.property)⟩
    simp [hP]

end Cslib.Logic.ESO
