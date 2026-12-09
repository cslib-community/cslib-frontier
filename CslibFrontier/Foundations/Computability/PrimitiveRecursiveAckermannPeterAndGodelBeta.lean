/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring.RingNF

/-!
# Primitive Recursive Functions, the Ackermann–Péter Hierarchy, and Gödel's Beta Function

Computable (`0 noncomputable`), zero-`Real`, and zero-`Complex` formalization of classical
primitive recursive arithmetic, fast-growing hierarchy separation, and arithmetic sequence coding:

1. **Skolem (1923) and Gödel's (1931) arity-indexed primitive recursive functions:**
   inductive syntax `PRCode : ℕ → Type` (`zero`, `succ`, `proj`, `comp`, `prec`) with computable
   evaluator `evalPR`, representability predicates `IsPRFun` and `IsPRRel`, and complete closure
   under arithmetic, comparisons, Boolean connectives, bounded sums/products/quantifiers, bounded
   minimization `prBddMinNat`, Euclidean division/remainder, `Nat.gcd`, `Nat.Prime`, `prNthPrime`,
   Cantor's pairing bijection `prCantorPairEquiv : ℕ × ℕ ≃ ℕ`, and course-of-values recursion.
2. **Ackermann (1928), Péter (1935), Robinson (1948), and Grzegorczyk's (1953) hierarchy:**
   computable `ackermannPeter : ℕ → ℕ → ℕ`, exact closed forms (`A_0..A_3`, `A(4, 0) = 13`,
   `A(4, 1) = 65533`), row PR codes `prAckRow m`, bounded-composition separation `AckRowComp m`
   for `m ≥ 1` (plus `m = 0` sharpness), universal PR majorization, and non-primitive-recursiveness
   of both the diagonal `n ↦ A(n, n)` and binary `A(m, n)`.
3. **Gödel's (1931) arithmetic `β`-function and universal evaluator diagonalization:**
   computable `godelBeta c d i := c % (1 + (i + 1) * d)` (`IsPRFun 3`), factorial-modulus CRT
   sequence encoder `godelEncodeList`, verified Gödel numbering `encodePRCodeEmb k : PRCode k ↪ ℕ`
   with left inverse `decodePRCode`, and Kleene–Cantor diagonalization proving no total universal
   evaluator for `PRCode 1` (including computable `universalEvalPR`) is primitive recursive.

## Relationship to existing modules

This module is self-contained over arithmetic Mathlib and intentionally does not import
`Mathlib.Computability.Primrec.*`, `Mathlib.Computability.Ackermann`,
`CslibFrontier/Foundations/Computability/RecursiveInEvalnPrimrec.lean`,
`CslibFrontier/Foundations/Data/Nat/Primrec.lean`,
`CslibFrontier/Foundations/Data/List/Primrec.lean`,
`CslibFrontier/Foundations/Data/BitString/Primrec.lean`, or
`CslibFrontier/Foundations/Data/Nat/InverseAckermann.lean`. The `Primrec` modules build on
Mathlib's `Primrec` for oracle-stage evaluation and datatype encodings, while
`InverseAckermann.lean` defines the CLRS Section 21.4 diagonal Ackermann hierarchy for disjoint-set
analysis rather than the Péter–Robinson two-argument recurrence formalized here. Alongside
zero-`Real` Mathlib APIs, `PRCode`/`IsPRFun`, `prCantorPair`, and `ackermannPeter` are defined here
because `Mathlib.Computability.Primrec.Basic` defines `Nat.Primrec` as a `Prop`-valued predicate
with Szudzik pairing (`Mathlib.Data.Nat.Pairing`: `Nat.pair`/`Nat.unpair`/`Nat.pairEquiv`) built
in as primitive constructors, rather than a `Type`-valued arity-indexed AST `PRCode` supporting
explicit syntax encoding (`encodePRCodeEmb`/`decodePRCode`), universal evaluation
(`universalEvalPR`), and Cantor's quadratic pairing (`prCantorPair`) proved `IsPRFun` from pure
`zero`/`succ`/`proj`/`comp`/`prec`, while `Mathlib.Computability.Ackermann` (`ack`) does not
provide `AckRowComp` level separation or Gödel's `β`-function (`godelBeta`, `godelEncodeList`).

## Main definitions

* `PRCode`, `evalPrecLoop`, `evalPR`, `IsPRFun`, `IsPRRel`: arity-indexed primitive recursive
  syntax, computable denotational evaluator, and representability predicates for functions and
  relations.
* `prBddMinNat`, `prNthPrime`: computable bounded minimization `(μ i < n, P i)` and Euclid-bounded
  `n`-th prime enumeration.
* `prCantorPair`, `prCantorUnpair`, `prCantorPairEquiv`: Cantor's computable quadratic pairing
  bijection `ℕ × ℕ ≃ ℕ` and its integer-square-root inverse.
* `seqPrimeEncode`, `seqPrimeDecode`: computable prime-power prefix sequence encoder and `p_i`-adic
  exponent decoder for course-of-values recursion.
* `ackermannPeter`, `prAckRow`: computable Ackermann–Péter two-argument function and explicit
  `PRCode 1` implementations for every fixed row.
* `AckRowComp`, `evalAckRowComp`, `prMaxVec`, `prSumVec`: bounded-level composition syntax over
  `0`, `succ`, projections, and rows `A_0..A_m`, its evaluator, and tuple max/sum measures.
* `godelBeta`, `godelEncodeList`: Gödel's arithmetic `β`-function and computable factorial-modulus
  Chinese Remainder sequence encoder.
* `encodePRCode`, `decodePRCode`, `encodePRCodeEmb`, `universalEvalPR`: computable injective Gödel
  numbering of `PRCode k`, its verified left inverse, and the total computable universal evaluator
  for `PRCode 1`.

## Main results

* `isPRFun_arith_and_ite_closure`: `prec` evaluation laws and closure of `IsPRFun` under constants,
  composition, `+`, `*`, `^`, `Nat.pred`, truncated `-`, `Nat.factorial`, and conditionals.
* `isPRFun_bounded_ops_and_min_closure`: primitive recursiveness of `=`, `<`, `≤`, Boolean
  connectives, bounded `∑`, `∏`, `∀`, `∃`, and bounded minimization `prBddMinNat`.
* `isPRFun_number_theory_and_nthPrime`: primitive recursiveness of `/`, `%`, `∣`, `Nat.gcd`,
  `Nat.Prime`, and `prNthPrime`, together with strict monotonicity and prime surjectivity of
  `prNthPrime`.
* `prCantorPairEquiv_isPRFun_and_bounds`: roundtrip identities, coordinate lower bounds, and
  primitive recursiveness of `prCantorPair` and `prCantorUnpair`.
* `isPRFun_courseOfValues_recursion`: correctness and primitive recursiveness of `seqPrimeDecode`,
  and closure of `IsPRFun` under course-of-values (strong) primitive recursion.
* `ackermannPeter_closed_forms`: defining recurrence clauses, closed forms for rows `0` through `3`,
  and exact values `A(4, 0) = 13` and `A(4, 1) = 65533`.
* `ackermannPeter_mono_and_nesting`: strict monotonicity in both arguments, nesting inequalities,
  and iteration identities for `ackermannPeter`.
* `ackermannPeter_row_isPRFun`: correctness of `prAckRow m` and primitive recursiveness of every
  fixed row of `ackermannPeter`.
* `ackermannPeter_row_and_grzegorczyk_separation`: strict row dominance, `AckRowComp m` iteration
  majorization, level separation for all `m ≥ 1` on `AckRowComp` (the composition-closure /
  substitution core of Grzegorczyk's (1953) hierarchy over `A_0..A_m`, without bounded primitive
  recursion), and `m = 0` sharpness.
* `evalPR_lt_ackermannPeter_sumVec`: universal majorization of every `PRCode k` by a fixed row of
  `ackermannPeter` at `prSumVec x`.
* `ackermannPeter_not_isPRFun`: eventual diagonal dominance over every unary primitive recursive
  function and non-primitive-recursiveness of diagonal and binary `ackermannPeter`.
* `godelBeta_isPRFun_and_sequence_coding`: primitive recursiveness of `godelBeta` and exact
  sequence coding of arbitrary finite lists and prefixes via `godelEncodeList`.
* `decodePRCode_encodePRCode`: exact left-inverse roundtrip for `decodePRCode` and `encodePRCode`
  and embedding agreement for `encodePRCodeEmb`.
* `no_isPRFun_universal_eval`: Kleene–Cantor diagonal impossibility of any primitive recursive
  total universal evaluator for `PRCode 1`, specialized to `universalEvalPR`.

## References

* G. Cantor (1878), *Ein Beitrag zur Mannigfaltigkeitslehre*, *J. Reine Angew. Math.* 84.
* T. Skolem (1923), *Begründung der elementaren Arithmetik durch die rekurrierende Denkweise ohne
  Anwendung scheinbarer Veränderlichen mit unendlichem Ausdehnungsbereich*,
  *Videnskapsselskapets Skrifter* I, No. 6.
* W. Ackermann (1928), *Zum Hilbertschen Aufbau der reellen Zahlen*, *Math. Ann.* 99.
* K. Gödel (1931), *Über formal unentscheidbare Sätze der Principia Mathematica und verwandter
  Systeme I*, *Monatsh. Math. Phys.* 38.
* R. Péter (1935), *Konstruktion nichtrekursiver Funktionen*, *Math. Ann.* 111.
* S. C. Kleene (1936), *General recursive functions of natural numbers*, *Math. Ann.* 112.
* R. M. Robinson (1948), *Recursion and double recursion*, *Bull. Amer. Math. Soc.* 54.
* A. Grzegorczyk (1953), *Some classes of recursive functions*, *Rozprawy Mat.* 4.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Computability.PrimRecAckermannAndGodelBeta

open scoped BigOperators

/-! ### 1. Skolem–Gödel syntactic `PRCode` calculus and complete closure library -/

/-- Arity-indexed syntactic codes for primitive recursive functions `ℕ^k → ℕ`. -/
inductive PRCode : ℕ → Type
  /-- Constant zero function `(x_0, ..., x_{k-1}) ↦ 0`. -/
  | zero (k : ℕ) : PRCode k
  /-- Unary successor function `x_0 ↦ x_0 + 1`. -/
  | succ : PRCode 1
  /-- Coordinate projection `(x_0, ..., x_{k-1}) ↦ x_i`. -/
  | proj {k : ℕ} (i : Fin k) : PRCode k
  /-- `m`-ary composition `f(g_0(x), ..., g_{m-1}(x))`. -/
  | comp {m k : ℕ} (f : PRCode m) (gs : Fin m → PRCode k) : PRCode k
  /-- Primitive recursion: `F(0, y) = g(y)`, `F(n + 1, y) = h(n, F(n, y), y)`. -/
  | prec {k : ℕ} (g : PRCode k) (h : PRCode (k + 2)) : PRCode (k + 1)

/-- Computable primitive-recursion loop auxiliary for `evalPR`. -/
@[expose] def evalPrecLoop {k : ℕ} (step : (Fin (k + 2) → ℕ) → ℕ)
    (tail : Fin k → ℕ) (base : ℕ) : ℕ → ℕ
  | 0 => base
  | n + 1 => step (Fin.cons n (Fin.cons (evalPrecLoop step tail base n) tail))

/-- Computable denotational evaluator `evalPR c : (Fin k → ℕ) → ℕ` for `c : PRCode k`. -/
@[expose] def evalPR : {k : ℕ} → PRCode k → (Fin k → ℕ) → ℕ
  | _, .zero _, _ => 0
  | _, .succ, x => x 0 + 1
  | _, .proj i, x => x i
  | _, .comp f gs, x => evalPR f (fun j => evalPR (gs j) x)
  | _, .prec g h, x =>
    evalPrecLoop (fun z => evalPR h z) (Fin.tail x) (evalPR g (Fin.tail x)) (x 0)

/-- A `k`-ary function `f : (Fin k → ℕ) → ℕ` is primitive recursive if represented by a
`PRCode k`. -/
@[expose] def IsPRFun (k : ℕ) (f : (Fin k → ℕ) → ℕ) : Prop :=
  ∃ c : PRCode k, ∀ x : Fin k → ℕ, evalPR c x = f x

/-- A `k`-ary relation `P : (Fin k → ℕ) → Prop` is primitive recursive if its `{0, 1}`
characteristic function lies in `IsPRFun k`. -/
@[expose] def IsPRRel (k : ℕ) (P : (Fin k → ℕ) → Prop) : Prop :=
  ∃ c : PRCode k, ∀ x : Fin k → ℕ,
    (P x ↔ evalPR c x = 1) ∧ (evalPR c x = 0 ∨ evalPR c x = 1)

/-- Computable bounded minimization `(μ i < n, P i)` returning the least `i < n` with `P i = true`,
or `n` if none exists. -/
@[expose] def prBddMinNat (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let r := prBddMinNat P n
    if r < n then r else if P n then n else n + 1

private theorem evalPR_prec_zero {k : ℕ} (g : PRCode k) (h : PRCode (k + 2)) (y : Fin k → ℕ) :
    evalPR (.prec g h) (Fin.cons 0 y) = evalPR g y := by
  simp only [evalPR, Fin.cons_zero, Fin.tail_cons, evalPrecLoop]

private theorem evalPR_prec_succ {k : ℕ} (g : PRCode k) (h : PRCode (k + 2))
    (n : ℕ) (y : Fin k → ℕ) :
    evalPR (.prec g h) (Fin.cons (n + 1) y) =
      evalPR h (Fin.cons n (Fin.cons (evalPR (.prec g h) (Fin.cons n y)) y)) := by
  simp only [evalPR, Fin.cons_zero, Fin.tail_cons, evalPrecLoop]

private theorem exists_fin_fun {α : Type} :
    ∀ {m : ℕ} {P : Fin m → α → Prop},
      (∀ j : Fin m, ∃ a : α, P j a) → ∃ f : Fin m → α, ∀ j : Fin m, P j (f j)
  | 0, _, _ => ⟨Fin.elim0, fun j => Fin.elim0 j⟩
  | _ + 1, _, h => by
    obtain ⟨a₀, ha₀⟩ := h 0
    obtain ⟨f, hf⟩ := exists_fin_fun (fun j => h j.succ)
    refine ⟨Fin.cons a₀ f, fun j => ?_⟩
    refine Fin.cases ?_ ?_ j
    · exact ha₀
    · intro i
      exact hf i

private theorem isPRFun_of_eq {k : ℕ} {f g : (Fin k → ℕ) → ℕ}
    (hf : IsPRFun k f) (hfg : ∀ x, f x = g x) : IsPRFun k g := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, fun x => (hc x).trans (hfg x)⟩

private theorem isPRRel_of_iff {k : ℕ} {P Q : (Fin k → ℕ) → Prop}
    (hP : IsPRRel k P) (hPQ : ∀ x, P x ↔ Q x) : IsPRRel k Q := by
  obtain ⟨c, hc⟩ := hP
  exact ⟨c, fun x => ⟨(hPQ x).symm.trans (hc x).left, (hc x).right⟩⟩

private theorem isPRFun_proj {k : ℕ} (i : Fin k) : IsPRFun k (fun x => x i) :=
  ⟨.proj i, fun _ => rfl⟩

private theorem isPRFun_succ : IsPRFun 1 (fun x => x 0 + 1) :=
  ⟨.succ, fun _ => rfl⟩

private theorem isPRFun_comp {m k : ℕ} {f : (Fin m → ℕ) → ℕ} {gs : Fin m → (Fin k → ℕ) → ℕ}
    (hf : IsPRFun m f) (hgs : ∀ j : Fin m, IsPRFun k (gs j)) :
    IsPRFun k (fun x => f (fun j => gs j x)) := by
  obtain ⟨cf, hcf⟩ := hf
  obtain ⟨cgs, hcgs⟩ := exists_fin_fun hgs
  refine ⟨.comp cf cgs, fun x => ?_⟩
  simp only [evalPR, hcf]
  congr 1
  funext j
  exact hcgs j x

private theorem isPRFun_const (k : ℕ) : ∀ c : ℕ, IsPRFun k (fun _ => c)
  | 0 => ⟨.zero k, fun _ => rfl⟩
  | c + 1 => by
    obtain ⟨code, hcode⟩ := isPRFun_const k c
    refine ⟨.comp .succ (fun _ => code), fun x => ?_⟩
    simp only [evalPR, hcode]

private theorem isPRFun_comp1 {k : ℕ} {f : ℕ → ℕ} {g : (Fin k → ℕ) → ℕ}
    (hf : IsPRFun 1 (fun x => f (x 0))) (hg : IsPRFun k g) :
    IsPRFun k (fun x => f (g x)) :=
  isPRFun_comp (gs := fun _ => g) hf (fun _ => hg)

private theorem isPRFun_comp2 {k : ℕ} {f : ℕ → ℕ → ℕ} {g₁ g₂ : (Fin k → ℕ) → ℕ}
    (hf : IsPRFun 2 (fun x => f (x 0) (x 1))) (hg₁ : IsPRFun k g₁) (hg₂ : IsPRFun k g₂) :
    IsPRFun k (fun x => f (g₁ x) (g₂ x)) := by
  have hgs : ∀ j : Fin 2, IsPRFun k (if j.val = 0 then g₁ else g₂) := fun j => by
    fin_cases j
    · exact hg₁
    · exact hg₂
  exact isPRFun_of_eq (isPRFun_comp hf hgs) fun _ => rfl

private theorem isPRFun_comp3 {k : ℕ} {f : ℕ → ℕ → ℕ → ℕ} {g₁ g₂ g₃ : (Fin k → ℕ) → ℕ}
    (hf : IsPRFun 3 (fun x => f (x 0) (x 1) (x 2)))
    (hg₁ : IsPRFun k g₁) (hg₂ : IsPRFun k g₂) (hg₃ : IsPRFun k g₃) :
    IsPRFun k (fun x => f (g₁ x) (g₂ x) (g₃ x)) := by
  have hgs : ∀ j : Fin 3,
      IsPRFun k (if j.val = 0 then g₁ else if j.val = 1 then g₂ else g₃) := fun j => by
    fin_cases j
    · exact hg₁
    · exact hg₂
    · exact hg₃
  exact isPRFun_of_eq (isPRFun_comp hf hgs) fun _ => rfl

private theorem isPRRel_comp {m k : ℕ} {P : (Fin m → ℕ) → Prop} {gs : Fin m → (Fin k → ℕ) → ℕ}
    (hP : IsPRRel m P) (hgs : ∀ j : Fin m, IsPRFun k (gs j)) :
    IsPRRel k (fun x => P (fun j => gs j x)) := by
  obtain ⟨cP, hcP⟩ := hP
  obtain ⟨cgs, hcgs⟩ := exists_fin_fun hgs
  refine ⟨.comp cP cgs, fun x => ?_⟩
  have harg : (fun j => evalPR (cgs j) x) = (fun j => gs j x) := funext fun j => hcgs j x
  simpa only [evalPR, harg] using hcP (fun j => gs j x)

private theorem isPRRel_comp1 {k : ℕ} {P : ℕ → Prop} {g : (Fin k → ℕ) → ℕ}
    (hP : IsPRRel 1 (fun x => P (x 0))) (hg : IsPRFun k g) :
    IsPRRel k (fun x => P (g x)) :=
  isPRRel_comp (gs := fun _ => g) hP (fun _ => hg)

private theorem isPRRel_comp2 {k : ℕ} {P : ℕ → ℕ → Prop} {g₁ g₂ : (Fin k → ℕ) → ℕ}
    (hP : IsPRRel 2 (fun x => P (x 0) (x 1))) (hg₁ : IsPRFun k g₁) (hg₂ : IsPRFun k g₂) :
    IsPRRel k (fun x => P (g₁ x) (g₂ x)) := by
  have hgs : ∀ j : Fin 2, IsPRFun k (if j.val = 0 then g₁ else g₂) := fun j => by
    fin_cases j
    · exact hg₁
    · exact hg₂
  exact isPRRel_of_iff (isPRRel_comp hP hgs) fun _ => Iff.rfl

private theorem isPRFun_prec {k : ℕ} {g : (Fin k → ℕ) → ℕ} {h : (Fin (k + 2) → ℕ) → ℕ}
    {F : (Fin (k + 1) → ℕ) → ℕ} (hg : IsPRFun k g) (hh : IsPRFun (k + 2) h)
    (h0 : ∀ y : Fin k → ℕ, F (Fin.cons 0 y) = g y)
    (hs : ∀ (n : ℕ) (y : Fin k → ℕ),
      F (Fin.cons (n + 1) y) = h (Fin.cons n (Fin.cons (F (Fin.cons n y)) y))) :
    IsPRFun (k + 1) F := by
  obtain ⟨cg, hcg⟩ := hg
  obtain ⟨ch, hch⟩ := hh
  refine ⟨.prec cg ch, fun x => ?_⟩
  rw [← Fin.cons_self_tail x]
  generalize x 0 = n
  generalize Fin.tail x = y
  induction n with
  | zero => rw [evalPR_prec_zero, hcg, h0]
  | succ n ih => rw [evalPR_prec_succ, hch, ih, hs]

private theorem isPRFun_add : IsPRFun 2 (fun x => x 0 + x 1) := by
  refine isPRFun_prec (isPRFun_proj (0 : Fin 1))
    (isPRFun_comp1 isPRFun_succ (isPRFun_proj (1 : Fin 3)))
    (fun y => by simp only [Fin.cons_zero, Fin.cons_one, Nat.zero_add])
    (fun n y => by
      simp only [Fin.cons_zero, Fin.cons_one]
      omega)

private theorem isPRFun_mul : IsPRFun 2 (fun x => x 0 * x 1) := by
  refine isPRFun_prec (isPRFun_const 1 0)
    (isPRFun_comp2 isPRFun_add (isPRFun_proj (1 : Fin 3)) (isPRFun_proj (2 : Fin 3)))
    (fun y => by simp only [Fin.cons_zero, Nat.zero_mul])
    (fun n y => by
      simp only [Fin.cons_zero, Fin.cons_one, Nat.succ_mul]
      rfl)

private theorem isPRFun_rpow : IsPRFun 2 (fun x => x 1 ^ x 0) := by
  refine isPRFun_prec (isPRFun_const 1 1)
    (isPRFun_comp2 isPRFun_mul (isPRFun_proj (1 : Fin 3)) (isPRFun_proj (2 : Fin 3)))
    (fun y => by simp only [Fin.cons_zero, pow_zero])
    (fun n y => by
      simp only [Fin.cons_zero, Fin.cons_one, pow_succ]
      rfl)

private theorem isPRFun_pow : IsPRFun 2 (fun x => x 0 ^ x 1) :=
  isPRFun_comp2 (f := fun a b => b ^ a) isPRFun_rpow
    (isPRFun_proj (1 : Fin 2)) (isPRFun_proj (0 : Fin 2))

private theorem isPRFun_pred : IsPRFun 1 (fun x => Nat.pred (x 0)) := by
  refine isPRFun_prec (isPRFun_const 0 0) (isPRFun_proj (0 : Fin 2))
    (fun _ => rfl) (fun _ _ => rfl)

private theorem isPRFun_rsub : IsPRFun 2 (fun x => x 1 - x 0) := by
  refine isPRFun_prec (isPRFun_proj (0 : Fin 1))
    (isPRFun_comp1 isPRFun_pred (isPRFun_proj (1 : Fin 3)))
    (fun y => by simp only [Fin.cons_zero, Fin.cons_one, Nat.sub_zero])
    (fun n y => by
      simp only [Fin.cons_zero, Fin.cons_one, Nat.sub_succ])

private theorem isPRFun_sub : IsPRFun 2 (fun x => x 0 - x 1) :=
  isPRFun_comp2 (f := fun a b => b - a) isPRFun_rsub
    (isPRFun_proj (1 : Fin 2)) (isPRFun_proj (0 : Fin 2))

private theorem isPRFun_factorial : IsPRFun 1 (fun x => Nat.factorial (x 0)) := by
  refine isPRFun_prec (isPRFun_const 0 1)
    (isPRFun_comp2 isPRFun_mul
      (isPRFun_comp1 isPRFun_succ (isPRFun_proj (0 : Fin 2)))
      (isPRFun_proj (1 : Fin 2)))
    (fun _ => rfl)
    (fun n _ => by
      simp only [Fin.cons_zero, Fin.cons_one, Nat.factorial_succ])

private def prSignNat (n : ℕ) : ℕ := if n = 0 then 0 else 1

private def prIsZeroNat (n : ℕ) : ℕ := if n = 0 then 1 else 0

private theorem isPRFun_sign : IsPRFun 1 (fun x => prSignNat (x 0)) := by
  refine isPRFun_prec (isPRFun_const 0 0) (isPRFun_const 2 1)
    (fun _ => rfl) (fun _ _ => rfl)

private theorem isPRFun_isZero : IsPRFun 1 (fun x => prIsZeroNat (x 0)) := by
  refine isPRFun_prec (isPRFun_const 0 1) (isPRFun_const 2 0)
    (fun _ => rfl) (fun _ _ => rfl)

private theorem isPRFun_ite {k : ℕ} {P : (Fin k → ℕ) → Prop} [DecidablePred P]
    {f g : (Fin k → ℕ) → ℕ} (hP : IsPRRel k P) (hf : IsPRFun k f) (hg : IsPRFun k g) :
    IsPRFun k (fun x => if P x then f x else g x) := by
  obtain ⟨cP, hcP⟩ := hP
  have hchar : IsPRFun k (fun x => evalPR cP x) := ⟨cP, fun _ => rfl⟩
  have hnot : IsPRFun k (fun x => prIsZeroNat (evalPR cP x)) :=
    isPRFun_comp1 isPRFun_isZero hchar
  have hcomb := isPRFun_comp2 isPRFun_add
    (isPRFun_comp2 isPRFun_mul hchar hf)
    (isPRFun_comp2 isPRFun_mul hnot hg)
  refine isPRFun_of_eq hcomb fun x => ?_
  obtain ⟨hiff, h01⟩ := hcP x
  by_cases hPx : P x
  · have h1 : evalPR cP x = 1 := hiff.mp hPx
    simp only [hPx, h1, prIsZeroNat, ↓reduceIte, one_mul, Nat.one_ne_zero, zero_mul, add_zero]
  · have h0 : evalPR cP x = 0 := by
      rcases h01 with h0 | h1
      · exact h0
      · exact (hPx (hiff.mpr h1)).elim
    simp only [hPx, h0, prIsZeroNat, ↓reduceIte, zero_mul, one_mul, zero_add]

/-- **Basic & Arithmetic Primitive-Recursive Closure:** `evalPR` obeys the standard `prec`
equations, and `IsPRFun` is closed under constants, composition, `+`, `*`, `^`, `Nat.pred`,
truncated `-`, `Nat.factorial`, and `if-then-else`. -/
theorem isPRFun_arith_and_ite_closure :
    (∀ {k : ℕ} (g : PRCode k) (h : PRCode (k + 2)) (n : ℕ) (y : Fin k → ℕ),
      evalPR (.prec g h) (Fin.cons 0 y) = evalPR g y ∧
      evalPR (.prec g h) (Fin.cons (n + 1) y) =
        evalPR h (Fin.cons n (Fin.cons (evalPR (.prec g h) (Fin.cons n y)) y))) ∧
    (∀ (k c : ℕ), IsPRFun k (fun _ => c)) ∧
    (∀ {m k : ℕ} {f : (Fin m → ℕ) → ℕ} {gs : Fin m → (Fin k → ℕ) → ℕ},
      IsPRFun m f → (∀ j : Fin m, IsPRFun k (gs j)) →
        IsPRFun k (fun x => f (fun j => gs j x))) ∧
    IsPRFun 2 (fun x => x 0 + x 1) ∧
    IsPRFun 2 (fun x => x 0 * x 1) ∧
    IsPRFun 2 (fun x => x 0 ^ x 1) ∧
    IsPRFun 1 (fun x => Nat.pred (x 0)) ∧
    IsPRFun 2 (fun x => x 0 - x 1) ∧
    IsPRFun 1 (fun x => Nat.factorial (x 0)) ∧
    ∀ {k : ℕ} {P : (Fin k → ℕ) → Prop} [DecidablePred P] {f g : (Fin k → ℕ) → ℕ},
      IsPRRel k P → IsPRFun k f → IsPRFun k g →
        IsPRFun k (fun x => if P x then f x else g x) :=
  ⟨fun g h n y => ⟨evalPR_prec_zero g h y, evalPR_prec_succ g h n y⟩,
   isPRFun_const, isPRFun_comp, isPRFun_add, isPRFun_mul, isPRFun_pow,
   isPRFun_pred, isPRFun_sub, isPRFun_factorial, isPRFun_ite⟩

private theorem isPRRel_le : IsPRRel 2 (fun x => x 0 ≤ x 1) := by
  obtain ⟨c, hc⟩ := isPRFun_comp1 isPRFun_isZero isPRFun_sub
  refine ⟨c, fun x => ?_⟩
  rw [hc x]
  simp only [prIsZeroNat]
  by_cases h : x 0 - x 1 = 0
  · simp only [h, ↓reduceIte, Nat.sub_eq_zero_iff_le.mp h, or_true, and_self]
  · have hle : ¬ x 0 ≤ x 1 := fun hle => h (Nat.sub_eq_zero_of_le hle)
    simp only [h, ↓reduceIte, hle, Nat.zero_ne_one, true_or, and_self]

private theorem isPRRel_lt : IsPRRel 2 (fun x => x 0 < x 1) :=
  isPRRel_of_iff
    (isPRRel_comp2 isPRRel_le (isPRFun_comp1 isPRFun_succ (isPRFun_proj (0 : Fin 2)))
      (isPRFun_proj (1 : Fin 2)))
    (fun _ => Iff.rfl)

private theorem isPRRel_not {k : ℕ} {P : (Fin k → ℕ) → Prop} (hP : IsPRRel k P) :
    IsPRRel k (fun x => ¬ P x) := by
  obtain ⟨cP, hcP⟩ := hP
  obtain ⟨c, hc⟩ := isPRFun_comp1 isPRFun_isZero ⟨cP, fun _ => rfl⟩
  refine ⟨c, fun x => ?_⟩
  rw [hc x]
  simp only [prIsZeroNat]
  obtain ⟨hiff, h01⟩ := hcP x
  rcases h01 with h0 | h1
  · have hnP : ¬ P x := fun h => by rw [hiff.mp h] at h0; exact Nat.one_ne_zero h0
    simp only [h0, ↓reduceIte, hnP, not_false_eq_true, or_true, and_self]
  · have hPx : P x := hiff.mpr h1
    simp only [h1, Nat.one_ne_zero, ↓reduceIte, hPx, not_true_eq_false, Nat.zero_ne_one,
      true_or, and_self]

private theorem isPRRel_and {k : ℕ} {P Q : (Fin k → ℕ) → Prop}
    (hP : IsPRRel k P) (hQ : IsPRRel k Q) : IsPRRel k (fun x => P x ∧ Q x) := by
  obtain ⟨cP, hcP⟩ := hP
  obtain ⟨cQ, hcQ⟩ := hQ
  obtain ⟨c, hc⟩ := isPRFun_comp2 isPRFun_mul ⟨cP, fun _ => rfl⟩ ⟨cQ, fun _ => rfl⟩
  refine ⟨c, fun x => ?_⟩
  rw [hc x]
  obtain ⟨hPiff, hP01⟩ := hcP x
  obtain ⟨hQiff, hQ01⟩ := hcQ x
  rcases hP01 with hP | hP <;> rcases hQ01 with hQ | hQ <;>
    simp only [hP, hQ, hPiff, hQiff, mul_zero, mul_one, Nat.zero_ne_one, and_false, false_and,
      and_self, true_or, or_true]

private theorem isPRRel_or {k : ℕ} {P Q : (Fin k → ℕ) → Prop}
    (hP : IsPRRel k P) (hQ : IsPRRel k Q) : IsPRRel k (fun x => P x ∨ Q x) := by
  obtain ⟨cP, hcP⟩ := hP
  obtain ⟨cQ, hcQ⟩ := hQ
  obtain ⟨c, hc⟩ := isPRFun_comp1 isPRFun_sign
    (isPRFun_comp2 isPRFun_add ⟨cP, fun _ => rfl⟩ ⟨cQ, fun _ => rfl⟩)
  refine ⟨c, fun x => ?_⟩
  rw [hc x]
  simp only [prSignNat]
  obtain ⟨hPiff, hP01⟩ := hcP x
  obtain ⟨hQiff, hQ01⟩ := hcQ x
  rcases hP01 with hP | hP <;> rcases hQ01 with hQ | hQ <;>
    simp only [hP, hQ, hPiff, hQiff, add_zero, zero_add, Nat.zero_ne_one,
      Nat.one_ne_zero, Nat.reduceEqDiff, ↓reduceIte, or_false, or_self, or_true, and_self]

private theorem isPRRel_eq : IsPRRel 2 (fun x => x 0 = x 1) :=
  isPRRel_of_iff
    (isPRRel_and isPRRel_le
      (isPRRel_comp2 isPRRel_le (isPRFun_proj (1 : Fin 2)) (isPRFun_proj (0 : Fin 2))))
    (fun _ => Nat.le_antisymm_iff.symm)

private theorem isPRFun_bddSum {k : ℕ} {f : (Fin (k + 1) → ℕ) → ℕ} (hf : IsPRFun (k + 1) f) :
    IsPRFun (k + 1) (fun x => ∑ i ∈ Finset.range (x 0), f (Fin.cons i (Fin.tail x))) := by
  have hstep : IsPRFun (k + 2) (fun z => z 1 + f (Fin.cons (z 0) (Fin.tail (Fin.tail z)))) := by
    refine isPRFun_comp2 isPRFun_add (isPRFun_proj (1 : Fin (k + 2))) ?_
    refine isPRFun_of_eq (isPRFun_comp (gs := fun j =>
        Fin.cases (fun z : Fin (k + 2) → ℕ => z 0)
          (fun i z => z i.succ.succ) j) hf (fun j => ?_)) ?_
    · refine Fin.cases (isPRFun_proj (0 : Fin (k + 2))) (fun i => isPRFun_proj i.succ.succ) j
    · intro z
      congr 1
      funext j
      refine Fin.cases rfl (fun _ => rfl) j
  refine isPRFun_prec (isPRFun_const k 0) hstep ?_ ?_
  · intro y
    simp only [Fin.cons_zero, Finset.range_zero, Finset.sum_empty]
  · intro n y
    simp only [Fin.cons_zero, Fin.cons_one, Fin.tail_cons, Finset.sum_range_succ]

private theorem isPRFun_bddProd {k : ℕ} {f : (Fin (k + 1) → ℕ) → ℕ} (hf : IsPRFun (k + 1) f) :
    IsPRFun (k + 1) (fun x => ∏ i ∈ Finset.range (x 0), f (Fin.cons i (Fin.tail x))) := by
  have hstep : IsPRFun (k + 2) (fun z => z 1 * f (Fin.cons (z 0) (Fin.tail (Fin.tail z)))) := by
    refine isPRFun_comp2 isPRFun_mul (isPRFun_proj (1 : Fin (k + 2))) ?_
    refine isPRFun_of_eq (isPRFun_comp (gs := fun j =>
        Fin.cases (fun z : Fin (k + 2) → ℕ => z 0)
          (fun i z => z i.succ.succ) j) hf (fun j => ?_)) ?_
    · refine Fin.cases (isPRFun_proj (0 : Fin (k + 2))) (fun i => isPRFun_proj i.succ.succ) j
    · intro z
      congr 1
      funext j
      refine Fin.cases rfl (fun _ => rfl) j
  refine isPRFun_prec (isPRFun_const k 1) hstep ?_ ?_
  · intro y
    simp only [Fin.cons_zero, Finset.range_zero, Finset.prod_empty]
  · intro n y
    simp only [Fin.cons_zero, Fin.cons_one, Fin.tail_cons, Finset.prod_range_succ]

private theorem isPRRel_bddForall {k : ℕ} {P : (Fin (k + 1) → ℕ) → Prop} (hP : IsPRRel (k + 1) P) :
    IsPRRel (k + 1) (fun x => ∀ i < x 0, P (Fin.cons i (Fin.tail x))) := by
  obtain ⟨cP, hcP⟩ := hP
  obtain ⟨c, hc⟩ := isPRFun_bddProd ⟨cP, fun _ => rfl⟩
  refine ⟨c, fun x => ?_⟩
  rw [hc x]
  have h01 : ∀ n, (∏ i ∈ Finset.range n, evalPR cP (Fin.cons i (Fin.tail x))) = 0 ∨
      (∏ i ∈ Finset.range n, evalPR cP (Fin.cons i (Fin.tail x))) = 1 := by
    intro n
    induction n with
    | zero => simp only [Finset.range_zero, Finset.prod_empty, or_true]
    | succ n ih =>
      rw [Finset.prod_range_succ]
      rcases ih with h | h <;> rcases (hcP (Fin.cons n (Fin.tail x))).right with h' | h' <;>
        simp only [h, h', mul_zero, mul_one, true_or, or_true]
  refine ⟨?_, h01 (x 0)⟩
  constructor
  · intro h
    refine Finset.prod_eq_one fun i hi => ?_
    exact (hcP (Fin.cons i (Fin.tail x))).left.mp (h i (Finset.mem_range.mp hi))
  · intro h i hi
    dsimp only at h
    have hmem : i ∈ Finset.range (x 0) := Finset.mem_range.mpr hi
    have hfactor : evalPR cP (Fin.cons i (Fin.tail x)) = 1 := by
      rcases (hcP (Fin.cons i (Fin.tail x))).right with h0 | h1
      · have hprod0 : ∏ j ∈ Finset.range (x 0), evalPR cP (Fin.cons j (Fin.tail x)) = 0 :=
          Finset.prod_eq_zero hmem h0
        rw [hprod0] at h
        exact (Nat.zero_ne_one h).elim
      · exact h1
    exact (hcP (Fin.cons i (Fin.tail x))).left.mpr hfactor

private theorem isPRRel_bddExists {k : ℕ} {P : (Fin (k + 1) → ℕ) → Prop} (hP : IsPRRel (k + 1) P) :
    IsPRRel (k + 1) (fun x => ∃ i < x 0, P (Fin.cons i (Fin.tail x))) := by
  obtain ⟨cP, hcP⟩ := hP
  obtain ⟨c, hc⟩ := isPRFun_comp1 isPRFun_sign (isPRFun_bddSum ⟨cP, fun _ => rfl⟩)
  refine ⟨c, fun x => ?_⟩
  rw [hc x]
  simp only [prSignNat]
  by_cases hsum : (∑ i ∈ Finset.range (x 0), evalPR cP (Fin.cons i (Fin.tail x))) = 0
  · simp only [hsum, ↓reduceIte, Nat.zero_ne_one, iff_false, not_exists, true_or, and_true]
    rintro i ⟨hi, hPi⟩
    have h1 : evalPR cP (Fin.cons i (Fin.tail x)) = 1 :=
      (hcP (Fin.cons i (Fin.tail x))).left.mp hPi
    have h0 := Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_range.mpr hi)
    rw [h1] at h0
    exact Nat.one_ne_zero h0
  · simp only [hsum, ↓reduceIte, iff_true, or_true, and_true]
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    refine ⟨i, Finset.mem_range.mp hi, ?_⟩
    rcases (hcP (Fin.cons i (Fin.tail x))).right with h0 | h1
    · exact (hne h0).elim
    · exact (hcP (Fin.cons i (Fin.tail x))).left.mpr h1

private theorem prBddMinNat_spec (P : ℕ → Bool) (n : ℕ) :
    prBddMinNat P n ≤ n ∧
    (prBddMinNat P n < n → P (prBddMinNat P n) = true) ∧
    ∀ i < prBddMinNat P n, P i = false := by
  induction n with
  | zero =>
    refine ⟨Nat.le_refl 0, fun h => (Nat.not_lt_zero _ h).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨hle, htrue, hfalse⟩ := ih
    simp only [prBddMinNat]
    split_ifs with hr hPn
    · exact ⟨Nat.le_succ_of_le (Nat.le_of_lt hr), fun _ => htrue hr, hfalse⟩
    · have heq : prBddMinNat P n = n := Nat.le_antisymm hle (Nat.not_lt.mp hr)
      refine ⟨Nat.le_succ n, fun _ => hPn, fun i hi => hfalse i (by rw [heq]; exact hi)⟩
    · have heq : prBddMinNat P n = n := Nat.le_antisymm hle (Nat.not_lt.mp hr)
      refine ⟨Nat.le_refl _, fun h => (Nat.lt_irrefl _ h).elim, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hfalse i (by rw [heq]; exact hlt)
      · exact Bool.eq_false_iff.mpr hPn

private theorem prBddMinNat_eq_of_least {P : ℕ → Bool} {n m : ℕ}
    (hm : m < n) (hPm : P m = true) (hleast : ∀ i < m, P i = false) :
    prBddMinNat P n = m := by
  obtain ⟨_, htrue, hfalse⟩ := prBddMinNat_spec P n
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := htrue (Nat.lt_trans hlt hm)
    have h2 := hleast (prBddMinNat P n) hlt
    rw [h1] at h2
    exact Bool.noConfusion h2
  · have h2 := hfalse m hgt
    rw [hPm] at h2
    exact Bool.noConfusion h2

private theorem prBddMinNat_eq_bound {P : ℕ → Bool} {n : ℕ}
    (hnone : ∀ i < n, P i = false) : prBddMinNat P n = n := by
  obtain ⟨hle, htrue, _⟩ := prBddMinNat_spec P n
  by_contra hne
  have hlt : prBddMinNat P n < n := Nat.lt_of_le_of_ne hle hne
  have h1 := htrue hlt
  have h2 := hnone (prBddMinNat P n) hlt
  rw [h1] at h2
  exact Bool.noConfusion h2

private theorem isPRFun_prBddMinNat {k : ℕ} (P : (Fin (k + 1) → ℕ) → Bool)
    (hP : IsPRRel (k + 1) (fun x => P x = true)) :
    IsPRFun (k + 1) (fun x => prBddMinNat (fun i => P (Fin.cons i (Fin.tail x))) (x 0)) := by
  have hPstep : IsPRRel (k + 2) (fun z => P (Fin.cons (z 0) (Fin.tail (Fin.tail z))) = true) := by
    refine isPRRel_of_iff (isPRRel_comp (gs := fun j =>
        Fin.cases (fun z : Fin (k + 2) → ℕ => z 0)
          (fun i z => z i.succ.succ) j) hP (fun j => ?_)) ?_
    · refine Fin.cases (isPRFun_proj (0 : Fin (k + 2))) (fun i => isPRFun_proj i.succ.succ) j
    · intro z
      have harg : (fun j : Fin (k + 1) =>
          Fin.cases (fun z : Fin (k + 2) → ℕ => z 0) (fun i z => z i.succ.succ) j z) =
          Fin.cons (z 0) (Fin.tail (Fin.tail z)) := by
        funext j
        refine Fin.cases rfl (fun _ => rfl) j
      rw [harg]
  have hinner : IsPRFun (k + 2) (fun z =>
      if P (Fin.cons (z 0) (Fin.tail (Fin.tail z))) = true then z 0 else z 0 + 1) :=
    isPRFun_ite hPstep (isPRFun_proj (0 : Fin (k + 2)))
      (isPRFun_comp1 isPRFun_succ (isPRFun_proj (0 : Fin (k + 2))))
  have hlt : IsPRRel (k + 2) (fun z => z 1 < z 0) :=
    isPRRel_comp2 isPRRel_lt (isPRFun_proj (1 : Fin (k + 2))) (isPRFun_proj (0 : Fin (k + 2)))
  have hstep : IsPRFun (k + 2) (fun z =>
      if z 1 < z 0 then z 1
      else if P (Fin.cons (z 0) (Fin.tail (Fin.tail z))) = true then z 0 else z 0 + 1) :=
    isPRFun_ite hlt (isPRFun_proj (1 : Fin (k + 2))) hinner
  refine isPRFun_prec (isPRFun_const k 0) hstep ?_ ?_
  · intro y
    simp only [Fin.cons_zero, prBddMinNat]
  · intro n y
    simp only [Fin.cons_zero, Fin.cons_one, Fin.tail_cons, prBddMinNat]

/-- **Comparison, Boolean, Bounded-Operator, & Bounded-Minimization Closure:** `=`, `<`, `≤` are
primitive recursive; `IsPRRel` is closed under `¬`, `∧`, `∨`, bounded `∀ i < x 0`, and bounded
`∃ i < x 0`; and `IsPRFun` is closed under bounded `∑_{i < x 0}`, bounded `∏_{i < x 0}`, and
bounded minimization `prBddMinNat`. -/
theorem isPRFun_bounded_ops_and_min_closure :
    IsPRRel 2 (fun x => x 0 = x 1) ∧
    IsPRRel 2 (fun x => x 0 < x 1) ∧
    IsPRRel 2 (fun x => x 0 ≤ x 1) ∧
    (∀ {k : ℕ} {P Q : (Fin k → ℕ) → Prop}, IsPRRel k P → IsPRRel k Q →
      IsPRRel k (fun x => ¬ P x) ∧ IsPRRel k (fun x => P x ∧ Q x) ∧
        IsPRRel k (fun x => P x ∨ Q x)) ∧
    (∀ {k : ℕ} {f : (Fin (k + 1) → ℕ) → ℕ}, IsPRFun (k + 1) f →
      IsPRFun (k + 1) (fun x => ∑ i ∈ Finset.range (x 0), f (Fin.cons i (Fin.tail x))) ∧
      IsPRFun (k + 1) (fun x => ∏ i ∈ Finset.range (x 0), f (Fin.cons i (Fin.tail x)))) ∧
    (∀ {k : ℕ} {P : (Fin (k + 1) → ℕ) → Prop}, IsPRRel (k + 1) P →
      IsPRRel (k + 1) (fun x => ∀ i < x 0, P (Fin.cons i (Fin.tail x))) ∧
      IsPRRel (k + 1) (fun x => ∃ i < x 0, P (Fin.cons i (Fin.tail x)))) ∧
    (∀ {k : ℕ} (P : (Fin (k + 1) → ℕ) → Bool),
      IsPRRel (k + 1) (fun x => P x = true) →
      IsPRFun (k + 1) (fun x => prBddMinNat (fun i => P (Fin.cons i (Fin.tail x))) (x 0))) ∧
    ∀ (P : ℕ → Bool) (n : ℕ),
      prBddMinNat P n ≤ n ∧
      (prBddMinNat P n < n → P (prBddMinNat P n) = true) ∧
      ∀ i < prBddMinNat P n, P i = false :=
  ⟨isPRRel_eq, isPRRel_lt, isPRRel_le,
   fun hP hQ => ⟨isPRRel_not hP, isPRRel_and hP hQ, isPRRel_or hP hQ⟩,
   fun hf => ⟨isPRFun_bddSum hf, isPRFun_bddProd hf⟩,
   fun hP => ⟨isPRRel_bddForall hP, isPRRel_bddExists hP⟩,
   isPRFun_prBddMinNat, prBddMinNat_spec⟩

/-- Computable `n`-th prime function `prNthPrime : ℕ → ℕ` via Euclid's factorial bound `p! + 1`. -/
@[expose] def prNthPrime : ℕ → ℕ
  | 0 => 2
  | n + 1 =>
    let p := prNthPrime n
    prBddMinNat (fun m => decide (p < m ∧ Nat.Prime m)) (Nat.factorial p + 2)

private theorem isPRFun_div : IsPRFun 2 (fun x => x 0 / x 1) := by
  let P : (Fin 3 → ℕ) → Bool := fun z => decide (z 1 < (z 0 + 1) * z 2)
  have hP : IsPRRel 3 (fun z => P z = true) := by
    refine isPRRel_of_iff
      (isPRRel_comp2 isPRRel_lt (isPRFun_proj (1 : Fin 3))
        (isPRFun_comp2 isPRFun_mul
          (isPRFun_comp1 isPRFun_succ (isPRFun_proj (0 : Fin 3)))
          (isPRFun_proj (2 : Fin 3)))) ?_
    intro z
    simp only [P, decide_eq_true_eq]
  have hmin := isPRFun_prBddMinNat P hP
  have hmin2 : IsPRFun 2 (fun x =>
      prBddMinNat (fun q => decide (x 0 < (q + 1) * x 1)) (x 0 + 1)) := by
    have hcomp := isPRFun_comp3
      (f := fun bound a b => prBddMinNat (fun q => decide (a < (q + 1) * b)) bound)
      (isPRFun_of_eq hmin fun z => by
        simp only [P, Fin.cons_zero, Fin.cons_one]
        rfl)
      (isPRFun_comp1 isPRFun_succ (isPRFun_proj (0 : Fin 2)))
      (isPRFun_proj (0 : Fin 2))
      (isPRFun_proj (1 : Fin 2))
    exact hcomp
  have hb0 : IsPRRel 2 (fun x => x 1 = 0) :=
    isPRRel_comp2 isPRRel_eq (isPRFun_proj (1 : Fin 2)) (isPRFun_const 2 0)
  refine isPRFun_of_eq (isPRFun_ite hb0 (isPRFun_const 2 0) hmin2) fun x => ?_
  by_cases h0 : x 1 = 0
  · simp only [h0, ↓reduceIte, Nat.div_zero]
  · simp only [h0, ↓reduceIte]
    have hbpos : 0 < x 1 := Nat.pos_of_ne_zero h0
    refine prBddMinNat_eq_of_least ?_ ?_ ?_
    · exact Nat.lt_succ_of_le (Nat.div_le_self (x 0) (x 1))
    · simp only [decide_eq_true_eq]
      have hdm := Nat.div_add_mod (x 0) (x 1)
      have hlt := Nat.mod_lt (x 0) hbpos
      rw [Nat.add_mul, one_mul, mul_comm (x 0 / x 1)]
      omega
    · intro q hq
      simp only [decide_eq_false_iff_not, not_lt]
      have hle : (q + 1) * x 1 ≤ (x 0 / x 1) * x 1 :=
        Nat.mul_le_mul_right (x 1) hq
      rw [mul_comm (x 0 / x 1)] at hle
      exact le_trans hle (Nat.mul_div_le (x 0) (x 1))

private theorem isPRFun_mod : IsPRFun 2 (fun x => x 0 % x 1) := by
  refine isPRFun_of_eq
    (isPRFun_comp2 isPRFun_sub (isPRFun_proj (0 : Fin 2))
      (isPRFun_comp2 isPRFun_mul (isPRFun_proj (1 : Fin 2)) isPRFun_div)) fun x => ?_
  have h := Nat.div_add_mod (x 0) (x 1)
  omega

private theorem isPRRel_dvd : IsPRRel 2 (fun x => x 0 ∣ x 1) := by
  refine isPRRel_of_iff
    (isPRRel_comp2 isPRRel_eq
      (isPRFun_comp2 isPRFun_mod (isPRFun_proj (1 : Fin 2)) (isPRFun_proj (0 : Fin 2)))
      (isPRFun_const 2 0)) fun _ => Nat.dvd_iff_mod_eq_zero.symm

private theorem isPRFun_gcd : IsPRFun 2 (fun x => Nat.gcd (x 0) (x 1)) := by
  let P : (Fin 3 → ℕ) → Bool :=
    fun z => decide ((z 1 + z 2 - z 0) ∣ z 1 ∧ (z 1 + z 2 - z 0) ∣ z 2)
  have hsub : IsPRFun 3 (fun z => z 1 + z 2 - z 0) :=
    isPRFun_comp2 isPRFun_sub
      (isPRFun_comp2 isPRFun_add (isPRFun_proj (1 : Fin 3)) (isPRFun_proj (2 : Fin 3)))
      (isPRFun_proj (0 : Fin 3))
  have hP : IsPRRel 3 (fun z => P z = true) := by
    refine isPRRel_of_iff
      (isPRRel_and
        (isPRRel_comp2 isPRRel_dvd hsub (isPRFun_proj (1 : Fin 3)))
        (isPRRel_comp2 isPRRel_dvd hsub (isPRFun_proj (2 : Fin 3)))) ?_
    intro z
    simp only [P, decide_eq_true_eq]
  have hmin := isPRFun_prBddMinNat P hP
  have hmin2 : IsPRFun 2 (fun x =>
      x 0 + x 1 -
        prBddMinNat (fun k => decide ((x 0 + x 1 - k) ∣ x 0 ∧ (x 0 + x 1 - k) ∣ x 1))
          (x 0 + x 1)) := by
    have hcomp := isPRFun_comp3
      (f := fun bound a b =>
        prBddMinNat (fun k => decide ((a + b - k) ∣ a ∧ (a + b - k) ∣ b)) bound)
      (isPRFun_of_eq hmin fun z => by
        simp only [P, Fin.cons_zero, Fin.cons_one]
        rfl)
      isPRFun_add (isPRFun_proj (0 : Fin 2)) (isPRFun_proj (1 : Fin 2))
    exact isPRFun_comp2 isPRFun_sub isPRFun_add hcomp
  have hs0 : IsPRRel 2 (fun x => x 0 + x 1 = 0) :=
    isPRRel_comp2 isPRRel_eq isPRFun_add (isPRFun_const 2 0)
  refine isPRFun_of_eq (isPRFun_ite hs0 (isPRFun_const 2 0) hmin2) fun x => ?_
  by_cases h0 : x 0 + x 1 = 0
  · have ha : x 0 = 0 := by omega
    have hb : x 1 = 0 := by omega
    simp only [ha, hb, ↓reduceIte, Nat.gcd_zero_left]
  · simp only [h0, ↓reduceIte]
    set s := x 0 + x 1
    set g := Nat.gcd (x 0) (x 1)
    have hg_pos : 0 < g := by
      rcases Nat.eq_zero_or_pos (x 0) with ha | ha
      · have hb : 0 < x 1 := by omega
        exact Nat.gcd_pos_of_pos_right (x 0) hb
      · exact Nat.gcd_pos_of_pos_left (x 1) ha
    have hg_le : g ≤ s := by
      rcases Nat.eq_zero_or_pos (x 0) with ha | ha
      · have hb : 0 < x 1 := by omega
        exact le_trans (Nat.le_of_dvd hb (Nat.gcd_dvd_right (x 0) (x 1))) (by omega)
      · exact le_trans (Nat.le_of_dvd ha (Nat.gcd_dvd_left (x 0) (x 1))) (by omega)
    have hmin_eq :
        prBddMinNat (fun k => decide ((s - k) ∣ x 0 ∧ (s - k) ∣ x 1)) s = s - g := by
      refine prBddMinNat_eq_of_least (by omega) ?_ ?_
      · simp only [decide_eq_true_eq, Nat.sub_sub_self hg_le]
        exact ⟨Nat.gcd_dvd_left (x 0) (x 1), Nat.gcd_dvd_right (x 0) (x 1)⟩
      · intro k hk
        simp only [decide_eq_false_iff_not]
        rintro ⟨hda, hdb⟩
        have hdg : s - k ∣ g := Nat.dvd_gcd hda hdb
        have hle := Nat.le_of_dvd hg_pos hdg
        omega
    rw [hmin_eq]
    omega

private theorem isPRRel_prime : IsPRRel 1 (fun x => Nat.Prime (x 0)) := by
  have hge2 : IsPRRel 1 (fun x => 2 ≤ x 0) :=
    isPRRel_comp2 isPRRel_le (isPRFun_const 1 2) (isPRFun_proj (0 : Fin 1))
  have hinner : IsPRRel 2 (fun z => ¬ (2 ≤ z 0 ∧ z 0 ∣ z 1)) :=
    isPRRel_not (isPRRel_and
      (isPRRel_comp2 isPRRel_le (isPRFun_const 2 2) (isPRFun_proj (0 : Fin 2)))
      isPRRel_dvd)
  have hfor : IsPRRel 2 (fun z => ∀ d < z 0, ¬ (2 ≤ d ∧ d ∣ z 1)) :=
    isPRRel_of_iff (isPRRel_bddForall hinner) fun z => by
      simp only [Fin.cons_zero, Fin.cons_one]
      rfl
  have hfor1 : IsPRRel 1 (fun x => ∀ d < x 0, ¬ (2 ≤ d ∧ d ∣ x 0)) :=
    isPRRel_comp2 (P := fun b a => ∀ d < b, ¬ (2 ≤ d ∧ d ∣ a)) hfor
      (isPRFun_proj (0 : Fin 1)) (isPRFun_proj (0 : Fin 1))
  refine isPRRel_of_iff (isPRRel_and hge2 hfor1) fun x => ?_
  rw [Nat.prime_def_lt']
  constructor
  · rintro ⟨h2, hd⟩
    exact ⟨h2, fun m hm2 hmlt hdvd => hd m hmlt ⟨hm2, hdvd⟩⟩
  · rintro ⟨h2, hd⟩
    exact ⟨h2, fun m hmlt ⟨hm2, hdvd⟩ => hd m hm2 hmlt hdvd⟩

private theorem nextPrime_spec (p : ℕ) :
    let q := prBddMinNat (fun m => decide (p < m ∧ Nat.Prime m)) (Nat.factorial p + 2)
    p < q ∧ Nat.Prime q ∧ ∀ m < q, ¬ (p < m ∧ Nat.Prime m) := by
  intro q
  let N := Nat.factorial p + 1
  have hN_ne_one : N ≠ 1 := by
    have hpos := Nat.factorial_pos p
    omega
  let r := N.minFac
  have hr_prime : Nat.Prime r := Nat.minFac_prime hN_ne_one
  have hr_dvd : r ∣ N := Nat.minFac_dvd N
  have hr_lt : r < Nat.factorial p + 2 := by
    have hN_pos : 0 < N := Nat.succ_pos _
    exact Nat.lt_succ_of_le (Nat.le_of_dvd hN_pos hr_dvd)
  have hp_lt_r : p < r := by
    by_contra hle
    have hr_le_p : r ≤ p := Nat.not_lt.mp hle
    have hr_dvd_fact : r ∣ Nat.factorial p := Nat.dvd_factorial hr_prime.pos hr_le_p
    have hr_dvd_one : r ∣ 1 := (Nat.dvd_add_right hr_dvd_fact).mp hr_dvd
    exact hr_prime.not_dvd_one hr_dvd_one
  obtain ⟨_, htrue, hfalse⟩ :=
    prBddMinNat_spec (fun m => decide (p < m ∧ Nat.Prime m)) (Nat.factorial p + 2)
  have hq_lt : q < Nat.factorial p + 2 := by
    by_contra hge
    have hlt_q : r < q := Nat.lt_of_lt_of_le hr_lt (Nat.not_lt.mp hge)
    have hrf := hfalse r hlt_q
    have hrt : decide (p < r ∧ Nat.Prime r) = true := decide_eq_true ⟨hp_lt_r, hr_prime⟩
    rw [hrt] at hrf
    exact Bool.noConfusion hrf
  have hq_prop : p < q ∧ Nat.Prime q := decide_eq_true_eq.mp (htrue hq_lt)
  refine ⟨hq_prop.left, hq_prop.right, fun m hm => ?_⟩
  have hmf := hfalse m hm
  exact decide_eq_false_iff_not.mp hmf

private theorem prNthPrime_prime (n : ℕ) : Nat.Prime (prNthPrime n) := by
  cases n with
  | zero => exact Nat.prime_two
  | succ n => exact (nextPrime_spec (prNthPrime n)).right.left

private theorem prNthPrime_strictMono : StrictMono prNthPrime :=
  strictMono_nat_of_lt_succ fun n => (nextPrime_spec (prNthPrime n)).left

private theorem prNthPrime_surj (p : ℕ) (hp : Nat.Prime p) : ∃ n : ℕ, prNthPrime n = p := by
  let P : ℕ → Bool := fun k => decide (p ≤ prNthPrime k)
  have hbound : p ≤ prNthPrime p := prNthPrime_strictMono.id_le p
  obtain ⟨_, htrue, hfalse⟩ := prBddMinNat_spec P (p + 1)
  have hn_lt : prBddMinNat P (p + 1) < p + 1 := by
    by_contra hge
    have hlt : p < prBddMinNat P (p + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (Nat.not_lt.mp hge)
    have hpf := hfalse p hlt
    have hpt : P p = true := decide_eq_true hbound
    rw [hpt] at hpf
    exact Bool.noConfusion hpf
  have hp_le : p ≤ prNthPrime (prBddMinNat P (p + 1)) := decide_eq_true_eq.mp (htrue hn_lt)
  refine ⟨prBddMinNat P (p + 1), ?_⟩
  cases hn : prBddMinNat P (p + 1) with
  | zero =>
    rw [hn] at hp_le
    have h2 : 2 ≤ p := hp.two_le
    simp only [prNthPrime] at hp_le ⊢
    omega
  | succ m =>
    rw [hn] at hp_le hfalse
    have hm_lt : prNthPrime m < p := by
      have hmf := hfalse m (Nat.lt_succ_self m)
      exact Nat.not_le.mp (decide_eq_false_iff_not.mp hmf)
    have hno := (nextPrime_spec (prNthPrime m)).right.right p
    by_contra hne
    exact hno (Nat.lt_of_le_of_ne hp_le (Ne.symm hne)) ⟨hm_lt, hp⟩

private def prNextPrimeNat (p : ℕ) : ℕ :=
  prBddMinNat (fun m => decide (p < m ∧ Nat.Prime m)) (Nat.factorial p + 2)

private theorem isPRFun_prNthPrime : IsPRFun 1 (fun x => prNthPrime (x 0)) := by
  let P : (Fin 2 → ℕ) → Bool := fun z => decide (z 1 < z 0 ∧ Nat.Prime (z 0))
  have hP : IsPRRel 2 (fun z => P z = true) := by
    refine isPRRel_of_iff
      (isPRRel_and
        (isPRRel_comp2 isPRRel_lt (isPRFun_proj (1 : Fin 2)) (isPRFun_proj (0 : Fin 2)))
        (isPRRel_comp1 isPRRel_prime (isPRFun_proj (0 : Fin 2)))) ?_
    intro z
    simp only [P, decide_eq_true_eq]
  have hnext : IsPRFun 1 (fun x => prNextPrimeNat (x 0)) :=
    isPRFun_comp2
      (f := fun bound p => prBddMinNat (fun m => decide (p < m ∧ Nat.Prime m)) bound)
      (isPRFun_of_eq (isPRFun_prBddMinNat P hP) fun z => by
        simp only [P, Fin.cons_zero, Fin.cons_one]
        rfl)
      (isPRFun_comp2 isPRFun_add isPRFun_factorial (isPRFun_const 1 2))
      (isPRFun_proj (0 : Fin 1))
  refine isPRFun_prec (isPRFun_const 0 2)
    (isPRFun_comp1 hnext (isPRFun_proj (1 : Fin 2)))
    (fun _ => rfl) (fun _ _ => rfl)

/-- **Number-Theoretic Primitive-Recursive Closure (`div`, `mod`, `dvd`, `gcd`, `Prime`,
`prNthPrime`):** Euclidean quotient and remainder, divisibility, `Nat.gcd`, `Nat.Prime`, and the
strictly increasing prime enumeration `prNthPrime` (hitting every prime) are primitive recursive. -/
theorem isPRFun_number_theory_and_nthPrime :
    IsPRFun 2 (fun x => x 0 / x 1) ∧
    IsPRFun 2 (fun x => x 0 % x 1) ∧
    IsPRRel 2 (fun x => x 0 ∣ x 1) ∧
    IsPRFun 2 (fun x => Nat.gcd (x 0) (x 1)) ∧
    IsPRRel 1 (fun x => Nat.Prime (x 0)) ∧
    IsPRFun 1 (fun x => prNthPrime (x 0)) ∧
    prNthPrime 0 = 2 ∧
    StrictMono prNthPrime ∧
    (∀ n : ℕ, Nat.Prime (prNthPrime n)) ∧
    ∀ p : ℕ, Nat.Prime p → ∃ n : ℕ, prNthPrime n = p :=
  ⟨isPRFun_div, isPRFun_mod, isPRRel_dvd, isPRFun_gcd, isPRRel_prime,
   isPRFun_prNthPrime, rfl, prNthPrime_strictMono, prNthPrime_prime, prNthPrime_surj⟩

/-- G. Cantor's computable quadratic pairing function `(a + b) * (a + b + 1) / 2 + b`. -/
@[expose] def prCantorPair (a b : ℕ) : ℕ :=
  (a + b) * (a + b + 1) / 2 + b

/-- Computable inverse of `prCantorPair` via exact integer square root `Nat.sqrt (8 * z + 1)`. -/
@[expose] def prCantorUnpair (z : ℕ) : ℕ × ℕ :=
  let w := (Nat.sqrt (8 * z + 1) - 1) / 2
  let t := w * (w + 1) / 2
  (w - (z - t), z - t)

private theorem two_mul_tri (s : ℕ) : 2 * (s * (s + 1) / 2) = s * (s + 1) := by
  have hdvd : 2 ∣ s * (s + 1) := Nat.even_mul_succ_self s |>.two_dvd
  exact Nat.mul_div_cancel' hdvd

private theorem prCantorUnpair_pair (a b : ℕ) : prCantorUnpair (prCantorPair a b) = (a, b) := by
  simp only [prCantorUnpair, prCantorPair]
  set s := a + b
  have htri := two_mul_tri s
  have hsq_lo : (2 * s + 1) * (2 * s + 1) ≤ 8 * (s * (s + 1) / 2 + b) + 1 := by
    have : (2 * s + 1) * (2 * s + 1) = 4 * (s * (s + 1)) + 1 := by ring
    omega
  have hsq_hi : 8 * (s * (s + 1) / 2 + b) + 1 < (2 * s + 3) * (2 * s + 3) := by
    have : (2 * s + 3) * (2 * s + 3) = 4 * (s * (s + 1)) + 8 * s + 9 := by ring
    omega
  have hlo : 2 * s + 1 ≤ Nat.sqrt (8 * (s * (s + 1) / 2 + b) + 1) := Nat.le_sqrt.mpr hsq_lo
  have hhi : Nat.sqrt (8 * (s * (s + 1) / 2 + b) + 1) < 2 * s + 3 := Nat.sqrt_lt.mpr hsq_hi
  have hw : (Nat.sqrt (8 * (s * (s + 1) / 2 + b) + 1) - 1) / 2 = s := by omega
  rw [hw]
  refine Prod.ext ?_ ?_ <;> omega

private theorem prCantorUnpair_bounds (z : ℕ) :
    let w := (Nat.sqrt (8 * z + 1) - 1) / 2
    w * (w + 1) / 2 ≤ z ∧ z < (w + 1) * (w + 2) / 2 := by
  intro w
  set r := Nat.sqrt (8 * z + 1)
  have hr_pos : 1 ≤ r := Nat.le_sqrt.mpr (by omega)
  have hr_lo : 2 * w + 1 ≤ r := by omega
  have hr_hi : r + 1 ≤ 2 * w + 3 := by omega
  have hsq_lo : (2 * w + 1) * (2 * w + 1) ≤ 8 * z + 1 :=
    le_trans (Nat.mul_le_mul hr_lo hr_lo) (Nat.sqrt_le (8 * z + 1))
  have hsq_hi : 8 * z + 1 < (2 * w + 3) * (2 * w + 3) :=
    lt_of_lt_of_le (Nat.lt_succ_sqrt (8 * z + 1)) (Nat.mul_le_mul hr_hi hr_hi)
  have htri1 : 2 * (w * (w + 1) / 2) = w * (w + 1) := two_mul_tri w
  have htri2 : 2 * ((w + 1) * (w + 2) / 2) = (w + 1) * (w + 2) := two_mul_tri (w + 1)
  have h1 : (2 * w + 1) * (2 * w + 1) = 4 * (w * (w + 1)) + 1 := by ring
  have h2 : (2 * w + 3) * (2 * w + 3) = 4 * ((w + 1) * (w + 2)) + 1 := by ring
  omega

private theorem prCantorPair_unpair (z : ℕ) :
    prCantorPair (prCantorUnpair z).fst (prCantorUnpair z).snd = z := by
  simp only [prCantorPair, prCantorUnpair]
  set w := (Nat.sqrt (8 * z + 1) - 1) / 2
  set t := w * (w + 1) / 2
  have ht_le : t ≤ z := (prCantorUnpair_bounds z).left
  have hz_lt : z < (w + 1) * (w + 2) / 2 := (prCantorUnpair_bounds z).right
  have htri1 : 2 * t = w * (w + 1) := two_mul_tri w
  have htri2 : 2 * ((w + 1) * (w + 2) / 2) = (w + 1) * (w + 2) := two_mul_tri (w + 1)
  have hstep : (w + 1) * (w + 2) = w * (w + 1) + 2 * (w + 1) := by ring
  have hsub_le : z - t ≤ w := by omega
  have hsum : w - (z - t) + (z - t) = w := Nat.sub_add_cancel hsub_le
  rw [hsum]
  omega

/-- **Computable Cantor Pairing Bijection `ℕ × ℕ ≃ ℕ`.** -/
@[expose] def prCantorPairEquiv : ℕ × ℕ ≃ ℕ where
  toFun p := prCantorPair p.fst p.snd
  invFun := prCantorUnpair
  left_inv p := by exact prCantorUnpair_pair p.fst p.snd
  right_inv z := by exact prCantorPair_unpair z

private theorem prCantorPair_bounds (a b : ℕ) :
    a ≤ prCantorPair a b ∧ b ≤ prCantorPair a b ∧ (1 ≤ a → b < prCantorPair a b) := by
  simp only [prCantorPair]
  set s := a + b
  have htri := two_mul_tri s
  have hle : s ≤ s * (s + 1) / 2 := by
    have : 2 * s ≤ s * (s + 1) := by
      cases s with
      | zero => omega
      | succ k =>
        have : (k + 1) * (k + 1 + 1) = 2 * (k + 1) + k * (k + 1) := by ring
        omega
    omega
  refine ⟨by omega, by omega, fun ha => by omega⟩

private theorem isPRFun_prCantorPair : IsPRFun 2 (fun x => prCantorPair (x 0) (x 1)) := by
  have hs := isPRFun_add
  have hs1 := isPRFun_comp1 isPRFun_succ hs
  have htri := isPRFun_comp2 isPRFun_div (isPRFun_comp2 isPRFun_mul hs hs1) (isPRFun_const 2 2)
  exact isPRFun_of_eq (isPRFun_comp2 isPRFun_add htri (isPRFun_proj (1 : Fin 2))) fun _ => rfl

private theorem isPRFun_cantorW : IsPRFun 1 (fun x => (Nat.sqrt (8 * x 0 + 1) - 1) / 2) := by
  let P : (Fin 2 → ℕ) → Bool := fun z => decide ((z 1 - z 0) * (z 1 - z 0 + 1) / 2 ≤ z 1)
  have hdiff : IsPRFun 2 (fun z => z 1 - z 0) :=
    isPRFun_comp2 isPRFun_sub (isPRFun_proj (1 : Fin 2)) (isPRFun_proj (0 : Fin 2))
  have hP : IsPRRel 2 (fun z => P z = true) := by
    refine isPRRel_of_iff
      (isPRRel_comp2 isPRRel_le
        (isPRFun_comp2 isPRFun_div
          (isPRFun_comp2 isPRFun_mul hdiff (isPRFun_comp1 isPRFun_succ hdiff))
          (isPRFun_const 2 2))
        (isPRFun_proj (1 : Fin 2))) ?_
    intro z
    simp only [P, decide_eq_true_eq]
  have hmin := isPRFun_prBddMinNat P hP
  have hmin1 : IsPRFun 1 (fun x =>
      x 0 - prBddMinNat (fun k => decide ((x 0 - k) * (x 0 - k + 1) / 2 ≤ x 0)) (x 0)) := by
    have hcomp := isPRFun_comp2
      (f := fun bound z => prBddMinNat (fun k => decide ((z - k) * (z - k + 1) / 2 ≤ z)) bound)
      (isPRFun_of_eq hmin fun z => by
        simp only [P, Fin.cons_zero, Fin.cons_one]
        rfl)
      (isPRFun_proj (0 : Fin 1)) (isPRFun_proj (0 : Fin 1))
    exact isPRFun_comp2 isPRFun_sub (isPRFun_proj (0 : Fin 1)) hcomp
  refine isPRFun_of_eq hmin1 fun x => ?_
  cases hz : x 0 with
  | zero => decide
  | succ z' =>
    set w := (Nat.sqrt (8 * (z' + 1) + 1) - 1) / 2
    have ht_le : w * (w + 1) / 2 ≤ z' + 1 := (prCantorUnpair_bounds (z' + 1)).left
    have hz_lt : z' + 1 < (w + 1) * (w + 2) / 2 := (prCantorUnpair_bounds (z' + 1)).right
    have hw_pos : 1 ≤ w := by
      have h3 : 3 ≤ Nat.sqrt (8 * (z' + 1) + 1) := Nat.le_sqrt.mpr (by omega)
      omega
    have hw_le : w ≤ z' + 1 := by
      have htri := two_mul_tri w
      have : 2 * w ≤ w * (w + 1) := by
        cases w with
        | zero => omega
        | succ k =>
          have : (k + 1) * (k + 1 + 1) = 2 * (k + 1) + k * (k + 1) := by ring
          omega
      omega
    have hmin_eq :
        prBddMinNat (fun k => decide ((z' + 1 - k) * (z' + 1 - k + 1) / 2 ≤ z' + 1)) (z' + 1) =
          z' + 1 - w := by
      refine prBddMinNat_eq_of_least (by omega) ?_ ?_
      · simp only [decide_eq_true_eq, Nat.sub_sub_self hw_le]
        exact ht_le
      · intro k hk
        simp only [decide_eq_false_iff_not, not_le]
        have hgt : w + 1 ≤ z' + 1 - k := by omega
        have hmono : (w + 1) * (w + 2) / 2 ≤ (z' + 1 - k) * (z' + 1 - k + 1) / 2 :=
          Nat.div_le_div_right (Nat.mul_le_mul hgt (Nat.add_le_add_right hgt 1))
        exact lt_of_lt_of_le hz_lt hmono
    rw [hmin_eq]
    omega

/-- **Primitive Recursiveness & Monotonicity of `prCantorPairEquiv`:** `prCantorPair` and both
components of `prCantorUnpair` are primitive recursive, with `a ≤ prCantorPair a b`,
`b ≤ prCantorPair a b`, and strict `b < prCantorPair a b` whenever `1 ≤ a`. -/
theorem prCantorPairEquiv_isPRFun_and_bounds :
    (∀ a b : ℕ, prCantorPairEquiv (a, b) = prCantorPair a b ∧
      prCantorPairEquiv.symm (prCantorPair a b) = (a, b)) ∧
    (∀ z : ℕ, prCantorPair (prCantorUnpair z).fst (prCantorUnpair z).snd = z) ∧
    (∀ a b : ℕ, a ≤ prCantorPair a b ∧ b ≤ prCantorPair a b ∧ (1 ≤ a → b < prCantorPair a b)) ∧
    IsPRFun 2 (fun x => prCantorPair (x 0) (x 1)) ∧
    IsPRFun 1 (fun x => (prCantorUnpair (x 0)).fst) ∧
    IsPRFun 1 (fun x => (prCantorUnpair (x 0)).snd) := by
  have ht : IsPRFun 1 (fun x =>
      let w := (Nat.sqrt (8 * x 0 + 1) - 1) / 2
      w * (w + 1) / 2) :=
    isPRFun_comp2 isPRFun_div
      (isPRFun_comp2 isPRFun_mul isPRFun_cantorW (isPRFun_comp1 isPRFun_succ isPRFun_cantorW))
      (isPRFun_const 1 2)
  have hsnd : IsPRFun 1 (fun x => (prCantorUnpair (x 0)).snd) :=
    isPRFun_comp2 isPRFun_sub (isPRFun_proj (0 : Fin 1)) ht
  have hfst : IsPRFun 1 (fun x => (prCantorUnpair (x 0)).fst) :=
    isPRFun_comp2 isPRFun_sub isPRFun_cantorW hsnd
  exact ⟨fun a b => ⟨rfl, prCantorUnpair_pair a b⟩, prCantorPair_unpair,
    prCantorPair_bounds, isPRFun_prCantorPair, hfst, hsnd⟩

/-- Computable prime-power prefix encoder `∏_{i < n} p_i ^ (f i)` for course-of-values recursion. -/
@[expose] def seqPrimeEncode (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, prNthPrime i ^ f i

/-- Computable `p_i`-adic exponent decoder recovering `f i` from `seqPrimeEncode f n` (`i < n`). -/
@[expose] def seqPrimeDecode (code i : ℕ) : ℕ :=
  if code = 0 then 0
  else code - prBddMinNat (fun k => decide (prNthPrime i ^ (code - k) ∣ code)) code

private theorem isPRFun_seqPrimeDecode : IsPRFun 2 (fun x => seqPrimeDecode (x 0) (x 1)) := by
  let P : (Fin 3 → ℕ) → Bool := fun z => decide (prNthPrime (z 2) ^ (z 1 - z 0) ∣ z 1)
  have hP : IsPRRel 3 (fun z => P z = true) := by
    refine isPRRel_of_iff
      (isPRRel_comp2 isPRRel_dvd
        (isPRFun_comp2 isPRFun_pow
          (isPRFun_comp1 isPRFun_prNthPrime (isPRFun_proj (2 : Fin 3)))
          (isPRFun_comp2 isPRFun_sub (isPRFun_proj (1 : Fin 3)) (isPRFun_proj (0 : Fin 3))))
        (isPRFun_proj (1 : Fin 3))) ?_
    intro z
    simp only [P, decide_eq_true_eq]
  have hmin := isPRFun_prBddMinNat P hP
  have hmin2 : IsPRFun 2 (fun x =>
      x 0 - prBddMinNat (fun k => decide (prNthPrime (x 1) ^ (x 0 - k) ∣ x 0)) (x 0)) := by
    have hcomp := isPRFun_comp3
      (f := fun bound code i =>
        prBddMinNat (fun k => decide (prNthPrime i ^ (code - k) ∣ code)) bound)
      (isPRFun_of_eq hmin fun z => by
        simp only [P, Fin.cons_zero, Fin.cons_one]
        rfl)
      (isPRFun_proj (0 : Fin 2)) (isPRFun_proj (0 : Fin 2)) (isPRFun_proj (1 : Fin 2))
    exact isPRFun_comp2 isPRFun_sub (isPRFun_proj (0 : Fin 2)) hcomp
  have hc0 : IsPRRel 2 (fun x => x 0 = 0) :=
    isPRRel_comp2 isPRRel_eq (isPRFun_proj (0 : Fin 2)) (isPRFun_const 2 0)
  exact isPRFun_ite hc0 (isPRFun_const 2 0) hmin2

private theorem prime_dvd_finset_prod {p : ℕ} (hp : Nat.Prime p)
    (s : Finset ℕ) (f : ℕ → ℕ) (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at h
    exact (hp.not_dvd_one h).elim
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hdi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hdi⟩

private theorem seqPrimeDecode_encode (f : ℕ → ℕ) {n i : ℕ} (hi : i < n) :
    seqPrimeDecode (seqPrimeEncode f n) i = f i := by
  set code := seqPrimeEncode f n
  set p := prNthPrime i
  have hp : Nat.Prime p := prNthPrime_prime i
  have hcode_pos : 0 < code :=
    Finset.prod_pos fun j _ => pow_pos (prNthPrime_prime j).pos _
  have hcode_ne : code ≠ 0 := Nat.ne_of_gt hcode_pos
  set Q := ∏ j ∈ (Finset.range n).erase i, prNthPrime j ^ f j
  have hsplit : code = p ^ f i * Q := by
    simpa only [code, seqPrimeEncode, p, Q] using
      (Finset.mul_prod_erase (Finset.range n) (fun j => prNthPrime j ^ f j)
        (Finset.mem_range.mpr hi)).symm
  have hnot_dvd_Q : ¬ p ∣ Q := by
    intro hdvd
    obtain ⟨j, hj_mem, hj_dvd⟩ := prime_dvd_finset_prod hp _ _ hdvd
    have hp_dvd_pj : p ∣ prNthPrime j := hp.dvd_of_dvd_pow hj_dvd
    have heq_p : p = prNthPrime j :=
      (Nat.prime_dvd_prime_iff_eq hp (prNthPrime_prime j)).mp hp_dvd_pj
    have heq_idx : i = j := prNthPrime_strictMono.injective heq_p
    exact (Finset.mem_erase.mp hj_mem).left heq_idx.symm
  have hdvd_iff : ∀ e : ℕ, p ^ e ∣ code ↔ e ≤ f i := by
    intro e
    constructor
    · intro hdvd
      by_contra hgt
      have hlt : f i < e := Nat.not_le.mp hgt
      have hexp : p ^ e = p ^ f i * p ^ (e - f i) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
      rw [hsplit, hexp] at hdvd
      have hdvd_Q : p ^ (e - f i) ∣ Q :=
        (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (f i))).mp hdvd
      have hpos_d : e - f i ≠ 0 := by omega
      exact hnot_dvd_Q (dvd_trans (dvd_pow_self p hpos_d) hdvd_Q)
    · intro hle
      rw [hsplit]
      exact dvd_mul_of_dvd_left (pow_dvd_pow p hle) Q
  have hfi_lt : f i < code := by
    have h1 : f i < 2 ^ f i := Nat.lt_two_pow_self
    have h2 : 2 ^ f i ≤ p ^ f i := Nat.pow_le_pow_left hp.two_le (f i)
    have h3 : p ^ f i ≤ code := Nat.le_of_dvd hcode_pos ((hdvd_iff (f i)).mpr (le_refl _))
    omega
  simp only [seqPrimeDecode, hcode_ne, ↓reduceIte]
  rcases Nat.eq_zero_or_pos (f i) with h0 | hpos
  · have hmin : prBddMinNat (fun k => decide (p ^ (code - k) ∣ code)) code = code := by
      refine prBddMinNat_eq_bound fun k hk => ?_
      simp only [decide_eq_false_iff_not, hdvd_iff, h0]
      omega
    rw [hmin, Nat.sub_self, h0]
  · have hmin : prBddMinNat (fun k => decide (p ^ (code - k) ∣ code)) code = code - f i := by
      refine prBddMinNat_eq_of_least (by omega) ?_ ?_
      · simp only [decide_eq_true_eq, hdvd_iff]
        omega
      · intro k hk
        simp only [decide_eq_false_iff_not, hdvd_iff]
        omega
    rw [hmin]
    omega

/-- **Course-of-Values (Strong) Primitive Recursion:** `seqPrimeDecode` is primitive recursive and
recovers `seqPrimeDecode (seqPrimeEncode f n) i = f i` for all `i < n`, so every function `F`
defined from all prior values `F(0, y), ..., F(n - 1, y)` via a primitive recursive step `H` lies in
`IsPRFun (k + 1)`. -/
theorem isPRFun_courseOfValues_recursion :
    IsPRFun 2 (fun x => seqPrimeDecode (x 0) (x 1)) ∧
    (∀ (f : ℕ → ℕ) {n i : ℕ}, i < n → seqPrimeDecode (seqPrimeEncode f n) i = f i) ∧
    ∀ {k : ℕ} {H : (Fin (k + 2) → ℕ) → ℕ} (F : (Fin (k + 1) → ℕ) → ℕ),
      IsPRFun (k + 2) H →
      (∀ (n : ℕ) (y : Fin k → ℕ),
        F (Fin.cons n y) =
          H (Fin.cons n (Fin.cons (seqPrimeEncode (fun i => F (Fin.cons i y)) n) y))) →
      IsPRFun (k + 1) F := by
  refine ⟨isPRFun_seqPrimeDecode, fun f _ _ hi => seqPrimeDecode_encode f hi, ?_⟩
  intro k H F hH hF
  let G : (Fin (k + 1) → ℕ) → ℕ :=
    fun x => seqPrimeEncode (fun i => F (Fin.cons i (Fin.tail x))) (x 0)
  have hG : IsPRFun (k + 1) G := by
    have hstep : IsPRFun (k + 2) (fun z => z 1 * prNthPrime (z 0) ^ H z) :=
      isPRFun_comp2 isPRFun_mul (isPRFun_proj (1 : Fin (k + 2)))
        (isPRFun_comp2 isPRFun_pow
          (isPRFun_comp1 isPRFun_prNthPrime (isPRFun_proj (0 : Fin (k + 2)))) hH)
    refine isPRFun_prec (isPRFun_const k 1) hstep ?_ ?_
    · intro y
      simp only [G, seqPrimeEncode, Fin.cons_zero, Finset.range_zero, Finset.prod_empty]
    · intro n y
      simp only [G, seqPrimeEncode, Fin.cons_zero, Fin.cons_one, Fin.tail_cons,
        Finset.prod_range_succ]
      rw [hF n y]
      rfl
  have hcomp : IsPRFun (k + 1) (fun x => H (Fin.cons (x 0) (Fin.cons (G x) (Fin.tail x)))) := by
    refine isPRFun_of_eq (isPRFun_comp (gs := fun j =>
        Fin.cases (fun x : Fin (k + 1) → ℕ => x 0)
          (fun j' => Fin.cases G (fun i x => x i.succ) j') j) hH (fun j => ?_)) ?_
    · refine Fin.cases (isPRFun_proj (0 : Fin (k + 1))) (fun j' => ?_) j
      exact Fin.cases hG (fun i => isPRFun_proj i.succ) j'
    · intro x
      congr 1
      funext j
      refine Fin.cases rfl (fun j' => Fin.cases rfl (fun _ => rfl) j') j
  refine isPRFun_of_eq hcomp fun x => ?_
  have hFx := hF (x 0) (Fin.tail x)
  rw [Fin.cons_self_tail] at hFx
  exact hFx.symm

/-! ### 2. Ackermann (1928), Péter (1935), Robinson (1948), & Grzegorczyk (1953) hierarchy -/

/-- W. Ackermann (1928), R. Péter (1935), and R. M. Robinson's (1948) total computable
two-argument function: `A(0, n) = n + 1`, `A(m + 1, 0) = A(m, 1)`,
`A(m + 1, n + 1) = A(m, A(m + 1, n))`. -/
@[expose] def ackermannPeter : ℕ → ℕ → ℕ
  | 0 => Nat.succ
  | m + 1 => Nat.rec (ackermannPeter m 1) fun _ rec => ackermannPeter m rec

private theorem ackermannPeter_succ_zero (m : ℕ) :
    ackermannPeter (m + 1) 0 = ackermannPeter m 1 := rfl

private theorem ackermannPeter_succ_succ (m n : ℕ) :
    ackermannPeter (m + 1) (n + 1) = ackermannPeter m (ackermannPeter (m + 1) n) := rfl

private theorem ackermannPeter_row1 (n : ℕ) : ackermannPeter 1 n = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ackermannPeter_succ_succ, ih]
    rfl

private theorem ackermannPeter_row2 (n : ℕ) : ackermannPeter 2 n = 2 * n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ackermannPeter_succ_succ, ackermannPeter_row1, ih]
    omega

private theorem ackermannPeter_row3_add (n : ℕ) : ackermannPeter 3 n + 3 = 2 ^ (n + 3) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : ackermannPeter 3 (n + 1) = ackermannPeter 2 (ackermannPeter 3 n) :=
      ackermannPeter_succ_succ 2 n
    rw [hstep, ackermannPeter_row2]
    have hpow : 2 ^ (n + 1 + 3) = 2 * 2 ^ (n + 3) := by
      rw [show n + 1 + 3 = (n + 3) + 1 by omega, pow_succ, mul_comm]
    omega

private theorem ackermannPeter_row3 (n : ℕ) : ackermannPeter 3 n = 2 ^ (n + 3) - 3 := by
  have h := ackermannPeter_row3_add n
  omega

/-- **Defining Recurrence, Exact Closed Forms, & Small Values of `ackermannPeter`:** `A(0, n) =
n + 1`, `A(m + 1, 0) = A(m, 1)`, `A(m + 1, n + 1) = A(m, A(m + 1, n))`, `A(1, n) = n + 2`,
`A(2, n) = 2 * n + 3`, `A(3, n) = 2 ^ (n + 3) - 3`, `A(4, 0) = 13`, and `A(4, 1) = 65533`. -/
theorem ackermannPeter_closed_forms (n : ℕ) :
    ackermannPeter 0 n = n + 1 ∧
    (∀ m : ℕ, ackermannPeter (m + 1) 0 = ackermannPeter m 1 ∧
      ackermannPeter (m + 1) (n + 1) = ackermannPeter m (ackermannPeter (m + 1) n)) ∧
    ackermannPeter 1 n = n + 2 ∧
    ackermannPeter 2 n = 2 * n + 3 ∧
    ackermannPeter 3 n = 2 ^ (n + 3) - 3 ∧
    ackermannPeter 4 0 = 13 ∧
    ackermannPeter 4 1 = 65533 := by
  have h40 : ackermannPeter 4 0 = 13 := by
    rw [ackermannPeter_succ_zero 3, ackermannPeter_row3]
    rfl
  have h41 : ackermannPeter 4 1 = 65533 := by
    rw [ackermannPeter_succ_succ 3 0, h40, ackermannPeter_row3]
    rfl
  exact ⟨rfl, fun _ => ⟨rfl, rfl⟩, ackermannPeter_row1 n, ackermannPeter_row2 n,
    ackermannPeter_row3 n, h40, h41⟩

private theorem ackermannPeter_lt_and_step :
    ∀ m : ℕ, (∀ n : ℕ, n < ackermannPeter m n) ∧
      (∀ n : ℕ, ackermannPeter m n < ackermannPeter m (n + 1))
  | 0 => ⟨fun n => Nat.lt_succ_self n, fun n => Nat.lt_succ_self (n + 1)⟩
  | m + 1 => by
    obtain ⟨ih_lt, _⟩ := ackermannPeter_lt_and_step m
    have hstep : ∀ n : ℕ, ackermannPeter (m + 1) n < ackermannPeter (m + 1) (n + 1) :=
      fun n => ih_lt (ackermannPeter (m + 1) n)
    have hlt : ∀ n : ℕ, n < ackermannPeter (m + 1) n := by
      intro n
      induction n with
      | zero => exact Nat.lt_trans Nat.zero_lt_one (ih_lt 1)
      | succ n ih => exact Nat.lt_of_le_of_lt ih (hstep n)
    exact ⟨hlt, hstep⟩

private theorem ackermannPeter_strictMono_right (m : ℕ) : StrictMono (ackermannPeter m) :=
  strictMono_nat_of_lt_succ (ackermannPeter_lt_and_step m).right

private theorem ackermannPeter_add_one_lt_succ (m n : ℕ) : n + 1 < ackermannPeter (m + 1) n := by
  induction n with
  | zero => exact (ackermannPeter_lt_and_step m).left 1
  | succ n ih =>
    exact Nat.lt_of_le_of_lt ih ((ackermannPeter_lt_and_step (m + 1)).right n)

private theorem ackermannPeter_le_succ_left (m n : ℕ) :
    ackermannPeter m (n + 1) ≤ ackermannPeter (m + 1) n := by
  cases n with
  | zero => exact le_refl _
  | succ n =>
    change ackermannPeter m (n + 2) ≤ ackermannPeter m (ackermannPeter (m + 1) n)
    exact (ackermannPeter_strictMono_right m).monotone (ackermannPeter_add_one_lt_succ m n)

private theorem ackermannPeter_strictMono_left (n : ℕ) :
    StrictMono (fun r => ackermannPeter r n) :=
  strictMono_nat_of_lt_succ fun m =>
    lt_of_lt_of_le ((ackermannPeter_lt_and_step m).right n) (ackermannPeter_le_succ_left m n)

private theorem ackermannPeter_succ_eq_iterate (m n : ℕ) :
    ackermannPeter (m + 1) n = (ackermannPeter m)^[n + 1] 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ackermannPeter_succ_succ, ih, Function.iterate_succ_apply' (ackermannPeter m) (n + 1) 1]

private theorem ackermannPeter_iterate_lt (m n c : ℕ) :
    (ackermannPeter m)^[c] n < ackermannPeter (m + 1) (n + c) := by
  induction c with
  | zero => exact (ackermannPeter_lt_and_step (m + 1)).left n
  | succ c ih =>
    rw [Function.iterate_succ_apply']
    exact (ackermannPeter_strictMono_right m) ih

private theorem ackermannPeter_add_le (m n c : ℕ) :
    ackermannPeter m (n + c) ≤ ackermannPeter (m + c) n := by
  induction c generalizing m n with
  | zero => exact le_refl _
  | succ c ih =>
    have h1 : ackermannPeter m (n + (c + 1)) = ackermannPeter m ((n + 1) + c) := by
      congr 1
      omega
    rw [h1]
    exact le_trans (ih m (n + 1)) (ackermannPeter_le_succ_left (m + c) n)

/-- **Strict Monotonicity, Nesting, & Iteration Identities for `ackermannPeter`.** -/
theorem ackermannPeter_mono_and_nesting (m n c : ℕ) :
    n < ackermannPeter m n ∧
    StrictMono (ackermannPeter m) ∧
    StrictMono (fun r => ackermannPeter r n) ∧
    ackermannPeter m (n + 1) ≤ ackermannPeter (m + 1) n ∧
    ackermannPeter (m + 1) n = (ackermannPeter m)^[n + 1] 1 ∧
    (ackermannPeter m)^[c] n < ackermannPeter (m + 1) (n + c) ∧
    ackermannPeter m (n + c) ≤ ackermannPeter (m + c) n :=
  ⟨(ackermannPeter_lt_and_step m).left n, ackermannPeter_strictMono_right m,
   ackermannPeter_strictMono_left n, ackermannPeter_le_succ_left m n,
   ackermannPeter_succ_eq_iterate m n, ackermannPeter_iterate_lt m n c,
   ackermannPeter_add_le m n c⟩

/-- Computable syntactic `PRCode 1` implementing the `m`-th row `ackermannPeter m`. -/
@[expose] def prAckRow : ℕ → PRCode 1
  | 0 => .succ
  | m + 1 =>
    .prec ((fun c : PRCode 0 => PRCode.comp .succ (fun _ => c))^[ackermannPeter m 1] (.zero 0))
      (.comp (prAckRow m) (fun _ => .proj 1))

private theorem evalPR_iterSucc_zero (c : ℕ) (y : Fin 0 → ℕ) :
    evalPR ((fun code : PRCode 0 => PRCode.comp .succ (fun _ => code))^[c] (.zero 0)) y = c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Function.iterate_succ_apply']
    simp only [evalPR, ih]

/-- **Every Fixed Row of `ackermannPeter` Is Primitive Recursive.** -/
theorem ackermannPeter_row_isPRFun (m : ℕ) :
    (∀ n : ℕ, evalPR (prAckRow m) (fun _ => n) = ackermannPeter m n) ∧
    IsPRFun 1 (fun x => ackermannPeter m (x 0)) := by
  have heval : ∀ r n : ℕ, evalPR (prAckRow r) (fun _ => n) = ackermannPeter r n := by
    intro r
    induction r with
    | zero => intro n; rfl
    | succ r ih =>
      have hvec : ∀ n : ℕ, (fun _ : Fin 1 => n) = Fin.cons n Fin.elim0 := by
        intro n
        funext i
        fin_cases i
        rfl
      have hcons : ∀ n : ℕ,
          evalPR (prAckRow (r + 1)) (Fin.cons n Fin.elim0) = ackermannPeter (r + 1) n := by
        intro n
        induction n with
        | zero =>
          simp only [prAckRow]
          rw [evalPR_prec_zero, evalPR_iterSucc_zero]
          rfl
        | succ n ihn =>
          simp only [prAckRow]
          rw [evalPR_prec_succ]
          change evalPR (prAckRow r) (fun _ => evalPR (prAckRow (r + 1)) (Fin.cons n Fin.elim0)) = _
          rw [ihn, ih]
          rfl
      intro n
      rw [hvec n]
      exact hcons n
  refine ⟨heval m, ⟨prAckRow m, fun x => ?_⟩⟩
  have hx : x = fun _ => x 0 := by
    funext i
    fin_cases i
    rfl
  conv_lhs => rw [hx]
  exact heval m (x 0)

/-- Bounded-level composition syntax generated by `0`, `succ`, projections, and rows `A_0..A_m`,
formalizing the composition-closure (substitution) core of Grzegorczyk's (1953) hierarchy without
bounded primitive recursion. -/
inductive AckRowComp (m : ℕ) : ℕ → Type
  /-- Constant `0`. -/
  | zero (k : ℕ) : AckRowComp m k
  /-- Successor `x_0 + 1`. -/
  | succ : AckRowComp m 1
  /-- Projection `x_i`. -/
  | proj {k : ℕ} (i : Fin k) : AckRowComp m k
  /-- Ackermann–Péter row `A_j` for `j ≤ m`. -/
  | row (j : ℕ) (hj : j ≤ m) : AckRowComp m 1
  /-- Composition `f(g_0(x), ..., g_{r-1}(x))`. -/
  | comp {r k : ℕ} (f : AckRowComp m r) (gs : Fin r → AckRowComp m k) : AckRowComp m k

/-- Computable evaluator for level-`m` Ackermann row compositions `AckRowComp m k`. -/
@[expose] def evalAckRowComp {m : ℕ} : {k : ℕ} → AckRowComp m k → (Fin k → ℕ) → ℕ
  | _, .zero _, _ => 0
  | _, .succ, x => x 0 + 1
  | _, .proj i, x => x i
  | _, .row j _, x => ackermannPeter j (x 0)
  | _, .comp f gs, x => evalAckRowComp f (fun i => evalAckRowComp (gs i) x)

/-- Maximum coordinate of an input tuple `x : Fin k → ℕ` (`0` for `k = 0`). -/
@[expose] def prMaxVec : {k : ℕ} → (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, x => max (x 0) (prMaxVec (Fin.tail x))

/-- Coordinate sum `∑ i : Fin k, x i` of an input tuple `x : Fin k → ℕ`. -/
@[expose] def prSumVec {k : ℕ} (x : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, x i

private theorem le_prMaxVec : ∀ {k : ℕ} (x : Fin k → ℕ) (i : Fin k), x i ≤ prMaxVec x
  | 0, _, i => Fin.elim0 i
  | _ + 1, x, i => by
    refine Fin.cases ?_ ?_ i
    · exact le_max_left _ _
    · intro j
      exact le_trans (le_prMaxVec (Fin.tail x) j) (le_max_right _ _)

private theorem prMaxVec_le_of_forall :
    ∀ {k : ℕ} {x : Fin k → ℕ} {b : ℕ}, (∀ i : Fin k, x i ≤ b) → prMaxVec x ≤ b
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, _, _, h => max_le (h 0) (prMaxVec_le_of_forall fun j => h j.succ)

private theorem ackermannPeter_iterate_strictMono (m r : ℕ) :
    StrictMono (ackermannPeter m)^[r] := by
  induction r with
  | zero => exact strictMono_id
  | succ r ih =>
    intro a b hab
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (ackermannPeter_strictMono_right m) (ih hab)

private theorem ackermannPeter_iterate_le_of_le_steps {m r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (n : ℕ) :
    (ackermannPeter m)^[r₁] n ≤ (ackermannPeter m)^[r₂] n := by
  induction hr with
  | refl => exact le_refl _
  | @step k _ ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ih (Nat.le_of_lt ((ackermannPeter_lt_and_step m).left _))

private theorem ackermannPeter_iterate_le_of_le_row {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (r n : ℕ) :
    (ackermannPeter m₁)^[r] n ≤ (ackermannPeter m₂)^[r] n := by
  induction r with
  | zero => exact le_refl _
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact le_trans ((ackermannPeter_strictMono_left _).monotone hm)
      ((ackermannPeter_strictMono_right m₂).monotone ih)

private theorem evalAckRowComp_le_iterate {m : ℕ} :
    ∀ {k : ℕ} (c : AckRowComp m k), ∃ r : ℕ,
      ∀ x : Fin k → ℕ, evalAckRowComp c x ≤ (ackermannPeter m)^[r] (prMaxVec x)
  | _, .zero _ => ⟨0, fun _ => Nat.zero_le _⟩
  | _, .succ => ⟨1, fun x => by
      simp only [evalAckRowComp, Function.iterate_one]
      have h0 : x 0 + 1 = ackermannPeter 0 (x 0) := rfl
      rw [h0]
      exact le_trans ((ackermannPeter_strictMono_left (x 0)).monotone (Nat.zero_le m))
        ((ackermannPeter_strictMono_right m).monotone (le_prMaxVec x 0))⟩
  | _, .proj i => ⟨0, fun x => le_prMaxVec x i⟩
  | _, .row j hj => ⟨1, fun x => by
      simp only [evalAckRowComp, Function.iterate_one]
      exact le_trans ((ackermannPeter_strictMono_left (x 0)).monotone hj)
        ((ackermannPeter_strictMono_right m).monotone (le_prMaxVec x 0))⟩
  | _, .comp (r := q) f gs => by
    obtain ⟨rf, hrf⟩ := evalAckRowComp_le_iterate f
    obtain ⟨rgs, hrgs⟩ := exists_fin_fun fun i : Fin q => evalAckRowComp_le_iterate (gs i)
    let rg := Finset.univ.sup rgs
    refine ⟨rf + rg, fun x => ?_⟩
    have hmax : prMaxVec (fun i => evalAckRowComp (gs i) x) ≤
        (ackermannPeter m)^[rg] (prMaxVec x) := by
      refine prMaxVec_le_of_forall fun i => ?_
      exact le_trans (hrgs i x)
        (ackermannPeter_iterate_le_of_le_steps (Finset.le_sup (Finset.mem_univ i)) _)
    calc evalAckRowComp (.comp f gs) x
        ≤ (ackermannPeter m)^[rf] (prMaxVec (fun i => evalAckRowComp (gs i) x)) := hrf _
      _ ≤ (ackermannPeter m)^[rf] ((ackermannPeter m)^[rg] (prMaxVec x)) :=
          (ackermannPeter_iterate_strictMono m rf).monotone hmax
      _ = (ackermannPeter m)^[rf + rg] (prMaxVec x) :=
          (Function.iterate_add_apply (ackermannPeter m) rf rg (prMaxVec x)).symm

/-- **Strict Row & Grzegorczyk Composition-Core Level Separation:** every row `A_m` is strictly
dominated by `A_{m+1}` everywhere; every `c : AckRowComp m k` (formalizing the composition-closure
(substitution) core of Grzegorczyk's (1953) hierarchy over `A_0..A_m`, without bounded primitive
recursion) is dominated by `(ackermannPeter m)^[r]` applied to `prMaxVec`; for EVERY `m ≥ 1`,
every unary composition of `0, succ, proj, A_0..A_m` is eventually strictly dominated by `A_{m+1}`
(hence `A_{m+1}` is unexpressible in `AckRowComp m 1`), whereas at `m = 0`,
`(A_0)^[3](n) = n + 3 > A_1(n)` for all `n`. -/
theorem ackermannPeter_row_and_grzegorczyk_separation (m : ℕ) :
    (∀ n : ℕ, ackermannPeter m n < ackermannPeter (m + 1) n) ∧
    (∃ N : ℕ, ∀ n ≥ N, ackermannPeter m n < ackermannPeter (m + 1) n) ∧
    (∀ {k : ℕ} (c : AckRowComp m k), ∃ r : ℕ,
      ∀ x : Fin k → ℕ, evalAckRowComp c x ≤ (ackermannPeter m)^[r] (prMaxVec x)) ∧
    (1 ≤ m → ∀ c : AckRowComp m 1, ∃ N : ℕ,
      ∀ n ≥ N, evalAckRowComp c (fun _ => n) < ackermannPeter (m + 1) n) ∧
    (1 ≤ m → ¬ ∃ c : AckRowComp m 1,
      ∀ n : ℕ, evalAckRowComp c (fun _ => n) = ackermannPeter (m + 1) n) ∧
    ∀ n : ℕ, ackermannPeter 1 n < (ackermannPeter 0)^[3] n := by
  have hrow : ∀ n : ℕ, ackermannPeter m n < ackermannPeter (m + 1) n :=
    fun n => ackermannPeter_strictMono_left n (Nat.lt_succ_self m)
  have hdom : 1 ≤ m → ∀ c : AckRowComp m 1, ∃ N : ℕ,
      ∀ n ≥ N, evalAckRowComp c (fun _ => n) < ackermannPeter (m + 1) n := by
    intro hm c
    obtain ⟨r, hr⟩ := evalAckRowComp_le_iterate c
    refine ⟨2 * r, fun n hn => ?_⟩
    have hmax1 : prMaxVec (fun _ : Fin 1 => n) = n := Nat.max_zero n
    have hstep1 : evalAckRowComp c (fun _ => n) ≤ (ackermannPeter m)^[r] n := by
      simpa only [hmax1] using hr (fun _ => n)
    have hiter1 : ∀ t : ℕ, 1 + 2 * t ≤ (ackermannPeter m)^[t] 1 := by
      intro t
      induction t with
      | zero => simp only [mul_zero, add_zero, Function.iterate_zero_apply, le_refl]
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        have h1 : (ackermannPeter m)^[t] 1 + 2 = ackermannPeter 1 ((ackermannPeter m)^[t] 1) :=
          (ackermannPeter_row1 _).symm
        have h2 := (ackermannPeter_strictMono_left ((ackermannPeter m)^[t] 1)).monotone hm
        omega
    let t := n + 1 - r
    have hrt : r + t = n + 1 := by omega
    have hnt : n < (ackermannPeter m)^[t] 1 := by
      have ht := hiter1 t
      omega
    calc evalAckRowComp c (fun _ => n)
        ≤ (ackermannPeter m)^[r] n := hstep1
      _ < (ackermannPeter m)^[r] ((ackermannPeter m)^[t] 1) :=
          ackermannPeter_iterate_strictMono m r hnt
      _ = (ackermannPeter m)^[n + 1] 1 := by
          rw [← Function.iterate_add_apply, hrt]
      _ = ackermannPeter (m + 1) n := (ackermannPeter_succ_eq_iterate m n).symm
  refine ⟨hrow, ⟨0, fun n _ => hrow n⟩, evalAckRowComp_le_iterate, hdom, ?_, ?_⟩
  · rintro hm ⟨c, hc⟩
    obtain ⟨N, hN⟩ := hdom hm c
    have hlt := hN N (le_refl N)
    rw [hc N] at hlt
    exact Nat.lt_irrefl _ hlt
  · intro n
    rw [ackermannPeter_row1]
    change n + 2 < ((n + 1) + 1) + 1
    omega

private theorem mul_le_ack2_iterate (r z : ℕ) : r * z ≤ (ackermannPeter 2)^[r] z := by
  induction r with
  | zero => simp only [zero_mul, Function.iterate_zero_apply, Nat.zero_le]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ackermannPeter_row2]
    have hz : z ≤ (ackermannPeter 2)^[r] z :=
      ackermannPeter_iterate_le_of_le_steps (Nat.zero_le r) z
    rw [Nat.succ_mul]
    omega

/-- **Universal Primitive-Recursive Majorization Theorem:** every primitive recursive code
`c : PRCode k` is strictly dominated everywhere by a fixed row of `ackermannPeter` evaluated at
`prSumVec x`. -/
theorem evalPR_lt_ackermannPeter_sumVec {k : ℕ} (c : PRCode k) :
    ∃ m : ℕ, ∀ x : Fin k → ℕ, evalPR c x < ackermannPeter m (prSumVec x) := by
  induction c with
  | zero k =>
    exact ⟨0, fun x => Nat.zero_lt_succ (prSumVec x)⟩
  | succ =>
    refine ⟨1, fun x => ?_⟩
    simp only [evalPR, prSumVec, Fin.sum_univ_one, ackermannPeter_row1]
    omega
  | @proj k i =>
    refine ⟨0, fun x => ?_⟩
    have hle : x i ≤ prSumVec x :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    change x i < prSumVec x + 1
    omega
  | @comp r k f gs ihf ihgs =>
    obtain ⟨mf, hmf⟩ := ihf
    obtain ⟨mgs, hmgs⟩ := exists_fin_fun ihgs
    let M := max (max mf (Finset.univ.sup mgs)) 2
    have hmf_le : mf ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2_le : 2 ≤ M := le_max_right _ _
    refine ⟨M + 1 + (r + 2), fun x => ?_⟩
    set S := prSumVec x
    have hsum_le : prSumVec (fun j => evalPR (gs j) x) ≤ (ackermannPeter M)^[r + 1] S := by
      have hterm : ∀ j : Fin r, evalPR (gs j) x ≤ ackermannPeter M S := fun j =>
        le_trans (Nat.le_of_lt (hmgs j x))
          ((ackermannPeter_strictMono_left S).monotone
            (le_trans (Finset.le_sup (Finset.mem_univ j))
              (le_trans (le_max_right _ _) (le_max_left _ _))))
      have h1 : prSumVec (fun j => evalPR (gs j) x) ≤ r * ackermannPeter M S := by
        calc ∑ j : Fin r, evalPR (gs j) x
            ≤ ∑ _j : Fin r, ackermannPeter M S := Finset.sum_le_sum fun j _ => hterm j
          _ = r * ackermannPeter M S := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      calc prSumVec (fun j => evalPR (gs j) x)
          ≤ r * ackermannPeter M S := h1
        _ ≤ (ackermannPeter 2)^[r] (ackermannPeter M S) := mul_le_ack2_iterate r _
        _ ≤ (ackermannPeter M)^[r] (ackermannPeter M S) :=
            ackermannPeter_iterate_le_of_le_row h2_le r _
        _ = (ackermannPeter M)^[r + 1] S :=
            (Function.iterate_succ_apply (ackermannPeter M) r S).symm
    calc evalPR (.comp f gs) x
        < ackermannPeter mf (prSumVec (fun j => evalPR (gs j) x)) := hmf _
      _ ≤ ackermannPeter M (prSumVec (fun j => evalPR (gs j) x)) :=
          (ackermannPeter_strictMono_left _).monotone hmf_le
      _ ≤ ackermannPeter M ((ackermannPeter M)^[r + 1] S) :=
          (ackermannPeter_strictMono_right M).monotone hsum_le
      _ = (ackermannPeter M)^[r + 2] S := (Function.iterate_succ_apply' _ _ _).symm
      _ < ackermannPeter (M + 1) (S + (r + 2)) := ackermannPeter_iterate_lt M S (r + 2)
      _ ≤ ackermannPeter (M + 1 + (r + 2)) S := ackermannPeter_add_le (M + 1) S (r + 2)
  | @prec k g h ihg ihh =>
    obtain ⟨mg, hmg⟩ := ihg
    obtain ⟨mh, hmh⟩ := ihh
    let M := max (max mg mh) 2
    have hmg_le : mg ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hmh_le : mh ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have h2_le : 2 ≤ M := le_max_right _ _
    have hprec : ∀ (n : ℕ) (y : Fin k → ℕ),
        evalPR (.prec g h) (Fin.cons n y) < ackermannPeter (M + 1) (prSumVec y + 2 * n) := by
      intro n y
      induction n with
      | zero =>
        rw [evalPR_prec_zero, mul_zero, add_zero]
        exact lt_trans (lt_of_lt_of_le (hmg y) ((ackermannPeter_strictMono_left _).monotone hmg_le))
          (ackermannPeter_strictMono_left _ (Nat.lt_succ_self M))
      | succ n ih =>
        rw [evalPR_prec_succ]
        set S := prSumVec y
        set v := evalPR (.prec g h) (Fin.cons n y)
        set z := ackermannPeter (M + 1) (S + 2 * n)
        have hSn_lt : S + n < z :=
          lt_of_le_of_lt (by omega) ((ackermannPeter_lt_and_step (M + 1)).left (S + 2 * n))
        have hsum_arg : prSumVec (Fin.cons n (Fin.cons v y)) = n + v + S := by
          simp only [S, prSumVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          omega
        have harg_lt : prSumVec (Fin.cons n (Fin.cons v y)) <
            ackermannPeter (M + 1) (S + 2 * n + 1) := by
          have h1 : n + v + S < ackermannPeter 2 z := by
            rw [ackermannPeter_row2]
            omega
          have h2 : ackermannPeter 2 z ≤ ackermannPeter M z :=
            (ackermannPeter_strictMono_left z).monotone h2_le
          have h3 : ackermannPeter M z = ackermannPeter (M + 1) (S + 2 * n + 1) := rfl
          omega
        calc evalPR h (Fin.cons n (Fin.cons v y))
            < ackermannPeter mh (prSumVec (Fin.cons n (Fin.cons v y))) := hmh _
          _ ≤ ackermannPeter M (prSumVec (Fin.cons n (Fin.cons v y))) :=
              (ackermannPeter_strictMono_left _).monotone hmh_le
          _ < ackermannPeter M (ackermannPeter (M + 1) (S + 2 * n + 1)) :=
              ackermannPeter_strictMono_right M harg_lt
          _ = ackermannPeter (M + 1) (S + 2 * (n + 1)) := rfl
    refine ⟨M + 3, fun x => ?_⟩
    rw [← Fin.cons_self_tail x]
    set n := x 0
    set y := Fin.tail x
    have hT : prSumVec (Fin.cons n y) = n + prSumVec y := by
      simp only [prSumVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    set T := prSumVec (Fin.cons n y)
    have h2T : prSumVec y + 2 * n < ackermannPeter (M + 2) T := by
      have h1 : prSumVec y + 2 * n < ackermannPeter 2 T := by
        rw [ackermannPeter_row2]
        omega
      exact lt_of_lt_of_le h1 ((ackermannPeter_strictMono_left T).monotone (by omega))
    calc evalPR (.prec g h) (Fin.cons n y)
        < ackermannPeter (M + 1) (prSumVec y + 2 * n) := hprec n y
      _ < ackermannPeter (M + 1) (ackermannPeter (M + 2) T) :=
          ackermannPeter_strictMono_right (M + 1) h2T
      _ = ackermannPeter (M + 2) (T + 1) := rfl
      _ ≤ ackermannPeter (M + 3) T := ackermannPeter_le_succ_left (M + 2) T

/-- **W. Ackermann (1928) & R. Péter's (1935) Non-Primitive-Recursiveness Theorem:** every unary
primitive recursive function is eventually strictly dominated by `n ↦ A(n, n)`, so NEITHER the
diagonal `n ↦ ackermannPeter n n` NOR binary `ackermannPeter` is primitive recursive. -/
theorem ackermannPeter_not_isPRFun :
    (∀ f : ℕ → ℕ, IsPRFun 1 (fun x => f (x 0)) →
      ∃ N : ℕ, ∀ n ≥ N, f n < ackermannPeter n n) ∧
    ¬ IsPRFun 1 (fun x => ackermannPeter (x 0) (x 0)) ∧
    ¬ IsPRFun 2 (fun x => ackermannPeter (x 0) (x 1)) := by
  have hdom : ∀ f : ℕ → ℕ, IsPRFun 1 (fun x => f (x 0)) →
      ∃ N : ℕ, ∀ n ≥ N, f n < ackermannPeter n n := by
    rintro f ⟨c, hc⟩
    obtain ⟨m, hm⟩ := evalPR_lt_ackermannPeter_sumVec c
    refine ⟨m, fun n hn => ?_⟩
    have h1 := hm (fun _ : Fin 1 => n)
    rw [hc] at h1
    simp only [prSumVec, Fin.sum_univ_one] at h1
    exact lt_of_lt_of_le h1 ((ackermannPeter_strictMono_left n).monotone hn)
  have hdiag : ¬ IsPRFun 1 (fun x => ackermannPeter (x 0) (x 0)) := by
    intro h
    obtain ⟨N, hN⟩ := hdom (fun n => ackermannPeter n n) h
    exact Nat.lt_irrefl _ (hN N (le_refl N))
  have hbin : ¬ IsPRFun 2 (fun x => ackermannPeter (x 0) (x 1)) := by
    intro h
    exact hdiag (isPRFun_comp2 h (isPRFun_proj (0 : Fin 1)) (isPRFun_proj (0 : Fin 1)))
  exact ⟨hdom, hdiag, hbin⟩

/-! ### 3. K. Gödel's (1931) arithmetic `β`-function, Gödel numbering, & universal impossibility -/

/-- K. Gödel's (1931) computable arithmetic `β`-function `β(c, d, i) = c mod (1 + (i + 1) * d)`. -/
@[expose] def godelBeta (c d i : ℕ) : ℕ :=
  c % (1 + (i + 1) * d)

/-- Computable Gödel sequence encoder `xs ↦ (c, d)` using factorial modulus `d = s!` and iterated
Chinese Remainder Theorem (`Nat.chineseRemainder`). -/
@[expose] def godelEncodeList (xs : List ℕ) : ℕ × ℕ :=
  let s := max xs.length (xs.foldr max 0 + 1)
  let d := Nat.factorial s
  let step : ℕ × ℕ × ℕ → ℕ → ℕ × ℕ × ℕ := fun acc x =>
    match acc with
    | (idx, cur, modProd) =>
      let m := 1 + (idx + 1) * d
      let next :=
        if h : Nat.Coprime modProd m then (Nat.chineseRemainder h cur x).val
        else cur
      (idx + 1, next, modProd * m)
  match xs.foldl step (0, 0, 1) with
  | (_, c, _) => (c, d)

private theorem godelMod_coprime {s i j : ℕ} (hij : i < j) (hj : j ≤ s) :
    Nat.Coprime (1 + (i + 1) * Nat.factorial s) (1 + (j + 1) * Nat.factorial s) := by
  set d := Nat.factorial s
  set mi := 1 + (i + 1) * d
  set mj := 1 + (j + 1) * d
  by_contra hnc
  have hg_ne : Nat.gcd mi mj ≠ 1 := hnc
  let p := (Nat.gcd mi mj).minFac
  have hp : Nat.Prime p := Nat.minFac_prime hg_ne
  have hp_mi : p ∣ mi := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left mi mj)
  have hp_mj : p ∣ mj := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right mi mj)
  have hmj_eq : mj = mi + (j - i) * d := by
    have : (j + 1) * d = (i + 1) * d + (j - i) * d := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega
  have hp_diff : p ∣ (j - i) * d := (Nat.dvd_add_right hp_mi).mp (hmj_eq ▸ hp_mj)
  have hp_d : p ∣ d := by
    rcases hp.dvd_mul.mp hp_diff with h1 | h2
    · exact dvd_trans h1 (Nat.dvd_factorial (by omega) (by omega))
    · exact h2
  have hp_mul : p ∣ (i + 1) * d := dvd_mul_of_dvd_right hp_d (i + 1)
  have hp_one : p ∣ 1 := (Nat.dvd_add_left hp_mul).mp hp_mi
  exact hp.not_dvd_one hp_one

private theorem le_list_foldr_max : ∀ (xs : List ℕ) (i : ℕ) (hi : i < xs.length),
    xs[i] ≤ xs.foldr max 0
  | [], _, hi => (Nat.not_lt_zero _ hi).elim
  | a :: as, 0, _ => le_max_left a (as.foldr max 0)
  | a :: as, i + 1, hi =>
    le_trans (le_list_foldr_max as i (Nat.lt_of_succ_lt_succ hi)) (le_max_right a _)

private theorem godelEncodeList_spec (xs : List ℕ) (i : Fin xs.length) :
    godelBeta (godelEncodeList xs).fst (godelEncodeList xs).snd i.val = xs[i.val] := by
  let s := max xs.length (xs.foldr max 0 + 1)
  let d := Nat.factorial s
  let step : ℕ × ℕ × ℕ → ℕ → ℕ × ℕ × ℕ := fun acc x =>
    match acc with
    | (idx, cur, modProd) =>
      let m := 1 + (idx + 1) * d
      let next :=
        if h : Nat.Coprime modProd m then (Nat.chineseRemainder h cur x).val
        else cur
      (idx + 1, next, modProd * m)
  have hinv : ∀ ys : List ℕ, ys.length ≤ s →
      let res := ys.foldl step (0, 0, 1)
      res.fst = ys.length ∧
      res.snd.snd = ∏ j ∈ Finset.range ys.length, (1 + (j + 1) * d) ∧
      ∀ j (hj : j < ys.length), res.snd.fst ≡ ys[j] [MOD 1 + (j + 1) * d] := by
    intro ys
    refine List.reverseRecOn ys ?_ ?_
    · intro _
      exact ⟨rfl, rfl, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
    · intro ys x ih hlen
      have hlen_ys : ys.length ≤ s := by
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      obtain ⟨hidx, hmod, hcongr⟩ := ih hlen_ys
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := ys.foldl step (0, 0, 1)
      rcases acc with ⟨idx, cur, modProd⟩
      simp only at hidx hmod hcongr
      subst hidx
      have hcop : Nat.Coprime modProd (1 + (ys.length + 1) * d) := by
        rw [hmod]
        refine Nat.Coprime.prod_left fun j hj => ?_
        have hlt : j < ys.length := Finset.mem_range.mp hj
        have hle : ys.length ≤ s := hlen_ys
        exact godelMod_coprime hlt hle
      dsimp only [step]
      rw [dite_eq_left hcop]
      simp only [List.length_append, List.length_singleton]
      refine ⟨trivial, ?_, ?_⟩
      · rw [hmod, Finset.prod_range_succ]
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · rw [List.getElem_append_left hlt]
          have hdvd : 1 + (j + 1) * d ∣ modProd := by
            rw [hmod]
            exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hlt)
          exact ((Nat.chineseRemainder hcop cur x).property.left.of_dvd hdvd).trans
            (hcongr j hlt)
        · rw [List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_singleton]
          exact (Nat.chineseRemainder hcop cur x).property.right
  obtain ⟨_, _, hcongr⟩ := hinv xs (le_max_left _ _)
  have hmodEq := hcongr i.val i.isLt
  have hlt : xs[i.val] < 1 + (i.val + 1) * d := by
    have h1 : xs[i.val] ≤ xs.foldr max 0 := le_list_foldr_max xs i.val i.isLt
    have h2 : xs.foldr max 0 + 1 ≤ s := le_max_right _ _
    have h3 : s ≤ d := Nat.self_le_factorial s
    have h4 : d ≤ (i.val + 1) * d := Nat.le_mul_of_pos_left d (Nat.succ_pos i.val)
    omega
  change (xs.foldl step (0, 0, 1)).snd.fst % (1 + (i.val + 1) * d) = xs[i.val]
  exact Eq.trans hmodEq (Nat.mod_eq_of_lt hlt)

/-- **K. Gödel's (1931) Arithmetic `β`-Function Sequence-Coding Theorem:** `godelBeta` is primitive
recursive (`IsPRFun 3`), `godelEncodeList xs` decodes exact entry `xs[i]` at every
`i : Fin xs.length`, and every finite list `xs : List ℕ` (and every length-`n` prefix of
`f : ℕ → ℕ`) is encoded by a pair `(c, d) : ℕ × ℕ` via `godelBeta`. -/
theorem godelBeta_isPRFun_and_sequence_coding :
    IsPRFun 3 (fun x => godelBeta (x 0) (x 1) (x 2)) ∧
    (∀ (xs : List ℕ) (i : Fin xs.length),
      godelBeta (godelEncodeList xs).fst (godelEncodeList xs).snd i.val = xs[i.val]) ∧
    (∀ xs : List ℕ, ∃ c d : ℕ, ∀ i : Fin xs.length, godelBeta c d i.val = xs[i.val]) ∧
    ∀ (n : ℕ) (f : ℕ → ℕ), ∃ c d : ℕ, ∀ i < n, godelBeta c d i = f i := by
  have hbeta : IsPRFun 3 (fun x => godelBeta (x 0) (x 1) (x 2)) :=
    isPRFun_comp2 isPRFun_mod (isPRFun_proj (0 : Fin 3))
      (isPRFun_comp2 isPRFun_add (isPRFun_const 3 1)
        (isPRFun_comp2 isPRFun_mul
          (isPRFun_comp1 isPRFun_succ (isPRFun_proj (2 : Fin 3)))
          (isPRFun_proj (1 : Fin 3))))
  refine ⟨hbeta, godelEncodeList_spec,
    fun xs => ⟨(godelEncodeList xs).fst, (godelEncodeList xs).snd, godelEncodeList_spec xs⟩, ?_⟩
  intro n f
  let xs := (List.range n).map f
  refine ⟨(godelEncodeList xs).fst, (godelEncodeList xs).snd, fun i hi => ?_⟩
  have hlen : xs.length = n := by simp only [xs, List.length_map, List.length_range]
  have hspec := godelEncodeList_spec xs ⟨i, hlen.symm ▸ hi⟩
  simpa only [xs, List.getElem_map, List.getElem_range] using hspec

/-- Computable Cantor-pairing Gödel number `encodePRCode c : ℕ` of a syntactic code
`c : PRCode k`. -/
@[expose] def encodePRCode : {k : ℕ} → PRCode k → ℕ
  | k, .zero _ => 5 * k
  | _, .succ => 1
  | k, .proj i => 5 * prCantorPair k i.val + 2
  | _, .comp (m := m) f gs =>
    let encGs :=
      (List.ofFn fun j : Fin m => encodePRCode (gs j)).foldr
        (fun x acc => prCantorPair x acc + 1) 0
    5 * prCantorPair (encodePRCode f) encGs + 3
  | _, .prec g h =>
    5 * prCantorPair (encodePRCode g) (encodePRCode h) + 4

/-- Computable partial decoder `decodePRCode k n : Option (PRCode k)` inverting `encodePRCode`. -/
@[expose] def decodePRCode (k : ℕ) (n : ℕ) : Option (PRCode k) :=
  let decList : ℕ → ℕ → List ℕ :=
    Nat.rec (fun _ => []) fun _ rec m =>
      match m with
      | 0 => []
      | m' + 1 =>
        match prCantorUnpair m' with
        | (a, b) => a :: rec b
  let decCode : ℕ → (k : ℕ) → ℕ → Option (PRCode k) :=
    Nat.rec (fun _ _ => none) fun fuel rec k n =>
      let tag := n % 5
      let payload := n / 5
      match tag with
      | 0 => if payload = k then some (.zero k) else none
      | 1 =>
        match k, payload with
        | 1, 0 => some .succ
        | _, _ => none
      | 2 =>
        match prCantorUnpair payload with
        | (k', idx) =>
          if k' = k then
            if hi : idx < k then some (.proj ⟨idx, hi⟩) else none
          else none
      | 3 =>
        match prCantorUnpair payload with
        | (ef, egs) =>
          let encGs := decList fuel egs
          match rec encGs.length ef, encGs.mapM (rec k) with
          | some f, some gsList =>
            if hl : gsList.length = encGs.length then
              some (.comp f (fun j => gsList[j.val]'(hl.symm ▸ j.isLt)))
            else none
          | _, _ => none
      | 4 =>
        match k with
        | 0 => none
        | k' + 1 =>
          match prCantorUnpair payload with
          | (eg, eh) =>
            match rec k' eg, rec (k' + 2) eh with
            | some g, some h => some (.prec g h)
            | _, _ => none
      | _ => none
  decCode (n + 1) k n

private def encNatList (xs : List ℕ) : ℕ :=
  xs.foldr (fun x acc => prCantorPair x acc + 1) 0

private def decNatListFuel : ℕ → ℕ → List ℕ :=
  Nat.rec (fun _ => []) fun _ rec m =>
    match m with
    | 0 => []
    | m' + 1 =>
      match prCantorUnpair m' with
      | (a, b) => a :: rec b

private def decPRCodeFuel : ℕ → (k : ℕ) → ℕ → Option (PRCode k) :=
  Nat.rec (fun _ _ => none) fun fuel rec k n =>
    let tag := n % 5
    let payload := n / 5
    match tag with
    | 0 => if payload = k then some (.zero k) else none
    | 1 =>
      match k, payload with
      | 1, 0 => some .succ
      | _, _ => none
    | 2 =>
      match prCantorUnpair payload with
      | (k', idx) =>
        if k' = k then
          if hi : idx < k then some (.proj ⟨idx, hi⟩) else none
        else none
    | 3 =>
      match prCantorUnpair payload with
      | (ef, egs) =>
        let encGs := decNatListFuel fuel egs
        match rec encGs.length ef, encGs.mapM (rec k) with
        | some f, some gsList =>
          if hl : gsList.length = encGs.length then
            some (.comp f (fun j => gsList[j.val]'(hl.symm ▸ j.isLt)))
          else none
        | _, _ => none
    | 4 =>
      match k with
      | 0 => none
      | k' + 1 =>
        match prCantorUnpair payload with
        | (eg, eh) =>
          match rec k' eg, rec (k' + 2) eh with
          | some g, some h => some (.prec g h)
          | _, _ => none
    | _ => none

private theorem decNatListFuel_encNatList (xs : List ℕ) :
    ∀ fuel : ℕ, encNatList xs ≤ fuel → decNatListFuel fuel (encNatList xs) = xs := by
  induction xs with
  | nil =>
    intro fuel _
    cases fuel <;> rfl
  | cons x xs ih =>
    intro fuel hle
    have hle' : prCantorPair x (encNatList xs) + 1 ≤ fuel := hle
    cases fuel with
    | zero => omega
    | succ fuel =>
      change (match prCantorUnpair (prCantorPair x (encNatList xs)) with
        | (a, b) => a :: decNatListFuel fuel b) = x :: xs
      rw [prCantorUnpair_pair]
      dsimp only
      have hxs : encNatList xs ≤ fuel := by
        have hb := (prCantorPair_bounds x (encNatList xs)).right.left
        omega
      rw [ih fuel hxs]

private theorem lt_encNatList_of_mem : ∀ {xs : List ℕ} {x : ℕ}, x ∈ xs → x < encNatList xs
  | [], _, h => (List.not_mem_nil h).elim
  | a :: as, x, h => by
    change x < prCantorPair a (encNatList as) + 1
    rcases List.mem_cons.mp h with rfl | hmem
    · have hb := (prCantorPair_bounds x (encNatList as)).left
      omega
    · have hlt := lt_encNatList_of_mem hmem
      have hb := (prCantorPair_bounds a (encNatList as)).right.left
      omega

private theorem mapM_ofFn_eq_some {α β : Type} {m : ℕ} (f : α → Option β) (g : Fin m → α)
    (h : Fin m → β) (hfg : ∀ j : Fin m, f (g j) = some (h j)) :
    (List.ofFn g).mapM f = some (List.ofFn h) := by
  induction m with
  | zero =>
    simp only [List.ofFn_zero, List.mapM_nil, pure]
  | succ m ih =>
    rw [List.ofFn_succ, List.mapM_cons, hfg 0]
    simp only [List.ofFn_succ]
    rw [ih (fun j => g j.succ) (fun j => h j.succ) (fun j => hfg j.succ)]
    rfl

private theorem decPRCodeFuel_succ (fuel k n : ℕ) :
    decPRCodeFuel (fuel + 1) k n =
      match n % 5 with
      | 0 => if n / 5 = k then some (.zero k) else none
      | 1 =>
        match k, n / 5 with
        | 1, 0 => some .succ
        | _, _ => none
      | 2 =>
        match prCantorUnpair (n / 5) with
        | (k', idx) =>
          if k' = k then
            if hi : idx < k then some (.proj ⟨idx, hi⟩) else none
          else none
      | 3 =>
        match prCantorUnpair (n / 5) with
        | (ef, egs) =>
          let encGs := decNatListFuel fuel egs
          match decPRCodeFuel fuel encGs.length ef, encGs.mapM (decPRCodeFuel fuel k) with
          | some f, some gsList =>
            if hl : gsList.length = encGs.length then
              some (PRCode.comp f (fun j => gsList[j.val]'(hl.symm ▸ j.isLt)))
            else none
          | _, _ => none
      | 4 =>
        match k with
        | 0 => none
        | k' + 1 =>
          match prCantorUnpair (n / 5) with
          | (eg, eh) =>
            match decPRCodeFuel fuel k' eg, decPRCodeFuel fuel (k' + 2) eh with
            | some g, some h => some (PRCode.prec g h)
            | _, _ => none
      | _ => none := rfl

private theorem decPRCodeCompStep {m k : ℕ} (f : PRCode m) (gs : Fin m → PRCode k)
    (fuel ef : ℕ) (encGs : List ℕ) (hlen : m = encGs.length)
    (hf : decPRCodeFuel fuel m ef = some f)
    (hgs : encGs.mapM (decPRCodeFuel fuel k) = some (List.ofFn gs)) :
    (match decPRCodeFuel fuel encGs.length ef, encGs.mapM (decPRCodeFuel fuel k) with
     | some f', some gsList =>
       if hl : gsList.length = encGs.length then
         some (PRCode.comp f' (fun j => gsList[j.val]'(hl.symm ▸ j.isLt)))
       else none
     | _, _ => none) = some (PRCode.comp f gs) := by
  subst hlen
  rw [hf, hgs]
  simp only [List.length_ofFn, ↓reduceDIte]
  congr 2
  funext j
  simp only [List.getElem_ofFn]

private theorem prTagUnpack {a b tag fuel : ℕ} (htag_pos : 1 ≤ tag) (htag : tag < 5)
    (hlt : 5 * prCantorPair a b + tag < fuel + 1) :
    (5 * prCantorPair a b + tag) % 5 = tag ∧
    (5 * prCantorPair a b + tag) / 5 = prCantorPair a b ∧
    a < fuel ∧ b < fuel := by
  have hpay : prCantorPair a b < fuel := by omega
  obtain ⟨ha, hb, _⟩ := prCantorPair_bounds a b
  exact ⟨by omega, by omega, lt_of_le_of_lt ha hpay, lt_of_le_of_lt hb hpay⟩

private theorem decPRCodeFuel_encode {k : ℕ} (c : PRCode k) :
    ∀ fuel : ℕ, encodePRCode c < fuel → decPRCodeFuel fuel k (encodePRCode c) = some c := by
  induction c with
  | zero k =>
    intro fuel hlt
    cases fuel with
    | zero => exact (Nat.not_lt_zero _ hlt).elim
    | succ fuel =>
      rw [encodePRCode, decPRCodeFuel_succ]
      have hmod : (5 * k) % 5 = 0 := Nat.mul_mod_right 5 k
      have hdiv : (5 * k) / 5 = k := Nat.mul_div_right k (by omega)
      simp only [hmod, hdiv, ↓reduceIte]
  | succ =>
    intro fuel hlt
    cases fuel with
    | zero => exact (Nat.not_lt_zero _ hlt).elim
    | succ fuel => rfl
  | @proj k i =>
    intro fuel hlt
    cases fuel with
    | zero => exact (Nat.not_lt_zero _ hlt).elim
    | succ fuel =>
      rw [encodePRCode, decPRCodeFuel_succ]
      set p := prCantorPair k i.val
      have hmod : (5 * p + 2) % 5 = 2 := by omega
      have hdiv : (5 * p + 2) / 5 = p := by omega
      simp only [hmod, hdiv, p, prCantorUnpair_pair, ↓reduceIte, i.isLt, ↓reduceDIte]
  | @comp m k f gs ihf ihgs =>
    intro fuel hlt
    cases fuel with
    | zero => exact (Nat.not_lt_zero _ hlt).elim
    | succ fuel =>
      set ls := List.ofFn fun j : Fin m => encodePRCode (gs j)
      set egs := encNatList ls
      have hcode : encodePRCode (PRCode.comp f gs) = 5 * prCantorPair (encodePRCode f) egs + 3 :=
        rfl
      rw [hcode] at hlt ⊢
      obtain ⟨hmod, hdiv, hef_lt, hegs_lt⟩ := prTagUnpack (by omega) (by omega) hlt
      have hdec_ls : decNatListFuel fuel egs = ls :=
        decNatListFuel_encNatList ls fuel (Nat.le_of_lt hegs_lt)
      have hlen_ls : ls.length = m := List.length_ofFn
      have hmap : ls.mapM (decPRCodeFuel fuel k) = some (List.ofFn gs) := by
        refine mapM_ofFn_eq_some (decPRCodeFuel fuel k)
          (fun j => encodePRCode (gs j)) gs fun j => ?_
        have hj_lt : encodePRCode (gs j) < fuel :=
          lt_trans (lt_encNatList_of_mem (List.mem_ofFn.mpr ⟨j, rfl⟩)) hegs_lt
        exact ihgs j fuel hj_lt
      rw [decPRCodeFuel_succ, hmod, hdiv, prCantorUnpair_pair]
      dsimp only
      rw [hdec_ls]
      exact decPRCodeCompStep f gs fuel (encodePRCode f) ls hlen_ls.symm (ihf fuel hef_lt) hmap
  | @prec k g h ihg ihh =>
    intro fuel hlt
    cases fuel with
    | zero => exact (Nat.not_lt_zero _ hlt).elim
    | succ fuel =>
      have hcode : encodePRCode (PRCode.prec g h) =
          5 * prCantorPair (encodePRCode g) (encodePRCode h) + 4 := rfl
      rw [hcode] at hlt ⊢
      obtain ⟨hmod, hdiv, heg_lt, heh_lt⟩ := prTagUnpack (by omega) (by omega) hlt
      rw [decPRCodeFuel_succ, hmod, hdiv]
      simp only [prCantorUnpair_pair, ihg fuel heg_lt, ihh fuel heh_lt]

private theorem decodePRCode_encodePRCode_aux {k : ℕ} (c : PRCode k) :
    decodePRCode k (encodePRCode c) = some c :=
  decPRCodeFuel_encode c (encodePRCode c + 1) (Nat.lt_succ_self _)

/-- **Computable Injective Gödel Numbering `PRCode k ↪ ℕ`.** -/
@[expose] def encodePRCodeEmb (k : ℕ) : PRCode k ↪ ℕ where
  toFun := encodePRCode
  inj' c₁ c₂ h := by
    have h1 := decodePRCode_encodePRCode_aux c₁
    have h2 := decodePRCode_encodePRCode_aux c₂
    rw [h] at h1
    exact Option.some.inj (h1.symm.trans h2)

/-- **Computable Total Universal Evaluator for Unary Primitive Recursive Codes.** -/
@[expose] def universalEvalPR (e n : ℕ) : ℕ :=
  match decodePRCode 1 e with
  | some c => evalPR c (fun _ => n)
  | none => 0

/-- **Exact Roundtrip & Embedding Law for `encodePRCode`, `decodePRCode`, & `encodePRCodeEmb`.** -/
theorem decodePRCode_encodePRCode {k : ℕ} (c : PRCode k) :
    decodePRCode k (encodePRCode c) = some c ∧ encodePRCodeEmb k c = encodePRCode c :=
  ⟨decodePRCode_encodePRCode_aux c, rfl⟩

/-- **No Total Universal Evaluator Is Primitive Recursive & Kleene–Cantor Diagonal Obstruction:**
NO binary function enumerating all unary `PRCode 1` functions lies in `IsPRFun 2` (in particular,
computable `universalEvalPR` is not primitive recursive), and every fixed-point-free PR `g` yields a
PR diagonal `n ↦ g (U n n)` escaping every row of any PR binary `U`. -/
theorem no_isPRFun_universal_eval :
    (∀ U : ℕ → ℕ → ℕ,
      (∀ c : PRCode 1, ∃ e : ℕ, ∀ n : ℕ, U e n = evalPR c (fun _ => n)) →
        ¬ IsPRFun 2 (fun x => U (x 0) (x 1))) ∧
    (∀ (c : PRCode 1) (n : ℕ), universalEvalPR (encodePRCode c) n = evalPR c (fun _ => n)) ∧
    ¬ IsPRFun 2 (fun x => universalEvalPR (x 0) (x 1)) ∧
    ∀ (U : ℕ → ℕ → ℕ) (g : ℕ → ℕ),
      IsPRFun 2 (fun x => U (x 0) (x 1)) →
      IsPRFun 1 (fun x => g (x 0)) →
      (∀ n : ℕ, g n ≠ n) →
      IsPRFun 1 (fun x => g (U (x 0) (x 0))) ∧ ∀ e : ℕ, ∃ n : ℕ, U e n ≠ g (U n n) := by
  have hdiag : ∀ (U : ℕ → ℕ → ℕ) (g : ℕ → ℕ),
      IsPRFun 2 (fun x => U (x 0) (x 1)) →
      IsPRFun 1 (fun x => g (x 0)) →
      (∀ n : ℕ, g n ≠ n) →
      IsPRFun 1 (fun x => g (U (x 0) (x 0))) ∧ ∀ e : ℕ, ∃ n : ℕ, U e n ≠ g (U n n) := by
    intro U g hU hg hne
    refine ⟨isPRFun_comp1 hg
      (isPRFun_comp2 hU (isPRFun_proj (0 : Fin 1)) (isPRFun_proj (0 : Fin 1))),
      fun e => ⟨e, (hne (U e e)).symm⟩⟩
  have hnoU : ∀ U : ℕ → ℕ → ℕ,
      (∀ c : PRCode 1, ∃ e : ℕ, ∀ n : ℕ, U e n = evalPR c (fun _ => n)) →
        ¬ IsPRFun 2 (fun x => U (x 0) (x 1)) := by
    intro U huniv hU
    obtain ⟨⟨cd, hcd⟩, hesc⟩ := hdiag U Nat.succ hU isPRFun_succ (fun n => Nat.succ_ne_self n)
    obtain ⟨e, he⟩ := huniv cd
    obtain ⟨n, hn⟩ := hesc e
    have h1 := he n
    have h2 := hcd (fun _ : Fin 1 => n)
    exact hn (h1.trans h2)
  have huniv_eval : ∀ (c : PRCode 1) (n : ℕ),
      universalEvalPR (encodePRCode c) n = evalPR c (fun _ => n) := by
    intro c n
    simp only [universalEvalPR, decodePRCode_encodePRCode_aux]
  exact ⟨hnoU, huniv_eval,
    hnoU universalEvalPR (fun c => ⟨encodePRCode c, huniv_eval c⟩), hdiag⟩

end Cslib.Computability.PrimRecAckermannAndGodelBeta
