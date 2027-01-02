/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Computability.Ackermann
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Logic.Godel.GodelBetaFunction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Nth

/-!
# Primitive Recursive Codes, Unary Ackermann-Row Compositions, and Gödel's Beta Function

Computable (`0 noncomputable` definitions), zero-`Real`, and zero-`Complex` formalization built on
Mathlib's `Primrec` (`Mathlib.Computability.Primrec.List`), `Computable`/`Partrec`
(`Mathlib.Computability.Partrec`), `ack` (`Mathlib.Computability.Ackermann`),
`Nat.beta`/`Nat.unbeta` (`Mathlib.Logic.Godel.GodelBetaFunction`), and `Nat.pair`/`Nat.unpair`
(`Mathlib.Data.Nat.Pairing`):

1. **Skolem (1923) and Gödel's (1931) arity-indexed syntactic codes (`PRCode`):**
   inductive syntax `PRCode : ℕ → Type` (`zero`, `succ`, `proj`, `comp`, `prec`) with computable
   evaluator `evalPR`, exact equivalence `exists_prCode_iff_primrec` with Mathlib's `Primrec` on
   `(Fin k → ℕ) → ℕ` (via `Nat.Primrec'.prim_iff`), and number-theoretic `Primrec` lemmas for
   `Nat.factorial`, `(· ∣ ·)`, `Nat.gcd`, `Nat.Prime`, and `Nat.nth Nat.Prime`.
2. **Ackermann (1928), Péter (1935), and Robinson (1948) row bounds and unary composition closure:**
   iteration and nesting laws on Mathlib's `ack`, explicit unary `PRCode 1` implementations
   `prAckRow m` of every fixed row, the unary Ackermann-row composition closure `AckRowComp m`
   (generated only from `0`, `succ`, projections, and unary rows `ack 0..ack m` under composition,
   with no binary generators and no bounded primitive recursion: single-coordinate dependence
   `evalAckRowComp_const_or_unary`, non-expressibility of binary addition
   `not_exists_evalAckRowComp_eq_add`, `m = 1` to `m = 0` semantic collapse
   `exists_evalAckRowComp_zero_of_one`, and row separation `not_exists_evalAckRowComp_eq_ack_succ`
   for all `m ≥ 1`), and universal majorization of every `PRCode k` by a fixed row of `ack` at
   `∑ i, x i`. Classical Grzegorczyk classes `E^m` (whose generator conventions at `m = 0` also
   vary in the literature) are not formalized in this repository; informal comparisons with `E^m`
   and the informal characterization of `AckRowComp 2 1` as constants and `n ↦ 2^a * n + b` are
   not formalized.
3. **Gödel's (1931) `β`-function, syntactic Gödel numbering, and universal evaluator:**
   primitive recursiveness `primrec₂_nat_beta` and prefix-coding corollary for Mathlib's
   `Nat.beta`/`Nat.unbeta`, computable injective Gödel numbering `encodePRCodeEmb k : PRCode k ↪ ℕ`
   and `Encodable (PRCode k)` instance (`instEncodablePRCode`) with left inverse `decodePRCode`
   over `Nat.pair`/`Encodable.encodeList`, formally proved computability of the general-arity
   evaluator `universalEvalPRList` and the total unary universal evaluator `universalEvalPR`
   (`computable₂_universalEvalPR`), and Kleene-Cantor diagonalization proving no total universal
   evaluator for `PRCode 1` (in particular `universalEvalPR`) is `Primrec₂`.

## Main definitions

* `PRCode`, `evalPR`: arity-indexed primitive recursive syntax and its computable evaluator.
* `prAckRow`: computable `PRCode 1` implementing each fixed row `ack m`.
* `AckRowComp`, `evalAckRowComp`: unary Ackermann-row composition closure over `0`, `succ`,
  projections, and unary rows `ack 0..ack m`, and its evaluator (cannot express binary `+` by
  `not_exists_evalAckRowComp_eq_add`; classical Grzegorczyk classes `E^m` are not formalized here).
* `encodePRCode`, `decodePRCode`, `instEncodablePRCode`, `encodePRCodeEmb`, `universalEvalPRList`,
  `universalEvalPR`: computable injective Gödel numbering and `Encodable` instance for `PRCode k`,
  its verified left inverse, and the general-arity and unary universal evaluators.

## Main results

* `exists_prCode_iff_primrec`: a function `(Fin k → ℕ) → ℕ` is represented by a `PRCode k` if and
  only if it satisfies Mathlib's `Primrec`.
* `primrec_nat_factorial`, `primrecRel_nat_dvd`, `primrec₂_nat_gcd`, `primrecPred_nat_prime`,
  `primrec_nat_nth_prime`: primitive recursiveness of `Nat.factorial`, divisibility, `Nat.gcd`,
  `Nat.Prime`, and `Nat.nth Nat.Prime`.
* `ack_succ_eq_iterate`, `ack_iterate_lt`, `ack_add_le`: iteration and nesting laws for `ack`.
* `evalPR_prAckRow`, `primrec_ack_row`: correctness of `prAckRow m` and primitive recursiveness of
  every fixed row `ack m`.
* `evalAckRowComp_const_or_unary`, `not_exists_evalAckRowComp_eq_add`,
  `exists_evalAckRowComp_zero_of_one`: structural properties of the unary Ackermann-row
  composition closure (single-coordinate dependence, non-expressibility of binary `+`, and
  semantic collapse of `m = 1` to `m = 0`).
* `evalAckRowComp_le_iterate`, `evalAckRowComp_eventually_lt_ack_succ`,
  `not_exists_evalAckRowComp_eq_ack_succ`: iteration majorization of `AckRowComp m` and strict
  unary Ackermann-row composition level separation for all `m ≥ 1`.
* `evalPR_lt_ack_sumVec`: universal majorization of every `PRCode k` by a fixed row of `ack` at
  `∑ i, x i`.
* `primrec₂_nat_beta`, `exists_nat_beta_eq_prefix`: primitive recursiveness of `Nat.beta` and
  prefix sequence coding from `Nat.beta_unbeta_coe`.
* `decodePRCode_encodePRCode`: exact left-inverse roundtrip for `decodePRCode` and `encodePRCode`.
* `computable_universalEvalPRList`, `computable₂_universalEvalPR`, `universalEvalPR_encodePRCode`,
  `no_primrec_universal_eval`, `not_primrec₂_universalEvalPR`: formal computability and
  universality of `universalEvalPR` on `PRCode 1` together with Kleene-Cantor diagonal
  impossibility of any primitive recursive total universal evaluator.

## References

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

open scoped BigOperators Nat

/-! ### 1. Syntactic `PRCode` calculus, `Primrec` equivalence, and number-theoretic `Primrec` -/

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

/-- Computable denotational evaluator `evalPR c : (Fin k → ℕ) → ℕ` for `c : PRCode k`. -/
@[expose] def evalPR : {k : ℕ} → PRCode k → (Fin k → ℕ) → ℕ
  | _, .zero _, _ => 0
  | _, .succ, x => x 0 + 1
  | _, .proj i, x => x i
  | _, .comp f gs, x => evalPR f (fun j => evalPR (gs j) x)
  | _, .prec g h, x =>
    (x 0).rec (evalPR g (Fin.tail x)) fun n ih =>
      evalPR h (Fin.cons n (Fin.cons ih (Fin.tail x)))

private theorem evalPR_prec_zero {k : ℕ} (g : PRCode k) (h : PRCode (k + 2)) (y : Fin k → ℕ) :
    evalPR (.prec g h) (Fin.cons 0 y) = evalPR g y := rfl

private theorem evalPR_prec_succ {k : ℕ} (g : PRCode k) (h : PRCode (k + 2))
    (n : ℕ) (y : Fin k → ℕ) :
    evalPR (.prec g h) (Fin.cons (n + 1) y) =
      evalPR h (Fin.cons n (Fin.cons (evalPR (.prec g h) (Fin.cons n y)) y)) := by
  simp only [evalPR, Fin.cons_zero, Fin.tail_cons]

private theorem vector_get_cons_eq {k : ℕ} (a : ℕ) (v : List.Vector ℕ k) :
    (a ::ᵥ v).get = Fin.cons a v.get := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp only [List.Vector.get_cons_zero, Fin.cons_zero]
  · intro i
    simp only [List.Vector.get_cons_succ, Fin.cons_succ]

private theorem vector_get_tail_eq {k : ℕ} (v : List.Vector ℕ (k + 1)) :
    v.tail.get = Fin.tail v.get := by
  funext i
  simp only [List.Vector.get_tail_succ, Fin.tail]

private theorem prCode_to_natPrimrec' {k : ℕ} (c : PRCode k) :
    Nat.Primrec' (fun v : List.Vector ℕ k => evalPR c v.get) := by
  induction c with
  | zero k => exact Nat.Primrec'.const 0
  | succ =>
    exact Nat.Primrec'.succ.of_eq fun v => by
      simp only [evalPR, List.Vector.get_zero, Nat.succ_eq_add_one]
  | proj i => exact Nat.Primrec'.get i
  | comp f gs ihf ihgs =>
    exact (ihf.comp _ ihgs).of_eq fun v => by
      simp only [evalPR]
      congr 1
      funext j
      exact List.Vector.get_ofFn _ _
  | prec g h ihg ihh =>
    exact (ihg.prec ihh).of_eq fun v => by
      simp only [evalPR, List.Vector.get_zero, ← vector_get_tail_eq, ← vector_get_cons_eq]

private theorem natPrimrec'_to_prCode {k : ℕ} {g : List.Vector ℕ k → ℕ} (hg : Nat.Primrec' g) :
    ∃ c : PRCode k, ∀ v : List.Vector ℕ k, evalPR c v.get = g v := by
  induction hg with
  | zero => exact ⟨.zero 0, fun _ => rfl⟩
  | succ =>
    exact ⟨.succ, fun v => by simp only [evalPR, List.Vector.get_zero, Nat.succ_eq_add_one]⟩
  | get i => exact ⟨.proj i, fun _ => rfl⟩
  | comp g _ _ ihf ihg =>
    obtain ⟨cf, hcf⟩ := ihf
    choose cgs hcgs using ihg
    refine ⟨.comp cf cgs, fun v => ?_⟩
    have harg : (fun j => evalPR (cgs j) v.get) = (List.Vector.ofFn fun j => g j v).get := by
      funext j
      rw [hcgs j v, List.Vector.get_ofFn]
    simpa only [evalPR, harg] using hcf (List.Vector.ofFn fun j => g j v)
  | prec _ _ ihf ihg =>
    obtain ⟨cf, hcf⟩ := ihf
    obtain ⟨cg, hcg⟩ := ihg
    refine ⟨.prec cf cg, fun v => ?_⟩
    simp only [evalPR, List.Vector.get_zero, ← vector_get_tail_eq]
    induction v.head with
    | zero => exact hcf v.tail
    | succ n ih =>
      change evalPR cg (Fin.cons n (Fin.cons _ v.tail.get)) = _
      rw [ih, ← vector_get_cons_eq, ← vector_get_cons_eq]
      exact hcg (n ::ᵥ _ ::ᵥ v.tail)

/-- **Syntactic–Semantic Characterization of `PRCode`:** a `k`-ary function `f : (Fin k → ℕ) → ℕ`
is represented by a syntactic code `c : PRCode k` if and only if `Primrec f`. -/
theorem exists_prCode_iff_primrec {k : ℕ} {f : (Fin k → ℕ) → ℕ} :
    (∃ c : PRCode k, ∀ x, evalPR c x = f x) ↔ Primrec f := by
  constructor
  · rintro ⟨c, hc⟩
    exact ((prCode_to_natPrimrec' c).to_prim.comp Primrec.vector_ofFn').of_eq fun x => by
      rw [funext (List.Vector.get_ofFn x), hc x]
  · intro hf
    obtain ⟨c, hc⟩ := natPrimrec'_to_prCode (Nat.Primrec'.of_prim (hf.comp Primrec.vector_get'))
    exact ⟨c, fun x => by
      simpa only [funext (List.Vector.get_ofFn x)] using hc (List.Vector.ofFn x)⟩

/-- `Nat.factorial` is primitive recursive. -/
theorem primrec_nat_factorial : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp .fst) .snd).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (n + 1) * Nat.rec 1 (fun k r => (k + 1) * r) n = (n + 1)!
      rw [Nat.factorial_succ, ih]

/-- Divisibility `(· ∣ ·)` on `ℕ` is a primitive recursive relation. -/
theorem primrecRel_nat_dvd : PrimrecRel (fun a b : ℕ => a ∣ b) :=
  PrimrecRel.of_eq
    (Primrec.eq.comp (Primrec.nat_mod.comp .snd .fst) (.const 0)).primrecRel
    fun _ _ => Nat.dvd_iff_mod_eq_zero.symm

/-- `Nat.gcd` is primitive recursive. -/
theorem primrec₂_nat_gcd : Primrec₂ Nat.gcd := by
  have hdvd : PrimrecRel (fun (p : ℕ × ℕ) (d : ℕ) => d ∣ p.1 ∧ d ∣ p.2) :=
    (primrecRel_nat_dvd.comp .snd (Primrec.fst.comp .fst)).and
      (primrecRel_nat_dvd.comp .snd (Primrec.snd.comp .fst))
  refine (Primrec.nat_findGreatest Primrec.nat_add hdvd).to₂.of_eq fun a b => ?_
  by_cases h0 : a + b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    simp only [ha, hb, add_zero, Nat.findGreatest_zero, Nat.gcd_zero_left]
  · have ⟨hg_pos, hg_le⟩ : 0 < Nat.gcd a b ∧ Nat.gcd a b ≤ a + b := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact ⟨Nat.gcd_pos_of_pos_right 0 (by omega),
          (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right 0 b)).trans (by omega)⟩
      · exact ⟨Nat.gcd_pos_of_pos_left b ha,
          (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)).trans (by omega)⟩
    have hgd : Nat.gcd a b ∣ a ∧ Nat.gcd a b ∣ b := ⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b⟩
    have hspec := Nat.findGreatest_spec (P := fun d => d ∣ a ∧ d ∣ b) hg_le hgd
    exact le_antisymm (Nat.le_of_dvd hg_pos (Nat.dvd_gcd hspec.1 hspec.2))
      (Nat.le_findGreatest hg_le hgd)

/-- `Nat.Prime` is a primitive recursive predicate. -/
theorem primrecPred_nat_prime : PrimrecPred Nat.Prime := by
  have hnot : PrimrecRel (fun d n : ℕ => ¬ (2 ≤ d ∧ d ∣ n)) :=
    ((Primrec.nat_le.comp (.const 2) .fst).and primrecRel_nat_dvd).not
  refine ((Primrec.nat_le.comp (.const 2) .id).and (hnot.forall_lt.comp .id .id)).of_eq fun n => ?_
  rw [Nat.prime_def_lt']
  constructor
  · rintro ⟨h2, hd⟩
    exact ⟨h2, fun m hm2 hmlt hdvd => hd m hmlt ⟨hm2, hdvd⟩⟩
  · rintro ⟨h2, hd⟩
    exact ⟨h2, fun m hmlt ⟨hm2, hdvd⟩ => hd m hm2 hmlt hdvd⟩

/-- The `n`-th prime enumeration `Nat.nth Nat.Prime` is primitive recursive (via Euclid's factorial
bound `p! + 1` and bounded `List.findIdx` search). -/
theorem primrec_nat_nth_prime : Primrec (Nat.nth Nat.Prime) := by
  let nextPrime (p : ℕ) : ℕ :=
    (List.range (p ! + 2)).findIdx fun m => decide (p < m ∧ Nat.Prime m)
  have hpred : Primrec₂ (fun p m : ℕ => decide (p < m ∧ Nat.Prime m)) :=
    (Primrec.nat_lt.and (primrecPred_nat_prime.comp .snd)).decide
  have hnext : Primrec nextPrime :=
    Primrec.list_findIdx
      (Primrec.list_range.comp (Primrec.nat_add.comp primrec_nat_factorial (.const 2))) hpred
  refine (Primrec.nat_rec₁ 2 (hnext.comp .snd).to₂).of_eq fun n => ?_
  have hinf : (Set.ofPred Nat.Prime).Infinite :=
    Set.infinite_of_not_bddAbove Nat.not_bddAbove_setOfPred_prime
  induction n with
  | zero => exact Nat.nth_prime_zero_eq_two.symm
  | succ n ih =>
    change nextPrime (Nat.rec 2 (fun _ p => nextPrime p) n) = Nat.nth Nat.Prime (n + 1)
    rw [ih]
    set p := Nat.nth Nat.Prime n
    set q := Nat.nth Nat.Prime (n + 1)
    let r := (p ! + 1).minFac
    have hr_prime : Nat.Prime r := Nat.minFac_prime (by have := Nat.factorial_pos p; omega)
    have hr_dvd : r ∣ p ! + 1 := Nat.minFac_dvd _
    have hp_lt_r : p < r := by
      by_contra hle
      have hr_dvd_fact : r ∣ p ! := Nat.dvd_factorial hr_prime.pos (Nat.not_lt.mp hle)
      exact hr_prime.not_dvd_one ((Nat.dvd_add_right hr_dvd_fact).mp hr_dvd)
    have hq_le_r : q ≤ r := (Nat.nth_add_one_le_iff hinf hr_prime).mpr hp_lt_r
    have hq_lt : q < (List.range (p ! + 2)).length := by
      rw [List.length_range]
      have hr_le : r ≤ p ! + 1 := Nat.le_of_dvd (Nat.succ_pos _) hr_dvd
      omega
    have hq_prime : Nat.Prime q := Nat.nth_mem_of_infinite hinf (n + 1)
    have hp_lt_q : p < q := (Nat.nth_lt_nth hinf).mpr (Nat.lt_succ_self n)
    refine (List.findIdx_eq hq_lt).mpr ⟨?_, fun j hj => ?_⟩
    · simp only [List.getElem_range, decide_eq_true_eq]
      exact ⟨hp_lt_q, hq_prime⟩
    · simp only [List.getElem_range, decide_eq_false_iff_not]
      rintro ⟨hpj, hj_prime⟩
      have hq_le_j : q ≤ j := (Nat.nth_add_one_le_iff hinf hj_prime).mpr hpj
      omega

/-! ### 2. Ackermann iteration laws, row codes, unary row compositions, and PR majorization -/

/-- Each successor row `ack (m + 1) n` equals the `(n + 1)`-fold iterate of `ack m` at `1`. -/
theorem ack_succ_eq_iterate (m n : ℕ) : ack (m + 1) n = (ack m)^[n + 1] 1 := by
  induction n with
  | zero => simp only [ack_succ_zero, zero_add, Function.iterate_one]
  | succ n ih => rw [ack_succ_succ, ih, Function.iterate_succ_apply' (ack m) (n + 1) 1]

/-- The `c`-fold iterate `(ack m)^[c] n` is strictly bounded by `ack (m + 1) (n + c)`. -/
theorem ack_iterate_lt (m n c : ℕ) : (ack m)^[c] n < ack (m + 1) (n + c) := by
  induction c with
  | zero => simpa only [Function.iterate_zero_apply, add_zero] using lt_ack_right (m + 1) n
  | succ c ih =>
    rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]
    exact ack_strictMono_right m ih

/-- Shifting an additive offset from the second argument of `ack` into the row index can only
increase the value: `ack m (n + c) ≤ ack (m + c) n`. -/
theorem ack_add_le (m n c : ℕ) : ack m (n + c) ≤ ack (m + c) n := by
  induction c generalizing m n with
  | zero => exact le_rfl
  | succ c ih =>
    rw [show n + (c + 1) = (n + 1) + c by omega, show m + (c + 1) = (m + c) + 1 by omega]
    exact (ih m (n + 1)).trans (ack_succ_right_le_ack_succ_left (m + c) n)

private theorem ack_iterate_le_of_le_steps {m r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (n : ℕ) :
    (ack m)^[r₁] n ≤ (ack m)^[r₂] n := by
  induction hr with
  | refl => exact le_rfl
  | @step k _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (lt_ack_right m _).le

private theorem ack_iterate_le_of_le_row {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (r n : ℕ) :
    (ack m₁)^[r] n ≤ (ack m₂)^[r] n := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (ack_mono_left _ hm).trans (ack_mono_right m₂ ih)

/-- Computable syntactic `PRCode 1` implementing the `m`-th row `ack m` of the Ackermann
function. -/
@[expose] def prAckRow : ℕ → PRCode 1
  | 0 => .succ
  | m + 1 =>
    .prec ((fun c : PRCode 0 => PRCode.comp .succ (fun _ => c))^[ack m 1] (.zero 0))
      (.comp (prAckRow m) (fun _ => .proj 1))

private theorem evalPR_iterSucc_zero (c : ℕ) (y : Fin 0 → ℕ) :
    evalPR ((fun code : PRCode 0 => PRCode.comp .succ (fun _ => code))^[c] (.zero 0)) y = c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Function.iterate_succ_apply']
    simp only [evalPR, ih]

/-- `prAckRow m` evaluates to the `m`-th row `ack m` on every unary input. -/
theorem evalPR_prAckRow (m n : ℕ) : evalPR (prAckRow m) (fun _ => n) = ack m n := by
  induction m generalizing n with
  | zero => simp only [prAckRow, evalPR, ack_zero]
  | succ m ih =>
    have hcons : ∀ k : ℕ, evalPR (prAckRow (m + 1)) (Fin.cons k Fin.elim0) = ack (m + 1) k := by
      intro k
      induction k with
      | zero =>
        simp only [prAckRow]
        rw [evalPR_prec_zero, evalPR_iterSucc_zero, ack_succ_zero]
      | succ k ihk =>
        simp only [prAckRow]
        rw [evalPR_prec_succ, ack_succ_succ]
        change evalPR (prAckRow m) (fun _ => evalPR (prAckRow (m + 1)) (Fin.cons k Fin.elim0)) = _
        rw [ihk, ih]
    have hvec : (fun _ : Fin 1 => n) = Fin.cons n Fin.elim0 :=
      funext fun i => by rw [Fin.eq_zero i, Fin.cons_zero]
    rw [hvec]
    exact hcons n

/-- Every fixed row `ack m` of the Ackermann function is primitive recursive. -/
theorem primrec_ack_row (m : ℕ) : Primrec (ack m) := by
  have hfin : Primrec (fun x : Fin 1 → ℕ => ack m (x 0)) :=
    exists_prCode_iff_primrec.mp ⟨prAckRow m, fun x => by
      have hx : x = fun _ => x 0 := funext fun i => by rw [Fin.eq_zero i]
      conv_lhs => rw [hx]
      exact evalPR_prAckRow m (x 0)⟩
  exact hfin.comp (Primrec.fin_curry.mpr Primrec₂.left)

/-- **Unary Ackermann-row composition closure** at level `m`: syntax generated solely from `0`,
`succ`, projections, and unary rows `ack 0..ack m` under composition, with no binary generators
and no bounded primitive recursion.

Formally proved scope properties: every term depends on at most one coordinate
(`evalAckRowComp_const_or_unary`), binary addition `(x_0, x_1) ↦ x_0 + x_1` is not expressible
in `AckRowComp m 2` for any `m` (`not_exists_evalAckRowComp_eq_add`), and `AckRowComp 1` collapses
semantically to `AckRowComp 0` (`exists_evalAckRowComp_zero_of_one`).

Informal context (not formalized): classical Grzegorczyk classes `E^m` and their binary-generator
substitution closures are not formalized in this repository (and generator conventions for `E^0`
vary in the literature), so comparisons between `AckRowComp m` and `E^m` are informal only.
Likewise, non-expressibility of other binary functions such as binary `max` and the affine
description of `AckRowComp 2 1` as constants and `n ↦ 2^a * n + b` are not formalized here. -/
inductive AckRowComp (m : ℕ) : ℕ → Type
  /-- Constant `0`. -/
  | zero (k : ℕ) : AckRowComp m k
  /-- Successor `x_0 + 1`. -/
  | succ : AckRowComp m 1
  /-- Projection `x_i`. -/
  | proj {k : ℕ} (i : Fin k) : AckRowComp m k
  /-- Ackermann row `ack j` for `j ≤ m`. -/
  | row (j : ℕ) (hj : j ≤ m) : AckRowComp m 1
  /-- Composition `f(g_0(x), ..., g_{r-1}(x))`. -/
  | comp {r k : ℕ} (f : AckRowComp m r) (gs : Fin r → AckRowComp m k) : AckRowComp m k

/-- Computable evaluator for the unary Ackermann-row composition closure `AckRowComp m k`. -/
@[expose] def evalAckRowComp {m : ℕ} : {k : ℕ} → AckRowComp m k → (Fin k → ℕ) → ℕ
  | _, .zero _, _ => 0
  | _, .succ, x => x 0 + 1
  | _, .proj i, x => x i
  | _, .row j _, x => ack j (x 0)
  | _, .comp f gs, x => evalAckRowComp f (fun i => evalAckRowComp (gs i) x)

/-- Every term `c : AckRowComp m k` evaluates to either a constant or a unary function of a single
coordinate `x i`, because `AckRowComp` has only nullary `zero`, projections, composition, and
unary generators (`succ` and `ack j`), with no binary generators. -/
theorem evalAckRowComp_const_or_unary {m k : ℕ} (c : AckRowComp m k) :
    (∃ C : ℕ, ∀ x : Fin k → ℕ, evalAckRowComp c x = C) ∨
    (∃ (i : Fin k) (h : ℕ → ℕ), ∀ x : Fin k → ℕ, evalAckRowComp c x = h (x i)) := by
  induction c with
  | zero _ => exact Or.inl ⟨0, fun _ => rfl⟩
  | succ => exact Or.inr ⟨0, Nat.succ, fun _ => rfl⟩
  | proj i => exact Or.inr ⟨i, id, fun _ => rfl⟩
  | row j _ => exact Or.inr ⟨0, ack j, fun _ => rfl⟩
  | comp f gs ihf ihgs =>
    rcases ihf with ⟨C, hC⟩ | ⟨i, hf, hfi⟩
    · exact Or.inl ⟨C, fun x => hC _⟩
    · rcases ihgs i with ⟨D, hD⟩ | ⟨j, hg, hgj⟩
      · exact Or.inl ⟨hf D, fun x => by simp only [evalAckRowComp, hfi, hD]⟩
      · exact Or.inr ⟨j, hf ∘ hg, fun x => by
          simp only [evalAckRowComp, hfi, hgj, Function.comp_apply]⟩

/-- Binary addition `(x_0, x_1) ↦ x_0 + x_1` is not expressible in `AckRowComp m 2` for any `m`.
Informal context (not formalized): classical Grzegorczyk classes `E^m` (whose generator conventions
at `m = 0` also vary in the literature) and their binary-generator substitution closures are not
formalized in this repository. -/
theorem not_exists_evalAckRowComp_eq_add (m : ℕ) :
    ¬ ∃ c : AckRowComp m 2, ∀ x : Fin 2 → ℕ, evalAckRowComp c x = x 0 + x 1 := by
  rintro ⟨c, hc⟩
  rcases evalAckRowComp_const_or_unary c with ⟨C, hC⟩ | ⟨i, h, hi⟩
  · have h0 := (hc (fun _ => 0)).symm.trans (hC _)
    have h1 := (hc (fun _ => 1)).symm.trans (hC _)
    omega
  · let x₀ : Fin 2 → ℕ := fun _ => 0
    let x₁ : Fin 2 → ℕ := fun j => if j.val = i.val then 0 else 1
    have h0 := (hc x₀).symm.trans (hi x₀)
    have h1 := (hc x₁).symm.trans (hi x₁)
    have heq : x₁ i = x₀ i := by simp only [x₀, x₁, ↓reduceIte]
    have hval : x₁ 0 + x₁ 1 = 1 := by
      rcases i with ⟨_ | _ | _, hi⟩
      · simp only [x₁, Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero]
      · simp only [x₁, Fin.val_zero, Fin.val_one, ↓reduceIte]
        split_ifs <;> omega
      · omega
    rw [heq] at h1
    simp only [x₀, add_zero] at h0 h1
    omega

/-- `AckRowComp 1` collapses semantically to `AckRowComp 0`: every `c : AckRowComp 1 k` has the
same denotation as some `c₀ : AckRowComp 0 k`, since `ack 1 n = n + 2 = succ (succ n)`. -/
theorem exists_evalAckRowComp_zero_of_one {k : ℕ} (c : AckRowComp 1 k) :
    ∃ c₀ : AckRowComp 0 k, ∀ x : Fin k → ℕ, evalAckRowComp c₀ x = evalAckRowComp c x := by
  induction c with
  | zero k => exact ⟨.zero k, fun _ => rfl⟩
  | succ => exact ⟨.succ, fun _ => rfl⟩
  | proj i => exact ⟨.proj i, fun _ => rfl⟩
  | row j hj =>
    match j, hj with
    | 0, _ => exact ⟨.succ, fun x => (ack_zero (x 0)).symm⟩
    | 1, _ => exact ⟨.comp .succ (fun _ => .succ), fun x => (ack_one (x 0)).symm⟩
  | comp f gs ihf ihgs =>
    obtain ⟨f₀, hf₀⟩ := ihf
    choose gs₀ hgs₀ using ihgs
    exact ⟨.comp f₀ gs₀, fun x => by
      simp only [evalAckRowComp, hf₀, funext (fun i => hgs₀ i x)]⟩

/-- Every term `c : AckRowComp m k` in the unary Ackermann-row composition closure is dominated by
a fixed iterate `(ack m)^[r]` applied to the maximum input coordinate `Finset.univ.sup x`. -/
theorem evalAckRowComp_le_iterate {m k : ℕ} (c : AckRowComp m k) :
    ∃ r : ℕ, ∀ x : Fin k → ℕ, evalAckRowComp c x ≤ (ack m)^[r] (Finset.univ.sup x) := by
  induction c with
  | zero _ => exact ⟨0, fun _ => Nat.zero_le _⟩
  | succ =>
    refine ⟨1, fun x => ?_⟩
    simp only [evalAckRowComp, Function.iterate_one, ← ack_zero]
    exact ack_le_ack (Nat.zero_le m) (Finset.le_sup (Finset.mem_univ (0 : Fin 1)))
  | proj i => exact ⟨0, fun x => Finset.le_sup (Finset.mem_univ i)⟩
  | row j hj =>
    refine ⟨1, fun x => ?_⟩
    simp only [evalAckRowComp, Function.iterate_one]
    exact ack_le_ack hj (Finset.le_sup (Finset.mem_univ (0 : Fin 1)))
  | @comp r k f gs ihf ihgs =>
    obtain ⟨rf, hrf⟩ := ihf
    choose rgs hrgs using ihgs
    let rg := Finset.univ.sup rgs
    refine ⟨rf + rg, fun x => ?_⟩
    have hmax : Finset.univ.sup (fun i => evalAckRowComp (gs i) x) ≤
        (ack m)^[rg] (Finset.univ.sup x) :=
      Finset.sup_le fun i _ => (hrgs i x).trans
        (ack_iterate_le_of_le_steps (Finset.le_sup (Finset.mem_univ i)) _)
    calc evalAckRowComp (.comp f gs) x
        ≤ (ack m)^[rf] (Finset.univ.sup fun i => evalAckRowComp (gs i) x) := hrf _
      _ ≤ (ack m)^[rf] ((ack m)^[rg] (Finset.univ.sup x)) :=
          ((ack_strictMono_right m).iterate rf).monotone hmax
      _ = (ack m)^[rf + rg] (Finset.univ.sup x) :=
          (Function.iterate_add_apply (ack m) rf rg _).symm

/-- **Unary Ackermann-Row Composition Dominance (`m ≥ 1`):** for every `m ≥ 1`, every unary term
`c : AckRowComp m 1` in the unary Ackermann-row composition closure is eventually strictly
dominated by `ack (m + 1)`. The hypothesis `1 ≤ m` is sharp since `AckRowComp 0 1` expresses
`ack 1 n = n + 2` via two `succ` compositions. (Classical Grzegorczyk classes `E^m` are not
formalized here.) -/
theorem evalAckRowComp_eventually_lt_ack_succ {m : ℕ} (hm : 1 ≤ m) (c : AckRowComp m 1) :
    ∃ N : ℕ, ∀ n ≥ N, evalAckRowComp c (fun _ => n) < ack (m + 1) n := by
  obtain ⟨r, hr⟩ := evalAckRowComp_le_iterate c
  refine ⟨2 * r, fun n hn => ?_⟩
  have hmax1 : Finset.univ.sup (fun _ : Fin 1 => n) = n :=
    le_antisymm (Finset.sup_le fun _ _ => le_rfl)
      (Finset.le_sup (f := fun _ : Fin 1 => n) (Finset.mem_univ (0 : Fin 1)))
  have hstep1 : evalAckRowComp c (fun _ => n) ≤ (ack m)^[r] n := by
    simpa only [hmax1] using hr (fun _ => n)
  have hiter1 : ∀ t : ℕ, 1 + 2 * t ≤ (ack m)^[t] 1 := by
    intro t
    induction t with
    | zero => simp only [mul_zero, add_zero, Function.iterate_zero_apply, le_refl]
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      have h1 : (ack m)^[t] 1 + 2 = ack 1 ((ack m)^[t] 1) := (ack_one _).symm
      have h2 : ack 1 ((ack m)^[t] 1) ≤ ack m ((ack m)^[t] 1) :=
        ack_mono_left ((ack m)^[t] 1) hm
      omega
  let t := n + 1 - r
  have hnt : n < (ack m)^[t] 1 := by
    have := hiter1 t
    omega
  calc evalAckRowComp c (fun _ => n)
      ≤ (ack m)^[r] n := hstep1
    _ < (ack m)^[r] ((ack m)^[t] 1) := (ack_strictMono_right m).iterate r hnt
    _ = (ack m)^[n + 1] 1 := by rw [← Function.iterate_add_apply, show r + t = n + 1 by omega]
    _ = ack (m + 1) n := (ack_succ_eq_iterate m n).symm

/-- **Unary Ackermann-Row Composition Level Separation (`m ≥ 1`):** for every `m ≥ 1`,
`ack (m + 1)` is not expressible in the unary Ackermann-row composition closure `AckRowComp m 1`
(classical Grzegorczyk classes `E^m` are not formalized here). -/
theorem not_exists_evalAckRowComp_eq_ack_succ {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ c : AckRowComp m 1, ∀ n : ℕ, evalAckRowComp c (fun _ => n) = ack (m + 1) n := by
  rintro ⟨c, hc⟩
  obtain ⟨N, hN⟩ := evalAckRowComp_eventually_lt_ack_succ hm c
  have hlt := hN N le_rfl
  rw [hc N] at hlt
  exact Nat.lt_irrefl _ hlt

private theorem mul_le_ack2_iterate (r z : ℕ) : r * z ≤ (ack 2)^[r] z := by
  induction r with
  | zero => simp only [zero_mul, Function.iterate_zero_apply, Nat.zero_le]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ack_two, Nat.succ_mul]
    have hz : z ≤ (ack 2)^[r] z := ack_iterate_le_of_le_steps (Nat.zero_le r) z
    omega

/-- **Universal Primitive-Recursive Majorization Theorem:** every primitive recursive code
`c : PRCode k` is strictly dominated everywhere by a fixed row of `ack` evaluated at `∑ i, x i`. -/
theorem evalPR_lt_ack_sumVec {k : ℕ} (c : PRCode k) :
    ∃ m : ℕ, ∀ x : Fin k → ℕ, evalPR c x < ack m (∑ i, x i) := by
  induction c with
  | zero k => exact ⟨0, fun x => ack_pos 0 (∑ i, x i)⟩
  | succ =>
    exact ⟨1, fun x => by simp only [evalPR, Fin.sum_univ_one, ack_one]; omega⟩
  | @proj k i =>
    refine ⟨0, fun x => ?_⟩
    rw [evalPR, ack_zero, Nat.lt_succ_iff]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  | @comp r k f gs ihf ihgs =>
    obtain ⟨mf, hmf⟩ := ihf
    choose mgs hmgs using ihgs
    let M := max (max mf (Finset.univ.sup mgs)) 2
    refine ⟨M + 1 + (r + 2), fun x => ?_⟩
    have hsum : ∑ j : Fin r, evalPR (gs j) x ≤ (ack M)^[r + 1] (∑ i, x i) := by
      have h1 : ∑ j : Fin r, evalPR (gs j) x ≤ r * ack M (∑ i, x i) := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
          Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r))) fun j _ =>
            (hmgs j x).le.trans <|
              ack_mono_left _ ((Finset.le_sup (Finset.mem_univ j)).trans
                (show Finset.univ.sup mgs ≤ M by omega))
      exact h1.trans <| (mul_le_ack2_iterate r _).trans <|
        (ack_iterate_le_of_le_row (le_max_right _ _) r _).trans_eq
          (Function.iterate_succ_apply (ack M) r _).symm
    exact ((hmf _).trans_le (ack_mono_left _ (by omega))).trans_le
      (ack_mono_right M hsum) |>.trans_eq (Function.iterate_succ_apply' (ack M) (r + 1) _).symm
      |>.trans (ack_iterate_lt M (∑ i, x i) (r + 2)) |>.trans_le (ack_add_le (M + 1) _ (r + 2))
  | @prec k g h ihg ihh =>
    obtain ⟨mg, hmg⟩ := ihg
    obtain ⟨mh, hmh⟩ := ihh
    let M := max (max mg mh) 2
    have hprec : ∀ (n : ℕ) (y : Fin k → ℕ),
        evalPR (.prec g h) (Fin.cons n y) < ack (M + 1) ((∑ i, y i) + 2 * n) := by
      intro n y
      induction n with
      | zero =>
        rw [evalPR_prec_zero, mul_zero, add_zero]
        exact (hmg y).trans <| ack_strictMono_left _ (by omega)
      | succ n ih =>
        rw [evalPR_prec_succ]
        have harg : ∑ i, Fin.cons n (Fin.cons (evalPR (.prec g h) (Fin.cons n y)) y) i <
            ack (M + 1) ((∑ i, y i) + 2 * n + 1) := by
          rw [ack_succ_succ]
          refine (?_ : _ < ack 2 (ack (M + 1) ((∑ i, y i) + 2 * n))).trans_le
            (ack_mono_left _ (le_max_right _ _))
          have := lt_ack_right (M + 1) ((∑ i, y i) + 2 * n)
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ack_two]
          omega
        exact ((hmh _).trans_le (ack_mono_left _ (by omega))).trans
          (ack_strictMono_right M harg) |>.trans_eq (ack_succ_succ M _).symm
    refine ⟨M + 3, fun x => ?_⟩
    rw [← Fin.cons_self_tail x]
    have h2T : (∑ i, Fin.tail x i) + 2 * x 0 <
        ack (M + 2) (∑ i, Fin.cons (x 0) (Fin.tail x) i) := by
      refine (?_ : _ < ack 2 _).trans_le (ack_mono_left _ (by omega))
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ack_two]
      omega
    exact ((hprec (x 0) (Fin.tail x)).trans (ack_strictMono_right (M + 1) h2T)).trans_eq
      (ack_succ_succ (M + 1) _).symm |>.trans_le (ack_succ_right_le_ack_succ_left _ _)

/-! ### 3. Gödel's `β`-function, syntactic Gödel numbering, and universal impossibility -/

/-- K. Gödel's (1931) `β`-function `Nat.beta` is primitive recursive. -/
theorem primrec₂_nat_beta : Primrec₂ Nat.beta :=
  Primrec.nat_mod.comp
    (Primrec.fst.comp (Primrec.unpair.comp .fst))
    (Primrec.succ.comp <| Primrec.nat_mul.comp
      (Primrec.succ.comp .snd) (Primrec.snd.comp (Primrec.unpair.comp .fst)))

/-- Every finite prefix `(f 0, …, f (n - 1))` of a sequence `f : ℕ → ℕ` is coded by a single
natural number via `Nat.beta` and `Nat.unbeta`. -/
theorem exists_nat_beta_eq_prefix (n : ℕ) (f : ℕ → ℕ) :
    ∃ c : ℕ, ∀ i < n, Nat.beta c i = f i := by
  refine ⟨Nat.unbeta ((List.range n).map f), fun i hi => ?_⟩
  have hlen : ((List.range n).map f).length = n := by
    simp only [List.length_map, List.length_range]
  simpa only [Fin.getElem_fin, List.getElem_map, List.getElem_range] using
    Nat.beta_unbeta_coe ((List.range n).map f) ⟨i, hlen.symm ▸ hi⟩

/-- Computable Gödel number `encodePRCode c : ℕ` of a syntactic code `c : PRCode k`, using
`Nat.pair` and `Encodable.encodeList`. -/
@[expose] def encodePRCode : {k : ℕ} → PRCode k → ℕ
  | k, .zero _ => 5 * k
  | _, .succ => 1
  | k, .proj i => 5 * Nat.pair k i.val + 2
  | _, .comp (m := m) f gs =>
    5 * Nat.pair (encodePRCode f)
      (Encodable.encodeList (List.ofFn fun j : Fin m => encodePRCode (gs j))) + 3
  | _, .prec g h =>
    5 * Nat.pair (encodePRCode g) (encodePRCode h) + 4

/-- Computable partial decoder `decodePRCode k n : Option (PRCode k)` inverting `encodePRCode`. -/
@[expose] def decodePRCode (k n : ℕ) : Option (PRCode k) :=
  match n % 5 with
  | 0 => if n / 5 = k then some (.zero k) else none
  | 1 => match k, n / 5 with | 1, 0 => some .succ | _, _ => none
  | 2 =>
    let p := (n / 5).unpair
    if p.fst = k then
      if hi : p.snd < k then some (.proj ⟨p.snd, hi⟩) else none
    else none
  | 3 =>
    if hpay : n / 5 < n then
      let p := (n / 5).unpair
      have : p.fst < n := (Nat.unpair_left_le _).trans_lt hpay
      match Encodable.decodeList (α := ℕ) p.snd with
      | none => none
      | some encGs =>
        match decodePRCode encGs.length p.fst,
            encGs.mapM (fun e => if _ : e < n then decodePRCode k e else none) with
        | some f, some gsList =>
          if hl : gsList.length = encGs.length then
            some (.comp f (fun j => gsList[j.val]'(hl.symm ▸ j.isLt)))
          else none
        | _, _ => none
    else none
  | 4 =>
    if hpay : n / 5 < n then
      match k with
      | 0 => none
      | k' + 1 =>
        let p := (n / 5).unpair
        have : p.fst < n := (Nat.unpair_left_le _).trans_lt hpay
        have : p.snd < n := (Nat.unpair_right_le _).trans_lt hpay
        match decodePRCode k' p.fst, decodePRCode (k' + 2) p.snd with
        | some g, some h => some (.prec g h)
        | _, _ => none
    else none
  | _ => none
termination_by n

private theorem lt_encodeList_of_mem : ∀ {xs : List ℕ} {x : ℕ}, x ∈ xs → x < Encodable.encodeList xs
  | [], _, h => (List.not_mem_nil h).elim
  | a :: as, x, h => by
    change x < Nat.pair a (Encodable.encodeList as) + 1
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Nat.lt_succ_of_le (Nat.left_le_pair x _)
    · exact Nat.lt_succ_of_le ((lt_encodeList_of_mem hmem).le.trans (Nat.right_le_pair a _))

private theorem mapM_ofFn_eq_some {α β : Type} {m : ℕ} (f : α → Option β) (g : Fin m → α)
    (h : Fin m → β) (hfg : ∀ j : Fin m, f (g j) = some (h j)) :
    (List.ofFn g).mapM f = some (List.ofFn h) := by
  induction m with
  | zero => simp only [List.ofFn_zero, List.mapM_nil, pure]
  | succ m ih =>
    rw [List.ofFn_succ, List.mapM_cons, hfg 0]
    simp only [List.ofFn_succ]
    rw [ih (fun j => g j.succ) (fun j => h j.succ) (fun j => hfg j.succ)]
    rfl

/-- **Exact Roundtrip Law for `encodePRCode` and `decodePRCode`:** `decodePRCode k` is a left
inverse of `encodePRCode`. -/
theorem decodePRCode_encodePRCode {k : ℕ} (c : PRCode k) :
    decodePRCode k (encodePRCode c) = some c := by
  induction c with
  | zero k =>
    rw [encodePRCode, decodePRCode.eq_def]
    have hmod : (5 * k) % 5 = 0 := Nat.mul_mod_right 5 k
    have hdiv : (5 * k) / 5 = k := Nat.mul_div_right k (by omega)
    simp only [hmod, hdiv, ↓reduceIte]
  | succ =>
    rw [encodePRCode, decodePRCode.eq_def]
    rfl
  | @proj k i =>
    rw [encodePRCode, decodePRCode.eq_def]
    set p := Nat.pair k i.val
    have hmod : (5 * p + 2) % 5 = 2 := by omega
    have hdiv : (5 * p + 2) / 5 = p := by omega
    simp only [hmod, hdiv, p, Nat.unpair_pair, ↓reduceIte, i.isLt, ↓reduceDIte]
  | @comp m k f gs ihf ihgs =>
    rw [encodePRCode, decodePRCode.eq_def]
    set ls := List.ofFn fun j : Fin m => encodePRCode (gs j)
    set egs := Encodable.encodeList ls
    set p := Nat.pair (encodePRCode f) egs
    have hmod : (5 * p + 3) % 5 = 3 := by omega
    have hdiv : (5 * p + 3) / 5 = p := by omega
    have hpay : p < 5 * p + 3 := by omega
    have hmap : ls.mapM (fun e => if _ : e < 5 * p + 3 then decodePRCode k e else none) =
        some (List.ofFn gs) := by
      refine mapM_ofFn_eq_some _ (fun j => encodePRCode (gs j)) gs fun j => ?_
      have hj : encodePRCode (gs j) < 5 * p + 3 :=
        (lt_encodeList_of_mem (List.mem_ofFn.mpr ⟨j, rfl⟩)).trans
          ((Nat.right_le_pair (encodePRCode f) egs).trans_lt hpay)
      simp only [hj, ↓reduceDIte, ihgs j]
    have hp : p.unpair = (encodePRCode f, egs) := Nat.unpair_pair _ _
    have hdec : Encodable.decodeList egs = some ls := Encodable.decodeList_encodeList_eq_self ls
    simp only [hmod, hdiv, hpay, ↓reduceDIte, hp, hdec, hmap]
    have hrec : ∀ {n : ℕ} (hn : n = m), decodePRCode n (encodePRCode f) = some (hn ▸ f) := by
      rintro _ rfl
      exact ihf
    rw [hrec List.length_ofFn]
    dsimp only
    have hfin : ∀ {n : ℕ} (hn : n = m),
        (if h : (List.ofFn gs).length = n then
          some (PRCode.comp (hn ▸ f) fun j => (List.ofFn gs)[j.val]'(h.symm ▸ j.isLt))
        else none) = some (.comp f gs) := by
      rintro _ rfl
      simp only [List.length_ofFn, ↓reduceDIte]
      congr 2
      funext j
      simp only [List.getElem_ofFn]
    exact hfin List.length_ofFn
  | @prec k g h ihg ihh =>
    rw [encodePRCode, decodePRCode.eq_def]
    set p := Nat.pair (encodePRCode g) (encodePRCode h)
    have hmod : (5 * p + 4) % 5 = 4 := by omega
    have hdiv : (5 * p + 4) / 5 = p := by omega
    have hpay : p < 5 * p + 4 := by omega
    simp only [hmod, hdiv, hpay, ↓reduceDIte, p, Nat.unpair_pair, ihg, ihh]

/-- Computable `Encodable` instance for `PRCode k` given by `encodePRCode` and `decodePRCode`. -/
instance instEncodablePRCode (k : ℕ) : Encodable (PRCode k) where
  encode := encodePRCode
  decode := decodePRCode k
  encodek := decodePRCode_encodePRCode

/-- **Computable Injective Gödel Numbering `PRCode k ↪ ℕ`.** -/
@[expose] def encodePRCodeEmb (k : ℕ) : PRCode k ↪ ℕ where
  toFun := encodePRCode
  inj' c₁ c₂ h := by
    have h1 := decodePRCode_encodePRCode c₁
    have h2 := decodePRCode_encodePRCode c₂
    rw [h] at h1
    exact Option.some.inj (h1.symm.trans h2)

/-- General-arity evaluator for Gödel-numbered `PRCode k` terms on argument lists: returns
`some (evalPR c (fun i => xs.getD i.val 0))` when `decodePRCode k e = some c`, and `none` when `e`
is not a valid `PRCode k` Gödel number (proved computable in `computable_universalEvalPRList`). -/
@[expose] def universalEvalPRList (k e : ℕ) (xs : List ℕ) : Option ℕ :=
  (decodePRCode k e).map fun c => evalPR c (fun i => xs.getD i.val 0)

/-- **Total Universal Evaluator for Unary Primitive Recursive Codes** (proved `Computable₂` in
`computable₂_universalEvalPR` and `¬ Primrec₂` in `not_primrec₂_universalEvalPR`). -/
@[expose] def universalEvalPR (e n : ℕ) : ℕ :=
  match decodePRCode 1 e with
  | some c => evalPR c (fun _ => n)
  | none => 0

private theorem nat_casesOn_encode_option (o : Option ℕ) :
    Nat.casesOn (Encodable.encode o) none some = o := by
  cases o <;> rfl

private theorem partrec_ite {α σ : Type*} [Primcodable α] [Primcodable σ]
    {p : α → Prop} [DecidablePred p] {f g : α →. σ}
    (hp : PrimrecPred p) (hf : Partrec f) (hg : Partrec g) :
    Partrec fun a => if p a then f a else g a := by
  obtain ⟨cf, hcf⟩ := Nat.Partrec.Code.exists_code.mp hf
  obtain ⟨cg, hcg⟩ := Nat.Partrec.Code.exists_code.mp hg
  refine Partrec.map_encode_iff.mp <| (Nat.Partrec.Code.eval_part.comp
    (Primrec.ite hp (.const cf) (.const cg)).to_comp Computable.encode).of_eq fun a => ?_
  by_cases h : p a <;>
    simp only [h, ↓reduceIte, hcf, hcg, Encodable.encodek, Part.coe_some, Part.bind_some]

private def prCall (self : Nat.Partrec.Code) (k e : ℕ) (xs : List ℕ) : Part (Option ℕ) :=
  (self.eval (Encodable.encode (k, e, xs))).map fun r => Nat.casesOn r none some

private theorem partrec_prCall {α : Type*} [Primcodable α]
    {c : α → Nat.Partrec.Code} {k e : α → ℕ} {xs : α → List ℕ}
    (hc : Computable c) (hk : Computable k) (he : Computable e) (hxs : Computable xs) :
    Partrec fun a => prCall (c a) (k a) (e a) (xs a) :=
  (Nat.Partrec.Code.eval_part.comp hc (Computable.encode.comp (hk.pair (he.pair hxs)))).map
    ((Primrec.nat_casesOn Primrec.id (.const none)
      (Primrec.option_some.comp Primrec.snd).to₂).to_comp.comp Computable.snd).to₂

private def prEvalBase (k e : ℕ) (xs : List ℕ) : Option ℕ :=
  let q := e / 5
  let p := q.unpair
  if e % 5 = 0 then if q = k then some 0 else none
  else if e % 5 = 1 then if k = 1 ∧ q = 0 then some (xs.getD 0 0 + 1) else none
  else if p.1 = k ∧ p.2 < k then some (xs.getD p.2 0) else none

private theorem primrec_prEvalBase :
    Primrec fun a : ℕ × ℕ × List ℕ => prEvalBase a.1 a.2.1 a.2.2 := by
  let he : Primrec fun a : ℕ × ℕ × List ℕ => a.2.1 := Primrec.fst.comp Primrec.snd
  let hxs : Primrec fun a : ℕ × ℕ × List ℕ => a.2.2 := Primrec.snd.comp Primrec.snd
  let hq := Primrec.nat_div.comp he (.const 5)
  let hp := Primrec.unpair.comp hq
  exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp he (.const 5)) (.const 0))
    (Primrec.ite (Primrec.eq.comp hq .fst) (.const (some 0)) (.const none))
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp he (.const 5)) (.const 1))
      (Primrec.ite ((Primrec.eq.comp .fst (.const 1)).and (Primrec.eq.comp hq (.const 0)))
        (Primrec.option_some.comp (Primrec.succ.comp ((Primrec.list_getD 0).comp hxs (.const 0))))
        (.const none))
      (Primrec.ite ((Primrec.eq.comp (Primrec.fst.comp hp) .fst).and
        (Primrec.nat_lt.comp (Primrec.snd.comp hp) .fst))
        (Primrec.option_some.comp ((Primrec.list_getD 0).comp hxs (Primrec.snd.comp hp)))
        (.const none)))

private def prEvalListPrefix (self : Nat.Partrec.Code) (k e : ℕ) (xs gs : List ℕ) (n : ℕ) :
    Part (Option (List ℕ)) :=
  n.rec (Part.some (some [])) fun i ih =>
    ih.bind fun acc =>
      Option.casesOn acc (Part.some none) fun ys =>
        Option.casesOn gs[i]? (Part.some none) fun g =>
          if g < e then (prCall self k g xs).map fun r => r.map (ys ++ [·])
          else Part.some none

private def prEvalPrecLoop (self : Nat.Partrec.Code) (k' p₁ p₂ : ℕ) (tl : List ℕ) (n : ℕ) :
    Part (Option ℕ) :=
  n.rec (prCall self k' p₁ tl) fun y ih =>
    ih.bind fun ov =>
      Option.casesOn ov (Part.some none) fun v => prCall self (k' + 2) p₂ (y :: v :: tl)

private def prEvalPrec (self : Nat.Partrec.Code) (k' p₁ p₂ : ℕ) (xs : List ℕ) : Part (Option ℕ) :=
  (prCall self (k' + 2) p₂ []).bind fun oh =>
    Option.casesOn oh (Part.some none) fun _ => prEvalPrecLoop self k' p₁ p₂ xs.tail (xs.getD 0 0)

private def prEvalStep (self : Nat.Partrec.Code) (a : ℕ × ℕ × List ℕ) : Part (Option ℕ) :=
  let k := a.1
  let e := a.2.1
  let xs := a.2.2
  let q := e / 5
  let p := q.unpair
  if e % 5 < 3 then Part.some (prEvalBase k e xs)
  else if e % 5 = 3 then
    if q < e then
      Option.casesOn (Encodable.decode (α := List ℕ) p.2) (Part.some none) fun encGs =>
        (prEvalListPrefix self k e xs encGs encGs.length).bind fun oy =>
          Option.casesOn oy (Part.some none) fun ys => prCall self encGs.length p.1 ys
    else Part.some none
  else if e % 5 = 4 then
    if q < e then k.casesOn (Part.some none) fun k' => prEvalPrec self k' p.1 p.2 xs
    else Part.some none
  else Part.some none

section UniversalComputable

open Computable

private abbrev ListEnv := ((Nat.Partrec.Code × ℕ) × (ℕ × List ℕ)) × List ℕ
private abbrev ListRecEnv := ListEnv × ℕ × Option (List ℕ)
private abbrev ListStepEnv := ListRecEnv × List ℕ

private theorem partrec_prEvalList :
    Partrec fun a : ListEnv => prEvalListPrefix a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2 a.2.length := by
  let hb : Primrec fun p : ListStepEnv × ℕ => p.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  let hstep := Partrec.optionCasesOn_right (snd.comp (snd : Computable fun p : ListRecEnv => p.2))
    (const none) (Partrec.optionCasesOn_right
      (list_getElem?.comp (snd.comp (fst.comp (fst : Computable fun p : ListStepEnv => p.1)))
        (fst.comp (snd.comp (fst : Computable fun p : ListStepEnv => p.1)))) (const none)
      (partrec_ite (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp
        (Primrec.fst.comp hb)))) ((partrec_prCall (fst.comp (fst.comp (fst.comp hb.to_comp)))
        (snd.comp (fst.comp (fst.comp hb.to_comp))) snd
        (snd.comp (snd.comp (fst.comp hb.to_comp)))).map
        (option_map snd (list_concat.comp (snd.comp (fst.comp (fst.comp fst))) snd).to₂).to₂)
        (Partrec.some.comp (const none))).to₂).to₂
  exact (Partrec.nat_rec (list_length.comp snd) (Partrec.some.comp (const (some [])))
    hstep.to₂).of_eq fun _ => rfl

private abbrev PrecEnv := (Nat.Partrec.Code × ℕ) × (ℕ × ℕ) × List ℕ
private abbrev PrecLoopEnv := PrecEnv × ℕ × Option ℕ

private theorem partrec_prEvalPrecLoop :
    Partrec fun a : PrecEnv =>
      prEvalPrecLoop a.1.1 a.1.2 a.2.1.1 a.2.1.2 a.2.2.tail (a.2.2.getD 0 0) := by
  let htl : Computable fun a : PrecEnv => a.2.2.tail :=
    Primrec.list_tail.to_comp.comp (snd.comp snd)
  let hp : Computable fun p : PrecLoopEnv × ℕ => p.1.1 := fst.comp fst
  let hstep := Partrec.optionCasesOn_right (snd.comp (snd : Computable fun p : PrecLoopEnv => p.2))
    (const none) (partrec_prCall (fst.comp (fst.comp hp))
      (Primrec.nat_add.to_comp.comp (snd.comp (fst.comp hp)) (const 2))
      (snd.comp (fst.comp (snd.comp hp)))
      (list_cons.comp (fst.comp (snd.comp fst)) (list_cons.comp snd (htl.comp hp)))).to₂
  exact (Partrec.nat_rec ((Primrec.list_getD 0).to_comp.comp (snd.comp snd) (const 0))
    (partrec_prCall (fst.comp fst) (snd.comp fst) (fst.comp (fst.comp snd)) htl)
    hstep.to₂).of_eq fun _ => rfl

private theorem partrec_prEvalPrec :
    Partrec fun a : PrecEnv => prEvalPrec a.1.1 a.1.2 a.2.1.1 a.2.1.2 a.2.2 := by
  unfold prEvalPrec
  refine (partrec_prCall (fst.comp fst)
    (Primrec.nat_add.to_comp.comp (snd.comp fst) (const 2))
    (snd.comp (fst.comp snd)) (const [])).bind ?_
  exact (Partrec.optionCasesOn_right (snd : Computable fun p : PrecEnv × Option ℕ => p.2)
    (const none) (partrec_prEvalPrecLoop.comp (fst.comp fst)).to₂).to₂

private abbrev StepEnv := Nat.Partrec.Code × ℕ × ℕ × List ℕ

private theorem partrec₂_prEvalStep : Partrec₂ prEvalStep := by
  let he : Primrec fun p : StepEnv => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  let hq := Primrec.nat_div.comp he (Primrec.const 5)
  let hr := Primrec.nat_mod.comp he (Primrec.const 5)
  let hp := Primrec.unpair.comp hq
  let hp3 : Computable fun s : ((StepEnv × List ℕ) × Option (List ℕ)) × List ℕ => s.1.1.1 :=
    fst.comp (fst.comp fst)
  exact (partrec_ite (Primrec.nat_lt.comp hr (Primrec.const 3))
    (Partrec.some.comp (primrec_prEvalBase.to_comp.comp snd)) <|
    partrec_ite (Primrec.eq.comp hr (Primrec.const 3)) (partrec_ite (Primrec.nat_lt.comp hq he)
      (Partrec.optionCasesOn_right (Computable.decode.comp (snd.comp hp.to_comp)) (const none)
        ((partrec_prEvalList.comp ((((fst.comp fst).pair (fst.comp (snd.comp fst))).pair
          ((he.to_comp.comp fst).pair (snd.comp (snd.comp (snd.comp fst))))).pair snd)).bind
          (Partrec.optionCasesOn_right snd (const none) (partrec_prCall (fst.comp hp3)
            (list_length.comp (snd.comp (fst.comp fst))) (fst.comp (hp.to_comp.comp hp3))
            snd).to₂).to₂).to₂) (Partrec.some.comp (const none))) <|
    partrec_ite (Primrec.eq.comp hr (Primrec.const 4)) (partrec_ite (Primrec.nat_lt.comp hq he)
      (Partrec.nat_casesOn_right (fst.comp snd) (const none) (partrec_prEvalPrec.comp
        (((fst.comp fst).pair snd).pair
          ((hp.to_comp.comp fst).pair (snd.comp (snd.comp (snd.comp fst)))))).to₂)
      (Partrec.some.comp (const none))) (Partrec.some.comp (const none))).of_eq fun _ => rfl

end UniversalComputable

private theorem prEvalListPrefix_spec (self : Nat.Partrec.Code) (k e : ℕ) (xs gs : List ℕ)
    (ih : ∀ e' < e, ∀ k' xs', prCall self k' e' xs' = Part.some (universalEvalPRList k' e' xs')) :
    ∀ n ≤ gs.length, prEvalListPrefix self k e xs gs n =
      Part.some (((gs.take n).mapM fun g => if _ : g < e then decodePRCode k g else none).map
        fun cs => cs.map fun c => evalPR c (fun i => xs.getD i.val 0))
  | 0, _ => rfl
  | n + 1, hn => by
    have hlt' : n < gs.length := Nat.lt_of_succ_le hn
    change (prEvalListPrefix self k e xs gs n).bind _ = _
    rw [List.take_succ_eq_append_getElem hlt', List.mapM_append, List.mapM_cons, List.mapM_nil,
      prEvalListPrefix_spec self k e xs gs ih n hlt'.le, Part.bind_some, getElem?_pos gs n hlt']
    cases (gs.take n).mapM (fun g => if _ : g < e then decodePRCode k g else none) with
    | none => rfl
    | some cs =>
      by_cases hlt : gs[n] < e
      · simp only [hlt, ↓reduceIte, ↓reduceDIte, ih _ hlt, universalEvalPRList, Part.map_some]
        cases decodePRCode k gs[n] with
        | none => rfl
        | some c =>
          simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            List.map_append, List.map_singleton]
      · simp only [hlt, ↓reduceIte, ↓reduceDIte]
        rfl

private theorem prEvalComp_spec (self : Nat.Partrec.Code) (k e : ℕ) (xs encGs : List ℕ)
    (hm : e % 5 = 3) (hpay : e / 5 < e)
    (hdec : Encodable.decodeList (α := ℕ) (e / 5).unpair.2 = some encGs)
    (ih : ∀ e' < e, ∀ k' xs', prCall self k' e' xs' = Part.some (universalEvalPRList k' e' xs')) :
    ((prEvalListPrefix self k e xs encGs encGs.length).bind fun oy =>
      Option.casesOn oy (Part.some none) fun ys => prCall self encGs.length (e / 5).unpair.1 ys) =
    Part.some (universalEvalPRList k e xs) := by
  rw [prEvalListPrefix_spec self k e xs encGs ih encGs.length le_rfl, List.take_length,
    Part.bind_some, universalEvalPRList, decodePRCode.eq_def]
  simp only [hm, hpay, ↓reduceDIte, hdec]
  rcases hmap : encGs.mapM (fun g => if _ : g < e then decodePRCode k g else none) with - | gsList
  · cases decodePRCode encGs.length (e / 5).unpair.1 <;> rfl
  · have hlen := (List.mapM_eq_some_iff_forall₂.mp hmap).length_eq.symm
    simp only [Option.map_some, ih _ ((Nat.unpair_left_le _).trans_lt hpay), universalEvalPRList]
    rcases decodePRCode encGs.length (e / 5).unpair.1 with - | f
    · rfl
    · simp only [Option.map_some, hlen, ↓reduceDIte, evalPR]
      exact congrArg (Part.some ∘ some ∘ evalPR f) <| funext fun j => by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by omega : j.val < gsList.length), Option.map_some,
          Option.getD_some]

private theorem prEvalPrecLoop_spec (self : Nat.Partrec.Code) (k' p₁ p₂ : ℕ) (tl : List ℕ)
    (h : PRCode (k' + 2)) (hh : decodePRCode (k' + 2) p₂ = some h)
    (h1 : prCall self k' p₁ tl = Part.some (universalEvalPRList k' p₁ tl))
    (h2 : ∀ ys, prCall self (k' + 2) p₂ ys = Part.some (universalEvalPRList (k' + 2) p₂ ys)) :
    ∀ n : ℕ, prEvalPrecLoop self k' p₁ p₂ tl n =
      Part.some ((decodePRCode k' p₁).map fun g =>
        n.rec (evalPR g (fun i => tl.getD i.val 0)) fun y v =>
          evalPR h (Fin.cons y (Fin.cons v (fun i => tl.getD i.val 0))))
  | 0 => h1
  | y + 1 => by
    change (prEvalPrecLoop self k' p₁ p₂ tl y).bind _ = _
    rw [prEvalPrecLoop_spec self k' p₁ p₂ tl h hh h1 h2 y, Part.bind_some]
    cases decodePRCode k' p₁ with
    | none => rfl
    | some g =>
      simp only [Option.map_some, h2, universalEvalPRList, hh]
      congr 3
      funext i
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i

private theorem prEvalPrec_spec (self : Nat.Partrec.Code) (k' p₁ p₂ : ℕ) (xs : List ℕ)
    (h1 : prCall self k' p₁ xs.tail = Part.some (universalEvalPRList k' p₁ xs.tail))
    (h2 : ∀ ys, prCall self (k' + 2) p₂ ys = Part.some (universalEvalPRList (k' + 2) p₂ ys)) :
    prEvalPrec self k' p₁ p₂ xs =
      Part.some ((match decodePRCode k' p₁, decodePRCode (k' + 2) p₂ with
        | some g, some h => some (PRCode.prec g h)
        | _, _ => none).map fun c => evalPR c (fun i => xs.getD i.val 0)) := by
  have htail : Fin.tail (fun i : Fin (k' + 1) => xs.getD i.val 0) = fun i => xs.tail.getD i.val 0 :=
    funext fun i => by cases xs <;> rfl
  rw [prEvalPrec, h2 [], universalEvalPRList, Part.bind_some]
  cases hh : decodePRCode (k' + 2) p₂ with
  | none => cases decodePRCode k' p₁ <;> rfl
  | some h =>
    simp only [Option.map_some, prEvalPrecLoop_spec self k' p₁ p₂ xs.tail h hh h1 h2 (xs.getD 0 0)]
    cases decodePRCode k' p₁ with
    | none => rfl
    | some g => simp only [Option.map_some, evalPR, htail, Fin.val_zero]

private theorem prEvalBase_spec (k e : ℕ) (xs : List ℕ) (hlt : e % 5 < 3) :
    Part.some (prEvalBase k e xs) = Part.some (universalEvalPRList k e xs) := by
  rw [universalEvalPRList, decodePRCode.eq_def, prEvalBase]
  rcases (show e % 5 = 0 ∨ e % 5 = 1 ∨ e % 5 = 2 by omega) with hm | hm | hm
  · simp only [hm, ↓reduceIte]
    split_ifs <;> rfl
  · simp only [hm, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    cases k with
    | zero => rfl
    | succ k' => cases k' <;> cases (e / 5) <;> rfl
  · simp only [hm, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    by_cases h1 : (e / 5).unpair.1 = k <;> by_cases h2 : (e / 5).unpair.2 < k <;>
      simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, ↓reduceDIte, evalPR,
        Option.map_some, Option.map_none]

private theorem prEvalStep_eq_universalEvalPRList (c : Nat.Partrec.Code)
    (hfix : ∀ k e xs, prCall c k e xs = prEvalStep c (k, e, xs)) (e k : ℕ) (xs : List ℕ) :
    prCall c k e xs = Part.some (universalEvalPRList k e xs) := by
  induction e using Nat.strong_induction_on generalizing k xs with
  | ind e ih =>
    rw [hfix, prEvalStep]
    by_cases h3 : e % 5 < 3
    · simpa only [h3, ↓reduceIte] using prEvalBase_spec k e xs h3
    · simp only [h3, ↓reduceIte]
      have hlt5 : e % 5 < 5 := Nat.mod_lt e (by omega)
      rcases (show e % 5 = 3 ∨ e % 5 = 4 by omega) with hm | hm
      · by_cases hpay : e / 5 < e
        · simp only [hm, hpay, ↓reduceIte]
          cases hdec : Encodable.decode (α := List ℕ) (e / 5).unpair.2 with
          | none =>
            rw [universalEvalPRList, decodePRCode.eq_def]
            simp only [hm, hpay, ↓reduceDIte, show Encodable.decodeList (α := ℕ) _ = none from hdec,
              Option.map_none]
          | some encGs => exact prEvalComp_spec c k e xs encGs hm hpay hdec ih
        · rw [universalEvalPRList, decodePRCode.eq_def]
          simp only [hm, hpay, ↓reduceIte, ↓reduceDIte, Option.map_none]
      · rw [universalEvalPRList, decodePRCode.eq_def]
        by_cases hpay : e / 5 < e
        · simp only [hm, hpay, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, ↓reduceDIte]
          cases k with
          | zero => rfl
          | succ k' =>
            exact prEvalPrec_spec c k' (e / 5).unpair.1 (e / 5).unpair.2 xs
              (ih _ ((Nat.unpair_left_le _).trans_lt hpay) k' xs.tail)
              (fun ys => ih _ ((Nat.unpair_right_le _).trans_lt hpay) (k' + 2) ys)
        · simp only [hm, hpay, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, ↓reduceDIte, Option.map_none]

/-- The general-arity Gödel-numbered `PRCode` evaluator `universalEvalPRList` is computable. -/
theorem computable_universalEvalPRList :
    Computable₂ fun (k : ℕ) (exs : ℕ × List ℕ) => universalEvalPRList k exs.1 exs.2 := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.fixed_point₂ <|
    ((Computable.decode (α := ℕ × ℕ × List ℕ) |>.comp Computable.snd).ofOption.bind
      ((partrec₂_prEvalStep.comp (Computable.fst.comp Computable.fst) Computable.snd).map
        (Computable.encode.comp Computable.snd).to₂).to₂).to₂
  have hfix : ∀ k e xs, prCall c k e xs = prEvalStep c (k, e, xs) := fun k e xs => by
    simp only [prCall, hc, Encodable.encodek, Part.coe_some, Part.bind_some, Part.map_map,
      Function.comp_def, nat_casesOn_encode_option]
    exact Part.ext fun x => by simp only [Part.mem_map_iff, exists_eq_right]
  exact (partrec_prCall (.const c) Computable.fst (Computable.fst.comp Computable.snd)
    (Computable.snd.comp Computable.snd)).of_eq_tot fun ⟨k, e, xs⟩ => by
    rw [prEvalStep_eq_universalEvalPRList c hfix e k xs]
    exact Part.mem_some _

/-- **Formal Computability of `universalEvalPR`:** the total unary universal evaluator
`universalEvalPR` for `PRCode 1` is `Computable₂`. -/
theorem computable₂_universalEvalPR : Computable₂ universalEvalPR := by
  refine ((Primrec.option_getD.to_comp.comp
    (computable_universalEvalPRList.comp (Computable.const 1)
      (Computable.fst.pair (Computable.list_cons.comp Computable.snd (.const []))))
    (.const 0))).of_eq fun ⟨e, n⟩ => ?_
  simp only [universalEvalPRList, universalEvalPR]
  cases decodePRCode 1 e with
  | none => rfl
  | some c =>
    simp only [Option.map_some, Option.getD_some]
    congr 1
    funext i
    rw [Fin.eq_zero i]
    rfl

/-- `universalEvalPR` evaluates every unary primitive recursive code `c : PRCode 1` at its Gödel
number `encodePRCode c`. -/
theorem universalEvalPR_encodePRCode (c : PRCode 1) (n : ℕ) :
    universalEvalPR (encodePRCode c) n = evalPR c (fun _ => n) := by
  simp only [universalEvalPR, decodePRCode_encodePRCode]

/-- **Kleene-Cantor Universal Impossibility Theorem:** no binary primitive recursive function
`U : ℕ → ℕ → ℕ` can enumerate all unary primitive recursive functions represented by `PRCode 1`. -/
theorem no_primrec_universal_eval (U : ℕ → ℕ → ℕ)
    (hU : ∀ c : PRCode 1, ∃ e : ℕ, ∀ n : ℕ, U e n = evalPR c (fun _ => n)) :
    ¬ Primrec₂ U := by
  intro hPR
  have hdiag : Primrec (fun x : Fin 1 → ℕ => U (x 0) (x 0) + 1) :=
    Primrec.succ.comp <| hPR.comp
      (Primrec.fin_app.comp .id (.const 0)) (Primrec.fin_app.comp .id (.const 0))
  obtain ⟨cd, hcd⟩ := exists_prCode_iff_primrec.mpr hdiag
  obtain ⟨e, he⟩ := hU cd
  have h1 := he e
  have h2 := hcd (fun _ : Fin 1 => e)
  omega

/-- The total universal evaluator `universalEvalPR` (proved `Computable₂` in
`computable₂_universalEvalPR`) is not primitive recursive. -/
theorem not_primrec₂_universalEvalPR : ¬ Primrec₂ universalEvalPR :=
  no_primrec_universal_eval universalEvalPR fun c =>
    ⟨encodePRCode c, universalEvalPR_encodePRCode c⟩

end Cslib.Computability.PrimRecAckermannAndGodelBeta
