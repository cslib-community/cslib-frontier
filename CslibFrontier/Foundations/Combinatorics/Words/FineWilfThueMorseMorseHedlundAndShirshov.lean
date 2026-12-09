/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Fine–Wilf Periodicity, Thue–Morse–Prouhet, Morse–Hedlund & Fibonacci Words, and Shirshov's Theorem

Strictly zero-`Real`, zero-`Complex`, and completely computable (`0 noncomputable`) combinatorics
on finite and infinite words (complementing the lexicographic prefix-interval utilities in
`CslibFrontier/Foundations/Data/List/Lex.lean`):

1. **N. J. Fine and H. S. Wilf's (1965) periodicity theorem and unit-exact sharpness:** every
   finite word `w` with periods `p, q ≥ 1` and length `p + q - Nat.gcd p q ≤ w.length` also has
   period `Nat.gcd p q`; conversely, a binary counterexample of length `p + q - Nat.gcd p q - 1`
   exists iff `¬ (p ∣ q) ∧ ¬ (q ∣ p)`, constructed in closed form as `fineWilfExtremalWord p q`.
2. **E. Prouhet (1851), A. Thue (1906/1912), and M. Morse (1921):** computable `thueMorse`, binary
   recurrence, Prouhet–Tarry–Escott equal power sums for all `k < m` together with the exact
   nonzero signed difference `(-1) ^ m * m! * 2 ^ (m * (m - 1) / 2)` at `k = m`, overlap-freeness
   and cube-freeness of `thueMorse`, binary unavoidable-square threshold `4` (vs.
   `[false, true, false]` of length `3`), and Thue's infinite ternary square-free word
   `thueTernary : ℕ → Fin 3`.
3. **M. Morse and G. A. Hedlund's (1940) factor-complexity dichotomy and the Fibonacci Sturmian
   word:** eventual periodicity `iff` bounded length-`n` factor count `≤ n` for some `n`,
   computable `fibWord : ℕ → Bool` and factor set `fibFactors n` of exact cardinality `n + 1` for
   every `n : ℕ` (hence aperiodic of minimum possible complexity), strict `1`-balance, reversal
   closure, unique right-special factor, and X. Droubay and G. Pirillo's (1999) exact palindrome
   count `1` (even `n`) and `2` (odd `n`).
4. **A. I. Shirshov's (1957) word-unavoidability theorem:** computable `ℓ`-divided predicate
   `IsShirshovDivided` and explicit primitive-recursive bound `shirshovThreshold k p ℓ` forcing
   every word over `Fin k` of length `≥ shirshovThreshold k p ℓ` to contain either a nonempty
   `p`-th power or an `ℓ`-divided contiguous factor, paired with sharpness at `p = 1`, `ℓ = 1`,
   `k = 1`, weakly increasing length-`k * (p - 1)` words, `0 ^ N`, `thueMorse`, and `thueTernary`.

## Main definitions

* `Cslib.Combinatorics.Words.IsWordPeriod`, `fineWilfExtremalWord`: finite-word periodicity and
  the closed-form extremal Fine–Wilf counterexample.
* `Cslib.Combinatorics.Words.wordSlice`, `IsInfWordFactor`, `wordPow`, `thueMorse`, `thueTernary`:
  infinite-word slices, factors, finite word powers, the Prouhet–Thue–Morse word, and Thue's
  ternary square-free word.
* `Cslib.Combinatorics.Words.IsEventuallyPeriodic`, `fibFinite`, `fibWord`, `fibFactors`: eventual
  periodicity, finite Fibonacci words, the infinite Fibonacci Sturmian word, and its factor sets.
* `Cslib.Combinatorics.Words.IsShirshovDivided`, `shirshovStep`, `shirshovThreshold`: Shirshov
  `ℓ`-divided words and the primitive-recursive unavoidability threshold.

## Main results

* `Cslib.Combinatorics.Words.fine_wilf_isWordPeriod`, `fineWilfExtremalWord_spec_and_iff`.
* `Cslib.Combinatorics.Words.thueMorse_recurrence`, `prouhet_thueMorse_power_sums`,
  `thueMorse_overlapFree_and_cubeFree`, `binary_square_threshold_four`,
  `thueTernary_surjective_and_squareFree`.
* `Cslib.Combinatorics.Words.morse_hedlund_eventuallyPeriodic_iff`, `fibFinite_and_fibWord_spec`,
  `fibFactors_mem_and_card`, `fibWord_not_eventuallyPeriodic_and_balanced`,
  `fibFactors_palindrome_card`.
* `Cslib.Combinatorics.Words.shirshov_unavoidability`, `shirshov_sharpness_and_thue_corollaries`.

## References

* E. Prouhet, *Mémoire sur quelques relations entre les puissances des nombres*, *C. R. Acad.
  Sci. Paris* 33 (1851)
* A. Thue, *Über unendliche Zeichenreihen*, *Norske Vid. Selsk. Skr.* (1906), and *Über die
  gegenseitige Lage gleicher Teile gewisser Zeichenreihen*, *Norske Vid. Selsk. Skr.* (1912)
* M. Morse, *Recurrent geodesics on a surface of negative curvature*, *Trans. AMS* 22 (1921)
* M. Morse, G. A. Hedlund, *Symbolic dynamics II: Sturmian trajectories*, *Amer. J. Math.* 62
  (1940)
* A. I. Shirshov, *On certain nonassociative nil-rings and algebraic algebras*, *Mat. Sb.* 41(83)
  / *On rings with identity relations*, *Mat. Sb.* 43(85) (1957)
* N. J. Fine, H. S. Wilf, *Uniqueness theorems for periodic functions*, *Proc. AMS* 16 (1965)
* X. Droubay, G. Pirillo, *Palindromes and Sturmian words*, *Theoret. Comput. Sci.* 223 (1999)
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.Words

open scoped BigOperators

universe u

/-! ### 1. Fine and Wilf's Periodicity Theorem and Closed-Form Extremal Word -/

/-- A finite word `w : List α` has period `p : ℕ` if `w[i] = w[j]` whenever `i, j < w.length`
and `j = i + p`. -/
@[expose] def IsWordPeriod {α : Type u} (w : List α) (p : ℕ) : Prop :=
  ∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length), j = i + p → w[i] = w[j]

/-- Computable decidability of `IsWordPeriod`. -/
instance instDecidableIsWordPeriod {α : Type u} [DecidableEq α] (w : List α) (p : ℕ) :
    Decidable (IsWordPeriod w p) :=
  decidable_of_iff (∀ a b : Fin w.length, b.val = a.val + p → w[a.val] = w[b.val])
    ⟨fun h i j hi hj hji => h ⟨i, hi⟩ ⟨j, hj⟩ hji,
     fun h a b hba => h a.val b.val a.isLt b.isLt hba⟩

/-- Closed-form binary extremal Fine–Wilf word of exact length `p + q - Nat.gcd p q - 1` when
`¬ (p ∣ q)` and `¬ (q ∣ p)` (cutting the `p'`-step cycle modulo `p' + q'` at `M - 2` and `M - 1`
for `p' = p / d, q' = q / d`, and placing it on residue class `d - 1` modulo `d = Nat.gcd p q`). -/
@[expose] def fineWilfExtremalWord (p q : ℕ) : List Bool :=
  let d := Nat.gcd p q
  if d = 0 ∨ q % p = 0 ∨ p % q = 0 then []
  else
    let p' := p / d
    let q' := q / d
    let M := p' + q'
    let u := ((List.range M).find? fun x => decide (x * p' % M = 1)).getD 0
    let a := u * (M - 2) % M
    let b := u * (M - 1) % M
    let r₁ := min a b
    let r₂ := max a b
    (List.range (p + q - d - 1)).map fun i =>
      if i % d = d - 1 then
        let pos := u * (i / d) % M
        decide (r₁ < pos ∧ pos < r₂)
      else false

private theorem isWordPeriod_mul {α : Type u} {w : List α} {d : ℕ} (hwd : IsWordPeriod w d) :
    ∀ m : ℕ, IsWordPeriod w (m * d)
  | 0 => fun i j hi hj hji => by
    have hij : i = j := by omega
    subst hij; rfl
  | m + 1 => fun i j hi hj hji => by
    have hmul : (m + 1) * d = m * d + d := by ring
    have hmid : i + m * d < w.length := by omega
    have h1 := isWordPeriod_mul hwd m i (i + m * d) hi hmid rfl
    have h2 := hwd (i + m * d) j hmid hj (by omega)
    exact h1.trans h2

/-- **Fine and Wilf's periodicity theorem (Fine–Wilf 1965):** for every word `w : List α` and all
`p, q ≥ 1`, if `w` has periods `p` and `q` and `p + q - Nat.gcd p q ≤ w.length`, then `w` has
period `Nat.gcd p q`. -/
theorem fine_wilf_isWordPeriod {α : Type u} {w : List α} {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hwp : IsWordPeriod w p) (hwq : IsWordPeriod w q)
    (hlen : p + q - Nat.gcd p q ≤ w.length) :
    IsWordPeriod w (Nat.gcd p q) := by
  suffices hmain : ∀ s : ℕ, ∀ {w : List α} {p q : ℕ}, p + q = s → 1 ≤ p → 1 ≤ q →
      IsWordPeriod w p → IsWordPeriod w q → p + q - Nat.gcd p q ≤ w.length →
      IsWordPeriod w (Nat.gcd p q) from
    hmain (p + q) rfl hp hq hwp hwq hlen
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro w p q hsum hp hq hwp hwq hlen
    have hsym : ∀ {p₁ q₁ : ℕ}, p₁ + q₁ = s → 1 ≤ p₁ → p₁ < q₁ →
        IsWordPeriod w p₁ → IsWordPeriod w q₁ → p₁ + q₁ - Nat.gcd p₁ q₁ ≤ w.length →
        IsWordPeriod w (Nat.gcd p₁ q₁) := by
      intro p₁ q₁ hsum₁ hp₁ hlt hwp₁ hwq₁ hlen₁
      set d := Nat.gcd p₁ q₁
      have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left q₁ hp₁
      have hd_p : d ∣ p₁ := Nat.gcd_dvd_left p₁ q₁
      have hd_q : d ∣ q₁ := Nat.gcd_dvd_right p₁ q₁
      have hpd_le_q : p₁ + d ≤ q₁ := by
        obtain ⟨a, ha⟩ := hd_p
        obtain ⟨b, hb⟩ := hd_q
        have hab : a < b := by nlinarith
        have : a + 1 ≤ b := hab
        nlinarith
      set q' := q₁ - p₁
      have hq'_pos : 1 ≤ q' := by omega
      have hgcd' : Nat.gcd p₁ q' = d := by
        have hqeq : q₁ = q' + p₁ := by omega
        have h1 : Nat.gcd p₁ (q' + p₁) = Nat.gcd p₁ q' := Nat.gcd_add_self_right p₁ q'
        rw [← hqeq] at h1
        exact h1.symm
      set w' := w.drop p₁
      have hw'_len : p₁ + q' - Nat.gcd p₁ q' ≤ w'.length := by
        rw [List.length_drop, hgcd']; omega
      have hwp' : IsWordPeriod w' p₁ := fun i j hi hj hji => by
        rw [List.length_drop] at hi hj
        simp only [w', List.getElem_drop]
        exact hwp₁ (p₁ + i) (p₁ + j) (by omega) (by omega) (by omega)
      have hwq' : IsWordPeriod w' q' := fun i j hi hj hji => by
        rw [List.length_drop] at hi hj
        simp only [w', List.getElem_drop]
        have h1 := hwp₁ i (p₁ + i) (by omega) (by omega) (by omega)
        have h2 := hwq₁ i (p₁ + j) (by omega) (by omega) (by omega)
        exact h1.symm.trans h2
      have hwd' : IsWordPeriod w' d := by
        rw [← hgcd']
        exact ih (p₁ + q') (by omega) rfl hp₁ hq'_pos hwp' hwq' hw'_len
      have hwd'_mul := isWordPeriod_mul hwd'
      intro i j hi hj hji
      by_cases hpi : p₁ ≤ i
      · have h1 := hwd' (i - p₁) (j - p₁) (by rw [List.length_drop]; omega)
          (by rw [List.length_drop]; omega) (by omega)
        simp only [w', List.getElem_drop] at h1
        have heq1 : p₁ + (i - p₁) = i := by omega
        have heq2 : p₁ + (j - p₁) = j := by omega
        simpa [heq1, heq2] using h1
      · by_cases hjp : j < p₁
        · have hjp_lt : j + p₁ < w.length := by omega
          have h1 := hwp₁ i (i + p₁) hi (by omega) rfl
          have h2 := hwd' i j (by rw [List.length_drop]; omega)
            (by rw [List.length_drop]; omega) hji
          have h3 := hwp₁ j (j + p₁) hj hjp_lt rfl
          simp only [w', List.getElem_drop] at h2
          have hi_eq : p₁ + i = i + p₁ := Nat.add_comm p₁ i
          have hj_eq : p₁ + j = j + p₁ := Nat.add_comm p₁ j
          simp only [hi_eq, hj_eq] at h2
          exact h1.trans (h2.trans h3.symm)
        · have hip_lt : i + p₁ < w.length := by omega
          have h1 := hwp₁ i (i + p₁) hi hip_lt rfl
          have hd_le_p1 : d ≤ p₁ := Nat.le_of_dvd hp₁ hd_p
          have hmul_eq : (p₁ / d - 1) * d = p₁ - d := by
            have hdiv : p₁ / d * d = p₁ := Nat.div_mul_cancel hd_p
            have hge1 : 1 ≤ p₁ / d := Nat.div_pos hd_le_p1 hd_pos
            rw [Nat.sub_mul, one_mul, hdiv]
          have h2 := hwd'_mul (p₁ / d - 1) (j - p₁) i
            (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
            (by rw [hmul_eq]; omega)
          simp only [w', List.getElem_drop] at h2
          have heq1 : p₁ + (j - p₁) = j := by omega
          have heq2 : p₁ + i = i + p₁ := Nat.add_comm p₁ i
          simp only [heq1, heq2] at h2
          exact h1.trans h2.symm
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · exact hsym hsum hp hlt hwp hwq hlen
    · rw [Nat.gcd_self]; exact hwp
    · rw [Nat.gcd_comm]
      exact hsym (by omega) hq hgt hwq hwp (by rw [Nat.gcd_comm]; omega)

/-- **Unit-exact sharpness of Fine–Wilf (`fineWilfExtremalWord`):** for every `p, q ≥ 1` with
`¬ (p ∣ q)` and `¬ (q ∣ p)`, `fineWilfExtremalWord p q` has exact length
`p + q - Nat.gcd p q - 1`, has both periods `p` and `q`, and does NOT have period `Nat.gcd p q`;
hence a counterexample of length `p + q - Nat.gcd p q - 1` exists iff `¬ (p ∣ q) ∧ ¬ (q ∣ p)`. -/
theorem fineWilfExtremalWord_spec_and_iff {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (¬ (p ∣ q) → ¬ (q ∣ p) →
      (fineWilfExtremalWord p q).length = p + q - Nat.gcd p q - 1 ∧
        IsWordPeriod (fineWilfExtremalWord p q) p ∧
        IsWordPeriod (fineWilfExtremalWord p q) q ∧
        ¬ IsWordPeriod (fineWilfExtremalWord p q) (Nat.gcd p q)) ∧
      ((∃ w : List Bool, w.length = p + q - Nat.gcd p q - 1 ∧
          IsWordPeriod w p ∧ IsWordPeriod w q ∧ ¬ IsWordPeriod w (Nat.gcd p q)) ↔
        ¬ (p ∣ q) ∧ ¬ (q ∣ p)) := by
  have hmain : ¬ (p ∣ q) → ¬ (q ∣ p) →
      (fineWilfExtremalWord p q).length = p + q - Nat.gcd p q - 1 ∧
        IsWordPeriod (fineWilfExtremalWord p q) p ∧
        IsWordPeriod (fineWilfExtremalWord p q) q ∧
        ¬ IsWordPeriod (fineWilfExtremalWord p q) (Nat.gcd p q) := by
    intro hnpq hnqp
    set d := Nat.gcd p q
    have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left q hp
    have hqmod : q % p ≠ 0 := fun h => hnpq (Nat.dvd_of_mod_eq_zero h)
    have hpmod : p % q ≠ 0 := fun h => hnqp (Nat.dvd_of_mod_eq_zero h)
    have hcond : ¬ (d = 0 ∨ q % p = 0 ∨ p % q = 0) := by omega
    set p' := p / d
    set q' := q / d
    have hp_eq : d * p' = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
    have hq_eq : d * q' = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
    have hp'_ge2 : 2 ≤ p' := by
      by_contra hlt
      have hp'1 : p' = 1 := by
        have : 1 ≤ p' := Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)) hd_pos
        omega
      have hpd : p = d := by rw [← hp_eq, hp'1, mul_one]
      exact hnpq (hpd ▸ Nat.gcd_dvd_right p q)
    have hq'_ge2 : 2 ≤ q' := by
      by_contra hlt
      have hq'1 : q' = 1 := by
        have : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)) hd_pos
        omega
      have hqd : q = d := by rw [← hq_eq, hq'1, mul_one]
      exact hnqp (hqd ▸ Nat.gcd_dvd_left p q)
    set M := p' + q'
    have hcop_pq : Nat.Coprime p' q' := Nat.coprime_div_gcd_div_gcd hd_pos
    have hp'_ne_q' : p' ≠ q' := fun h => by
      have hg : Nat.gcd p' q' = 1 := hcop_pq.gcd_eq_one
      rw [h, Nat.gcd_self] at hg; omega
    have hM_ge5 : 5 ≤ M := by omega
    have hcop_pM : Nat.Coprime p' M := by
      have h1 : Nat.Coprime p' (q' + p') := Nat.coprime_add_self_right.mpr hcop_pq
      rwa [Nat.add_comm] at h1
    -- Multiplication by any `c` coprime to `M` is a bijection on `Fin M`.
    have hmul_coprime_bij : ∀ c : ℕ, Nat.Coprime c M →
        Function.Bijective (fun x : Fin M => (⟨c * x.val % M,
          Nat.mod_lt _ (by omega)⟩ : Fin M)) := fun c hc => by
      refine (Finite.injective_iff_bijective).mp fun x y hxy => ?_
      have hmod : c * x.val % M = c * y.val % M := congrArg Fin.val hxy
      have hdiff : ∀ a b : ℕ, a ≤ b → b < M → c * a % M = c * b % M → a = b := by
        intro a b hab hbM heq
        have hdvd_mul : M ∣ c * (b - a) := by
          rw [Nat.mul_sub]
          exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left c hab)).mp heq
        have hdvd : M ∣ (b - a) := hc.symm.dvd_of_dvd_mul_left hdvd_mul
        rcases eq_or_lt_of_le (Nat.zero_le (b - a)) with h0 | hpos
        · omega
        · have := Nat.le_of_dvd hpos hdvd; omega
      rcases le_total x.val y.val with hle | hle
      · exact Fin.ext (hdiff x.val y.val hle y.isLt hmod)
      · exact Fin.ext (hdiff y.val x.val hle x.isLt hmod.symm).symm
    obtain ⟨uFin, huFin⟩ := (hmul_coprime_bij p' hcop_pM).right ⟨1, by omega⟩
    have hex_inv : ∃ x ∈ List.range M, decide (x * p' % M = 1) = true :=
      ⟨uFin.val, List.mem_range.mpr uFin.isLt,
        decide_eq_true (by rw [Nat.mul_comm]; exact congrArg Fin.val huFin)⟩
    set opt := (List.range M).find? fun x => decide (x * p' % M = 1)
    have hopt_some : ∃ u₀, opt = some u₀ := by
      cases h : opt with
      | none =>
        obtain ⟨x, hxmem, hxp⟩ := hex_inv
        have hnone := List.find?_eq_none.mp h x hxmem
        exact absurd hxp (by simp [hnone])
      | some u₀ => exact ⟨u₀, rfl⟩
    obtain ⟨u₀, hu₀_eq⟩ := hopt_some
    set u := opt.getD 0
    have hu_eq : u = u₀ := by simp [u, hu₀_eq]
    have hu_lt : u < M := by
      rw [hu_eq]; exact List.mem_range.mp (List.mem_of_find?_eq_some hu₀_eq)
    have hu_inv : u * p' % M = 1 := by
      rw [hu_eq]
      exact of_decide_eq_true (List.find?_some (p := fun x => decide (x * p' % M = 1)) hu₀_eq)
    have hcop_uM : Nat.Coprime u M := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hdvd1 : Nat.gcd u M ∣ 1 := by
        have hdiv := Nat.div_add_mod (u * p') M
        rw [hu_inv] at hdiv
        have hg_u : Nat.gcd u M ∣ u * p' := dvd_mul_of_dvd_left (Nat.gcd_dvd_left u M) p'
        have hg_M : Nat.gcd u M ∣ M * (u * p' / M) :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_right u M) _
        have h1eq : 1 = u * p' - M * (u * p' / M) := by omega
        rw [h1eq]
        exact Nat.dvd_sub hg_u hg_M
      exact Nat.dvd_one.mp hdvd1
    -- `posFn k = u * k % M` is a bijection on `Fin M`.
    let posFn : Fin M → Fin M := fun k => ⟨u * k.val % M, Nat.mod_lt _ (by omega)⟩
    have hpos_bij : Function.Bijective posFn := hmul_coprime_bij u hcop_uM
    have hstep_p' : ∀ k : ℕ, u * (k + p') % M = (u * k % M + 1) % M := fun k => by
      rw [Nat.mul_add, Nat.add_mod, hu_inv]
    have hstep_q' : ∀ k : ℕ, (u * (k + q') % M + 1) % M = u * k % M := fun k => by
      calc (u * (k + q') % M + 1) % M
          = (u * (k + q') % M + u * p' % M) % M := by rw [hu_inv]
        _ = (u * (k + q') + u * p') % M := (Nat.add_mod _ _ M).symm
        _ = (u * k + M * u) % M := by congr 1; dsimp only [M]; ring
        _ = u * k % M := Nat.add_mul_mod_self_left _ _ _
    set a := u * (M - 2) % M
    set b := u * (M - 1) % M
    set r₁ := min a b
    set r₂ := max a b
    have ha_lt : a < M := Nat.mod_lt _ (by omega)
    have hb_lt : b < M := Nat.mod_lt _ (by omega)
    have hab_ne : a ≠ b := fun heq => by
      have hfin : posFn ⟨M - 2, by omega⟩ = posFn ⟨M - 1, by omega⟩ := Fin.ext heq
      have h := congrArg Fin.val (hpos_bij.left hfin)
      dsimp only at h; omega
    have hpos_step_ne : ∀ (x y : ℕ), x < M → y < M → x + p' = M + y →
        u * y % M = (u * x % M + 1) % M := fun x y _ _ hxy => by
      have h1 : (u * x % M + 1) % M = u * (x + p') % M := (hstep_p' x).symm
      rw [h1, hxy, Nat.mul_add, Nat.mul_comm u M, Nat.mul_add_mod]
    have hstep_ab : b ≠ (a + 1) % M := fun heq => by
      have h1 : u * (p' - 2) % M = (a + 1) % M := hpos_step_ne (M - 2) (p' - 2)
        (by omega) (by omega) (by omega)
      have hfin : posFn ⟨M - 1, by omega⟩ = posFn ⟨p' - 2, by omega⟩ :=
        Fin.ext (heq.trans h1.symm)
      have h := congrArg Fin.val (hpos_bij.left hfin)
      dsimp only at h; omega
    have hstep_ba : a ≠ (b + 1) % M := fun heq => by
      have h1 : u * (p' - 1) % M = (b + 1) % M := hpos_step_ne (M - 1) (p' - 1)
        (by omega) (by omega) (by omega)
      have hfin : posFn ⟨M - 2, by omega⟩ = posFn ⟨p' - 1, by omega⟩ :=
        Fin.ext (heq.trans h1.symm)
      have h := congrArg Fin.val (hpos_bij.left hfin)
      dsimp only at h; omega
    have hr12_gap : r₁ + 2 ≤ r₂ ∧ (0 < r₁ ∨ r₂ + 1 < M) := by
      rcases lt_or_gt_of_ne hab_ne with hlt | hgt
      · have hr1 : r₁ = a := min_eq_left hlt.le
        have hr2 : r₂ = b := max_eq_right hlt.le
        rw [hr1, hr2]
        have h1 : a + 1 ≠ b := fun h => hstep_ab (by rw [h, Nat.mod_eq_of_lt hb_lt])
        have h2 : ¬ (a = 0 ∧ b = M - 1) := fun ⟨h0, hM1⟩ => hstep_ba (by
          rw [h0, hM1, show M - 1 + 1 = M by omega, Nat.mod_self])
        omega
      · have hr1 : r₁ = b := min_eq_right hgt.le
        have hr2 : r₂ = a := max_eq_left hgt.le
        rw [hr1, hr2]
        have h1 : b + 1 ≠ a := fun h => hstep_ba (by rw [h, Nat.mod_eq_of_lt ha_lt])
        have h2 : ¬ (b = 0 ∧ a = M - 1) := fun ⟨h0, hM1⟩ => hstep_ab (by
          rw [h0, hM1, show M - 1 + 1 = M by omega, Nat.mod_self])
        omega
    set w := fineWilfExtremalWord p q
    have hw_def : w = (List.range (p + q - d - 1)).map fun i =>
        if i % d = d - 1 then decide (r₁ < u * (i / d) % M ∧ u * (i / d) % M < r₂) else false := by
      unfold w fineWilfExtremalWord
      simp only [d, hcond, ↓reduceIte, p', q', M, opt, u, a, b, r₁, r₂]
    have hw_len : w.length = p + q - d - 1 := by rw [hw_def, List.length_map, List.length_range]
    have hw_get : ∀ (i : ℕ) (hi : i < w.length),
        w[i] = if i % d = d - 1 then decide (r₁ < u * (i / d) % M ∧ u * (i / d) % M < r₂)
          else false := fun i hi => by
      have hi' : i < p + q - d - 1 := hw_len ▸ hi
      simp only [hw_def, List.getElem_map, List.getElem_range]
    have hbound_d : p + q - d = d * (M - 1) := by
      have h1 : d * M = p + q := by dsimp only [M]; rw [Nat.mul_add, hp_eq, hq_eq]
      have h2 : d * (M - 1) + d = d * M := by
        rw [← Nat.mul_add_one, show M - 1 + 1 = M by omega]
      omega
    have hdiv_lt : ∀ i : ℕ, i < p + q - d - 1 → i % d = d - 1 → i / d < M - 2 := by
      intro i hi hmod
      have hdecomp : d * (i / d) + (d - 1) = i := by
        have := Nat.div_add_mod i d; omega
      have hlt_mul : d * (i / d + 1) < d * (M - 1) := by
        have h1 : d * (i / d + 1) = d * (i / d) + d := by ring
        have hM1 : 4 ≤ M - 1 := by omega
        have h2 : 4 ≤ d * (M - 1) := by nlinarith
        omega
      have : i / d + 1 < M - 1 := (Nat.mul_lt_mul_left hd_pos).mp hlt_mul
      omega
    have hnot_ab : ∀ k : ℕ, k < M - 2 → u * k % M ≠ r₁ ∧ u * k % M ≠ r₂ := by
      intro k hk
      have hna : u * k % M ≠ a := fun h => by
        have heq := congrArg Fin.val (hpos_bij.left (show posFn ⟨k, by omega⟩ =
          posFn ⟨M - 2, by omega⟩ from Fin.ext h))
        dsimp only at heq; omega
      have hnb : u * k % M ≠ b := fun h => by
        have heq := congrArg Fin.val (hpos_bij.left (show posFn ⟨k, by omega⟩ =
          posFn ⟨M - 1, by omega⟩ from Fin.ext h))
        dsimp only at heq; omega
      rcases le_total a b with hle | hle
      · rw [show r₁ = a from min_eq_left hle, show r₂ = b from max_eq_right hle]; exact ⟨hna, hnb⟩
      · rw [show r₁ = b from min_eq_right hle, show r₂ = a from max_eq_left hle]; exact ⟨hnb, hna⟩
    have hstep_same : ∀ x y : ℕ, x < M → y < M → x ≠ r₁ → x ≠ r₂ → y ≠ r₁ → y ≠ r₂ →
        y = (x + 1) % M →
        decide (r₁ < x ∧ x < r₂) = decide (r₁ < y ∧ y < r₂) := by
      intro x y hx hy hx1 hx2 hy1 hy2 hxy
      apply decide_eq_decide.mpr
      by_cases hxM : x + 1 < M
      · rw [Nat.mod_eq_of_lt hxM] at hxy; omega
      · have hxM' : x + 1 = M := by omega
        rw [hxM', Nat.mod_self] at hxy; omega
    have hper_p : IsWordPeriod w p := fun i j hi hj hji => by
      rw [hw_get i hi, hw_get j hj]
      have hmod_eq : j % d = i % d := by rw [hji, ← hp_eq, Nat.add_mul_mod_self_left]
      rw [hmod_eq]
      by_cases hm : i % d = d - 1
      · simp only [hm, ↓reduceIte]
        have hi_lt : i / d < M - 2 := hdiv_lt i (hw_len ▸ hi) hm
        have hj_lt : j / d < M - 2 := hdiv_lt j (hw_len ▸ hj) (hmod_eq.trans hm)
        have hjd : j / d = i / d + p' := by
          rw [hji, ← hp_eq, Nat.add_mul_div_left _ _ hd_pos]
        rw [hjd]
        exact hstep_same (u * (i / d) % M) (u * (i / d + p') % M)
          (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
          (hnot_ab _ hi_lt).left (hnot_ab _ hi_lt).right
          (hnot_ab _ (hjd ▸ hj_lt)).left (hnot_ab _ (hjd ▸ hj_lt)).right
          (hstep_p' (i / d))
      · simp only [hm, ↓reduceIte]
    have hper_q : IsWordPeriod w q := fun i j hi hj hji => by
      rw [hw_get i hi, hw_get j hj]
      have hmod_eq : j % d = i % d := by rw [hji, ← hq_eq, Nat.add_mul_mod_self_left]
      rw [hmod_eq]
      by_cases hm : i % d = d - 1
      · simp only [hm, ↓reduceIte]
        have hi_lt : i / d < M - 2 := hdiv_lt i (hw_len ▸ hi) hm
        have hj_lt : j / d < M - 2 := hdiv_lt j (hw_len ▸ hj) (hmod_eq.trans hm)
        have hjd : j / d = i / d + q' := by
          rw [hji, ← hq_eq, Nat.add_mul_div_left _ _ hd_pos]
        rw [hjd]
        exact (hstep_same (u * (i / d + q') % M) (u * (i / d) % M)
          (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
          (hnot_ab _ (hjd ▸ hj_lt)).left (hnot_ab _ (hjd ▸ hj_lt)).right
          (hnot_ab _ hi_lt).left (hnot_ab _ hi_lt).right
          (hstep_q' (i / d)).symm).symm
      · simp only [hm, ↓reduceIte]
    have hnot_d : ¬ IsWordPeriod w d := by
      intro hwd
      have hd1_lt : d - 1 < w.length := by
        rw [hw_len, hbound_d]
        have : d * 2 ≤ d * (M - 1) := Nat.mul_le_mul_left d (show 2 ≤ M - 1 by omega)
        omega
      have hconst : ∀ k : ℕ, (hk : d * k + (d - 1) < w.length) →
          w[d - 1]'hd1_lt = w[d * k + (d - 1)]'hk := fun k hk =>
        isWordPeriod_mul hwd k (d - 1) (d * k + (d - 1)) hd1_lt hk (by rw [Nat.mul_comm]; omega)
      obtain ⟨k₁, hk₁⟩ := hpos_bij.right ⟨r₁ + 1, by omega⟩
      let t_out : ℕ := if 0 < r₁ then 0 else M - 1
      have ht_lt : t_out < M := by dsimp only [t_out]; split_ifs <;> omega
      obtain ⟨k₂, hk₂⟩ := hpos_bij.right ⟨t_out, ht_lt⟩
      have hk1_lt : k₁.val < M - 2 := by
        have hv : u * k₁.val % M = r₁ + 1 := congrArg Fin.val hk₁
        have hne1 : k₁.val ≠ M - 2 := fun h => by
          rw [h] at hv; have := min_le_left a b; have := le_max_left a b; omega
        have hne2 : k₁.val ≠ M - 1 := fun h => by
          rw [h] at hv; have := min_le_right a b; have := le_max_right a b; omega
        omega
      have hk2_lt : k₂.val < M - 2 := by
        have hv : u * k₂.val % M = t_out := congrArg Fin.val hk₂
        have ht_not : t_out ≠ r₁ ∧ t_out ≠ r₂ := by
          dsimp only [t_out]; split_ifs <;> omega
        have hne1 : k₂.val ≠ M - 2 := fun h => by
          rw [h] at hv
          rcases le_total a b with hle | hle
          · exact ht_not.left (hv.symm.trans (min_eq_left hle).symm)
          · exact ht_not.right (hv.symm.trans (max_eq_left hle).symm)
        have hne2 : k₂.val ≠ M - 1 := fun h => by
          rw [h] at hv
          rcases le_total a b with hle | hle
          · exact ht_not.right (hv.symm.trans (max_eq_right hle).symm)
          · exact ht_not.left (hv.symm.trans (min_eq_right hle).symm)
        omega
      have hidx_lt : ∀ k : ℕ, k < M - 2 → d * k + (d - 1) < w.length := fun k hk => by
        rw [hw_len, hbound_d]
        have h1 : d * (k + 1) ≤ d * (M - 2) := Nat.mul_le_mul_left d hk
        have h2 : d * (M - 2) + d = d * (M - 1) := by
          rw [← Nat.mul_add_one, show M - 2 + 1 = M - 1 by omega]
        have h3 : d * (k + 1) = d * k + d := by ring
        omega
      have hget_block : ∀ (k : ℕ) (hk : k < M - 2),
          w[d * k + (d - 1)]'(hidx_lt k hk) =
            decide (r₁ < u * k % M ∧ u * k % M < r₂) := fun k hk => by
        rw [hw_get]
        have hmod : (d * k + (d - 1)) % d = d - 1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hdiv : (d * k + (d - 1)) / d = k := by
          rw [Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega), add_zero]
        rw [hmod, hdiv, ite_eq_left rfl]
      have h1 : w[d * k₁.val + (d - 1)]'(hidx_lt k₁.val hk1_lt) = true := by
        rw [hget_block k₁.val hk1_lt, show u * k₁.val % M = r₁ + 1 from congrArg Fin.val hk₁]
        exact decide_eq_true ⟨by omega, by omega⟩
      have h2 : w[d * k₂.val + (d - 1)]'(hidx_lt k₂.val hk2_lt) = false := by
        rw [hget_block k₂.val hk2_lt, show u * k₂.val % M = t_out from congrArg Fin.val hk₂]
        refine decide_eq_false ?_
        dsimp only [t_out]; split_ifs <;> omega
      have heq := (hconst k₁.val (hidx_lt k₁.val hk1_lt)).symm.trans
        (hconst k₂.val (hidx_lt k₂.val hk2_lt))
      rw [h1, h2] at heq
      exact Bool.noConfusion heq
    exact ⟨hw_len, hper_p, hper_q, hnot_d⟩
  refine ⟨hmain, ⟨?_, fun ⟨h1, h2⟩ => ⟨fineWilfExtremalWord p q, hmain h1 h2⟩⟩⟩
  rintro ⟨w, _, hwp, hwq, hnd⟩
  refine ⟨fun hpq => hnd ?_, fun hqp => hnd ?_⟩
  · rwa [Nat.gcd_eq_left hpq]
  · rwa [Nat.gcd_eq_right hqp]

/-! ### 2. Thue–Morse, Prouhet–Tarry–Escott Equal Power Sums, and Thue Ternary Word -/

/-- Contiguous factor `w[start .. start + len - 1]` of an infinite word `w : ℕ → α`. -/
@[expose] def wordSlice {α : Type u} (w : ℕ → α) (start len : ℕ) : List α :=
  (List.range len).map fun j => w (start + j)

/-- Predicate asserting that `u : List α` occurs as a contiguous factor of `w : ℕ → α`. -/
@[expose] def IsInfWordFactor {α : Type u} (w : ℕ → α) (u : List α) : Prop :=
  ∃ start : ℕ, wordSlice w start u.length = u

/-- `p`-fold concatenation `u ^ p = u ++ u ++ ⋯ ++ u` of a finite word `u : List α`. -/
@[expose] def wordPow {α : Type u} (u : List α) (p : ℕ) : List α :=
  (List.replicate p u).flatten

/-- Computable Prouhet–Thue–Morse infinite binary word: parity of the binary popcount of `n`. -/
@[expose] def thueMorse (n : ℕ) : Bool :=
  decide (((Finset.range n).filter fun b => n.testBit b).card % 2 = 1)

/-- Computable Thue–Hall–Arshon infinite ternary square-free word, encoding consecutive transitions
of `thueMorse` (`01 ↦ 0`, `00/11 ↦ 1`, `10 ↦ 2`). -/
@[expose] def thueTernary (n : ℕ) : Fin 3 :=
  match thueMorse n, thueMorse (n + 1) with
  | false, true => 0
  | false, false => 1
  | true, true => 1
  | true, false => 2

private theorem lt_of_testBit_eq_true {n b : ℕ} (h : n.testBit b = true) : b < n :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit h)

private theorem thueMorse_two_mul (n : ℕ) : thueMorse (2 * n) = thueMorse n := by
  unfold thueMorse
  congr 3
  refine Finset.card_bij (fun b _ => b - 1) ?_ ?_ ?_
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨_, hbit⟩
    cases b with
    | zero => simp [Nat.testBit_zero] at hbit
    | succ k =>
      have hk : n.testBit k = true := by
        simpa [Nat.testBit_succ, Nat.mul_div_right _ (by decide : 0 < 2)] using hbit
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_testBit_eq_true hk), hk⟩
  · intro b₁ hb₁ b₂ hb₂ heq
    have h1 := (Finset.mem_filter.mp hb₁).right
    have h2 := (Finset.mem_filter.mp hb₂).right
    cases b₁ with
    | zero => simp [Nat.testBit_zero] at h1
    | succ k₁ =>
      cases b₂ with
      | zero => simp [Nat.testBit_zero] at h2
      | succ k₂ => simp at heq; omega
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨_, hbit⟩
    have hbit' : (2 * n).testBit (k + 1) = true := by
      simpa [Nat.testBit_succ, Nat.mul_div_right _ (by decide : 0 < 2)] using hbit
    exact ⟨k + 1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_of_testBit_eq_true hbit'), hbit'⟩, rfl⟩

private theorem thueMorse_two_mul_add_one (n : ℕ) :
    thueMorse (2 * n + 1) = !(thueMorse n) := by
  have hcard : ((Finset.range (2 * n + 1)).filter fun b => (2 * n + 1).testBit b).card =
      ((Finset.range n).filter fun b => n.testBit b).card + 1 := by
    have hsplit : ((Finset.range (2 * n + 1)).filter fun b => (2 * n + 1).testBit b) =
        insert 0 (((Finset.range n).filter fun b => n.testBit b).image (· + 1)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      cases b with
      | zero =>
        simp [Nat.testBit_zero]
      | succ k =>
        have hbit_eq : (2 * n + 1).testBit (k + 1) = n.testBit k := by
          rw [Nat.testBit_succ]
          have : (2 * n + 1) / 2 = n := by omega
          rw [this]
        rw [hbit_eq]
        constructor
        · rintro ⟨_, hk⟩
          exact Or.inr ⟨k, ⟨lt_of_testBit_eq_true hk, hk⟩, rfl⟩
        · rintro (h0 | ⟨k', ⟨_, hk'⟩, heq⟩)
          · omega
          · have : k' = k := by omega
            subst this
            exact ⟨lt_of_testBit_eq_true (by rwa [hbit_eq]), hk'⟩
    rw [hsplit, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ Nat.succ_injective]
  unfold thueMorse
  rw [hcard]
  rcases Nat.mod_two_eq_zero_or_one
      ((Finset.range n).filter fun b => n.testBit b).card with h0 | h1
  · simp [Nat.add_mod, h0]
  · simp [Nat.add_mod, h1]

private theorem thueMorse_two_pow_add :
    ∀ (m n : ℕ), n < 2 ^ m → thueMorse (2 ^ m + n) = !(thueMorse n)
  | 0, n, hn => by
    have hn0 : n = 0 := by omega
    subst hn0; decide
  | m + 1, n, hn => by
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk : k < 2 ^ m := by omega
      have heq : 2 ^ (m + 1) + 2 * k = 2 * (2 ^ m + k) := by rw [hpow]; ring
      rw [heq, thueMorse_two_mul, thueMorse_two_mul, thueMorse_two_pow_add m k hk]
    · have hk : k < 2 ^ m := by omega
      have heq : 2 ^ (m + 1) + (2 * k + 1) = 2 * (2 ^ m + k) + 1 := by rw [hpow]; ring
      rw [heq, thueMorse_two_mul_add_one, thueMorse_two_mul_add_one,
        thueMorse_two_pow_add m k hk]

/-- Defining binary recurrence and complement-duplication of `thueMorse`. -/
theorem thueMorse_recurrence :
    thueMorse 0 = false ∧
      (∀ n : ℕ, thueMorse (2 * n) = thueMorse n) ∧
      (∀ n : ℕ, thueMorse (2 * n + 1) = !(thueMorse n)) ∧
      ∀ m n : ℕ, n < 2 ^ m → thueMorse (2 ^ m + n) = !(thueMorse n) :=
  ⟨by decide, thueMorse_two_mul, thueMorse_two_mul_add_one, thueMorse_two_pow_add⟩

private def prouhetDiff (m k : ℕ) : ℤ :=
  ∑ n ∈ Finset.range (2 ^ m), (if thueMorse n then (-1 : ℤ) else 1) * (n : ℤ) ^ k

private theorem prouhetDiff_eq_sub (m k : ℕ) :
    prouhetDiff m k =
      (∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = false), (n : ℤ) ^ k) -
      ∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = true), (n : ℤ) ^ k := by
  unfold prouhetDiff
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 ^ m)) (fun n => thueMorse n = false)]
  have h1 : (∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = false),
      (if thueMorse n then (-1 : ℤ) else 1) * (n : ℤ) ^ k) =
      ∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = false), (n : ℤ) ^ k :=
    Finset.sum_congr rfl fun n hn => by
      have hf : thueMorse n = false := (Finset.mem_filter.mp hn).right
      simp [hf]
  have hfilt : (Finset.range (2 ^ m)).filter (fun n => ¬ thueMorse n = false) =
      (Finset.range (2 ^ m)).filter (fun n => thueMorse n = true) := by
    ext n; simp
  have h2 : (∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = true),
      (if thueMorse n then (-1 : ℤ) else 1) * (n : ℤ) ^ k) =
      - ∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = true), (n : ℤ) ^ k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have ht : thueMorse n = true := (Finset.mem_filter.mp hn).right
    simp [ht]
  rw [h1, hfilt, h2, sub_eq_add_neg]

private theorem prouhetDiff_succ (m k : ℕ) :
    prouhetDiff (m + 1) k =
      - ∑ j ∈ Finset.range k, (k.choose j : ℤ) * (2 ^ m : ℤ) ^ (k - j) * prouhetDiff m j := by
  unfold prouhetDiff
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  rw [hpow, Finset.sum_range_add]
  have hshift : (∑ n ∈ Finset.range (2 ^ m),
      (if thueMorse (2 ^ m + n) then (-1 : ℤ) else 1) * ((2 ^ m + n : ℕ) : ℤ) ^ k) =
      ∑ n ∈ Finset.range (2 ^ m),
        -((if thueMorse n then (-1 : ℤ) else 1) * ((n : ℤ) + (2 ^ m : ℤ)) ^ k) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [thueMorse_two_pow_add m n (Finset.mem_range.mp hn)]
    have hcast : ((2 ^ m + n : ℕ) : ℤ) = (n : ℤ) + (2 ^ m : ℤ) := by push_cast; ring
    rw [hcast]
    cases thueMorse n <;> simp
  rw [hshift, ← Finset.sum_add_distrib]
  have hexpand : ∀ n ∈ Finset.range (2 ^ m),
      (if thueMorse n then (-1 : ℤ) else 1) * (n : ℤ) ^ k +
        -((if thueMorse n then (-1 : ℤ) else 1) * ((n : ℤ) + (2 ^ m : ℤ)) ^ k) =
      - ∑ j ∈ Finset.range k,
          (k.choose j : ℤ) * (2 ^ m : ℤ) ^ (k - j) *
            ((if thueMorse n then (-1 : ℤ) else 1) * (n : ℤ) ^ j) := fun n _ => by
    rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
      mul_one, mul_one, mul_add]
    have hsub : (if thueMorse n then (-1 : ℤ) else 1) * (n : ℤ) ^ k +
        -((if thueMorse n then (-1 : ℤ) else 1) *
          (∑ j ∈ Finset.range k, (n : ℤ) ^ j * (2 ^ m : ℤ) ^ (k - j) * (k.choose j : ℤ)) +
          (if thueMorse n then (-1 : ℤ) else 1) * (n : ℤ) ^ k) =
        - ∑ j ∈ Finset.range k,
            (if thueMorse n then (-1 : ℤ) else 1) *
              ((n : ℤ) ^ j * (2 ^ m : ℤ) ^ (k - j) * (k.choose j : ℤ)) := by
      rw [Finset.mul_sum]; ring
    rw [hsub]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_neg_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]

private theorem prouhetDiff_spec :
    ∀ m : ℕ, (∀ k : ℕ, k < m → prouhetDiff m k = 0) ∧
      prouhetDiff m m = (-1 : ℤ) ^ m * (m.factorial : ℤ) * (2 : ℤ) ^ (m * (m - 1) / 2)
  | 0 => ⟨fun _ hk => by omega, by unfold prouhetDiff; decide⟩
  | m + 1 => by
    obtain ⟨ih_lt, ih_eq⟩ := prouhetDiff_spec m
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [prouhetDiff_succ]
      have h0 : ∑ j ∈ Finset.range k, (k.choose j : ℤ) * (2 ^ m : ℤ) ^ (k - j) *
          prouhetDiff m j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [ih_lt j (by have := Finset.mem_range.mp hj; omega), mul_zero]
      rw [h0, neg_zero]
    · rw [prouhetDiff_succ, Finset.sum_range_succ]
      have h0 : ∑ j ∈ Finset.range m, ((m + 1).choose j : ℤ) * (2 ^ m : ℤ) ^ (m + 1 - j) *
          prouhetDiff m j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [ih_lt j (Finset.mem_range.mp hj), mul_zero]
      rw [h0, zero_add, Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one, ih_eq]
      have hexp : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
        cases m with
        | zero => rfl
        | succ t =>
          have hev : 2 ∣ (t + 1) * t := by
            rcases Nat.even_or_odd' t with ⟨r, rfl | rfl⟩
            · exact ⟨(2 * r + 1) * r, by ring⟩
            · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
          have h1 : (t + 1 + 1) * (t + 1) = (t + 1) * t + 2 * (t + 1) := by ring
          rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, show m + 1 - 1 = m from rfl, ← hexp, pow_add]
      push_cast
      ring

/-- **Prouhet–Tarry–Escott equal power sums (Prouhet 1851):** partitioning `Finset.range (2 ^ m)`
by `thueMorse` yields identical `k`-th power sums for every `k < m`, and fails strictly at `k = m`
with exact signed difference `(-1) ^ m * m! * 2 ^ (m * (m - 1) / 2) ≠ 0`. -/
theorem prouhet_thueMorse_power_sums (m : ℕ) :
    (∀ k : ℕ, k < m →
      (∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = false), n ^ k) =
        ∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = true), n ^ k) ∧
      ((∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = false), (n : ℤ) ^ m) -
          ∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = true), (n : ℤ) ^ m) =
        (-1 : ℤ) ^ m * (m.factorial : ℤ) * (2 : ℤ) ^ (m * (m - 1) / 2) ∧
      (∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = false), n ^ m) ≠
        ∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = true), n ^ m := by
  obtain ⟨hlt, heq⟩ := prouhetDiff_spec m
  refine ⟨fun k hk => ?_, ?_, fun hbad => ?_⟩
  · have h0 := hlt k hk
    rw [prouhetDiff_eq_sub, sub_eq_zero] at h0
    exact_mod_cast h0
  · rw [← prouhetDiff_eq_sub]; exact heq
  · have hcast : (∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = false), (n : ℤ) ^ m) =
        ∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = true), (n : ℤ) ^ m := by
      exact_mod_cast hbad
    have h0 : prouhetDiff m m = 0 := by rw [prouhetDiff_eq_sub, hcast, sub_self]
    rw [heq] at h0
    have hne : (-1 : ℤ) ^ m * (m.factorial : ℤ) * (2 : ℤ) ^ (m * (m - 1) / 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero m (by decide))
        (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero m))) (pow_ne_zero _ (by decide))
    exact hne h0

private theorem thueMorse_two_mul_ne (k : ℕ) : thueMorse (2 * k) ≠ thueMorse (2 * k + 1) := by
  rw [thueMorse_two_mul, thueMorse_two_mul_add_one]
  cases thueMorse k <;> decide

private theorem thueMorse_no_three_eq (i : ℕ) :
    ¬ (thueMorse i = thueMorse (i + 1) ∧ thueMorse (i + 1) = thueMorse (i + 2)) := by
  rintro ⟨h1, h2⟩
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · exact thueMorse_two_mul_ne k h1
  · exact thueMorse_two_mul_ne (k + 1) (by simpa [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega] using h2)

private theorem thueMorse_no_overlap_step :
    ∀ p : ℕ, 1 ≤ p → ∀ i : ℕ, ¬ ∀ j : ℕ, j ≤ p → thueMorse (i + j) = thueMorse (i + p + j) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp i hov
    rcases Nat.even_or_odd' p with ⟨q, rfl | rfl⟩
    · have hq : 1 ≤ q := by omega
      rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
      · refine ih q (by omega) hq k fun r hr => ?_
        have h := hov (2 * r) (by omega)
        have h1 : 2 * k + 2 * r = 2 * (k + r) := by ring
        have h2 : 2 * k + 2 * q + 2 * r = 2 * (k + q + r) := by ring
        rw [h1, h2, thueMorse_two_mul, thueMorse_two_mul] at h
        exact h
      · refine ih q (by omega) hq k fun r hr => ?_
        have h := hov (2 * r) (by omega)
        have h1 : 2 * k + 1 + 2 * r = 2 * (k + r) + 1 := by ring
        have h2 : 2 * k + 1 + 2 * q + 2 * r = 2 * (k + q + r) + 1 := by ring
        rw [h1, h2, thueMorse_two_mul_add_one, thueMorse_two_mul_add_one] at h
        exact Bool.not_inj h
    · by_cases hq0 : q = 0
      · subst hq0
        exact thueMorse_no_three_eq i ⟨hov 0 (by omega), hov 1 (by omega)⟩
      · by_cases hq1 : q = 1
        · subst hq1
          rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
          · have h0 := hov 0 (by omega)
            have h1 := hov 1 (by omega)
            have h2 := hov 2 (by omega)
            rw [show 2 * k + 0 = 2 * k by omega,
              show 2 * k + (2 * 1 + 1) + 0 = 2 * (k + 1) + 1 by omega,
              thueMorse_two_mul, thueMorse_two_mul_add_one] at h0
            rw [show 2 * k + (2 * 1 + 1) + 1 = 2 * (k + 2) by omega,
              thueMorse_two_mul_add_one, thueMorse_two_mul] at h1
            rw [show 2 * k + 2 = 2 * (k + 1) by omega,
              show 2 * k + (2 * 1 + 1) + 2 = 2 * (k + 2) + 1 by omega,
              thueMorse_two_mul, thueMorse_two_mul_add_one] at h2
            cases ht : thueMorse k <;> cases h1' : thueMorse (k + 1) <;>
              cases h2' : thueMorse (k + 2) <;>
              rw [ht, h1'] at h0 <;> rw [ht, h2'] at h1 <;> rw [h1', h2'] at h2 <;>
              simp at h0 h1 h2
          · have h1 := hov 1 (by omega)
            have h2 := hov 2 (by omega)
            have h3 := hov 3 (by omega)
            rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
              show 2 * k + 1 + (2 * 1 + 1) + 1 = 2 * (k + 2) + 1 by omega,
              thueMorse_two_mul, thueMorse_two_mul_add_one] at h1
            rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega,
              show 2 * k + 1 + (2 * 1 + 1) + 2 = 2 * (k + 3) by omega,
              thueMorse_two_mul_add_one, thueMorse_two_mul] at h2
            rw [show 2 * k + 1 + (2 * 1 + 1) + 3 = 2 * (k + 3) + 1 by omega,
              show 2 * k + 1 + 3 = 2 * (k + 2) by omega,
              thueMorse_two_mul, thueMorse_two_mul_add_one] at h3
            cases ht : thueMorse (k + 1) <;> cases h2' : thueMorse (k + 2) <;>
              cases h3' : thueMorse (k + 3) <;>
              rw [ht, h2'] at h1 <;> rw [ht, h3'] at h2 <;> rw [h2', h3'] at h3 <;>
              simp at h1 h2 h3
        · have hq2 : 2 ≤ q := by omega
          have hpair : ∀ m : ℕ,
              thueMorse (2 * m) = thueMorse (2 * (m + q) + 1) →
              thueMorse (2 * m + 1) = thueMorse (2 * (m + q + 1)) →
              thueMorse (m + q) = thueMorse (m + q + 1) := by
            intro m ha hb
            rw [thueMorse_two_mul, thueMorse_two_mul_add_one] at ha
            rw [thueMorse_two_mul_add_one, thueMorse_two_mul] at hb
            cases hm : thueMorse m <;> simp [hm] at ha hb <;> exact ha.trans hb.symm
          rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
          · have h0 := hov 0 (by omega)
            have h1 := hov 1 (by omega)
            have h2 := hov 2 (by omega)
            have h3 := hov 3 (by omega)
            rw [show 2 * k + 0 = 2 * k by omega,
              show 2 * k + (2 * q + 1) + 0 = 2 * (k + q) + 1 by omega] at h0
            rw [show 2 * k + (2 * q + 1) + 1 = 2 * (k + q + 1) by omega] at h1
            rw [show 2 * k + 2 = 2 * (k + 1) by omega,
              show 2 * k + (2 * q + 1) + 2 = 2 * (k + 1 + q) + 1 by omega] at h2
            rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega,
              show 2 * k + (2 * q + 1) + 3 = 2 * (k + 1 + q + 1) by omega] at h3
            have eq1 := hpair k h0 h1
            have eq2 := hpair (k + 1) h2 h3
            rw [show k + 1 + q = k + q + 1 by omega] at eq2
            exact thueMorse_no_three_eq (k + q) ⟨eq1, eq2⟩
          · have h1 := hov 1 (by omega)
            have h2 := hov 2 (by omega)
            have h3 := hov 3 (by omega)
            have h4 := hov 4 (by omega)
            rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
              show 2 * k + 1 + (2 * q + 1) + 1 = 2 * (k + 1 + q) + 1 by omega] at h1
            rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega,
              show 2 * k + 1 + (2 * q + 1) + 2 = 2 * (k + 1 + q + 1) by omega] at h2
            rw [show 2 * k + 1 + 3 = 2 * (k + 2) by omega,
              show 2 * k + 1 + (2 * q + 1) + 3 = 2 * (k + 2 + q) + 1 by omega] at h3
            rw [show 2 * k + 1 + 4 = 2 * (k + 2) + 1 by omega,
              show 2 * k + 1 + (2 * q + 1) + 4 = 2 * (k + 2 + q + 1) by omega] at h4
            have eq1 := hpair (k + 1) h1 h2
            have eq2 := hpair (k + 2) h3 h4
            rw [show k + 1 + q = k + q + 1 by omega] at eq1
            rw [show k + 2 + q = k + q + 1 + 1 by omega] at eq2
            exact thueMorse_no_three_eq (k + q + 1) ⟨eq1, eq2⟩

/-- **Thue's overlap-freeness and cube-freeness theorem (Thue 1912):** `thueMorse` contains no
contiguous overlap `[c] ++ u ++ [c] ++ u ++ [c]`, and hence no nonempty contiguous cube
`u ++ u ++ u` (`u ≠ []`). -/
theorem thueMorse_overlapFree_and_cubeFree :
    (∀ (c : Bool) (u : List Bool), ¬ IsInfWordFactor thueMorse ([c] ++ u ++ [c] ++ u ++ [c])) ∧
      ∀ u : List Bool, u ≠ [] → ¬ IsInfWordFactor thueMorse (u ++ u ++ u) := by
  have hov : ∀ (c : Bool) (u : List Bool),
      ¬ IsInfWordFactor thueMorse ([c] ++ u ++ [c] ++ u ++ [c]) := by
    rintro c u ⟨start, hslice⟩
    set p := u.length + 1
    refine thueMorse_no_overlap_step p (by omega) start fun j hj => ?_
    set w := [c] ++ u ++ [c] ++ u ++ [c]
    have hw_len : w.length = 2 * p + 1 := by simp [w, p]; omega
    have hj1 : j < w.length := by omega
    have hj2 : p + j < w.length := by omega
    have hget : ∀ (k : ℕ) (hk : k < w.length), thueMorse (start + k) = w[k] := fun k hk => by
      have h := congrArg (fun l : List Bool => l[k]?) hslice
      have h1 : (wordSlice thueMorse start w.length)[k]? = some (thueMorse (start + k)) := by
        simp [wordSlice, hk]
      have h2 : w[k]? = some w[k] := List.getElem?_eq_getElem hk
      rw [h1, h2] at h
      exact Option.some.inj h
    have heq_w : w[j] = w[p + j] := by
      have hw_alt : w = (c :: u) ++ ((c :: u) ++ [c]) := by simp [w]
      have hlen_cu : (c :: u).length = p := by simp [p]
      have h1 : w[j]? = w[p + j]? := by
        rw [hw_alt]
        by_cases hjp : j < p
        · rw [List.getElem?_append_left (by omega : j < (c :: u).length),
            List.getElem?_append_right (by omega : (c :: u).length ≤ p + j),
            hlen_cu, Nat.add_sub_cancel_left,
            List.getElem?_append_left (by omega : j < (c :: u).length)]
        · have hj_eq : j = p := by omega
          subst hj_eq
          rw [List.getElem?_append_right (by omega : (c :: u).length ≤ p), hlen_cu, Nat.sub_self,
            List.getElem?_append_left (by omega : 0 < (c :: u).length), List.getElem?_cons_zero,
            List.getElem?_append_right (by omega : (c :: u).length ≤ p + p), hlen_cu,
            Nat.add_sub_cancel_left,
            List.getElem?_append_right (by omega : (c :: u).length ≤ p), hlen_cu, Nat.sub_self,
            List.getElem?_cons_zero]
      rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at h1
      exact Option.some.inj h1
    rw [hget j hj1, show start + p + j = start + (p + j) by omega, hget (p + j) hj2]
    exact heq_w
  refine ⟨hov, fun u hu ⟨start, hslice⟩ => ?_⟩
  cases u with
  | nil => exact hu rfl
  | cons c u' =>
    refine hov c u' ⟨start, ?_⟩
    have htake := congrArg (List.take (([c] ++ u' ++ [c] ++ u' ++ [c]).length)) hslice
    have hle : ([c] ++ u' ++ [c] ++ u' ++ [c]).length ≤
        ((c :: u') ++ (c :: u') ++ (c :: u')).length := by simp
    have hlhs : (wordSlice thueMorse start ((c :: u') ++ (c :: u') ++ (c :: u')).length).take
        ([c] ++ u' ++ [c] ++ u' ++ [c]).length =
        wordSlice thueMorse start ([c] ++ u' ++ [c] ++ u' ++ [c]).length := by
      simp only [wordSlice, ← List.map_take, List.take_range, Nat.min_eq_left hle]
    have hrhs : ((c :: u') ++ (c :: u') ++ (c :: u')).take ([c] ++ u' ++ [c] ++ u' ++ [c]).length =
        [c] ++ u' ++ [c] ++ u' ++ [c] := by
      have heq : (c :: u') ++ (c :: u') ++ (c :: u') = ([c] ++ u' ++ [c] ++ u' ++ [c]) ++ u' := by
        simp [List.append_assoc]
      rw [heq, List.take_left]
    rw [hlhs, hrhs] at htake
    exact htake

/-- **Binary unavoidable-square threshold (`4` vs. `3`):** every binary word `w : List Bool` with
`4 ≤ w.length` contains a nonempty contiguous square `u ++ u` (`(u ++ u) <:+: w`), whereas
`[false, true, false]` of length `3` contains no nonempty square factor. -/
theorem binary_square_threshold_four :
    (∀ w : List Bool, 4 ≤ w.length → ∃ u : List Bool, u ≠ [] ∧ (u ++ u) <:+: w) ∧
      ([false, true, false] : List Bool).length = 3 ∧
      ∀ u : List Bool, u ≠ [] → ¬ ((u ++ u) <:+: ([false, true, false] : List Bool)) := by
  refine ⟨fun w hw => ?_, rfl, fun u hu hinf => ?_⟩
  · match w with
    | a :: b :: c :: d :: rest =>
      cases a <;> cases b <;> cases c <;> cases d
      · exact ⟨[false], by decide, [], false :: false :: rest, rfl⟩
      · exact ⟨[false], by decide, [], false :: true :: rest, rfl⟩
      · exact ⟨[false], by decide, [], true :: false :: rest, rfl⟩
      · exact ⟨[false], by decide, [], true :: true :: rest, rfl⟩
      · exact ⟨[false], by decide, [false, true], rest, rfl⟩
      · exact ⟨[false, true], by decide, [], rest, rfl⟩
      · exact ⟨[true], by decide, [false], false :: rest, rfl⟩
      · exact ⟨[true], by decide, [false], true :: rest, rfl⟩
      · exact ⟨[false], by decide, [true], false :: rest, rfl⟩
      · exact ⟨[false], by decide, [true], true :: rest, rfl⟩
      · exact ⟨[true, false], by decide, [], rest, rfl⟩
      · exact ⟨[true], by decide, [true, false], rest, rfl⟩
      · exact ⟨[true], by decide, [], false :: false :: rest, rfl⟩
      · exact ⟨[true], by decide, [], false :: true :: rest, rfl⟩
      · exact ⟨[true], by decide, [], true :: false :: rest, rfl⟩
      · exact ⟨[true], by decide, [], true :: true :: rest, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] => simp at hw
  · rcases hinf with ⟨s, t, hst⟩
    have hlen : (u ++ u).length ≤ 3 := by
      have := congrArg List.length hst
      simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
      omega
    have hu1 : u.length = 1 := by
      have : u.length ≠ 0 := by intro h; exact hu (List.eq_nil_of_length_eq_zero h)
      simp at hlen; omega
    match u with
    | [x] =>
      cases x <;> cases s with
      | nil => simp at hst
      | cons a s' =>
        cases s' with
        | nil => simp at hst
        | cons b s'' =>
          have := congrArg List.length hst; simp at this; omega
    | [] | _ :: _ :: _ => simp at hu1

/-- **Thue's infinite ternary square-free word theorem (Thue 1906/1912):** `thueTernary : ℕ → Fin 3`
is surjective onto `Fin 3` and contains NO nonempty contiguous square `u ++ u` anywhere. -/
theorem thueTernary_surjective_and_squareFree :
    Function.Surjective thueTernary ∧
      ∀ u : List (Fin 3), u ≠ [] → ¬ IsInfWordFactor thueTernary (u ++ u) := by
  refine ⟨fun x => ?_, fun u hu ⟨start, hslice⟩ => ?_⟩
  · fin_cases x
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  · set p := u.length
    have hp : 1 ≤ p := Nat.pos_of_ne_zero fun h => hu (List.eq_nil_of_length_eq_zero h)
    have hper : ∀ k : ℕ, k < p → thueTernary (start + k) = thueTernary (start + p + k) := by
      intro k hk
      have hget : ∀ (m : ℕ) (hm : m < (u ++ u).length),
          thueTernary (start + m) = (u ++ u)[m] := fun m hm => by
        have h := congrArg (fun l : List (Fin 3) => l[m]?) hslice
        have h1 : (wordSlice thueTernary start (u ++ u).length)[m]? =
            some (thueTernary (start + m)) := by
          simp only [wordSlice, List.getElem?_map, List.getElem?_range hm, Option.map_some]
        rw [h1, List.getElem?_eq_getElem hm] at h
        exact Option.some.inj h
      have h1 := hget k (by simp; omega)
      have h2 := hget (p + k) (by simp [p]; omega)
      rw [h1, show start + p + k = start + (p + k) by omega, h2,
        List.getElem_append_left hk, List.getElem_append_right (by omega)]
      congr 1; omega
    let s : ℕ → ℕ := fun n => if thueMorse n then 0 else 1
    have hs_step : ∀ n : ℕ, (thueTernary n).val + s n = 1 + s (n + 1) := fun n => by
      unfold thueTernary; dsimp only [s]
      cases thueMorse n <;> cases thueMorse (n + 1) <;> decide
    have htele : ∀ k : ℕ, k ≤ p →
        s (start + k) + s (start + p) = s (start + p + k) + s start := by
      intro k
      induction k with
      | zero => intro _; simp [Nat.add_comm]
      | succ k ih =>
        intro hk
        have hih := ih (by omega)
        have h1 := hs_step (start + k)
        have h2 := hs_step (start + p + k)
        have h3 := congrArg Fin.val (hper k (by omega))
        rw [show start + (k + 1) = start + k + 1 by omega,
          show start + p + (k + 1) = start + p + k + 1 by omega]
        omega
    have hmid := htele p le_rfl
    have hs_le : ∀ n, s n ≤ 1 := fun n => by dsimp only [s]; split_ifs <;> decide
    have hs_eq0 : s start = s (start + p) := by
      have := hs_le start; have := hs_le (start + p); have := hs_le (start + p + p); omega
    refine thueMorse_no_overlap_step p hp start fun k hk => ?_
    have hsk : s (start + k) = s (start + p + k) := by have := htele k hk; omega
    dsimp only [s] at hsk
    cases h1 : thueMorse (start + k) <;> cases h2 : thueMorse (start + p + k) <;>
      simp [h1, h2] at hsk ⊢

/-! ### 3. Morse–Hedlund Complexity Dichotomy and the Fibonacci Sturmian Word -/

/-- An infinite word `w : ℕ → α` is eventually periodic if there exist a preperiod `N : ℕ` and a
period `p ≥ 1` such that `w (i + p) = w i` for all `i ≥ N`. -/
@[expose] def IsEventuallyPeriodic {α : Type u} (w : ℕ → α) : Prop :=
  ∃ N p : ℕ, 1 ≤ p ∧ ∀ i : ℕ, N ≤ i → w (i + p) = w i

/-- Finite Fibonacci words generated by `false ↦ [false, true]`, `true ↦ [false]`:
`F_0 = [true]`, `F_1 = [false]`, and `F_{k+2} = F_{k+1} ++ F_k`. -/
@[expose] def fibFinite : ℕ → List Bool
  | 0 => [true]
  | 1 => [false]
  | k + 2 => fibFinite (k + 1) ++ fibFinite k

/-- Computable infinite Fibonacci Sturmian word `fibWord : ℕ → Bool`, the unique fixed point of
the Fibonacci morphism `false ↦ [false, true]`, `true ↦ [false]`. -/
@[expose] def fibWord (i : ℕ) : Bool :=
  (fibFinite (i + 2)).getD i false

/-- Computable `Finset` of all contiguous factors of `fibWord` of exact length `n` (harvested from
the complete window `fibFinite (n + 4)`). -/
@[expose] def fibFactors (n : ℕ) : Finset (List Bool) :=
  let w := fibFinite (n + 4)
  (Finset.range (w.length + 1 - n)).image fun i => (w.drop i).take n

private theorem wordSlice_length {α : Type u} (w : ℕ → α) (start len : ℕ) :
    (wordSlice w start len).length = len := by
  simp [wordSlice]

private theorem wordSlice_getElem {α : Type u} (w : ℕ → α) (start len i : ℕ) (hi : i < len) :
    (wordSlice w start len)[i]'(by rw [wordSlice_length]; exact hi) = w (start + i) := by
  simp [wordSlice]

private theorem wordSlice_take {α : Type u} (w : ℕ → α) (start k n : ℕ) (hkn : k ≤ n) :
    (wordSlice w start n).take k = wordSlice w start k := by
  simp only [wordSlice, ← List.map_take, List.take_range, Nat.min_eq_left hkn]

private theorem wordSlice_ext {α : Type u} {w : ℕ → α} {i j n : ℕ}
    (h : ∀ t : ℕ, t < n → w (i + t) = w (j + t)) :
    wordSlice w i n = wordSlice w j n := by
  refine List.ext_getElem (by simp [wordSlice]) fun t ht₁ ht₂ => ?_
  rw [wordSlice_length] at ht₁
  rw [wordSlice_getElem w i n t ht₁, wordSlice_getElem w j n t ht₁]
  exact h t ht₁

/-- **Morse and Hedlund's factor-complexity theorem (Morse–Hedlund 1940):** an infinite word
`w : ℕ → α` is eventually periodic if and only if there exist `n : ℕ` and `S : Finset (List α)`
with `S.card ≤ n` containing every length-`n` factor `wordSlice w i n`; hence every aperiodic word
has at least `n + 1` distinct factors of length `n` for every `n : ℕ`. -/
theorem morse_hedlund_eventuallyPeriodic_iff {α : Type u} (w : ℕ → α) :
    (IsEventuallyPeriodic w ↔
      ∃ (n : ℕ) (S : Finset (List α)), S.card ≤ n ∧ ∀ i : ℕ, wordSlice w i n ∈ S) ∧
      (¬ IsEventuallyPeriodic w →
        ∀ (n : ℕ) (S : Finset (List α)), (∀ i : ℕ, wordSlice w i n ∈ S) → n + 1 ≤ S.card) := by
  let _ : DecidableEq α := Classical.decEq α
  have hiff : IsEventuallyPeriodic w ↔
      ∃ (n : ℕ) (S : Finset (List α)), S.card ≤ n ∧ ∀ i : ℕ, wordSlice w i n ∈ S := by
    constructor
    · rintro ⟨N, p, hp, hper⟩
      have hper_mul : ∀ (k t : ℕ), N ≤ t → w (t + k * p) = w t := by
        intro k
        induction k with
        | zero => intro t _; simp
        | succ k ih =>
          intro t ht
          have h1 : t + (k + 1) * p = (t + k * p) + p := by ring
          rw [h1, hper (t + k * p) (by omega), ih t ht]
      refine ⟨N + p, (Finset.range (N + p)).image fun i => wordSlice w i (N + p),
        Finset.card_image_le.trans (by simp), fun i => ?_⟩
      by_cases hi : i < N + p
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
      · set i₀ := N + (i - N) % p
        have hi₀_lt : i₀ < N + p := by
          have := Nat.mod_lt (i - N) (by omega : 0 < p); omega
        refine Finset.mem_image.mpr ⟨i₀, Finset.mem_range.mpr hi₀_lt, ?_⟩
        refine wordSlice_ext fun t _ => ?_
        have hdiv : i + t = (i₀ + t) + ((i - N) / p) * p := by
          have h := Nat.div_add_mod (i - N) p
          have hmul : p * ((i - N) / p) = ((i - N) / p) * p := Nat.mul_comm _ _
          omega
        rw [hdiv, hper_mul ((i - N) / p) (i₀ + t) (by omega)]
    · rintro ⟨n, S, hScard, hSmem⟩
      let _ : ∀ u : List α, Decidable (∃ i : ℕ, wordSlice w i n = u) :=
        fun _ => Classical.dec _
      let S₀ := S.filter fun u => ∃ i : ℕ, wordSlice w i n = u
      let F : ℕ → Finset (List α) := fun k => S₀.image (List.take k)
      have hmem_F : ∀ {k : ℕ}, k ≤ n → ∀ u : List α, u ∈ F k ↔ ∃ i : ℕ, wordSlice w i k = u := by
        intro k hkn u
        simp only [F, S₀, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨v, ⟨_, i, rfl⟩, rfl⟩
          exact ⟨i, (wordSlice_take w i k n hkn).symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨wordSlice w i n, ⟨hSmem i, i, rfl⟩, wordSlice_take w i k n hkn⟩
      have hF0 : (F 0).card = 1 := by
        have heq : F 0 = {[]} := by
          ext u; rw [hmem_F (Nat.zero_le n), Finset.mem_singleton]
          exact ⟨fun ⟨_, h⟩ => by simpa [wordSlice] using h.symm,
            fun h => ⟨0, by simp [wordSlice, h]⟩⟩
        rw [heq, Finset.card_singleton]
      have hFn : (F n).card ≤ n := by
        have hsub : F n ⊆ S := by
          intro u hu
          obtain ⟨i, rfl⟩ := (hmem_F le_rfl u).mp hu
          exact hSmem i
        exact (Finset.card_le_card hsub).trans hScard
      have hF_img : ∀ k : ℕ, k < n → (F (k + 1)).image (List.take k) = F k := by
        intro k hk
        ext u
        rw [Finset.mem_image, hmem_F (by omega)]
        constructor
        · rintro ⟨v, hv, rfl⟩
          obtain ⟨i, rfl⟩ := (hmem_F (by omega) v).mp hv
          exact ⟨i, (wordSlice_take w i k (k + 1) (by omega)).symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨wordSlice w i (k + 1), (hmem_F (by omega) _).mpr ⟨i, rfl⟩,
            wordSlice_take w i k (k + 1) (by omega)⟩
      have hF_mono : ∀ k : ℕ, k < n → (F k).card ≤ (F (k + 1)).card := fun k hk => by
        rw [← hF_img k hk]; exact Finset.card_image_le
      have hex_eq : ∃ k : ℕ, k < n ∧ (F k).card = (F (k + 1)).card := by
        by_contra hlt
        push Not at hlt
        have hgrow : ∀ k : ℕ, k ≤ n → k + 1 ≤ (F k).card := by
          intro k
          induction k with
          | zero => intro _; omega
          | succ k ih =>
            intro hk
            have h1 := ih (by omega)
            have h2 := hF_mono k (by omega)
            have h3 := hlt k (by omega)
            omega
        have := hgrow n le_rfl
        omega
      obtain ⟨k, hkn, hcard_eq⟩ := hex_eq
      have hinj : Set.InjOn (List.take k) (F (k + 1) : Set (List α)) := by
        apply Finset.injOn_of_card_image_eq
        rw [hF_img k hkn, hcard_eq]
      have hstep : ∀ i j : ℕ, wordSlice w i k = wordSlice w j k → w (i + k) = w (j + k) := by
        intro i j hij
        have h1 : wordSlice w i (k + 1) ∈ F (k + 1) := (hmem_F (by omega) _).mpr ⟨i, rfl⟩
        have h2 : wordSlice w j (k + 1) ∈ F (k + 1) := (hmem_F (by omega) _).mpr ⟨j, rfl⟩
        have htk : (wordSlice w i (k + 1)).take k = (wordSlice w j (k + 1)).take k := by
          rw [wordSlice_take w i k (k + 1) (by omega), wordSlice_take w j k (k + 1) (by omega), hij]
        have heq := hinj h1 h2 htk
        have hg := congrArg (fun l : List α => l[k]?) heq
        simp only [wordSlice, List.getElem?_map, List.getElem?_range (Nat.lt_succ_self k),
          Option.map_some] at hg
        exact Option.some.inj hg
      have hall_shift : ∀ i j : ℕ, wordSlice w i k = wordSlice w j k →
          ∀ t : ℕ, wordSlice w (i + t) k = wordSlice w (j + t) k ∧ w (i + t) = w (j + t) := by
        intro i j hij t
        induction t with
        | zero =>
          refine ⟨by simpa using hij, ?_⟩
          by_cases hk0 : k = 0
          · subst hk0; simpa using hstep i j hij
          · have hg := congrArg (fun l : List α => l[0]?) hij
            simp only [wordSlice, List.getElem?_map,
              List.getElem?_range (Nat.pos_of_ne_zero hk0), Option.map_some, add_zero] at hg
            exact Option.some.inj hg
        | succ t ih =>
          have hnext : w (i + t + k) = w (j + t + k) := hstep (i + t) (j + t) ih.left
          have hslice' : wordSlice w (i + (t + 1)) k = wordSlice w (j + (t + 1)) k := by
            refine wordSlice_ext fun r hr => ?_
            by_cases hr1 : r + 1 < k
            · have hg := congrArg (fun l : List α => l[r + 1]?) ih.left
              simp only [wordSlice, List.getElem?_map, List.getElem?_range hr1,
                Option.map_some] at hg
              have := Option.some.inj hg
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
            · have hr_eq : r + 1 = k := by omega
              simpa [show i + (t + 1) + r = i + t + k by omega,
                show j + (t + 1) + r = j + t + k by omega] using hnext
          refine ⟨hslice', ?_⟩
          by_cases hk0 : k = 0
          · subst hk0; simpa using hstep (i + (t + 1)) (j + (t + 1)) hslice'
          · have hg := congrArg (fun l : List α => l[0]?) hslice'
            simp only [wordSlice, List.getElem?_map,
              List.getElem?_range (Nat.pos_of_ne_zero hk0), Option.map_some, add_zero] at hg
            exact Option.some.inj hg
      -- Pigeonhole on `Fin ((F k).card + 1) → F k`.
      let f : Fin ((F k).card + 1) → F k :=
        fun x => ⟨wordSlice w x.val k, (hmem_F (by omega) _).mpr ⟨x.val, rfl⟩⟩
      have hcard_lt : Fintype.card (F k) < Fintype.card (Fin ((F k).card + 1)) := by
        rw [Fintype.card_coe, Fintype.card_fin]; omega
      obtain ⟨x, y, hne, hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
      have hval_ne : x.val ≠ y.val := fun h => hne (Fin.ext h)
      have hfeq : wordSlice w x.val k = wordSlice w y.val k := congrArg Subtype.val hxy
      have hfrom_lt : ∀ a b : ℕ, a < b → wordSlice w a k = wordSlice w b k →
          IsEventuallyPeriodic w := fun a b hab hEq =>
        ⟨a, b - a, by omega, fun m hm => by
          have h1 := (hall_shift a b hEq (m - a)).right
          rw [show a + (m - a) = m by omega, show b + (m - a) = m + (b - a) by omega] at h1
          exact h1.symm⟩
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact hfrom_lt x.val y.val hlt hfeq
      · exact hfrom_lt y.val x.val hgt hfeq.symm
  refine ⟨hiff, fun hnot n S hS => ?_⟩
  by_contra hlt
  exact hnot (hiff.mpr ⟨n, S, by omega, hS⟩)

private def fibMorph (u : List Bool) : List Bool :=
  u.flatMap fun b => if b then [false] else [false, true]

private theorem fibMorph_append (u v : List Bool) :
    fibMorph (u ++ v) = fibMorph u ++ fibMorph v :=
  List.flatMap_append

private theorem fibFinite_length : ∀ k : ℕ, (fibFinite k).length = Nat.fib (k + 1)
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    simp only [fibFinite, List.length_append, fibFinite_length (k + 1), fibFinite_length k,
      Nat.fib_add_two]
    omega

private theorem fibMorph_fibFinite : ∀ k : ℕ, fibMorph (fibFinite k) = fibFinite (k + 1)
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    simp only [fibFinite, fibMorph_append, fibMorph_fibFinite (k + 1), fibMorph_fibFinite k]

private theorem fibFinite_prefix_succ : ∀ k : ℕ, 1 ≤ k → fibFinite k <+: fibFinite (k + 1)
  | 0, hk => by omega
  | 1, _ => ⟨[true], rfl⟩
  | k + 2, _ => ⟨fibFinite (k + 1), rfl⟩

private theorem fibFinite_prefix_of_le {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    fibFinite k <+: fibFinite m := by
  induction hkm with
  | refl => exact List.prefix_rfl
  | @step m' hkm' ih =>
    have hm' : 1 ≤ m' := le_trans hk hkm'
    exact ih.trans (fibFinite_prefix_succ m' hm')

private theorem lt_fib_add_two : ∀ i : ℕ, i < Nat.fib (i + 2)
  | 0 => by decide
  | 1 => by decide
  | i + 2 => by
    have h1 := lt_fib_add_two (i + 1)
    have h2 := lt_fib_add_two i
    have h3 : Nat.fib (i + 2 + 2) = Nat.fib (i + 2) + Nat.fib (i + 1 + 2) := by
      simpa [Nat.add_assoc] using Nat.fib_add_two (n := i + 2)
    have hpos : 1 ≤ Nat.fib (i + 2) := by
      cases i with | zero => decide | succ j => have := lt_fib_add_two j; omega
    omega

private theorem lt_fibFinite_length_of_add_le {n m : ℕ} (h : n + 1 ≤ m) :
    n < (fibFinite m).length := by
  rw [fibFinite_length]
  exact lt_of_lt_of_le (lt_fib_add_two n) (Nat.fib_mono (by omega))

private theorem fibWord_eq_fibFinite_getElem {m i : ℕ} (hm : 1 ≤ m)
    (hi : i < (fibFinite m).length) :
    fibWord i = (fibFinite m)[i] := by
  unfold fibWord
  have hi2 : i < (fibFinite (i + 2)).length := lt_fibFinite_length_of_add_le (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
  let M := max (i + 2) m
  have hp1 : fibFinite (i + 2) <+: fibFinite M :=
    fibFinite_prefix_of_le (by omega) (le_max_left _ _)
  have hp2 : fibFinite m <+: fibFinite M := fibFinite_prefix_of_le hm (le_max_right _ _)
  rcases hp1 with ⟨t₁, ht₁⟩
  rcases hp2 with ⟨t₂, ht₂⟩
  have h1 : (fibFinite M)[i]'(by rw [← ht₁]; simp; omega) = (fibFinite (i + 2))[i] := by
    simp only [← ht₁, List.getElem_append_left hi2]
  have h2 : (fibFinite M)[i]'(by rw [← ht₂]; simp; omega) = (fibFinite m)[i] := by
    simp only [← ht₂, List.getElem_append_left hi]
  exact h1.symm.trans h2

private def fibTail2 (k : ℕ) : List Bool :=
  if k % 2 = 0 then [false, true] else [true, false]

private def fibCore (k : ℕ) : List Bool :=
  (fibFinite k).dropLast.dropLast

private theorem fibFinite_eq_core_append_tail2 :
    ∀ k : ℕ, 2 ≤ k → fibFinite k = fibCore k ++ fibTail2 k
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => rfl
  | 3, _ => rfl
  | k + 4, _ => by
    have ih := fibFinite_eq_core_append_tail2 (k + 2) (by omega)
    have htail : fibTail2 (k + 4) = fibTail2 (k + 2) := by
      unfold fibTail2; simp [Nat.add_mod]
    have hsplit : fibFinite (k + 4) =
        (fibFinite (k + 3) ++ fibCore (k + 2)) ++ fibTail2 (k + 2) := by
      calc fibFinite (k + 4) = fibFinite (k + 3) ++ fibFinite (k + 2) := rfl
        _ = fibFinite (k + 3) ++ (fibCore (k + 2) ++ fibTail2 (k + 2)) := by rw [ih]
        _ = (fibFinite (k + 3) ++ fibCore (k + 2)) ++ fibTail2 (k + 2) :=
          (List.append_assoc _ _ _).symm
    have hcore : fibCore (k + 4) = fibFinite (k + 3) ++ fibCore (k + 2) := by
      change (fibFinite (k + 4)).dropLast.dropLast = _
      rw [hsplit]
      unfold fibTail2
      split_ifs <;> simp [List.dropLast_append_of_ne_nil]
    rw [hcore, htail, hsplit]

private theorem fibCore_add_two (k : ℕ) (hk : 2 ≤ k) :
    fibCore (k + 2) = fibFinite (k + 1) ++ fibCore k := by
  have h1 := fibFinite_eq_core_append_tail2 (k + 2) (by omega)
  have h2 := fibFinite_eq_core_append_tail2 k hk
  have htail : fibTail2 (k + 2) = fibTail2 k := by unfold fibTail2; simp
  have h3 : fibCore (k + 2) ++ fibTail2 k = (fibFinite (k + 1) ++ fibCore k) ++ fibTail2 k := by
    rw [← htail, ← h1]
    calc fibFinite (k + 2) = fibFinite (k + 1) ++ fibFinite k := rfl
      _ = fibFinite (k + 1) ++ (fibCore k ++ fibTail2 k) := by rw [h2]
      _ = (fibFinite (k + 1) ++ fibCore k) ++ fibTail2 k := (List.append_assoc _ _ _).symm
      _ = (fibFinite (k + 1) ++ fibCore k) ++ fibTail2 (k + 2) := by rw [htail]
  exact List.append_cancel_right h3

private theorem fibFinite_comm_core :
    ∀ k : ℕ, 2 ≤ k → fibFinite (k + 1) ++ fibCore k = fibFinite k ++ fibCore (k + 1)
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => rfl
  | k + 3, _ => by
    have ih := fibFinite_comm_core (k + 2) (by omega)
    rw [fibCore_add_two (k + 2) (by omega)]
    calc fibFinite (k + 4) ++ fibCore (k + 3)
        = (fibFinite (k + 3) ++ fibFinite (k + 2)) ++ fibCore (k + 3) := rfl
      _ = fibFinite (k + 3) ++ (fibFinite (k + 2) ++ fibCore (k + 3)) := List.append_assoc _ _ _
      _ = fibFinite (k + 3) ++ (fibFinite (k + 3) ++ fibCore (k + 2)) := by rw [ih]

private theorem fibCore_reverse : ∀ k : ℕ, 2 ≤ k → (fibCore k).reverse = fibCore k
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => rfl
  | 3, _ => rfl
  | k + 4, _ => by
    have ih1 := fibCore_reverse (k + 3) (by omega)
    have ih2 := fibCore_reverse (k + 2) (by omega)
    have htail_rev : (fibTail2 (k + 3)).reverse = fibTail2 (k + 2) := by
      unfold fibTail2
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
        simp [Nat.add_mod, hk]
    rw [fibCore_add_two (k + 2) (by omega)]
    conv_lhs => rw [fibFinite_eq_core_append_tail2 (k + 3) (by omega)]
    rw [List.append_assoc, List.reverse_append, List.reverse_append, ih1, ih2, htail_rev,
      ← fibFinite_eq_core_append_tail2 (k + 2) (by omega),
      ← fibFinite_comm_core (k + 2) (by omega)]

/-- Defining morphism fixed-point, prefix coherence, and near-commutativity of
`fibFinite`/`fibWord`. -/
theorem fibFinite_and_fibWord_spec :
    (∀ k : ℕ, 1 ≤ k →
      (fibFinite k).length = Nat.fib (k + 1) ∧
        wordSlice fibWord 0 (fibFinite k).length = fibFinite k) ∧
      (∀ k : ℕ,
        ((fibFinite k).flatMap fun b => if b then [false] else [false, true]) =
          fibFinite (k + 1)) ∧
      ∀ k : ℕ, 2 ≤ k →
        (fibFinite k).dropLast.dropLast.reverse = (fibFinite k).dropLast.dropLast := by
  refine ⟨fun k hk => ⟨fibFinite_length k, ?_⟩, fibMorph_fibFinite, fibCore_reverse⟩
  refine List.ext_getElem (by simp [wordSlice]) fun i hi₁ hi₂ => ?_
  rw [wordSlice_length] at hi₁
  rw [wordSlice_getElem fibWord 0 (fibFinite k).length i hi₁, zero_add]
  exact fibWord_eq_fibFinite_getElem hk hi₁

private def fibBlock (k : ℕ) (b : Bool) : List Bool :=
  if b then fibFinite k else fibFinite (k + 1)

private theorem fibFinite_add_eq_flatMap (k : ℕ) :
    ∀ r : ℕ, fibFinite (r + k) = (fibFinite r).flatMap (fibBlock k)
  | 0 => by simp [fibFinite, fibBlock]
  | 1 => by simp [fibFinite, fibBlock, Nat.add_comm]
  | r + 2 => by
    have h1 : r + 2 + k = (r + k) + 2 := by omega
    have h2 : r + 1 + k = (r + k) + 1 := by omega
    rw [h1, fibFinite, ← h2, fibFinite_add_eq_flatMap k (r + 1), fibFinite_add_eq_flatMap k r]
    simp [fibFinite, List.flatMap_append]

private theorem fibMorph_head_false :
    ∀ u : List Bool, u ≠ [] → ∃ t, fibMorph u = false :: t
  | [], h => absurd rfl h
  | true :: u', _ => ⟨fibMorph u', rfl⟩
  | false :: u', _ => ⟨true :: fibMorph u', rfl⟩

private theorem fibMorph_no_true_true : ∀ u : List Bool, ¬ ([true, true] <:+: fibMorph u)
  | [] => by rintro ⟨s, t, h⟩; have := congrArg List.length h; simp [fibMorph] at this
  | true :: u' => by
    rintro ⟨s, t, h⟩
    cases s with
    | nil => simp [fibMorph] at h
    | cons a s' =>
      have h' : s' ++ [true, true] ++ t = fibMorph u' := by
        have h1 : a :: (s' ++ [true, true] ++ t) = false :: fibMorph u' := by
          simpa [fibMorph, List.append_assoc] using h
        exact (List.cons.inj h1).right
      exact fibMorph_no_true_true u' ⟨s', t, h'⟩
  | false :: u' => by
    rintro ⟨s, t, h⟩
    cases s with
    | nil => simp [fibMorph] at h
    | cons a s' =>
      cases s' with
      | nil =>
        have h' : true :: t = fibMorph u' := by
          have h1 : a :: true :: true :: t = false :: true :: fibMorph u' := by
            simpa [fibMorph, List.append_assoc] using h
          exact (List.cons.inj (List.cons.inj h1).right).right
        cases u' with
        | nil => simp [fibMorph] at h'
        | cons b u'' =>
          obtain ⟨r, hr⟩ := fibMorph_head_false (b :: u'') (List.cons_ne_nil _ _)
          rw [hr] at h'; exact Bool.noConfusion (List.cons.inj h').left
      | cons b s'' =>
        have h' : s'' ++ [true, true] ++ t = fibMorph u' := by
          have : a :: b :: (s'' ++ [true, true] ++ t) = false :: true :: fibMorph u' := by
            simpa [fibMorph, List.append_assoc] using h
          exact (List.cons.inj (List.cons.inj this).right).right
        exact fibMorph_no_true_true u' ⟨s'', t, h'⟩

private theorem fibFinite_no_true_true : ∀ r : ℕ, ¬ ([true, true] <:+: fibFinite r)
  | 0 => by
    rintro ⟨s, t, h⟩
    have := congrArg List.length h
    simp [fibFinite] at this; omega
  | r + 1 => by rw [← fibMorph_fibFinite r]; exact fibMorph_no_true_true (fibFinite r)

private theorem infix_of_take_eq {α : Type u} {s u t target tail : List α}
    (hlen : s.length + u.length ≤ target.length) (h : s ++ u ++ t = target ++ tail) :
    u <:+: target := by
  refine ⟨s, t.take (target.length - (s ++ u).length), ?_⟩
  have htake := congrArg (List.take target.length) h
  rw [List.take_left, List.take_append,
    List.take_of_length_le (by simp; omega : (s ++ u).length ≤ target.length)] at htake
  exact htake

private theorem infix_flatMap_fibBlock {k : ℕ} {u : List Bool}
    (hu_lt : u.length < (fibFinite (k + 1)).length) :
    ∀ l : List Bool, ¬ ([true, true] <:+: l) → u <:+: l.flatMap (fibBlock k) →
      u <:+: fibFinite (k + 1) ++ fibFinite (k + 1) ∨
        u <:+: fibFinite (k + 1) ++ fibFinite k ++ fibFinite (k + 1) := by
  intro l
  induction l with
  | nil =>
    intro _ ⟨s, t, hst⟩
    have : u = [] := by simp at hst; exact hst.right.left
    subst this; exact Or.inl List.nil_infix
  | cons a l ih =>
    intro hntt hinf
    have hntt' : ¬ ([true, true] <:+: l) := fun ⟨s, t, h⟩ =>
      hntt ⟨a :: s, t, by simpa [List.append_assoc] using h⟩
    rcases hinf with ⟨s, t, hst⟩
    rw [List.flatMap_cons] at hst
    by_cases hs : (fibBlock k a).length ≤ s.length
    · have hdrop := congrArg (List.drop (fibBlock k a).length) hst
      rw [List.drop_left, List.append_assoc, List.drop_append_of_le_length hs] at hdrop
      exact ih hntt' ⟨s.drop (fibBlock k a).length, t, by simpa [List.append_assoc] using hdrop⟩
    · have hs_lt : s.length < (fibBlock k a).length := by omega
      cases a with
      | false =>
        have hbf : fibBlock k false = fibFinite (k + 1) := rfl
        rw [hbf] at hs_lt hst
        cases l with
        | nil =>
          left
          refine ⟨s, t ++ fibFinite (k + 1), ?_⟩
          rw [List.flatMap_nil, List.append_nil] at hst
          rw [← List.append_assoc, hst]
        | cons b l' =>
          cases b with
          | false =>
            left
            have h1 : s ++ u ++ t = (fibFinite (k + 1) ++ fibFinite (k + 1)) ++
                l'.flatMap (fibBlock k) := by
              rw [hst, List.flatMap_cons, hbf, List.append_assoc]
            exact infix_of_take_eq (by simp only [List.length_append]; omega) h1
          | true =>
            have hbt : fibBlock k true = fibFinite k := rfl
            cases l' with
            | nil =>
              right
              refine ⟨s, t ++ fibFinite (k + 1), ?_⟩
              rw [List.flatMap_cons, hbt, List.flatMap_nil, List.append_nil] at hst
              rw [← List.append_assoc, hst]
            | cons c l'' =>
              have hc : c = false := by
                cases c with
                | false => rfl
                | true => exfalso; exact hntt ⟨[false], l'', rfl⟩
              subst hc
              right
              have h1 : s ++ u ++ t =
                  (fibFinite (k + 1) ++ fibFinite k ++ fibFinite (k + 1)) ++
                    l''.flatMap (fibBlock k) := by
                rw [hst, List.flatMap_cons, hbt, List.flatMap_cons, hbf]
                simp only [List.append_assoc]
              exact infix_of_take_eq (by simp only [List.length_append]; omega) h1
      | true =>
        have hbt : fibBlock k true = fibFinite k := rfl
        have hbf : fibBlock k false = fibFinite (k + 1) := rfl
        rw [hbt] at hs_lt hst
        cases l with
        | nil =>
          right
          rw [List.flatMap_nil, List.append_nil] at hst
          refine ⟨fibFinite (k + 1) ++ s, t ++ fibFinite (k + 1), ?_⟩
          calc (fibFinite (k + 1) ++ s) ++ u ++ (t ++ fibFinite (k + 1))
              = fibFinite (k + 1) ++ (s ++ u ++ t) ++ fibFinite (k + 1) := by
                simp only [List.append_assoc]
            _ = fibFinite (k + 1) ++ fibFinite k ++ fibFinite (k + 1) := by rw [hst]
        | cons b l' =>
          have hb : b = false := by
            cases b with
            | false => rfl
            | true => exfalso; exact hntt ⟨[], l', rfl⟩
          subst hb
          right
          have h1 : s ++ u ++ t =
              (fibFinite k ++ fibFinite (k + 1)) ++ l'.flatMap (fibBlock k) := by
            rw [hst, List.flatMap_cons, hbf, List.append_assoc]
          have hinf2 : u <:+: fibFinite k ++ fibFinite (k + 1) :=
            infix_of_take_eq (by simp only [List.length_append]; omega) h1
          exact hinf2.trans ⟨fibFinite (k + 1), [], by simp [List.append_assoc]⟩

private theorem fibWord_factor_mem_fibFactors {n i : ℕ} :
    wordSlice fibWord i n ∈ fibFactors n := by
  set u := wordSlice fibWord i n
  have hu_len : u.length = n := wordSlice_length fibWord i n
  have hlen_big : i + n ≤ (fibFinite (i + n + 4)).length :=
    (lt_fibFinite_length_of_add_le (n := i + n) (m := i + n + 4) (by omega)).le
  have hu_in_big : u <:+: fibFinite (i + n + 4) := by
    have hu_eq : u = ((fibFinite (i + n + 4)).drop i).take n := by
      refine List.ext_getElem (by simp [u, wordSlice_length]; omega) fun j hj₁ hj₂ => ?_
      rw [hu_len] at hj₁
      simp only [u, wordSlice_getElem fibWord i n j hj₁, List.getElem_take, List.getElem_drop]
      exact fibWord_eq_fibFinite_getElem (by omega) (by omega)
    rw [hu_eq]
    exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  have hlt_fib : u.length < (fibFinite (n + 1)).length := by
    rw [hu_len]; exact lt_fibFinite_length_of_add_le le_rfl
  have hflat : fibFinite (i + n + 4) = (fibFinite (i + 4)).flatMap (fibBlock n) := by
    have : i + n + 4 = (i + 4) + n := by omega
    rw [this]; exact fibFinite_add_eq_flatMap n (i + 4)
  rw [hflat] at hu_in_big
  have hor :=
    infix_flatMap_fibBlock hlt_fib (fibFinite (i + 4)) (fibFinite_no_true_true _) hu_in_big
  have hu_in_win : u <:+: fibFinite (n + 4) := by
    have hwin : fibFinite (n + 4) =
        fibFinite (n + 1) ++ fibFinite n ++ fibFinite (n + 1) ++
          fibFinite (n + 1) ++ fibFinite n := by
      simp [fibFinite, List.append_assoc]
    rcases hor with ⟨s, t, hst⟩ | ⟨s, t, hst⟩
    · refine ⟨fibFinite (n + 1) ++ fibFinite n ++ s, t ++ fibFinite n, ?_⟩
      rw [hwin]
      have h1 := congrArg (fun x => fibFinite (n + 1) ++ fibFinite n ++ x ++ fibFinite n) hst
      simpa [List.append_assoc] using h1
    · refine ⟨s, t ++ fibFinite (n + 1) ++ fibFinite n, ?_⟩
      rw [hwin]
      have h1 := congrArg (fun x => x ++ fibFinite (n + 1) ++ fibFinite n) hst
      simpa [List.append_assoc] using h1
  rcases hu_in_win with ⟨s, t, hst⟩
  unfold fibFactors
  refine Finset.mem_image.mpr ⟨s.length, Finset.mem_range.mpr ?_, ?_⟩
  · have hlen := congrArg List.length hst
    simp only [List.length_append, hu_len] at hlen
    omega
  · rw [← hst, List.append_assoc, List.drop_left, ← hu_len, List.take_left]

private theorem mem_fibFactors_iff (n : ℕ) (u : List Bool) :
    u ∈ fibFactors n ↔ ∃ i : ℕ, wordSlice fibWord i n = u := by
  constructor
  · intro hu
    unfold fibFactors at hu
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    have hi_lt := Finset.mem_range.mp hi
    have hlen_ge : n ≤ (fibFinite (n + 4)).length :=
      (lt_fibFinite_length_of_add_le (n := n) (m := n + 4) (by omega)).le
    refine ⟨i, ?_⟩
    refine List.ext_getElem (by simp [wordSlice_length]; omega) fun j hj₁ hj₂ => ?_
    rw [wordSlice_length] at hj₁
    simp only [wordSlice_getElem fibWord i n j hj₁, List.getElem_take, List.getElem_drop]
    exact fibWord_eq_fibFinite_getElem (by omega) (by omega)
  · rintro ⟨i, rfl⟩
    exact fibWord_factor_mem_fibFactors

private theorem fibFactors_length {n : ℕ} {u : List Bool} (hu : u ∈ fibFactors n) :
    u.length = n := by
  obtain ⟨i, rfl⟩ := (mem_fibFactors_iff n u).mp hu
  exact wordSlice_length fibWord i n

private theorem fibWord_infix_fibFinite_mem {n m : ℕ} (hm : 1 ≤ m) {u : List Bool}
    (hlen : u.length = n) (hinf : u <:+: fibFinite m) : u ∈ fibFactors n := by
  rcases hinf with ⟨s, t, hst⟩
  refine (mem_fibFactors_iff n u).mpr ⟨s.length, ?_⟩
  refine List.ext_getElem (by rw [wordSlice_length, hlen]) fun j hj₁ hj₂ => ?_
  rw [wordSlice_length] at hj₁
  rw [wordSlice_getElem fibWord s.length n j hj₁]
  have hlt : s.length + j < (fibFinite m).length := by
    rw [← hst]; simp [hlen]; omega
  rw [fibWord_eq_fibFinite_getElem hm hlt]
  simp only [← hst, List.append_assoc, List.getElem_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem_append_left hj₂]

private theorem fibFactors_reverse {n : ℕ} {u : List Bool} (hu : u ∈ fibFactors n) :
    u.reverse ∈ fibFactors n := by
  unfold fibFactors at hu
  rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
  have hlen_eq : (((fibFinite (n + 4)).drop i).take n).length = n := by
    have hi_lt := Finset.mem_range.mp hi
    have hge : n ≤ (fibFinite (n + 4)).length :=
      (lt_fibFinite_length_of_add_le (n := n) (m := n + 4) (by omega)).le
    simp; omega
  have hinf4 : ((fibFinite (n + 4)).drop i).take n <:+: fibFinite (n + 4) :=
    (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  have hpref_core : fibFinite (n + 4) <+: fibCore (n + 6) := by
    rw [fibCore_add_two (n + 4) (by omega)]
    exact (fibFinite_prefix_succ (n + 4) (by omega)).trans ⟨fibCore (n + 4), rfl⟩
  have hinf_core : ((fibFinite (n + 4)).drop i).take n <:+: fibCore (n + 6) :=
    hinf4.trans hpref_core.isInfix
  have hrev_core : (((fibFinite (n + 4)).drop i).take n).reverse <:+: fibCore (n + 6) := by
    rw [← fibCore_reverse (n + 6) (by omega)]
    exact List.reverse_infix.mpr hinf_core
  have hrev_in : (((fibFinite (n + 4)).drop i).take n).reverse <:+: fibFinite (n + 6) := by
    rw [fibFinite_eq_core_append_tail2 (n + 6) (by omega)]
    exact hrev_core.trans (List.prefix_append _ _).isInfix
  exact fibWord_infix_fibFinite_mem (by omega) (by rw [List.length_reverse, hlen_eq]) hrev_in

private def fibDecode : List Bool → List Bool
  | [] => []
  | [false] => [true]
  | false :: true :: rest => false :: fibDecode rest
  | false :: false :: rest => true :: fibDecode (false :: rest)
  | true :: rest => fibDecode rest

private theorem fibDecode_fibMorph : ∀ v : List Bool, fibDecode (fibMorph v) = v
  | [] => rfl
  | false :: v' => by
    change fibDecode (false :: true :: fibMorph v') = false :: v'
    simp only [fibDecode, fibDecode_fibMorph v']
  | true :: v' => by
    cases v' with
    | nil => rfl
    | cons b v'' =>
      obtain ⟨t, ht⟩ := fibMorph_head_false (b :: v'') (List.cons_ne_nil _ _)
      change fibDecode (false :: fibMorph (b :: v'')) = true :: b :: v''
      rw [ht]
      simp only [fibDecode, ← ht, fibDecode_fibMorph (b :: v'')]

private theorem fibMorph_injective {u v : List Bool} (h : fibMorph u = fibMorph v) : u = v := by
  have := congrArg fibDecode h
  rwa [fibDecode_fibMorph, fibDecode_fibMorph] at this

private theorem fibMorph_pullback_prefix :
    ∀ (z r : List Bool), (r = [] ∨ r.head? = some false) →
      r ++ [false] <+: fibMorph z → ∃ v' : List Bool, v' <+: z ∧ fibMorph v' = r := by
  intro z
  induction z with
  | nil =>
    intro r _ ⟨t', ht'⟩
    have := congrArg List.length ht'; simp [fibMorph] at this
  | cons d z' ihz =>
    intro r hr ⟨t', ht'⟩
    cases r with
    | nil => exact ⟨[], List.nil_prefix, rfl⟩
    | cons x r' =>
      have hx : x = false := by
        rcases hr with h | h
        · exact absurd h (List.cons_ne_nil _ _)
        · simpa using h
      subst hx
      have hhead_of_pref : ∀ {s : List Bool}, s ++ [false] ++ t' = fibMorph z' →
          s = [] ∨ s.head? = some false := fun {s} hs => by
        cases s with
        | nil => exact Or.inl rfl
        | cons y s' =>
          cases z' with
          | nil => simp [fibMorph] at hs
          | cons e z'' =>
            obtain ⟨q, hq⟩ := fibMorph_head_false (e :: z'') (List.cons_ne_nil _ _)
            rw [hq] at hs
            exact Or.inr (by simp [(List.cons.inj hs).left])
      cases d with
      | true =>
        have ht'' : r' ++ [false] ++ t' = fibMorph z' := by
          have : false :: (r' ++ [false] ++ t') = false :: fibMorph z' := by
            simpa [fibMorph, List.append_assoc] using ht'
          exact (List.cons.inj this).right
        obtain ⟨v', hv', hfv'⟩ := ihz r' (hhead_of_pref ht'') ⟨t', ht''⟩
        exact ⟨true :: v', List.cons_prefix_cons.mpr ⟨rfl, hv'⟩, by
          change false :: fibMorph v' = false :: r'; rw [hfv']⟩
      | false =>
        cases r' with
        | nil =>
          simp [fibMorph] at ht'
        | cons y r'' =>
          have hy : y = true := by
            have : false :: y :: (r'' ++ [false] ++ t') = false :: true :: fibMorph z' := by
              simpa [fibMorph, List.append_assoc] using ht'
            exact (List.cons.inj (List.cons.inj this).right).left
          subst hy
          have ht'' : r'' ++ [false] ++ t' = fibMorph z' := by
            have : false :: true :: (r'' ++ [false] ++ t') = false :: true :: fibMorph z' := by
              simpa [fibMorph, List.append_assoc] using ht'
            exact (List.cons.inj (List.cons.inj this).right).right
          obtain ⟨v', hv', hfv'⟩ := ihz r'' (hhead_of_pref ht'') ⟨t', ht''⟩
          exact ⟨false :: v', List.cons_prefix_cons.mpr ⟨rfl, hv'⟩, by
            change false :: true :: fibMorph v' = false :: true :: r''; rw [hfv']⟩

private theorem fibMorph_pullback :
    ∀ (u w : List Bool), (w = [] ∨ w.head? = some false) →
      w ++ [false] <:+: fibMorph u → ∃ v : List Bool, v <:+: u ∧ fibMorph v = w := by
  intro u
  induction u with
  | nil =>
    intro w _ ⟨s, t, h⟩
    have := congrArg List.length h; simp [fibMorph] at this
  | cons c u' ih =>
    intro w hw ⟨s, t, hst⟩
    have hst' : s ++ w ++ [false] ++ t = fibMorph [c] ++ fibMorph u' := by
      simpa [fibMorph, List.append_assoc] using hst
    by_cases hs : (fibMorph [c]).length ≤ s.length
    · have hdrop := congrArg (List.drop (fibMorph [c]).length) hst'
      rw [List.drop_left, List.append_assoc, List.append_assoc,
        List.drop_append_of_le_length hs] at hdrop
      obtain ⟨v, hv, hfv⟩ := ih w hw ⟨s.drop (fibMorph [c]).length, t, by
        simpa [List.append_assoc] using hdrop⟩
      exact ⟨v, hv.trans (List.suffix_cons c u').isInfix, hfv⟩
    · cases w with
      | nil => exact ⟨[], List.nil_infix, rfl⟩
      | cons a w' =>
        have ha : a = false := by
          rcases hw with h | h
          · exact absurd h (List.cons_ne_nil _ _)
          · simpa using h
        subst ha
        cases s with
        | nil =>
          obtain ⟨v, hv, hfv⟩ := fibMorph_pullback_prefix (c :: u') (false :: w') (Or.inr rfl)
            ⟨t, by simpa [fibMorph, List.append_assoc] using hst'⟩
          exact ⟨v, hv.isInfix, hfv⟩
        | cons x s' =>
          cases c with
          | true => simp [fibMorph] at hs
          | false =>
            cases s' with
            | nil => simp [fibMorph, List.append_assoc] at hst'
            | cons _ _ => simp [fibMorph] at hs

private theorem wordSlice_prefix_fibCore {m r : ℕ} (hr : 2 ≤ r) (hcore : m ≤ (fibCore r).length) :
    wordSlice fibWord 0 m <+: fibCore r := by
  have hpref_F : fibCore r <+: fibFinite r := by
    rw [fibFinite_eq_core_append_tail2 r hr]; exact List.prefix_append _ _
  have hslice_F : wordSlice fibWord 0 m = (fibFinite r).take m := by
    refine List.ext_getElem (by rw [wordSlice_length, List.length_take, Nat.min_eq_left
      (hcore.trans hpref_F.length_le)]) fun j hj₁ hj₂ => ?_
    rw [wordSlice_length] at hj₁
    rw [wordSlice_getElem fibWord 0 m j hj₁, zero_add, List.getElem_take]
    exact fibWord_eq_fibFinite_getElem (by omega) (by have := hpref_F.length_le; omega)
  rw [hslice_F]
  rcases hpref_F with ⟨t, ht⟩
  rw [← ht, List.take_append_of_le_length hcore]
  exact List.take_prefix m (fibCore r)

private theorem fibMorph_prefix_special (m : ℕ) :
    fibMorph (wordSlice fibWord 0 m).reverse ++ [false] =
      (wordSlice fibWord 0 ((fibMorph (wordSlice fibWord 0 m).reverse).length + 1)).reverse := by
  set r := 2 * (m + 2)
  have hr_ge : 2 ≤ r := by omega
  have hr_even : r % 2 = 0 := by omega
  have hcore_len : m ≤ (fibCore r).length := by
    have h1 := fibFinite_eq_core_append_tail2 r hr_ge
    have hlen := congrArg List.length h1
    rw [List.length_append] at hlen
    have htlen : (fibTail2 r).length = 2 := by unfold fibTail2; split_ifs; rfl
    have hfib := lt_fibFinite_length_of_add_le (n := m + 2) (m := r) (by omega)
    omega
  have hpref_r : wordSlice fibWord 0 m <+: fibCore r := wordSlice_prefix_fibCore hr_ge hcore_len
  have hsuf_r : (wordSlice fibWord 0 m).reverse <:+ fibCore r := by
    rw [← fibCore_reverse r hr_ge]
    exact List.reverse_suffix.mpr hpref_r
  have hcore_succ : fibCore (r + 1) = fibMorph (fibCore r) ++ [false] := by
    have h1 : fibFinite (r + 1) = fibMorph (fibFinite r) := (fibMorph_fibFinite r).symm
    rw [fibFinite_eq_core_append_tail2 (r + 1) (by omega),
      fibFinite_eq_core_append_tail2 r hr_ge, fibMorph_append] at h1
    have htr : fibTail2 r = [false, true] := by unfold fibTail2; simp [hr_even]
    have htr1 : fibTail2 (r + 1) = [true, false] := by
      unfold fibTail2
      have hodd : (r + 1) % 2 ≠ 0 := by omega
      simp [hodd]
    rw [htr, htr1] at h1
    have hmt : fibMorph [false, true] = [false, true, false] := rfl
    rw [hmt] at h1
    have h2 : fibCore (r + 1) ++ [true, false] =
        (fibMorph (fibCore r) ++ [false]) ++ [true, false] := by
      simpa [List.append_assoc] using h1
    exact List.append_cancel_right h2
  rcases hsuf_r with ⟨pref, hpref⟩
  have hsuf_succ : fibMorph (wordSlice fibWord 0 m).reverse ++ [false] <:+ fibCore (r + 1) := by
    refine ⟨fibMorph pref, ?_⟩
    rw [hcore_succ, ← hpref, fibMorph_append, List.append_assoc]
  set L := (fibMorph (wordSlice fibWord 0 m).reverse).length + 1
  have hpref_succ : (fibMorph (wordSlice fibWord 0 m).reverse ++ [false]).reverse <+:
      fibCore (r + 1) := by
    rw [← fibCore_reverse (r + 1) (by omega)]
    exact List.reverse_prefix.mpr hsuf_succ
  have hpref_F1 : fibCore (r + 1) <+: fibFinite (r + 1) := by
    rw [fibFinite_eq_core_append_tail2 (r + 1) (by omega)]; exact List.prefix_append _ _
  have hpref_total : (fibMorph (wordSlice fibWord 0 m).reverse ++ [false]).reverse <+:
      fibFinite (r + 1) := hpref_succ.trans hpref_F1
  have hlen_rev : (fibMorph (wordSlice fibWord 0 m).reverse ++ [false]).reverse.length = L := by
    simp [L]
  have heq_slice : (fibMorph (wordSlice fibWord 0 m).reverse ++ [false]).reverse =
      wordSlice fibWord 0 L := by
    rcases hpref_total with ⟨t, ht⟩
    refine List.ext_getElem (by rw [hlen_rev, wordSlice_length]) fun j hj₁ hj₂ => ?_
    rw [wordSlice_length] at hj₂
    have hj_F : j < (fibFinite (r + 1)).length := by
      rw [← ht, List.length_append]; omega
    rw [wordSlice_getElem fibWord 0 L j hj₂, zero_add,
      fibWord_eq_fibFinite_getElem (by omega) hj_F]
    simp only [← ht, List.getElem_append_left hj₁]
  simpa using congrArg List.reverse heq_slice

private theorem wordSlice_fibWord_infix_fibFinite (i len m : ℕ) (hm : i + len + 1 ≤ m) :
    wordSlice fibWord i len <:+: fibFinite m := by
  have hlt : i + len ≤ (fibFinite m).length :=
    (lt_fibFinite_length_of_add_le (n := i + len) (m := m) hm).le
  have heq : wordSlice fibWord i len = ((fibFinite m).drop i).take len := by
    refine List.ext_getElem (by simp [wordSlice_length]; omega) fun j hj₁ hj₂ => ?_
    rw [wordSlice_length] at hj₁
    simp only [wordSlice_getElem fibWord i len j hj₁, List.getElem_take, List.getElem_drop]
    exact fibWord_eq_fibFinite_getElem (by omega) (by omega)
  rw [heq]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

private theorem fibWord_rightSpecial_iff (n : ℕ) (u : List Bool) (hu : u ∈ fibFactors n) :
    (u ++ [false] ∈ fibFactors (n + 1) ∧ u ++ [true] ∈ fibFactors (n + 1)) ↔
      u = (wordSlice fibWord 0 n).reverse := by
  have hu_len : u.length = n := fibFactors_length hu
  constructor
  · -- Strong induction on `n` for uniqueness of the right-special factor.
    revert u
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u hu hu_len ⟨huf, hut⟩
      cases n with
      | zero =>
        have : u = [] := List.eq_nil_of_length_eq_zero hu_len
        simp [this, wordSlice]
      | succ n' =>
        -- `u` ends in `false` (else `u ++ [true]` would contain `[true, true]`).
        have hu_ne : u ≠ [] := fun h => by simp [h] at hu_len
        have hlast_false : u.getLast hu_ne = false := by
          cases hlast : u.getLast hu_ne with
          | false => rfl
          | true =>
            exfalso
            obtain ⟨i, hi⟩ := (mem_fibFactors_iff (n' + 2) (u ++ [true])).mp hut
            have hinf_big : u ++ [true] <:+: fibFinite (i + n' + 6) := by
              rw [← hi]; exact wordSlice_fibWord_infix_fibFinite i (n' + 2) (i + n' + 6) (by omega)
            have htt : [true, true] <:+: u ++ [true] := by
              refine ⟨u.dropLast, [], ?_⟩
              have hdl := List.dropLast_append_getLast hu_ne
              rw [hlast] at hdl
              simpa [List.append_assoc] using congrArg (· ++ [true]) hdl
            exact fibFinite_no_true_true _ (htt.trans hinf_big)
        -- If `u` starts with `true`, prepend `false`; otherwise keep `u`.
        let w : List Bool := if u.head hu_ne = true then false :: u else u
        have hw_head : w.head? = some false := by
          dsimp only [w]
          cases h : u.head hu_ne with
          | true => simp
          | false => cases u with
            | nil => exact absurd rfl hu_ne
            | cons a u' => simp only [List.head_cons] at h; simp [h]
        have hw_ext : ∀ b : Bool, u ++ [b] ∈ fibFactors (n' + 2) →
            w ++ [b] ∈ fibFactors (w.length + 1) := by
          intro b hub
          dsimp only [w]
          split_ifs with hhead
          · obtain ⟨i, hi⟩ := (mem_fibFactors_iff (n' + 2) (u ++ [b])).mp hub
            have hi_pos : 1 ≤ i := by
              by_contra h0
              have hi0 : i = 0 := by omega
              subst hi0
              have h0get := congrArg (fun l : List Bool => l[0]?) hi
              have hfib0 : fibWord 0 = false := by decide
              cases u with
              | nil => exact absurd rfl hu_ne
              | cons a u' =>
                simp only [wordSlice, List.getElem?_map, List.getElem?_range (Nat.zero_lt_succ _),
                  Option.map_some, zero_add, hfib0, List.cons_append, List.getElem?_cons_zero,
                  Option.some.injEq] at h0get
                simp only [List.head_cons] at hhead
                rw [hhead] at h0get
                exact Bool.noConfusion h0get
            have hprev_false : fibWord (i - 1) = false := by
              cases hp : fibWord (i - 1) with
              | false => rfl
              | true =>
                exfalso
                have hfib_i : fibWord i = true := by
                  have h0get := congrArg (fun l : List Bool => l[0]?) hi
                  cases u with
                  | nil => exact absurd rfl hu_ne
                  | cons a u' =>
                    simp only [wordSlice, List.getElem?_map,
                      List.getElem?_range (Nat.zero_lt_succ _), Option.map_some, add_zero,
                      List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at h0get
                    simp only [List.head_cons] at hhead
                    exact h0get.trans hhead
                have h2 : wordSlice fibWord (i - 1) 2 = [true, true] := by
                  simp only [wordSlice, List.range_succ, List.range_zero, List.nil_append,
                    List.map_cons, List.map_nil, add_zero, hp,
                    show i - 1 + 1 = i by omega, hfib_i, List.singleton_append]
                have htt : [true, true] <:+: fibFinite (i + 4) := by
                  rw [← h2]; exact wordSlice_fibWord_infix_fibFinite (i - 1) 2 (i + 4) (by omega)
                exact fibFinite_no_true_true _ htt
            refine (mem_fibFactors_iff _ _).mpr ⟨i - 1, ?_⟩
            refine List.ext_getElem (by simp [wordSlice_length, hu_len]) fun j hj₁ hj₂ => ?_
            rw [wordSlice_length] at hj₁
            rw [wordSlice_getElem fibWord (i - 1) _ j hj₁]
            cases j with
            | zero => simpa using hprev_false
            | succ j' =>
              have hj'_lt : j' < n' + 2 := by simp [hu_len] at hj₂; omega
              have hj'_ub : j' < (u ++ [b]).length := by
                rw [List.length_append, List.length_singleton, hu_len]; omega
              have hget := congrArg (fun l : List Bool => l[j']?) hi
              simp only [wordSlice, List.getElem?_map, List.getElem?_range hj'_lt,
                Option.map_some, List.getElem?_eq_getElem hj'_ub] at hget
              have h1 := Option.some.inj hget
              simpa [show i - 1 + (j' + 1) = i + j' by omega] using h1
          · simpa [hu_len] using hub
        have hwf : w ++ [false] ∈ fibFactors (w.length + 1) := hw_ext false huf
        have hwt : w ++ [true] ∈ fibFactors (w.length + 1) := hw_ext true hut
        -- Also `w ++ [true, false]` occurs in `fibWord` (since `[true, true]` never occurs).
        have hwtf : w ++ [true, false] ∈ fibFactors (w.length + 2) := by
          obtain ⟨i, hi⟩ := (mem_fibFactors_iff _ _).mp hwt
          have hnext_false : fibWord (i + (w.length + 1)) = false := by
            cases hn : fibWord (i + (w.length + 1)) with
            | false => rfl
            | true =>
              exfalso
              have hprev : fibWord (i + w.length) = true := by
                have hget := congrArg (fun l : List Bool => l[w.length]?) hi
                simp only [wordSlice, List.getElem?_map,
                  List.getElem?_range (Nat.lt_succ_self w.length), Option.map_some,
                  List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hget
                exact Option.some.inj hget
              have h2 : wordSlice fibWord (i + w.length) 2 = [true, true] := by
                simp only [wordSlice, List.range_succ, List.range_zero, List.nil_append,
                  List.map_cons, List.map_nil, add_zero, hprev,
                  show i + w.length + 1 = i + (w.length + 1) by omega, hn, List.singleton_append]
              have htt : [true, true] <:+: fibFinite (i + w.length + 6) := by
                rw [← h2]
                exact wordSlice_fibWord_infix_fibFinite (i + w.length) 2 (i + w.length + 6)
                  (by omega)
              exact fibFinite_no_true_true _ htt
          refine (mem_fibFactors_iff _ _).mpr ⟨i, ?_⟩
          refine List.ext_getElem (by simp [wordSlice_length]) fun j hj₁ hj₂ => ?_
          rw [wordSlice_length] at hj₁
          rw [wordSlice_getElem fibWord i (w.length + 2) j hj₁]
          by_cases hj : j < w.length + 1
          · have hj_wt : j < (w ++ [true]).length := by
              rw [List.length_append, List.length_singleton]; omega
            have hget := congrArg (fun l : List Bool => l[j]?) hi
            simp only [wordSlice, List.getElem?_map, List.getElem?_range hj, Option.map_some,
              List.getElem?_eq_getElem hj_wt] at hget
            have h1 := Option.some.inj hget
            have h2 : (w ++ [true, false])[j] = (w ++ [true])[j]'hj_wt := by
              have hsplit : w ++ [true, false] = (w ++ [true]) ++ [false] := by simp
              simp only [hsplit, List.getElem_append_left hj_wt]
            rw [h2]; exact h1
          · have hj_eq : j = w.length + 1 := by omega
            subst hj_eq
            have hsplit : w ++ [true, false] = (w ++ [true]) ++ [false] := by simp
            have hlen_wt : (w ++ [true]).length = w.length + 1 := by simp
            have hle_wt : (w ++ [true]).length ≤ w.length + 1 := hlen_wt.le
            simp only [hsplit, List.getElem_append_right hle_wt, hlen_wt, Nat.sub_self,
              List.getElem_cons_zero]
            exact hnext_false
        -- Pull back `w` and `w ++ [true]` (each followed by `false`) under `fibMorph`.
        have hmem_to_fibMorph : ∀ {m : ℕ} {x : List Bool}, x ∈ fibFactors m →
            x <:+: fibMorph (fibFinite (m + 3)) := fun {m} {x} hx => by
          rw [fibMorph_fibFinite]
          unfold fibFactors at hx
          rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
          exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
        obtain ⟨v₁, hv₁_inf, hv₁_eq⟩ := fibMorph_pullback (fibFinite (w.length + 4)) w
          (Or.inr hw_head) (hmem_to_fibMorph hwf)
        obtain ⟨v₂, hv₂_inf, hv₂_eq⟩ := fibMorph_pullback (fibFinite (w.length + 5)) (w ++ [true])
          (Or.inr (by
            cases hw_eq : w with
            | nil => rw [hw_eq] at hw_head; simp at hw_head
            | cons a w' => rw [hw_eq] at hw_head; simpa using hw_head))
          (by simpa [List.append_assoc] using hmem_to_fibMorph hwtf)
        -- `w` ends in `false` (`w = w₀ ++ [false]`), so `v₁ = v ++ [true]` and `v₂ = v ++ [false]`!
        have hw_ne : w ≠ [] := by intro h; rw [h] at hw_head; simp at hw_head
        have hw_last : w.getLast hw_ne = false := by
          dsimp only [w]
          split_ifs with hhead
          · simp [List.getLast_cons hu_ne, hlast_false]
          · exact hlast_false
        set w₀ := w.dropLast
        have hw_split : w = w₀ ++ [false] := by
          have := List.dropLast_append_getLast hw_ne
          rw [hw_last] at this
          exact this.symm
        have hv₁_ne : v₁ ≠ [] := fun h => by rw [h] at hv₁_eq; exact hw_ne hv₁_eq.symm
        have hv₁_last : v₁.getLast hv₁_ne = true := by
          cases h : v₁.getLast hv₁_ne with
          | true => rfl
          | false =>
            exfalso
            have hdl := List.dropLast_append_getLast hv₁_ne
            rw [h] at hdl
            have h1 : fibMorph v₁ = fibMorph v₁.dropLast ++ [false, true] := by
              calc fibMorph v₁ = fibMorph (v₁.dropLast ++ [false]) := congrArg fibMorph hdl.symm
                _ = fibMorph v₁.dropLast ++ fibMorph [false] := fibMorph_append _ _
                _ = _ := rfl
            rw [hv₁_eq, hw_split] at h1
            have hlast1 := congrArg (fun l : List Bool => l.getLast?) h1
            simp [List.getLast?_append] at hlast1
        have hv₂_ne : v₂ ≠ [] := fun h => by
          rw [h] at hv₂_eq; exact List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil _ _)
            hv₂_eq.symm
        have hv₂_last : v₂.getLast hv₂_ne = false := by
          cases h : v₂.getLast hv₂_ne with
          | false => rfl
          | true =>
            exfalso
            have hdl := List.dropLast_append_getLast hv₂_ne
            rw [h] at hdl
            have h1 : fibMorph v₂ = fibMorph v₂.dropLast ++ [false] := by
              calc fibMorph v₂ = fibMorph (v₂.dropLast ++ [true]) := congrArg fibMorph hdl.symm
                _ = fibMorph v₂.dropLast ++ fibMorph [true] := fibMorph_append _ _
                _ = _ := rfl
            rw [hv₂_eq] at h1
            have hlast1 := congrArg (fun l : List Bool => l.getLast?) h1
            simp [List.getLast?_append] at hlast1
        set v := v₁.dropLast
        have hv₁_split : v₁ = v ++ [true] := by
          have := List.dropLast_append_getLast hv₁_ne
          rw [hv₁_last] at this
          exact this.symm
        have hfv_eq : fibMorph v = w₀ := by
          have h1 : fibMorph v ++ [false] = w₀ ++ [false] := by
            rw [← hw_split, ← hv₁_eq, hv₁_split, fibMorph_append]; rfl
          exact List.append_cancel_right h1
        have hv₂_split : v₂ = v ++ [false] := by
          have h2 : fibMorph v₂.dropLast ++ [false, true] = w₀ ++ [false, true] := by
            have hdl := List.dropLast_append_getLast hv₂_ne
            rw [hv₂_last] at hdl
            calc fibMorph v₂.dropLast ++ [false, true] =
                    fibMorph v₂.dropLast ++ fibMorph [false] := rfl
              _ = fibMorph (v₂.dropLast ++ [false]) := (fibMorph_append _ _).symm
              _ = fibMorph v₂ := congrArg fibMorph hdl
              _ = w ++ [true] := hv₂_eq
              _ = w₀ ++ [false, true] := by rw [hw_split, List.append_assoc]; rfl
          have hfv2 : fibMorph v₂.dropLast = w₀ := List.append_cancel_right h2
          have hveq : v₂.dropLast = v := fibMorph_injective (hfv2.trans hfv_eq.symm)
          have hdl := List.dropLast_append_getLast hv₂_ne
          rw [hv₂_last, hveq] at hdl
          exact hdl.symm
        -- Check `v.length < n' + 1`!
        have hv_lt : v.length < n' + 1 := by
          have hmorph_ge : ∀ z : List Bool, z.length ≤ (fibMorph z).length := fun z => by
            induction z with
            | nil => simp [fibMorph]
            | cons b z' ihz => cases b <;> simp [fibMorph] at ihz ⊢ <;> omega
          have h1 := hmorph_ge v
          rw [hfv_eq] at h1
          have hw0_len : w₀.length = w.length - 1 := List.length_dropLast
          dsimp only [w] at hw0_len
          split_ifs at hw0_len with hhead
          · -- `w = false :: u`, `w₀.length = n' + 1`, and `w₀` starts with `[false, true]`.
            have hv_has_false : ∃ z, v = false :: z := by
              cases hv_eq : v with
              | nil =>
                rw [hv_eq] at hfv_eq
                simp only [fibMorph, List.flatMap_nil] at hfv_eq
                have : w₀.length = 0 := by rw [← hfv_eq]; rfl
                simp only [List.length_cons, hu_len] at hw0_len
                omega
              | cons b z =>
                rw [hv_eq] at hfv_eq
                cases b with
                | false => exact ⟨z, rfl⟩
                | true =>
                  -- `w₀` starts with `false :: true`, unlike `fibMorph (true :: z)`.
                  exfalso
                  cases hu_eq : u with
                  | nil => exact absurd hu_eq hu_ne
                  | cons a u' =>
                    have ha_true : a = true := by simpa [hu_eq] using hhead
                    subst ha_true
                    have hw_val : w = false :: true :: u' := by
                      dsimp only [w]; simp only [hu_eq, List.head_cons, ↓reduceIte]
                    have hw0_eq : w₀ = false :: (true :: u').dropLast := by
                      dsimp only [w₀]
                      rw [hw_val, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
                    cases u' with
                    | nil =>
                      simp [hu_eq] at hlast_false
                    | cons b' u'' =>
                      have hw0_2 : w₀ = false :: true :: (b' :: u'').dropLast := by
                        simpa [List.dropLast_cons_of_ne_nil] using hw0_eq
                      cases z with
                      | nil =>
                        rw [hw0_2] at hfv_eq
                        have := congrArg List.length hfv_eq; simp [fibMorph] at this
                      | cons c z' =>
                        obtain ⟨r, hr⟩ := fibMorph_head_false (c :: z') (List.cons_ne_nil _ _)
                        have h2 : false :: false :: r = false :: true :: (b' :: u'').dropLast := by
                          calc false :: false :: r = fibMorph (true :: c :: z') := by
                                change _ = false :: fibMorph (c :: z'); rw [hr]
                            _ = w₀ := hfv_eq
                            _ = _ := hw0_2
                        exact Bool.noConfusion (List.cons.inj (List.cons.inj h2).right).left
            obtain ⟨z, hz⟩ := hv_has_false
            have h2 := hmorph_ge z
            have h3 : (fibMorph v).length = (fibMorph z).length + 2 := by
              have hf : fibMorph v = false :: true :: fibMorph z := by rw [hz]; rfl
              rw [hf]; simp only [List.length_cons]
            rw [hfv_eq] at h3
            simp only [List.length_cons, hu_len] at hw0_len
            rw [hz]; simp only [List.length_cons]; omega
          · simp only [hu_len] at hw0_len; omega
        -- Apply IH to `v`!
        have hv_f : v ++ [false] ∈ fibFactors (v.length + 1) :=
          fibWord_infix_fibFinite_mem (by omega) (by simp) (hv₂_split ▸ hv₂_inf)
        have hv_t : v ++ [true] ∈ fibFactors (v.length + 1) :=
          fibWord_infix_fibFinite_mem (by omega) (by simp) (hv₁_split ▸ hv₁_inf)
        have hv_mem : v ∈ fibFactors v.length := by
          obtain ⟨i, hi⟩ := (mem_fibFactors_iff (v.length + 1) (v ++ [false])).mp hv_f
          refine (mem_fibFactors_iff v.length v).mpr ⟨i, ?_⟩
          have htk := congrArg (List.take v.length) hi
          rw [wordSlice_take fibWord i v.length (v.length + 1) (by omega), List.take_left] at htk
          exact htk
        have hv_eq := ih v.length hv_lt v hv_mem rfl ⟨hv_f, hv_t⟩
        have hw_eq : w = (wordSlice fibWord 0 w.length).reverse := by
          have hspec := fibMorph_prefix_special v.length
          rw [← hv_eq, hfv_eq, ← hw_split] at hspec
          simpa [hw_split] using hspec
        -- Finally extract `u = (wordSlice fibWord 0 (n' + 1)).reverse` from `w`!
        dsimp only [w] at hw_eq
        split_ifs at hw_eq with hhead
        · have hstep : (wordSlice fibWord 0 (u.length + 1)).reverse =
              fibWord u.length :: (wordSlice fibWord 0 u.length).reverse := by
            have h1 : wordSlice fibWord 0 (u.length + 1) =
                wordSlice fibWord 0 u.length ++ [fibWord u.length] := by
              simp [wordSlice, List.range_succ]
            rw [h1, List.reverse_append]; simp
          simp only [List.length_cons] at hw_eq
          rw [hstep] at hw_eq
          rw [← hu_len]
          exact (List.cons.inj hw_eq).right
        · rwa [hu_len] at hw_eq
  · rintro rfl
    -- Show `(wordSlice fibWord 0 n).reverse` IS right-special via near-commutativity in `F_{m+3}`!
    set m := n + 2
    have hm_ge : 2 ≤ m := by omega
    have hcore_len : n ≤ (fibCore (m + 2)).length := by
      have h1 := fibFinite_eq_core_append_tail2 (m + 2) (by omega)
      have hlen := congrArg List.length h1
      rw [List.length_append] at hlen
      have htlen : (fibTail2 (m + 2)).length = 2 := by unfold fibTail2; split_ifs <;> rfl
      have hfib : n + 2 < (fibFinite (m + 2)).length :=
        lt_fibFinite_length_of_add_le (by omega)
      omega
    have hsuf_core : (wordSlice fibWord 0 n).reverse <:+ fibCore (m + 2) := by
      rw [← fibCore_reverse (m + 2) (by omega)]
      exact List.reverse_suffix.mpr (wordSlice_prefix_fibCore (by omega) hcore_len)
    have hinf1 : fibCore (m + 2) ++ fibTail2 m <:+: fibFinite (m + 3) := by
      have h1 : fibFinite (m + 2) = fibCore (m + 2) ++ fibTail2 m := by
        have ht : fibTail2 (m + 2) = fibTail2 m := by unfold fibTail2; simp
        rw [← ht]; exact fibFinite_eq_core_append_tail2 (m + 2) (by omega)
      rw [← h1]
      exact (fibFinite_prefix_succ (m + 2) (by omega)).isInfix
    have hinf2 : fibCore (m + 2) ++ fibTail2 (m + 1) <:+: fibFinite (m + 3) := by
      have h1 : fibFinite m ++ fibFinite (m + 1) = fibCore (m + 2) ++ fibTail2 (m + 1) := by
        rw [fibCore_add_two m hm_ge, fibFinite_comm_core m hm_ge, List.append_assoc,
          ← fibFinite_eq_core_append_tail2 (m + 1) (by omega)]
      rw [← h1]
      refine ⟨fibFinite (m + 1), [], ?_⟩
      simp [fibFinite, List.append_assoc]
    rcases hsuf_core with ⟨pref, hpref⟩
    have hmem_head : ∀ (t : List Bool) (b : Bool), t.head? = some b →
        fibCore (m + 2) ++ t <:+: fibFinite (m + 3) →
        (wordSlice fibWord 0 n).reverse ++ [b] ∈ fibFactors (n + 1) := by
      intro t b hb hinf
      cases t with
      | nil => simp at hb
      | cons b' t' =>
        simp only [List.head?_cons, Option.some.injEq] at hb
        subst b'
        have hinf' : (wordSlice fibWord 0 n).reverse ++ [b] <:+: fibFinite (m + 3) := by
          have hsub : (wordSlice fibWord 0 n).reverse ++ [b] <:+:
              fibCore (m + 2) ++ (b :: t') :=
            ⟨pref, t', by rw [← hpref]; simp [List.append_assoc]⟩
          exact hsub.trans hinf
        exact fibWord_infix_fibFinite_mem (by omega) (by simp [wordSlice_length]) hinf'
    have hhead_tail : ∀ r : ℕ, (fibTail2 r).head? = some (decide (r % 2 = 1)) := fun r => by
      unfold fibTail2
      rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;> simp [hr]
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · exact ⟨hmem_head _ false (by simpa [hm0] using hhead_tail m) hinf1,
        hmem_head _ true (by simpa [Nat.add_mod, hm0] using hhead_tail (m + 1)) hinf2⟩
    · exact ⟨hmem_head _ false (by simpa [Nat.add_mod, hm1] using hhead_tail (m + 1)) hinf2,
        hmem_head _ true (by simpa [hm1] using hhead_tail m) hinf1⟩

/-- **Fibonacci Sturmian complexity theorem (Morse–Hedlund 1940):** for every `n : ℕ` (including
`n = 0`), `fibFactors n` consists of the exact length-`n` factors of `fibWord`, is closed under
list reversal, has `(wordSlice fibWord 0 n).reverse` as its unique right-special factor, and has
exact cardinality `n + 1`. -/
theorem fibFactors_mem_and_card (n : ℕ) :
    (∀ u : List Bool, u ∈ fibFactors n ↔ ∃ i : ℕ, wordSlice fibWord i n = u) ∧
      (∀ u ∈ fibFactors n, u.reverse ∈ fibFactors n) ∧
      (∀ u ∈ fibFactors n,
        (u ++ [false] ∈ fibFactors (n + 1) ∧ u ++ [true] ∈ fibFactors (n + 1)) ↔
          u = (wordSlice fibWord 0 n).reverse) ∧
      (fibFactors n).card = n + 1 := by
  have hcard : ∀ m : ℕ, (fibFactors m).card = m + 1 := by
    intro m
    induction m with
    | zero =>
      have h0 : fibFactors 0 = {[]} := by
        ext u; rw [mem_fibFactors_iff 0 u, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ => by simpa [wordSlice] using h.symm,
          fun h => ⟨0, by simp [wordSlice, h]⟩⟩
      rw [h0, Finset.card_singleton]
    | succ m ih =>
      -- Partition `fibFactors (m + 1)` into `u ++ [false]` and `u ++ [true]`.
      let F0 := (fibFactors m).filter fun u => u ++ [false] ∈ fibFactors (m + 1)
      let F1 := (fibFactors m).filter fun u => u ++ [true] ∈ fibFactors (m + 1)
      have hcover : F0 ∪ F1 = fibFactors m := by
        ext u
        simp only [F0, F1, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
        · intro hu
          obtain ⟨i, rfl⟩ := (mem_fibFactors_iff m u).mp hu
          have hslice : wordSlice fibWord i m ++ [fibWord (i + m)] =
              wordSlice fibWord i (m + 1) := by
            simp [wordSlice, List.range_succ]
          have hmem : wordSlice fibWord i m ++ [fibWord (i + m)] ∈ fibFactors (m + 1) := by
            rw [hslice]; exact fibWord_factor_mem_fibFactors
          cases hb : fibWord (i + m) with
          | false => rw [hb] at hmem; exact Or.inl ⟨hu, hmem⟩
          | true => rw [hb] at hmem; exact Or.inr ⟨hu, hmem⟩
      have hinter : F0 ∩ F1 = {(wordSlice fibWord 0 m).reverse} := by
        ext u
        simp only [F0, F1, Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hu, hf⟩, ⟨_, ht⟩⟩
          exact (fibWord_rightSpecial_iff m u hu).mp ⟨hf, ht⟩
        · rintro rfl
          have hmem : (wordSlice fibWord 0 m).reverse ∈ fibFactors m :=
            fibFactors_reverse ((mem_fibFactors_iff m _).mpr ⟨0, rfl⟩)
          have hrs := (fibWord_rightSpecial_iff m _ hmem).mpr rfl
          exact ⟨⟨hmem, hrs.left⟩, ⟨hmem, hrs.right⟩⟩
      have hsum_card : F0.card + F1.card = (fibFactors m).card + 1 := by
        have h := Finset.card_union_add_card_inter F0 F1
        rw [hcover, hinter, Finset.card_singleton] at h
        omega
      have hbi : (fibFactors (m + 1)).card = F0.card + F1.card := by
        let G0 := F0.image (· ++ [false])
        let G1 := F1.image (· ++ [true])
        have hdisj : Disjoint G0 G1 := by
          rw [Finset.disjoint_left]
          intro x hx0 hx1
          rcases Finset.mem_image.mp hx0 with ⟨u, _, rfl⟩
          rcases Finset.mem_image.mp hx1 with ⟨v, _, hv⟩
          have hlast := congrArg List.getLast? hv
          simp [List.getLast?_append] at hlast
        have hunion : G0 ∪ G1 = fibFactors (m + 1) := by
          ext x
          simp only [G0, G1, F0, F1, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro (⟨u, ⟨_, h⟩, rfl⟩ | ⟨u, ⟨_, h⟩, rfl⟩) <;> exact h
          · intro hx
            obtain ⟨i, rfl⟩ := (mem_fibFactors_iff (m + 1) x).mp hx
            have hsplit : wordSlice fibWord i (m + 1) =
                wordSlice fibWord i m ++ [fibWord (i + m)] := by
              simp [wordSlice, List.range_succ]
            have hmem_m : wordSlice fibWord i m ∈ fibFactors m := fibWord_factor_mem_fibFactors
            cases hb : fibWord (i + m) with
            | false =>
              rw [hb] at hsplit
              exact Or.inl ⟨wordSlice fibWord i m, ⟨hmem_m, hsplit ▸ hx⟩, hsplit.symm⟩
            | true =>
              rw [hb] at hsplit
              exact Or.inr ⟨wordSlice fibWord i m, ⟨hmem_m, hsplit ▸ hx⟩, hsplit.symm⟩
        rw [← hunion, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => List.append_cancel_right h),
          Finset.card_image_of_injective _ (fun _ _ h => List.append_cancel_right h)]
      rw [hbi, hsum_card, ih]
  exact ⟨mem_fibFactors_iff n, fun _ => fibFactors_reverse, fibWord_rightSpecial_iff n, hcard n⟩

private theorem fibFactors_pal_ext_unique {n : ℕ} {p : List Bool} (hp : p ∈ fibFactors n)
    (hpal : p.reverse = p) :
    ∃! b : Bool, [b] ++ p ++ [b] ∈ fibFactors (n + 2) := by
  have hp_len : p.length = n := fibFactors_length hp
  -- First show `E(p) := {(a, b) | [a] ++ p ++ [b] ∈ fibFactors (n + 2)}` is nonempty.
  have hnonempty : ∃ a b : Bool, [a] ++ p ++ [b] ∈ fibFactors (n + 2) := by
    obtain ⟨i, hi⟩ := (mem_fibFactors_iff n p).mp hp
    -- Find an occurrence at index `j ≥ 1`: since `F_{m+3} = F_{m+2} ++ F_{m+1}` and `F_{m+1}`
    -- contains `p` (for `m = i + n + 4`), shifting by `(F_{m+2}).length ≥ 1` gives `j ≥ 1`!
    set m := i + n + 4
    have hlen_m : i + n ≤ (fibFinite (m + 1)).length := by
      have := lt_fibFinite_length_of_add_le (n := i + n) (m := m + 1) (by omega); omega
    have hF2_pos : 1 ≤ (fibFinite (m + 2)).length := by
      have := lt_fibFinite_length_of_add_le (n := 1) (m := m + 2) (by omega); omega
    set j := (fibFinite (m + 2)).length + i
    have hj_slice : wordSlice fibWord j n = p := by
      rw [← hi]
      refine wordSlice_ext fun t ht => ?_
      have hlt1 : i + t < (fibFinite (m + 1)).length := by omega
      have hlt2 : j + t < (fibFinite (m + 3)).length := by
        change (fibFinite (m + 2)).length + i + t <
          (fibFinite (m + 2) ++ fibFinite (m + 1)).length
        rw [List.length_append]; omega
      rw [fibWord_eq_fibFinite_getElem (m := m + 3) (by omega) hlt2,
        fibWord_eq_fibFinite_getElem (m := m + 1) (by omega) hlt1]
      have hlt2' : j + t < (fibFinite (m + 2) ++ fibFinite (m + 1)).length := hlt2
      have hstep : (fibFinite (m + 3))[j + t]'hlt2 =
          (fibFinite (m + 2) ++ fibFinite (m + 1))[j + t]'hlt2' := rfl
      rw [hstep, List.getElem_append_right (by omega)]
      congr 1; omega
    refine ⟨fibWord (j - 1), fibWord (j + n), (mem_fibFactors_iff (n + 2) _).mpr ⟨j - 1, ?_⟩⟩
    refine List.ext_getElem (by simp [wordSlice_length, hp_len]) fun t ht₁ ht₂ => ?_
    rw [wordSlice_length] at ht₁
    rw [wordSlice_getElem fibWord (j - 1) (n + 2) t ht₁]
    cases t with
    | zero => simp
    | succ t' =>
      by_cases ht' : t' < n
      · have h1 : ([fibWord (j - 1)] ++ p ++ [fibWord (j + n)])[t' + 1] = p[t']'(by omega) := by
          have hlt_a : t' + 1 < ([fibWord (j - 1)] ++ p).length := by simp [hp_len]; omega
          rw [List.getElem_append_left hlt_a,
            List.getElem_append_right (by simp : ([fibWord (j - 1)]).length ≤ t' + 1)]
          simp only [List.length_singleton, Nat.add_sub_cancel]
        rw [h1]
        have h2 := congrArg (fun l : List Bool => l[t']?) hj_slice
        simp only [wordSlice, List.getElem?_map, List.getElem?_range ht', Option.map_some,
          List.getElem?_eq_getElem (by omega : t' < p.length)] at h2
        simpa [show j - 1 + (t' + 1) = j + t' by omega] using Option.some.inj h2
      · have hteq : t' = n := by omega
        subst t'
        have h1 : ([fibWord (j - 1)] ++ p ++ [fibWord (j + n)])[n + 1] = fibWord (j + n) := by
          have hle_a : ([fibWord (j - 1)] ++ p).length ≤ n + 1 := by simp [hp_len]
          have hlen_a : ([fibWord (j - 1)] ++ p).length = n + 1 := by simp [hp_len]
          rw [List.getElem_append_right hle_a]
          simp only [hlen_a, Nat.sub_self, List.getElem_cons_zero]
        rw [h1, show j - 1 + (n + 1) = j + n by omega]
  have hrev_ext : ∀ a b : Bool, [a] ++ p ++ [b] ∈ fibFactors (n + 2) ↔
      [b] ++ p ++ [a] ∈ fibFactors (n + 2) := fun a b => by
    have hrev : ([a] ++ p ++ [b]).reverse = [b] ++ p ++ [a] := by
      simp [List.reverse_append, hpal]
    exact ⟨fun h => hrev ▸ fibFactors_reverse h, fun h => by
      have h' := fibFactors_reverse h
      rwa [List.reverse_append, List.reverse_append, hpal, List.reverse_singleton,
        List.reverse_singleton, ← List.append_assoc] at h'⟩
  have hdrop_right : ∀ a b : Bool, [a] ++ p ++ [b] ∈ fibFactors (n + 2) →
      p ++ [b] ∈ fibFactors (n + 1) := fun a b hab => by
    obtain ⟨i, hi⟩ := (mem_fibFactors_iff (n + 2) _).mp hab
    refine (mem_fibFactors_iff (n + 1) _).mpr ⟨i + 1, ?_⟩
    have hdrop := congrArg (List.drop 1) hi
    have hlhs : (wordSlice fibWord i (n + 2)).drop 1 = wordSlice fibWord (i + 1) (n + 1) := by
      refine List.ext_getElem (by simp [wordSlice_length]) fun j hj₁ hj₂ => ?_
      rw [wordSlice_length] at hj₂
      rw [List.getElem_drop, wordSlice_getElem fibWord i (n + 2) (1 + j) (by omega),
        wordSlice_getElem fibWord (i + 1) (n + 1) j hj₂]
      congr 1; omega
    simpa [hlhs] using hdrop
  by_cases hrs : p = (wordSlice fibWord 0 n).reverse
  · -- `p = s_n`: `s_n` is right-special, and left-specialness is unique.
    have hleft_spec : ∀ b : Bool,
        ([false] ++ p ++ [b] ∈ fibFactors (n + 2) ∧ [true] ++ p ++ [b] ∈ fibFactors (n + 2)) ↔
          b = fibWord n := by
      intro b
      have hmem_pb : p ++ [b] ∈ fibFactors (n + 1) := by
        have h := (fibWord_rightSpecial_iff n p hp).mpr hrs
        cases b with
        | false => exact h.left
        | true => exact h.right
      have hmem_rev : [b] ++ p ∈ fibFactors (n + 1) := by
        have h := fibFactors_reverse hmem_pb
        simpa [List.reverse_append, hpal] using h
      have hiff_b : ([false] ++ p ++ [b] ∈ fibFactors (n + 2) ∧
          [true] ++ p ++ [b] ∈ fibFactors (n + 2)) ↔
          ([b] ++ p) ++ [false] ∈ fibFactors (n + 2) ∧
            ([b] ++ p) ++ [true] ∈ fibFactors (n + 2) := by
        constructor
        · rintro ⟨h0, h1⟩
          exact ⟨(hrev_ext false b).mp h0, (hrev_ext true b).mp h1⟩
        · rintro ⟨h0, h1⟩
          exact ⟨(hrev_ext false b).mpr h0, (hrev_ext true b).mpr h1⟩
      rw [hiff_b, fibWord_rightSpecial_iff (n + 1) ([b] ++ p) hmem_rev]
      have hs1 : (wordSlice fibWord 0 (n + 1)).reverse =
          [fibWord n] ++ (wordSlice fibWord 0 n).reverse := by
        have h1 : wordSlice fibWord 0 (n + 1) = wordSlice fibWord 0 n ++ [fibWord n] := by
          simp [wordSlice, List.range_succ]
        rw [h1, List.reverse_append]; simp
      rw [hs1, ← hrs]
      simp
    -- At `b₀ := fibWord n`, both left-extensions of `p ++ [b₀]` occur, while `!b₀` fails.
    set b₀ := fibWord n
    have hboth := (hleft_spec b₀).mpr rfl
    have hdiag_b0 : [b₀] ++ p ++ [b₀] ∈ fibFactors (n + 2) := by
      cases hb0 : b₀ with
      | false => rw [hb0] at hboth; exact hboth.left
      | true => rw [hb0] at hboth; exact hboth.right
    have hoff : [b₀] ++ p ++ [!b₀] ∈ fibFactors (n + 2) := by
      rw [hrev_ext]
      cases hb0 : b₀ with
      | false => rw [hb0] at hboth; exact hboth.right
      | true => rw [hb0] at hboth; exact hboth.left
    have hnot_other : ¬ ([!b₀] ++ p ++ [!b₀] ∈ fibFactors (n + 2)) := by
      intro hbad
      have hne : (!b₀) = b₀ := (hleft_spec (!b₀)).mp (by
        cases hb0 : b₀ with
        | false => rw [hb0] at hoff hbad; exact ⟨hoff, hbad⟩
        | true => rw [hb0] at hoff hbad; exact ⟨hbad, hoff⟩)
      cases hb0 : b₀ <;> rw [hb0] at hne <;> exact Bool.noConfusion hne
    refine ⟨b₀, hdiag_b0, fun b hb => ?_⟩
    by_contra hne
    have hb_eq : b = !b₀ := by
      cases b <;> cases hb0 : b₀ <;> first | exact absurd hb0.symm hne | rfl
    exact hnot_other (hb_eq ▸ hb)
  · -- `p ≠ s_n`: `p` is NOT right-special, so `p ++ [b]` is valid for a UNIQUE `b₀`.
    -- By reversal, `[a] ++ p` is valid only for `a = b₀`, so `E(p) = {(b₀, b₀)}`!
    obtain ⟨a₀, b₀, hab₀⟩ := hnonempty
    have hpb₀ : p ++ [b₀] ∈ fibFactors (n + 1) := hdrop_right a₀ b₀ hab₀
    have hnot_other : ¬ (p ++ [!b₀] ∈ fibFactors (n + 1)) := by
      intro hbad
      have hpair : p ++ [false] ∈ fibFactors (n + 1) ∧ p ++ [true] ∈ fibFactors (n + 1) := by
        cases b₀ with
        | false => exact ⟨hpb₀, hbad⟩
        | true => exact ⟨hbad, hpb₀⟩
      exact hrs ((fibWord_rightSpecial_iff n p hp).mp hpair)
    have ha_eq : a₀ = b₀ := by
      by_contra hne
      have ha_not : a₀ = !b₀ := by
        cases a₀ <;> cases b₀ <;> first | exact absurd rfl hne | rfl
      have h1 := hdrop_right b₀ a₀ ((hrev_ext a₀ b₀).mp hab₀)
      rw [ha_not] at h1
      exact hnot_other h1
    subst a₀
    refine ⟨b₀, hab₀, fun b hb => ?_⟩
    by_contra hne
    have hb_not : b = !b₀ := by
      cases b <;> cases b₀ <;> first | exact absurd rfl hne | rfl
    rw [hb_not] at hb
    exact hnot_other (hdrop_right (!b₀) (!b₀) hb)

/-- **Droubay–Pirillo palindrome theorem for the Fibonacci word (Droubay–Pirillo 1999):** for every
`n : ℕ` (including `n = 0`, where `[]` is the unique palindrome), `fibFactors n` contains `1`
palindrome when `n` is even and `2` palindromes when `n` is odd. -/
theorem fibFactors_palindrome_card (n : ℕ) :
    ((fibFactors n).filter fun u => u.reverse = u).card = if n % 2 = 0 then 1 else 2 := by
  have hstep : ∀ m : ℕ,
      ((fibFactors (m + 2)).filter fun u => u.reverse = u).card =
        ((fibFactors m).filter fun u => u.reverse = u).card := by
    intro m
    refine Finset.card_bij (fun u _ => u.tail.dropLast) ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu_mem, hu_pal⟩
      have hu_len : u.length = m + 2 := fibFactors_length hu_mem
      obtain ⟨i, hi⟩ := (mem_fibFactors_iff (m + 2) u).mp hu_mem
      have hmid_eq : u.tail.dropLast = wordSlice fibWord (i + 1) m := by
        refine List.ext_getElem (by simp [wordSlice_length, hu_len]) fun j hj₁ hj₂ => ?_
        rw [wordSlice_length] at hj₂
        rw [wordSlice_getElem fibWord (i + 1) m j hj₂]
        have h1 : u.tail.dropLast[j] = u[j + 1]'(by omega) := by
          rw [List.getElem_dropLast, List.getElem_tail]
        rw [h1]
        have h2 := congrArg (fun l : List Bool => l[j + 1]?) hi
        simp only [wordSlice, List.getElem?_map,
          List.getElem?_range (by omega : j + 1 < m + 2), Option.map_some,
          List.getElem?_eq_getElem (by omega : j + 1 < u.length)] at h2
        simpa [show i + 1 + j = i + (j + 1) by omega] using (Option.some.inj h2).symm
      have hmid_mem : u.tail.dropLast ∈ fibFactors m :=
        (mem_fibFactors_iff m _).mpr ⟨i + 1, hmid_eq.symm⟩
      have hmid_pal : u.tail.dropLast.reverse = u.tail.dropLast := by
        have hu_ne : u ≠ [] := fun h => by simp [h] at hu_len
        have hsplit : u = [u.head hu_ne] ++ u.tail.dropLast ++ [u.getLast hu_ne] := by
          cases u with
          | nil => exact absurd rfl hu_ne
          | cons a t =>
            have ht_ne : t ≠ [] := fun h => by simp [h] at hu_len
            simpa [List.getLast_cons ht_ne] using congrArg (a :: ·)
              (List.dropLast_append_getLast ht_ne).symm
        have hrev : u.reverse = [u.getLast hu_ne] ++ u.tail.dropLast.reverse ++ [u.head hu_ne] := by
          conv_lhs => rw [hsplit]
          simp [List.reverse_append]
        rw [hu_pal] at hrev
        have hEq : [u.head hu_ne] ++ u.tail.dropLast ++ [u.getLast hu_ne] =
            [u.getLast hu_ne] ++ u.tail.dropLast.reverse ++ [u.head hu_ne] :=
          hsplit.symm.trans hrev
        have hEq' : u.head hu_ne = u.getLast hu_ne ∧
            u.tail.dropLast = u.tail.dropLast.reverse ∧ u.getLast hu_ne = u.head hu_ne := by
          simpa using hEq
        exact hEq'.right.left.symm
      exact Finset.mem_filter.mpr ⟨hmid_mem, hmid_pal⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      rcases Finset.mem_filter.mp hu₁ with ⟨hu1_mem, hu1_pal⟩
      rcases Finset.mem_filter.mp hu₂ with ⟨hu2_mem, hu2_pal⟩
      have hdecomp : ∀ u : List Bool, u ∈ fibFactors (m + 2) → u.reverse = u →
          ∃ b : Bool, u = [b] ++ u.tail.dropLast ++ [b] := by
        intro u hum hup
        have hlen : u.length = m + 2 := fibFactors_length hum
        cases u with
        | nil => simp at hlen
        | cons a t =>
          have ht_ne : t ≠ [] := fun h => by simp [h] at hlen
          have hdl := List.dropLast_append_getLast ht_ne
          have ha_eq : t.getLast ht_ne = a := by
            have h1 := congrArg List.head? hup
            have hrev : (a :: t).reverse = t.getLast ht_ne :: (t.dropLast.reverse ++ [a]) := by
              conv_lhs => rw [← hdl]
              simp [List.reverse_append]
            rw [hrev] at h1; simpa using h1
          exact ⟨a, by rw [← ha_eq]; simpa using congrArg (a :: ·) hdl.symm⟩
      obtain ⟨b₁, hb₁⟩ := hdecomp u₁ hu1_mem hu1_pal
      obtain ⟨b₂, hb₂⟩ := hdecomp u₂ hu2_mem hu2_pal
      let p := u₁.tail.dropLast
      have hb1_p : u₁ = [b₁] ++ p ++ [b₁] := hb₁
      have hb2_p : u₂ = [b₂] ++ p ++ [b₂] := by rwa [← heq] at hb₂
      have hp_mem : p ∈ fibFactors m := by
        obtain ⟨i, hi⟩ := (mem_fibFactors_iff (m + 2) u₁).mp hu1_mem
        refine (mem_fibFactors_iff m _).mpr ⟨i + 1, ?_⟩
        refine List.ext_getElem (by simp [p, wordSlice_length, fibFactors_length hu1_mem])
          fun j hj₁ hj₂ => ?_
        rw [wordSlice_length] at hj₁
        rw [wordSlice_getElem fibWord (i + 1) m j hj₁]
        dsimp only [p]
        rw [List.getElem_dropLast, List.getElem_tail]
        have hj1_u1 : j + 1 < u₁.length := by rw [fibFactors_length hu1_mem]; omega
        have h2 := congrArg (fun l : List Bool => l[j + 1]?) hi
        simp only [wordSlice, List.getElem?_map, List.getElem?_range (by omega : j + 1 < m + 2),
          Option.map_some, List.getElem?_eq_getElem hj1_u1] at h2
        simpa [show i + 1 + j = i + (j + 1) by omega] using Option.some.inj h2
      have hp_pal : p.reverse = p := by
        have hrev := congrArg List.reverse hb1_p
        rw [hu1_pal] at hrev
        have hEq : [b₁] ++ p ++ [b₁] = ([b₁] ++ p ++ [b₁]).reverse := hb1_p.symm.trans hrev
        simp only [List.reverse_append, List.singleton_append, List.reverse_cons] at hEq
        exact (List.append_cancel_right (List.cons.inj hEq).right).symm
      obtain ⟨b₀, _, huniq⟩ := fibFactors_pal_ext_unique hp_mem hp_pal
      have hb1_mem : [b₁] ++ p ++ [b₁] ∈ fibFactors (m + 2) := hb1_p ▸ hu1_mem
      have hb2_mem : [b₂] ++ p ++ [b₂] ∈ fibFactors (m + 2) := hb2_p ▸ hu2_mem
      have hb1_eq : b₁ = b₀ := huniq b₁ hb1_mem
      have hb2_eq : b₂ = b₀ := huniq b₂ hb2_mem
      rw [hb1_p, hb2_p, hb1_eq, hb2_eq]
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_mem, hp_pal⟩
      obtain ⟨b, hb_mem, _⟩ := fibFactors_pal_ext_unique hp_mem hp_pal
      refine ⟨[b] ++ p ++ [b], Finset.mem_filter.mpr ⟨hb_mem, ?_⟩, ?_⟩
      · simp [List.reverse_append, hp_pal]
      · simp
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      have h0 : (fibFactors 0).filter (fun u => u.reverse = u) = {[]} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_singleton, mem_fibFactors_iff]
        exact ⟨fun ⟨⟨_, h⟩, _⟩ => by simpa [wordSlice] using h.symm,
          fun h => ⟨⟨0, by simp [wordSlice, h]⟩, by simp [h]⟩⟩
      rw [h0]; decide
    | 1 =>
      have h1 : (fibFactors 1).filter (fun u => u.reverse = u) = {[false], [true]} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hu, _⟩
          have hlen := fibFactors_length hu
          match u with
          | [b] => cases b <;> simp
          | [] | _ :: _ :: _ => simp at hlen
        · rintro (rfl | rfl)
          · exact ⟨(mem_fibFactors_iff 1 _).mpr ⟨0, by decide⟩, rfl⟩
          · exact ⟨(mem_fibFactors_iff 1 _).mpr ⟨1, by decide⟩, rfl⟩
      rw [h1]; decide
    | m + 2 =>
      rw [hstep m, ih m (by omega)]
      simp

private theorem isInfWordFactor_wordPow_of_isEventuallyPeriodic {α : Type u} {w : ℕ → α}
    (hw : IsEventuallyPeriodic w) (k : ℕ) :
    ∃ u : List α, u ≠ [] ∧ IsInfWordFactor w (wordPow u k) := by
  rcases hw with ⟨N, p, hp, hper⟩
  have hper_mul : ∀ (m t : ℕ), N ≤ t → w (t + m * p) = w t := by
    intro m
    induction m with
    | zero => intro t _; simp
    | succ m ih =>
      intro t ht
      rw [show t + (m + 1) * p = (t + m * p) + p by ring, hper _ (by omega), ih t ht]
  let u := wordSlice w N p
  have hu_len : u.length = p := wordSlice_length w N p
  have hu_ne : u ≠ [] := fun h => by
    have := congrArg List.length h; rw [hu_len, List.length_nil] at this; omega
  refine ⟨u, hu_ne, N, ?_⟩
  have hpow_len : ∀ m : ℕ, (wordPow u m).length = m * p := fun m => by
    simp [wordPow, hu_len]
  have hpow_get : ∀ (m j : ℕ) (hj : j < (wordPow u m).length),
      (wordPow u m)[j]'hj = u[j % p]'(by rw [hu_len]; exact Nat.mod_lt j (by omega)) := by
    intro m
    induction m with
    | zero => intro j hj; simp [wordPow] at hj
    | succ m ih =>
      intro j hj
      have hsplit : wordPow u (m + 1) = u ++ wordPow u m := by
        simp [wordPow, List.replicate_succ]
      have hj' : j < (u ++ wordPow u m).length := by rwa [← hsplit]
      have h1 : (wordPow u (m + 1))[j]'hj = (u ++ wordPow u m)[j]'hj' := by simp [hsplit]
      rw [h1]
      by_cases hlt : j < p
      · rw [List.getElem_append_left (by omega : j < u.length)]
        congr 1; exact (Nat.mod_eq_of_lt hlt).symm
      · rw [List.getElem_append_right (by omega : u.length ≤ j)]
        rw [ih (j - u.length) (by rw [List.length_append] at hj'; omega)]
        congr 1
        have heq : j = p + (j - u.length) := by omega
        conv_rhs => rw [heq, Nat.add_mod_left]
  refine List.ext_getElem (by simp only [wordSlice_length]) fun j hj₁ hj₂ => ?_
  rw [wordSlice_length] at hj₁
  rw [wordSlice_getElem w N _ j hj₁, hpow_get k j hj₂]
  have hj_mod : j % p < p := Nat.mod_lt j (by omega)
  have hj_div : N + j = (N + j % p) + (j / p) * p := by
    have := Nat.div_add_mod j p; rw [Nat.mul_comm] at this; omega
  rw [hj_div, hper_mul (j / p) (N + j % p) (by omega)]
  exact (wordSlice_getElem w N p (j % p) hj_mod).symm

/-- **Aperiodicity and strict `1`-balance of `fibWord` (Morse–Hedlund 1940):** `fibWord` is not
eventually periodic (and so are `thueMorse` and `thueTernary`), and any two length-`n` factors of
`fibWord` differ in their `true`-counts (and `false`-counts) by at most `1`. -/
theorem fibWord_not_eventuallyPeriodic_and_balanced :
    ¬ IsEventuallyPeriodic fibWord ∧
      ¬ IsEventuallyPeriodic thueMorse ∧
      ¬ IsEventuallyPeriodic thueTernary ∧
      ∀ (n : ℕ) {u v : List Bool}, u ∈ fibFactors n → v ∈ fibFactors n →
        u.count true ≤ v.count true + 1 ∧ u.count false ≤ v.count false + 1 := by
  have hfib_aper : ¬ IsEventuallyPeriodic fibWord := by
    intro hper
    obtain ⟨n, S, hScard, hSmem⟩ := (morse_hedlund_eventuallyPeriodic_iff fibWord).left.mp hper
    have hsub : fibFactors n ⊆ S := by
      intro u hu
      obtain ⟨i, rfl⟩ := (mem_fibFactors_iff n u).mp hu
      exact hSmem i
    have hcard := (fibFactors_mem_and_card n).right.right.right
    have hle := Finset.card_le_card hsub
    omega
  have htm_aper : ¬ IsEventuallyPeriodic thueMorse := fun hper => by
    obtain ⟨u, hune, hfac⟩ := isInfWordFactor_wordPow_of_isEventuallyPeriodic hper 3
    have hcube : wordPow u 3 = u ++ u ++ u := by simp [wordPow, List.append_assoc]
    exact thueMorse_overlapFree_and_cubeFree.right u hune (hcube ▸ hfac)
  have htt_aper : ¬ IsEventuallyPeriodic thueTernary := fun hper => by
    obtain ⟨u, hune, hfac⟩ := isInfWordFactor_wordPow_of_isEventuallyPeriodic hper 2
    have hsq : wordPow u 2 = u ++ u := by simp [wordPow]
    exact thueTernary_surjective_and_squareFree.right u hune (hsq ▸ hfac)
  -- Strict `1`-balance of `fibFactors n` by minimal-length counterexample!
  have hbal_true : ∀ n : ℕ, ∀ u v : List Bool, u ∈ fibFactors n → v ∈ fibFactors n →
      u.count true ≤ v.count true + 1 := by
    by_contra hbad
    push Not at hbad
    let P : ℕ → Prop := fun n => ∃ u v : List Bool, u ∈ fibFactors n ∧ v ∈ fibFactors n ∧
      v.count true + 2 ≤ u.count true
    let _ : DecidablePred P := fun _ => Classical.dec _
    have hex : ∃ n, P n := by
      rcases hbad with ⟨n, u, v, hu, hv, hlt⟩
      exact ⟨n, u, v, hu, hv, by omega⟩
    let n₀ := Nat.find hex
    have hn₀ : P n₀ := Nat.find_spec hex
    have hmin : ∀ m < n₀, ¬ P m := fun m hm => Nat.find_min hex hm
    rcases hn₀ with ⟨u, v, hu, hv, hcnt⟩
    have hulen : u.length = n₀ := fibFactors_length hu
    have hvlen : v.length = n₀ := fibFactors_length hv
    have hge2 : 2 ≤ n₀ := by
      have : u.count true ≤ u.length := List.count_le_length
      omega
    -- Helper: subfactors of `fibFactors n₀` are in `fibFactors m`.
    have hsub_mem : ∀ {x : List Bool} {m : ℕ}, x ∈ fibFactors n₀ → ∀ {y : List Bool},
        y <:+: x → y.length = m → y ∈ fibFactors m := by
      intro x m hx y hy hylen
      obtain ⟨i, rfl⟩ := (mem_fibFactors_iff n₀ x).mp hx
      rcases hy with ⟨s, t, hst⟩
      refine (mem_fibFactors_iff m y).mpr ⟨i + s.length, ?_⟩
      refine List.ext_getElem (by rw [wordSlice_length, hylen]) fun j hj₁ hj₂ => ?_
      rw [wordSlice_length] at hj₁
      rw [wordSlice_getElem fibWord (i + s.length) m j hj₁]
      have hlt : s.length + j < n₀ := by
        have := congrArg List.length hst
        simp only [List.length_append, wordSlice_length, hylen] at this
        omega
      have hget := congrArg (fun l : List Bool => l[s.length + j]?) hst
      simp only [wordSlice, List.getElem?_map, List.getElem?_range hlt, Option.map_some,
        List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left (by omega : j < y.length),
        List.getElem?_eq_getElem (by omega : j < y.length)] at hget
      simpa [Nat.add_assoc] using (Option.some.inj hget).symm
    -- Minimality forces `u = true :: p ++ [true]` and `v = false :: q ++ [false]`.
    cases u with
    | nil => simp at hulen; omega
    | cons ua u' =>
      cases v with
      | nil => simp at hvlen; omega
      | cons va v' =>
        have hhead : ua = true ∧ va = false := by
          by_contra hne
          have h1 : u'.count true ≥ v'.count true + 2 := by
            simp only [List.count_cons] at hcnt
            cases ua <;> cases va <;> simp at hcnt hne ⊢ <;> omega
          exact hmin (n₀ - 1) (by omega) ⟨u', v',
            hsub_mem hu (List.suffix_cons ua u').isInfix (by simp at hulen; omega),
            hsub_mem hv (List.suffix_cons va v').isInfix (by simp at hvlen; omega), h1⟩
        rcases hhead with ⟨rfl, rfl⟩
        have hu'_ne : u' ≠ [] := fun h => by simp [h] at hulen; omega
        have hv'_ne : v' ≠ [] := fun h => by simp [h] at hvlen; omega
        set p := u'.dropLast
        set q := v'.dropLast
        set ub := u'.getLast hu'_ne
        set vb := v'.getLast hv'_ne
        have hu'_eq : u' = p ++ [ub] := (List.dropLast_append_getLast hu'_ne).symm
        have hv'_eq : v' = q ++ [vb] := (List.dropLast_append_getLast hv'_ne).symm
        have hlast : ub = true ∧ vb = false := by
          by_contra hne
          have h1 : (true :: p).count true ≥ (false :: q).count true + 2 := by
            rw [hu'_eq, hv'_eq] at hcnt
            simp only [List.count_cons, List.count_append, List.count_nil] at hcnt ⊢
            cases hub : ub <;> cases hvb : vb <;> rw [hub, hvb] at hcnt hne <;>
              simp at hcnt hne ⊢ <;> omega
          exact hmin (n₀ - 1) (by omega) ⟨true :: p, false :: q,
            hsub_mem hu ⟨[], [ub], by simp [hu'_eq]⟩
              (by simp [p]; simp at hulen; omega),
            hsub_mem hv ⟨[], [vb], by simp [hv'_eq]⟩
              (by simp [q]; simp at hvlen; omega), h1⟩
        rcases hlast with ⟨hub, hvb⟩
        rw [hub] at hu'_eq; rw [hvb] at hv'_eq
        have hp_len : p.length = n₀ - 2 := by simp [p]; simp at hulen; omega
        have hq_len : q.length = n₀ - 2 := by simp [q]; simp at hvlen; omega
        have hcnt_pq : q.count true ≤ p.count true := by
          rw [hu'_eq, hv'_eq] at hcnt
          simp only [List.count_cons, List.count_append, List.count_nil,
            beq_self_eq_true, ↓reduceIte] at hcnt
          omega
        by_cases hpq : p = q
        · -- `p = q`: both `[true] ++ p ++ [true]` and `[false] ++ p ++ [false]` occur.
          rw [← hpq] at hv'_eq
          have hp_mem : p ∈ fibFactors (n₀ - 2) :=
            hsub_mem hu ⟨[true], [true], by simp [hu'_eq]⟩ hp_len
          have hpt : p ++ [true] ∈ fibFactors (n₀ - 2 + 1) :=
            hsub_mem hu ⟨[true], [], by simp [hu'_eq]⟩ (by simp [hp_len])
          have hpf : p ++ [false] ∈ fibFactors (n₀ - 2 + 1) :=
            hsub_mem hv ⟨[false], [], by simp [hv'_eq]⟩ (by simp [hp_len])
          have hp_eq := (fibWord_rightSpecial_iff (n₀ - 2) p hp_mem).mp ⟨hpf, hpt⟩
          have htp : [true] ++ p ∈ fibFactors (n₀ - 2 + 1) :=
            hsub_mem hu ⟨[], [true], by simp [hu'_eq]⟩ (by simp [hp_len])
          have hfp : [false] ++ p ∈ fibFactors (n₀ - 2 + 1) :=
            hsub_mem hv ⟨[], [false], by simp [hv'_eq]⟩ (by simp [hp_len])
          have hrev_t : p.reverse ++ [true] ∈ fibFactors (n₀ - 2 + 1) := by
            simpa [List.reverse_append] using fibFactors_reverse htp
          have hrev_f : p.reverse ++ [false] ∈ fibFactors (n₀ - 2 + 1) := by
            simpa [List.reverse_append] using fibFactors_reverse hfp
          have hprev_eq := (fibWord_rightSpecial_iff (n₀ - 2) p.reverse
            (fibFactors_reverse hp_mem)).mp ⟨hrev_f, hrev_t⟩
          have hpal : p.reverse = p := hprev_eq.trans hp_eq.symm
          obtain ⟨b₀, _, huniq⟩ := fibFactors_pal_ext_unique hp_mem hpal
          have htrue_mem : [true] ++ p ++ [true] ∈ fibFactors (n₀ - 2 + 2) := by
            have : n₀ - 2 + 2 = n₀ := by omega
            rw [this]; simpa [hu'_eq] using hu
          have hfalse_mem : [false] ++ p ++ [false] ∈ fibFactors (n₀ - 2 + 2) := by
            have : n₀ - 2 + 2 = n₀ := by omega
            rw [this]; simpa [hv'_eq] using hv
          have h1 := huniq true htrue_mem
          have h2 := huniq false hfalse_mem
          exact Bool.noConfusion (h1.trans h2.symm)
        · -- `p ≠ q`: split at first mismatch index `j < n₀ - 2`.
          have hex_mis : ∃ j : ℕ, ∃ hj : j < n₀ - 2,
              p[j]'(by omega) ≠ q[j]'(by omega) := by
            by_contra hall
            push Not at hall
            exact hpq (List.ext_getElem (hp_len.trans hq_len.symm) fun j hj₁ hj₂ =>
              hall j (by omega))
          let _ : DecidablePred
              (fun j : ℕ => ∃ hj : j < n₀ - 2, p[j]'(by omega) ≠ q[j]'(by omega)) :=
            fun _ => Classical.dec _
          let j := Nat.find hex_mis
          have ⟨hj_lt, hmis⟩ := Nat.find_spec hex_mis
          have hpref_eq : p.take j = q.take j := by
            refine List.ext_getElem (by simp [hp_len, hq_len]) fun t ht₁ ht₂ => ?_
            have ht_lt : t < j := by simp [hp_len] at ht₁; omega
            have hnot := Nat.find_min hex_mis ht_lt
            push Not at hnot
            simpa using hnot (by omega)
          set r := p.take j
          set p' := p.drop (j + 1)
          set q' := q.drop (j + 1)
          set a := p[j]'(by omega)
          set b := q[j]'(by omega)
          have hp_sp : p = r ++ [a] ++ p' := by
            have h1 : p = p.take j ++ p.drop j := (List.take_append_drop j p).symm
            have h2 : p.drop j = a :: p' := List.drop_eq_getElem_cons (by omega)
            rw [h1, h2]; simp [r]
          have hq_sp : q = r ++ [b] ++ q' := by
            have h1 : q = q.take j ++ q.drop j := (List.take_append_drop j q).symm
            have h2 : q.drop j = b :: q' := List.drop_eq_getElem_cons (by omega)
            rw [h1, h2, ← hpref_eq]; simp [r]
          have hmis_ab : a ≠ b := hmis
          cases ha : a with
          | true =>
            have hb : b = false := by
              cases hb' : b with
              | false => rfl
              | true => exact absurd (ha.trans hb'.symm) hmis_ab
            -- Prefix `[true] ++ r ++ [true]` vs `[false] ++ r ++ [false]` has length `j + 2 < n₀`!
            have hr_len : r.length = j := by simp [r, hp_len]; omega
            refine hmin (j + 2) (by omega) ⟨[true] ++ r ++ [true], [false] ++ r ++ [false],
              hsub_mem hu ⟨[], p' ++ [true], by simp [hu'_eq, hp_sp, ha, List.append_assoc]⟩
                (by simp [hr_len]),
              hsub_mem hv ⟨[], q' ++ [false], by simp [hv'_eq, hq_sp, hb, List.append_assoc]⟩
                (by simp [hr_len]), ?_⟩
            simp [List.count_append]
          | false =>
            have hb : b = true := by
              cases hb' : b with
              | true => rfl
              | false => exact absurd (ha.trans hb'.symm) hmis_ab
            -- Suffix `p' ++ [true]` vs `q' ++ [false]` has length `< n₀` and count gap ≥ 2.
            have hp'_len : p'.length = n₀ - 2 - (j + 1) := by simp [p', hp_len]
            have hq'_len : q'.length = n₀ - 2 - (j + 1) := by simp [q', hq_len]
            have hcnt' : q'.count true + 1 ≤ p'.count true := by
              rw [hp_sp, hq_sp, ha, hb] at hcnt_pq
              simp [List.count_append] at hcnt_pq
              omega
            refine hmin (n₀ - 2 - j) (by omega) ⟨p' ++ [true], q' ++ [false],
              hsub_mem hu ⟨[true] ++ r ++ [false], [],
                by simp [hu'_eq, hp_sp, ha, List.append_assoc]⟩ (by simp [hp'_len]; omega),
              hsub_mem hv ⟨[false] ++ r ++ [true], [],
                by simp [hv'_eq, hq_sp, hb, List.append_assoc]⟩ (by simp [hq'_len]; omega), ?_⟩
            simp [List.count_append]; omega
  refine ⟨hfib_aper, htm_aper, htt_aper, fun n u v hu hv => ?_⟩
  have htrue := hbal_true n u v hu hv
  have hsum : ∀ x : List Bool, x.count true + x.count false = x.length := fun x => by
    induction x with
    | nil => rfl
    | cons b t ih => cases b <;> simp <;> omega
  have h1 := hbal_true n v u hv hu
  have hsu := hsum u; have hsv := hsum v
  rw [fibFactors_length hu] at hsu; rw [fibFactors_length hv] at hsv
  exact ⟨htrue, by omega⟩

/-! ### 4. Shirshov's Word-Unavoidability Theorem -/

/-- A word `w : List α` is **`ℓ`-divided** in the sense of Shirshov (1957) if it splits into `ℓ`
nonempty blocks `vs : Fin ℓ → List α` such that `w` is strictly lexicographically greater than
every nontrivial block permutation `(List.ofFn (vs ∘ σ)).flatten` (`σ ≠ 1`). -/
@[expose] def IsShirshovDivided {α : Type u} [LinearOrder α] (ℓ : ℕ) (w : List α) : Prop :=
  ∃ vs : Fin ℓ → List α,
    (∀ i : Fin ℓ, vs i ≠ []) ∧
      w = (List.ofFn vs).flatten ∧
      ∀ σ : Equiv.Perm (Fin ℓ), σ ≠ 1 → List.Lex (· < ·) ((List.ofFn (vs ∘ σ)).flatten) w

/-- Computable decidability of `IsShirshovDivided`. -/
instance instDecidableIsShirshovDivided {α : Type u} [LinearOrder α] (ℓ : ℕ) (w : List α) :
    Decidable (IsShirshovDivided ℓ w) := by
  match ℓ with
  | 0 =>
    exact decidable_of_iff (w = [])
      ⟨fun hw => ⟨Fin.elim0, fun i => Fin.elim0 i, by simp [hw], fun σ hσ =>
          absurd (Subsingleton.elim σ 1) hσ⟩,
       fun ⟨vs, _, hflat, _⟩ => by simpa [List.ofFn_zero] using hflat⟩
  | 1 =>
    exact decidable_of_iff (w ≠ [])
      ⟨fun hw => ⟨fun _ => w, fun _ => hw, by simp, fun σ hσ =>
          absurd (Subsingleton.elim σ 1) hσ⟩,
       fun ⟨vs, hne, hflat, _⟩ => by simpa [hflat] using hne 0⟩
  | ℓ' + 2 =>
    if hw : ℓ' + 2 ≤ w.length then
      let cutP (c : Fin (ℓ' + 1) → Fin (w.length - 1)) (i : Fin (ℓ' + 2)) : List α :=
        let lo : ℕ := if h : i.val = 0 then 0 else 1 + (c ⟨i.val - 1, by omega⟩).val
        let hi : ℕ := if h : i.val + 1 < ℓ' + 2 then 1 + (c ⟨i.val, by omega⟩).val else w.length
        (w.drop lo).take (hi - lo)
      refine decidable_of_iff
        (∃ c : Fin (ℓ' + 1) → Fin (w.length - 1),
          (∀ i j : Fin (ℓ' + 1), i < j → c i < c j) ∧
          ∀ σ : Equiv.Perm (Fin (ℓ' + 2)), σ ≠ 1 →
            List.Lex (· < ·) ((List.ofFn (cutP c ∘ σ)).flatten) w) ?_
      constructor
      · rintro ⟨c, hc, hlex⟩
        have hlo_lt_hi : ∀ i : Fin (ℓ' + 2),
            (if h : i.val = 0 then 0 else 1 + (c ⟨i.val - 1, by omega⟩).val) <
            (if h : i.val + 1 < ℓ' + 2 then 1 + (c ⟨i.val, by omega⟩).val else w.length) := by
          intro i
          by_cases h0 : i.val = 0
          · have h1 : 0 + 1 < ℓ' + 2 := by omega
            simp only [h0, h1, ↓reduceDIte]; omega
          · by_cases h1 : i.val + 1 < ℓ' + 2
            · simp only [h0, h1, ↓reduceDIte]
              have hlt : (⟨i.val - 1, by omega⟩ : Fin (ℓ' + 1)) < ⟨i.val, by omega⟩ :=
                Fin.lt_def.mpr (by dsimp only; omega)
              exact Nat.add_lt_add_left (hc _ _ hlt) 1
            · simp only [h0, h1, ↓reduceDIte]
              have := (c ⟨i.val - 1, by omega⟩).isLt; omega
        have hhi_le : ∀ i : Fin (ℓ' + 2),
            (if h : i.val + 1 < ℓ' + 2 then 1 + (c ⟨i.val, by omega⟩).val else w.length) ≤
              w.length := by
          intro i; split_ifs with h1
          · have := (c ⟨i.val, by omega⟩).isLt; omega
          · exact le_rfl
        have hne : ∀ i : Fin (ℓ' + 2), cutP c i ≠ [] := fun i heq => by
          have hlen := congrArg List.length heq
          dsimp only [cutP] at hlen
          simp only [List.length_take, List.length_drop, List.length_nil] at hlen
          have h1 := hlo_lt_hi i; have h2 := hhi_le i; omega
        have hflat : (List.ofFn (cutP c)).flatten = w := by
          have hpref : ∀ m : ℕ, (hm : m ≤ ℓ' + 2) →
              ((List.ofFn (cutP c)).take m).flatten =
                w.take (if h : m = 0 then 0
                  else if h' : m < ℓ' + 2 then 1 + (c ⟨m - 1, by omega⟩).val else w.length) := by
            intro m
            induction m with
            | zero => intro _; simp
            | succ m ih =>
              intro hm
              have htake_succ : (List.ofFn (cutP c)).take (m + 1) =
                  (List.ofFn (cutP c)).take m ++ [cutP c ⟨m, by omega⟩] := by
                rw [List.take_succ_eq_append_getElem (by rw [List.length_ofFn]; omega),
                  List.getElem_ofFn]
              rw [htake_succ, List.flatten_append, List.flatten_singleton, ih (by omega)]
              set lo := if h : m = 0 then 0 else 1 + (c ⟨m - 1, by omega⟩).val
              set hi := if h : m + 1 < ℓ' + 2 then 1 + (c ⟨m, by omega⟩).val else w.length
              have h1 : (if h : m = 0 then 0
                  else if h' : m < ℓ' + 2 then 1 + (c ⟨m - 1, by omega⟩).val
                  else w.length) = lo := by
                dsimp only [lo]; split_ifs with h0 h'
                · rfl
                · rfl
                · omega
              have h2 : (if h : m + 1 = 0 then 0
                  else if h' : m + 1 < ℓ' + 2 then 1 + (c ⟨m + 1 - 1, by omega⟩).val
                  else w.length) = hi := by
                dsimp only [hi]
                have hne0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
                simp only [hne0, ↓reduceDIte]
                split_ifs with hlt
                · congr 2
                · rfl
              rw [h1, h2]
              have hlt : lo < hi := hlo_lt_hi ⟨m, by omega⟩
              have hpiece : cutP c ⟨m, by omega⟩ = (w.drop lo).take (hi - lo) := rfl
              rw [hpiece]
              have hsplit : w.take hi = w.take lo ++ (w.drop lo).take (hi - lo) := by
                have : hi = lo + (hi - lo) := by omega
                conv_lhs => rw [this, List.take_add]
              exact hsplit.symm
          have hfull := hpref (ℓ' + 2) le_rfl
          rw [List.take_of_length_le (by rw [List.length_ofFn])] at hfull
          rw [hfull]
          have hnot0 : ℓ' + 2 ≠ 0 := by omega
          simp only [hnot0, lt_irrefl, ↓reduceDIte, List.take_length]
        exact ⟨cutP c, hne, hflat.symm, hlex⟩
      · rintro ⟨vs, hne, hflat, hlex⟩
        have hlen_pos : ∀ i : Fin (ℓ' + 2), 1 ≤ (vs i).length := fun i =>
          Nat.pos_of_ne_zero fun h => hne i (List.eq_nil_of_length_eq_zero h)
        let psum : ℕ → ℕ := fun m => ((List.ofFn vs).take m).flatten.length
        have hpsum_zero : psum 0 = 0 := rfl
        have hpsum_succ : ∀ m : ℕ, (hm : m < ℓ' + 2) →
            psum (m + 1) = psum m + (vs ⟨m, hm⟩).length := fun m hm => by
          dsimp only [psum]
          rw [List.take_succ_eq_append_getElem (by rw [List.length_ofFn]; exact hm),
            List.getElem_ofFn, List.flatten_append, List.flatten_singleton, List.length_append]
        have hpsum_full : psum (ℓ' + 2) = w.length := by
          dsimp only [psum]
          rw [List.take_of_length_le (by rw [List.length_ofFn]), hflat]
        have hpsum_strict : ∀ b : ℕ, b ≤ ℓ' + 2 → ∀ a : ℕ, a < b → psum a < psum b := by
          intro b
          induction b with
          | zero => intro _ a ha; omega
          | succ m ih =>
            intro hm a ha
            have hs := hpsum_succ m (by omega)
            have hp := hlen_pos ⟨m, by omega⟩
            by_cases ham : a = m
            · subst ham; omega
            · have := ih (by omega) a (by omega); omega
        let c : Fin (ℓ' + 1) → Fin (w.length - 1) := fun j =>
          ⟨psum (j.val + 1) - 1, by
            have h1 := hpsum_strict (j.val + 1) (by omega) 0 (by omega)
            have h2 := hpsum_strict (ℓ' + 2) le_rfl (j.val + 1) (by omega)
            rw [hpsum_zero] at h1; rw [hpsum_full] at h2; omega⟩
        have hc_strict : ∀ i j : Fin (ℓ' + 1), i < j → c i < c j := fun i j hij => by
          have h1 := hpsum_strict (j.val + 1) (by omega) (i.val + 1) (Nat.add_lt_add_right hij 1)
          have h0 := hpsum_strict (i.val + 1) (by omega) 0 (by omega)
          rw [hpsum_zero] at h0
          exact Fin.lt_def.mpr (by dsimp only [c]; omega)
        have hcut_eq : cutP c = vs := by
          funext i
          have hlo_eq : (if h : i.val = 0 then 0 else 1 + (c ⟨i.val - 1, by omega⟩).val) =
              psum i.val := by
            split_ifs with h0
            · rw [h0, hpsum_zero]
            · have hp0 := hpsum_strict i.val (by omega) 0 (by omega)
              rw [hpsum_zero] at hp0
              dsimp only [c]
              rw [show i.val - 1 + 1 = i.val by omega]; omega
          have hhi_eq : (if h : i.val + 1 < ℓ' + 2 then 1 + (c ⟨i.val, by omega⟩).val
              else w.length) = psum (i.val + 1) := by
            split_ifs with h1
            · have hp0 := hpsum_strict (i.val + 1) (by omega) 0 (by omega)
              rw [hpsum_zero] at hp0; dsimp only [c]; omega
            · have hi_eq : i.val + 1 = ℓ' + 2 := by omega
              rw [hi_eq, hpsum_full]
          dsimp only [cutP]
          rw [hlo_eq, hhi_eq, hpsum_succ i.val i.isLt, Nat.add_sub_cancel_left]
          have hw_split : w = ((List.ofFn vs).take i.val).flatten ++ vs i ++
              ((List.ofFn vs).drop (i.val + 1)).flatten := by
            have h1 : List.ofFn vs = (List.ofFn vs).take i.val ++ [vs i] ++
                (List.ofFn vs).drop (i.val + 1) := by
              have h2 := List.take_append_drop i.val (List.ofFn vs)
              have h3 : (List.ofFn vs).drop i.val = vs i :: (List.ofFn vs).drop (i.val + 1) := by
                rw [List.drop_eq_getElem_cons (by rw [List.length_ofFn]; exact i.isLt),
                  List.getElem_ofFn]
              conv_lhs => rw [← h2, h3]
              simp only [List.append_assoc, List.singleton_append]
            conv_lhs => rw [hflat, h1, List.flatten_append, List.flatten_append,
              List.flatten_singleton]
          conv_lhs => rw [hw_split]
          dsimp only [psum]
          rw [List.append_assoc, List.drop_left, List.take_left]
        exact ⟨c, hc_strict, hcut_eq ▸ hlex⟩
    else
      refine isFalse ?_
      rintro ⟨vs, hne, rfl, _⟩
      have hlen_ge : ∀ (n : ℕ) (f : Fin n → List α), (∀ i, f i ≠ []) →
          n ≤ ((List.ofFn f).flatten).length := by
        intro n
        induction n with
        | zero => intro _ _; exact Nat.zero_le _
        | succ n ih =>
          intro f hf
          rw [List.ofFn_succ, List.flatten_cons, List.length_append]
          have h0 : 1 ≤ (f 0).length :=
            Nat.pos_of_ne_zero fun h => hf 0 (List.eq_nil_of_length_eq_zero h)
          have htail := ih (fun i => f i.succ) (fun i => hf i.succ)
          omega
      have := hlen_ge (ℓ' + 2) vs hne
      omega

private theorem list_flatMap_flatten {α β : Type u} (f : α → List β) (L : List (List α)) :
    L.flatten.flatMap f = (L.map (List.flatMap f)).flatten := by
  induction L with
  | nil => rfl
  | cons a rest ih => simp only [List.flatten_cons, List.flatMap_append, List.map_cons, ih]

private theorem map_ofFn_succ_eq_cons {r k' : ℕ} (y : Fin (r + 1) → Fin (k' + 1)) :
    (List.ofFn y).map Fin.succ =
      Fin.succ (y ⟨0, Nat.zero_lt_succ r⟩) :: ((List.ofFn y).map Fin.succ).tail := by
  rw [List.ofFn_succ, List.map_cons, List.tail_cons]
  rfl

private theorem isInfWordFactor_of_infix_wordSlice {α : Type u} {w : ℕ → α} {N : ℕ}
    {v : List α} (hinf : v <:+: wordSlice w 0 N) : IsInfWordFactor w v := by
  rcases hinf with ⟨s, t, hst⟩
  refine ⟨s.length, ?_⟩
  refine List.ext_getElem (by simp [wordSlice_length]) fun j hj₁ hj₂ => ?_
  rw [wordSlice_length] at hj₁
  rw [wordSlice_getElem w s.length _ j hj₁]
  have hlt : s.length + j < N := by
    have := congrArg List.length hst
    simp only [List.length_append, wordSlice_length] at this
    omega
  have hget := congrArg (fun l : List α => l[s.length + j]?) hst
  have hj_lt : j < v.length := by omega
  simp only [wordSlice, List.getElem?_map, List.getElem?_range hlt, Option.map_some, zero_add,
    List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj_lt, List.getElem?_eq_getElem hj_lt] at hget
  exact (Option.some.inj hget).symm

/-- Primitive-recursive inner step for `shirshovThreshold`, recursing lexicographically on
`(ℓ - 1, k - 1)` via the prefix-free zero-headed token alphabet of cardinality
`K = (p - 1) * ∑ r ∈ Finset.Icc 1 (d - 1), (k - 1) ^ r`. -/
@[expose] def shirshovStep (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | ℓ' + 1, k' =>
    let prev := shirshovStep p ℓ'
    Nat.rec p (fun k'' d =>
      let K := (p - 1) * ∑ r ∈ Finset.Icc 1 (d - 1), (k'' + 1) ^ r
      let t := prev (K - 1)
      2 * d + (p + d) * t + p) k'

/-- Explicit computable Shirshov unavoidability threshold for alphabet size `k`, power exponent `p`,
and division order `ℓ` (equals `1` for `p ≤ 1` or `ℓ ≤ 1`, `p` for `k = 1`, `10` for `(2, 2, 2)`,
`14` for `(2, 2, 3)`, `15` for `(2, 3, 2)`, and `34` for `(3, 2, 2)`). -/
@[expose] def shirshovThreshold (k p ℓ : ℕ) : ℕ :=
  if p ≤ 1 ∨ ℓ ≤ 1 then 1 else shirshovStep p (ℓ - 1) (k - 1)

private theorem shirshovStep_ge_one (p ℓ' k' : ℕ) (hp : 1 ≤ p) : 1 ≤ shirshovStep p ℓ' k' := by
  cases ℓ' with
  | zero => exact le_rfl
  | succ ℓ'' =>
    cases k' with
    | zero => exact hp
    | succ k'' =>
      change 1 ≤ 2 * _ + _ + p
      omega

private theorem shirshovStep_ge_p (p ℓ' k' : ℕ) : p ≤ shirshovStep p (ℓ' + 1) k' := by
  cases k' with
  | zero => exact le_rfl
  | succ k'' =>
    change p ≤ 2 * _ + _ + p
    omega

private theorem wordPow_length {α : Type u} (u : List α) (p : ℕ) :
    (wordPow u p).length = p * u.length := by
  simp [wordPow]

private theorem wordPow_map {α β : Type u} (f : α → β) (u : List α) (p : ℕ) :
    (wordPow u p).map f = wordPow (u.map f) p := by
  simp [wordPow, List.map_flatten, List.map_replicate]

private theorem wordPow_flatMap {α β : Type u} (f : α → List β) (u : List α) (p : ℕ) :
    (wordPow u p).flatMap f = wordPow (u.flatMap f) p := by
  induction p with
  | zero => simp [wordPow]
  | succ p ih =>
    simp only [wordPow, List.replicate_succ, List.flatten_cons, List.flatMap_append] at ih ⊢
    rw [ih]

private theorem list_lex_map_strictMono {α β : Type u} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) {u v : List α} (h : List.Lex (· < ·) u v) :
    List.Lex (· < ·) (u.map f) (v.map f) := by
  induction h with
  | nil => exact List.Lex.nil
  | rel hab => exact List.Lex.rel (hf hab)
  | cons _ ih => exact List.Lex.cons ih

private theorem isShirshovDivided_map_strictMono {α β : Type u} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) {ℓ : ℕ} {v : List α} (hv : IsShirshovDivided ℓ v) :
    IsShirshovDivided ℓ (v.map f) := by
  rcases hv with ⟨vs, hne, rfl, hlex⟩
  refine ⟨fun i => (vs i).map f, fun i h => hne i (List.map_eq_nil_iff.mp h), ?_, fun σ hσ => ?_⟩
  · rw [List.map_flatten, List.map_ofFn]; rfl
  · have h1 := list_lex_map_strictMono hf (hlex σ hσ)
    simpa only [List.map_flatten, List.map_ofFn, Function.comp_def] using h1

private theorem list_lex_append_right_of_mismatch {α : Type u} [LinearOrder α]
    {u v : List α} (h : List.Lex (· < ·) u v) (hnp : ¬ (u <+: v)) (s t : List α) :
    List.Lex (· < ·) (u ++ s) (v ++ t) := by
  induction h with
  | nil => exact absurd List.nil_prefix hnp
  | rel hab => exact List.Lex.rel hab
  | @cons a u' v' h' ih =>
    exact List.Lex.cons (ih fun hp => hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩))

private structure ShirshovTok (p d k' : ℕ) where
  e : Fin (p - 1)
  r : Fin (d - 1)
  y : Fin (r.val + 1) → Fin (k' + 1)
  deriving DecidableEq

private def shirshovTokEquiv (p d k' : ℕ) :
    ShirshovTok p d k' ≃ Fin (p - 1) × Σ r : Fin (d - 1), (Fin (r.val + 1) → Fin (k' + 1)) where
  toFun tok := (tok.e, ⟨tok.r, tok.y⟩)
  invFun x := ⟨x.fst, x.snd.fst, x.snd.snd⟩
  left_inv tok := by cases tok; rfl
  right_inv x := by rcases x with ⟨e, ⟨r, y⟩⟩; rfl

private instance instFintypeShirshovTok (p d k' : ℕ) : Fintype (ShirshovTok p d k') :=
  Fintype.ofEquiv _ (shirshovTokEquiv p d k').symm

private theorem card_shirshovTok (p d k' : ℕ) :
    Fintype.card (ShirshovTok p d k') = (p - 1) * ∑ r ∈ Finset.Icc 1 (d - 1), (k' + 1) ^ r := by
  rw [Fintype.card_congr (shirshovTokEquiv p d k'), Fintype.card_prod, Fintype.card_fin,
    Fintype.card_sigma]
  congr 1
  simp only [Fintype.card_fun, Fintype.card_fin]
  refine Finset.sum_bij (fun (r : Fin (d - 1)) _ => r.val + 1) ?_ ?_ ?_ ?_
  · intro r _; exact Finset.mem_Icc.mpr ⟨by omega, by have := r.isLt; omega⟩
  · intro r₁ _ r₂ _ h; exact Fin.ext (by omega)
  · intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
    exact ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro _ _; rfl

private def decTok {p d k' : ℕ} (tok : ShirshovTok p d k') : List (Fin (k' + 2)) :=
  List.replicate (tok.e.val + 1) 0 ++ (List.ofFn tok.y).map Fin.succ

private def tokKey {p d k' : ℕ} (tok : ShirshovTok p d k') : List (Fin (k' + 2)) :=
  decTok tok ++ [0]

private theorem decTok_length {p d k' : ℕ} (tok : ShirshovTok p d k') :
    (decTok tok).length = tok.e.val + 1 + (tok.r.val + 1) := by
  simp [decTok]

private theorem decTok_head_zero {p d k' : ℕ} (tok : ShirshovTok p d k') :
    ∃ rest, decTok tok = 0 :: rest :=
  ⟨List.replicate tok.e.val 0 ++ (List.ofFn tok.y).map Fin.succ, by
    simp [decTok, List.replicate_succ]⟩

private theorem tokKey_not_prefix_of_ne {p d k' : ℕ} {t₁ t₂ : ShirshovTok p d k'}
    (hne : t₁ ≠ t₂) : ¬ (tokKey t₁ <+: tokKey t₂) := by
  rintro ⟨suf, hsuf⟩
  have hkey_len : ∀ t : ShirshovTok p d k', (tokKey t).length = t.e.val + 1 + (t.r.val + 1) + 1 :=
    fun t => by simp [tokKey, decTok]; omega
  have hget : ∀ (j : ℕ), j < (tokKey t₁).length → (tokKey t₁)[j]? = (tokKey t₂)[j]? :=
    fun j hj => by rw [← hsuf, List.getElem?_append_left hj]
  have hzero_get : ∀ (t : ShirshovTok p d k') (j : ℕ), j < t.e.val + 1 →
      (tokKey t)[j]? = some 0 := fun t j hj => by
    have hlt : j < (List.replicate (t.e.val + 1) (0 : Fin (k' + 2))).length := by simp; omega
    simp only [tokKey, decTok, List.append_assoc, List.getElem?_append_left hlt,
      List.getElem?_replicate, hj, ↓reduceIte]
  have hpos_get : ∀ (t : ShirshovTok p d k') (j : ℕ) (hj : j < t.r.val + 1),
      (tokKey t)[t.e.val + 1 + j]? = some (Fin.succ (t.y ⟨j, hj⟩)) := fun t j hj => by
    have hle : (List.replicate (t.e.val + 1) (0 : Fin (k' + 2))).length ≤ t.e.val + 1 + j := by
      simp
    have hlt : j < ((List.ofFn t.y).map Fin.succ).length := by simp; omega
    simp only [tokKey, decTok, List.append_assoc, List.getElem?_append_right hle,
      List.length_replicate, Nat.add_sub_cancel_left, List.getElem?_append_left hlt,
      List.getElem?_eq_getElem hlt, List.getElem_map, List.getElem_ofFn]
  have hend_get : ∀ t : ShirshovTok p d k',
      (tokKey t)[t.e.val + 1 + (t.r.val + 1)]? = some 0 := fun t => by
    have hle : (decTok t).length ≤ t.e.val + 1 + (t.r.val + 1) := by rw [decTok_length]
    simp only [tokKey, List.getElem?_append_right hle, decTok_length, Nat.sub_self,
      List.getElem?_cons_zero]
  have he_eq : t₁.e = t₂.e := by
    apply Fin.ext
    rcases lt_trichotomy t₁.e.val t₂.e.val with hlt | heq | hgt
    · have h1 := hget (t₁.e.val + 1 + 0) (by rw [hkey_len]; omega)
      have h2 := hpos_get t₁ 0 (by omega)
      have h3 := hzero_get t₂ (t₁.e.val + 1 + 0) (by omega)
      rw [h2, h3] at h1
      exact absurd (Option.some.inj h1) (Fin.succ_ne_zero _)
    · exact heq
    · have h1 := hget (t₂.e.val + 1 + 0) (by rw [hkey_len]; omega)
      have h2 := hzero_get t₁ (t₂.e.val + 1 + 0) (by omega)
      have h3 := hpos_get t₂ 0 (by omega)
      rw [h2, h3] at h1
      exact absurd (Option.some.inj h1).symm (Fin.succ_ne_zero _)
  have hr_eq : t₁.r = t₂.r := by
    apply Fin.ext
    rcases lt_trichotomy t₁.r.val t₂.r.val with hlt | heq | hgt
    · have h1 := hget (t₁.e.val + 1 + (t₁.r.val + 1)) (by rw [hkey_len]; omega)
      have h2 := hend_get t₁
      have h3 := hpos_get t₂ (t₁.r.val + 1) (by omega)
      rw [← he_eq] at h3; rw [h2, h3] at h1
      exact absurd (Option.some.inj h1).symm (Fin.succ_ne_zero _)
    · exact heq
    · have h1 := hget (t₂.e.val + 1 + (t₂.r.val + 1)) (by rw [hkey_len, he_eq]; omega)
      have h2 := hpos_get t₁ (t₂.r.val + 1) (by omega)
      have h3 := hend_get t₂
      rw [he_eq] at h2; rw [h2, h3] at h1
      exact absurd (Option.some.inj h1) (Fin.succ_ne_zero _)
  apply hne
  cases t₁ with | mk e₁ r₁ y₁ =>
  cases t₂ with | mk e₂ r₂ y₂ =>
  dsimp only at he_eq hr_eq
  subst he_eq; subst hr_eq
  congr 1
  funext j
  have h1 := hget (e₁.val + 1 + j.val) (by rw [hkey_len]; dsimp only; have := j.isLt; omega)
  have h2 := hpos_get ⟨e₁, r₁, y₁⟩ j.val j.isLt
  have h3 := hpos_get ⟨e₁, r₁, y₂⟩ j.val j.isLt
  dsimp only at h2 h3
  rw [h2, h3] at h1
  exact Fin.succ_inj.mp (Option.some.inj h1)

private theorem tokKey_injective {p d k' : ℕ} :
    Function.Injective (@tokKey p d k') := fun t₁ t₂ h => by
  by_contra hne
  exact tokKey_not_prefix_of_ne hne (h ▸ List.prefix_rfl)

private instance instLinearOrderShirshovTok (p d k' : ℕ) : LinearOrder (ShirshovTok p d k') :=
  LinearOrder.lift' tokKey tokKey_injective

private theorem tok_e_ge_of_le {p d k' : ℕ} {t₁ t₂ : ShirshovTok p d k'} (hle : t₁ ≤ t₂) :
    t₂.e.val ≤ t₁.e.val := by
  by_contra hlt
  have h1 : t₁.e.val < t₂.e.val := by omega
  have hgt : t₂ < t₁ := by
    change List.Lex (· < ·) (tokKey t₂) (tokKey t₁)
    have hpre₁ : tokKey t₁ = List.replicate (t₁.e.val + 1) 0 ++
        (Fin.succ (t₁.y ⟨0, by omega⟩) :: ((List.ofFn t₁.y).map Fin.succ).tail ++ [0]) := by
      unfold tokKey decTok
      rw [List.append_assoc]
      congr 1
      rw [map_ofFn_succ_eq_cons t₁.y]; rfl
    have hpre₂ : tokKey t₂ = List.replicate (t₁.e.val + 1) 0 ++
        (0 :: List.replicate (t₂.e.val - t₁.e.val - 1) 0 ++
          (List.ofFn t₂.y).map Fin.succ ++ [0]) := by
      unfold tokKey decTok
      have hrep : List.replicate (t₂.e.val + 1) (0 : Fin (k' + 2)) =
          List.replicate (t₁.e.val + 1) 0 ++ 0 :: List.replicate (t₂.e.val - t₁.e.val - 1) 0 := by
        rw [← List.replicate_succ, ← List.replicate_add]
        congr 1; omega
      rw [hrep]; simp [List.append_assoc]
    rw [hpre₁, hpre₂]
    exact List.Lex.append_left (· < ·) (List.Lex.rel (Fin.succ_pos _)) _
  exact not_lt_of_ge hle hgt

private theorem decTok_flatMap_append_zero_lex {p d k' : ℕ}
    {U W : List (ShirshovTok p d k')} (hlex : List.Lex (· < ·) U W)
    (hnp : ¬ (U <+: W)) (s t : List (Fin (k' + 2))) :
    List.Lex (· < ·) (U.flatMap decTok ++ 0 :: s) (W.flatMap decTok ++ 0 :: t) := by
  induction hlex with
  | nil => exact absurd List.nil_prefix hnp
  | @cons a U' W' h' ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    exact List.Lex.append_left (· < ·)
      (ih fun hp => hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)) (decTok a)
  | @rel a U' b W' hab =>
    have hne : a ≠ b := ne_of_lt hab
    have hkey_lt : List.Lex (· < ·) (tokKey a) (tokKey b) := hab
    have hU' : ∃ s', U'.flatMap decTok ++ 0 :: s = 0 :: s' := by
      cases U' with
      | nil => exact ⟨s, rfl⟩
      | cons c U'' =>
        obtain ⟨r, hr⟩ := decTok_head_zero c
        exact ⟨r ++ U''.flatMap decTok ++ 0 :: s, by simp [hr, List.append_assoc]⟩
    have hW' : ∃ t', W'.flatMap decTok ++ 0 :: t = 0 :: t' := by
      cases W' with
      | nil => exact ⟨t, rfl⟩
      | cons c W'' =>
        obtain ⟨r, hr⟩ := decTok_head_zero c
        exact ⟨r ++ W''.flatMap decTok ++ 0 :: t, by simp [hr, List.append_assoc]⟩
    obtain ⟨s', hs'⟩ := hU'
    obtain ⟨t', ht'⟩ := hW'
    simp only [List.flatMap_cons, List.append_assoc, hs', ht']
    have h1 : decTok a ++ 0 :: s' = tokKey a ++ s' := by simp [tokKey, List.append_assoc]
    have h2 : decTok b ++ 0 :: t' = tokKey b ++ t' := by simp [tokKey, List.append_assoc]
    rw [h1, h2]
    exact list_lex_append_right_of_mismatch hkey_lt (tokKey_not_prefix_of_ne hne) s' t'

private theorem shirshov_promote_divided {p d k' ℓ' : ℕ}
    {W : List (ShirshovTok p d k')} (hdiv : IsShirshovDivided (ℓ' + 1) W) :
    IsShirshovDivided (ℓ' + 2) (W.flatMap decTok ++ [0]) := by
  rcases hdiv with ⟨V, hVne, hWflat, hVlex⟩
  let vs : Fin (ℓ' + 2) → List (Fin (k' + 2)) :=
    Fin.lastCases [0] fun j => (V j).flatMap decTok
  have hvs_ne : ∀ i : Fin (ℓ' + 2), vs i ≠ [] := by
    intro i
    refine Fin.lastCases (by simp [vs]) (fun j h0 => ?_) i
    cases hv : V j with
    | nil => exact hVne j hv
    | cons tok rest =>
      dsimp only [vs] at h0
      rw [Fin.lastCases_castSucc, hv, List.flatMap_cons] at h0
      obtain ⟨r, hr⟩ := decTok_head_zero tok
      rw [hr] at h0; simp at h0
  have hvs_flat : W.flatMap decTok ++ [0] = (List.ofFn vs).flatten := by
    have hofFn : List.ofFn vs =
        List.ofFn (fun j : Fin (ℓ' + 1) => (V j).flatMap decTok) ++ [[0]] := by
      rw [List.ofFn_succ']
      simp [vs]
    rw [hofFn, List.flatten_append, List.flatten_singleton, hWflat, list_flatMap_flatten,
      List.map_ofFn]
    rfl
  refine ⟨vs, hvs_ne, hvs_flat, fun σ hσ => ?_⟩
  -- Let `L := Fin.last (ℓ' + 1)` and `posL := σ⁻¹ L` (`σ posL = L`).
  set L : Fin (ℓ' + 2) := Fin.last (ℓ' + 1)
  set posL := σ⁻¹ L
  have hσ_posL : σ posL = L := Equiv.apply_symm_apply σ L
  -- The remaining `ℓ' + 1` positions `j : Fin (ℓ' + 1)` map bijectively via `σ` to `Fin (ℓ' + 1)`.
  let skipPos : Fin (ℓ' + 1) → Fin (ℓ' + 2) := posL.succAbove
  have hσ_skip_ne : ∀ j : Fin (ℓ' + 1), σ (skipPos j) ≠ L := fun j h =>
    posL.succAbove_ne j (σ.injective (h.trans hσ_posL.symm))
  let σ'Fun : Fin (ℓ' + 1) → Fin (ℓ' + 1) := fun j =>
    ⟨(σ (skipPos j)).val, by
      have hlt := (σ (skipPos j)).isLt
      have hne := hσ_skip_ne j
      have : (σ (skipPos j)).val ≠ ℓ' + 1 := fun h => hne (Fin.ext h)
      omega⟩
  have hσ'_inj : Function.Injective σ'Fun := fun j₁ j₂ h => by
    have hval : σ (skipPos j₁) = σ (skipPos j₂) :=
      Fin.ext (by simpa [σ'Fun] using congrArg Fin.val h)
    exact Fin.succAbove_right_injective (σ.injective hval)
  let σ' : Equiv.Perm (Fin (ℓ' + 1)) :=
    Equiv.ofBijective σ'Fun (Finite.injective_iff_bijective.mp hσ'_inj)
  have hcast_σ' : ∀ j : Fin (ℓ' + 1), (σ' j).castSucc = σ (skipPos j) := fun j => by
    apply Fin.ext; rfl
  -- Split `List.ofFn (vs ∘ σ)` at `posL` into `U₁`, `[0]`, and `U₂`.
  let U₁ : List (ShirshovTok p d k') := ((List.ofFn (V ∘ σ')).take posL.val).flatten
  let U₂ : List (ShirshovTok p d k') := ((List.ofFn (V ∘ σ')).drop posL.val).flatten
  have hU12 : U₁ ++ U₂ = (List.ofFn (V ∘ σ')).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  have hU12_len : (U₁ ++ U₂).length = W.length := by
    rw [hU12, hWflat, List.length_flatten, List.length_flatten, List.map_ofFn, List.map_ofFn,
      List.sum_ofFn, List.sum_ofFn]
    exact Equiv.sum_comp σ' (fun j => (V j).length)
  have hperm_split : (List.ofFn (vs ∘ σ)).flatten =
      U₁.flatMap decTok ++ [0] ++ U₂.flatMap decTok := by
    have hofFn_split : List.ofFn (vs ∘ σ) =
        ((List.ofFn (V ∘ σ')).take posL.val).map (List.flatMap decTok) ++ [[0]] ++
        ((List.ofFn (V ∘ σ')).drop posL.val).map (List.flatMap decTok) := by
      refine List.ext_getElem (by simp; have := posL.isLt; omega) fun idx h1 h2 => ?_
      rw [List.length_ofFn] at h1
      have hlen1 : (((List.ofFn (V ∘ σ')).take posL.val).map (List.flatMap decTok)).length =
          posL.val := by simp; have := posL.isLt; omega
      have hopt : (List.ofFn (vs ∘ σ))[idx]? =
          (((List.ofFn (V ∘ σ')).take posL.val).map (List.flatMap decTok) ++ [[0]] ++
            ((List.ofFn (V ∘ σ')).drop posL.val).map (List.flatMap decTok))[idx]? := by
        rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact h1), List.getElem_ofFn]
        by_cases hlt : idx < posL.val
        · rw [List.append_assoc, List.getElem?_append_left (by omega),
            List.getElem?_eq_getElem (by omega), List.getElem_map, List.getElem_take,
            List.getElem_ofFn]
          have hskip : skipPos ⟨idx, by have := posL.isLt; omega⟩ = ⟨idx, h1⟩ := by
            apply Fin.ext; simp [skipPos, Fin.succAbove, Fin.lt_def, hlt]
          change some (vs (σ ⟨idx, h1⟩)) = some ((V (σ' ⟨idx, _⟩)).flatMap decTok)
          rw [← hskip, ← hcast_σ']; simp [vs]
        · by_cases heq : idx = posL.val
          · subst heq
            rw [List.append_assoc, List.getElem?_append_right (by omega), hlen1, Nat.sub_self,
              List.getElem?_append_left (by simp), List.getElem?_cons_zero]
            have : (⟨posL.val, h1⟩ : Fin (ℓ' + 2)) = posL := Fin.ext rfl
            change some (vs (σ ⟨posL.val, h1⟩)) = some [0]
            rw [this, hσ_posL]; simp [vs, L]
          · have hge2 : (((List.ofFn (V ∘ σ')).take posL.val).map (List.flatMap decTok) ++
                [[0]]).length ≤ idx := by rw [List.length_append, hlen1]; simp; omega
            have hlt2 : idx - (posL.val + 1) <
                (((List.ofFn (V ∘ σ')).drop posL.val).map (List.flatMap decTok)).length := by
              simp; omega
            rw [List.getElem?_append_right hge2, List.length_append, hlen1, List.length_singleton,
              List.getElem?_eq_getElem hlt2, List.getElem_map, List.getElem_drop, List.getElem_ofFn]
            have hskip : skipPos ⟨idx - 1, by omega⟩ = ⟨idx, h1⟩ := by
              apply Fin.ext
              simp only [skipPos, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
              split_ifs with hc
              · omega
              · simp only [Fin.val_succ]; omega
            change some (vs (σ ⟨idx, h1⟩)) =
              some ((V (σ' ⟨posL.val + (idx - (posL.val + 1)), _⟩)).flatMap decTok)
            have hidx_eq : (⟨posL.val + (idx - (posL.val + 1)), by omega⟩ : Fin (ℓ' + 1)) =
                ⟨idx - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hidx_eq, ← hskip, ← hcast_σ']; simp [vs]
      rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact h1),
        List.getElem?_eq_getElem h2] at hopt
      exact Option.some.inj hopt
    rw [hofFn_split, List.flatten_append, List.flatten_append, List.flatten_singleton,
      ← list_flatMap_flatten, ← list_flatMap_flatten]
  rw [hperm_split]
  by_cases hpos_last : posL = L
  · -- Case 1: `σ` fixes `L`, so `U₂ = []`, `U₁ = (List.ofFn (V ∘ σ')).flatten`, and `σ' ≠ 1`!
    have hσ'_ne : σ' ≠ 1 := by
      intro h1
      apply hσ
      ext i
      by_cases hi : i = L
      · subst hi; rw [← hpos_last, hσ_posL]; simp [hpos_last]
      · have hlt : i.val < ℓ' + 1 := by
          have := i.isLt
          have : i.val ≠ ℓ' + 1 := fun h => hi (Fin.ext h)
          omega
        have hskip : skipPos ⟨i.val, hlt⟩ = i := by
          apply Fin.ext; simp [skipPos, hpos_last, L]
        have h2 := hcast_σ' ⟨i.val, hlt⟩
        rw [h1, hskip] at h2
        exact congrArg Fin.val h2.symm
    have hU2_nil : U₂ = [] := by
      dsimp only [U₂]
      rw [hpos_last, List.drop_of_length_le (by rw [List.length_ofFn]; simp [L])]
      rfl
    have hU1_eq : U₁ = (List.ofFn (V ∘ σ')).flatten := by rw [← hU12, hU2_nil, List.append_nil]
    have hlex' : List.Lex (· < ·) U₁ W := hU1_eq ▸ hVlex σ' hσ'_ne
    have hnp : ¬ (U₁ <+: W) := fun hp => by
      have hlen : U₁.length = W.length := by rw [← hU12_len, hU2_nil, List.append_nil]
      exact lt_irrefl W ((List.IsPrefix.eq_of_length hp hlen) ▸ hlex')
    rw [hU2_nil, List.flatMap_nil, List.append_nil]
    exact decTok_flatMap_append_zero_lex hlex' hnp [] []
  · -- Case 2: `posL < L`, so `U₂ ≠ []` and `U₁ ++ U₂ ≤ W`!
    have hpos_lt : posL.val < ℓ' + 1 := by
      have := posL.isLt; have : posL.val ≠ ℓ' + 1 := fun h => hpos_last (Fin.ext h); omega
    have hU2_ne : U₂ ≠ [] := by
      intro hnil
      have hdrop : (List.ofFn (V ∘ σ')).drop posL.val =
          V (σ' ⟨posL.val, hpos_lt⟩) :: (List.ofFn (V ∘ σ')).drop (posL.val + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [List.length_ofFn]; exact hpos_lt), List.getElem_ofFn]
        rfl
      dsimp only [U₂] at hnil
      rw [hdrop, List.flatten_cons, List.append_eq_nil_iff] at hnil
      exact hVne _ hnil.left
    have hU12_le : U₁ ++ U₂ ≤ W := by
      rw [hU12]
      by_cases h1 : σ' = 1
      · rw [h1, Equiv.Perm.coe_one, Function.comp_id, ← hWflat]
      · exact le_of_lt (hVlex σ' h1)
    by_cases hpref : U₁ <+: W
    · -- Subcase 2b: `U₁ <+: W`. Compare after `U₁.flatMap decTok`!
      rcases hpref with ⟨W₂, hW₂⟩
      have hU2_le_W2 : U₂ ≤ W₂ := by
        have hcancel : ∀ {A B C : List (ShirshovTok p d k')}, A ++ B ≤ A ++ C → B ≤ C := by
          intro A
          induction A with
          | nil => intro B C h; exact h
          | cons a u ih =>
            intro B C h
            rcases lt_or_eq_of_le h with hlt | heq
            · cases hlt with
              | rel ha => exact absurd ha (lt_irrefl a)
              | cons h' => exact ih (le_of_lt h')
            · exact ih (le_of_eq (List.cons.inj heq).right)
        exact hcancel (hW₂ ▸ hU12_le)
      cases hU2_eq : U₂ with
      | nil => exact absurd hU2_eq hU2_ne
      | cons tok₂ U₂' =>
        cases hW2_eq : W₂ with
        | nil =>
          have hlen := hU12_len
          rw [← hW₂, hU2_eq, hW2_eq] at hlen; simp at hlen
        | cons tokW W₂' =>
          have htok_le : tok₂ ≤ tokW := by
            rw [hU2_eq, hW2_eq] at hU2_le_W2
            rcases lt_or_eq_of_le hU2_le_W2 with hlt | heq
            · cases hlt with
              | rel h => exact le_of_lt h
              | cons _ => exact le_rfl
            · exact le_of_eq (List.cons.inj heq).left
          have he_ge : tokW.e.val ≤ tok₂.e.val := tok_e_ge_of_le htok_le
          rw [← hW₂, List.flatMap_append, hW2_eq, List.append_assoc, List.append_assoc]
          refine List.Lex.append_left (· < ·) ?_ (U₁.flatMap decTok)
          rw [List.flatMap_cons, List.flatMap_cons]
          have h1 : [0] ++ (decTok tok₂ ++ U₂'.flatMap decTok) =
              List.replicate (tokW.e.val + 1) 0 ++
                (0 :: List.replicate (tok₂.e.val - tokW.e.val) 0 ++
                  (List.ofFn tok₂.y).map Fin.succ ++ U₂'.flatMap decTok) := by
            have hdec : decTok tok₂ =
                List.replicate (tok₂.e.val + 1) 0 ++ (List.ofFn tok₂.y).map Fin.succ := rfl
            rw [hdec]
            have hrep : (0 : Fin (k' + 2)) :: List.replicate (tok₂.e.val + 1) 0 =
                List.replicate (tokW.e.val + 1) 0 ++
                  0 :: List.replicate (tok₂.e.val - tokW.e.val) 0 := by
              rw [← List.replicate_succ, ← List.replicate_succ, ← List.replicate_add]
              congr 1; omega
            calc [0] ++ (List.replicate (tok₂.e.val + 1) 0 ++ (List.ofFn tok₂.y).map Fin.succ ++
                    U₂'.flatMap decTok)
                = ((0 : Fin (k' + 2)) :: List.replicate (tok₂.e.val + 1) 0) ++
                    ((List.ofFn tok₂.y).map Fin.succ ++ U₂'.flatMap decTok) := by
                  simp only [List.cons_append, List.nil_append, List.append_assoc]
              _ = _ := by rw [hrep]; simp [List.append_assoc]
          have h2 : decTok tokW ++ W₂'.flatMap decTok ++ [0] =
              List.replicate (tokW.e.val + 1) 0 ++
                (Fin.succ (tokW.y ⟨0, by omega⟩) ::
                  (((List.ofFn tokW.y).map Fin.succ).tail ++ W₂'.flatMap decTok ++ [0])) := by
            unfold decTok
            rw [map_ofFn_succ_eq_cons tokW.y]; simp [List.append_assoc]
          rw [h1, h2]
          exact List.Lex.append_left (· < ·) (List.Lex.rel (Fin.succ_pos _)) _
    · -- Subcase 2a: `¬ (U₁ <+: W)` and `U₁ ++ U₂ ≤ W` ⇒ `List.Lex (· < ·) U₁ W`!
      have hU1_lt_W : List.Lex (· < ·) U₁ W := by
        have hlt_all : List.Lex (· < ·) (U₁ ++ U₂) W := by
          rcases lt_or_eq_of_le hU12_le with hlt | heq
          · exact hlt
          · exfalso; exact hpref ⟨U₂, heq⟩
        have hcut : ∀ {A B C : List (ShirshovTok p d k')},
            ¬ (A <+: C) → List.Lex (· < ·) (A ++ B) C → List.Lex (· < ·) A C := by
          intro A
          induction A with
          | nil => intro B C hnp _; exact absurd List.nil_prefix hnp
          | cons a u ih =>
            intro B C hnp hlt
            cases C with
            | nil => cases hlt
            | cons b w' =>
              cases hlt with
              | rel hab => exact List.Lex.rel hab
              | cons h' =>
                exact List.Lex.cons (ih (fun hp => hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)) h')
        exact hcut hpref hlt_all
      rw [List.append_assoc]
      exact decTok_flatMap_append_zero_lex hU1_lt_W hpref (U₂.flatMap decTok) []

private theorem shirshov_tokenize {p d k' : ℕ} :
    ∀ w : List (Fin (k' + 2)),
      (∀ s, s <:+: w → (∀ x ∈ s, x = 0) → s.length ≤ p - 1) →
      (∀ s, s <:+: w → (∀ x ∈ s, x ≠ 0) → s.length ≤ d - 1) →
      (w = [] ∨ (∃ rest, w = 0 :: rest ∧ ∃ pref b, w = pref ++ [Fin.succ b])) →
      ∃ Z : List (ShirshovTok p d k'), w = Z.flatMap decTok := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    intro h0run hprun hshape
    rcases hshape with rfl | ⟨rest, hw0, pref, b, hwend⟩
    · exact ⟨[], rfl⟩
    · -- Count leading zeros `e` (`1 ≤ e ≤ p - 1`), then maximal positive run `r` (`1 ≤ r ≤ d - 1`).
      let zeros := w.takeWhile (· == 0)
      let afterZ := w.dropWhile (· == 0)
      have hw_sp1 : w = zeros ++ afterZ := (List.takeWhile_append_dropWhile (p := (· == 0))).symm
      have hz_all0 : ∀ x ∈ zeros, x = 0 := fun x hx => by
        have h := List.mem_takeWhile_imp hx
        exact beq_iff_eq.mp h
      have hz_pos : 1 ≤ zeros.length := by
        dsimp only [zeros]; rw [hw0, List.takeWhile_cons]; simp
      have hz_le : zeros.length ≤ p - 1 :=
        h0run zeros ⟨[], afterZ, by simp [hw_sp1]⟩ hz_all0
      have hafter_ne : afterZ ≠ [] := by
        intro hnil
        rw [hnil, List.append_nil] at hw_sp1
        have hmem : Fin.succ b ∈ w := by rw [hwend]; simp
        rw [hw_sp1] at hmem
        exact Fin.succ_ne_zero b (hz_all0 _ hmem)
      have hafter_head_ne : afterZ.head hafter_ne ≠ 0 := by
        have h := List.head_dropWhile_not (p := (· == 0)) (l := w) hafter_ne
        simpa using h
      let posRun := afterZ.takeWhile (· != 0)
      let tail := afterZ.dropWhile (· != 0)
      have hafter_sp : afterZ = posRun ++ tail :=
        (List.takeWhile_append_dropWhile (p := (· != 0))).symm
      have hp_allne : ∀ x ∈ posRun, x ≠ 0 := fun x hx => by
        have := List.mem_takeWhile_imp hx; simpa using this
      have hp_pos : 1 ≤ posRun.length := by
        cases h : afterZ with
        | nil => exact absurd h hafter_ne
        | cons x xs =>
          have hx0 : x ≠ 0 := by simpa [h] using hafter_head_ne
          dsimp only [posRun]; rw [h, List.takeWhile_cons]; simp [hx0]
      have hp_le : posRun.length ≤ d - 1 :=
        hprun posRun ⟨zeros, tail, by rw [List.append_assoc, ← hafter_sp, ← hw_sp1]⟩ hp_allne
      let eFin : Fin (p - 1) := ⟨zeros.length - 1, by omega⟩
      let rFin : Fin (d - 1) := ⟨posRun.length - 1, by omega⟩
      let yFun : Fin (rFin.val + 1) → Fin (k' + 1) := fun j =>
        (posRun[j.val]'(by dsimp only [rFin]; omega)).pred (hp_allne _ (List.getElem_mem _))
      let tok : ShirshovTok p d k' := ⟨eFin, rFin, yFun⟩
      have htok_eq : decTok tok = zeros ++ posRun := by
        unfold decTok
        congr 1
        · refine List.ext_getElem (by simp [tok, eFin]; omega) fun j hj₁ hj₂ => ?_
          rw [List.getElem_replicate]; exact (hz_all0 _ (List.getElem_mem hj₂)).symm
        · refine List.ext_getElem (by simp [tok, rFin]; omega) fun j hj₁ hj₂ => ?_
          simp only [List.getElem_map, List.getElem_ofFn, tok, yFun, Fin.succ_pred]
      have hw_split : w = decTok tok ++ tail := by
        rw [htok_eq, List.append_assoc, ← hafter_sp, ← hw_sp1]
      have htail_lt : tail.length < n := by
        rw [← hn, hw_split, List.length_append, decTok_length]; omega
      have htail_shape : tail = [] ∨
          (∃ r', tail = 0 :: r' ∧ ∃ pref' b', tail = pref' ++ [Fin.succ b']) := by
        cases ht : tail with
        | nil => exact Or.inl rfl
        | cons x xs =>
          have hx0 : x = 0 := by
            have h := List.head_dropWhile_not (p := (· != 0)) (l := afterZ)
              (by change tail ≠ []; rw [ht]; simp)
            simpa [tail, ht] using h
          subst hx0
          have ht_ne : (0 :: xs : List (Fin (k' + 2))) ≠ [] := List.cons_ne_nil _ _
          have hlast : (0 :: xs).getLast ht_ne = Fin.succ b := by
            have h1 := congrArg List.getLast? (hw_split.symm.trans hwend)
            rw [ht] at h1
            simp only [List.getLast?_append_of_ne_nil _ ht_ne,
              List.getLast?_eq_getLast_of_ne_nil ht_ne,
              List.getLast?_concat] at h1
            exact Option.some.inj h1
          refine Or.inr ⟨xs, rfl, (0 :: xs).dropLast, b, ?_⟩
          rw [← hlast]; exact (List.dropLast_append_getLast ht_ne).symm
      have h0run' : ∀ s, s <:+: tail → (∀ x ∈ s, x = 0) → s.length ≤ p - 1 := fun s hs =>
        h0run s (hs.trans ⟨decTok tok, [], by simp [hw_split]⟩)
      have hprun' : ∀ s, s <:+: tail → (∀ x ∈ s, x ≠ 0) → s.length ≤ d - 1 := fun s hs =>
        hprun s (hs.trans ⟨decTok tok, [], by simp [hw_split]⟩)
      obtain ⟨Z', hZ'⟩ := ih tail.length htail_lt tail rfl h0run' hprun' htail_shape
      exact ⟨tok :: Z', by rw [List.flatMap_cons, ← hZ', ← hw_split]⟩

private theorem shirshov_unavoidability_aux (p : ℕ) (hp : 2 ≤ p) :
    ∀ (ℓ' k' : ℕ) (w : List (Fin (k' + 1))), shirshovStep p ℓ' k' ≤ w.length →
      (∃ u : List (Fin (k' + 1)), u ≠ [] ∧ wordPow u p <:+: w) ∨
        ∃ v : List (Fin (k' + 1)), v <:+: w ∧ IsShirshovDivided (ℓ' + 1) v
  | 0, k', w, hw => by
    have hlen : 1 ≤ w.length := by simpa [shirshovStep] using hw
    right
    cases w with
    | nil => simp at hlen
    | cons a w' =>
      refine ⟨[a], ⟨[], w', rfl⟩, fun _ => [a], fun _ => List.cons_ne_nil _ _, by simp,
        fun σ hσ => ?_⟩
      have hσ1 : σ = 1 := by
        apply Equiv.ext; intro i; apply Fin.ext
        have hi := i.isLt; have hσi := (σ i).isLt
        simp only [Equiv.Perm.coe_one, id_eq]; omega
      exact absurd hσ1 hσ
  | ℓ' + 1, 0, w, hw => by
    have hlen : p ≤ w.length := by simpa [shirshovStep] using hw
    left
    refine ⟨[0], List.cons_ne_nil _ _, [], w.drop p, ?_⟩
    have htake : w.take p = wordPow [(0 : Fin (0 + 1))] p := by
      refine List.ext_getElem (by simp [wordPow_length]; omega) fun j hj₁ hj₂ => ?_
      have h1 := ((w.take p)[j]'hj₁).isLt
      have h2 := ((wordPow [(0 : Fin (0 + 1))] p)[j]'hj₂).isLt
      exact Fin.ext (by omega)
    rw [List.nil_append, ← htake, List.take_append_drop]
  | ℓ' + 1, k' + 1, w, hw => by
    by_contra hno
    push Not at hno
    rcases hno with ⟨hnopow, hnodiv⟩
    set d := shirshovStep p (ℓ' + 1) k'
    set K := (p - 1) * ∑ r ∈ Finset.Icc 1 (d - 1), (k' + 1) ^ r
    set t := shirshovStep p ℓ' (K - 1)
    have hd_ge : 2 ≤ d := le_trans hp (shirshovStep_ge_p p ℓ' k')
    have hK_pos : 1 ≤ K := by
      have hsum_pos : 1 ≤ ∑ r ∈ Finset.Icc 1 (d - 1), (k' + 1) ^ r := by
        have hmem : 1 ∈ Finset.Icc 1 (d - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        have hle := Finset.single_le_sum (f := fun r => (k' + 1) ^ r)
          (fun _ _ => Nat.zero_le _) hmem
        simp at hle; omega
      exact Nat.mul_pos (by omega) hsum_pos
    have ht_pos : 1 ≤ t := shirshovStep_ge_one p ℓ' (K - 1) (by omega)
    have hw_len : 2 * d + (p + d) * t + p ≤ w.length := hw
    -- Fact A: Every `0`-run in `w` has length `≤ p - 1`.
    have h0run : ∀ s : List (Fin (k' + 2)), s <:+: w → (∀ x ∈ s, x = 0) → s.length ≤ p - 1 := by
      intro s hs hall0
      by_contra hgt
      have hge : p ≤ s.length := by omega
      have hpow_in : wordPow [0] p <:+: s := by
        refine ⟨[], s.drop p, ?_⟩
        have htake : s.take p = wordPow [0] p := by
          refine List.ext_getElem (by simp [wordPow_length]; omega) fun j hj₁ hj₂ => ?_
          have hjp : j < p := by rw [wordPow_length] at hj₂; simp at hj₂; omega
          have hjs : j < s.length := by omega
          have h1 : (s.take p)[j] = s[j]'hjs := List.getElem_take
          have h2 : (wordPow [0] p)[j] = (0 : Fin (k' + 2)) := by
            have : wordPow [(0 : Fin (k' + 2))] p = List.replicate p 0 := by
              clear h1 hjs hjp hj₁ hj₂
              induction p with
              | zero => rfl
              | succ m ihm => simp [wordPow, List.replicate_succ] at ihm ⊢
            simp [this]
          rw [h1, h2]; exact hall0 _ (List.getElem_mem hjs)
        rw [List.nil_append, ← htake, List.take_append_drop]
      exact hnopow [0] (List.cons_ne_nil _ _) (hpow_in.trans hs)
    -- Fact B: Every positive-letter run in `w` has length `≤ d - 1` (by inner IH).
    have hprun : ∀ s : List (Fin (k' + 2)), s <:+: w → (∀ x ∈ s, x ≠ 0) → s.length ≤ d - 1 := by
      intro s hs hallne
      by_contra hgt
      have hge : d ≤ s.length := by omega
      let s' : List (Fin (k' + 1)) := s.attach.map fun x => x.val.pred (hallne x.val x.property)
      have hs'_len : s'.length = s.length := by simp [s']
      have hs'_map : s'.map Fin.succ = s := by
        dsimp only [s']
        rw [List.map_map, Function.comp_def]
        have : (fun x : {x // x ∈ s} => (x.val.pred (hallne x.val x.property)).succ) =
            Subtype.val := funext fun x => Fin.succ_pred _ _
        rw [this]; exact List.attach_map_subtype_val s
      rcases shirshov_unavoidability_aux p hp (ℓ' + 1) k' s' (by rw [hs'_len]; exact hge) with
        ⟨u, hune, hupow⟩ | ⟨v, hvinf, hvdiv⟩
      · have h1 : wordPow (u.map Fin.succ) p <:+: s := by
          rw [← hs'_map, ← wordPow_map]; exact hupow.map Fin.succ
        exact hnopow (u.map Fin.succ) (by simpa using hune) (h1.trans hs)
      · have h1 : v.map Fin.succ <:+: s := hs'_map ▸ hvinf.map Fin.succ
        exact hnodiv (v.map Fin.succ) (h1.trans hs)
          (isShirshovDivided_map_strictMono (fun _ _ h => Fin.succ_lt_succ_iff.mpr h) hvdiv)
    -- Strip leading positive, trailing positive, and trailing `0` runs, leaving `w₁ ++ [0] <:+: w`.
    let leadPos := w.takeWhile (· != 0)
    let afterLead := w.dropWhile (· != 0)
    have hlead_le : leadPos.length ≤ d - 1 :=
      hprun leadPos ⟨[], afterLead, by simp [leadPos, afterLead]⟩
        (fun x hx => by have := List.mem_takeWhile_imp hx; simpa using this)
    have hafterLead_len : d + 1 + (p + d) * t + p ≤ afterLead.length := by
      have : w.length = leadPos.length + afterLead.length := by
        rw [← List.length_append, List.takeWhile_append_dropWhile]
      omega
    -- Strip trailing positive run from `afterLead` (reverse, takeWhile, reverse).
    let trailPosRev := afterLead.reverse.takeWhile (· != 0)
    let midRev := afterLead.reverse.dropWhile (· != 0)
    have hafter_split : midRev.reverse ++ trailPosRev.reverse = afterLead := by
      have h := congrArg List.reverse (List.takeWhile_append_dropWhile (p := (· != 0))
        (l := afterLead.reverse))
      rw [List.reverse_append] at h
      conv_rhs at h => rw [List.reverse_reverse]
      exact h
    have htrail_le : trailPosRev.length ≤ d - 1 := by
      have h1 : trailPosRev.reverse <:+: afterLead :=
        ⟨midRev.reverse, [], by simpa using hafter_split⟩
      have hinf : trailPosRev.reverse <:+: w := h1.trans ⟨leadPos, [], by simp [leadPos, afterLead]⟩
      rw [← List.length_reverse]
      exact hprun trailPosRev.reverse hinf fun x hx => by
        have := List.mem_takeWhile_imp (List.mem_reverse.mp hx); simpa using this
    let mid := midRev.reverse
    have hmid_inf : mid <:+: w := by
      refine ⟨leadPos, trailPosRev.reverse, ?_⟩
      have h2 := List.takeWhile_append_dropWhile (p := (· != 0)) (l := w)
      rw [List.append_assoc, show mid ++ trailPosRev.reverse = afterLead from hafter_split]
      exact h2
    have hmid_len : (p + d) * t + p + 2 ≤ mid.length := by
      have h1 : afterLead.length = trailPosRev.length + mid.length := by
        dsimp only [mid]
        rw [← List.length_reverse (as := afterLead), List.length_reverse (as := midRev),
          ← List.length_append, List.takeWhile_append_dropWhile]
      omega
    -- Strip trailing `0`-run from `mid`, keeping one `0` immediately after `w₁`!
    let trailZRev := mid.reverse.takeWhile (· == 0)
    let w1Rev := mid.reverse.dropWhile (· == 0)
    have hmid_split : w1Rev.reverse ++ trailZRev.reverse = mid := by
      have h := congrArg List.reverse (List.takeWhile_append_dropWhile (p := (· == 0))
        (l := mid.reverse))
      rw [List.reverse_append] at h
      conv_rhs at h => rw [List.reverse_reverse]
      exact h
    have htz_pos : 1 ≤ trailZRev.length := by
      have hmidRev_ne : midRev ≠ [] := fun h => by
        have : mid.length = 0 := by simp [mid, h]
        omega
      have hmidRev_head : midRev.head hmidRev_ne = 0 := by
        have := List.head_dropWhile_not (p := (· != 0)) (l := afterLead.reverse) hmidRev_ne
        simpa [midRev] using this
      dsimp only [trailZRev, mid]
      rw [List.reverse_reverse]
      cases hm : midRev with
      | nil => exact absurd hm hmidRev_ne
      | cons x xs =>
        have hx0 : x = 0 := by simpa [hm] using hmidRev_head
        subst hx0; simp
    have htz_le : trailZRev.length ≤ p - 1 := by
      have h1 : trailZRev.reverse <:+: mid := ⟨w1Rev.reverse, [], by simpa using hmid_split⟩
      have hinf : trailZRev.reverse <:+: w := h1.trans hmid_inf
      rw [← List.length_reverse]
      exact h0run trailZRev.reverse hinf fun x hx => by
        have h := List.mem_takeWhile_imp (List.mem_reverse.mp hx)
        exact beq_iff_eq.mp h
    let w₁ := w1Rev.reverse
    have hw1_len : (p + d) * t + 3 ≤ w₁.length := by
      have h1 : mid.length = trailZRev.length + w₁.length := by
        dsimp only [w₁]
        rw [← List.length_reverse (as := mid), List.length_reverse (as := w1Rev),
          ← List.length_append, List.takeWhile_append_dropWhile]
      omega
    have hw1_zero_inf : w₁ ++ [0] <:+: w := by
      have htz_head : ∃ rest, trailZRev.reverse = 0 :: rest := by
        have hne : trailZRev.reverse ≠ [] := fun h => by
          have := congrArg List.length h
          rw [List.length_reverse, List.length_nil] at this; omega
        cases hr : trailZRev.reverse with
        | nil => exact absurd hr hne
        | cons x xs =>
          have hx_mem : x ∈ trailZRev := List.mem_reverse.mp (by rw [hr]; exact List.mem_cons_self)
          have hx_eq := List.mem_takeWhile_imp hx_mem
          have hx0 : x = 0 := beq_iff_eq.mp hx_eq
          exact ⟨xs, by rw [hx0]⟩
      obtain ⟨tzRest, htzRest⟩ := htz_head
      have h1 : w₁ ++ [0] <:+: mid := by
        refine ⟨[], tzRest, ?_⟩
        rw [List.nil_append, List.append_assoc, List.singleton_append, ← htzRest]
        exact hmid_split
      exact h1.trans hmid_inf
    have hw1_inf : w₁ <:+: w := (List.prefix_append w₁ [0]).isInfix.trans hw1_zero_inf
    -- Check `w₁` starts with `0` and ends with a positive letter `Fin.succ b`.
    have hw1_shape : w₁ = [] ∨ (∃ rest, w₁ = 0 :: rest ∧ ∃ pref b, w₁ = pref ++ [Fin.succ b]) := by
      right
      have hw1_ne : w₁ ≠ [] := fun h => by simp [h] at hw1_len
      have hw1_head : w₁.head hw1_ne = 0 := by
        have hafter_ne : afterLead ≠ [] := fun h => by simp [h] at hafterLead_len
        have hafter_head : afterLead.head hafter_ne = 0 := by
          have := List.head_dropWhile_not (p := (· != 0)) (l := w) hafter_ne
          simpa [afterLead] using this
        have hpref1 : w₁ <+: mid := ⟨trailZRev.reverse, hmid_split⟩
        have hpref2 : mid <+: afterLead := ⟨trailPosRev.reverse, hafter_split⟩
        rcases hpref1.trans hpref2 with ⟨s, hs⟩
        have hhead_eq : (w₁ ++ s).head (by rw [hs]; exact hafter_ne) = w₁.head hw1_ne :=
          List.head_append_of_ne_nil hw1_ne
        rw [← hhead_eq]
        simpa [hs] using hafter_head
      have hw1_last_ne : w₁.getLast hw1_ne ≠ 0 := by
        have hw1Rev_ne : w1Rev ≠ [] := fun h => hw1_ne (by simp [w₁, h])
        have h := List.head_dropWhile_not (p := (· == 0)) (l := mid.reverse) hw1Rev_ne
        have h1 : w₁.getLast hw1_ne = w1Rev.head hw1Rev_ne := by
          dsimp only [w₁]; rw [List.getLast_reverse]
        rw [h1]; simpa [w1Rev] using h
      refine ⟨w₁.tail, ?_, w₁.dropLast, (w₁.getLast hw1_ne).pred hw1_last_ne, ?_⟩
      · rw [← hw1_head, List.cons_head_tail]
      · rw [Fin.succ_pred]; exact (List.dropLast_append_getLast hw1_ne).symm
    obtain ⟨Z, hZ⟩ := shirshov_tokenize (p := p) (d := d) (k' := k') w₁
      (fun s hs => h0run s (hs.trans hw1_inf))
      (fun s hs => hprun s (hs.trans hw1_inf))
      hw1_shape
    -- Length of `Z`: each `decTok` has length `≤ p + d - 2 < p + d`, so `t ≤ Z.length`!
    have hZ_len_ge : t ≤ Z.length := by
      have hbound : w₁.length ≤ (p + d) * Z.length := by
        rw [hZ]
        clear hw1_len hZ hw1_shape hw1_inf hw1_zero_inf
        induction Z with
        | nil => simp
        | cons tok rest ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons, decTok_length]
          have he := tok.e.isLt; have hr := tok.r.isLt
          have h1 : (p + d) * (rest.length + 1) = (p + d) + (p + d) * rest.length := by ring
          omega
      nlinarith
    -- Transport `Z` via `OrderIso` `eB : ShirshovTok p d k' ≃o Fin (K - 1 + 1)`!
    have hcard_eq : (Finset.univ : Finset (ShirshovTok p d k')).card = K - 1 + 1 := by
      rw [Finset.card_univ, card_shirshovTok p d k', Nat.sub_add_cancel hK_pos]
    let emb : Fin (K - 1 + 1) ↪o ShirshovTok p d k' := Finset.univ.orderEmbOfFin hcard_eq
    have hemb_bij : Function.Bijective emb :=
      (Fintype.bijective_iff_injective_and_card emb).mpr
        ⟨emb.injective, by rw [Fintype.card_fin, ← Finset.card_univ, hcard_eq]⟩
    let eB : ShirshovTok p d k' ≃o Fin (K - 1 + 1) :=
      ({ toEquiv := Equiv.ofBijective emb hemb_bij, map_rel_iff' := emb.map_rel_iff } :
        Fin (K - 1 + 1) ≃o ShirshovTok p d k').symm
    let Z' : List (Fin (K - 1 + 1)) := Z.map eB
    have hZ'_len : t ≤ Z'.length := by simpa [Z'] using hZ_len_ge
    have hZ_eq : Z'.map eB.symm = Z := by
      simp [Z', List.map_map, Function.comp_def]
    rcases shirshov_unavoidability_aux p hp ℓ' (K - 1) Z' hZ'_len with
      ⟨U', hU'ne, hU'pow⟩ | ⟨V', hV'inf, hV'div⟩
    · -- Lift `p`-th power `U' ^ p <:+: Z'` back to `w₁ <:+: w`!
      let U := U'.map eB.symm
      have hUpow : wordPow U p <:+: Z := by
        have h1 := hU'pow.map eB.symm
        rw [wordPow_map] at h1
        rwa [hZ_eq] at h1
      have hUdec_ne : U.flatMap decTok ≠ [] := by
        cases hU' : U' with
        | nil => exact absurd hU' hU'ne
        | cons a rest =>
          dsimp only [U]; rw [hU', List.map_cons, List.flatMap_cons]
          obtain ⟨r, hr⟩ := decTok_head_zero (eB.symm a)
          rw [hr]; simp
      have hpow_w1 : wordPow (U.flatMap decTok) p <:+: w₁ := by
        rw [hZ, ← wordPow_flatMap]; exact hUpow.flatMap decTok
      exact hnopow (U.flatMap decTok) hUdec_ne (hpow_w1.trans hw1_inf)
    · -- Lift `(ℓ' + 1)`-divided factor `V'` to `W <:+: Z`, then promote `W.flatMap decTok ++ [0]`.
      let W := V'.map eB.symm
      have hW_inf : W <:+: Z := by
        have h1 := hV'inf.map eB.symm
        rwa [hZ_eq] at h1
      have hW_div : IsShirshovDivided (ℓ' + 1) W :=
        isShirshovDivided_map_strictMono eB.symm.strictMono hV'div
      have hW0_inf : W.flatMap decTok ++ [0] <:+: w₁ ++ [0] := by
        rcases hW_inf with ⟨s, u, hsu⟩
        rw [hZ, ← hsu, List.flatMap_append, List.flatMap_append, List.append_assoc,
          List.append_assoc]
        cases u with
        | nil => exact ⟨s.flatMap decTok, [], by simp⟩
        | cons tok rest =>
          obtain ⟨r, hr⟩ := decTok_head_zero tok
          refine ⟨s.flatMap decTok, r ++ rest.flatMap decTok ++ [0], ?_⟩
          simp [hr, List.append_assoc]
      exact hnodiv (W.flatMap decTok ++ [0]) (hW0_inf.trans hw1_zero_inf)
        (shirshov_promote_divided hW_div)
termination_by ℓ' k' _ _ => (ℓ', k')

/-- **Shirshov's word-unavoidability theorem (Shirshov 1957):** for every `k ≥ 1`, `p ≥ 1`,
`ℓ ≥ 1`, and every word `w : List (Fin k)` with `shirshovThreshold k p ℓ ≤ w.length`, `w` contains
a contiguous factor that is a nonempty `p`-th power `wordPow u p` (`u ≠ []`) or `ℓ`-divided. -/
theorem shirshov_unavoidability {k p ℓ : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) (hℓ : 1 ≤ ℓ)
    (w : List (Fin k)) (hw : shirshovThreshold k p ℓ ≤ w.length) :
    (∃ u : List (Fin k), u ≠ [] ∧ wordPow u p <:+: w) ∨
      ∃ v : List (Fin k), v <:+: w ∧ IsShirshovDivided ℓ v := by
  by_cases hp1 : p = 1
  · subst hp1
    have hlen : 1 ≤ w.length := by simpa [shirshovThreshold] using hw
    cases w with
    | nil => simp at hlen
    | cons a w' => left; exact ⟨[a], List.cons_ne_nil _ _, [], w', by simp [wordPow]⟩
  · by_cases hℓ1 : ℓ = 1
    · subst hℓ1
      have hlen : 1 ≤ w.length := by simpa [shirshovThreshold] using hw
      cases w with
      | nil => simp at hlen
      | cons a w' =>
        right
        exact ⟨[a], ⟨[], w', rfl⟩, fun _ => [a], fun _ => List.cons_ne_nil _ _, by simp,
          fun σ hσ => absurd (Subsingleton.elim σ 1) hσ⟩
    · have hp2 : 2 ≤ p := by omega
      have hℓ2 : 2 ≤ ℓ := by omega
      have hthresh : shirshovThreshold k p ℓ = shirshovStep p (ℓ - 1) (k - 1) := by
        unfold shirshovThreshold; split_ifs with hc <;> omega
      rw [hthresh] at hw
      cases k with
      | zero => omega
      | succ k' =>
        cases ℓ with
        | zero => omega
        | succ ℓ' =>
          exact shirshov_unavoidability_aux p hp2 ℓ' k' w hw

private theorem not_isShirshovDivided_of_sorted {α : Type u} [LinearOrder α] {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) {v : List α} (hsort : v.Pairwise (· ≤ ·)) : ¬ IsShirshovDivided ℓ v := by
  rintro ⟨vs, hne, rfl, hlex⟩
  -- For any `σ`, `(List.ofFn (vs ∘ σ)).flatten` has the exact same multiset of letters as `v`,
  -- and any sorted list is lexicographically `≤` every permutation of itself!
  have hperm_le : ∀ {a b : List α}, a.Pairwise (· ≤ ·) → a.Perm b → a ≤ b := by
    intro a
    induction a with
    | nil =>
      intro b _ hperm
      rw [(List.Perm.nil_eq hperm).symm]
    | cons x xs ih =>
      intro b hsort' hperm
      cases b with
      | nil => exact absurd (List.Perm.nil_eq hperm.symm).symm (List.cons_ne_nil _ _)
      | cons y ys =>
        have hx_le_y : x ≤ y := by
          have hy_mem : y ∈ x :: xs := hperm.symm.subset List.mem_cons_self
          rcases List.mem_cons.mp hy_mem with rfl | hy_xs
          · exact le_rfl
          · exact (List.pairwise_cons.mp hsort').left y hy_xs
        rcases lt_or_eq_of_le hx_le_y with hlt | rfl
        · exact le_of_lt (List.Lex.rel hlt)
        · have hle_tail := ih (List.pairwise_cons.mp hsort').right
            ((List.perm_cons x).mp hperm)
          rcases lt_or_eq_of_le hle_tail with hlt | heq
          · exact le_of_lt (List.Lex.cons hlt)
          · rw [heq]
  -- Pick nontrivial transposition `σ := Equiv.swap ⟨0, _⟩ ⟨1, _⟩`.
  let i0 : Fin ℓ := ⟨0, by omega⟩
  let i1 : Fin ℓ := ⟨1, by omega⟩
  let σ : Equiv.Perm (Fin ℓ) := Equiv.swap i0 i1
  have hσ_ne : σ ≠ 1 := fun h => by
    have h0 := congrArg (fun f : Equiv.Perm (Fin ℓ) => f i0) h
    have hne : i0 ≠ i1 := fun heq => by have := congrArg Fin.val heq; simp [i0, i1] at this
    simp only [σ, Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq] at h0
    exact hne h0.symm
  have hlt := hlex σ hσ_ne
  have hperm : (List.ofFn vs).flatten.Perm (List.ofFn (vs ∘ σ)).flatten := by
    have h1 : (List.ofFn vs).Perm (List.ofFn (vs ∘ σ)) := by
      have hfin : (List.finRange ℓ).Perm ((List.finRange ℓ).map σ) := by
        rw [List.perm_ext_iff_of_nodup (List.nodup_finRange ℓ)
          ((List.nodup_finRange ℓ).map σ.injective)]
        intro j
        simp only [List.mem_finRange, List.mem_map, true_iff, true_and]
        exact ⟨σ⁻¹ j, Equiv.apply_symm_apply σ j⟩
      simpa [List.ofFn_eq_map, List.map_map] using hfin.map vs
    exact h1.flatten
  exact not_lt_of_ge (hperm_le hsort hperm) hlt

private theorem list_pairwise_sublist_of_infix {α : Type u} {R : α → α → Prop} {u w : List α}
    (h : w.Pairwise R) (hinf : u <:+: w) : u.Pairwise R :=
  h.sublist hinf.sublist

/-- **Shirshov sharpness and disjunct-necessity pincer:** exact unit sharpness at `p = 1`, `ℓ = 1`,
and `k = 1`; weakly increasing words of length `k * (p - 1)` avoiding both `p`-th powers and
`ℓ`-divided factors (`p, ℓ ≥ 2`); constant words `0 ^ N` avoiding `ℓ`-divided factors for all `N`;
and `thueMorse` (resp. `thueTernary`) showing `p = 3` on `Fin 2` (resp. `p = 2` on `Fin 3`) cannot
stand alone, hence forcing `ℓ`-divided factors of every order `ℓ ≥ 1` inside both infinite words. -/
theorem shirshov_sharpness_and_thue_corollaries :
    (∀ k p ℓ : ℕ, (p = 1 ∨ ℓ = 1) → shirshovThreshold k p ℓ = 1) ∧
      (∀ p ℓ : ℕ, 2 ≤ p → 2 ≤ ℓ →
        shirshovThreshold 1 p ℓ = p ∧
          ¬ (∃ u : List (Fin 1), u ≠ [] ∧ wordPow u p <:+: List.replicate (p - 1) 0) ∧
          ¬ (∃ v : List (Fin 1), v <:+: List.replicate (p - 1) 0 ∧ IsShirshovDivided ℓ v)) ∧
      (∀ k p ℓ : ℕ, 1 ≤ k → 2 ≤ p → 2 ≤ ℓ →
        ∃ w : List (Fin k), w.length = k * (p - 1) ∧
          ¬ (∃ u : List (Fin k), u ≠ [] ∧ wordPow u p <:+: w) ∧
          ¬ (∃ v : List (Fin k), v <:+: w ∧ IsShirshovDivided ℓ v)) ∧
      (∀ N ℓ : ℕ, 2 ≤ ℓ →
        ¬ ∃ v : List (Fin 2), v <:+: List.replicate N 0 ∧ IsShirshovDivided ℓ v) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ →
        (∃ v : List Bool, IsInfWordFactor thueMorse v ∧ IsShirshovDivided ℓ v) ∧
          ∃ v : List (Fin 3), IsInfWordFactor thueTernary v ∧ IsShirshovDivided ℓ v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k p ℓ h
    unfold shirshovThreshold; split_ifs with hc <;> omega
  · intro p ℓ hp hℓ
    have hth : shirshovThreshold 1 p ℓ = p := by
      unfold shirshovThreshold
      have hc : ¬ (p ≤ 1 ∨ ℓ ≤ 1) := by omega
      simp only [hc, ↓reduceIte, Nat.sub_self]
      cases ℓ with
      | zero => omega
      | succ ℓ' =>
        cases ℓ' with
        | zero => omega
        | succ ℓ'' => rfl
    refine ⟨hth, ?_, ?_⟩
    · rintro ⟨u, hune, hinf⟩
      have hlen := hinf.length_le
      rw [wordPow_length, List.length_replicate] at hlen
      have hu1 : 1 ≤ u.length := Nat.pos_of_ne_zero fun h => hune (List.eq_nil_of_length_eq_zero h)
      have : p * 1 ≤ p * u.length := Nat.mul_le_mul_left p hu1
      omega
    · rintro ⟨v, hvinf, hvdiv⟩
      exact not_isShirshovDivided_of_sorted hℓ
        (list_pairwise_sublist_of_infix (List.pairwise_replicate.mpr (Or.inr le_rfl)) hvinf) hvdiv
  · intro k p ℓ hk hp hℓ
    let w : List (Fin k) := (List.ofFn fun i : Fin k => List.replicate (p - 1) i).flatten
    have hw_len : w.length = k * (p - 1) := by
      simp [w, List.length_flatten, List.map_ofFn, List.sum_ofFn]
    have hw_sorted : w.Pairwise (· ≤ ·) := by
      dsimp only [w]
      rw [List.pairwise_flatten]
      refine ⟨fun l hl => ?_, ?_⟩
      · rw [List.mem_ofFn] at hl
        rcases hl with ⟨i, rfl⟩
        exact List.pairwise_replicate.mpr (Or.inr le_rfl)
      · rw [List.pairwise_ofFn]
        intro i j hij x hx y hy
        rw [List.mem_replicate] at hx hy
        rw [hx.right, hy.right]
        exact le_of_lt hij
    have hw_count : ∀ a : Fin k, w.count a = p - 1 := by
      intro a
      dsimp only [w]
      rw [List.count_flatten, List.map_ofFn, List.sum_ofFn]
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hia
        dsimp only [Function.comp_def]
        rw [List.count_replicate, beq_eq_false_iff_ne.mpr hia]; rfl
      · intro ha; exact absurd (Finset.mem_univ a) ha
    refine ⟨w, hw_len, ?_, ?_⟩
    · rintro ⟨u, hune, hinf⟩
      cases u with
      | nil => exact hune rfl
      | cons a u' =>
        have hcnt_le : (wordPow (a :: u') p).count a ≤ w.count a :=
          hinf.sublist.count_le a
        have hcnt_pow : ∀ m : ℕ, m ≤ (wordPow (a :: u') m).count a := fun m => by
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [wordPow, List.replicate_succ, List.flatten_cons, List.count_append]
            have h1 : 1 ≤ (a :: u').count a := by rw [List.count_cons_self]; omega
            change m + 1 ≤ (a :: u').count a + (wordPow (a :: u') m).count a
            omega
        have := hcnt_pow p
        rw [hw_count a] at hcnt_le
        omega
    · rintro ⟨v, hvinf, hvdiv⟩
      exact not_isShirshovDivided_of_sorted hℓ
        (list_pairwise_sublist_of_infix hw_sorted hvinf) hvdiv
  · intro N ℓ hℓ
    rintro ⟨v, hvinf, hvdiv⟩
    exact not_isShirshovDivided_of_sorted hℓ
      (list_pairwise_sublist_of_infix (List.pairwise_replicate.mpr (Or.inr le_rfl)) hvinf) hvdiv
  · intro ℓ hℓ
    constructor
    · let fBool : Bool → Fin 2 := fun b => if b then 1 else 0
      let gFin2 : Fin 2 → Bool := fun x => decide (x = 1)
      have hg_strict : StrictMono gFin2 := fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp_all [gFin2]
      have hgf : ∀ b : Bool, gFin2 (fBool b) = b := fun b => by cases b <;> rfl
      set N := shirshovThreshold 2 3 ℓ
      let w : List (Fin 2) := (wordSlice thueMorse 0 N).map fBool
      have hw_len : N ≤ w.length := by simp [w, wordSlice_length]
      have hw_back : w.map gFin2 = wordSlice thueMorse 0 N := by
        simp [w, List.map_map, Function.comp_def, hgf]
      rcases shirshov_unavoidability (k := 2) (p := 3) (ℓ := ℓ) (by decide) (by decide) hℓ w
          hw_len with ⟨u, hune, hupow⟩ | ⟨v, hvinf, hvdiv⟩
      · exfalso
        have h1 : (wordPow u 3).map gFin2 <:+: wordSlice thueMorse 0 N :=
          hw_back ▸ hupow.map gFin2
        rw [wordPow_map] at h1
        set u' := u.map gFin2
        have hcube : wordPow u' 3 = u' ++ u' ++ u' := by simp [wordPow, List.append_assoc]
        rw [hcube] at h1
        exact thueMorse_overlapFree_and_cubeFree.right u' (by simpa [u'] using hune)
          (isInfWordFactor_of_infix_wordSlice h1)
      · exact ⟨v.map gFin2, isInfWordFactor_of_infix_wordSlice (hw_back ▸ hvinf.map gFin2),
          isShirshovDivided_map_strictMono hg_strict hvdiv⟩
    · set N := shirshovThreshold 3 2 ℓ
      let w : List (Fin 3) := wordSlice thueTernary 0 N
      have hw_len : N ≤ w.length := by simp [w, wordSlice_length]
      rcases shirshov_unavoidability (k := 3) (p := 2) (ℓ := ℓ) (by decide) (by decide) hℓ w
          hw_len with ⟨u, hune, hupow⟩ | ⟨v, hvinf, hvdiv⟩
      · exfalso
        have hsq : wordPow u 2 = u ++ u := by simp [wordPow]
        rw [hsq] at hupow
        exact thueTernary_surjective_and_squareFree.right u hune
          (isInfWordFactor_of_infix_wordSlice hupow)
      · exact ⟨v, isInfWordFactor_of_infix_wordSlice hvinf, hvdiv⟩

end Cslib.Combinatorics.Words
