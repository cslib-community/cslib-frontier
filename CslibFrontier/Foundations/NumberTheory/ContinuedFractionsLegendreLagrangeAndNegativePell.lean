/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Floor

import Mathlib.FieldTheory.Finite.Basic

/-!
# Continued Fractions, Lamé, Lagrange, Legendre, Borel, Hurwitz, `√D`, and Negative Pell

Strictly zero-`Real`, zero-`Complex`, and computable (`0` `noncomputable` public declarations,
`assert_not_exists Real`, `assert_not_exists Complex`) formalization of rational continued
fractions, Diophantine approximation, periodic quadratic irrationals, and the negative Pell
equation:

1. **Canonical rational continued fractions, continuants, and Lamé's (1844) Fibonacci bound:**
   computable Euclidean expansion `ratCF : ℚ → ℤ × List ℕ` paired with `evalCF` via a canonical
   `∃!` bijection (`IsCanonicalCFTail`), unimodular continuants `p_{k + 1} q_k - p_k q_{k + 1} =
   (-1)^k`, coprimality, even/odd convergent sandwiching, and G. Lamé's sharp Fibonacci step and
   denominator bounds for Euclid's algorithm.
2. **Lagrange best approximation, Legendre's `1 / (2 q²)` criterion, Borel, and Hurwitz:**
   J.-L. Lagrange's (1798) first and second laws of best rational approximation over `ℚ`,
   A.-M. Legendre's (1798) sharp `(2 q²)⁻¹` convergent criterion (post-processing kernel of Shor's
   order-finding and Wiener's low-exponent RSA algorithms), É. Borel's (1903) sharp two-convergent
   `(2 q²)⁻¹` theorem, and the A. Hurwitz (1891) / É. Borel (1903) sharp three-convergent
   `5 (r - p / q)² q⁴ < 1` theorem. Unlike the `ℝ`-based Diophantine approximation modules
   `CslibFrontier/Foundations/NumberTheory/ContinuedFractions/BestApproximation.lean` and
   `Mathlib.NumberTheory.DiophantineApproximation.{Basic,ContinuedFractions,Hurwitz}` (which import
   `Real` and omit `∀ C > 5` Hurwitz sharpness and Borel's two/three-convergent theorems) and the
   zero-`Real` lazy `Stream'.Seq` `GenContFract` API in `Mathlib.Algebra.ContinuedFractions.*`
   (which lacks a finite canonical `List ℕ` `getLast ≥ 2` `∃!` bijection, Lamé sharpness, and
   Borel/Hurwitz bounds), everything here is finite and computable over `ℚ`.
3. **Lagrange's (1770) periodic `√D` palindrome and complete negative Pell `iff`:**
   computable Gauss–Lagrange periodic expansion of `√D` for non-square `D : ℕ` (`1 ≤ ℓ ≤ 2 D`,
   `Q_k = 1 ↔ ℓ ∣ k`, pure periodicity, central palindrome `a_i = a_{ℓ - i}`, and norm law
   `p_k² - D q_k² = (-1)^{k + 1} Q_{k + 1}`), constructive fundamental positive Pell solution
   (complementing the nonconstructive `Nat.find` positive-Pell API in `Mathlib.NumberTheory.Pell`,
   where `√D` continued fractions and negative Pell remain `TODO`, and the `d = a² - 1` case in
   `Mathlib.NumberTheory.PellMatiyasevic`), complete negative Pell solvability equivalence
   `x² - D y² = -1 ↔ Odd (sqrtCFPeriod D)` with unique least positive solution, Legendre's (1785)
   solvability theorem for primes `p ≡ 1 (mod 4)`, `q ≡ 3 (mod 4)` modular obstruction, and the
   `D = 34` integral Hasse-principle counterexample.

## Main definitions

* `ratCFTail`: computable Euclidean tail expansion of a proper fraction `p / q`.
* `ratCF`: canonical finite simple continued fraction `(⌊r⌋, as)` of `r : ℚ`.
* `evalCFTail`: rational evaluation of a continued-fraction tail `1 / (a₁ + 1 / …)`.
* `evalCF`: rational evaluation `a₀ + evalCFTail as` of `[a₀; as]`.
* `IsCanonicalCFTail`: canonical tail predicate requiring positive partial quotients and final
  partial quotient `≥ 2` when nonempty.
* `cfConvState`: continuant state pair `((p_{k - 1}, q_{k - 1}), (p_k, q_k))` of `[a₀; as]`.
* `cfConvNum`: `k`-th convergent numerator `p_k`.
* `cfConvDen`: `k`-th convergent denominator `q_k`.
* `euclidSteps`: division-step count of Euclid's algorithm on `(a, b)`.
* `quadCFStep`: Gauss–Lagrange step on `(P_k + √D) / Q_k` returning `(a_k, P_{k + 1}, Q_{k + 1})`.
* `sqrtCFState`: `k`-th state `(P_k, Q_k)` in the periodic continued fraction of `√D`.
* `sqrtCFQuot`: `k`-th partial quotient `a_k` of `√D`.
* `sqrtCFPeriodLoop`: bounded fuel loop finding the first return `Q_k = 1`.
* `sqrtCFPeriod`: minimal continued-fraction period `ℓ` of `√D`.
* `sqrtCFConvState`: `k`-th convergent state pair of `√D`.
* `sqrtCFConvNum`: `k`-th convergent numerator of `√D`.
* `sqrtCFConvDen`: `k`-th convergent denominator of `√D`.

## Main results

* `existsUnique_canonical_ratCF`: canonical continued-fraction existence and uniqueness (`∃!`) for
  every `r : ℚ`.
* `cfConv_det_coprime_sandwich_and_fib`: continuant determinant, coprimality, terminal reduced
  fraction, even/odd sandwiching, and Fibonacci lower bounds.
* `lame_euclidSteps_fib_bound_and_sharp`: Lamé's Fibonacci step bound for Euclid's algorithm and
  sharpness on consecutive Fibonacci pairs.
* `lagrange_best_approximation_rat`: Lagrange's first and second laws of best rational approximation
  over `ℚ`.
* `legendre_convergent_of_lt_inv_two_sq_and_sharp`: Legendre's `|r - p / q| < (2 q²)⁻¹` convergent
  criterion and equality sharpness at `r = 1 / 2`.
* `borel_two_convergent_and_sharp`: Borel's sharp two-convergent `(2 q²)⁻¹` theorem and `∀ C > 2`
  counterexamples via `evalCF 0 [M, 1, 1, M]`.
* `hurwitz_three_convergent_five_and_sharp`: the A. Hurwitz (1891) / É. Borel (1903) sharp
  three-convergent `5 (r - p / q)² q⁴ < 1` theorem and `∀ C > 5` Fibonacci counterexamples.
* `lagrange_sqrtCF_periodic_palindrome_and_norm`: Lagrange's periodicity, `Q_k = 1 ↔ ℓ ∣ k`, central
  palindrome, and norm identity for `√D`.
* `lagrange_sqrtCF_fundamental_pell`: constructive least positive solution of `x² - D y² = 1` from
  `sqrtCFPeriod D`.
* `negative_pell_solvable_iff_odd_period`: complete `x² - D y² = -1 ↔ Odd (sqrtCFPeriod D)`
  equivalence and least positive solution.
* `negative_pell_prime_one_mod_four_and_hasse_thirty_four`: Legendre's prime `p ≡ 1 (mod 4)`
  solvability, `q ≡ 3 (mod 4)` obstruction, and the `D = 34` integral Hasse-principle failure.

## References

* G. Lamé, *Note sur la limite du nombre des divisions dans la recherche du plus grand commun
  diviseur entre deux nombres entiers*, C. R. Acad. Sci. Paris 19 (1844), 867–870.
* J.-L. Lagrange, *Solution d'un problème d'arithmétique*, Miscellanea Taurinensia 4
  (1766–1769, pub. 1773; Œuvres I, 671–731); *Additions au mémoire sur la résolution des
  équations numériques*, Hist. Acad. Roy. Sci. Belles-Lettres Berlin 24 (1768, pub. 1770),
  111–180 (Œuvres II, 581–652); *Additions aux Éléments d'Algèbre d'Euler* (Lyon, 1774);
  *Traité de la résolution des équations numériques de tous les degrés* (Paris, 1798).
* A.-M. Legendre, *Recherches d'analyse indéterminée*, Hist. Acad. Roy. Sci. Paris 1785
  (pub. 1788), 465–559; *Essai sur la théorie des nombres* (Paris: Duprat, 1798).
* A. Hurwitz, *Ueber die angenäherte Darstellung der Irrationalzahlen durch rationale Brüche*,
  Math. Ann. 39 (1891), 279–284.
* É. Borel, *Contribution à l'analyse arithmétique du continu*, J. Math. Pures Appl. (5) 9
  (1903), 329–375.
* O. Perron, *Die Lehre von den Kettenbrüchen* (Teubner, 1913); G. H. Hardy and E. M. Wright,
  *An Introduction to the Theory of Numbers* (Ch. X, Theorems 184 and 193).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.ContinuedFractionsAndNegPell

/-! ### 1. Canonical rational continued fractions, continuants, and G. Lamé's (1844) bound -/

/-- Computable Euclidean tail expansion of a proper fraction `0 ≤ p < q` into positive partial
quotients ending in `≥ 2` whenever nonempty. -/
@[expose] def ratCFTail (p q : ℕ) : List ℕ :=
  if _h : p = 0 then []
  else (q / p) :: ratCFTail (q % p) p
termination_by p
decreasing_by exact Nat.mod_lt q (Nat.pos_of_ne_zero _h)

/-- Computable canonical simple continued fraction `[a₀; a₁, …, a_L]` of `r : ℚ`. -/
@[expose] def ratCF (r : ℚ) : ℤ × List ℕ :=
  let a₀ : ℤ := ⌊r⌋
  let f : ℚ := r - (a₀ : ℚ)
  (a₀, ratCFTail f.num.natAbs f.den)

/-- Computable evaluation of a continued-fraction tail `[a₁, …, a_L]` to `1 / (a₁ + 1 / …)`. -/
@[expose] def evalCFTail : List ℕ → ℚ
  | [] => 0
  | a :: as => ((a : ℚ) + evalCFTail as)⁻¹

/-- Computable evaluation `evalCF a₀ [a₁, …, a_L] = a₀ + 1 / (a₁ + …)` in `ℚ`. -/
@[expose] def evalCF (a₀ : ℤ) (as : List ℕ) : ℚ :=
  (a₀ : ℚ) + evalCFTail as

/-- Canonical tail predicate: all partial quotients are `≥ 1` and the final entry (if any) is
`≥ 2` (eliminating the `[…, a, 1] = […, a + 1]` ambiguity). -/
@[expose] def IsCanonicalCFTail (as : List ℕ) : Prop :=
  (∀ a ∈ as, 1 ≤ a) ∧ ∀ h : as ≠ [], 2 ≤ as.getLast h

private theorem evalCFTail_nonneg : ∀ as : List ℕ, 0 ≤ evalCFTail as
  | [] => le_rfl
  | a :: as => inv_nonneg.mpr (add_nonneg (Nat.cast_nonneg a) (evalCFTail_nonneg as))

private theorem isCanonicalCFTail_of_cons {a : ℕ} {as : List ℕ}
    (h : IsCanonicalCFTail (a :: as)) : IsCanonicalCFTail as := by
  refine ⟨fun x hx => h.left x (List.mem_cons_of_mem a hx), fun hne => ?_⟩
  have hlast := h.right (List.cons_ne_nil a as)
  rwa [List.getLast_cons hne] at hlast

private theorem isCanonicalCFTail_drop {as : List ℕ} (h : IsCanonicalCFTail as) :
    ∀ k : ℕ, IsCanonicalCFTail (as.drop k)
  | 0 => h
  | k + 1 => by
      cases as with
      | nil => exact ⟨fun _ hx => False.elim (List.not_mem_nil hx), fun hne => False.elim (hne rfl)⟩
      | cons _ _ => exact isCanonicalCFTail_drop (isCanonicalCFTail_of_cons h) k

private theorem evalCFTail_pos_and_lt_one :
    ∀ {as : List ℕ}, IsCanonicalCFTail as → as ≠ [] → 0 < evalCFTail as ∧ evalCFTail as < 1
  | [], _, hne => False.elim (hne rfl)
  | [a], hcan, _ => by
      have ha : 2 ≤ a := hcan.right (List.cons_ne_nil a [])
      have ha' : (1 : ℚ) < (a : ℚ) + 0 := by exact_mod_cast (by omega : 1 < a + 0)
      exact ⟨inv_pos.mpr (zero_lt_one.trans ha'), inv_lt_one_of_one_lt₀ ha'⟩
  | a :: b :: bs, hcan, _ => by
      have ha : 1 ≤ a := hcan.left a List.mem_cons_self
      have hb := evalCFTail_pos_and_lt_one (isCanonicalCFTail_of_cons hcan) (List.cons_ne_nil b bs)
      have hden : (1 : ℚ) < (a : ℚ) + evalCFTail (b :: bs) := by
        have haq : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
        linarith [hb.left]
      exact ⟨inv_pos.mpr (zero_lt_one.trans hden), inv_lt_one_of_one_lt₀ hden⟩

private theorem evalCFTail_lt_one {as : List ℕ} (hcan : IsCanonicalCFTail as) :
    evalCFTail as < 1 := by
  by_cases hne : as = []
  · subst hne; exact zero_lt_one
  · exact (evalCFTail_pos_and_lt_one hcan hne).right

private theorem floor_add_evalCFTail (z : ℤ) {as : List ℕ} (hcan : IsCanonicalCFTail as) :
    ⌊(z : ℚ) + evalCFTail as⌋ = z := by
  rw [Int.floor_eq_iff]
  exact ⟨by linarith [evalCFTail_nonneg as], by linarith [evalCFTail_lt_one hcan]⟩

private theorem canonical_tail_eq_of_evalCFTail_eq :
    ∀ {as bs : List ℕ}, IsCanonicalCFTail as → IsCanonicalCFTail bs →
      evalCFTail as = evalCFTail bs → as = bs
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, hbs, heq => by
      have hpos := (evalCFTail_pos_and_lt_one hbs (List.cons_ne_nil b bs)).left
      exact False.elim ((ne_of_gt hpos) heq.symm)
  | a :: as, [], has, _, heq => by
      have hpos := (evalCFTail_pos_and_lt_one has (List.cons_ne_nil a as)).left
      exact False.elim ((ne_of_gt hpos) heq)
  | a :: as, b :: bs, has, hbs, heq => by
      have has' := isCanonicalCFTail_of_cons has
      have hbs' := isCanonicalCFTail_of_cons hbs
      have hinv : (a : ℚ) + evalCFTail as = (b : ℚ) + evalCFTail bs := inv_inj.mp heq
      have hfl_a : ⌊((a : ℤ) : ℚ) + evalCFTail as⌋ = (a : ℤ) := floor_add_evalCFTail (a : ℤ) has'
      have hfl_b : ⌊((b : ℤ) : ℚ) + evalCFTail bs⌋ = (b : ℤ) := floor_add_evalCFTail (b : ℤ) hbs'
      have hab_z : (a : ℤ) = (b : ℤ) := by
        rw [← hfl_a, ← hfl_b]
        simp only [Int.cast_natCast, hinv]
      have hab : a = b := Int.ofNat.inj hab_z
      subst hab
      exact congrArg (a :: ·) (canonical_tail_eq_of_evalCFTail_eq has' hbs' (add_left_cancel hinv))

private theorem ratCFTail_spec :
    ∀ (p q : ℕ), p < q →
      (p = 0 → ratCFTail p q = []) ∧
      (p ≠ 0 → ratCFTail p q ≠ []) ∧
      IsCanonicalCFTail (ratCFTail p q) ∧
      evalCFTail (ratCFTail p q) = (p : ℚ) / (q : ℚ) := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro q hpq
    by_cases hp0 : p = 0
    · subst hp0
      have h0 : ratCFTail 0 q = [] := by rw [ratCFTail]; simp only [↓reduceDIte]
      rw [h0]
      exact ⟨fun _ => rfl, fun h => False.elim (h rfl),
        ⟨fun _ hx => False.elim (List.not_mem_nil hx), fun hne => False.elim (hne rfl)⟩,
        by simp only [evalCFTail, Nat.cast_zero, zero_div]⟩
    · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
      have hmod_lt : q % p < p := Nat.mod_lt q hp_pos
      obtain ⟨h0_sub, hne_sub, hcan_sub, heval_sub⟩ := ih (q % p) hmod_lt p hmod_lt
      have hunf : ratCFTail p q = (q / p) :: ratCFTail (q % p) p := by
        rw [ratCFTail]; simp only [hp0, ↓reduceDIte]
      have hqp_ge1 : 1 ≤ q / p := (Nat.le_div_iff_mul_le hp_pos).mpr (by omega)
      refine ⟨fun h => False.elim (hp0 h), ?_, ?_, ?_⟩
      · intro _
        rw [hunf]
        exact List.cons_ne_nil _ _
      · rw [hunf]
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hqp_ge1
          · exact hcan_sub.left x hx'
        · intro _
          by_cases hrem : q % p = 0
          · have hnil : ratCFTail (q % p) p = [] := h0_sub hrem
            simp only [hnil, List.getLast_singleton]
            have hdiv_eq : p * (q / p) = q := by
              have hdm := Nat.div_add_mod q p
              omega
            by_contra hlt2
            have h1 : q / p ≤ 1 := by omega
            have hle : p * (q / p) ≤ p * 1 := Nat.mul_le_mul_left p h1
            omega
          · have hsub_ne : ratCFTail (q % p) p ≠ [] := hne_sub hrem
            rw [List.getLast_cons hsub_ne]
            exact hcan_sub.right hsub_ne
      · rw [hunf, evalCFTail, heval_sub]
        have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
        have hdm : (p : ℚ) * ((q / p : ℕ) : ℚ) + ((q % p : ℕ) : ℚ) = (q : ℚ) := by
          exact_mod_cast Nat.div_add_mod q p
        have hsum : ((q / p : ℕ) : ℚ) + ((q % p : ℕ) : ℚ) / (p : ℚ) = (q : ℚ) / (p : ℚ) := by
          field_simp [hp_q]
          linarith
        rw [hsum, inv_div]

/-- Exact canonical continued-fraction bijection (`∃!`): every `r : ℚ` has a unique canonical
representation `(a₀, as)` with `evalCF a₀ as = r`, computed by `ratCF r`. -/
theorem existsUnique_canonical_ratCF (r : ℚ) :
    IsCanonicalCFTail (ratCF r).snd ∧
    evalCF (ratCF r).fst (ratCF r).snd = r ∧
    ∃! p : ℤ × List ℕ, IsCanonicalCFTail p.snd ∧ evalCF p.fst p.snd = r := by
  let a₀ : ℤ := ⌊r⌋
  let f : ℚ := r - (a₀ : ℚ)
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le r)
  have hf1 : f < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one r)
  have hnum_nn : 0 ≤ f.num := Rat.num_nonneg.mpr hf0
  have hnatAbs_cast : (f.num.natAbs : ℤ) = f.num := Int.natAbs_of_nonneg hnum_nn
  have hf_eq : ((f.num.natAbs : ℕ) : ℚ) / (f.den : ℚ) = f := by
    have h1 : ((f.num.natAbs : ℕ) : ℚ) = (f.num : ℚ) := by
      rw [← Int.cast_natCast, hnatAbs_cast]
    rw [h1, Rat.num_div_den]
  have hp_lt_q : f.num.natAbs < f.den := by
    have hden_q : (0 : ℚ) < (f.den : ℚ) := by exact_mod_cast f.den_pos
    have hlt : ((f.num.natAbs : ℕ) : ℚ) < (f.den : ℚ) :=
      (div_lt_one hden_q).mp (hf_eq.trans_lt hf1)
    exact_mod_cast hlt
  obtain ⟨_, _, hcan, heval⟩ := ratCFTail_spec f.num.natAbs f.den hp_lt_q
  have heval_r : evalCF (ratCF r).fst (ratCF r).snd = r := by
    change (a₀ : ℚ) + evalCFTail (ratCFTail f.num.natAbs f.den) = r
    rw [heval, hf_eq]
    dsimp only [f]
    ring
  refine ⟨hcan, heval_r, ⟨ratCF r, ⟨hcan, heval_r⟩, ?_⟩⟩
  rintro ⟨b₀, bs⟩ ⟨hbs_can, hbs_eval⟩
  have hb₀_eq : b₀ = (ratCF r).fst := by
    have h1 : ⌊evalCF b₀ bs⌋ = b₀ := floor_add_evalCFTail b₀ hbs_can
    rw [hbs_eval] at h1
    exact h1.symm
  have htail_val : evalCFTail bs = evalCFTail (ratCF r).snd := by
    have hsum : (b₀ : ℚ) + evalCFTail bs = ((ratCF r).fst : ℚ) + evalCFTail (ratCF r).snd :=
      hbs_eval.trans heval_r.symm
    rw [hb₀_eq] at hsum
    exact add_left_cancel hsum
  have hbs_eq : bs = (ratCF r).snd :=
    canonical_tail_eq_of_evalCFTail_eq hbs_can hcan htail_val
  exact Prod.ext hb₀_eq hbs_eq

/-- Computable continuant state `((p_{k - 1}, q_{k - 1}), (p_k, q_k))` after processing the first
`k` tail partial quotients of `[a₀; as]`. -/
@[expose] def cfConvState (a₀ : ℤ) (as : List ℕ) : ℕ → (ℤ × ℕ) × (ℤ × ℕ)
  | 0 => ((1, 0), (a₀, 1))
  | k + 1 =>
      let ((pPrev, qPrev), (pCur, qCur)) := cfConvState a₀ as k
      match as.drop k with
      | [] => ((pPrev, qPrev), (pCur, qCur))
      | a :: _ =>
          ((pCur, qCur), ((a : ℤ) * pCur + pPrev, a * qCur + qPrev))

/-- `k`-th convergent numerator `p_k : ℤ` of `[a₀; as]`. -/
@[expose] def cfConvNum (a₀ : ℤ) (as : List ℕ) (k : ℕ) : ℤ :=
  let (_, (p, _)) := cfConvState a₀ as k
  p

/-- `k`-th convergent denominator `q_k : ℕ` of `[a₀; as]`. -/
@[expose] def cfConvDen (a₀ : ℤ) (as : List ℕ) (k : ℕ) : ℕ :=
  let (_, (_, q)) := cfConvState a₀ as k
  q

private theorem drop_eq_cons_of_lt {α : Type*} :
    ∀ (as : List α) (k : ℕ), k < as.length →
      ∃ a : α, as.drop k = a :: as.drop (k + 1) ∧ a ∈ as
  | [], _, hk => by simp only [List.length_nil] at hk; omega
  | a :: _, 0, _ => ⟨a, rfl, List.mem_cons_self⟩
  | a :: as, k + 1, hk => by
      simp only [List.length_cons] at hk
      obtain ⟨x, hx_drop, hx_mem⟩ := drop_eq_cons_of_lt as k (by omega)
      exact ⟨x, hx_drop, List.mem_cons_of_mem a hx_mem⟩

private theorem cfConvState_invariants (a₀ : ℤ) {as : List ℕ} (hpos : ∀ a ∈ as, 1 ≤ a) :
    ∀ k : ℕ, k ≤ as.length →
      let st := cfConvState a₀ as k
      st.snd.fst * (st.fst.snd : ℤ) - st.fst.fst * (st.snd.snd : ℤ) = -((-1 : ℤ) ^ k) ∧
      Nat.fib k ≤ st.fst.snd ∧
      Nat.fib (k + 1) ≤ st.snd.snd ∧
      evalCF a₀ as =
        ((st.snd.fst : ℚ) + (st.fst.fst : ℚ) * evalCFTail (as.drop k)) /
          ((st.snd.snd : ℚ) + (st.fst.snd : ℚ) * evalCFTail (as.drop k)) := by
  intro k
  induction k with
  | zero =>
      intro _
      dsimp only [cfConvState, evalCF]
      refine ⟨by ring, ?_, ?_, ?_⟩
      · simp only [Nat.fib_zero, le_rfl]
      · simp only [zero_add, Nat.fib_one, le_rfl]
      · simp only [List.drop_zero, Int.cast_one, one_mul, Nat.cast_one, Nat.cast_zero, zero_mul,
          add_zero, div_one]
  | succ k ih =>
      intro hk1
      obtain ⟨hdet, hfib_prev, hfib_cur, heval⟩ := ih (by omega)
      obtain ⟨a, hdrop, ha_mem⟩ := drop_eq_cons_of_lt as k (by omega)
      have ha1 : 1 ≤ a := hpos a ha_mem
      have hst : cfConvState a₀ as (k + 1) =
          ((cfConvState a₀ as k).snd,
            ((a : ℤ) * (cfConvState a₀ as k).snd.fst + (cfConvState a₀ as k).fst.fst,
              a * (cfConvState a₀ as k).snd.snd + (cfConvState a₀ as k).fst.snd)) := by
        simp only [cfConvState, hdrop]
      dsimp only
      rw [hst]
      dsimp only
      refine ⟨?_, hfib_cur, ?_, ?_⟩
      · push_cast
        rw [pow_succ]
        linear_combination -hdet
      · rw [Nat.fib_add_two]
        have hmul : 1 * (cfConvState a₀ as k).snd.snd ≤ a * (cfConvState a₀ as k).snd.snd :=
          Nat.mul_le_mul_right _ ha1
        omega
      · rw [heval, hdrop, evalCFTail]
        set t : ℚ := evalCFTail (as.drop (k + 1))
        have ht_nn : 0 ≤ t := evalCFTail_nonneg _
        have ha_q : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha1
        have hat_pos : (0 : ℚ) < (a : ℚ) + t := by linarith
        have hat_ne : (a : ℚ) + t ≠ 0 := ne_of_gt hat_pos
        have hq_pos : 1 ≤ (cfConvState a₀ as k).snd.snd :=
          (Nat.fib_pos.mpr (Nat.succ_pos k)).trans_le hfib_cur
        have hq_q : (1 : ℚ) ≤ ((cfConvState a₀ as k).snd.snd : ℚ) := by exact_mod_cast hq_pos
        have hprev_nn : (0 : ℚ) ≤ ((cfConvState a₀ as k).fst.snd : ℚ) :=
          Nat.cast_nonneg _
        have hden1_pos : (0 : ℚ) <
            ((cfConvState a₀ as k).snd.snd : ℚ) +
              ((cfConvState a₀ as k).fst.snd : ℚ) * ((a : ℚ) + t)⁻¹ := by
          have hterm : 0 ≤ ((cfConvState a₀ as k).fst.snd : ℚ) * ((a : ℚ) + t)⁻¹ :=
            mul_nonneg hprev_nn (inv_nonneg.mpr (le_of_lt hat_pos))
          linarith
        have hden2_pos : (0 : ℚ) <
            ((a * (cfConvState a₀ as k).snd.snd + (cfConvState a₀ as k).fst.snd : ℕ) : ℚ) +
              ((cfConvState a₀ as k).snd.snd : ℚ) * t := by
          push_cast
          nlinarith
        rw [div_eq_div_iff (ne_of_gt hden1_pos) (ne_of_gt hden2_pos)]
        push_cast
        field_simp [hat_ne]
        ring

private theorem eq_num_den_of_div_eq {r : ℚ} {p : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hgcd : Int.gcd p q = 1) (heq : r = (p : ℚ) / (q : ℚ)) :
    p = r.num ∧ q = r.den := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt r.den_pos)
  have hdiv : (r.num : ℚ) / (r.den : ℚ) = (p : ℚ) / (q : ℚ) :=
    (Rat.num_div_den r).trans heq
  have hmul_q : (r.num : ℚ) * (q : ℚ) = (p : ℚ) * (r.den : ℚ) :=
    (div_eq_div_iff hr0 hq0).mp hdiv
  have hmul_z : r.num * (q : ℤ) = p * (r.den : ℤ) := by exact_mod_cast hmul_q
  have hmul_n : r.num.natAbs * q = p.natAbs * r.den := by
    have habs := congrArg Int.natAbs hmul_z
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using habs
  have hcop_pq : Nat.Coprime p.natAbs q := hgcd
  have hcop_r : Nat.Coprime r.num.natAbs r.den := r.reduced
  have hdvd1 : q ∣ r.den := by
    refine hcop_pq.symm.dvd_of_dvd_mul_left ?_
    exact ⟨r.num.natAbs, by nlinarith⟩
  have hdvd2 : r.den ∣ q := by
    refine hcop_r.symm.dvd_of_dvd_mul_left ?_
    exact ⟨p.natAbs, by nlinarith⟩
  have hq_eq : q = r.den := Nat.dvd_antisymm hdvd1 hdvd2
  rw [hq_eq] at hmul_z
  have hrz : (r.den : ℤ) ≠ 0 := by exact_mod_cast ne_of_gt r.den_pos
  exact ⟨mul_right_cancel₀ hrz hmul_z.symm, hq_eq⟩

private theorem eq_of_div_eq_of_coprime {p₁ p₂ : ℤ} {q₁ q₂ : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hc₁ : Int.gcd p₁ q₁ = 1) (hc₂ : Int.gcd p₂ q₂ = 1)
    (heq : (p₁ : ℚ) / (q₁ : ℚ) = (p₂ : ℚ) / (q₂ : ℚ)) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  set r : ℚ := (p₁ : ℚ) / (q₁ : ℚ)
  obtain ⟨hp₁, hq₁_eq⟩ := eq_num_den_of_div_eq hq₁ hc₁ (show r = _ from rfl)
  obtain ⟨hp₂, hq₂_eq⟩ := eq_num_den_of_div_eq hq₂ hc₂ heq
  exact ⟨hp₁.trans hp₂.symm, hq₁_eq.trans hq₂_eq.symm⟩

private theorem gcd_eq_one_of_bezout_unit {p a b : ℤ} {q : ℕ}
    (hdet : (p * b - a * (q : ℤ)).natAbs = 1) :
    Int.gcd p q = 1 := by
  apply Nat.eq_one_of_dvd_one
  rw [← hdet]
  have hd1 : (Int.gcd p q : ℤ) ∣ p := Int.gcd_dvd_left p (q : ℤ)
  have hd2 : (Int.gcd p q : ℤ) ∣ (q : ℤ) := Int.gcd_dvd_right p (q : ℤ)
  exact Int.natCast_dvd_natCast.mp
    (Int.dvd_natAbs.mpr (dvd_sub (hd1.mul_right b) (hd2.mul_left a)))

/-- Continuant unimodular determinant `p_{k+1} q_k - p_k q_{k+1} = (-1)^k`, coprimality, terminal
equality `(p_L, q_L) = (r.num, r.den)`, even/odd convergent sandwich, and Fibonacci denominator
growth `Nat.fib (k + 1) ≤ q_k`. -/
theorem cfConv_det_coprime_sandwich_and_fib (r : ℚ) :
    let a₀ := (ratCF r).fst
    let as := (ratCF r).snd
    cfConvNum a₀ as as.length = r.num ∧
    cfConvDen a₀ as as.length = r.den ∧
    (∀ k : ℕ, k ≤ as.length →
      1 ≤ cfConvDen a₀ as k ∧
      Nat.fib (k + 1) ≤ cfConvDen a₀ as k ∧
      Int.gcd (cfConvNum a₀ as k) (cfConvDen a₀ as k) = 1 ∧
      (Even k → (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ) ≤ r) ∧
      (Odd k → r ≤ (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ))) ∧
    (∀ k : ℕ, k + 1 ≤ as.length →
      cfConvNum a₀ as (k + 1) * (cfConvDen a₀ as k : ℤ) -
        cfConvNum a₀ as k * (cfConvDen a₀ as (k + 1) : ℤ) = (-1 : ℤ) ^ k) ∧
    (1 ≤ as.length → Nat.fib (as.length + 2) ≤ r.den) := by
  obtain ⟨hcan, heval_cf, _⟩ := existsUnique_canonical_ratCF r
  set a₀ := (ratCF r).fst
  set as := (ratCF r).snd
  have hmain : ∀ k : ℕ, k ≤ as.length →
      1 ≤ cfConvDen a₀ as k ∧
      Nat.fib (k + 1) ≤ cfConvDen a₀ as k ∧
      Int.gcd (cfConvNum a₀ as k) (cfConvDen a₀ as k) = 1 ∧
      (Even k → (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ) ≤ r) ∧
      (Odd k → r ≤ (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ)) := by
    intro k hk
    obtain ⟨hdet, _, hfib_cur, hmob⟩ := cfConvState_invariants a₀ hcan.left k hk
    have hq_ge1 : 1 ≤ cfConvDen a₀ as k :=
      (Nat.fib_pos.mpr (Nat.succ_pos k)).trans_le hfib_cur
    have hdet_abs : ((cfConvNum a₀ as k) * ((cfConvState a₀ as k).fst.snd : ℤ) -
        (cfConvState a₀ as k).fst.fst * (cfConvDen a₀ as k : ℤ)).natAbs = 1 := by
      change ((cfConvState a₀ as k).snd.fst * ((cfConvState a₀ as k).fst.snd : ℤ) -
        (cfConvState a₀ as k).fst.fst * ((cfConvState a₀ as k).snd.snd : ℤ)).natAbs = 1
      rw [hdet, Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow]
    have hcop : Int.gcd (cfConvNum a₀ as k) (cfConvDen a₀ as k) = 1 :=
      gcd_eq_one_of_bezout_unit hdet_abs
    set t : ℚ := evalCFTail (as.drop k)
    have ht_nn : 0 ≤ t := evalCFTail_nonneg _
    have hq_pos : (0 : ℚ) < (cfConvDen a₀ as k : ℚ) := by exact_mod_cast hq_ge1
    have hden_pos : (0 : ℚ) <
        (cfConvDen a₀ as k : ℚ) + ((cfConvState a₀ as k).fst.snd : ℚ) * t := by
      have hterm : 0 ≤ ((cfConvState a₀ as k).fst.snd : ℚ) * t :=
        mul_nonneg (Nat.cast_nonneg _) ht_nn
      linarith
    have hdiff : r - (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ) =
        ((-1 : ℚ) ^ k * t) /
          ((cfConvDen a₀ as k : ℚ) *
            ((cfConvDen a₀ as k : ℚ) + ((cfConvState a₀ as k).fst.snd : ℚ) * t)) := by
      have hr_eq : r = ((cfConvNum a₀ as k : ℚ) + ((cfConvState a₀ as k).fst.fst : ℚ) * t) /
          ((cfConvDen a₀ as k : ℚ) + ((cfConvState a₀ as k).fst.snd : ℚ) * t) :=
        heval_cf.symm.trans hmob
      have hdet_q : ((cfConvState a₀ as k).fst.fst : ℚ) * (cfConvDen a₀ as k : ℚ) -
          (cfConvNum a₀ as k : ℚ) * ((cfConvState a₀ as k).fst.snd : ℚ) = (-1 : ℚ) ^ k := by
        have hz : (cfConvState a₀ as k).fst.fst * (cfConvDen a₀ as k : ℤ) -
            (cfConvNum a₀ as k) * ((cfConvState a₀ as k).fst.snd : ℤ) = (-1 : ℤ) ^ k := by
          change (cfConvState a₀ as k).fst.fst * ((cfConvState a₀ as k).snd.snd : ℤ) -
            (cfConvState a₀ as k).snd.fst * ((cfConvState a₀ as k).fst.snd : ℤ) = (-1 : ℤ) ^ k
          linarith
        exact_mod_cast hz
      rw [hr_eq]
      field_simp [ne_of_gt hq_pos, ne_of_gt hden_pos]
      linear_combination t * hdet_q
    refine ⟨hq_ge1, hfib_cur, hcop, ?_, ?_⟩
    · intro heven
      have hpow : (-1 : ℚ) ^ k = 1 := heven.neg_one_pow
      have hnn : 0 ≤ r - (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ) := by
        rw [hdiff, hpow, one_mul]
        exact div_nonneg ht_nn (mul_pos hq_pos hden_pos).le
      linarith
    · intro hodd
      have hpow : (-1 : ℚ) ^ k = -1 := hodd.neg_one_pow
      have hnp : r - (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ) ≤ 0 := by
        rw [hdiff, hpow, neg_one_mul, neg_div]
        exact neg_nonpos.mpr (div_nonneg ht_nn (mul_pos hq_pos hden_pos).le)
      linarith
  obtain ⟨hqL_ge1, _, hcopL, _, _⟩ := hmain as.length le_rfl
  obtain ⟨_, _, _, hmobL⟩ := cfConvState_invariants a₀ hcan.left as.length le_rfl
  have hr_div : r = (cfConvNum a₀ as as.length : ℚ) / (cfConvDen a₀ as as.length : ℚ) := by
    have hdrop_nil : as.drop as.length = [] := List.drop_length
    rw [hdrop_nil, evalCFTail, mul_zero, add_zero, mul_zero, add_zero] at hmobL
    exact heval_cf.symm.trans hmobL
  obtain ⟨hnumL, hdenL⟩ := eq_num_den_of_div_eq hqL_ge1 hcopL hr_div
  refine ⟨hnumL, hdenL, hmain, ?_, ?_⟩
  · intro k hk1
    obtain ⟨hdet_next, _, _, _⟩ := cfConvState_invariants a₀ hcan.left (k + 1) hk1
    obtain ⟨a, hdrop, _⟩ := drop_eq_cons_of_lt as k (by omega)
    have hst_fst : (cfConvState a₀ as (k + 1)).fst = (cfConvState a₀ as k).snd := by
      simp only [cfConvState, hdrop]
    change (cfConvState a₀ as (k + 1)).snd.fst * ((cfConvState a₀ as k).snd.snd : ℤ) -
      (cfConvState a₀ as k).snd.fst * ((cfConvState a₀ as (k + 1)).snd.snd : ℤ) = (-1 : ℤ) ^ k
    rw [← hst_fst]
    rw [pow_succ] at hdet_next
    linarith
  · intro hlen1
    have hne : as ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨m, hm_len⟩ : ∃ m : ℕ, as.length = m + 1 := ⟨as.length - 1, by omega⟩
    obtain ⟨_, hfib_prev, hfib_cur, _⟩ :=
      cfConvState_invariants a₀ hcan.left m (by omega)
    have hdrop_last : as.drop m = [as.getLast hne] := by
      have hd := List.drop_length_sub_one hne
      simpa only [hm_len, add_tsub_cancel_right] using hd
    have hlast_ge2 : 2 ≤ as.getLast hne := hcan.right hne
    have hden_step : cfConvDen a₀ as (m + 1) =
        as.getLast hne * (cfConvState a₀ as m).snd.snd + (cfConvState a₀ as m).fst.snd := by
      simp only [cfConvDen, cfConvState, hdrop_last]
    have hmul : 2 * (cfConvState a₀ as m).snd.snd ≤
        as.getLast hne * (cfConvState a₀ as m).snd.snd :=
      Nat.mul_le_mul_right _ hlast_ge2
    rw [← hdenL, hm_len, hden_step, show m + 1 + 2 = (m + 1) + 2 from rfl, Nat.fib_add_two,
      Nat.fib_add_two]
    omega

/-- Computable division-step count of Euclid's algorithm on `(a, b)`. -/
@[expose] def euclidSteps (a b : ℕ) : ℕ :=
  if _h : b = 0 then 0 else 1 + euclidSteps b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero _h)

private theorem euclidSteps_fib_bound :
    ∀ b a : ℕ, 1 ≤ b →
      Nat.fib (euclidSteps a b + 1) ≤ b ∧ (b < a → Nat.fib (euclidSteps a b + 2) ≤ a) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hb1
    have hb0 : b ≠ 0 := by omega
    have hunf : euclidSteps a b = 1 + euclidSteps b (a % b) := by
      rw [euclidSteps]; simp only [hb0, ↓reduceDIte]
    by_cases hrem : a % b = 0
    · have h0 : euclidSteps b 0 = 0 := by rw [euclidSteps]; simp only [↓reduceDIte]
      rw [hunf, hrem, h0, add_zero]
      refine ⟨by simpa only [Nat.reduceAdd, Nat.fib_two] using hb1, fun hba => ?_⟩
      have hdvd : b * (a / b) = a := by
        have hdm := Nat.div_add_mod a b
        omega
      have hdiv_ge2 : 2 ≤ a / b := by
        by_contra hlt2
        have h1 : a / b ≤ 1 := by omega
        have hle : b * (a / b) ≤ b * 1 := Nat.mul_le_mul_left b h1
        omega
      have ha_ge2 : 2 ≤ a := by
        have hle : 1 * 2 ≤ b * (a / b) := Nat.mul_le_mul hb1 hdiv_ge2
        omega
      have hf3 : Nat.fib 3 = 2 := by decide
      simpa only [Nat.reduceAdd, hf3] using ha_ge2
    · have hrem_pos : 1 ≤ a % b := Nat.pos_of_ne_zero hrem
      have hmod_lt : a % b < b := Nat.mod_lt a (by omega)
      obtain ⟨h1_sub, h2_sub⟩ := ih (a % b) hmod_lt b hrem_pos
      have hb_fib : Nat.fib (euclidSteps b (a % b) + 2) ≤ b := h2_sub hmod_lt
      set s := euclidSteps b (a % b)
      have hs1 : euclidSteps a b + 1 = s + 2 := by omega
      have hs2 : euclidSteps a b + 2 = (s + 1) + 2 := by omega
      refine ⟨by rwa [hs1], fun hba => ?_⟩
      rw [hs2, Nat.fib_add_two]
      have hdiv_ge1 : 1 ≤ a / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hmul : b ≤ b * (a / b) := by
        simpa only [mul_one] using Nat.mul_le_mul_left b hdiv_ge1
      have hdm := Nat.div_add_mod a b
      have hidx : (s + 1) + 1 = s + 2 := rfl
      rw [hidx]
      omega

private theorem fib_euclid_and_tail :
    ∀ k : ℕ,
      euclidSteps (Nat.fib (k + 3)) (Nat.fib (k + 2)) = k + 1 ∧
      ratCFTail (Nat.fib (k + 2)) (Nat.fib (k + 3)) = List.replicate k 1 ++ [2] := by
  intro k
  induction k with
  | zero =>
      have hf2 : Nat.fib 2 = 1 := by decide
      have hf3 : Nat.fib 3 = 2 := by decide
      simp only [zero_add, hf2, hf3, List.replicate_zero, List.nil_append]
      refine ⟨?_, ?_⟩
      · rw [euclidSteps]; simp only [one_ne_zero, ↓reduceDIte, Nat.mod_one]
        rw [euclidSteps]; simp only [↓reduceDIte, add_zero]
      · rw [ratCFTail]; simp only [one_ne_zero, ↓reduceDIte, Nat.div_one, Nat.mod_one]
        rw [ratCFTail]; simp only [↓reduceDIte]
  | succ k ih =>
      obtain ⟨heu, htail⟩ := ih
      have hf_lt : Nat.fib (k + 2) < Nat.fib (k + 3) := Nat.fib_lt_fib_succ (by omega)
      have hf_rec : Nat.fib (k + 1 + 3) = Nat.fib (k + 3) + Nat.fib (k + 2) := by
        have h : Nat.fib ((k + 2) + 2) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
        have hi : k + 1 + 3 = (k + 2) + 2 := rfl
        rw [hi, h, add_comm]
      have hf3_pos : 0 < Nat.fib (k + 3) := Nat.fib_pos.mpr (Nat.succ_pos (k + 2))
      have hf3_ne : Nat.fib (k + 3) ≠ 0 := ne_of_gt hf3_pos
      have hmod : Nat.fib (k + 1 + 3) % Nat.fib (k + 3) = Nat.fib (k + 2) := by
        rw [hf_rec, Nat.add_mod_left, Nat.mod_eq_of_lt hf_lt]
      have hdiv : Nat.fib (k + 1 + 3) / Nat.fib (k + 3) = 1 := by
        rw [hf_rec, Nat.add_div_left _ hf3_pos, Nat.div_eq_of_lt hf_lt, zero_add]
      have hidx : k + 1 + 2 = k + 3 := rfl
      refine ⟨?_, ?_⟩
      · rw [hidx, euclidSteps]
        simp only [hf3_ne, ↓reduceDIte, hmod, heu]
        omega
      · rw [hidx, ratCFTail]
        simp only [hf3_ne, ↓reduceDIte, hdiv, hmod, htail, List.replicate_succ, List.cons_append]

private theorem ratCF_fib_ratio (k : ℕ) :
    euclidSteps (Nat.fib (k + 3)) (Nat.fib (k + 2)) = k + 1 ∧
    ratCF ((Nat.fib (k + 2) : ℚ) / (Nat.fib (k + 3) : ℚ)) =
      (0, List.replicate k 1 ++ [2]) ∧
    ((Nat.fib (k + 2) : ℚ) / (Nat.fib (k + 3) : ℚ)).den = Nat.fib (k + 3) := by
  obtain ⟨heu, htail⟩ := fib_euclid_and_tail k
  set r : ℚ := (Nat.fib (k + 2) : ℚ) / (Nat.fib (k + 3) : ℚ)
  have hf3_ge1 : 1 ≤ Nat.fib (k + 3) := Nat.fib_pos.mpr (Nat.succ_pos (k + 2))
  have hcop : Int.gcd (Nat.fib (k + 2) : ℤ) (Nat.fib (k + 3)) = 1 :=
    Nat.fib_coprime_fib_succ (k + 2)
  obtain ⟨hnum, hden⟩ := eq_num_den_of_div_eq hf3_ge1 hcop (show r = _ from rfl)
  have hf_lt : Nat.fib (k + 2) < Nat.fib (k + 3) := Nat.fib_lt_fib_succ (by omega)
  have hr_nn : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hr_lt1 : r < 1 := by
    have hd_pos : (0 : ℚ) < (Nat.fib (k + 3) : ℚ) := by exact_mod_cast hf3_ge1
    exact (div_lt_one hd_pos).mpr (by exact_mod_cast hf_lt)
  have hfl : ⌊r⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa only [Int.cast_zero] using hr_nn,
    by simpa only [Int.cast_zero, zero_add] using hr_lt1⟩
  refine ⟨heu, Prod.ext hfl ?_, hden.symm⟩
  simp only [ratCF, hfl, Int.cast_zero, sub_zero, ← hnum, Int.natAbs_natCast, ← hden, htail]

/-- G. Lamé's (1844) sharp Fibonacci step theorem for Euclid's algorithm and `ratCF`, attained with
exact equality on consecutive Fibonacci pairs `(Nat.fib (k + 3), Nat.fib (k + 2))` for all `k`. -/
theorem lame_euclidSteps_fib_bound_and_sharp :
    (∀ a b : ℕ, 1 ≤ b →
      Nat.fib (euclidSteps a b + 1) ≤ b ∧ (b < a → Nat.fib (euclidSteps a b + 2) ≤ a)) ∧
    ∀ k : ℕ,
      euclidSteps (Nat.fib (k + 3)) (Nat.fib (k + 2)) = k + 1 ∧
      (ratCF ((Nat.fib (k + 2) : ℚ) / (Nat.fib (k + 3) : ℚ))).snd.length = k + 1 ∧
      ((Nat.fib (k + 2) : ℚ) / (Nat.fib (k + 3) : ℚ)).den = Nat.fib (k + 3) := by
  refine ⟨fun a b hb => euclidSteps_fib_bound b a hb, fun k => ?_⟩
  obtain ⟨heu, hcf, hden⟩ := ratCF_fib_ratio k
  rw [hcf, List.length_append, List.length_replicate, List.length_singleton]
  exact ⟨heu, rfl, hden⟩

/-! ### 2. Lagrange best approximation, Legendre `1/(2 q²)`, Borel, and Hurwitz `1/(√5 q²)` -/

private theorem neg_one_pow_sq_int (k : ℕ) : ((-1 : ℤ) ^ k) * ((-1 : ℤ) ^ k) = 1 := by
  rw [← mul_pow]
  norm_num

private theorem cfConv_step_decomp (r : ℚ) {k : ℕ} (hk1 : k + 1 ≤ (ratCF r).snd.length) :
    let a₀ := (ratCF r).fst
    let as := (ratCF r).snd
    let t := evalCFTail (as.drop (k + 1))
    let D_val : ℚ := (cfConvDen a₀ as (k + 1) : ℚ) + (cfConvDen a₀ as k : ℚ) * t
    0 ≤ t ∧ t < 1 ∧ 0 < D_val ∧
    (k + 1 < as.length → 0 < t) ∧
    |(cfConvDen a₀ as k : ℚ) * r - (cfConvNum a₀ as k : ℚ)| = 1 / D_val ∧
    |(cfConvDen a₀ as (k + 1) : ℚ) * r - (cfConvNum a₀ as (k + 1) : ℚ)| = t / D_val ∧
    ∀ (p : ℤ) (q : ℕ),
      ∃ u v : ℤ,
        (q : ℤ) = u * (cfConvDen a₀ as k : ℤ) + v * (cfConvDen a₀ as (k + 1) : ℤ) ∧
        p = u * cfConvNum a₀ as k + v * cfConvNum a₀ as (k + 1) ∧
        |(q : ℚ) * r - (p : ℚ)| = |(u : ℚ) - (v : ℚ) * t| / D_val := by
  obtain ⟨hcan, heval_cf, _⟩ := existsUnique_canonical_ratCF r
  obtain ⟨_, _, hmain, hdet_all, _⟩ := cfConv_det_coprime_sandwich_and_fib r
  set a₀ := (ratCF r).fst
  set as := (ratCF r).snd
  set t := evalCFTail (as.drop (k + 1))
  set pk := cfConvNum a₀ as k
  set qk := cfConvDen a₀ as k
  set pk1 := cfConvNum a₀ as (k + 1)
  set qk1 := cfConvDen a₀ as (k + 1)
  set D_val : ℚ := (qk1 : ℚ) + (qk : ℚ) * t
  have ht0 : 0 ≤ t := evalCFTail_nonneg _
  have ht1 : t < 1 := evalCFTail_lt_one (isCanonicalCFTail_drop hcan (k + 1))
  have hqk1_ge1 : 1 ≤ qk1 := (hmain (k + 1) hk1).left
  have hD_pos : 0 < D_val := by
    have h1 : (1 : ℚ) ≤ (qk1 : ℚ) := by exact_mod_cast hqk1_ge1
    have h2 : (0 : ℚ) ≤ (qk : ℚ) * t := mul_nonneg (Nat.cast_nonneg _) ht0
    linarith
  obtain ⟨_, _, _, hmob1⟩ := cfConvState_invariants a₀ hcan.left (k + 1) hk1
  obtain ⟨_, hdrop_k, _⟩ := drop_eq_cons_of_lt as k (by omega)
  have hst_fst : (cfConvState a₀ as (k + 1)).fst = (pk, qk) := by
    simp only [cfConvState, hdrop_k, pk, qk, cfConvNum, cfConvDen]
  have hr_eq : r = ((pk1 : ℚ) + (pk : ℚ) * t) / D_val := by
    have hm := heval_cf.symm.trans hmob1
    simpa only [hst_fst, pk1, qk1, cfConvNum, cfConvDen, D_val] using hm
  have hdet_z : pk1 * (qk : ℤ) - pk * (qk1 : ℤ) = (-1 : ℤ) ^ k := hdet_all k hk1
  have hdet_q : (pk1 : ℚ) * (qk : ℚ) - (pk : ℚ) * (qk1 : ℚ) = (-1 : ℚ) ^ k := by
    exact_mod_cast hdet_z
  have hlin_k : (qk : ℚ) * r - (pk : ℚ) = ((-1 : ℚ) ^ k) / D_val := by
    rw [hr_eq]
    field_simp [ne_of_gt hD_pos]
    dsimp only [D_val]
    linarith
  have hlin_k1 : (qk1 : ℚ) * r - (pk1 : ℚ) = -((-1 : ℚ) ^ k) * t / D_val := by
    rw [hr_eq]
    field_simp [ne_of_gt hD_pos]
    dsimp only [D_val]
    linear_combination -t * hdet_q
  have habs_sign : |(-1 : ℚ) ^ k| = 1 := abs_neg_one_pow k
  refine ⟨ht0, ht1, hD_pos, ?_, ?_, ?_, ?_⟩
  · intro hlt
    have hne_drop : as.drop (k + 1) ≠ [] := by
      intro hnil
      have hle := List.drop_eq_nil_iff.mp hnil
      omega
    exact (evalCFTail_pos_and_lt_one (isCanonicalCFTail_drop hcan (k + 1)) hne_drop).left
  · rw [hlin_k, abs_div, habs_sign, abs_of_pos hD_pos]
  · rw [hlin_k1, abs_div, abs_mul, abs_neg, habs_sign, one_mul, abs_of_nonneg ht0,
      abs_of_pos hD_pos]
  · intro p q
    let sgn : ℤ := (-1 : ℤ) ^ k
    let u : ℤ := sgn * (pk1 * (q : ℤ) - p * (qk1 : ℤ))
    let v : ℤ := sgn * (p * (qk : ℤ) - pk * (q : ℤ))
    have hsgn2 : sgn * sgn = 1 := neg_one_pow_sq_int k
    have hq_uv : (q : ℤ) = u * (qk : ℤ) + v * (qk1 : ℤ) := by
      have hid : u * (qk : ℤ) + v * (qk1 : ℤ) = sgn * (pk1 * (qk : ℤ) - pk * (qk1 : ℤ)) * (q : ℤ) :=
        by dsimp only [u, v]; ring
      rw [hid, hdet_z]
      change (q : ℤ) = (sgn * sgn) * (q : ℤ)
      rw [hsgn2, one_mul]
    have hp_uv : p = u * pk + v * pk1 := by
      have hid : u * pk + v * pk1 = sgn * (pk1 * (qk : ℤ) - pk * (qk1 : ℤ)) * p :=
        by dsimp only [u, v]; ring
      rw [hid, hdet_z]
      change p = (sgn * sgn) * p
      rw [hsgn2, one_mul]
    refine ⟨u, v, hq_uv, hp_uv, ?_⟩
    have hqr_p : (q : ℚ) * r - (p : ℚ) =
        ((u : ℚ) - (v : ℚ) * t) * (-1 : ℚ) ^ k / D_val := by
      have hq_q : (q : ℚ) = (u : ℚ) * (qk : ℚ) + (v : ℚ) * (qk1 : ℚ) := by exact_mod_cast hq_uv
      have hp_q : (p : ℚ) = (u : ℚ) * (pk : ℚ) + (v : ℚ) * (pk1 : ℚ) := by exact_mod_cast hp_uv
      calc (q : ℚ) * r - (p : ℚ)
          = (u : ℚ) * ((qk : ℚ) * r - (pk : ℚ)) + (v : ℚ) * ((qk1 : ℚ) * r - (pk1 : ℚ)) := by
              rw [hq_q, hp_q]; ring
        _ = ((u : ℚ) - (v : ℚ) * t) * (-1 : ℚ) ^ k / D_val := by
              rw [hlin_k, hlin_k1]; ring
    rw [hqr_p, abs_div, abs_mul, habs_sign, mul_one, abs_of_pos hD_pos]

private theorem one_le_abs_q_of_ne_zero {u : ℤ} (hu : u ≠ 0) : (1 : ℚ) ≤ |(u : ℚ)| := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · have hle : (u : ℚ) ≤ -1 := by exact_mod_cast (show u ≤ -1 by omega)
    exact (by linarith : (1 : ℚ) ≤ -(u : ℚ)).trans (neg_le_abs _)
  · exact False.elim (hu rfl)
  · have hge : (1 : ℚ) ≤ (u : ℚ) := by exact_mod_cast (show 1 ≤ u by omega)
    exact hge.trans (le_abs_self _)

private theorem one_le_abs_sub_mul_of_opp_sign {u v : ℤ} {t : ℚ}
    (ht0 : 0 ≤ t) (hu : u ≠ 0) (hv_neg : v < 0 → 1 ≤ u) (hv_pos : 0 < v → u ≤ -1) :
    (1 : ℚ) ≤ |(u : ℚ) - (v : ℚ) * t| := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have hu_q : (1 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hv_neg hv
    have hv_q : (v : ℚ) ≤ -1 := by exact_mod_cast (show v ≤ -1 by omega)
    exact (show (1 : ℚ) ≤ (u : ℚ) - (v : ℚ) * t by nlinarith).trans (le_abs_self _)
  · simp only [Int.cast_zero, zero_mul, sub_zero]
    exact one_le_abs_q_of_ne_zero hu
  · have hu_q : (u : ℚ) ≤ -1 := by exact_mod_cast hv_pos hv
    have hv_q : (1 : ℚ) ≤ (v : ℚ) := by exact_mod_cast (show 1 ≤ v by omega)
    exact (show (1 : ℚ) ≤ -((u : ℚ) - (v : ℚ) * t) by nlinarith).trans (neg_le_abs _)

/-- J.-L. Lagrange's (1798) first and second laws of best rational approximation over `ℚ`:
(1) for every `k` with `k + 1 ≤ as.length` and every `(p, q)` with `1 ≤ q < q_{k + 1}`,
`|q_k r - p_k| ≤ |q r - p|`;
(2) for every `k` with `1 ≤ k ≤ as.length` and every `(p, q)` with `1 ≤ q`, if
`|r - p / q| < |r - p_k / q_k|` then `q_k < q` (and strictly `|q_k r - p_k| < |q r - p|` whenever
`q ≤ q_k` and `p / q ≠ p_k / q_k`). -/
theorem lagrange_best_approximation_rat (r : ℚ) :
    let a₀ := (ratCF r).fst
    let as := (ratCF r).snd
    (∀ (k : ℕ) (p : ℤ) (q : ℕ),
      k + 1 ≤ as.length → 1 ≤ q → q < cfConvDen a₀ as (k + 1) →
        |(cfConvDen a₀ as k : ℚ) * r - (cfConvNum a₀ as k : ℚ)| ≤ |(q : ℚ) * r - (p : ℚ)|) ∧
    ∀ (k : ℕ) (p : ℤ) (q : ℕ),
      1 ≤ k → k ≤ as.length → 1 ≤ q →
        (|r - (p : ℚ) / (q : ℚ)| <
            |r - (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ)| →
          cfConvDen a₀ as k < q) ∧
        (q ≤ cfConvDen a₀ as k →
          (p : ℚ) / (q : ℚ) ≠ (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ) →
            |(cfConvDen a₀ as k : ℚ) * r - (cfConvNum a₀ as k : ℚ)| <
              |(q : ℚ) * r - (p : ℚ)|) := by
  obtain ⟨_, _, hmain, _, _⟩ := cfConv_det_coprime_sandwich_and_fib r
  set a₀ := (ratCF r).fst
  set as := (ratCF r).snd
  refine ⟨?_, ?_⟩
  · intro k p q hk1 hq1 hq_lt
    obtain ⟨ht0, _, hD_pos, _, herr_k, _, hcoord⟩ := cfConv_step_decomp r hk1
    obtain ⟨u, v, hq_uv, _, herr_pq⟩ := hcoord p q
    rw [herr_k, herr_pq]
    refine div_le_div_of_nonneg_right ?_ hD_pos.le
    have hqk_ge1 : 1 ≤ cfConvDen a₀ as k := (hmain k (by omega)).left
    have hu_ne : u ≠ 0 := by
      intro hu0
      rw [hu0, zero_mul, zero_add] at hq_uv
      rcases lt_trichotomy v 0 with hv | rfl | hv
      · have : (q : ℤ) ≤ 0 := by nlinarith
        omega
      · omega
      · have : (cfConvDen a₀ as (k + 1) : ℤ) ≤ (q : ℤ) := by nlinarith
        omega
    refine one_le_abs_sub_mul_of_opp_sign ht0 hu_ne (fun hv => by nlinarith) (fun hv => ?_)
    have hlt : u * (cfConvDen a₀ as k : ℤ) < 0 := by nlinarith
    nlinarith
  · intro k p q hk_ge1 hk_le hq1
    have hstrict : q ≤ cfConvDen a₀ as k →
        (p : ℚ) / (q : ℚ) ≠ (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ) →
          |(cfConvDen a₀ as k : ℚ) * r - (cfConvNum a₀ as k : ℚ)| <
            |(q : ℚ) * r - (p : ℚ)| := by
      intro hq_le hne
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
      obtain ⟨ht0, ht1, hD_pos, _, _, herr_m1, hcoord⟩ := cfConv_step_decomp r hk_le
      obtain ⟨u, v, hq_uv, hp_uv, herr_pq⟩ := hcoord p q
      rw [herr_m1, herr_pq]
      refine div_lt_div_of_pos_right (ht1.trans_le ?_) hD_pos
      have hqm_ge1 : 1 ≤ cfConvDen a₀ as m := (hmain m (by omega)).left
      have hqk_ge1 : 1 ≤ cfConvDen a₀ as (m + 1) := (hmain (m + 1) hk_le).left
      have hu_ne : u ≠ 0 := by
        intro hu0
        rw [hu0, zero_mul, zero_add] at hq_uv hp_uv
        have hv_ne : (v : ℚ) ≠ 0 := by
          intro hv0
          have hvz : v = 0 := Int.cast_eq_zero.mp hv0
          rw [hvz, zero_mul] at hq_uv
          omega
        apply hne
        have hq_q : (q : ℚ) = (v : ℚ) * (cfConvDen a₀ as (m + 1) : ℚ) := by exact_mod_cast hq_uv
        have hp_q : (p : ℚ) = (v : ℚ) * (cfConvNum a₀ as (m + 1) : ℚ) := by exact_mod_cast hp_uv
        rw [hq_q, hp_q, mul_div_mul_left _ _ hv_ne]
      refine one_le_abs_sub_mul_of_opp_sign ht0 hu_ne (fun hv => by nlinarith) (fun hv => ?_)
      have hle0 : u * (cfConvDen a₀ as m : ℤ) ≤ 0 := by nlinarith
      have hu_le0 : u ≤ 0 := by nlinarith
      omega
    refine ⟨?_, hstrict⟩
    intro hlt_rat
    by_contra hnot_lt
    have hq_le : q ≤ cfConvDen a₀ as k := by omega
    have hne : (p : ℚ) / (q : ℚ) ≠ (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ) := by
      intro heq
      rw [heq] at hlt_rat
      exact lt_irrefl _ hlt_rat
    have hlin_lt := hstrict hq_le hne
    have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq1
    have hqk_pos : (0 : ℚ) < (cfConvDen a₀ as k : ℚ) := by
      exact_mod_cast (hmain k hk_le).left
    have hq_le_q : (q : ℚ) ≤ (cfConvDen a₀ as k : ℚ) := by exact_mod_cast hq_le
    have hid1 : |(q : ℚ) * r - (p : ℚ)| = (q : ℚ) * |r - (p : ℚ) / (q : ℚ)| := by
      have h : (q : ℚ) * r - (p : ℚ) = (q : ℚ) * (r - (p : ℚ) / (q : ℚ)) := by
        field_simp [ne_of_gt hq_pos]
      rw [h, abs_mul, abs_of_pos hq_pos]
    have hid2 : |(cfConvDen a₀ as k : ℚ) * r - (cfConvNum a₀ as k : ℚ)| =
        (cfConvDen a₀ as k : ℚ) *
          |r - (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ)| := by
      have h : (cfConvDen a₀ as k : ℚ) * r - (cfConvNum a₀ as k : ℚ) =
          (cfConvDen a₀ as k : ℚ) *
            (r - (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ)) := by
        field_simp [ne_of_gt hqk_pos]
      rw [h, abs_mul, abs_of_pos hqk_pos]
    rw [hid1, hid2] at hlin_lt
    have herr_nn : 0 ≤ |r - (p : ℚ) / (q : ℚ)| := abs_nonneg _
    nlinarith

private theorem exists_conv_interval {a₀ : ℤ} {as : List ℕ} {q : ℕ}
    (hq0 : cfConvDen a₀ as 0 ≤ q) :
    ∀ m : ℕ, q < cfConvDen a₀ as m →
      ∃ k : ℕ, k + 1 ≤ m ∧ cfConvDen a₀ as k ≤ q ∧ q < cfConvDen a₀ as (k + 1)
  | 0, hlt => by omega
  | m + 1, hlt => by
      by_cases hqm : q < cfConvDen a₀ as m
      · obtain ⟨k, hk1, hle, hlt'⟩ := exists_conv_interval hq0 m hqm
        exact ⟨k, by omega, hle, hlt'⟩
      · exact ⟨m, le_rfl, by omega, hlt⟩

private theorem inv_mul_le_abs_sub_of_div_ne {p₁ p₂ : ℤ} {q₁ q₂ : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hne : (p₁ : ℚ) / (q₁ : ℚ) ≠ (p₂ : ℚ) / (q₂ : ℚ)) :
    ((q₁ : ℚ) * (q₂ : ℚ))⁻¹ ≤ |(p₁ : ℚ) / (q₁ : ℚ) - (p₂ : ℚ) / (q₂ : ℚ)| := by
  have hq₁_pos : (0 : ℚ) < (q₁ : ℚ) := by exact_mod_cast hq₁
  have hq₂_pos : (0 : ℚ) < (q₂ : ℚ) := by exact_mod_cast hq₂
  have hdiff : (p₁ : ℚ) / (q₁ : ℚ) - (p₂ : ℚ) / (q₂ : ℚ) =
      ((p₁ * (q₂ : ℤ) - p₂ * (q₁ : ℤ) : ℤ) : ℚ) / ((q₁ : ℚ) * (q₂ : ℚ)) := by
    push_cast
    field_simp [ne_of_gt hq₁_pos, ne_of_gt hq₂_pos]
  have hnum_ne : p₁ * (q₂ : ℤ) - p₂ * (q₁ : ℤ) ≠ 0 := by
    intro hz
    apply hne
    rw [div_eq_div_iff (ne_of_gt hq₁_pos) (ne_of_gt hq₂_pos)]
    exact_mod_cast sub_eq_zero.mp hz
  have habs_ge1 : (1 : ℚ) ≤ |((p₁ * (q₂ : ℤ) - p₂ * (q₁ : ℤ) : ℤ) : ℚ)| :=
    one_le_abs_q_of_ne_zero hnum_ne
  rw [hdiff, abs_div, abs_of_pos (mul_pos hq₁_pos hq₂_pos), ← one_div]
  exact div_le_div_of_nonneg_right habs_ge1 (mul_pos hq₁_pos hq₂_pos).le

/-- A.-M. Legendre's (1798) `1 / (2 q²)` convergent criterion (foundation of Shor's factoring
post-processing and Wiener's RSA attack) paired with exact equality sharpness at `r = 1 / 2`:
if `Int.gcd p q = 1`, `1 ≤ q`, and `|r - p / q| < (2 * q²)⁻¹`, then `(p, q)` is literally one of
the canonical convergents `(p_k, q_k)` of `ratCF r`. -/
theorem legendre_convergent_of_lt_inv_two_sq_and_sharp :
    (∀ (r : ℚ) (p : ℤ) (q : ℕ),
      1 ≤ q → Int.gcd p q = 1 → |r - (p : ℚ) / (q : ℚ)| < (2 * (q : ℚ) ^ 2)⁻¹ →
        ∃ k : ℕ, k ≤ (ratCF r).snd.length ∧
          cfConvNum (ratCF r).fst (ratCF r).snd k = p ∧
          cfConvDen (ratCF r).fst (ratCF r).snd k = q) ∧
    |(1 / 2 : ℚ) - (1 : ℚ) / (1 : ℚ)| = (2 * (1 : ℚ) ^ 2)⁻¹ ∧
    ¬ ∃ k : ℕ, k ≤ (ratCF (1 / 2)).snd.length ∧
      cfConvNum (ratCF (1 / 2)).fst (ratCF (1 / 2)).snd k = 1 ∧
      cfConvDen (ratCF (1 / 2)).fst (ratCF (1 / 2)).snd k = 1 := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro r p q hq1 hcop hlt
    obtain ⟨hnumL, hdenL, hmain, _, _⟩ := cfConv_det_coprime_sandwich_and_fib r
    obtain ⟨hlag1, _⟩ := lagrange_best_approximation_rat r
    set a₀ := (ratCF r).fst
    set as := (ratCF r).snd
    have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq1
    by_cases hq_vs_L : cfConvDen a₀ as as.length ≤ q
    · by_cases heq : (p : ℚ) / (q : ℚ) = r
      · have hr_L : r = (cfConvNum a₀ as as.length : ℚ) / (cfConvDen a₀ as as.length : ℚ) := by
          rw [hnumL, hdenL, Rat.num_div_den]
        obtain ⟨hp_eq, hq_eq⟩ := eq_of_div_eq_of_coprime hq1 (hmain as.length le_rfl).left
          hcop (hmain as.length le_rfl).right.right.left (heq.trans hr_L)
        exact ⟨as.length, le_rfl, hp_eq.symm, hq_eq.symm⟩
      · exfalso
        have hr_L : r = (cfConvNum a₀ as as.length : ℚ) / (cfConvDen a₀ as as.length : ℚ) := by
          rw [hnumL, hdenL, Rat.num_div_den]
        have hqL_ge1 : 1 ≤ cfConvDen a₀ as as.length := (hmain as.length le_rfl).left
        have hlow := inv_mul_le_abs_sub_of_div_ne hqL_ge1 hq1 (hr_L ▸ Ne.symm heq)
        rw [← hr_L] at hlow
        have hlt' : ((cfConvDen a₀ as as.length : ℚ) * (q : ℚ))⁻¹ < (2 * (q : ℚ) ^ 2)⁻¹ :=
          hlow.trans_lt hlt
        have hqL_pos : (0 : ℚ) < (cfConvDen a₀ as as.length : ℚ) := by exact_mod_cast hqL_ge1
        have hmul_lt : 2 * (q : ℚ) ^ 2 < (cfConvDen a₀ as as.length : ℚ) * (q : ℚ) :=
          (inv_lt_inv₀ (mul_pos hqL_pos hq_pos) (by positivity)).mp hlt'
        have hqL_le_q : (cfConvDen a₀ as as.length : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_vs_L
        nlinarith
    · have hq0 : cfConvDen a₀ as 0 ≤ q := by
        simpa only [cfConvDen, cfConvState] using hq1
      obtain ⟨k, hk1, hqk_le, hq_lt_k1⟩ :=
        exists_conv_interval hq0 as.length (by omega)
      have hqk_ge1 : 1 ≤ cfConvDen a₀ as k := (hmain k (by omega)).left
      by_cases heq : (p : ℚ) / (q : ℚ) = (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ)
      · obtain ⟨hp_eq, hq_eq⟩ := eq_of_div_eq_of_coprime hq1 hqk_ge1
          hcop (hmain k (by omega)).right.right.left heq
        exact ⟨k, by omega, hp_eq.symm, hq_eq.symm⟩
      · exfalso
        have hlin := hlag1 k p q hk1 hq1 hq_lt_k1
        have hqk_pos : (0 : ℚ) < (cfConvDen a₀ as k : ℚ) := by exact_mod_cast hqk_ge1
        have hqr_lt : |(q : ℚ) * r - (p : ℚ)| < (2 * (q : ℚ))⁻¹ := by
          have hid : (q : ℚ) * r - (p : ℚ) = (q : ℚ) * (r - (p : ℚ) / (q : ℚ)) := by
            field_simp [ne_of_gt hq_pos]
          rw [hid, abs_mul, abs_of_pos hq_pos]
          have h2q2 : (q : ℚ) * (2 * (q : ℚ) ^ 2)⁻¹ = (2 * (q : ℚ))⁻¹ := by
            field_simp [ne_of_gt hq_pos]
          calc (q : ℚ) * |r - (p : ℚ) / (q : ℚ)|
              < (q : ℚ) * (2 * (q : ℚ) ^ 2)⁻¹ := mul_lt_mul_of_pos_left hlt hq_pos
            _ = (2 * (q : ℚ))⁻¹ := h2q2
        have hr_pk_lt : |r - (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ)| <
            (2 * (q : ℚ) * (cfConvDen a₀ as k : ℚ))⁻¹ := by
          have hid : r - (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ) =
              ((cfConvDen a₀ as k : ℚ) * r - (cfConvNum a₀ as k : ℚ)) /
                (cfConvDen a₀ as k : ℚ) := by
            field_simp [ne_of_gt hqk_pos]
          rw [hid, abs_div, abs_of_pos hqk_pos]
          have hlt_lin : |(cfConvDen a₀ as k : ℚ) * r - (cfConvNum a₀ as k : ℚ)| <
              (2 * (q : ℚ))⁻¹ := hlin.trans_lt hqr_lt
          calc |(cfConvDen a₀ as k : ℚ) * r - (cfConvNum a₀ as k : ℚ)| /
                (cfConvDen a₀ as k : ℚ)
              < (2 * (q : ℚ))⁻¹ / (cfConvDen a₀ as k : ℚ) :=
                div_lt_div_of_pos_right hlt_lin hqk_pos
            _ = (2 * (q : ℚ) * (cfConvDen a₀ as k : ℚ))⁻¹ := by
                field_simp [ne_of_gt hq_pos, ne_of_gt hqk_pos]
        have hsep := inv_mul_le_abs_sub_of_div_ne hq1 hqk_ge1 heq
        have htri : |(p : ℚ) / (q : ℚ) - (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ)| ≤
            |r - (p : ℚ) / (q : ℚ)| +
              |r - (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ)| := by
          have hsub : (p : ℚ) / (q : ℚ) -
              (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ) =
              (r - (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ)) -
                (r - (p : ℚ) / (q : ℚ)) := by ring
          rw [hsub]
          exact (abs_sub _ _).trans (by linarith)
        have hsum_lt : ((q : ℚ) * (cfConvDen a₀ as k : ℚ))⁻¹ <
            (2 * (q : ℚ) ^ 2)⁻¹ + (2 * (q : ℚ) * (cfConvDen a₀ as k : ℚ))⁻¹ :=
          (hsep.trans htri).trans_lt (add_lt_add hlt hr_pk_lt)
        have hqk_le_q : (cfConvDen a₀ as k : ℚ) ≤ (q : ℚ) := by exact_mod_cast hqk_le
        have hclear : 2 * (q : ℚ) < (cfConvDen a₀ as k : ℚ) + (q : ℚ) := by
          have hpos_prod : (0 : ℚ) < 2 * (q : ℚ) ^ 2 * (cfConvDen a₀ as k : ℚ) := by positivity
          have hm := mul_lt_mul_of_pos_left hsum_lt hpos_prod
          have hlhs : 2 * (q : ℚ) ^ 2 * (cfConvDen a₀ as k : ℚ) *
              ((q : ℚ) * (cfConvDen a₀ as k : ℚ))⁻¹ = 2 * (q : ℚ) := by
            field_simp [ne_of_gt hq_pos, ne_of_gt hqk_pos]
          have hrhs : 2 * (q : ℚ) ^ 2 * (cfConvDen a₀ as k : ℚ) *
              ((2 * (q : ℚ) ^ 2)⁻¹ + (2 * (q : ℚ) * (cfConvDen a₀ as k : ℚ))⁻¹) =
              (cfConvDen a₀ as k : ℚ) + (q : ℚ) := by
            field_simp [ne_of_gt hq_pos, ne_of_gt hqk_pos]
          linarith
        linarith
  · rintro ⟨k, hk, hnum_k, hden_k⟩
    have hcf_half : ratCF (1 / 2) = (0, [2]) := by
      have hcan2 : IsCanonicalCFTail [2] :=
        ⟨fun a ha => by simp only [List.mem_singleton] at ha; omega,
         fun _ => by simp only [List.getLast_singleton, le_rfl]⟩
      have heval2 : evalCF 0 [2] = (1 / 2 : ℚ) := by
        simp only [evalCF, evalCFTail]
        norm_num
      exact ((existsUnique_canonical_ratCF (1 / 2)).right.right.unique ⟨hcan2, heval2⟩
        ⟨(existsUnique_canonical_ratCF (1 / 2)).left,
         (existsUnique_canonical_ratCF (1 / 2)).right.left⟩).symm
    rw [hcf_half] at hk hnum_k hden_k
    simp only [List.length_singleton] at hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp only [cfConvNum, cfConvState] at hnum_k
      omega
    · simp only [cfConvDen, cfConvState, List.drop_zero] at hden_k
      omega

private theorem gt_floor_natAbs_add_two (x : ℚ) : x < ((⌊x⌋.natAbs + 2 : ℕ) : ℚ) := by
  have hfl := Int.lt_floor_add_one x
  have hle_z : ⌊x⌋ ≤ (⌊x⌋.natAbs : ℤ) := Int.le_natAbs
  have hle_q : (⌊x⌋ : ℚ) ≤ ((⌊x⌋.natAbs : ℕ) : ℚ) := by
    rw [← Int.cast_natCast]
    exact_mod_cast hle_z
  push_cast
  linarith

/-- É. Borel's (1903) sharp two-convergent `1 / (2 q²)` theorem: for every consecutive pair
`{k, k + 1}` with `k + 1 ≤ as.length`, at least one satisfies `|r - p_j / q_j| < (2 * q_j²)⁻¹`,
and the constant `2` cannot be increased to any rational `C > 2`
(witnessed by `evalCF 0 [M, 1, 1, M] = (2 * M + 1) / (2 * M ^ 2 + 2 * M + 1)` at `k = 1`). -/
theorem borel_two_convergent_and_sharp :
    (∀ (r : ℚ) (k : ℕ),
      let a₀ := (ratCF r).fst
      let as := (ratCF r).snd
      k + 1 ≤ as.length →
        ∃ j ∈ ({k, k + 1} : Finset ℕ),
          |r - (cfConvNum a₀ as j : ℚ) / (cfConvDen a₀ as j : ℚ)| <
            (2 * (cfConvDen a₀ as j : ℚ) ^ 2)⁻¹) ∧
    ∀ C : ℚ, 2 < C →
      ∃ (r : ℚ) (k : ℕ),
        let a₀ := (ratCF r).fst
        let as := (ratCF r).snd
        k + 1 < as.length ∧
        ∀ j ∈ ({k, k + 1} : Finset ℕ),
          (C * (cfConvDen a₀ as j : ℚ) ^ 2)⁻¹ <
            |r - (cfConvNum a₀ as j : ℚ) / (cfConvDen a₀ as j : ℚ)| := by
  refine ⟨?_, ?_⟩
  · dsimp only
    intro r k hk1
    obtain ⟨_, _, hmain, _, _⟩ := cfConv_det_coprime_sandwich_and_fib r
    obtain ⟨ht0, ht1, hD_pos, _, herr_k, herr_k1, _⟩ := cfConv_step_decomp r hk1
    set a₀ := (ratCF r).fst
    set as := (ratCF r).snd
    set qk : ℚ := (cfConvDen a₀ as k : ℚ)
    set qk1 : ℚ := (cfConvDen a₀ as (k + 1) : ℚ)
    set t := evalCFTail (as.drop (k + 1))
    set D_val : ℚ := qk1 + qk * t
    have hqk_pos : 0 < qk := Nat.cast_pos.mpr (by have h := (hmain k (by omega)).left; omega)
    have hqk1_pos : 0 < qk1 :=
      Nat.cast_pos.mpr (by have h := (hmain (k + 1) hk1).left; omega)
    have hd_k : |r - (cfConvNum a₀ as k : ℚ) / qk| = (qk * D_val)⁻¹ := by
      have hid : r - (cfConvNum a₀ as k : ℚ) / qk =
          (qk * r - (cfConvNum a₀ as k : ℚ)) / qk := by field_simp [ne_of_gt hqk_pos]
      rw [hid, abs_div, abs_of_pos hqk_pos, herr_k]
      field_simp [ne_of_gt hqk_pos, ne_of_gt hD_pos]
    have hd_k1 : |r - (cfConvNum a₀ as (k + 1) : ℚ) / qk1| = t / (qk1 * D_val) := by
      have hid : r - (cfConvNum a₀ as (k + 1) : ℚ) / qk1 =
          (qk1 * r - (cfConvNum a₀ as (k + 1) : ℚ)) / qk1 := by field_simp [ne_of_gt hqk1_pos]
      rw [hid, abs_div, abs_of_pos hqk1_pos, herr_k1]
      field_simp [ne_of_gt hqk1_pos, ne_of_gt hD_pos]
    by_contra hnone
    have hge_k : (2 * qk ^ 2)⁻¹ ≤ |r - (cfConvNum a₀ as k : ℚ) / qk| := by
      by_contra hlt_k
      exact hnone ⟨k, Finset.mem_insert_self k {k + 1}, not_le.mp hlt_k⟩
    have hge_k1 : (2 * qk1 ^ 2)⁻¹ ≤ |r - (cfConvNum a₀ as (k + 1) : ℚ) / qk1| := by
      by_contra hlt_k1
      exact hnone ⟨k + 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self (k + 1)),
        not_le.mp hlt_k1⟩
    rw [hd_k] at hge_k
    rw [hd_k1] at hge_k1
    have h1 : D_val ≤ 2 * qk := by
      have hm := (inv_le_inv₀ (by positivity) (mul_pos hqk_pos hD_pos)).mp hge_k
      nlinarith
    have h2 : D_val ≤ 2 * qk1 * t := by
      have hm := (le_div_iff₀ (mul_pos hqk1_pos hD_pos)).mp hge_k1
      have hinv : (2 * qk1 ^ 2)⁻¹ * (qk1 * D_val) = D_val / (2 * qk1) := by
        field_simp [ne_of_gt hqk1_pos]
      rw [hinv] at hm
      have hm' := (div_le_iff₀ (by positivity : 0 < 2 * qk1)).mp hm
      linarith
    have hsum : qk1 + qk * t = D_val := rfl
    have hcomb : -(qk1 - qk) ^ 2 * D_val =
        qk1 ^ 2 * (2 * qk - D_val) + qk ^ 2 * (2 * qk1 * t - D_val) := by
      rw [← hsum]; ring
    have hnonneg_rhs : 0 ≤ qk1 ^ 2 * (2 * qk - D_val) + qk ^ 2 * (2 * qk1 * t - D_val) :=
      add_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
        (mul_nonneg (sq_nonneg _) (by linarith))
    have hsq_le : (qk1 - qk) ^ 2 ≤ 0 := by nlinarith
    have hqk_eq : qk1 = qk := by nlinarith [sq_nonneg (qk1 - qk)]
    rw [hqk_eq] at hsum h2
    nlinarith
  · intro C hC
    obtain ⟨M, hM_ge2, hM_gt⟩ : ∃ M : ℕ, 2 ≤ M ∧ 1 / (C - 2) < (M : ℚ) :=
      ⟨(⌊1 / (C - 2)⌋).natAbs + 2, by omega, gt_floor_natAbs_add_two (1 / (C - 2))⟩
    let as : List ℕ := [M, 1, 1, M]
    have hcan : IsCanonicalCFTail as := by
      refine ⟨?_, ?_⟩
      · intro a ha
        simp only [as, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> omega
      · intro _
        simp only [as, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
        exact hM_ge2
    let r : ℚ := evalCF 0 as
    have hcf : ratCF r = (0, as) :=
      ((existsUnique_canonical_ratCF r).right.right.unique ⟨hcan, rfl⟩
        ⟨(existsUnique_canonical_ratCF r).left,
         (existsUnique_canonical_ratCF r).right.left⟩).symm
    have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
    have hM1_pos : (0 : ℚ) < (M : ℚ) + 1 := by positivity
    have hden_pos : (0 : ℚ) < 2 * (M : ℚ) ^ 2 + 2 * (M : ℚ) + 1 := by positivity
    have hr_val : r = (2 * (M : ℚ) + 1) / (2 * (M : ℚ) ^ 2 + 2 * (M : ℚ) + 1) := by
      dsimp only [r, as, evalCF, evalCFTail]
      have h1 : (M : ℚ) + 0 ≠ 0 := by linarith
      have h2 : (1 : ℚ) + ((M : ℚ) + 0)⁻¹ ≠ 0 := by positivity
      have h3 : (1 : ℚ) + ((1 : ℚ) + ((M : ℚ) + 0)⁻¹)⁻¹ ≠ 0 := by positivity
      have h4 : (M : ℚ) + ((1 : ℚ) + ((1 : ℚ) + ((M : ℚ) + 0)⁻¹)⁻¹)⁻¹ ≠ 0 := by positivity
      field_simp [h1, h2, h3, h4]
      ring
    have hCM : 1 < (C - 2) * (M : ℚ) := by
      have hC2_pos : 0 < C - 2 := by linarith
      have hm := (div_lt_iff₀ hC2_pos).mp hM_gt
      linarith
    have hkey : 2 * (M : ℚ) ^ 2 + 2 * (M : ℚ) + 1 < C * (M : ℚ) * ((M : ℚ) + 1) := by
      have hM_ge2_q : (2 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM_ge2
      nlinarith
    refine ⟨r, 1, ?_, ?_⟩
    · simp only [hcf, as, List.length_cons, List.length_nil]
      omega
    · intro j hj
      have hj_cases : j = 1 ∨ j = 2 := by
        rcases Finset.mem_insert.mp hj with rfl | hj2
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_singleton.mp hj2)
      simp only [hcf]
      rcases hj_cases with rfl | rfl
      · have hp1 : cfConvNum 0 as 1 = 1 := by
          simp only [as, cfConvNum, cfConvState, List.drop_zero, mul_zero, zero_add]
        have hq1 : cfConvDen 0 as 1 = M := by
          simp only [as, cfConvDen, cfConvState, List.drop_zero, mul_one, add_zero]
        rw [hp1, hq1, hr_val]
        have hdiff : (2 * (M : ℚ) + 1) / (2 * (M : ℚ) ^ 2 + 2 * (M : ℚ) + 1) -
            (1 : ℤ) / (M : ℚ) =
            -(((M : ℚ) + 1) / ((M : ℚ) * (2 * (M : ℚ) ^ 2 + 2 * (M : ℚ) + 1))) := by
          push_cast
          field_simp [ne_of_gt hM_pos, ne_of_gt hden_pos]
          ring
        rw [hdiff, abs_neg, abs_of_pos (by positivity), ← one_div]
        rw [div_lt_div_iff₀ (by positivity) (mul_pos hM_pos hden_pos)]
        nlinarith
      · have hp2 : cfConvNum 0 as 2 = 1 := by
          simp only [as, cfConvNum, cfConvState, List.drop_succ_cons, List.drop_zero]
          ring
        have hq2 : cfConvDen 0 as 2 = M + 1 := by
          simp only [as, cfConvDen, cfConvState, List.drop_succ_cons, List.drop_zero]
          omega
        rw [hp2, hq2, Nat.cast_add, Nat.cast_one, hr_val]
        have hdiff : (2 * (M : ℚ) + 1) / (2 * (M : ℚ) ^ 2 + 2 * (M : ℚ) + 1) -
            (1 : ℤ) / ((M : ℚ) + 1) =
            (M : ℚ) / (((M : ℚ) + 1) * (2 * (M : ℚ) ^ 2 + 2 * (M : ℚ) + 1)) := by
          push_cast
          field_simp [ne_of_gt hM1_pos, ne_of_gt hden_pos]
          ring
        rw [hdiff, abs_of_pos (by positivity), ← one_div]
        rw [div_lt_div_iff₀ (by positivity) (mul_pos hM1_pos hden_pos)]
        nlinarith

private theorem three_dvd_of_sq_dvd {n : ℕ} (h : 3 ∣ n ^ 2) : 3 ∣ n := by
  have hd := (Nat.div_add_mod n 3).symm
  have hrem : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hrem with hr | hr | hr
  · omega
  · exfalso
    obtain ⟨k, hk⟩ := h
    have hsq : n ^ 2 = 3 * (3 * (n / 3) ^ 2 + 2 * (n / 3)) + 1 := by
      conv_lhs => rw [hd, hr]
      ring
    omega
  · exfalso
    obtain ⟨k, hk⟩ := h
    have hsq : n ^ 2 = 3 * (3 * (n / 3) ^ 2 + 4 * (n / 3) + 1) + 1 := by
      conv_lhs => rw [hd, hr]
      ring
    omega

private theorem sq_eq_five_mul_sq_impossible {a b : ℕ}
    (hb_le : b ≤ a) (hcop : Nat.Coprime b a) :
    (2 * (a : ℤ) - (b : ℤ)) ^ 2 ≠ 5 * (b : ℤ) ^ 2 := by
  intro heq
  have heq_n : (2 * a - b) ^ 2 = 5 * b ^ 2 := by
    have hz : ((2 * a - b : ℕ) : ℤ) = 2 * (a : ℤ) - (b : ℤ) := by omega
    have hsq_z : (((2 * a - b) ^ 2 : ℕ) : ℤ) = ((5 * b ^ 2 : ℕ) : ℤ) := by
      push_cast [hz]
      exact heq
    exact Int.ofNat.inj hsq_z
  have hb3 : 3 ∣ b := by
    by_contra hnb3
    have hd := (Nat.div_add_mod b 3).symm
    have hrem : b % 3 = 1 ∨ b % 3 = 2 := by omega
    have h5mod : (5 * b ^ 2) % 3 = 2 := by
      rcases hrem with hr | hr
      · have hs : 5 * b ^ 2 = 3 * (15 * (b / 3) ^ 2 + 10 * (b / 3) + 1) + 2 := by
          conv_lhs => rw [hd, hr]
          ring
        omega
      · have hs : 5 * b ^ 2 = 3 * (15 * (b / 3) ^ 2 + 20 * (b / 3) + 6) + 2 := by
          conv_lhs => rw [hd, hr]
          ring
        omega
    set u := 2 * a - b
    set q3 := u / 3
    have hdu : u = 3 * q3 + u % 3 := (Nat.div_add_mod u 3).symm
    have hru : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
    rcases hru with hr | hr | hr
    · have hu0 : u = 3 * q3 := by omega
      have hs : u ^ 2 = 3 * (3 * q3 ^ 2) := by rw [hu0]; ring
      omega
    · have hu1 : u = 3 * q3 + 1 := by omega
      have hs : u ^ 2 = 3 * (3 * q3 ^ 2 + 2 * q3) + 1 := by rw [hu1]; ring
      omega
    · have hu2 : u = 3 * q3 + 2 := by omega
      have hs : u ^ 2 = 3 * (3 * q3 ^ 2 + 4 * q3 + 1) + 1 := by rw [hu2]; ring
      omega
  have hu3 : 3 ∣ 2 * a - b := by
    apply three_dvd_of_sq_dvd
    rw [heq_n]
    obtain ⟨k, rfl⟩ := hb3
    exact ⟨15 * k ^ 2, by ring⟩
  have h2a3 : 3 ∣ 2 * a := by
    have hsum := Nat.dvd_add hu3 hb3
    rwa [Nat.sub_add_cancel (by omega)] at hsum
  have ha3 : 3 ∣ a := (show Nat.Coprime 3 2 by decide).dvd_of_dvd_mul_left h2a3
  have h1 : 3 ∣ 1 := hcop ▸ Nat.dvd_gcd hb3 ha3
  omega

private theorem ratio_sq_lt_add_one_of_hurwitz_viol {e₁ e₂ : ℚ} {q₁ q₂ : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₁_le : q₁ ≤ q₂) (hcop : Nat.Coprime q₁ q₂)
    (he₁_pos : 0 < e₁) (he₂_pos : 0 < e₂)
    (he₁_ge : 1 ≤ 5 * e₁ ^ 2) (he₂_ge : 1 ≤ 5 * e₂ ^ 2)
    (hrel : e₁ * ((q₂ : ℚ) / (q₁ : ℚ)) ^ 2 + e₂ = (q₂ : ℚ) / (q₁ : ℚ)) :
    ((q₂ : ℚ) / (q₁ : ℚ)) ^ 2 < (q₂ : ℚ) / (q₁ : ℚ) + 1 := by
  set x : ℚ := (q₂ : ℚ) / (q₁ : ℚ)
  have hq₁_pos : (0 : ℚ) < (q₁ : ℚ) := by exact_mod_cast hq₁
  have hx_ge1 : 1 ≤ x := (one_le_div hq₁_pos).mpr (by exact_mod_cast hq₁_le)
  have hprod_ge1 : 1 ≤ 5 * e₁ * e₂ := by
    have hsq : 1 ≤ (5 * e₁ * e₂) ^ 2 := by
      calc (1 : ℚ) = 1 * 1 := by ring
        _ ≤ (5 * e₁ ^ 2) * (5 * e₂ ^ 2) := mul_le_mul he₁_ge he₂_ge zero_le_one (by positivity)
        _ = (5 * e₁ * e₂) ^ 2 := by ring
    nlinarith
  have hquartic_le : (x ^ 2 + 1) ^ 2 ≤ 5 * x ^ 2 := by
    have hdiff : 5 * x ^ 2 - (x ^ 2 + 1) ^ 2 =
        (5 * e₁ ^ 2 - 1) * x ^ 4 + 2 * (5 * e₁ * e₂ - 1) * x ^ 2 + (5 * e₂ ^ 2 - 1) := by
      have h5x : 5 * x ^ 2 = 5 * (e₁ * x ^ 2 + e₂) ^ 2 := by rw [hrel]
      rw [h5x]
      ring
    nlinarith [sq_nonneg (x ^ 2), sq_nonneg x]
  have hfac : (x ^ 2 - x - 1) * (x ^ 2 + x - 1) ≤ 0 := by
    have hid : (x ^ 2 - x - 1) * (x ^ 2 + x - 1) = (x ^ 2 + 1) ^ 2 - 5 * x ^ 2 := by ring
    linarith
  have hpos_fac : 0 < x ^ 2 + x - 1 := by nlinarith
  have hle0 : x ^ 2 - x - 1 ≤ 0 := by nlinarith
  have hne0 : x ^ 2 - x - 1 ≠ 0 := by
    intro heq0
    have h5 : (2 * x - 1) ^ 2 = 5 := by
      linear_combination 4 * heq0 + (by ring : (2 * x - 1) ^ 2 - 4 * (x ^ 2 - x - 1) = 5)
    have h5_z_q : (2 * (q₂ : ℚ) - (q₁ : ℚ)) ^ 2 = 5 * (q₁ : ℚ) ^ 2 := by
      have hm : (q₁ : ℚ) ^ 2 * (2 * x - 1) ^ 2 = 5 * (q₁ : ℚ) ^ 2 := by rw [h5]; ring
      have hlhs : (q₁ : ℚ) ^ 2 * (2 * x - 1) ^ 2 = (2 * (q₂ : ℚ) - (q₁ : ℚ)) ^ 2 := by
        dsimp only [x]
        field_simp [ne_of_gt hq₁_pos]
      linarith
    have h5_z : (2 * (q₂ : ℤ) - (q₁ : ℤ)) ^ 2 = 5 * (q₁ : ℤ) ^ 2 := by exact_mod_cast h5_z_q
    exact sq_eq_five_mul_sq_impossible hq₁_le hcop h5_z
  have hlt0 : x ^ 2 - x - 1 < 0 := lt_of_le_of_ne hle0 hne0
  linarith

private theorem cfConvState_replicate_one (N : ℕ) :
    ∀ j : ℕ, j ≤ N →
      (cfConvState 0 (List.replicate N 1 ++ [2]) j).snd = ((Nat.fib j : ℤ), Nat.fib (j + 1)) ∧
      (1 ≤ j →
        (cfConvState 0 (List.replicate N 1 ++ [2]) j).fst =
          ((Nat.fib (j - 1) : ℤ), Nat.fib j)) := by
  intro j
  induction j with
  | zero =>
      intro _
      dsimp only [cfConvState]
      rw [Nat.fib_zero, zero_add, Nat.fib_one]
      exact ⟨rfl, fun h => by omega⟩
  | succ j ih =>
      intro hj1
      obtain ⟨hsnd, hfst⟩ := ih (by omega)
      have hdrop : (List.replicate N 1 ++ [2]).drop j =
          1 :: ((List.replicate N 1).drop (j + 1) ++ [2]) := by
        rw [List.drop_append_of_le_length (by simp only [List.length_replicate]; omega)]
        have hrep : List.replicate N 1 =
            List.replicate j 1 ++ 1 :: List.replicate (N - j - 1) 1 := by
          rw [← List.replicate_succ, ← List.replicate_add, show j + (N - j - 1 + 1) = N by omega]
        conv_lhs => rw [hrep]
        rw [List.drop_left' (List.length_replicate (a := 1)), List.cons_append]
        congr 2
        conv_rhs => rw [hrep]
        have hlen1 : (List.replicate j 1 ++ [1]).length = j + 1 := by
          simp only [List.length_append, List.length_replicate, List.length_singleton]
        have hassoc : List.replicate j 1 ++ 1 :: List.replicate (N - j - 1) 1 =
            (List.replicate j 1 ++ [1]) ++ List.replicate (N - j - 1) 1 := by
          simp only [List.append_assoc, List.singleton_append]
        rw [hassoc, List.drop_left' hlen1]
      have hstep : cfConvState 0 (List.replicate N 1 ++ [2]) (j + 1) =
          ((cfConvState 0 (List.replicate N 1 ++ [2]) j).snd,
            (1 * (cfConvState 0 (List.replicate N 1 ++ [2]) j).snd.fst +
              (cfConvState 0 (List.replicate N 1 ++ [2]) j).fst.fst,
             1 * (cfConvState 0 (List.replicate N 1 ++ [2]) j).snd.snd +
              (cfConvState 0 (List.replicate N 1 ++ [2]) j).fst.snd)) := by
        simp only [cfConvState, hdrop, Nat.cast_one]
      rw [hstep]
      dsimp only
      refine ⟨?_, fun _ => by simpa only [add_tsub_cancel_right] using hsnd⟩
      cases j with
      | zero =>
          dsimp only [cfConvState]
          rw [zero_add, Nat.fib_one, Nat.fib_two]
          norm_num
      | succ j' =>
          have hfst' := hfst (by omega)
          rw [hsnd, hfst']
          simp only [add_tsub_cancel_right, one_mul]
          refine Prod.ext ?_ ?_
          · push_cast
            have hf : Nat.fib (j' + 2) = Nat.fib j' + Nat.fib (j' + 1) := Nat.fib_add_two
            have hf_z : (Nat.fib (j' + 2) : ℤ) = (Nat.fib j' : ℤ) + (Nat.fib (j' + 1) : ℤ) := by
              exact_mod_cast hf
            linarith
          · have hf : Nat.fib ((j' + 1) + 2) = Nat.fib (j' + 1) + Nat.fib (j' + 2) :=
              Nat.fib_add_two
            have hi : j' + 1 + 1 + 1 = (j' + 1) + 2 := rfl
            have hi2 : j' + 1 + 1 = j' + 2 := rfl
            rw [hi, hf, hi2]
            omega

private theorem fib_docagne_shift (M : ℕ) :
    ∀ j : ℕ,
      (Nat.fib (M + j + 1) : ℤ) * (Nat.fib (j + 1) : ℤ) -
        (Nat.fib (M + j + 2) : ℤ) * (Nat.fib j : ℤ) =
        (-1 : ℤ) ^ j * (Nat.fib (M + 1) : ℤ)
  | 0 => by
      rw [add_zero, zero_add, Nat.fib_one, Nat.fib_zero, pow_zero]
      ring
  | j + 1 => by
      have ih := fib_docagne_shift M j
      have hf1 : (Nat.fib (M + (j + 1) + 2) : ℤ) =
          (Nat.fib (M + j + 1) : ℤ) + (Nat.fib (M + j + 2) : ℤ) := by
        have h : Nat.fib ((M + j + 1) + 2) = Nat.fib (M + j + 1) + Nat.fib (M + j + 2) :=
          Nat.fib_add_two
        have hidx : M + (j + 1) + 2 = (M + j + 1) + 2 := by omega
        rw [hidx]
        exact_mod_cast h
      have hf2 : (Nat.fib (j + 1 + 1) : ℤ) = (Nat.fib j : ℤ) + (Nat.fib (j + 1) : ℤ) := by
        exact_mod_cast (Nat.fib_add_two (n := j))
      have hidx_m : M + (j + 1) + 1 = M + j + 2 := by omega
      rw [hidx_m, hf1, hf2, pow_succ]
      linear_combination -ih

private theorem fib_succ_ge_self : ∀ n : ℕ, n ≤ Nat.fib (n + 1)
  | 0 => by simp only [zero_le]
  | 1 => by simp only [Nat.reduceAdd, Nat.fib_two, le_rfl]
  | 2 => by decide
  | n + 3 => by
      have h1 := fib_succ_ge_self (n + 1)
      have h2 := fib_succ_ge_self (n + 2)
      have hf : Nat.fib ((n + 2) + 2) = Nat.fib (n + 2) + Nat.fib (n + 2 + 1) := Nat.fib_add_two
      have hi1 : n + 3 + 1 = (n + 2) + 2 := rfl
      have hi2 : n + 1 + 1 = n + 2 := rfl
      rw [hi1, hf]
      rw [hi2] at h1
      omega

private theorem fib_even_cassini {t : ℕ} (ht : 1 ≤ t) :
    Nat.fib (2 * t - 1) * Nat.fib (2 * t + 1) = (Nat.fib (2 * t)) ^ 2 + 1 := by
  set m := 2 * t
  have hc := fib_docagne_shift 0 (m - 1)
  have hodd_pow : (-1 : ℤ) ^ (m - 1) = -1 := by
    have hodd : Odd (m - 1) := ⟨t - 1, by omega⟩
    exact hodd.neg_one_pow
  have hi0 : (0 + 1 : ℕ) = 1 := rfl
  have hi1 : 0 + (m - 1) + 1 = m := by omega
  have hi2 : 0 + (m - 1) + 2 = m + 1 := by omega
  have hi3 : m - 1 + 1 = m := by omega
  rw [hi1, hi2, hi3, hi0, Nat.fib_one, Nat.cast_one, mul_one, hodd_pow] at hc
  have hz : (Nat.fib (m - 1) : ℤ) * (Nat.fib (m + 1) : ℤ) = (Nat.fib m : ℤ) ^ 2 + 1 := by
    linear_combination -hc
  exact_mod_cast hz

/-- The A. Hurwitz (1891) / É. Borel (1903) sharp three-convergent `1 / (√5 q²)` theorem in pure
`ℚ` (zero `Real`): for every consecutive triple `{k, k + 1, k + 2}` with `k + 2 ≤ as.length`, at
least one satisfies `5 * (r - p_j / q_j)² * q_j⁴ < 1`, and `5` cannot be replaced by any rational
`C > 5` (witnessed by Fibonacci ratios `Nat.fib (N + 2) / Nat.fib (N + 3)`). -/
theorem hurwitz_three_convergent_five_and_sharp :
    (∀ (r : ℚ) (k : ℕ),
      let a₀ := (ratCF r).fst
      let as := (ratCF r).snd
      k + 2 ≤ as.length →
        ∃ j ∈ ({k, k + 1, k + 2} : Finset ℕ),
          5 * (r - (cfConvNum a₀ as j : ℚ) / (cfConvDen a₀ as j : ℚ)) ^ 2 *
            (cfConvDen a₀ as j : ℚ) ^ 4 < 1) ∧
    ∀ C : ℚ, 5 < C →
      ∃ (r : ℚ) (k : ℕ),
        let a₀ := (ratCF r).fst
        let as := (ratCF r).snd
        k + 2 < as.length ∧
        ∀ j ∈ ({k, k + 1, k + 2} : Finset ℕ),
          1 < C * (r - (cfConvNum a₀ as j : ℚ) / (cfConvDen a₀ as j : ℚ)) ^ 2 *
            (cfConvDen a₀ as j : ℚ) ^ 4 := by
  refine ⟨?_, ?_⟩
  · dsimp only
    intro r k hk2
    obtain ⟨hcan, _, _⟩ := existsUnique_canonical_ratCF r
    obtain ⟨hnumL, hdenL, hmain, hdet_all, _⟩ := cfConv_det_coprime_sandwich_and_fib r
    set a₀ := (ratCF r).fst
    set as := (ratCF r).snd
    by_cases heq_end : k + 2 = as.length
    · refine ⟨k + 2, by simp only [Finset.mem_insert, Finset.mem_singleton, or_true], ?_⟩
      have hr_eq : r = (cfConvNum a₀ as (k + 2) : ℚ) / (cfConvDen a₀ as (k + 2) : ℚ) := by
        rw [heq_end, hnumL, hdenL, Rat.num_div_den]
      rw [hr_eq, sub_self]
      norm_num
    · have hk2_lt : k + 2 < as.length := by omega
      have hk1_lt : k + 1 < as.length := by omega
      by_contra hnone
      have hge0 : 1 ≤ 5 * (r - (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ)) ^ 2 *
          (cfConvDen a₀ as k : ℚ) ^ 4 := by
        by_contra hlt
        exact hnone ⟨k, by simp only [Finset.mem_insert, true_or], not_le.mp hlt⟩
      have hge1 : 1 ≤ 5 * (r - (cfConvNum a₀ as (k + 1) : ℚ) / (cfConvDen a₀ as (k + 1) : ℚ)) ^ 2 *
          (cfConvDen a₀ as (k + 1) : ℚ) ^ 4 := by
        by_contra hlt
        exact hnone ⟨k + 1,
          by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true],
          not_le.mp hlt⟩
      have hge2 : 1 ≤ 5 * (r - (cfConvNum a₀ as (k + 2) : ℚ) / (cfConvDen a₀ as (k + 2) : ℚ)) ^ 2 *
          (cfConvDen a₀ as (k + 2) : ℚ) ^ 4 := by
        by_contra hlt
        exact hnone ⟨k + 2, by simp only [Finset.mem_insert, Finset.mem_singleton, or_true],
          not_le.mp hlt⟩
      set q0 := cfConvDen a₀ as k
      set q1 := cfConvDen a₀ as (k + 1)
      set q2 := cfConvDen a₀ as (k + 2)
      have hq0_ge1 : 1 ≤ q0 := (hmain k (by omega)).left
      have hq1_ge1 : 1 ≤ q1 := (hmain (k + 1) (by omega)).left
      have hq2_ge1 : 1 ≤ q2 := (hmain (k + 2) hk2).left
      have hq0_pos : (0 : ℚ) < (q0 : ℚ) := by exact_mod_cast hq0_ge1
      have hq1_pos : (0 : ℚ) < (q1 : ℚ) := by exact_mod_cast hq1_ge1
      have hq2_pos : (0 : ℚ) < (q2 : ℚ) := by exact_mod_cast hq2_ge1
      set e0 : ℚ := |r - (cfConvNum a₀ as k : ℚ) / (q0 : ℚ)| * (q0 : ℚ) ^ 2
      set e1 : ℚ := |r - (cfConvNum a₀ as (k + 1) : ℚ) / (q1 : ℚ)| * (q1 : ℚ) ^ 2
      set e2 : ℚ := |r - (cfConvNum a₀ as (k + 2) : ℚ) / (q2 : ℚ)| * (q2 : ℚ) ^ 2
      obtain ⟨_, _, hD0_pos, ht1_pos_fn, herr_0, herr_1a, _⟩ :=
        cfConv_step_decomp r (show k + 1 ≤ as.length by omega)
      obtain ⟨_, _, hD1_pos, ht2_pos_fn, herr_1b, herr_2, _⟩ := cfConv_step_decomp r hk2
      have ht1_pos : 0 < evalCFTail (as.drop (k + 1)) := ht1_pos_fn hk1_lt
      have ht2_pos : 0 < evalCFTail (as.drop (k + 2)) := ht2_pos_fn hk2_lt
      have he_id : ∀ (j : ℕ), j ≤ as.length →
          |r - (cfConvNum a₀ as j : ℚ) / (cfConvDen a₀ as j : ℚ)| * (cfConvDen a₀ as j : ℚ) ^ 2 =
            |(cfConvDen a₀ as j : ℚ) * r - (cfConvNum a₀ as j : ℚ)| * (cfConvDen a₀ as j : ℚ) := by
        intro j hj
        have hqj_pos : (0 : ℚ) < (cfConvDen a₀ as j : ℚ) := by exact_mod_cast (hmain j hj).left
        have hid : r - (cfConvNum a₀ as j : ℚ) / (cfConvDen a₀ as j : ℚ) =
            ((cfConvDen a₀ as j : ℚ) * r - (cfConvNum a₀ as j : ℚ)) /
              (cfConvDen a₀ as j : ℚ) := by field_simp [ne_of_gt hqj_pos]
        rw [hid, abs_div, abs_of_pos hqj_pos]
        field_simp [ne_of_gt hqj_pos]
      have he0_val : e0 = (q0 : ℚ) / ((q1 : ℚ) + (q0 : ℚ) * evalCFTail (as.drop (k + 1))) := by
        dsimp only [e0]; rw [he_id k (by omega), herr_0]; ring
      have he1_val_a : e1 = evalCFTail (as.drop (k + 1)) * (q1 : ℚ) /
          ((q1 : ℚ) + (q0 : ℚ) * evalCFTail (as.drop (k + 1))) := by
        dsimp only [e1]; rw [he_id (k + 1) (by omega), herr_1a]; ring
      have he1_val_b : e1 = (q1 : ℚ) / ((q2 : ℚ) + (q1 : ℚ) * evalCFTail (as.drop (k + 2))) := by
        dsimp only [e1]; rw [he_id (k + 1) (by omega), herr_1b]; ring
      have he2_val : e2 = evalCFTail (as.drop (k + 2)) * (q2 : ℚ) /
          ((q2 : ℚ) + (q1 : ℚ) * evalCFTail (as.drop (k + 2))) := by
        dsimp only [e2]; rw [he_id (k + 2) hk2, herr_2]; ring
      have he0_pos : 0 < e0 := by rw [he0_val]; positivity
      have he1_pos : 0 < e1 := by rw [he1_val_a]; positivity
      have he2_pos : 0 < e2 := by rw [he2_val]; positivity
      have hrel0 : e0 * ((q1 : ℚ) / (q0 : ℚ)) ^ 2 + e1 = (q1 : ℚ) / (q0 : ℚ) := by
        rw [he0_val, he1_val_a]
        field_simp [ne_of_gt hq0_pos, ne_of_gt hD0_pos]
      have hrel1 : e1 * ((q2 : ℚ) / (q1 : ℚ)) ^ 2 + e2 = (q2 : ℚ) / (q1 : ℚ) := by
        rw [he1_val_b, he2_val]
        field_simp [ne_of_gt hq1_pos, ne_of_gt hD1_pos]
      have he_sq_of_ge : ∀ (j : ℕ),
          1 ≤ 5 * (r - (cfConvNum a₀ as j : ℚ) / (cfConvDen a₀ as j : ℚ)) ^ 2 *
            (cfConvDen a₀ as j : ℚ) ^ 4 →
          1 ≤ 5 * (|r - (cfConvNum a₀ as j : ℚ) / (cfConvDen a₀ as j : ℚ)| *
            (cfConvDen a₀ as j : ℚ) ^ 2) ^ 2 := by
        intro j hj
        have h : 5 * (|r - (cfConvNum a₀ as j : ℚ) / (cfConvDen a₀ as j : ℚ)| *
            (cfConvDen a₀ as j : ℚ) ^ 2) ^ 2 =
            5 * (r - (cfConvNum a₀ as j : ℚ) / (cfConvDen a₀ as j : ℚ)) ^ 2 *
              (cfConvDen a₀ as j : ℚ) ^ 4 := by
          rw [mul_pow, sq_abs]; ring
        linarith
      have he0_sq : 1 ≤ 5 * e0 ^ 2 := he_sq_of_ge k hge0
      have he1_sq : 1 ≤ 5 * e1 ^ 2 := he_sq_of_ge (k + 1) hge1
      have he2_sq : 1 ≤ 5 * e2 ^ 2 := he_sq_of_ge (k + 2) hge2
      obtain ⟨ak1, hdrop0, hak1_mem⟩ := drop_eq_cons_of_lt as k (by omega)
      obtain ⟨ak2, hdrop1, hak2_mem⟩ := drop_eq_cons_of_lt as (k + 1) (by omega)
      have hak1_ge1 : 1 ≤ ak1 := hcan.left ak1 hak1_mem
      have hak2_ge1 : 1 ≤ ak2 := hcan.left ak2 hak2_mem
      have hq1_step : q1 = ak1 * q0 + (cfConvState a₀ as k).fst.snd := by
        simp only [q1, q0, cfConvDen, cfConvState, hdrop0]
      have hq0_le_q1 : q0 ≤ q1 := by
        have hm : 1 * q0 ≤ ak1 * q0 := Nat.mul_le_mul_right q0 hak1_ge1
        omega
      have hq2_step : q2 = ak2 * q1 + q0 := by
        have hfst_k1 : (cfConvState a₀ as (k + 1)).fst.snd = q0 := by
          simp only [cfConvState, hdrop0, q0, cfConvDen]
        change (cfConvState a₀ as ((k + 1) + 1)).snd.snd = ak2 * q1 + q0
        rw [cfConvState, hdrop1]
        dsimp only
        rw [hfst_k1]
        rfl
      have hq1_le_q2 : q1 ≤ q2 := by
        have hm : 1 * q1 ≤ ak2 * q1 := Nat.mul_le_mul_right q1 hak2_ge1
        omega
      have hcop_consec : ∀ j : ℕ, j + 1 ≤ as.length →
          Nat.Coprime (cfConvDen a₀ as j) (cfConvDen a₀ as (j + 1)) := by
        intro j hj1
        have hdet_j := hdet_all j hj1
        have habs : ((cfConvDen a₀ as j : ℤ) * cfConvNum a₀ as (j + 1) -
            cfConvNum a₀ as j * (cfConvDen a₀ as (j + 1) : ℤ)).natAbs = 1 := by
          have heq : (cfConvDen a₀ as j : ℤ) * cfConvNum a₀ as (j + 1) -
              cfConvNum a₀ as j * (cfConvDen a₀ as (j + 1) : ℤ) = (-1 : ℤ) ^ j := by linarith
          rw [heq, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow]
        simpa only [Int.gcd_natCast_natCast] using gcd_eq_one_of_bezout_unit habs
      have hcop01 : Nat.Coprime q0 q1 := hcop_consec k (by omega)
      have hcop12 : Nat.Coprime q1 q2 := hcop_consec (k + 1) hk2
      have hx_lt := ratio_sq_lt_add_one_of_hurwitz_viol hq0_ge1 hq0_le_q1 hcop01
        he0_pos he1_pos he0_sq he1_sq hrel0
      have hy_lt := ratio_sq_lt_add_one_of_hurwitz_viol hq1_ge1 hq1_le_q2 hcop12
        he1_pos he2_pos he1_sq he2_sq hrel1
      set x : ℚ := (q1 : ℚ) / (q0 : ℚ)
      set y : ℚ := (q2 : ℚ) / (q1 : ℚ)
      have hx_pos : 0 < x := div_pos hq1_pos hq0_pos
      have hy_eq : y = (ak2 : ℚ) + x⁻¹ := by
        dsimp only [y, x]
        rw [hq2_step]
        push_cast
        field_simp [ne_of_gt hq0_pos, ne_of_gt hq1_pos]
      have hak2_eq1 : ak2 = 1 := by
        by_contra hne1
        have hge2_ak2 : (2 : ℚ) ≤ (ak2 : ℚ) := by exact_mod_cast (show 2 ≤ ak2 by omega)
        have hx_inv_pos : 0 < x⁻¹ := inv_pos.mpr hx_pos
        have hy_gt2 : 2 < y := by linarith
        nlinarith
      have hy_one : y = 1 + x⁻¹ := by
        rw [hy_eq, hak2_eq1, Nat.cast_one]
      rw [hy_one] at hy_lt
      have hcontra : x + 1 < x ^ 2 := by
        have hm := mul_lt_mul_of_pos_left hy_lt (sq_pos_of_pos hx_pos)
        have hlhs : x ^ 2 * (1 + x⁻¹) ^ 2 = (x + 1) ^ 2 := by
          field_simp [ne_of_gt hx_pos]
        have hrhs : x ^ 2 * (1 + x⁻¹ + 1) = 2 * x ^ 2 + x := by
          field_simp [ne_of_gt hx_pos]; ring
        linarith
      linarith
  · intro C hC
    obtain ⟨t, ht_ge2, ht_gt⟩ : ∃ t : ℕ, 2 ≤ t ∧ 4 / (C - 5) < (t : ℚ) :=
      ⟨(⌊4 / (C - 5)⌋).natAbs + 2, by omega, gt_floor_natAbs_add_two (4 / (C - 5))⟩
    let m : ℕ := 2 * t
    have hm_ge4 : 4 ≤ m := by omega
    let N : ℕ := 2 * m - 3
    let k : ℕ := m - 2
    let r : ℚ := (Nat.fib (N + 2) : ℚ) / (Nat.fib (N + 3) : ℚ)
    have hf3_ge1 : 1 ≤ Nat.fib (N + 3) := Nat.fib_pos.mpr (Nat.succ_pos (N + 2))
    obtain ⟨_, hcf_r, _⟩ := ratCF_fib_ratio N
    have hN3_eq : N + 3 = 2 * m := by omega
    have hcassini : Nat.fib (m - 1) * Nat.fib (m + 1) = (Nat.fib m) ^ 2 + 1 :=
      fib_even_cassini (by omega)
    have hfib_2m_sq : (Nat.fib (2 * m)) ^ 2 =
        (Nat.fib m) ^ 2 * (5 * (Nat.fib m) ^ 2 + 4) := by
      have hconv := Nat.fib_add (m - 1) m
      have hidx_lhs : m - 1 + m + 1 = 2 * m := by omega
      have hidx_m : m - 1 + 1 = m := by omega
      rw [hidx_lhs, hidx_m] at hconv
      have hf_m1 : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := by
        have h : Nat.fib ((m - 1) + 2) = Nat.fib (m - 1) + Nat.fib ((m - 1) + 1) :=
          Nat.fib_add_two
        have hi : (m - 1) + 2 = m + 1 := by omega
        rw [← hi, h, hidx_m]
      have hsum_m : Nat.fib (m - 1) * Nat.fib m + Nat.fib m * Nat.fib (m + 1) =
          Nat.fib m * (2 * Nat.fib (m - 1) + Nat.fib m) := by
        rw [hf_m1]; ring
      rw [hsum_m] at hconv
      have hlucas_sq : (2 * Nat.fib (m - 1) + Nat.fib m) ^ 2 = 5 * (Nat.fib m) ^ 2 + 4 := by
        calc (2 * Nat.fib (m - 1) + Nat.fib m) ^ 2
            = 4 * (Nat.fib (m - 1) * (Nat.fib (m - 1) + Nat.fib m)) + (Nat.fib m) ^ 2 := by ring
          _ = 4 * (Nat.fib (m - 1) * Nat.fib (m + 1)) + (Nat.fib m) ^ 2 := by rw [← hf_m1]
          _ = 4 * ((Nat.fib m) ^ 2 + 1) + (Nat.fib m) ^ 2 := by rw [hcassini]
          _ = 5 * (Nat.fib m) ^ 2 + 4 := by ring
      rw [hconv, mul_pow, hlucas_sq]
    have hC_fm : 4 < (C - 5) * ((Nat.fib m : ℚ) ^ 2) := by
      have hC5_pos : 0 < C - 5 := by linarith
      have h4_lt_Ct : 4 < (C - 5) * (t : ℚ) := by
        have hm := (div_lt_iff₀ hC5_pos).mp ht_gt
        linarith
      have hfm_ge_t : t ≤ (Nat.fib m) ^ 2 := by
        have h1 : m - 1 ≤ Nat.fib m := by
          have hs := fib_succ_ge_self (m - 1)
          have hi : m - 1 + 1 = m := by omega
          rwa [hi] at hs
        have h2 : t ≤ Nat.fib m := by omega
        have h3 : 1 ≤ Nat.fib m := by omega
        nlinarith
      have hfm_q : (t : ℚ) ≤ (Nat.fib m : ℚ) ^ 2 := by exact_mod_cast hfm_ge_t
      nlinarith
    refine ⟨r, k, ?_, ?_⟩
    · dsimp only [r]
      simp only [hcf_r, List.length_append, List.length_replicate, List.length_singleton]
      omega
    · intro j hj
      have hj_cases : j = k ∨ j = k + 1 ∨ j = k + 2 := by
        rcases Finset.mem_insert.mp hj with rfl | hj1
        · exact Or.inl rfl
        · rcases Finset.mem_insert.mp hj1 with rfl | hj2
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Finset.mem_singleton.mp hj2))
      have hj_le_N : j ≤ N := by
        rcases hj_cases with rfl | rfl | rfl <;> omega
      dsimp only [r]
      simp only [hcf_r]
      change 1 < C * (r - ((cfConvNum 0 (List.replicate N 1 ++ [2]) j : ℤ) : ℚ) /
        (cfConvDen 0 (List.replicate N 1 ++ [2]) j : ℚ)) ^ 2 *
        (cfConvDen 0 (List.replicate N 1 ++ [2]) j : ℚ) ^ 4
      obtain ⟨hconv_j, _⟩ := cfConvState_replicate_one N j hj_le_N
      have hpj : cfConvNum 0 (List.replicate N 1 ++ [2]) j = (Nat.fib j : ℤ) :=
        congrArg Prod.fst hconv_j
      have hqj : cfConvDen 0 (List.replicate N 1 ++ [2]) j = Nat.fib (j + 1) :=
        congrArg Prod.snd hconv_j
      rw [hpj, hqj]
      have hdoc := fib_docagne_shift (N + 1 - j) j
      have hi1 : N + 1 - j + j + 1 = N + 2 := by omega
      have hi2 : N + 1 - j + j + 2 = N + 3 := by omega
      have hi3 : N + 1 - j + 1 = N + 2 - j := by omega
      rw [hi1, hi2, hi3] at hdoc
      have hdoc_sq : ((Nat.fib (N + 2) : ℚ) * (Nat.fib (j + 1) : ℚ) -
          (Nat.fib (N + 3) : ℚ) * (Nat.fib j : ℚ)) ^ 2 =
          (Nat.fib (N + 2 - j) : ℚ) ^ 2 := by
        have hsq_z : ((Nat.fib (N + 2) : ℤ) * (Nat.fib (j + 1) : ℤ) -
            (Nat.fib (N + 3) : ℤ) * (Nat.fib j : ℤ)) ^ 2 =
            (Nat.fib (N + 2 - j) : ℤ) ^ 2 := by
          rw [hdoc, mul_pow, show ((-1 : ℤ) ^ j) ^ 2 = 1 by
            rw [sq]; exact neg_one_pow_sq_int j, one_mul]
        exact_mod_cast hsq_z
      have hqj_pos : (0 : ℚ) < (Nat.fib (j + 1) : ℚ) := by
        exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos j)
      have hfN3_pos : (0 : ℚ) < (Nat.fib (N + 3) : ℚ) := by exact_mod_cast hf3_ge1
      have herr_formula : (r - ((Nat.fib j : ℤ) : ℚ) / (Nat.fib (j + 1) : ℚ)) ^ 2 *
          (Nat.fib (j + 1) : ℚ) ^ 4 =
          ((Nat.fib (j + 1) : ℚ) * (Nat.fib (N + 2 - j) : ℚ)) ^ 2 /
            (Nat.fib (2 * m) : ℚ) ^ 2 := by
        have hbase : (r - ((Nat.fib j : ℤ) : ℚ) / (Nat.fib (j + 1) : ℚ)) *
            (Nat.fib (j + 1) : ℚ) ^ 2 =
            ((Nat.fib (N + 2) : ℚ) * (Nat.fib (j + 1) : ℚ) -
              (Nat.fib (N + 3) : ℚ) * (Nat.fib j : ℚ)) * (Nat.fib (j + 1) : ℚ) /
              (Nat.fib (2 * m) : ℚ) := by
          dsimp only [r]
          rw [Int.cast_natCast, ← hN3_eq]
          field_simp [ne_of_gt hqj_pos, ne_of_gt hfN3_pos]
        calc (r - ((Nat.fib j : ℤ) : ℚ) / (Nat.fib (j + 1) : ℚ)) ^ 2 *
              (Nat.fib (j + 1) : ℚ) ^ 4
            = ((r - ((Nat.fib j : ℤ) : ℚ) / (Nat.fib (j + 1) : ℚ)) *
                (Nat.fib (j + 1) : ℚ) ^ 2) ^ 2 := by ring
          _ = (((Nat.fib (N + 2) : ℚ) * (Nat.fib (j + 1) : ℚ) -
                (Nat.fib (N + 3) : ℚ) * (Nat.fib j : ℚ)) * (Nat.fib (j + 1) : ℚ) /
                (Nat.fib (2 * m) : ℚ)) ^ 2 := by rw [hbase]
          _ = ((Nat.fib (N + 2) : ℚ) * (Nat.fib (j + 1) : ℚ) -
                (Nat.fib (N + 3) : ℚ) * (Nat.fib j : ℚ)) ^ 2 * (Nat.fib (j + 1) : ℚ) ^ 2 /
                (Nat.fib (2 * m) : ℚ) ^ 2 := by ring
          _ = ((Nat.fib (j + 1) : ℚ) * (Nat.fib (N + 2 - j) : ℚ)) ^ 2 /
                (Nat.fib (2 * m) : ℚ) ^ 2 := by rw [hdoc_sq]; ring
      have hprod_ge : (Nat.fib m) ^ 2 ≤ Nat.fib (j + 1) * Nat.fib (N + 2 - j) := by
        rcases hj_cases with rfl | rfl | rfl
        · have h1 : k + 1 = m - 1 := by omega
          have h2 : N + 2 - k = m + 1 := by omega
          rw [h1, h2, hcassini]
          omega
        · have h1 : k + 1 + 1 = m := by omega
          have h2 : N + 2 - (k + 1) = m := by omega
          rw [h1, h2, ← sq]
        · have h1 : k + 2 + 1 = m + 1 := by omega
          have h2 : N + 2 - (k + 2) = m - 1 := by omega
          rw [h1, h2, mul_comm, hcassini]
          omega
      have hprod_sq_q : (Nat.fib m : ℚ) ^ 4 ≤
          ((Nat.fib (j + 1) : ℚ) * (Nat.fib (N + 2 - j) : ℚ)) ^ 2 := by
        have h_q : (Nat.fib m : ℚ) ^ 2 ≤
            (Nat.fib (j + 1) : ℚ) * (Nat.fib (N + 2 - j) : ℚ) := by
          exact_mod_cast hprod_ge
        nlinarith [sq_nonneg ((Nat.fib m : ℚ))]
      have hf2m_q : (Nat.fib (2 * m) : ℚ) ^ 2 =
          (Nat.fib m : ℚ) ^ 2 * (5 * (Nat.fib m : ℚ) ^ 2 + 4) := by
        exact_mod_cast hfib_2m_sq
      have hfm_pos : (0 : ℚ) < (Nat.fib m : ℚ) := by
        exact_mod_cast Nat.fib_pos.mpr (show 0 < m by omega)
      have hf2m_pos : (0 : ℚ) < (Nat.fib (2 * m) : ℚ) ^ 2 := by
        rw [hf2m_q]
        positivity
      have hassoc : C * (r - ((Nat.fib j : ℤ) : ℚ) / (Nat.fib (j + 1) : ℚ)) ^ 2 *
          (Nat.fib (j + 1) : ℚ) ^ 4 =
          (C * ((Nat.fib (j + 1) : ℚ) * (Nat.fib (N + 2 - j) : ℚ)) ^ 2) /
            (Nat.fib (2 * m) : ℚ) ^ 2 := by
        rw [mul_assoc, herr_formula, mul_div_assoc]
      rw [hassoc, lt_div_iff₀ hf2m_pos, one_mul, hf2m_q]
      have hC_pos : 0 < C := by linarith
      nlinarith [sq_pos_of_pos hfm_pos]

/-! ### 3. J.-L. Lagrange's (1770) periodic `√D` CF and complete negative Pell `iff` -/

/-- Computable Gauss–Lagrange quadratic-irrational step on `(P_k + √D) / Q_k`, returning
`(a_k, P_{k + 1}, Q_{k + 1})`. -/
@[expose] def quadCFStep (D P Q : ℕ) : ℕ × ℕ × ℕ :=
  let a := (P + Nat.sqrt D) / Q
  let P' := a * Q - P
  (a, P', (D - P' ^ 2) / Q)

/-- `k`-th Gauss–Lagrange state `(P_k, Q_k)` of `√D`, starting at `(P_0, Q_0) = (0, 1)`. -/
@[expose] def sqrtCFState (D : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 =>
      let (P, Q) := sqrtCFState D k
      let (_, P', Q') := quadCFStep D P Q
      (P', Q')

/-- `k`-th partial quotient `a_k = (P_k + ⌊√D⌋) / Q_k` of `√D` (`a_0 = ⌊√D⌋`). -/
@[expose] def sqrtCFQuot (D k : ℕ) : ℕ :=
  let s := sqrtCFState D k
  (s.fst + Nat.sqrt D) / s.snd

/-- Bounded fuel helper finding the least `k ≥ 1` with `Q_k = 1` (provably `≤ 2 * D`). -/
@[expose] def sqrtCFPeriodLoop (D P Q k : ℕ) : ℕ → ℕ
  | 0 => k
  | fuel + 1 =>
      let (_, P', Q') := quadCFStep D P Q
      if Q' = 1 then k + 1
      else sqrtCFPeriodLoop D P' Q' (k + 1) fuel

/-- Computable minimal period `ℓ = sqrtCFPeriod D` of the continued fraction of `√D`. -/
@[expose] def sqrtCFPeriod (D : ℕ) : ℕ :=
  sqrtCFPeriodLoop D 0 1 0 (2 * D)

/-- Computable `k`-th convergent `(p_k, q_k)` of `√D`. -/
@[expose] def sqrtCFConvState (D : ℕ) : ℕ → (ℤ × ℕ) × (ℤ × ℕ)
  | 0 => ((1, 0), ((Nat.sqrt D : ℤ), 1))
  | k + 1 =>
      let ((pPrev, qPrev), (pCur, qCur)) := sqrtCFConvState D k
      let a := sqrtCFQuot D (k + 1)
      ((pCur, qCur), ((a : ℤ) * pCur + pPrev, a * qCur + qPrev))

/-- `k`-th convergent numerator `p_k : ℤ` of `√D`. -/
@[expose] def sqrtCFConvNum (D k : ℕ) : ℤ :=
  let (_, (p, _)) := sqrtCFConvState D k
  p

/-- `k`-th convergent denominator `q_k : ℕ` of `√D`. -/
@[expose] def sqrtCFConvDen (D k : ℕ) : ℕ :=
  let (_, (_, q)) := sqrtCFConvState D k
  q

private def IsReduced (D P Q : ℕ) : Prop :=
  Q ∣ D - P ^ 2 ∧ P ≤ Nat.sqrt D ∧ Q ≤ P + Nat.sqrt D ∧ Nat.sqrt D < P + Q

private theorem nonsquare_bounds {D : ℕ} (hD : ¬ IsSquare D) :
    2 ≤ D ∧ 1 ≤ Nat.sqrt D ∧ (Nat.sqrt D) ^ 2 < D ∧
      D ≤ (Nat.sqrt D) ^ 2 + 2 * Nat.sqrt D := by
  have h0 : D ≠ 0 := fun h => hD (h ▸ ⟨0, rfl⟩)
  have h1 : D ≠ 1 := fun h => hD (h ▸ ⟨1, rfl⟩)
  have hge2 : 2 ≤ D := by omega
  have hs_pos : 1 ≤ Nat.sqrt D := Nat.sqrt_pos.mpr (by omega)
  have hs_le : (Nat.sqrt D) ^ 2 ≤ D := by
    rw [sq]
    exact Nat.sqrt_le D
  have hs_ne : (Nat.sqrt D) ^ 2 ≠ D := fun h => hD ⟨Nat.sqrt D, by rw [← sq, h]⟩
  have hs_lt : D < (Nat.sqrt D + 1) ^ 2 := by
    rw [sq]
    exact Nat.lt_succ_sqrt D
  exact ⟨hge2, hs_pos, lt_of_le_of_ne hs_le hs_ne, by nlinarith⟩

private theorem isReduced_bounds {D P Q : ℕ} (hD : ¬ IsSquare D) (hr : IsReduced D P Q) :
    1 ≤ P ∧ 1 ≤ Q ∧ Q ≤ 2 * Nat.sqrt D ∧ P ^ 2 < D ∧ Q * ((D - P ^ 2) / Q) = D - P ^ 2 := by
  obtain ⟨_, _, hs_sq_lt, _⟩ := nonsquare_bounds hD
  obtain ⟨hdvd, hP_le, hQ_le, hsum_gt⟩ := hr
  have hP_pos : 1 ≤ P := by omega
  have hQ_pos : 1 ≤ Q := by omega
  have hQ_2s : Q ≤ 2 * Nat.sqrt D := by omega
  have hP2_lt : P ^ 2 < D := by nlinarith
  exact ⟨hP_pos, hQ_pos, hQ_2s, hP2_lt, Nat.mul_div_cancel' hdvd⟩

private theorem isReduced_dual {D P Q : ℕ} (hD : ¬ IsSquare D) (hr : IsReduced D P Q) :
    IsReduced D P ((D - P ^ 2) / Q) ∧ (D - P ^ 2) / ((D - P ^ 2) / Q) = Q := by
  obtain ⟨_, _, hs_sq_lt, hD_upper⟩ := nonsquare_bounds hD
  obtain ⟨_, hQ_pos, _, hP2_lt, hmul⟩ := isReduced_bounds hD hr
  obtain ⟨_, hP_le, hQ_le, hsum_gt⟩ := hr
  set Q' := (D - P ^ 2) / Q
  have hQ'_pos : 1 ≤ Q' := by
    rcases Nat.eq_zero_or_pos Q' with hQ'0 | hpos
    · exfalso
      rw [hQ'0, mul_zero] at hmul
      have hpos_sub : 1 ≤ D - P ^ 2 := Nat.sub_pos_of_lt hP2_lt
      omega
    · exact hpos
  have hdvd' : Q' ∣ D - P ^ 2 := ⟨Q, by rw [mul_comm, hmul]⟩
  have hQ'_le : Q' ≤ P + Nat.sqrt D := by
    by_contra hgt
    have h1 : P + Nat.sqrt D + 1 ≤ Q' := by omega
    have h2 : Nat.sqrt D - P + 1 ≤ Q := by omega
    have hprod : (Nat.sqrt D - P + 1) * (P + Nat.sqrt D + 1) ≤ Q * Q' := Nat.mul_le_mul h2 h1
    have hid : (Nat.sqrt D - P + 1) * (P + Nat.sqrt D + 1) =
        (Nat.sqrt D) ^ 2 + 2 * Nat.sqrt D + 1 - P ^ 2 := by
      zify [hP_le, show P ^ 2 ≤ (Nat.sqrt D) ^ 2 + 2 * Nat.sqrt D + 1 by nlinarith]
      ring
    omega
  have hsum_gt' : Nat.sqrt D < P + Q' := by
    by_contra hle
    have h1 : Q' ≤ Nat.sqrt D - P := by omega
    have hprod : Q * Q' ≤ (P + Nat.sqrt D) * (Nat.sqrt D - P) := Nat.mul_le_mul hQ_le h1
    have hid : (P + Nat.sqrt D) * (Nat.sqrt D - P) = (Nat.sqrt D) ^ 2 - P ^ 2 := by
      zify [hP_le, show P ^ 2 ≤ (Nat.sqrt D) ^ 2 by nlinarith]
      ring
    omega
  refine ⟨⟨hdvd', hP_le, hQ'_le, hsum_gt'⟩, ?_⟩
  have hcancel : Q' * ((D - P ^ 2) / Q') = Q' * Q := by
    rw [Nat.mul_div_cancel' hdvd', mul_comm, hmul]
  exact Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le zero_lt_one hQ'_pos) hcancel

private theorem quadCFStep_reduced {D P Q : ℕ} (hD : ¬ IsSquare D) (hr : IsReduced D P Q) :
    let step := quadCFStep D P Q
    1 ≤ step.fst ∧
    P + step.snd.fst = step.fst * Q ∧
    Q * step.snd.snd = D - step.snd.fst ^ 2 ∧
    IsReduced D step.snd.fst step.snd.snd ∧
    quadCFStep D step.snd.fst Q = (step.fst, P, (D - P ^ 2) / Q) := by
  obtain ⟨_, _, hs_sq_lt, hD_upper⟩ := nonsquare_bounds hD
  obtain ⟨_, hQ_pos, _, _, hmul_orig⟩ := isReduced_bounds hD hr
  obtain ⟨hdvd, hP_le, hQ_le, hsum_gt⟩ := hr
  set s := Nat.sqrt D
  set a := (P + s) / Q
  set P' := a * Q - P
  set Q' := (D - P' ^ 2) / Q
  have ha_ge1 : 1 ≤ a := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hdiv_le : a * Q ≤ P + s := Nat.div_mul_le_self (P + s) Q
  have hdiv_gt : P + s < (a + 1) * Q := by
    have hm : Q * a + (P + s) % Q = P + s := Nat.div_add_mod (P + s) Q
    have hlt := Nat.mod_lt (P + s) (show 0 < Q by omega)
    nlinarith
  have hP_lt_aQ : P < a * Q := by
    by_cases hQs : Q ≤ s
    · nlinarith
    · nlinarith
  have hPP' : P + P' = a * Q := by omega
  have hP'_le : P' ≤ s := by omega
  have hP'2_lt : P' ^ 2 < D := by nlinarith
  have hdvd_P' : Q ∣ D - P' ^ 2 := by
    obtain ⟨c, hc⟩ := hdvd
    have hc_z : (D : ℤ) - (P : ℤ) ^ 2 = (Q : ℤ) * (c : ℤ) := by
      zify [show P ^ 2 ≤ D by omega] at hc
      exact hc
    have hdiff_z : (D : ℤ) - (P' : ℤ) ^ 2 =
        (Q : ℤ) * ((c : ℤ) + 2 * (a : ℤ) * (P : ℤ) - (a : ℤ) ^ 2 * (Q : ℤ)) := by
      have hPP'_z : (P' : ℤ) = (a : ℤ) * (Q : ℤ) - (P : ℤ) := by omega
      rw [hPP'_z]
      linear_combination hc_z
    have hdvd_z : (Q : ℤ) ∣ ((D - P' ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (le_of_lt hP'2_lt), Nat.cast_pow]
      exact ⟨(c : ℤ) + 2 * (a : ℤ) * (P : ℤ) - (a : ℤ) ^ 2 * (Q : ℤ), hdiff_z⟩
    exact Int.natCast_dvd_natCast.mp hdvd_z
  have hQQ' : Q * Q' = D - P' ^ 2 := Nat.mul_div_cancel' hdvd_P'
  have hs_lt_P'Q : s < P' + Q := by nlinarith
  have hred_mid : IsReduced D P' Q := ⟨hdvd_P', hP'_le, by nlinarith, hs_lt_P'Q⟩
  have hred_next : IsReduced D P' Q' := (isReduced_dual hD hred_mid).left
  refine ⟨ha_ge1, hPP', hQQ', hred_next, ?_⟩
  have hrev_div : (P' + s) / Q = a := by
    have hsp : s - P + P = s := Nat.sub_add_cancel hP_le
    have heq : P' + s = (s - P) + Q * a := by nlinarith
    have hlt : s - P < Q := by omega
    rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]
  have hrev_P : a * Q - P' = P := by omega
  dsimp only [quadCFStep]
  change ((P' + s) / Q, ((P' + s) / Q) * Q - P', (D - (((P' + s) / Q) * Q - P') ^ 2) / Q) =
    (a, P, (D - P ^ 2) / Q)
  rw [hrev_div, hrev_P]

private theorem quadCFStep_inj_on_reduced {D P₁ Q₁ P₂ Q₂ : ℕ} (hD : ¬ IsSquare D)
    (hr₁ : IsReduced D P₁ Q₁) (hr₂ : IsReduced D P₂ Q₂)
    (heq : ((quadCFStep D P₁ Q₁).snd.fst, (quadCFStep D P₁ Q₁).snd.snd) =
      ((quadCFStep D P₂ Q₂).snd.fst, (quadCFStep D P₂ Q₂).snd.snd)) :
    (P₁, Q₁) = (P₂, Q₂) := by
  have hp' : (quadCFStep D P₁ Q₁).snd.fst = (quadCFStep D P₂ Q₂).snd.fst :=
    congrArg Prod.fst heq
  have hq' : (quadCFStep D P₁ Q₁).snd.snd = (quadCFStep D P₂ Q₂).snd.snd :=
    congrArg Prod.snd heq
  obtain ⟨_, _, hmul₁, hr₁', hrev₁⟩ := quadCFStep_reduced hD hr₁
  obtain ⟨_, _, hmul₂, _, hrev₂⟩ := quadCFStep_reduced hD hr₂
  obtain ⟨_, hQ'_pos, _, _, _⟩ := isReduced_bounds hD hr₁'
  have hQ_eq : Q₁ = Q₂ := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < (quadCFStep D P₁ Q₁).snd.snd by omega)
    rw [hmul₁, hp', ← hmul₂, hq']
  subst hQ_eq
  have hrev_eq : (quadCFStep D (quadCFStep D P₁ Q₁).snd.fst Q₁).snd.fst =
      (quadCFStep D (quadCFStep D P₂ Q₁).snd.fst Q₁).snd.fst := by rw [hp']
  rw [hrev₁, hrev₂] at hrev_eq
  exact Prod.ext hrev_eq rfl

private theorem sqrtCFState_one {D : ℕ} (hD : ¬ IsSquare D) :
    sqrtCFState D 1 = (Nat.sqrt D, D - (Nat.sqrt D) ^ 2) ∧
    IsReduced D (sqrtCFState D 1).fst (sqrtCFState D 1).snd := by
  obtain ⟨_, _, hs_sq_lt, hD_upper⟩ := nonsquare_bounds hD
  have hst1 : sqrtCFState D 1 = (Nat.sqrt D, D - (Nat.sqrt D) ^ 2) := by
    simp only [sqrtCFState, quadCFStep, zero_add, Nat.div_one, mul_one, tsub_zero]
  rw [hst1]
  refine ⟨rfl, ⟨dvd_rfl, le_rfl, by omega, by omega⟩⟩

private theorem sqrtCFState_isReduced {D : ℕ} (hD : ¬ IsSquare D) :
    ∀ k : ℕ, 1 ≤ k → IsReduced D (sqrtCFState D k).fst (sqrtCFState D k).snd
  | 0, hk => by omega
  | 1, _ => (sqrtCFState_one hD).right
  | k + 2, _ => by
      have ih := sqrtCFState_isReduced hD (k + 1) (by omega)
      exact (quadCFStep_reduced hD ih).right.right.right.left

private theorem sqrtCFState_inj_shift {D : ℕ} (hD : ¬ IsSquare D) :
    ∀ (t a b : ℕ), 1 ≤ a → 1 ≤ b →
      sqrtCFState D (a + t) = sqrtCFState D (b + t) →
      sqrtCFState D a = sqrtCFState D b
  | 0, _, _, _, _, h => h
  | t + 1, a, b, ha, hb, h => by
      have hstep : sqrtCFState D ((a + t) + 1) = sqrtCFState D ((b + t) + 1) := by
        simpa only [add_assoc] using h
      have hra := sqrtCFState_isReduced hD (a + t) (by omega)
      have hrb := sqrtCFState_isReduced hD (b + t) (by omega)
      have heq_ab : sqrtCFState D (a + t) = sqrtCFState D (b + t) := by
        have hinj := quadCFStep_inj_on_reduced hD hra hrb hstep
        exact Prod.ext (congrArg Prod.fst hinj) (congrArg Prod.snd hinj)
      exact sqrtCFState_inj_shift hD t a b ha hb heq_ab

private theorem sqrtCFPeriodLoop_spec (D : ℕ) :
    ∀ (fuel k : ℕ),
      (∃ m : ℕ, 1 ≤ m ∧ m ≤ fuel ∧ (sqrtCFState D (k + m)).snd = 1) →
      let res := sqrtCFPeriodLoop D (sqrtCFState D k).fst (sqrtCFState D k).snd k fuel
      k + 1 ≤ res ∧ res ≤ k + fuel ∧
      (sqrtCFState D res).snd = 1 ∧
      ∀ j : ℕ, k + 1 ≤ j → j < res → (sqrtCFState D j).snd ≠ 1
  | 0, _, ⟨m, hm1, hm0, _⟩ => by omega
  | fuel + 1, k, hex => by
      dsimp only [sqrtCFPeriodLoop]
      have hsnd_eq : (quadCFStep D (sqrtCFState D k).fst (sqrtCFState D k).snd).snd.snd =
          (sqrtCFState D (k + 1)).snd := rfl
      have hfst_eq : (quadCFStep D (sqrtCFState D k).fst (sqrtCFState D k).snd).snd.fst =
          (sqrtCFState D (k + 1)).fst := rfl
      rw [hsnd_eq, hfst_eq]
      split_ifs with h1
      · exact ⟨le_rfl, by omega, h1, fun j hj1 hj2 => by omega⟩
      · have hex' : ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ fuel ∧ (sqrtCFState D (k + 1 + m')).snd = 1 := by
          obtain ⟨m, hm1, hm_le, hm_eq⟩ := hex
          have hm_ne1 : m ≠ 1 := by
            intro rfl
            exact h1 hm_eq
          exact ⟨m - 1, by omega, by omega, by
            have hi : k + 1 + (m - 1) = k + m := by omega
            rwa [hi]⟩
        obtain ⟨hlo, hhi, heq1, hmin⟩ := sqrtCFPeriodLoop_spec D fuel (k + 1) hex'
        refine ⟨by omega, by omega, heq1, fun j hj1 hj_lt => ?_⟩
        by_cases hjk1 : j = k + 1
        · rwa [hjk1]
        · exact hmin j (by omega) hj_lt

private theorem exists_return_le_two_mul {D : ℕ} (hD : ¬ IsSquare D) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2 * D ∧ (sqrtCFState D m).snd = 1 := by
  obtain ⟨_, hs_pos, hs_sq_lt, hD_upper⟩ := nonsquare_bounds hD
  set s := Nat.sqrt D
  let f : Fin (2 * s ^ 2 + 1) → Fin s × Fin (2 * s) := fun i =>
    let hr := sqrtCFState_isReduced hD (i.val + 1) (by omega)
    let hb := isReduced_bounds hD hr
    (⟨(sqrtCFState D (i.val + 1)).fst - 1, by have := hr.right.left; have := hb.left; omega⟩,
     ⟨(sqrtCFState D (i.val + 1)).snd - 1,
       by have := hb.right.left; have := hb.right.right.left; omega⟩)
  have hcard : Fintype.card (Fin s × Fin (2 * s)) < Fintype.card (Fin (2 * s ^ 2 + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    ring_nf
    omega
  obtain ⟨a, b, hab_ne, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hstate_eq : ∀ x y : Fin (2 * s ^ 2 + 1), f x = f y →
      sqrtCFState D (x.val + 1) = sqrtCFState D (y.val + 1) := by
    intro x y hfxy
    have hfx := congrArg (fun p => p.fst.val) hfxy
    have hfy := congrArg (fun p => p.snd.val) hfxy
    dsimp only [f] at hfx hfy
    have hbx := isReduced_bounds hD (sqrtCFState_isReduced hD (x.val + 1) (by omega))
    have hby := isReduced_bounds hD (sqrtCFState_isReduced hD (y.val + 1) (by omega))
    have hp_eq : (sqrtCFState D (x.val + 1)).fst = (sqrtCFState D (y.val + 1)).fst := by
      have := hbx.left; have := hby.left; omega
    have hq_eq : (sqrtCFState D (x.val + 1)).snd = (sqrtCFState D (y.val + 1)).snd := by
      have := hbx.right.left; have := hby.right.left; omega
    exact Prod.ext hp_eq hq_eq
  have hab_val_ne : a.val ≠ b.val := Fin.val_ne_of_ne hab_ne
  obtain ⟨i, j, hij_lt, hj_le, hij_st⟩ :
      ∃ i j : ℕ, i < j ∧ j ≤ 2 * s ^ 2 ∧ sqrtCFState D (i + 1) = sqrtCFState D (j + 1) := by
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · exact ⟨a.val, b.val, hlt, by omega, hstate_eq a b hfab⟩
    · exact False.elim (hab_val_ne heq)
    · exact ⟨b.val, a.val, hgt, by omega, hstate_eq b a hfab.symm⟩
  set m := j - i
  have hm1 : 1 ≤ m := by omega
  have hm_le : m ≤ 2 * D := by
    have hm_le_j : m ≤ j := Nat.sub_le j i
    nlinarith
  have hshift : sqrtCFState D (1 + i) = sqrtCFState D ((m + 1) + i) := by
    have hi1 : 1 + i = i + 1 := by omega
    have hi2 : (m + 1) + i = j + 1 := by omega
    rw [hi1, hi2]
    exact hij_st
  have hm1_eq : sqrtCFState D 1 = sqrtCFState D (m + 1) :=
    sqrtCFState_inj_shift hD i 1 (m + 1) le_rfl (by omega) hshift
  have hs1_red : IsReduced D s 1 := ⟨one_dvd _, le_rfl, by omega, by omega⟩
  have hs1_step : ((quadCFStep D s 1).snd.fst, (quadCFStep D s 1).snd.snd) = sqrtCFState D 1 := by
    rw [(sqrtCFState_one hD).left]
    simp only [quadCFStep, Nat.div_one, mul_one]
    have hsub : s + s - s = s := by omega
    dsimp only [s] at hsub ⊢
    rw [hsub]
  have hm_red := sqrtCFState_isReduced hD m hm1
  have hm_eq_s1 : (s, 1) = sqrtCFState D m :=
    quadCFStep_inj_on_reduced hD hs1_red hm_red (hs1_step.trans hm1_eq)
  exact ⟨m, hm1, hm_le, (congrArg Prod.snd hm_eq_s1).symm⟩

private theorem sqrtCFConv_quad_invariants {D : ℕ} (hD : ¬ IsSquare D) :
    ∀ k : ℕ,
      let st := sqrtCFConvState D k
      st.fst.fst ^ 2 - (D : ℤ) * (st.fst.snd : ℤ) ^ 2 =
        (-1 : ℤ) ^ k * ((sqrtCFState D k).snd : ℤ) ∧
      st.snd.fst ^ 2 - (D : ℤ) * (st.snd.snd : ℤ) ^ 2 =
        (-1 : ℤ) ^ (k + 1) * ((sqrtCFState D (k + 1)).snd : ℤ) ∧
      st.snd.fst * st.fst.fst - (D : ℤ) * (st.snd.snd : ℤ) * (st.fst.snd : ℤ) =
        (-1 : ℤ) ^ k * ((sqrtCFState D (k + 1)).fst : ℤ)
  | 0 => by
      obtain ⟨_, _, hs_sq_lt, _⟩ := nonsquare_bounds hD
      simp only [sqrtCFConvState, sqrtCFState, quadCFStep, zero_add, Nat.div_one, mul_one,
        tsub_zero]
      rw [Nat.cast_sub (le_of_lt hs_sq_lt), Nat.cast_pow]
      refine ⟨by ring, by ring, by ring⟩
  | k + 1 => by
      obtain ⟨hprev, hcur, hcross⟩ := sqrtCFConv_quad_invariants hD k
      have hr1 := sqrtCFState_isReduced hD (k + 1) (by omega)
      obtain ⟨_, hQ_pos, _, _, _⟩ := isReduced_bounds hD hr1
      obtain ⟨_, hPP', hQQ', hr2, _⟩ := quadCFStep_reduced hD hr1
      obtain ⟨_, _, _, hP'2_lt, _⟩ := isReduced_bounds hD hr2
      change (sqrtCFState D (k + 1)).fst + (sqrtCFState D (k + 2)).fst =
        sqrtCFQuot D (k + 1) * (sqrtCFState D (k + 1)).snd at hPP'
      change (sqrtCFState D (k + 1)).snd * (sqrtCFState D (k + 2)).snd =
        D - (sqrtCFState D (k + 2)).fst ^ 2 at hQQ'
      change (sqrtCFState D (k + 2)).fst ^ 2 < D at hP'2_lt
      set Pk1 : ℤ := ((sqrtCFState D (k + 1)).fst : ℤ)
      set Qk1 : ℤ := ((sqrtCFState D (k + 1)).snd : ℤ)
      set Pk2 : ℤ := ((sqrtCFState D (k + 2)).fst : ℤ)
      set Qk2 : ℤ := ((sqrtCFState D (k + 2)).snd : ℤ)
      set ak1 : ℤ := (sqrtCFQuot D (k + 1) : ℤ)
      have hPP'_z : Pk1 + Pk2 = ak1 * Qk1 := by
        dsimp only [Pk1, Pk2, ak1, Qk1]
        exact_mod_cast hPP'
      have hQQ'_z : Qk1 * Qk2 = (D : ℤ) - Pk2 ^ 2 := by
        have hcast : ((D - (sqrtCFState D (k + 2)).fst ^ 2 : ℕ) : ℤ) = (D : ℤ) - Pk2 ^ 2 := by
          dsimp only [Pk2]
          rw [Nat.cast_sub (le_of_lt hP'2_lt), Nat.cast_pow]
        rw [← hcast]
        dsimp only [Qk1, Qk2]
        exact_mod_cast hQQ'
      dsimp only [sqrtCFConvState]
      refine ⟨hcur, ?_, ?_⟩
      · push_cast
        have hQk1_ne : Qk1 ≠ 0 := by
          dsimp only [Qk1]
          exact_mod_cast (show (sqrtCFState D (k + 1)).snd ≠ 0 by omega)
        apply mul_left_cancel₀ hQk1_ne
        set p1 := (sqrtCFConvState D k).snd.fst
        set q1 : ℤ := ((sqrtCFConvState D k).snd.snd : ℤ)
        set p0 := (sqrtCFConvState D k).fst.fst
        set q0 : ℤ := ((sqrtCFConvState D k).fst.snd : ℤ)
        have hexp : (ak1 * p1 + p0) ^ 2 - (D : ℤ) * (ak1 * q1 + q0) ^ 2 =
            ak1 ^ 2 * (p1 ^ 2 - (D : ℤ) * q1 ^ 2) +
              2 * ak1 * (p1 * p0 - (D : ℤ) * q1 * q0) +
              (p0 ^ 2 - (D : ℤ) * q0 ^ 2) := by ring
        have hQd : (sqrtCFState D k).snd * (sqrtCFState D (k + 1)).snd =
            D - (sqrtCFState D (k + 1)).fst ^ 2 := by
          cases k with
          | zero =>
              rw [(sqrtCFState_one hD).left]
              dsimp only [sqrtCFState]
              rw [one_mul]
          | succ k' =>
              have hr_sub := sqrtCFState_isReduced hD (k' + 1) (by omega)
              exact (quadCFStep_reduced hD hr_sub).right.right.left
        have hQd_z : ((sqrtCFState D k).snd : ℤ) * Qk1 = (D : ℤ) - Pk1 ^ 2 := by
          obtain ⟨_, _, _, hPk1_lt, _⟩ := isReduced_bounds hD hr1
          have hcast : ((D - (sqrtCFState D (k + 1)).fst ^ 2 : ℕ) : ℤ) = (D : ℤ) - Pk1 ^ 2 := by
            dsimp only [Pk1]
            rw [Nat.cast_sub (le_of_lt hPk1_lt), Nat.cast_pow]
          rw [← hcast]
          dsimp only [Qk1]
          exact_mod_cast hQd
        have hPk2_eq : Pk2 = ak1 * Qk1 - Pk1 := by linear_combination hPP'_z
        calc Qk1 * ((ak1 * p1 + p0) ^ 2 - (D : ℤ) * (ak1 * q1 + q0) ^ 2)
            = Qk1 * (ak1 ^ 2 * ((-1 : ℤ) ^ (k + 1) * Qk1) +
                2 * ak1 * ((-1 : ℤ) ^ k * Pk1) +
                (-1 : ℤ) ^ k * ((sqrtCFState D k).snd : ℤ)) := by
              rw [hexp, hcur, hcross, hprev]
          _ = (-1 : ℤ) ^ k * (-(ak1 * Qk1) ^ 2 + 2 * ak1 * Qk1 * Pk1 +
                ((sqrtCFState D k).snd : ℤ) * Qk1) := by
              rw [pow_succ]; ring
          _ = (-1 : ℤ) ^ k * ((D : ℤ) - (ak1 * Qk1 - Pk1) ^ 2) := by
              rw [hQd_z]; ring
          _ = (-1 : ℤ) ^ k * ((D : ℤ) - Pk2 ^ 2) := by rw [← hPk2_eq]
          _ = (-1 : ℤ) ^ k * (Qk1 * Qk2) := by rw [← hQQ'_z]
          _ = Qk1 * ((-1 : ℤ) ^ (k + 1 + 1) * Qk2) := by
              rw [pow_succ, pow_succ]; ring
      · push_cast
        set p1 := (sqrtCFConvState D k).snd.fst
        set q1 : ℤ := ((sqrtCFConvState D k).snd.snd : ℤ)
        set p0 := (sqrtCFConvState D k).fst.fst
        set q0 : ℤ := ((sqrtCFConvState D k).fst.snd : ℤ)
        have hexp : (ak1 * p1 + p0) * p1 - (D : ℤ) * (ak1 * q1 + q0) * q1 =
            ak1 * (p1 ^ 2 - (D : ℤ) * q1 ^ 2) + (p1 * p0 - (D : ℤ) * q1 * q0) := by ring
        rw [hexp, hcur, hcross, pow_succ]
        linear_combination (-1 : ℤ) ^ k * hPP'_z

/-- J.-L. Lagrange's (1770) periodic `√D` continued-fraction, palindrome, and norm theorem for
every non-square `D : ℕ` (zero `Real`, zero `Complex`):
(1) state invariants `Q_k ∣ D - P_k²`, `1 ≤ Q_k ≤ 2 * ⌊√D⌋`, and `1 ≤ P_k ≤ ⌊√D⌋` (`k ≥ 1`);
(2) `1 ≤ ℓ ≤ 2 * D`, `(P_ℓ, Q_ℓ) = (⌊√D⌋, 1)`, `a_ℓ = 2 * ⌊√D⌋`, exact return `Q_k = 1 ↔ ℓ ∣ k`,
and pure periodicity `a_{k + ℓ} = a_k` for all `k ≥ 1`;
(3) strict central palindrome `a_i = a_{ℓ - i}` for all `1 ≤ i < ℓ`;
(4) exact convergent norm identity `p_k² - D q_k² = (-1)^{k + 1} Q_{k + 1}` for all `k`, giving
`p_{ℓ - 1}² - D q_{ℓ - 1}² = (-1)^ℓ` and `p_{2 ℓ - 1}² - D q_{2 ℓ - 1}² = 1`. -/
theorem lagrange_sqrtCF_periodic_palindrome_and_norm {D : ℕ} (hD : ¬ IsSquare D) :
    let ℓ := sqrtCFPeriod D
    1 ≤ ℓ ∧ ℓ ≤ 2 * D ∧
    (∀ k : ℕ,
      1 ≤ (sqrtCFState D k).snd ∧
      (sqrtCFState D k).snd ≤ 2 * Nat.sqrt D ∧
      (sqrtCFState D k).snd ∣ D - (sqrtCFState D k).fst ^ 2 ∧
      (1 ≤ k → 1 ≤ (sqrtCFState D k).fst ∧ (sqrtCFState D k).fst ≤ Nat.sqrt D)) ∧
    sqrtCFState D ℓ = (Nat.sqrt D, 1) ∧
    sqrtCFQuot D ℓ = 2 * Nat.sqrt D ∧
    (∀ k : ℕ, (sqrtCFState D k).snd = 1 ↔ ℓ ∣ k) ∧
    (∀ k : ℕ, 1 ≤ k → sqrtCFQuot D (k + ℓ) = sqrtCFQuot D k) ∧
    (∀ i : ℕ, 1 ≤ i → i < ℓ → sqrtCFQuot D i = sqrtCFQuot D (ℓ - i)) ∧
    (∀ k : ℕ,
      sqrtCFConvNum D k ^ 2 - (D : ℤ) * (sqrtCFConvDen D k : ℤ) ^ 2 =
        (-1 : ℤ) ^ (k + 1) * ((sqrtCFState D (k + 1)).snd : ℤ)) ∧
    sqrtCFConvNum D (ℓ - 1) ^ 2 - (D : ℤ) * (sqrtCFConvDen D (ℓ - 1) : ℤ) ^ 2 = (-1 : ℤ) ^ ℓ ∧
    sqrtCFConvNum D (2 * ℓ - 1) ^ 2 - (D : ℤ) * (sqrtCFConvDen D (2 * ℓ - 1) : ℤ) ^ 2 = 1 := by
  obtain ⟨_, hs_pos, _, _⟩ := nonsquare_bounds hD
  set s := Nat.sqrt D
  set ℓ := sqrtCFPeriod D
  obtain ⟨m_ret, hm1, hm_le, hm_snd⟩ := exists_return_le_two_mul hD
  obtain ⟨hℓ_ge1, hℓ_le2D, hℓ_snd1, hℓ_min⟩ :=
    sqrtCFPeriodLoop_spec D (2 * D) 0 ⟨m_ret, hm1, hm_le, by simpa only [zero_add] using hm_snd⟩
  have hℓ_eq_loop : sqrtCFPeriodLoop D (sqrtCFState D 0).fst (sqrtCFState D 0).snd 0 (2 * D) = ℓ :=
    rfl
  rw [hℓ_eq_loop] at hℓ_ge1 hℓ_le2D hℓ_snd1 hℓ_min
  simp only [zero_add] at hℓ_ge1 hℓ_le2D hℓ_min
  have hstate_bounds : ∀ k : ℕ,
      1 ≤ (sqrtCFState D k).snd ∧
      (sqrtCFState D k).snd ≤ 2 * s ∧
      (sqrtCFState D k).snd ∣ D - (sqrtCFState D k).fst ^ 2 ∧
      (1 ≤ k → 1 ≤ (sqrtCFState D k).fst ∧ (sqrtCFState D k).fst ≤ s) := by
    intro k
    cases k with
    | zero =>
        dsimp only [sqrtCFState]
        exact ⟨le_rfl, by omega, one_dvd _, fun h => by omega⟩
    | succ k' =>
        have hr := sqrtCFState_isReduced hD (k' + 1) (by omega)
        have hb := isReduced_bounds hD hr
        exact ⟨hb.right.left, hb.right.right.left, hr.left, fun _ => ⟨hb.left, hr.right.left⟩⟩
  have hstate_ℓ : sqrtCFState D ℓ = (s, 1) := by
    have hr := sqrtCFState_isReduced hD ℓ hℓ_ge1
    have hP_le : (sqrtCFState D ℓ).fst ≤ s := hr.right.left
    have hsum_gt : s < (sqrtCFState D ℓ).fst + (sqrtCFState D ℓ).snd := hr.right.right.right
    exact Prod.ext (by omega) hℓ_snd1
  have hquot_ℓ : sqrtCFQuot D ℓ = 2 * s := by
    dsimp only [sqrtCFQuot]
    rw [hstate_ℓ]
    dsimp only
    rw [Nat.div_one]
    omega
  have hstate_ℓ1 : sqrtCFState D (ℓ + 1) = sqrtCFState D 1 := by
    dsimp only [sqrtCFState]
    rw [hstate_ℓ]
    simp only [quadCFStep, Nat.div_one, mul_one, zero_add, tsub_zero]
    have hsub : s + s - s = s := by omega
    dsimp only [s] at hsub ⊢
    rw [hsub]
  have hstate_per : ∀ k : ℕ, 1 ≤ k → sqrtCFState D (k + ℓ) = sqrtCFState D k := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k' ih =>
        intro _
        cases k' with
        | zero =>
            simpa only [Nat.add_comm 1 ℓ] using hstate_ℓ1
        | succ k'' =>
            have heq := ih (by omega)
            have hi : k'' + 1 + 1 + ℓ = (k'' + 1 + ℓ) + 1 := by omega
            rw [hi, sqrtCFState, heq]
            rfl
  have hquot_per : ∀ k : ℕ, 1 ≤ k → sqrtCFQuot D (k + ℓ) = sqrtCFQuot D k := by
    intro k hk
    dsimp only [sqrtCFQuot]
    rw [hstate_per k hk]
  have hmul_per : ∀ q : ℕ, 1 ≤ q → sqrtCFState D (q * ℓ) = (s, 1) := by
    intro q
    induction q with
    | zero => intro h; omega
    | succ q' ih =>
        intro _
        cases q' with
        | zero => simpa only [zero_add, one_mul] using hstate_ℓ
        | succ q'' =>
            have h1 : (q'' + 1 + 1) * ℓ = (q'' + 1) * ℓ + ℓ := by ring
            have hpos : 1 ≤ (q'' + 1) * ℓ := Nat.mul_pos (by omega) hℓ_ge1
            rw [h1, hstate_per _ hpos, ih (by omega)]
  have hrem_per : ∀ (r q : ℕ), 1 ≤ r → sqrtCFState D (r + q * ℓ) = sqrtCFState D r := by
    intro r q hr
    induction q with
    | zero => simp only [zero_mul, add_zero]
    | succ q' ih =>
        have hi : r + (q' + 1) * ℓ = (r + q' * ℓ) + ℓ := by ring
        rw [hi, hstate_per _ (by omega), ih]
  have hret_iff : ∀ k : ℕ, (sqrtCFState D k).snd = 1 ↔ ℓ ∣ k := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨fun _ => dvd_zero ℓ, fun _ => rfl⟩
    · constructor
      · intro hsnd1
        by_contra hndvd
        have hrem_pos : 1 ≤ k % ℓ :=
          Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
        have hrem_lt : k % ℓ < ℓ := Nat.mod_lt k (by omega)
        have hdecomp : k = k % ℓ + (k / ℓ) * ℓ := by
          have hd := (Nat.div_add_mod k ℓ).symm
          linarith
        have hst_eq : sqrtCFState D k = sqrtCFState D (k % ℓ) := by
          conv_lhs => rw [hdecomp]
          exact hrem_per (k % ℓ) (k / ℓ) hrem_pos
        rw [hst_eq] at hsnd1
        exact hℓ_min (k % ℓ) hrem_pos hrem_lt hsnd1
      · rintro ⟨q, rfl⟩
        have hq1 : 1 ≤ q := by
          by_contra hq0
          have h0 : q = 0 := by omega
          subst h0
          exact hk0 (mul_zero ℓ)
        rw [mul_comm, hmul_per q hq1]
  have hdual_chain : ∀ j : ℕ, j < ℓ →
      ((sqrtCFState D (j + 1)).fst,
        (D - (sqrtCFState D (j + 1)).fst ^ 2) / (sqrtCFState D (j + 1)).snd) =
        sqrtCFState D (ℓ - j) := by
    intro j
    induction j with
    | zero =>
        intro _
        rw [zero_add, Nat.sub_zero, hstate_ℓ, (sqrtCFState_one hD).left]
        dsimp only
        obtain ⟨_, _, hs_sq_lt, _⟩ := nonsquare_bounds hD
        exact Prod.ext rfl (Nat.div_self (by omega))
    | succ j' ih =>
        intro hj_lt
        have ih' := ih (by omega)
        have hr_j1 := sqrtCFState_isReduced hD (j' + 1) (by omega)
        have hr_j2 := sqrtCFState_isReduced hD (j' + 2) (by omega)
        obtain ⟨hred_dual2, _⟩ := isReduced_dual hD hr_j2
        obtain ⟨_, _, hQQ_j1, _, hrev_j1⟩ := quadCFStep_reduced hD hr_j1
        have hQ_back : (D - (sqrtCFState D (j' + 2)).fst ^ 2) / (sqrtCFState D (j' + 2)).snd =
            (sqrtCFState D (j' + 1)).snd := by
          have hmul_eq : (sqrtCFState D (j' + 2)).snd *
              ((D - (sqrtCFState D (j' + 2)).fst ^ 2) / (sqrtCFState D (j' + 2)).snd) =
              (sqrtCFState D (j' + 2)).snd * (sqrtCFState D (j' + 1)).snd := by
            obtain ⟨_, _, _, _, hm2⟩ := isReduced_bounds hD hr_j2
            rw [hm2, mul_comm]
            exact hQQ_j1.symm
          obtain ⟨_, hQ2_pos, _, _, _⟩ := isReduced_bounds hD hr_j2
          exact Nat.eq_of_mul_eq_mul_left (by omega) hmul_eq
        have hstep_dual : ((quadCFStep D (sqrtCFState D (j' + 2)).fst
            ((D - (sqrtCFState D (j' + 2)).fst ^ 2) / (sqrtCFState D (j' + 2)).snd)).snd.fst,
            (quadCFStep D (sqrtCFState D (j' + 2)).fst
              ((D - (sqrtCFState D (j' + 2)).fst ^ 2) / (sqrtCFState D (j' + 2)).snd)).snd.snd) =
            sqrtCFState D (ℓ - j') := by
          rw [hQ_back]
          change ((quadCFStep D (quadCFStep D (sqrtCFState D (j' + 1)).fst
            (sqrtCFState D (j' + 1)).snd).snd.fst (sqrtCFState D (j' + 1)).snd).snd.fst,
            (quadCFStep D (quadCFStep D (sqrtCFState D (j' + 1)).fst
              (sqrtCFState D (j' + 1)).snd).snd.fst (sqrtCFState D (j' + 1)).snd).snd.snd) = _
          rw [hrev_j1]
          exact ih'
        have hr_rhs := sqrtCFState_isReduced hD (ℓ - (j' + 1)) (by omega)
        have hstep_rhs : ((quadCFStep D (sqrtCFState D (ℓ - (j' + 1))).fst
            (sqrtCFState D (ℓ - (j' + 1))).snd).snd.fst,
            (quadCFStep D (sqrtCFState D (ℓ - (j' + 1))).fst
              (sqrtCFState D (ℓ - (j' + 1))).snd).snd.snd) =
            sqrtCFState D (ℓ - j') := by
          have hi : (ℓ - (j' + 1)) + 1 = ℓ - j' := by omega
          conv_rhs => rw [← hi]
          rfl
        exact quadCFStep_inj_on_reduced hD hred_dual2 hr_rhs (hstep_dual.trans hstep_rhs.symm)
  have hpal : ∀ i : ℕ, 1 ≤ i → i < ℓ → sqrtCFQuot D i = sqrtCFQuot D (ℓ - i) := by
    intro i hi1 hi_lt
    have hdc := hdual_chain i hi_lt
    have hr_i := sqrtCFState_isReduced hD i hi1
    have hr_i1 := sqrtCFState_isReduced hD (i + 1) (by omega)
    obtain ⟨_, _, hQQ_i, _, hrev_i⟩ := quadCFStep_reduced hD hr_i
    have hQ_back : (D - (sqrtCFState D (i + 1)).fst ^ 2) / (sqrtCFState D (i + 1)).snd =
        (sqrtCFState D i).snd := by
      have hmul_eq : (sqrtCFState D (i + 1)).snd *
          ((D - (sqrtCFState D (i + 1)).fst ^ 2) / (sqrtCFState D (i + 1)).snd) =
          (sqrtCFState D (i + 1)).snd * (sqrtCFState D i).snd := by
        obtain ⟨_, _, _, _, hm1'⟩ := isReduced_bounds hD hr_i1
        rw [hm1', mul_comm]
        exact hQQ_i.symm
      obtain ⟨_, hQ1_pos, _, _, _⟩ := isReduced_bounds hD hr_i1
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul_eq
    rw [hQ_back] at hdc
    have hq_eq : sqrtCFQuot D (ℓ - i) =
        (quadCFStep D (sqrtCFState D (i + 1)).fst (sqrtCFState D i).snd).fst := by
      dsimp only [sqrtCFQuot, quadCFStep]
      rw [← hdc]
    rw [hq_eq]
    exact (congrArg Prod.fst hrev_i).symm
  have hnorm : ∀ k : ℕ,
      sqrtCFConvNum D k ^ 2 - (D : ℤ) * (sqrtCFConvDen D k : ℤ) ^ 2 =
        (-1 : ℤ) ^ (k + 1) * ((sqrtCFState D (k + 1)).snd : ℤ) :=
    fun k => (sqrtCFConv_quad_invariants hD k).right.left
  have hnorm_1 : sqrtCFConvNum D (ℓ - 1) ^ 2 - (D : ℤ) * (sqrtCFConvDen D (ℓ - 1) : ℤ) ^ 2 =
      (-1 : ℤ) ^ ℓ := by
    rw [hnorm (ℓ - 1), show ℓ - 1 + 1 = ℓ by omega, hℓ_snd1, Nat.cast_one, mul_one]
  have hnorm_2 : sqrtCFConvNum D (2 * ℓ - 1) ^ 2 -
      (D : ℤ) * (sqrtCFConvDen D (2 * ℓ - 1) : ℤ) ^ 2 = 1 := by
    have h2_snd : (sqrtCFState D (2 * ℓ)).snd = 1 := (hret_iff (2 * ℓ)).mpr ⟨2, by ring⟩
    have heven : Even (2 * ℓ) := ⟨ℓ, by ring⟩
    rw [hnorm (2 * ℓ - 1), show 2 * ℓ - 1 + 1 = 2 * ℓ by omega, h2_snd, Nat.cast_one, mul_one,
      heven.neg_one_pow]
  exact ⟨hℓ_ge1, hℓ_le2D, hstate_bounds, hstate_ℓ, hquot_ℓ, hret_iff, hquot_per, hpal, hnorm,
    hnorm_1, hnorm_2⟩

private def sqrtCFTailList (D : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, j => sqrtCFQuot D j :: sqrtCFTailList D n (j + 1)

private theorem sqrtCFTailList_props {D : ℕ} (hD : ¬ IsSquare D) :
    ∀ (n j : ℕ), 1 ≤ j →
      (sqrtCFTailList D n j).length = n ∧
      (∀ a ∈ sqrtCFTailList D n j, 1 ≤ a) ∧
      (∀ h : sqrtCFTailList D (n + 1) j ≠ [],
        (sqrtCFTailList D (n + 1) j).getLast h = sqrtCFQuot D (j + n)) ∧
      ∀ k : ℕ, k ≤ n →
        (sqrtCFTailList D n j).drop k = sqrtCFTailList D (n - k) (j + k) := by
  intro n
  induction n with
  | zero =>
      intro j _
      refine ⟨rfl, fun _ hx => False.elim (List.not_mem_nil hx), fun _ => rfl, ?_⟩
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rfl
  | succ n' ih =>
      intro j hj1
      obtain ⟨hlen, hpos, hlast, hdrop⟩ := ih (j + 1) (by omega)
      have ha_ge1 : 1 ≤ sqrtCFQuot D j :=
        (quadCFStep_reduced hD (sqrtCFState_isReduced hD j hj1)).left
      refine ⟨by simp only [sqrtCFTailList, List.length_cons, hlen], ?_, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact ha_ge1
        · exact hpos a ha'
      · intro _
        have hne' : sqrtCFTailList D (n' + 1) (j + 1) ≠ [] := List.cons_ne_nil _ _
        change (sqrtCFQuot D j :: sqrtCFTailList D (n' + 1) (j + 1)).getLast _ = _
        rw [List.getLast_cons hne', hlast hne']
        have hi : j + 1 + n' = j + (n' + 1) := by omega
        rw [hi]
      · intro k hk
        cases k with
        | zero =>
            simp only [List.drop_zero, Nat.sub_zero, add_zero]
        | succ k' =>
            change (sqrtCFTailList D n' (j + 1)).drop k' = _
            rw [hdrop k' (by omega)]
            have hi1 : n' + 1 - (k' + 1) = n' - k' := by omega
            have hi2 : j + (k' + 1) = j + 1 + k' := by omega
            rw [hi1, hi2]

private theorem cfConvState_sqrtCFTailList {D : ℕ} (hD : ¬ IsSquare D) (N : ℕ) :
    ∀ k : ℕ, k ≤ N →
      cfConvState (Nat.sqrt D : ℤ) (sqrtCFTailList D N 1) k = sqrtCFConvState D k := by
  intro k
  induction k with
  | zero =>
      intro _
      rfl
  | succ k' ih =>
      intro hk1
      have ih' := ih (by omega)
      obtain ⟨_, _, _, hdrop⟩ := sqrtCFTailList_props hD N 1 le_rfl
      have hd := hdrop k' (by omega)
      have hne_rem : N - k' = (N - k' - 1) + 1 := by omega
      have hj_idx : 1 + k' = k' + 1 := by omega
      rw [hne_rem, hj_idx] at hd
      simp only [cfConvState, hd, sqrtCFTailList, ih', sqrtCFConvState]

private theorem sqrtCFConv_pos_and_mono {D : ℕ} (hD : ¬ IsSquare D) :
    ∀ k : ℕ,
      1 ≤ sqrtCFConvNum D k ∧
      1 ≤ sqrtCFConvDen D k ∧
      0 ≤ (sqrtCFConvState D k).fst.fst ∧
      sqrtCFConvNum D k ≤ sqrtCFConvNum D (k + 1) ∧
      sqrtCFConvDen D k ≤ sqrtCFConvDen D (k + 1) := by
  obtain ⟨_, hs_pos, _, _⟩ := nonsquare_bounds hD
  intro k
  induction k with
  | zero =>
      have ha1 : 1 ≤ sqrtCFQuot D 1 :=
        (quadCFStep_reduced hD (sqrtCFState_isReduced hD 1 le_rfl)).left
      have ha1_z : (1 : ℤ) ≤ (sqrtCFQuot D 1 : ℤ) := by exact_mod_cast ha1
      have hs_z : (1 : ℤ) ≤ (Nat.sqrt D : ℤ) := by exact_mod_cast hs_pos
      dsimp only [sqrtCFConvNum, sqrtCFConvDen, sqrtCFConvState]
      refine ⟨hs_z, le_rfl, zero_le_one, by nlinarith,
        by simp only [mul_one, add_zero]; exact ha1⟩
  | succ k' ih =>
      obtain ⟨hp_pos, hq_pos, hp_prev_nn, hp_le, hq_le⟩ := ih
      have ha2 : 1 ≤ sqrtCFQuot D (k' + 2) :=
        (quadCFStep_reduced hD (sqrtCFState_isReduced hD (k' + 2) (by omega))).left
      have ha2_z : (1 : ℤ) ≤ (sqrtCFQuot D (k' + 2 : ℕ) : ℤ) := by exact_mod_cast ha2
      have hp1_pos : 1 ≤ sqrtCFConvNum D (k' + 1) := hp_pos.trans hp_le
      have hq1_pos : 1 ≤ sqrtCFConvDen D (k' + 1) := hq_pos.trans hq_le
      have hfst_nn : 0 ≤ (sqrtCFConvState D (k' + 1)).fst.fst := by
        change 0 ≤ sqrtCFConvNum D k'
        linarith
      refine ⟨hp1_pos, hq1_pos, hfst_nn, ?_, ?_⟩
      · change sqrtCFConvNum D (k' + 1) ≤
          (sqrtCFQuot D (k' + 2) : ℤ) * sqrtCFConvNum D (k' + 1) + sqrtCFConvNum D k'
        nlinarith
      · change sqrtCFConvDen D (k' + 1) ≤
          sqrtCFQuot D (k' + 2) * sqrtCFConvDen D (k' + 1) + sqrtCFConvDen D k'
        have hm : 1 * sqrtCFConvDen D (k' + 1) ≤
            sqrtCFQuot D (k' + 2) * sqrtCFConvDen D (k' + 1) :=
          Nat.mul_le_mul_right _ ha2
        omega

private theorem sqrtCFConv_mono_le {D : ℕ} (hD : ¬ IsSquare D) {i j : ℕ} (hij : i ≤ j) :
    sqrtCFConvNum D i ≤ sqrtCFConvNum D j ∧ sqrtCFConvDen D i ≤ sqrtCFConvDen D j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp only [add_zero, le_rfl, and_self]
  | succ d' ih =>
      obtain ⟨hp, hq⟩ := ih (by omega)
      obtain ⟨_, _, _, hp_step, hq_step⟩ := sqrtCFConv_pos_and_mono hD (i + d')
      have hi : i + (d' + 1) = (i + d') + 1 := by omega
      rw [hi]
      exact ⟨hp.trans hp_step, hq.trans hq_step⟩

private theorem pell_unit_is_sqrtCF_convergent {D : ℕ} (hD : ¬ IsSquare D)
    {x y : ℕ} {ε : ℤ} (hy : 1 ≤ y) (hε : ε = 1 ∨ ε = -1)
    (hsol : (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = ε) :
    ∃ k : ℕ,
      sqrtCFConvNum D k = (x : ℤ) ∧
      sqrtCFConvDen D k = y ∧
      sqrtCFPeriod D ∣ k + 1 ∧
      (-1 : ℤ) ^ (k + 1) = ε := by
  obtain ⟨hD_ge2, hs_pos, _, _⟩ := nonsquare_bounds hD
  obtain ⟨hℓ_ge1, _, _, _, _, hret_iff, _, _, hnorm, _, _⟩ :=
    lagrange_sqrtCF_periodic_palindrome_and_norm hD
  set s := Nat.sqrt D
  set ℓ := sqrtCFPeriod D
  have hx_ge_y : y ≤ x := by
    have hD_z : (2 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD_ge2
    have hy_z : (1 : ℤ) ≤ (y : ℤ) := by exact_mod_cast hy
    have hε_ge : (-1 : ℤ) ≤ ε := by rcases hε with rfl | rfl <;> omega
    have hx2_ge : (y : ℤ) ^ 2 ≤ (x : ℤ) ^ 2 := by nlinarith
    have hx2_n : y ^ 2 ≤ x ^ 2 := by exact_mod_cast hx2_ge
    nlinarith
  have hcop_xy : Int.gcd (x : ℤ) y = 1 := by
    have habs : ((x : ℤ) * (x : ℤ) - (D : ℤ) * (y : ℤ) * (y : ℤ)).natAbs = 1 := by
      have hid : (x : ℤ) * (x : ℤ) - (D : ℤ) * (y : ℤ) * (y : ℤ) = ε := by
        linear_combination hsol
      rw [hid]
      rcases hε with rfl | rfl <;> rfl
    exact gcd_eq_one_of_bezout_unit habs
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = 2 * s * y + 2 := ⟨2 * s * y + 2, rfl⟩
  obtain ⟨N, hN_def⟩ : ∃ N : ℕ, N = 2 * m * ℓ := ⟨2 * m * ℓ, rfl⟩
  have hN_pos : 1 ≤ N := by
    rw [hN_def]
    exact Nat.mul_pos (by omega) hℓ_ge1
  have hN_ge : 4 * s * y + 4 ≤ N := by
    have h1 : 2 * m = 4 * s * y + 4 := by rw [hm_def]; ring
    have h2 : 2 * m * 1 ≤ 2 * m * ℓ := Nat.mul_le_mul_left (2 * m) hℓ_ge1
    omega
  obtain ⟨as, has_def⟩ : ∃ as : List ℕ, as = sqrtCFTailList D N 1 := ⟨sqrtCFTailList D N 1, rfl⟩
  obtain ⟨_, _, hlast_as, _⟩ := sqrtCFTailList_props hD (N - 1) 1 le_rfl
  have hN_eq : (N - 1) + 1 = N := by omega
  obtain ⟨hlen_N, hpos_N, _, _⟩ := sqrtCFTailList_props hD N 1 le_rfl
  rw [← has_def] at hlen_N hpos_N
  have hstate_N : sqrtCFState D N = (s, 1) := by
    have hsnd1 : (sqrtCFState D N).snd = 1 :=
      (hret_iff N).mpr ⟨2 * m, by rw [hN_def]; ring⟩
    have hrN := sqrtCFState_isReduced hD N hN_pos
    have hle := hrN.right.left
    have hgt := hrN.right.right.right
    exact Prod.ext (by omega) hsnd1
  have hquot_N : sqrtCFQuot D N = 2 * s := by
    dsimp only [sqrtCFQuot]
    rw [hstate_N]
    dsimp only
    rw [Nat.div_one]
    omega
  have hcan_as : IsCanonicalCFTail as := by
    refine ⟨hpos_N, fun hne => ?_⟩
    have hne' : sqrtCFTailList D ((N - 1) + 1) 1 ≠ [] := by
      simpa only [hN_eq, ← has_def] using hne
    have hl := hlast_as hne'
    simp only [hN_eq, ← has_def] at hl
    have hi : 1 + (N - 1) = N := by omega
    rw [hl, hi, hquot_N]
    omega
  obtain ⟨r, hr_def⟩ : ∃ r : ℚ, r = evalCF (s : ℤ) as := ⟨evalCF (s : ℤ) as, rfl⟩
  have hcf_r : ratCF r = ((s : ℤ), as) :=
    ((existsUnique_canonical_ratCF r).right.right.unique ⟨hcan_as, hr_def.symm⟩
      ⟨(existsUnique_canonical_ratCF r).left,
       (existsUnique_canonical_ratCF r).right.left⟩).symm
  obtain ⟨hnumL, hdenL, hmain_r, _, _⟩ := cfConv_det_coprime_sandwich_and_fib r
  have hconv_eq : ∀ k : ℕ, k ≤ N →
      cfConvNum (s : ℤ) as k = sqrtCFConvNum D k ∧
      cfConvDen (s : ℤ) as k = sqrtCFConvDen D k := by
    intro k hk
    have hst := cfConvState_sqrtCFTailList hD N k hk
    rw [← has_def] at hst
    exact ⟨congrArg (fun p => p.snd.fst) hst, congrArg (fun p => p.snd.snd) hst⟩
  set pN : ℤ := sqrtCFConvNum D N
  set qN : ℕ := sqrtCFConvDen D N
  have hL_r : (ratCF r).snd.length = N := by rw [hcf_r]; exact hlen_N
  have hqN_ge : 4 * s * y + 4 ≤ qN := by
    have hfib := (hmain_r N (by rw [hL_r])).right.left
    simp only [hcf_r] at hfib
    rw [(hconv_eq N le_rfl).right] at hfib
    have hge_N := fib_succ_ge_self N
    omega
  have hr_eq : r = (pN : ℚ) / (qN : ℚ) := by
    have hn : r.num = pN := by
      rw [← hnumL, hL_r]
      simp only [hcf_r]
      exact (hconv_eq N le_rfl).left
    have hd : r.den = qN := by
      rw [← hdenL, hL_r]
      simp only [hcf_r]
      exact (hconv_eq N le_rfl).right
    rw [← hn, ← hd, Rat.num_div_den]
  have hpN_pos : 1 ≤ pN := (sqrtCFConv_pos_and_mono hD N).left
  have hQ_N1 : (sqrtCFState D (N + 1)).snd = D - s ^ 2 := by
    dsimp only [sqrtCFState]
    rw [hstate_N]
    simp only [quadCFStep, Nat.div_one, mul_one]
    have hsub : 2 * s - s = s := by omega
    have hadd : s + s = 2 * s := by omega
    dsimp only [s] at hadd hsub ⊢
    rw [hadd, hsub]
  have hpN_norm : pN ^ 2 - (D : ℤ) * (qN : ℤ) ^ 2 = -((D - s ^ 2 : ℕ) : ℤ) := by
    have hn := hnorm N
    have hodd : Odd (N + 1) := ⟨m * ℓ, by rw [hN_def]; ring⟩
    rw [hn, hQ_N1, hodd.neg_one_pow, neg_one_mul]
  have hQ1_le : ((D - s ^ 2 : ℕ) : ℤ) ≤ 2 * (s : ℤ) := by
    exact_mod_cast (show D - s ^ 2 ≤ 2 * s by omega)
  have hQ1_nn : (0 : ℤ) ≤ ((D - s ^ 2 : ℕ) : ℤ) := Nat.cast_nonneg _
  have h4q_lt_3p : 4 * (qN : ℤ) < 3 * pN := by
    have h9 : 9 * pN ^ 2 > (4 * (qN : ℤ)) ^ 2 := by
      have hDz : (2 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD_ge2
      have hqNz : (4 * (s : ℤ) + 4) ≤ (qN : ℤ) := by
        have h1 : 4 * s + 4 ≤ 4 * s * y + 4 := by nlinarith only [hy, hs_pos]
        exact_mod_cast (h1.trans hqN_ge)
      have hsz : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs_pos
      nlinarith only [hpN_norm, hDz, hqNz, hsz, hQ1_le]
    nlinarith only [h9, hpN_pos]
  have hclose_z : 2 * (y : ℤ) * |pN * (y : ℤ) - (x : ℤ) * (qN : ℤ)| < (qN : ℤ) := by
    set sum_term : ℤ := pN * (y : ℤ) + (x : ℤ) * (qN : ℤ)
    have hy_z : (1 : ℤ) ≤ (y : ℤ) := by exact_mod_cast hy
    have hx_z : (y : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx_ge_y
    have hqN_z : 4 * (s : ℤ) * (y : ℤ) + 4 ≤ (qN : ℤ) := by exact_mod_cast hqN_ge
    have hs_z : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs_pos
    have hsum_def : sum_term = pN * (y : ℤ) + (x : ℤ) * (qN : ℤ) := rfl
    have hsum_pos : 0 < sum_term := by nlinarith only [hsum_def, hpN_pos, hy_z, hx_z, hqN_z, hs_z]
    have hqN_pos_z : 0 < (qN : ℤ) := by nlinarith only [hy_z, hs_z, hqN_z]
    have h3_rhs : 7 * (y : ℤ) * (qN : ℤ) ^ 2 < 3 * (qN : ℤ) * sum_term := by
      have hlin_deg2 : 7 * (y : ℤ) * (qN : ℤ) < 3 * sum_term := by
        nlinarith only [hsum_def, h4q_lt_3p, hy_z, hx_z, hqN_pos_z]
      nlinarith only [hlin_deg2, hqN_pos_z]
    have hdiff_sq : (pN * (y : ℤ) - (x : ℤ) * (qN : ℤ)) * sum_term =
        -((D - s ^ 2 : ℕ) : ℤ) * (y : ℤ) ^ 2 - ε * (qN : ℤ) ^ 2 := by
      dsimp only [sum_term]
      linear_combination (y : ℤ) ^ 2 * hpN_norm - (qN : ℤ) ^ 2 * hsol
    have habs_prod : |pN * (y : ℤ) - (x : ℤ) * (qN : ℤ)| * sum_term ≤
        (qN : ℤ) ^ 2 + 2 * (s : ℤ) * (y : ℤ) ^ 2 := by
      have habs_eq : |pN * (y : ℤ) - (x : ℤ) * (qN : ℤ)| * sum_term =
          |-((D - s ^ 2 : ℕ) : ℤ) * (y : ℤ) ^ 2 - ε * (qN : ℤ) ^ 2| := by
        rw [← abs_of_pos hsum_pos, ← abs_mul, hdiff_sq]
      rw [habs_eq]
      rcases hε with rfl | rfl
      · rw [abs_le]
        exact ⟨by nlinarith only [hQ1_le, hQ1_nn, hy_z, hs_z],
          by nlinarith only [hQ1_le, hQ1_nn, hy_z, hs_z]⟩
      · rw [abs_le]
        exact ⟨by nlinarith only [hQ1_le, hQ1_nn, hy_z, hs_z],
          by nlinarith only [hQ1_le, hQ1_nn, hy_z, hs_z]⟩
    have h6_lhs : 6 * (y : ℤ) * (|pN * (y : ℤ) - (x : ℤ) * (qN : ℤ)| * sum_term) <
        7 * (y : ℤ) * (qN : ℤ) ^ 2 := by
      have hsq_gt : 12 * (s : ℤ) * (y : ℤ) ^ 2 < (qN : ℤ) ^ 2 := by
        set sy : ℤ := (s : ℤ) * (y : ℤ)
        have hsy_def : sy = (s : ℤ) * (y : ℤ) := rfl
        have hsy_pos : 1 ≤ sy := by nlinarith only [hsy_def, hs_z, hy_z]
        have hy_le_sy : (y : ℤ) ≤ sy := by nlinarith only [hsy_def, hs_z, hy_z]
        have h12_le : 12 * sy * (y : ℤ) ≤ 12 * sy ^ 2 := by
          nlinarith only [hsy_pos, hy_le_sy]
        have h12_eq : 12 * (s : ℤ) * (y : ℤ) ^ 2 = 12 * sy * (y : ℤ) := by
          rw [hsy_def]; ring
        have hqN_sy : 4 * sy + 4 ≤ (qN : ℤ) := by
          have hid : 4 * sy + 4 = 4 * (s : ℤ) * (y : ℤ) + 4 := by rw [hsy_def]; ring
          linarith only [hid, hqN_z]
        have h12_lt : 12 * sy ^ 2 < (qN : ℤ) ^ 2 := by
          nlinarith only [hqN_sy, hsy_pos]
        linarith only [h12_eq, h12_le, h12_lt]
      have hprod_lt : 6 * (|pN * (y : ℤ) - (x : ℤ) * (qN : ℤ)| * sum_term) <
          7 * (qN : ℤ) ^ 2 := by
        linarith only [habs_prod, hsq_gt]
      nlinarith only [hprod_lt, hy_z]
    nlinarith only [h6_lhs, h3_rhs, hsum_pos]
  have hlt_leg : |r - (x : ℚ) / (y : ℚ)| < (2 * (y : ℚ) ^ 2)⁻¹ := by
    have hy_pos : (0 : ℚ) < (y : ℚ) := by exact_mod_cast hy
    have hqN_pos : (0 : ℚ) < (qN : ℚ) := by
      have : 1 ≤ qN := by omega
      exact_mod_cast this
    have hdiff_q : r - (x : ℚ) / (y : ℚ) =
        ((pN * (y : ℤ) - (x : ℤ) * (qN : ℤ) : ℤ) : ℚ) / ((qN : ℚ) * (y : ℚ)) := by
      rw [hr_eq]
      push_cast
      field_simp [ne_of_gt hy_pos, ne_of_gt hqN_pos]
    rw [hdiff_q, abs_div, abs_of_pos (mul_pos hqN_pos hy_pos), ← Int.cast_abs, ← one_div]
    rw [div_lt_div_iff₀ (mul_pos hqN_pos hy_pos) (by positivity)]
    set abs_err : ℤ := |pN * (y : ℤ) - (x : ℤ) * (qN : ℤ)|
    have hclose_q : 2 * (y : ℚ) * (abs_err : ℚ) < (qN : ℚ) := by
      have hz : ((2 * (y : ℤ) * abs_err : ℤ) : ℚ) < ((qN : ℤ) : ℚ) := by exact_mod_cast hclose_z
      simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hz
    nlinarith only [hclose_q, hy_pos]
  obtain ⟨k, hk_le, hpk, hqk⟩ :=
    legendre_convergent_of_lt_inv_two_sq_and_sharp.left r (x : ℤ) y hy hcop_xy hlt_leg
  have hk_N : k ≤ N := by rwa [hL_r] at hk_le
  simp only [hcf_r] at hpk hqk
  rw [(hconv_eq k hk_N).left] at hpk
  rw [(hconv_eq k hk_N).right] at hqk
  have hnorm_k : (-1 : ℤ) ^ (k + 1) * ((sqrtCFState D (k + 1)).snd : ℤ) = ε := by
    have hn := hnorm k
    rw [hpk, hqk] at hn
    exact hn.symm.trans hsol
  have hQ_eq1 : (sqrtCFState D (k + 1)).snd = 1 := by
    have habs := congrArg Int.natAbs hnorm_k
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
      Int.natAbs_natCast] at habs
    rcases hε with rfl | rfl <;> exact habs
  have hdvd_k1 : ℓ ∣ k + 1 := (hret_iff (k + 1)).mp hQ_eq1
  rw [hQ_eq1, Nat.cast_one, mul_one] at hnorm_k
  exact ⟨k, hpk, hqk, hdvd_k1, hnorm_k⟩

/-- Constructive fundamental positive Pell theorem: with `k₀ = ℓ - 1` when `Even ℓ` and
`k₀ = 2 * ℓ - 1` when `Odd ℓ`, `(p_{k₀}, q_{k₀})` is the unique least positive solution of
`x² - D y² = 1`. -/
theorem lagrange_sqrtCF_fundamental_pell {D : ℕ} (hD : ¬ IsSquare D) :
    let ℓ := sqrtCFPeriod D
    let k₀ := if Even ℓ then ℓ - 1 else 2 * ℓ - 1
    let x₁ := (sqrtCFConvNum D k₀).natAbs
    let y₁ := sqrtCFConvDen D k₀
    1 ≤ x₁ ∧ 1 ≤ y₁ ∧
    (x₁ : ℤ) ^ 2 - (D : ℤ) * (y₁ : ℤ) ^ 2 = 1 ∧
    ∀ x y : ℕ, 1 ≤ y → (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = 1 →
      x₁ ≤ x ∧ y₁ ≤ y := by
  obtain ⟨hℓ_ge1, _, _, _, _, _, _, _, _, hnorm_1, hnorm_2⟩ :=
    lagrange_sqrtCF_periodic_palindrome_and_norm hD
  dsimp only
  set ℓ := sqrtCFPeriod D
  set k₀ := if Even ℓ then ℓ - 1 else 2 * ℓ - 1
  obtain ⟨hp_pos, hq_pos, _, _, _⟩ := sqrtCFConv_pos_and_mono hD k₀
  have hx1_cast : ((sqrtCFConvNum D k₀).natAbs : ℤ) = sqrtCFConvNum D k₀ :=
    Int.natAbs_of_nonneg (by linarith)
  have hx1_ge1 : 1 ≤ (sqrtCFConvNum D k₀).natAbs := by omega
  have hsol_k0 : ((sqrtCFConvNum D k₀).natAbs : ℤ) ^ 2 -
      (D : ℤ) * (sqrtCFConvDen D k₀ : ℤ) ^ 2 = 1 := by
    rw [hx1_cast]
    dsimp only [k₀]
    split_ifs with hev
    · rw [hnorm_1, hev.neg_one_pow]
    · exact hnorm_2
  refine ⟨hx1_ge1, hq_pos, hsol_k0, ?_⟩
  intro x y hy hsol
  obtain ⟨k, hpk, hqk, ⟨q, hq_mul⟩, hpow1⟩ :=
    pell_unit_is_sqrtCF_convergent hD hy (Or.inl rfl) hsol
  change k + 1 = ℓ * q at hq_mul
  have hq_ge1 : 1 ≤ q := by
    by_contra hq0
    have h0 : q = 0 := by omega
    rw [h0, mul_zero] at hq_mul
    omega
  have hk0_le_k : k₀ ≤ k := by
    dsimp only [k₀]
    split_ifs with hev
    · have h1 : ℓ * 1 ≤ ℓ * q := Nat.mul_le_mul_left ℓ hq_ge1
      rw [mul_one] at h1
      omega
    · have hodd_ℓ : Odd ℓ := Nat.not_even_iff_odd.mp hev
      have hev_k1 : Even (k + 1) := by
        by_contra hne_ev
        have ho : Odd (k + 1) := Nat.not_even_iff_odd.mp hne_ev
        rw [ho.neg_one_pow] at hpow1
        omega
      have hev_q : Even q := by
        by_contra hno_q
        have ho_q : Odd q := Nat.not_even_iff_odd.mp hno_q
        have ho_prod : Odd (ℓ * q) := hodd_ℓ.mul ho_q
        rw [← hq_mul] at ho_prod
        exact (Nat.not_even_iff_odd.mpr ho_prod) hev_k1
      obtain ⟨r, rfl⟩ := hev_q
      have hr_ge1 : 1 ≤ r := by omega
      have h2 : ℓ * 2 ≤ ℓ * (r + r) := Nat.mul_le_mul_left ℓ (by omega)
      have h2' : 2 * ℓ = ℓ * 2 := by ring
      omega
  obtain ⟨hp_le, hq_le⟩ := sqrtCFConv_mono_le hD hk0_le_k
  rw [← hx1_cast, hpk] at hp_le
  rw [hqk] at hq_le
  exact ⟨by exact_mod_cast hp_le, hq_le⟩

/-- Complete negative Pell theorem (`iff`): for every non-square `D : ℕ`, `x² - D y² = -1` is
solvable in `ℕ` (equivalently `ℤ`) iff `Odd (sqrtCFPeriod D)`, and when `Odd (sqrtCFPeriod D)`,
`((sqrtCFConvNum D (ℓ - 1)).natAbs, sqrtCFConvDen D (ℓ - 1))` is the unique least positive
solution. -/
theorem negative_pell_solvable_iff_odd_period {D : ℕ} (hD : ¬ IsSquare D) :
    ((∃ x y : ℕ, (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = -1) ↔ Odd (sqrtCFPeriod D)) ∧
    (Odd (sqrtCFPeriod D) →
      let x₀ := (sqrtCFConvNum D (sqrtCFPeriod D - 1)).natAbs
      let y₀ := sqrtCFConvDen D (sqrtCFPeriod D - 1)
      1 ≤ x₀ ∧ 1 ≤ y₀ ∧
      (x₀ : ℤ) ^ 2 - (D : ℤ) * (y₀ : ℤ) ^ 2 = -1 ∧
      ∀ x y : ℕ, (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = -1 → x₀ ≤ x ∧ y₀ ≤ y) := by
  obtain ⟨hℓ_ge1, _, _, _, _, _, _, _, _, hnorm_1, _⟩ :=
    lagrange_sqrtCF_periodic_palindrome_and_norm hD
  set ℓ := sqrtCFPeriod D
  have hodd_part : Odd ℓ →
      let x₀ := (sqrtCFConvNum D (ℓ - 1)).natAbs
      let y₀ := sqrtCFConvDen D (ℓ - 1)
      1 ≤ x₀ ∧ 1 ≤ y₀ ∧
      (x₀ : ℤ) ^ 2 - (D : ℤ) * (y₀ : ℤ) ^ 2 = -1 ∧
      ∀ x y : ℕ, (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = -1 → x₀ ≤ x ∧ y₀ ≤ y := by
    intro hodd
    dsimp only
    obtain ⟨hp_pos, hq_pos, _, _, _⟩ := sqrtCFConv_pos_and_mono hD (ℓ - 1)
    have hx0_cast : ((sqrtCFConvNum D (ℓ - 1)).natAbs : ℤ) = sqrtCFConvNum D (ℓ - 1) :=
      Int.natAbs_of_nonneg (by linarith)
    have hx0_ge1 : 1 ≤ (sqrtCFConvNum D (ℓ - 1)).natAbs := by omega
    have hsol0 : ((sqrtCFConvNum D (ℓ - 1)).natAbs : ℤ) ^ 2 -
        (D : ℤ) * (sqrtCFConvDen D (ℓ - 1) : ℤ) ^ 2 = -1 := by
      rw [hx0_cast, hnorm_1, hodd.neg_one_pow]
    refine ⟨hx0_ge1, hq_pos, hsol0, ?_⟩
    intro x y hsol
    have hy_ge1 : 1 ≤ y := by
      by_contra hy0
      have h0 : y = 0 := by omega
      subst h0
      push_cast at hsol
      have hx2_nn : (0 : ℤ) ≤ (x : ℤ) ^ 2 := sq_nonneg _
      linarith
    obtain ⟨k, hpk, hqk, ⟨q, hq_mul⟩, _⟩ :=
      pell_unit_is_sqrtCF_convergent hD hy_ge1 (Or.inr rfl) hsol
    change k + 1 = ℓ * q at hq_mul
    have hq_ge1 : 1 ≤ q := by
      by_contra hq0
      have h0 : q = 0 := by omega
      rw [h0, mul_zero] at hq_mul
      omega
    have hk_ge : ℓ - 1 ≤ k := by
      have hm : ℓ * 1 ≤ ℓ * q := Nat.mul_le_mul_left ℓ hq_ge1
      rw [mul_one] at hm
      omega
    obtain ⟨hp_le, hq_le⟩ := sqrtCFConv_mono_le hD hk_ge
    rw [← hx0_cast, hpk] at hp_le
    rw [hqk] at hq_le
    exact ⟨by exact_mod_cast hp_le, hq_le⟩
  refine ⟨⟨?_, fun hodd => ?_⟩, hodd_part⟩
  · rintro ⟨x, y, hsol⟩
    have hy_ge1 : 1 ≤ y := by
      by_contra hy0
      have h0 : y = 0 := by omega
      subst h0
      push_cast at hsol
      have hx2_nn : (0 : ℤ) ≤ (x : ℤ) ^ 2 := sq_nonneg _
      linarith
    obtain ⟨k, _, _, ⟨q, hq_mul⟩, hpow⟩ :=
      pell_unit_is_sqrtCF_convergent hD hy_ge1 (Or.inr rfl) hsol
    have hodd_k1 : Odd (k + 1) := by
      by_contra hno
      have hev : Even (k + 1) := Nat.not_odd_iff_even.mp hno
      rw [hev.neg_one_pow] at hpow
      omega
    rw [hq_mul] at hodd_k1
    by_contra hno_ℓ
    have hev_ℓ : Even ℓ := Nat.not_odd_iff_even.mp hno_ℓ
    exact (Nat.not_even_iff_odd.mpr hodd_k1) (hev_ℓ.mul_right q)
  · obtain ⟨_, _, hsol0, _⟩ := hodd_part hodd
    exact ⟨(sqrtCFConvNum D (ℓ - 1)).natAbs, sqrtCFConvDen D (ℓ - 1), hsol0⟩

private theorem isSquare_of_mul_eq_sq_of_coprime {a b u : ℕ}
    (hcop : Nat.Coprime a b) (hmul : a * b = u ^ 2) :
    ∃ v w : ℕ, a = v ^ 2 ∧ b = w ^ 2 := by
  have hsq_left : ∀ {x y : ℕ}, Nat.Coprime x y → x * y = u ^ 2 → x = (Nat.gcd x u) ^ 2 := by
    intro x y hc hxy
    set g := Nat.gcd x u
    have hg2 : g * g = x * Nat.gcd x (Nat.gcd u y) := by
      calc g * g = Nat.gcd (x * g) (u * g) := (Nat.gcd_mul_right x g u).symm
        _ = Nat.gcd (Nat.gcd (x * x) (x * u)) (Nat.gcd (u * x) (u * u)) := by
              rw [Nat.gcd_mul_left, Nat.gcd_mul_left]
        _ = Nat.gcd (Nat.gcd (x * x) (x * u)) (Nat.gcd (x * u) (x * y)) := by
              rw [mul_comm u x, show u * u = x * y by rw [← sq, hxy]]
        _ = Nat.gcd (x * x) (Nat.gcd (x * u) (x * y)) := by
              rw [Nat.gcd_assoc, ← Nat.gcd_assoc (x * u), Nat.gcd_self]
        _ = x * Nat.gcd x (Nat.gcd u y) := by
              rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
    have h1 : Nat.gcd x (Nat.gcd u y) = 1 := by
      apply Nat.eq_one_of_dvd_one
      rw [← hc]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right u y))
    rw [h1, mul_one] at hg2
    rw [sq, hg2]
  exact ⟨Nat.gcd a u, Nat.gcd b u, hsq_left hcop hmul,
    hsq_left hcop.symm (by rw [mul_comm, hmul])⟩

private theorem factor_five_pow :
    ∀ m : ℕ, 1 ≤ m → ∃ e m' : ℕ, m = 5 ^ e * m' ∧ Nat.Coprime 5 m' := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm1
    by_cases hdvd : 5 ∣ m
    · obtain ⟨k, rfl⟩ := hdvd
      have hk1 : 1 ≤ k := by omega
      have hk_lt : k < 5 * k := by omega
      obtain ⟨e, m', hkm, hcop⟩ := ih k hk_lt hk1
      exact ⟨e + 1, m', by rw [hkm, pow_succ']; ring, hcop⟩
    · have hp5 : Nat.Prime 5 := by decide
      exact ⟨0, m, by simp only [pow_zero, one_mul], hp5.coprime_iff_not_dvd.mpr hdvd⟩

private theorem hensel_five_pow_sq_add_one :
    ∀ e : ℕ, ∃ x : ℤ, (5 : ℤ) ∣ x - 2 ∧ ((5 : ℤ) ^ e) ∣ x ^ 2 + 1
  | 0 => ⟨2, ⟨0, by ring⟩, one_dvd _⟩
  | 1 => ⟨2, ⟨0, by ring⟩, ⟨1, by ring⟩⟩
  | e + 2 => by
      obtain ⟨x, ⟨k, hk⟩, ⟨t, ht⟩⟩ := hensel_five_pow_sq_add_one (e + 1)
      let x' : ℤ := x + (5 : ℤ) ^ (e + 1) * t
      refine ⟨x', ?_, ?_⟩
      · exact ⟨k + (5 : ℤ) ^ e * t, by dsimp only [x']; rw [pow_succ']; linear_combination hk⟩
      · have hx_eq : x = 5 * k + 2 := by linear_combination hk
        refine ⟨t * (2 * k + 1) + (5 : ℤ) ^ e * t ^ 2, ?_⟩
        dsimp only [x']
        calc (x + (5 : ℤ) ^ (e + 1) * t) ^ 2 + 1
            = (x ^ 2 + 1) + 2 * x * (5 : ℤ) ^ (e + 1) * t +
                ((5 : ℤ) ^ (e + 1)) ^ 2 * t ^ 2 := by ring
          _ = (5 : ℤ) ^ (e + 1) * (t + 2 * x * t) +
                (5 : ℤ) ^ (e + 2) * ((5 : ℤ) ^ e * t ^ 2) := by
              rw [ht]
              simp only [pow_succ]
              ring
          _ = (5 : ℤ) ^ (e + 2) * (t * (2 * k + 1) + (5 : ℤ) ^ e * t ^ 2) := by
              rw [hx_eq, show (5 : ℤ) ^ (e + 2) = (5 : ℤ) ^ (e + 1) * 5 from pow_succ _ _]
              ring

private theorem sqrtCFPeriod_thirty_four : sqrtCFPeriod 34 = 4 := by
  have hs34 : Nat.sqrt 34 = 5 :=
    le_antisymm (Nat.sqrt_lt.mpr (by decide) |> Nat.le_of_lt_succ)
      (Nat.le_sqrt.mpr (by decide))
  dsimp only [sqrtCFPeriod]
  rw [show (2 * 34 : ℕ) = 64 + 1 + 1 + 1 + 1 from rfl]
  simp only [sqrtCFPeriodLoop, quadCFStep, hs34]
  decide

/-- A.-M. Legendre's (1785) prime `p ≡ 1 (mod 4)` negative Pell theorem, `q ≡ 3 (mod 4)` modular
obstruction, and the `D = 34` integral Hasse-principle counterexample:
(1) for every prime `p ≡ 1 (mod 4)`, `Odd (sqrtCFPeriod p)` and `x² - p y² = -1` has an integer
solution;
(2) if any prime `q ≡ 3 (mod 4)` divides `D`, `Even (sqrtCFPeriod D)` and `x² - D y² = -1` has no
integer solution;
(3) for `D = 34 = 2 * 17`, `sqrtCFPeriod 34 = 4` (even), so `x² - 34 y² = -1` has NO solution in
`ℤ`, despite having a rational solution `(3 / 5, 1 / 5)` and an integer congruence solution modulo
EVERY `m : ℕ` (`1 ≤ m`)! -/
theorem negative_pell_prime_one_mod_four_and_hasse_thirty_four :
    (∀ p : ℕ, p.Prime → p % 4 = 1 →
      Odd (sqrtCFPeriod p) ∧ ∃ x y : ℕ, (x : ℤ) ^ 2 - (p : ℤ) * (y : ℤ) ^ 2 = -1) ∧
    (∀ D q : ℕ, ¬ IsSquare D → q.Prime → q % 4 = 3 → q ∣ D →
      Even (sqrtCFPeriod D) ∧ ¬ ∃ x y : ℕ, (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = -1) ∧
    sqrtCFPeriod 34 = 4 ∧
    (¬ ∃ x y : ℤ, x ^ 2 - 34 * y ^ 2 = -1) ∧
    ((3 / 5 : ℚ) ^ 2 - 34 * (1 / 5 : ℚ) ^ 2 = -1) ∧
    ∀ m : ℕ, 1 ≤ m → ∃ x y : ℤ, (m : ℤ) ∣ x ^ 2 - 34 * y ^ 2 + 1 := by
  refine ⟨?_, ?_, sqrtCFPeriod_thirty_four, ?_, by norm_num, ?_⟩
  · intro p hp hp4
    have hp_nsq : ¬ IsSquare p := hp.not_isSquare
    obtain ⟨hx1_ge1, hy1_ge1, hsol1, hmin1⟩ := lagrange_sqrtCF_fundamental_pell hp_nsq
    set x₁ := (sqrtCFConvNum p (if Even (sqrtCFPeriod p) then sqrtCFPeriod p - 1
      else 2 * sqrtCFPeriod p - 1)).natAbs
    set y₁ := sqrtCFConvDen p (if Even (sqrtCFPeriod p) then sqrtCFPeriod p - 1
      else 2 * sqrtCFPeriod p - 1)
    have hnat_eq : x₁ ^ 2 = p * y₁ ^ 2 + 1 := by
      have hz : ((x₁ ^ 2 : ℕ) : ℤ) = ((p * y₁ ^ 2 + 1 : ℕ) : ℤ) := by
        push_cast
        linarith
      exact Int.ofNat.inj hz
    have hy1_even : Even y₁ := by
      by_contra hno
      obtain ⟨r, hyr⟩ := Nat.not_even_iff_odd.mp hno
      have hy_mod : (2 * r + 1) ^ 2 % 4 = 1 := by
        have hid : (2 * r + 1) ^ 2 = 4 * (r ^ 2 + r) + 1 := by ring
        omega
      have hrhs_mod : (p * y₁ ^ 2 + 1) % 4 = 2 := by
        rw [hyr, Nat.add_mod, Nat.mul_mod, hp4, hy_mod]
      rw [← hnat_eq] at hrhs_mod
      rcases Nat.even_or_odd x₁ with ⟨s, hs⟩ | ⟨s, hs⟩
      · have hx_mod : x₁ ^ 2 = 4 * s ^ 2 := by rw [hs]; ring
        omega
      · have hx_mod : x₁ ^ 2 = 4 * (s ^ 2 + s) + 1 := by rw [hs]; ring
        omega
    obtain ⟨u, hyu⟩ := hy1_even
    have hu_ge1 : 1 ≤ u := by omega
    have hx1_odd : Odd x₁ := by
      by_contra hno
      obtain ⟨s, hs⟩ := Nat.not_odd_iff_even.mp hno
      have hx_mod : x₁ ^ 2 = 4 * s ^ 2 := by rw [hs]; ring
      have hrhs_mod : (p * y₁ ^ 2 + 1) % 4 = 1 := by
        have hid : p * y₁ ^ 2 + 1 = 4 * (p * u ^ 2) + 1 := by rw [hyu]; ring
        omega
      omega
    obtain ⟨t, hxt⟩ := hx1_odd
    have ht_ge1 : 1 ≤ t := by
      have hp_ge5 : 5 ≤ p := by have := hp.two_le; omega
      nlinarith
    have hprod : t * (t + 1) = p * u ^ 2 := by
      have h4 : 4 * (t * (t + 1)) + 1 = 4 * (p * u ^ 2) + 1 := by
        calc 4 * (t * (t + 1)) + 1 = (2 * t + 1) ^ 2 := by ring
          _ = x₁ ^ 2 := by rw [← hxt]
          _ = p * y₁ ^ 2 + 1 := hnat_eq
          _ = 4 * (p * u ^ 2) + 1 := by rw [hyu]; ring
      omega
    have hcop_t : Nat.Coprime t (t + 1) := by
      simp only [Nat.coprime_self_add_right, Nat.coprime_one_right_eq_true]
    have hex_neg : ∃ x y : ℕ, (x : ℤ) ^ 2 - (p : ℤ) * (y : ℤ) ^ 2 = -1 := by
      rcases hp.dvd_mul.mp ⟨u ^ 2, hprod⟩ with hpt | hpt1
      · exfalso
        obtain ⟨k, rfl⟩ := hpt
        have hku : k * (p * k + 1) = u ^ 2 := by
          apply Nat.eq_of_mul_eq_mul_left hp.pos
          calc p * (k * (p * k + 1)) = (p * k) * (p * k + 1) := by ring
            _ = p * u ^ 2 := hprod
        have hcop_k : Nat.Coprime k (p * k + 1) :=
          Nat.Coprime.coprime_dvd_left ⟨p, mul_comm p k⟩ hcop_t
        obtain ⟨v, w, hk_sq, ht1_sq⟩ := isSquare_of_mul_eq_sq_of_coprime hcop_k hku
        have hv_ge1 : 1 ≤ v := by
          by_contra hv0
          have h0 : v = 0 := by omega
          rw [h0, sq, mul_zero] at hk_sq
          rw [hk_sq, mul_zero] at ht_ge1
          omega
        have hv_lt_u : v < u := by
          have hv2_lt : v ^ 2 < u ^ 2 := by
            have hpk1 : 2 ≤ p * k + 1 := by omega
            nlinarith only [hk_sq, hku, hv_ge1, hpk1]
          by_contra hge
          have hle : u ≤ v := by omega
          nlinarith only [hv2_lt, hle]
        have hv_lt_y1 : v < y₁ := by omega
        have hwv_pell : (w : ℤ) ^ 2 - (p : ℤ) * (v : ℤ) ^ 2 = 1 := by
          have hnat : w ^ 2 = p * v ^ 2 + 1 := by rw [← ht1_sq, hk_sq]
          zify at hnat
          linarith
        have hmin_v := (hmin1 w v hv_ge1 hwv_pell).right
        omega
      · obtain ⟨k, hk⟩ := hpt1
        have htk : t * k = u ^ 2 := by
          apply Nat.eq_of_mul_eq_mul_left hp.pos
          calc p * (t * k) = t * (p * k) := by ring
            _ = t * (t + 1) := by rw [← hk]
            _ = p * u ^ 2 := hprod
        have hcop_tk : Nat.Coprime t k :=
          Nat.Coprime.coprime_dvd_right ⟨p, hk.trans (mul_comm p k)⟩ hcop_t
        obtain ⟨v, w, ht_sq, hk_sq⟩ := isSquare_of_mul_eq_sq_of_coprime hcop_tk htk
        refine ⟨v, w, ?_⟩
        have hnat : v ^ 2 + 1 = p * w ^ 2 := by rw [← ht_sq, hk, hk_sq]
        zify at hnat
        linarith
    exact ⟨(negative_pell_solvable_iff_odd_period hp_nsq).left.mp hex_neg, hex_neg⟩
  · intro D q hD hq hq4 hqD
    have hno_sol : ¬ ∃ x y : ℕ, (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = -1 := by
      rintro ⟨x, y, hsol⟩
      obtain ⟨d, rfl⟩ := hqD
      have hdvd_z : (q : ℤ) ∣ (x : ℤ) ^ 2 + 1 := by
        refine ⟨(d : ℤ) * (y : ℤ) ^ 2, ?_⟩
        push_cast at hsol
        linarith
      have : Fact q.Prime := ⟨hq⟩
      set z : ZMod q := (x : ZMod q)
      have hz2 : z ^ 2 = -1 := by
        have h0 : (((x : ℤ) ^ 2 + 1 : ℤ) : ZMod q) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd_z
        push_cast at h0
        dsimp only [z]
        linear_combination h0
      have hz_ne0 : z ≠ 0 := by
        intro hz0
        rw [hz0] at hz2
        have h10 : (1 : ZMod q) = 0 := by linear_combination hz2
        exact one_ne_zero h10
      have hfermat : z ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz_ne0
      have hq_exp : q - 1 = 2 * (2 * (q / 4) + 1) := by
        have hd := (Nat.div_add_mod q 4).symm
        omega
      have heuler : z ^ (q - 1) = -1 := by
        have hodd_e : Odd (2 * (q / 4) + 1) := ⟨q / 4, by ring⟩
        rw [hq_exp, pow_mul, hz2, hodd_e.neg_one_pow]
      have h20 : ((2 : ℕ) : ZMod q) = 0 := by
        have h1_neg1 : (1 : ZMod q) = -1 := hfermat.symm.trans heuler
        push_cast
        linear_combination h1_neg1
      have hq_dvd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h20
      have hle2 : q ≤ 2 := Nat.le_of_dvd (by decide) hq_dvd2
      omega
    have hnot_odd : ¬ Odd (sqrtCFPeriod D) :=
      mt (negative_pell_solvable_iff_odd_period hD).left.mpr hno_sol
    exact ⟨Nat.not_odd_iff_even.mp hnot_odd, hno_sol⟩
  · rintro ⟨x, y, hsol⟩
    have h34_nsq : ¬ IsSquare 34 := by
      rintro ⟨s, hs⟩
      have hle : s ≤ 6 := by nlinarith
      rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hsol_nat : (x.natAbs : ℤ) ^ 2 - (34 : ℤ) * (y.natAbs : ℤ) ^ 2 = -1 := by
      simp only [Int.natAbs_sq, hsol]
    have hodd34 : Odd (sqrtCFPeriod 34) :=
      (negative_pell_solvable_iff_odd_period h34_nsq).left.mp ⟨x.natAbs, y.natAbs, hsol_nat⟩
    rw [sqrtCFPeriod_thirty_four] at hodd34
    rcases hodd34 with ⟨k, hk⟩
    omega
  · intro m hm1
    obtain ⟨e, m', rfl, hcop5⟩ := factor_five_pow m hm1
    obtain ⟨xb, _, h5e⟩ := hensel_five_pow_sq_add_one e
    have hcop_pow : Nat.Coprime (5 ^ e) m' := hcop5.pow_left e
    have hgcd_5m : Int.gcd (5 : ℤ) (m' : ℤ) = 1 := hcop5
    let u : ℤ := Int.gcdA (5 : ℤ) (m' : ℤ)
    let v : ℤ := Int.gcdB (5 : ℤ) (m' : ℤ)
    have hbez5 : 5 * u + (m' : ℤ) * v = 1 := by
      have hb := Int.gcd_eq_gcd_ab (5 : ℤ) (m' : ℤ)
      rw [hgcd_5m, Nat.cast_one] at hb
      linear_combination -hb
    let xa : ℤ := 3 * u
    let ya : ℤ := u
    have hm'_dvd_a : (m' : ℤ) ∣ xa ^ 2 - 34 * ya ^ 2 + 1 := by
      refine ⟨v * (2 - (m' : ℤ) * v), ?_⟩
      dsimp only [xa, ya]
      have h5u : 5 * u = 1 - (m' : ℤ) * v := by linear_combination hbez5
      calc (3 * u) ^ 2 - 34 * u ^ 2 + 1
          = 1 - (5 * u) ^ 2 := by ring
        _ = 1 - (1 - (m' : ℤ) * v) ^ 2 := by rw [h5u]
        _ = (m' : ℤ) * (v * (2 - (m' : ℤ) * v)) := by ring
    let q5 : ℤ := (5 : ℤ) ^ e
    have hgcd_qm : Int.gcd q5 (m' : ℤ) = 1 := by
      change Int.gcd (((5 ^ e : ℕ) : ℤ)) (m' : ℤ) = 1
      rw [Int.gcd_natCast_natCast]
      exact hcop_pow
    let α : ℤ := Int.gcdA q5 (m' : ℤ)
    let β : ℤ := Int.gcdB q5 (m' : ℤ)
    have hbez_crt : q5 * α + (m' : ℤ) * β = 1 := by
      have hb := Int.gcd_eq_gcd_ab q5 (m' : ℤ)
      rw [hgcd_qm, Nat.cast_one] at hb
      linear_combination -hb
    let x : ℤ := xa * (q5 * α) + xb * ((m' : ℤ) * β)
    let y : ℤ := ya * (q5 * α)
    have hdvd_q5 : q5 ∣ x ^ 2 - 34 * y ^ 2 + 1 := by
      obtain ⟨c, hc⟩ := h5e
      have hmb : (m' : ℤ) * β = 1 - q5 * α := by linear_combination hbez_crt
      have hdiff : (x ^ 2 - 34 * y ^ 2 + 1) - (xb ^ 2 + 1) =
          q5 * (α * (xa * (x + xb * ((m' : ℤ) * β)) - 2 * xb ^ 2 + xb ^ 2 * q5 * α -
            34 * ya ^ 2 * q5 * α)) := by
        dsimp only [x, y]
        rw [hmb]
        ring
      refine ⟨c + α * (xa * (x + xb * ((m' : ℤ) * β)) - 2 * xb ^ 2 + xb ^ 2 * q5 * α -
          34 * ya ^ 2 * q5 * α), ?_⟩
      dsimp only [q5] at hdiff ⊢
      linear_combination hdiff + hc
    have hdvd_m' : (m' : ℤ) ∣ x ^ 2 - 34 * y ^ 2 + 1 := by
      obtain ⟨d, hd⟩ := hm'_dvd_a
      have hqa : q5 * α = 1 - (m' : ℤ) * β := by linear_combination hbez_crt
      have hdiff : (x ^ 2 - 34 * y ^ 2 + 1) - (xa ^ 2 - 34 * ya ^ 2 + 1) =
          (m' : ℤ) * (β * ((xb - xa) * (x + xa) + 34 * ya ^ 2 * (2 - (m' : ℤ) * β))) := by
        dsimp only [x, y]
        rw [hqa]
        ring
      refine ⟨d + β * ((xb - xa) * (x + xa) + 34 * ya ^ 2 * (2 - (m' : ℤ) * β)), ?_⟩
      linear_combination hdiff + hd
    have hiscop : IsCoprime q5 (m' : ℤ) := ⟨α, β, by linear_combination hbez_crt⟩
    have hprod_dvd : q5 * (m' : ℤ) ∣ x ^ 2 - 34 * y ^ 2 + 1 :=
      hiscop.mul_dvd hdvd_q5 hdvd_m'
    exact ⟨x, y, by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, q5] using hprod_dvd⟩

end Cslib.NumberTheory.ContinuedFractionsAndNegPell
