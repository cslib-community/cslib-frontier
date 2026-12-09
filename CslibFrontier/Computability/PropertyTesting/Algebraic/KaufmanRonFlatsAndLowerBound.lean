/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PropertyTesting.Algebraic.BinaryReedMullerBKSSZ
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Foundations.Data.Code.ReedMuller
public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jutla–Patthak–Rudra–Zuckerman `𝔽_p` Weighted Pseudoflat Criterion and Tight `2 ^ (d + 1)` LBs

1. **Weighted pseudoflat characterization of prime-field Reed–Muller codes**
   (`jutlaPatthakRudraZuckerman_mem_reedMuller_iff`, [JutlaPatthakRudraZuckerman2004], §3,
   Theorem 3.11 and equations (9)–(10)): writing `d = (p - 1)k + R` (`k = d / (p - 1)`,
   `R = d % (p - 1)`), characterizes membership in `Code.reedMuller (ZMod p) n d` over `k + 1`
   affine directions via vanishing of the single weighted pseudoflat sum (with weight exponent
   `p - 2 - R` on the distinguished last coordinate). See also [KaufmanRon2006] for the
   general-field affine-flat characterization and [HaramatyShpilkaSudan2013], Definition 1.1 and
   Proposition 1.2, for the testing dimension `t = d / (p - 1) + 1` (without the weighted
   pseudoflat criterion). Valid across all primes `p` and all `n, d : ℕ` (including `n = 0`,
   `d = 0`, and `d ≥ n * (p - 1)`).
2. **Scoped degree-dependent `2 ^ (d + 1)` adaptive query lower bounds for `RM(n, d)`**
   (`rm_adaptive_query_lower`, [AlonKaufmanKrivelevichLitsynRon2005], Section 4.1, Theorem 2 and
   Corollary 8, printed p. 9): formalizes the degree-dependent `2 ^ (d + 1)` lower-bound part for
   full truth tables (one-sided, two-sided at proximity `2 ^ (-(d + 1))`, and two-sided at constant
   proximity `ε = 1 / 10` for `2 * d + 1 ≤ n`, `6 ≤ n`; Corollary 8 in the source uses the
   shortened-code model and includes an additional `1 / ε` factor).
-/

public section

namespace Cslib.PropertyTesting.ReedMuller

open Finset Function
open scoped BigOperators

/-! ### Part 1: Jutla–Patthak–Rudra–Zuckerman weighted pseudoflat characterization -/

private theorem sum_pow_zmod_pred {p : ℕ} [Fact p.Prime] :
    (∑ a : ZMod p, a ^ (p - 1)) = -1 := by
  have hp : p.Prime := Fact.out
  have h1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have h0 : (0 : ZMod p) ^ (p - 1) = 0 := zero_pow (by omega)
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)), h0, zero_add]
  have hones : ∀ a ∈ (univ : Finset (ZMod p)).erase 0, a ^ (p - 1) = 1 := fun a ha =>
    ZMod.pow_card_sub_one_eq_one (mem_erase.1 ha).1
  rw [sum_congr rfl hones, sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
    nsmul_eq_mul, mul_one, Nat.cast_sub (by have := hp.two_le; omega), ZMod.natCast_self,
    Nat.cast_one, zero_sub]

private theorem sum_prod_pow_zmod_eq_zero {p t : ℕ} [Fact p.Prime] {α : Fin t → ℕ}
    (hlt : ∑ j : Fin t, α j < t * (p - 1)) :
    (∑ y : Fin t → ZMod p, ∏ j : Fin t, y j ^ α j) = 0 := by
  have hex : ∃ j : Fin t, α j < p - 1 := by
    by_contra hall
    push Not at hall
    have hge : t * (p - 1) ≤ ∑ j : Fin t, α j := by
      calc t * (p - 1) = ∑ _j : Fin t, (p - 1) := by simp
        _ ≤ ∑ j : Fin t, α j := sum_le_sum fun j _ => hall j
    omega
  rcases hex with ⟨j₀, hj₀⟩
  rw [← Fintype.prod_sum (fun j (a : ZMod p) => a ^ α j)]
  exact prod_eq_zero (mem_univ j₀)
    (FiniteField.sum_pow_lt_card_sub_one (ZMod p) _ (by rwa [ZMod.card]))

private theorem exists_trunc_sum_eq {n : ℕ} (e : Fin n → ℕ) (m : ℕ) (hm : m ≤ ∑ i : Fin n, e i) :
    ∃ e' : Fin n → ℕ, (∀ i, e' i ≤ e i) ∧ ∑ i : Fin n, e' i = m := by
  induction n generalizing m with
  | zero =>
    simp only [Finset.univ_eq_empty, sum_empty, Nat.le_zero] at hm
    subst hm
    exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ] at hm
    let a := min (e 0) m
    have ha_le : a ≤ e 0 := min_le_left _ _
    have hm' : m - a ≤ ∑ i : Fin n, e i.succ := by omega
    obtain ⟨e', he', hsum'⟩ := ih (fun i => e i.succ) (m - a) hm'
    refine ⟨Fin.cons a e', fun i => ?_, ?_⟩
    · refine Fin.cases ha_le (fun j => ?_) i
      exact he' j
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, hsum']
      omega

private theorem exists_matrix_of_sum_le {t n : ℕ} (r : Fin t → ℕ) (c : Fin n → ℕ)
    (hsum : ∑ j : Fin t, r j ≤ ∑ i : Fin n, c i) :
    ∃ a : Fin t → Fin n → ℕ,
      (∀ j : Fin t, ∑ i : Fin n, a j i = r j) ∧
      (∀ i : Fin n, ∑ j : Fin t, a j i ≤ c i) := by
  induction t generalizing c with
  | zero => exact ⟨Fin.elim0, fun j => j.elim0, fun _ => by simp⟩
  | succ t ih =>
    rw [Fin.sum_univ_succ] at hsum
    obtain ⟨a₀, ha₀_le, ha₀_sum⟩ := exists_trunc_sum_eq c (r 0) (by omega)
    have hrem : ∑ j : Fin t, r j.succ ≤ ∑ i : Fin n, (c i - a₀ i) := by
      have hc : ∑ i : Fin n, (c i - a₀ i) + ∑ i : Fin n, a₀ i = ∑ i : Fin n, c i := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => Nat.sub_add_cancel (ha₀_le i)
      omega
    obtain ⟨a', ha'_row, ha'_col⟩ := ih (fun j => r j.succ) (fun i => c i - a₀ i) hrem
    refine ⟨Fin.cons a₀ a', fun j => Fin.cases ha₀_sum ha'_row j, fun i => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have := ha₀_le i
    have := ha'_col i
    omega

private theorem flatLift_restrictDegree {p n t w : ℕ} [Fact p.Prime]
    {P : MvPolynomial (Fin n) (ZMod p)}
    (hPdeg : ∀ s ∈ P.support, ∀ i : Fin n, s i ≤ p - 1) (jLast : Fin t)
    (L : (Fin t → ZMod p) → Fin n → MvPolynomial (Fin n × Option (Fin t)) (ZMod p))
    (hLdeg : ∀ (y : Fin t → ZMod p) (i : Fin n) (k : Fin n × Option (Fin t)),
      (L y i).degreeOf k ≤ if i = k.1 then 1 else 0) :
    (∑ y : Fin t → ZMod p, MvPolynomial.C (y jLast ^ w) * MvPolynomial.aeval (L y) P) ∈
      MvPolynomial.restrictDegree (Fin n × Option (Fin t)) (ZMod p)
        (Fintype.card (ZMod p) - 1) := by
  rw [MvPolynomial.mem_restrictDegree_iff_sup, ZMod.card]
  intro k
  rw [← MvPolynomial.degreeOf_def]
  refine (MvPolynomial.degreeOf_sum_le k _ _).trans (Finset.sup_le fun y _ => ?_)
  refine (MvPolynomial.degreeOf_C_mul_le _ k _).trans ?_
  have haeval_expand : MvPolynomial.aeval (L y) P =
      ∑ u ∈ P.support, MvPolynomial.C (P.coeff u) * ∏ i : Fin n, L y i ^ u i := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    exact sum_congr rfl fun u _ => by rw [MvPolynomial.algebraMap_eq]
  rw [haeval_expand]
  refine (MvPolynomial.degreeOf_sum_le k _ _).trans (Finset.sup_le fun u hu => ?_)
  refine (MvPolynomial.degreeOf_C_mul_le _ k _).trans ?_
  refine (MvPolynomial.degreeOf_prod_le k univ _).trans ?_
  calc ∑ i : Fin n, (L y i ^ u i).degreeOf k
      ≤ ∑ i : Fin n, u i * (L y i).degreeOf k :=
        sum_le_sum fun i _ => MvPolynomial.degreeOf_pow_le k _ _
    _ ≤ ∑ i : Fin n, u i * (if i = k.1 then 1 else 0) :=
        sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hLdeg y i k)
    _ = u k.1 := by simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    _ ≤ p - 1 := hPdeg u hu k.1

private theorem prod_flatLift_coeff {p n t : ℕ}
    (y : Fin t → ZMod p) (e : Fin n →₀ ℕ) (a : Fin t → Fin n → ℕ)
    (ha_col : ∀ i : Fin n, ∑ j : Fin t, a j i ≤ e i) (u : Fin n →₀ ℕ) :
    let coeffY : Option (Fin t) → ZMod p := Option.elim' 1 y
    let L : Fin n → MvPolynomial (Fin n × Option (Fin t)) (ZMod p) :=
      fun i => ∑ s : Option (Fin t), MvPolynomial.C (coeffY s) * MvPolynomial.X (i, s)
    let k₀ : Fin n → Option (Fin t) → ℕ :=
      fun i => Option.elim' (e i - ∑ j, a j i) (fun j => a j i)
    let mTarget : Fin n × Option (Fin t) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (Function.uncurry k₀)
    (∏ i : Fin n, L i ^ u i).coeff mTarget =
      if u = e then ∏ i : Fin n, (Nat.multinomial univ (k₀ i) : ZMod p) *
        ∏ j : Fin t, y j ^ a j i else 0 := by
  classical
  intro coeffY L k₀ mTarget
  have hk₀_sum : ∀ i : Fin n, ∑ s : Option (Fin t), k₀ i s = e i := fun i => by
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel (ha_col i)
  have hpow : ∀ i : Fin n, L i ^ u i =
      ∑ c ∈ (univ : Finset (Option (Fin t))).piAntidiag (u i),
        MvPolynomial.monomial (∑ s : Option (Fin t), Finsupp.single (i, s) (c s))
          ((Nat.multinomial univ c : ZMod p) * ∏ s : Option (Fin t), coeffY s ^ c s) := by
    intro i
    dsimp only [L]
    rw [Finset.sum_pow_eq_sum_piAntidiag]
    refine sum_congr rfl fun c _ => ?_
    have hterm : ∏ s : Option (Fin t),
          (MvPolynomial.C (coeffY s) * MvPolynomial.X (i, s)) ^ c s =
        MvPolynomial.monomial (∑ s : Option (Fin t), Finsupp.single (i, s) (c s))
          (∏ s : Option (Fin t), coeffY s ^ c s) := by
      rw [MvPolynomial.monomial_sum_prod]
      refine prod_congr rfl fun s _ => ?_
      rw [mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
    rw [hterm, ← MvPolynomial.C_eq_natCast, MvPolynomial.C_mul_monomial]
  simp_rw [hpow]
  rw [Finset.prod_univ_sum]
  simp_rw [← MvPolynomial.monomial_sum_prod, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have hκ_apply : ∀ (κ : Fin n → Option (Fin t) → ℕ) i s,
      (∑ i' : Fin n, ∑ s' : Option (Fin t), Finsupp.single (i', s') (κ i' s')) (i, s) =
        κ i s := fun κ i s => by
    rw [Finsupp.finsetSum_apply, sum_eq_single i
      (fun i' _ hi' => by
        rw [Finsupp.finsetSum_apply]
        exact sum_eq_zero fun s' _ =>
          Finsupp.single_eq_of_ne (fun heq => hi' (congrArg Prod.fst heq).symm))
      (by simp),
      Finsupp.finsetSum_apply, sum_eq_single s
      (fun s' _ hs' =>
        Finsupp.single_eq_of_ne (fun heq => hs' (congrArg Prod.snd heq).symm))
      (by simp),
      Finsupp.single_eq_same]
  have hκ_eq : ∀ κ : Fin n → Option (Fin t) → ℕ,
      (∑ i : Fin n, ∑ s : Option (Fin t), Finsupp.single (i, s) (κ i s)) = mTarget ↔
        κ = k₀ := fun κ => by
    rw [Finsupp.ext_iff, Prod.forall]
    refine ⟨fun h => funext fun i => funext fun s => (hκ_apply κ i s).symm.trans (h i s),
      fun h i s => by
        subst h
        rw [hκ_apply]
        rfl⟩
  by_cases hue : u = e
  · have hk₀_mem : k₀ ∈ Fintype.piFinset
        (fun i : Fin n => (univ : Finset (Option (Fin t))).piAntidiag (u i)) :=
      Fintype.mem_piFinset.2 fun i =>
        Finset.mem_piAntidiag.2 ⟨by rw [hue, hk₀_sum], fun _ _ => mem_univ _⟩
    rw [ite_eq_left hue, sum_eq_single k₀
      (fun κ _ hκ => ite_eq_right fun h => hκ ((hκ_eq κ).1 h))
      (fun h => absurd hk₀_mem h), ite_eq_left ((hκ_eq k₀).2 rfl)]
    refine prod_congr rfl fun i _ => ?_
    simp only [Fintype.prod_option, coeffY, k₀, Option.elim'_none, Option.elim'_some,
      one_pow, one_mul]
  · simp only [hue, ite_false]
    refine sum_eq_zero fun κ hκ => ite_eq_right fun h => hue (Finsupp.ext fun i => ?_)
    have hmem := (Finset.mem_piAntidiag.1 (Fintype.mem_piFinset.1 hκ i)).1
    rw [(hκ_eq κ).1 h, hk₀_sum] at hmem
    exact hmem.symm

/-- Sum over `y : Fin t → ZMod p` of `y jLast ^ w * ∏ i, ∏ j, y j ^ a j i` equals `(-1) ^ t`
whenever each row sum `∑ i, a j i` complements `if j = jLast then w else 0` to `p - 1`. -/
private theorem sum_pow_flatLift_matrix {p n t : ℕ} [Fact p.Prime] (jLast : Fin t) (w : ℕ)
    (cap : Fin t → ℕ) (a : Fin t → Fin n → ℕ)
    (ha_row : ∀ j, ∑ i : Fin n, a j i = cap j)
    (hcap_add : ∀ j : Fin t, cap j + (if j = jLast then w else 0) = p - 1) :
    (∑ y : Fin t → ZMod p,
      y jLast ^ w * ∏ i : Fin n, ∏ j : Fin t, y j ^ a j i) = (-1 : ZMod p) ^ t := by
  have hterm : ∀ y : Fin t → ZMod p,
      y jLast ^ w * ∏ i : Fin n, ∏ j : Fin t, y j ^ a j i =
        ∏ j : Fin t, y j ^ (p - 1) := fun y => by
    rw [prod_comm]
    simp_rw [prod_pow_eq_pow_sum, ha_row]
    rw [show y jLast ^ w = ∏ j : Fin t, y j ^ (if j = jLast then w else 0) by
      rw [prod_eq_single jLast (fun j _ hj => by simp only [hj, ite_false, pow_zero])
        (by simp), ite_eq_left rfl], ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by rw [← pow_add, add_comm, hcap_add j]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin t) (c : ZMod p) => c ^ (p - 1))]
  simp only [sum_pow_zmod_pred, prod_const, card_univ, Fintype.card_fin]

/-- A product of multinomial coefficients with total sizes `e i ≤ p - 1` is nonzero in `ZMod p`. -/
private theorem prod_multinomial_ne_zero_zmod {p n t : ℕ} [Fact p.Prime]
    (e : Fin n →₀ ℕ) (k₀ : Fin n → Option (Fin t) → ℕ)
    (hsum : ∀ i, ∑ s : Option (Fin t), k₀ i s = e i) (hle : ∀ i, e i ≤ p - 1) :
    (∏ i : Fin n, (Nat.multinomial univ (k₀ i) : ZMod p)) ≠ 0 := by
  have hp : p.Prime := Fact.out
  refine prod_ne_zero_iff.2 fun i _ h0 => ?_
  have hdvd : p ∣ Nat.multinomial univ (k₀ i) := (ZMod.natCast_eq_zero_iff _ _).1 h0
  have hspec : (∏ s : Option (Fin t), Nat.factorial (k₀ i s)) *
      Nat.multinomial univ (k₀ i) = Nat.factorial (e i) := by
    simpa only [hsum i] using Nat.multinomial_spec univ (k₀ i)
  have hpe : p ≤ e i := hp.dvd_factorial.1 (hspec ▸ dvd_mul_of_dvd_right hdvd _)
  have hp1 : 1 < p := hp.one_lt
  have hlt := hle i
  omega

private theorem mem_reedMuller_of_reduced_totalDegree {p n d : ℕ} [Fact p.Prime]
    {f : (Fin n → ZMod p) → ZMod p}
    (hall : ∀ (x₀ : Fin n → ZMod p) (v : Fin (d / (p - 1) + 1) → Fin n → ZMod p),
      ∑ y : Fin (d / (p - 1) + 1) → ZMod p,
        f (x₀ + ∑ j, y j • v j) *
          (y (Fin.last (d / (p - 1)))) ^ (p - 2 - d % (p - 1)) = 0) :
    f ∈ Code.reedMuller (ZMod p) n d := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  set q := d / (p - 1)
  set r := d % (p - 1)
  set t := q + 1
  set w := p - 2 - r
  have hrlt : r < p - 1 := Nat.mod_lt d (by omega)
  have hdiv : q * (p - 1) + r = d := by rw [mul_comm]; exact Nat.div_add_mod d (p - 1)
  obtain ⟨P, hP_red, hPeval_eq⟩ := Submodule.mem_map.1 (show f ∈ _ by
    rw [MvPolynomial.map_restrict_dom_evalₗ]; trivial)
  have hPeval : ∀ x, MvPolynomial.eval x P = f x := congrFun hPeval_eq
  have hPdeg : ∀ s ∈ P.support, ∀ i : Fin n, s i ≤ p - 1 := by
    simpa only [MvPolynomial.mem_restrictDegree, ZMod.card] using hP_red
  by_contra hnot
  have hPgt : d < P.totalDegree := by
    by_contra hle
    exact hnot (Code.mem_reedMuller.2 ⟨P, Nat.not_lt.1 hle, funext hPeval⟩)
  obtain ⟨e, he_supp, he_lt⟩ := Finset.lt_sup_iff.1 (by rwa [MvPolynomial.totalDegree] at hPgt)
  have he_deg : d < ∑ i : Fin n, e i := by rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at he_lt
  have hce_ne : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.1 he_supp
  let cap : Fin t → ℕ := fun j => if j.val < q then p - 1 else r + 1
  have hcap_add : ∀ j : Fin t, cap j + (if j = Fin.last q then w else 0) = p - 1 := fun j => by
    by_cases hj : j = Fin.last q
    · simp only [cap, hj, Fin.val_last, lt_self_iff_false, ite_false, ite_true]
      omega
    · have hlt : j.val < q :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 j.isLt) fun h => hj (Fin.ext h)
      simp only [cap, hj, hlt, ite_true, ite_false, add_zero]
  have hcap_sum : ∑ j : Fin t, cap j = d + 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [cap, Fin.val_castSucc, Fin.is_lt, ite_true, Fin.val_last, lt_self_iff_false,
      ite_false, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  obtain ⟨a, ha_row, ha_col⟩ := exists_matrix_of_sum_le cap e (by omega)
  let L (y : Fin t → ZMod p) (i : Fin n) : MvPolynomial (Fin n × Option (Fin t)) (ZMod p) :=
    ∑ s : Option (Fin t), MvPolynomial.C (Option.elim' 1 y s) * MvPolynomial.X (i, s)
  let Q : MvPolynomial (Fin n × Option (Fin t)) (ZMod p) :=
    ∑ y : Fin t → ZMod p, MvPolynomial.C (y (Fin.last q) ^ w) * MvPolynomial.aeval (L y) P
  have hQ_eval : ∀ z : Fin n × Option (Fin t) → ZMod p, MvPolynomial.eval z Q = 0 := by
    intro z
    let x₀ : Fin n → ZMod p := fun i => z (i, none)
    let v : Fin t → Fin n → ZMod p := fun j i => z (i, some j)
    have hLz : ∀ y, (fun i => MvPolynomial.eval z (L y i)) = x₀ + ∑ j : Fin t, y j • v j :=
      fun y => funext fun i => by
        simp [L, x₀, v, Fintype.sum_option]
    simp only [Q, map_sum, map_mul, MvPolynomial.eval_C]
    refine (sum_congr rfl fun y _ => ?_).trans (hall x₀ v)
    have hev : MvPolynomial.eval z (MvPolynomial.aeval (L y) P) =
        MvPolynomial.eval (fun i => MvPolynomial.eval z (L y i)) P := by
      simpa only [MvPolynomial.aeval_eq_eval] using
        MvPolynomial.comp_aeval_apply (L y) (MvPolynomial.aeval z) P
    rw [hev, hLz y, hPeval, mul_comm]
  have hQ_red : Q ∈ MvPolynomial.restrictDegree (Fin n × Option (Fin t)) (ZMod p)
      (Fintype.card (ZMod p) - 1) :=
    flatLift_restrictDegree hPdeg (Fin.last q) L fun y i k =>
      (MvPolynomial.degreeOf_sum_le k _ _).trans (Finset.sup_le fun s _ =>
        (MvPolynomial.degreeOf_C_mul_le _ k _).trans (by
          rw [MvPolynomial.degreeOf_X]
          by_cases hik : i = k.1
          · simp only [hik, ite_true]; split_ifs <;> omega
          · have hne : k ≠ (i, s) := fun h => hik (congrArg Prod.fst h.symm)
            simp only [hik, hne, ite_false, le_refl]))
  have hQ0 : Q = 0 := MvPolynomial.eq_zero_of_eval_eq_zero _ (ZMod p) Q hQ_eval hQ_red
  let k₀ : Fin n → Option (Fin t) → ℕ :=
    fun i => Option.elim' (e i - ∑ j, a j i) (fun j => a j i)
  let mTarget : Fin n × Option (Fin t) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Function.uncurry k₀)
  have haeval_coeff : ∀ y : Fin t → ZMod p, (MvPolynomial.aeval (L y) P).coeff mTarget =
      P.coeff e * ∏ i : Fin n, (Nat.multinomial univ (k₀ i) : ZMod p) *
        ∏ j : Fin t, y j ^ a j i := fun y => by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.coeff_sum,
      sum_congr rfl fun u _ => by
        rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
          prod_flatLift_coeff y e a ha_col u],
      sum_eq_single e (fun u _ hne => by simp only [hne, ite_false, mul_zero])
        (fun h => absurd he_supp h), ite_eq_left rfl]
  have hQ_coeff : Q.coeff mTarget =
      P.coeff e * (∏ i : Fin n, (Nat.multinomial univ (k₀ i) : ZMod p)) * (-1 : ZMod p) ^ t := by
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    have hpull : ∀ y : Fin t → ZMod p,
        y (Fin.last q) ^ w * (MvPolynomial.aeval (L y) P).coeff mTarget =
          (P.coeff e * ∏ i : Fin n, (Nat.multinomial univ (k₀ i) : ZMod p)) *
            (y (Fin.last q) ^ w * ∏ i : Fin n, ∏ j : Fin t, y j ^ a j i) := fun y => by
      rw [haeval_coeff y, prod_mul_distrib]
      ring
    simp_rw [hpull]
    rw [← mul_sum, sum_pow_flatLift_matrix (Fin.last q) w cap a ha_row hcap_add]
  have hmult_ne : (∏ i : Fin n, (Nat.multinomial univ (k₀ i) : ZMod p)) ≠ 0 :=
    prod_multinomial_ne_zero_zmod e k₀
      (fun i => by rw [Fintype.sum_option]; exact Nat.sub_add_cancel (ha_col i)) (hPdeg e he_supp)
  have hQ_coeff_ne : Q.coeff mTarget ≠ 0 :=
    hQ_coeff ▸ mul_ne_zero (mul_ne_zero hce_ne hmult_ne) (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
  exact hQ_coeff_ne (by simp [hQ0])

/-- **Jutla–Patthak–Rudra–Zuckerman weighted pseudoflat characterization**
([JutlaPatthakRudraZuckerman2004], §3, Theorem 3.11 and equations (9)–(10); cf.
[KaufmanRon2006] and [HaramatyShpilkaSudan2013], Proposition 1.2) for all `[Fact p.Prime]` and
all `n, d : ℕ`. -/
theorem jutlaPatthakRudraZuckerman_mem_reedMuller_iff {p : ℕ} [Fact p.Prime] (n d : ℕ)
    (f : (Fin n → ZMod p) → ZMod p) :
    let t := d / (p - 1) + 1
    f ∈ Code.reedMuller (ZMod p) n d ↔
      ∀ (x₀ : Fin n → ZMod p) (v : Fin t → Fin n → ZMod p),
        ∑ y : Fin t → ZMod p,
          f (x₀ + ∑ j : Fin t, y j • v j) *
            (y (Fin.last (d / (p - 1)))) ^ (p - 2 - d % (p - 1)) = 0 := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  dsimp only
  set q := d / (p - 1)
  set r := d % (p - 1)
  set t := q + 1
  set w := p - 2 - r
  constructor
  · intro hf x₀ v
    obtain ⟨P, hPdeg, rfl⟩ := Code.mem_reedMuller.1 hf
    let L : Fin n → MvPolynomial (Fin t) (ZMod p) :=
      fun i => MvPolynomial.C (x₀ i) + ∑ j : Fin t, MvPolynomial.C (v j i) * MvPolynomial.X j
    have hLdeg : ∀ i : Fin n, (L i).totalDegree ≤ 1 := fun i =>
      (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
        (MvPolynomial.totalDegree_finsetSum_le fun j _ =>
          (MvPolynomial.totalDegree_mul _ _).trans (by
            rw [MvPolynomial.totalDegree_C, zero_add]
            exact (MvPolynomial.totalDegree_X j).le)))
    let Q : MvPolynomial (Fin t) (ZMod p) :=
      MvPolynomial.aeval L P * (MvPolynomial.X (Fin.last q)) ^ w
    have hQdeg : Q.totalDegree < t * (p - 1) := by
      have haeval_deg : (MvPolynomial.aeval L P).totalDegree ≤ d := by
        have hmon : ∀ s ∈ P.support,
            (MvPolynomial.C (P.coeff s) * ∏ i : Fin n, L i ^ s i).totalDegree ≤ d := by
          intro s hs
          have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (P.coeff s))
            (∏ i : Fin n, L i ^ s i)
          rw [MvPolynomial.totalDegree_C, zero_add] at h1
          have h2 : (∏ i : Fin n, L i ^ s i).totalDegree ≤ ∑ i : Fin n, s i := by
            refine (MvPolynomial.totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ => ?_)
            exact (MvPolynomial.totalDegree_pow _ _).trans
              ((Nat.mul_le_mul_left _ (hLdeg i)).trans (by simp))
          have h3 : ∑ i : Fin n, s i ≤ P.totalDegree := by
            have hsum : ∑ i : Fin n, s i = s.sum fun _ k => k := by
              rw [Finsupp.sum]
              exact (sum_subset (subset_univ _) fun i _ hi => by
                simpa only [Finsupp.mem_support_iff, not_not] using hi).symm
            rw [hsum]
            exact MvPolynomial.le_totalDegree hs
          omega
        have hsum : MvPolynomial.aeval L P =
            ∑ s ∈ P.support, MvPolynomial.C (P.coeff s) * ∏ i : Fin n, L i ^ s i := by
          rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
          refine sum_congr rfl fun s _ => by rw [MvPolynomial.algebraMap_eq]
        rw [hsum]
        exact MvPolynomial.totalDegree_finsetSum_le hmon
      have hXw_deg : ((MvPolynomial.X (Fin.last q) : MvPolynomial (Fin t) (ZMod p)) ^ w).totalDegree
          ≤ w := by
        refine (MvPolynomial.totalDegree_pow _ _).trans ?_
        rw [MvPolynomial.totalDegree_X, mul_one]
      have hQle : Q.totalDegree ≤ d + w :=
        (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add haeval_deg hXw_deg)
      have hdiv : q * (p - 1) + r = d := by
        rw [mul_comm]; exact Nat.div_add_mod d (p - 1)
      have hrlt : r < p - 1 := Nat.mod_lt d (by omega)
      have hqp : (q + 1) * (p - 1) = q * (p - 1) + (p - 1) := by ring
      have hwr : r + w = p - 2 := by omega
      change Q.totalDegree < (q + 1) * (p - 1)
      omega
    have hQeval : ∀ y : Fin t → ZMod p,
        MvPolynomial.eval (x₀ + ∑ j : Fin t, y j • v j) P * (y (Fin.last q)) ^ w =
        MvPolynomial.eval y Q := by
      intro y
      have hLy : ∀ i : Fin n, MvPolynomial.eval y (L i) = (x₀ + ∑ j : Fin t, y j • v j) i := by
        intro i
        simp only [L, map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X,
          Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        congr 1
        exact sum_congr rfl fun j _ => mul_comm _ _
      dsimp only [Q]
      have haeval : MvPolynomial.eval y (MvPolynomial.aeval L P) =
          MvPolynomial.eval (fun i => MvPolynomial.eval y (L i)) P := by
        simpa only [MvPolynomial.aeval_eq_eval] using
          MvPolynomial.comp_aeval_apply L (MvPolynomial.aeval y) P
      rw [map_mul, map_pow, MvPolynomial.eval_X, haeval]
      congr 1
      exact congrArg (fun arg => MvPolynomial.eval arg P) (funext fun i => (hLy i).symm)
    rw [sum_congr rfl fun y _ => hQeval y]
    have hexp : ∀ y : Fin t → ZMod p,
        MvPolynomial.eval y Q = ∑ s ∈ Q.support, Q.coeff s * ∏ j : Fin t, y j ^ s j := fun y => by
      rw [MvPolynomial.eval_eq']
    simp_rw [hexp]
    rw [sum_comm]
    refine sum_eq_zero fun s hs => ?_
    rw [← mul_sum]
    have hslt : ∑ j : Fin t, s j < t * (p - 1) := by
      have hsum : ∑ j : Fin t, s j = s.sum fun _ k => k := by
        rw [Finsupp.sum]
        exact (sum_subset (subset_univ _) fun j _ hj => by
          simpa only [Finsupp.mem_support_iff, not_not] using hj).symm
      rw [hsum]
      exact (MvPolynomial.le_totalDegree hs).trans_lt hQdeg
    rw [sum_prod_pow_zmod_eq_zero hslt, mul_zero]
  · exact mem_reedMuller_of_reduced_totalDegree

/-! ### Part 2: Tight `2 ^ (d + 1)` one-sided and two-sided adaptive query lower bounds -/

private def shiftedMonomial {n d : ℕ} (hdn : d + 1 ≤ n) (a : Fin (d + 1) → Bool)
    (x : Fin n → Bool) : Bool :=
  decide (∀ j : Fin (d + 1), x (Fin.castLE hdn j) = a j)

private theorem shiftedMonomial_mem_reedMuller_succ {n d : ℕ} (hdn : d + 1 ≤ n)
    (a : Fin (d + 1) → Bool) :
    ofBoolTable (shiftedMonomial hdn a) ∈ Code.reedMuller (ZMod 2) n (d + 1) := by
  let P : MvPolynomial (Fin n) (ZMod 2) :=
    ∏ j : Fin (d + 1),
      (MvPolynomial.X (Fin.castLE hdn j) + MvPolynomial.C (if a j then (0 : ZMod 2) else 1))
  refine Code.mem_reedMuller.2 ⟨P, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    have hterm : ∀ j ∈ (univ : Finset (Fin (d + 1))),
        (MvPolynomial.X (Fin.castLE hdn j) +
          MvPolynomial.C (if a j then (0 : ZMod 2) else 1) :
          MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤ 1 := fun j _ =>
      (MvPolynomial.totalDegree_add _ _).trans
        (max_le (MvPolynomial.totalDegree_X _).le (by rw [MvPolynomial.totalDegree_C]; omega))
    exact (sum_le_sum hterm).trans (by simp)
  · funext x
    simp only [P, ofBoolTable, shiftedMonomial, map_prod, map_add, MvPolynomial.eval_X,
      MvPolynomial.eval_C, decide_eq_true_eq]
    by_cases hall : ∀ j : Fin (d + 1), decide (x (Fin.castLE hdn j) = 1) = a j
    · rw [ite_eq_left hall]
      refine prod_eq_one fun j _ => ?_
      have hj := hall j
      rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) (x (Fin.castLE hdn j)) with hv | hv <;>
        cases haj : a j <;> simp [hv, haj] at hj ⊢
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨j, hj⟩ := hall
      refine prod_eq_zero (mem_univ j) ?_
      rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) (x (Fin.castLE hdn j)) with hv | hv <;>
        cases haj : a j
      · simp [hv, haj] at hj
      · simp [hv]
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        decide
      · simp [hv, haj] at hj

private theorem shiftedMonomial_not_mem_reedMuller {n d : ℕ} (hdn : d + 1 ≤ n)
    (a : Fin (d + 1) → Bool) :
    ofBoolTable (shiftedMonomial hdn a) ∉ Code.reedMuller (ZMod 2) n d := by
  intro hmem
  have hcoord : ∀ (c : Fin (d + 1) → ZMod 2) (j : Fin (d + 1)),
      (∑ k : Fin (d + 1), c k • (Pi.single (Fin.castLE hdn k) (1 : ZMod 2) : Fin n → ZMod 2))
        (Fin.castLE hdn j) = c j := fun c j => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [sum_eq_single j (fun k _ hkj => by
      have hne : Fin.castLE hdn j ≠ Fin.castLE hdn k :=
        fun h => hkj (Fin.castLE_injective hdn h).symm
      simp [hne]) (by simp)]
    simp
  let v : FlatFrame n (d + 1) :=
    ⟨fun j => Pi.single (Fin.castLE hdn j) 1, fun c hc =>
      funext fun j => (hcoord c j).symm.trans (congrFun hc (Fin.castLE hdn j))⟩
  have h0 := (mem_reedMuller_zmod2_iff_forall_flatSum _).1 hmem 0 v
  let c₀ : Fin (d + 1) → ZMod 2 := fun j => if a j then 1 else 0
  have hsum1 : flatSum (ofBoolTable (shiftedMonomial hdn a)) 0 v.val = 1 := by
    unfold flatSum
    rw [sum_eq_single c₀]
    · simp only [ofBoolTable, shiftedMonomial, zero_add, v, hcoord, decide_eq_true_eq]
      exact ite_eq_left fun j => by cases hj : a j <;> simp [c₀, hj]
    · intro c _ hc
      simp only [ofBoolTable, shiftedMonomial, zero_add, v, hcoord, decide_eq_true_eq]
      refine ite_eq_right fun hall => hc (funext fun j => ?_)
      have hj := hall j
      simp only [c₀]
      rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) (c j) with hw | hw <;> cases haj : a j <;>
        simp [hw, haj] at hj ⊢
    · simp
  exact one_ne_zero (hsum1.symm.trans h0)

private theorem relDistRM_shiftedMonomial {n d : ℕ} (hdn : d + 1 ≤ n) (a : Fin (d + 1) → Bool) :
    (2 : ℝ) ^ (-(d + 1 : ℤ)) ≤ relDistRM n d (ofBoolTable (shiftedMonomial hdn a)) := by
  classical
  let f : (Fin n → ZMod 2) → ZMod 2 := ofBoolTable (shiftedMonomial hdn a)
  have hf_mem1 := shiftedMonomial_mem_reedMuller_succ hdn a
  have hf_not := shiftedMonomial_not_mem_reedMuller hdn a
  have hmd := (minDist_and_kwise_reedMuller_zmod2 (n := n) (d := d + 1) hdn).1
  unfold relDistRM
  have hle : ((2 ^ (n - (d + 1)) : ℕ) : ℝ) ≤
      sInf ((fun g => (hammingDist f g : ℝ)) '' (Code.reedMuller (ZMod 2) n d : Set _)) := by
    refine le_csInf ⟨_, 0, Submodule.zero_mem _, rfl⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    have hg1 : g ∈ Code.reedMuller (ZMod 2) n (d + 1) := by
      obtain ⟨P, hP, rfl⟩ := Code.mem_reedMuller.1 hg
      exact Code.mem_reedMuller.2 ⟨P, hP.trans (Nat.le_succ d), rfl⟩
    have hfg : f ≠ g := fun h => hf_not (by simpa only [f, h] using SetLike.mem_coe.1 hg)
    have hdist : ((2 ^ (n - (d + 1)) : ℕ) : ℕ∞) ≤ hammingDist f g := by
      rw [← hmd]
      exact Code.minDist_le_hammingDist hf_mem1 hg1 hfg
    exact Nat.cast_le.2 (Nat.cast_le.1 hdist)
  have hpow : (2 : ℝ) ^ (-(d + 1 : ℤ)) = ((2 ^ (n - (d + 1)) : ℕ) : ℝ) / 2 ^ n := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ), ← zpow_natCast (2 : ℝ),
      ← zpow_sub₀ (by norm_num)]
    congr 1
    omega
  rw [hpow]
  exact div_le_div_of_nonneg_right hle (by positivity)

private theorem errorProb_true_add_false {ι : Type*} (μ : RandomizedDecisionTree ι Bool)
    (f : ι → Bool) :
    μ.errorProb (fun _ => true) f + μ.errorProb (fun _ => false) f = 1 := by
  rw [RandomizedDecisionTree.errorProb_eq_sum, RandomizedDecisionTree.errorProb_eq_sum,
    Finsupp.sum, Finsupp.sum, ← sum_add_distrib]
  have hterm : ∀ t ∈ μ.weights.support,
      μ.weights t * (if t.eval f = true then (0 : ℝ) else 1) +
      μ.weights t * (if t.eval f = false then (0 : ℝ) else 1) = μ.weights t := fun t _ => by
    cases h : t.eval f <;> simp
  rw [sum_congr rfl hterm]
  exact μ.total

open scoped Classical in
private theorem card_rm_filter_eq {n d : ℕ} (hdn : d ≤ n)
    (S : Finset (Fin n → Bool)) (hS : #S < 2 ^ (d + 1))
    (val : (Fin n → Bool) → Bool) :
    #{g : (Fin n → Bool) → Bool |
        ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d ∧ ∀ x ∈ S, g x = val x} * 2 ^ #S =
      #{g : (Fin n → Bool) → Bool | ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d} := by
  let toVec : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
    { toFun := fun b i => if b i then 1 else 0
      invFun := fun x i => decide (x i = 1)
      left_inv := fun b => funext fun i => by cases hb : b i <;> simp [hb]
      right_inv := fun x => funext fun i => by
        rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) (x i) with h | h <;> simp [h] }
  let toTable : ((Fin n → Bool) → Bool) ≃ ((Fin n → ZMod 2) → ZMod 2) :=
    { toFun := ofBoolTable
      invFun := fun f b => decide (f (toVec b) = 1)
      left_inv := fun g => funext fun b => by
        have h : (fun i => decide (toVec b i = 1)) = b := toVec.left_inv b
        dsimp only [ofBoolTable]
        simp only [h]
        cases g b <;> rfl
      right_inv := fun f => funext fun x => by
        have h : toVec (fun i => decide (x i = 1)) = x := toVec.right_inv x
        dsimp only [ofBoolTable]
        simp only [h]
        rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) (f x) with hf | hf <;> simp [hf] }
  let SZ : Finset (Fin n → ZMod 2) := S.map toVec.toEmbedding
  have hSZcard : #SZ = #S := card_map _
  have hsurj := (minDist_and_kwise_reedMuller_zmod2 hdn).2 SZ (hSZcard ▸ hS)
  let RM := Code.reedMuller (ZMod 2) n d
  let res : RM →ₗ[ZMod 2] (SZ → ZMod 2) :=
    { toFun := fun g x => g.val x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let target : SZ → ZMod 2 := fun x => if val (toVec.symm x.val) then 1 else 0
  have hfib_eq : ∀ y : SZ → ZMod 2,
      #{g : RM | res g = y} = #{g : RM | res g = 0} := by
    intro y
    obtain ⟨g₀, hg₀⟩ := hsurj y
    change res g₀ = y at hg₀
    refine card_nbij (fun g => g - g₀) ?_ ?_ ?_
    · intro g hg
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hg ⊢
      rw [map_sub, hg, hg₀, sub_self]
    · intro g₁ _ g₂ _ h; exact sub_left_inj.1 h
    · intro g hg
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hg
      refine ⟨g + g₀, ?_, add_sub_cancel_right g g₀⟩
      simp only [mem_coe, mem_filter, mem_univ, true_and, map_add, hg, hg₀, zero_add]
  have hRM_card : #{g : RM | res g = target} * 2 ^ #S = Fintype.card RM := by
    rw [hfib_eq target]
    have hsum : ∑ y : SZ → ZMod 2, #{g : RM | res g = y} = Fintype.card RM := by
      rw [← card_univ (α := RM), card_eq_sum_card_fiberwise (f := res) (t := univ)
        (fun _ _ => mem_univ _)]
    rw [← hsum]
    have hconst : ∑ y : SZ → ZMod 2, #{g : RM | res g = y} =
        #{g : RM | res g = 0} * 2 ^ #S := by
      rw [sum_congr rfl fun y _ => hfib_eq y, sum_const, card_univ, Fintype.card_fun,
        ZMod.card, Fintype.card_coe, hSZcard, smul_eq_mul, mul_comm]
    exact hconst.symm
  have hcard1 : #{g : (Fin n → Bool) → Bool |
        ofBoolTable g ∈ RM ∧ ∀ x ∈ S, g x = val x} = #{g : RM | res g = target} := by
    refine (card_nbij (fun g : RM => toTable.symm g.val) ?_ ?_ ?_).symm
    · intro g hg
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hg ⊢
      have htbl : ofBoolTable (toTable.symm g.val) = g.val := toTable.right_inv g.val
      refine ⟨htbl.symm ▸ g.property, fun x hx => ?_⟩
      have hmem : toVec x ∈ SZ := mem_map.2 ⟨x, hx, rfl⟩
      have hres := congrFun hg ⟨toVec x, hmem⟩
      simp only [res, LinearMap.coe_mk, AddHom.coe_mk, target, Equiv.symm_apply_apply] at hres
      simp only [toTable, Equiv.coe_fn_symm_mk, hres]
      cases val x <;> rfl
    · intro g₁ _ g₂ _ hEq
      exact Subtype.ext (toTable.symm.injective hEq)
    · intro g hg
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hg
      refine ⟨⟨ofBoolTable g, hg.1⟩, ?_, toTable.left_inv g⟩
      simp only [mem_coe, mem_filter, mem_univ, true_and]
      funext x
      rcases mem_map.1 x.property with ⟨b, hb, hbx⟩
      simp only [res, LinearMap.coe_mk, AddHom.coe_mk, target, ofBoolTable, ← hbx,
        Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
      have hleft : (fun i => decide (toVec b i = 1)) = b := toVec.left_inv b
      simp only [hleft, hg.2 b hb]
  have hcard2 : #{g : (Fin n → Bool) → Bool | ofBoolTable g ∈ RM} = Fintype.card RM := by
    rw [← card_univ (α := RM)]
    refine (card_nbij (fun g : RM => toTable.symm g.val) ?_ ?_ ?_).symm
    · intro g _
      simp only [mem_coe, mem_filter, mem_univ, true_and]
      have htbl : ofBoolTable (toTable.symm g.val) = g.val := toTable.right_inv g.val
      exact htbl.symm ▸ g.property
    · intro g₁ _ g₂ _ hEq; exact Subtype.ext (toTable.symm.injective hEq)
    · intro g hg
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hg
      exact ⟨⟨ofBoolTable g, hg⟩, mem_univ _, toTable.left_inv g⟩
  rw [hcard1, hcard2]
  exact hRM_card

open scoped Classical in
private theorem card_rm_filter_pos {n d : ℕ} (hdn : d ≤ n)
    (S : Finset (Fin n → Bool)) (hS : #S < 2 ^ (d + 1)) (val : (Fin n → Bool) → Bool) :
    0 < #{g : (Fin n → Bool) → Bool |
      ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d ∧ ∀ x ∈ S, g x = val x} := by
  have hcard := card_rm_filter_eq hdn S hS val
  have h0 : 0 < #{g : (Fin n → Bool) → Bool | ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d} :=
    card_pos.2 ⟨fun _ => false, by
      simp only [mem_filter, mem_univ, true_and]
      have hzero : ofBoolTable (fun _ : Fin n → Bool => false) = 0 := funext fun _ => rfl
      rw [hzero]
      exact Submodule.zero_mem _⟩
  by_contra h0'
  have hz : #{g : (Fin n → Bool) → Bool |
      ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d ∧ ∀ x ∈ S, g x = val x} = 0 := by omega
  rw [hz, zero_mul] at hcard
  omega

private theorem agree_insert_update_iff {n : ℕ} {S : Finset (Fin n → Bool)} {q : Fin n → Bool}
    (hq : q ∉ S) (val : (Fin n → Bool) → Bool) (b : Bool) (f : (Fin n → Bool) → Bool) :
    (∀ x ∈ insert q S, f x = Function.update val q b x) ↔ (∀ x ∈ S, f x = val x) ∧ f q = b := by
  simp only [mem_insert, forall_eq_or_imp, Function.update_self]
  constructor
  · rintro ⟨hqb, hrest⟩
    refine ⟨fun x hx => ?_, hqb⟩
    have hne : x ≠ q := fun h => hq (h ▸ hx)
    simpa only [Function.update_of_ne hne] using hrest x hx
  · rintro ⟨hrest, hqb⟩
    refine ⟨hqb, fun x hx => ?_⟩
    have hne : x ≠ q := fun h => hq (h ▸ hx)
    rw [Function.update_of_ne hne]
    exact hrest x hx

open scoped Classical in
private theorem card_all_filter_half {n : ℕ} {S : Finset (Fin n → Bool)} {q : Fin n → Bool}
    (hq : q ∉ S) (val : (Fin n → Bool) → Bool) (b : Bool) :
    (#{f : (Fin n → Bool) → Bool | ∀ x ∈ S, f x = val x} : ℝ) =
      2 * #{f : (Fin n → Bool) → Bool | ∀ x ∈ insert q S, f x = Function.update val q b x} := by
  have hbij : #{f : (Fin n → Bool) → Bool |
        ∀ x ∈ insert q S, f x = Function.update val q false x} =
      #{f : (Fin n → Bool) → Bool |
        ∀ x ∈ insert q S, f x = Function.update val q true x} := by
    refine card_nbij (fun f => Function.update f q (!f q)) ?_ ?_ ?_
    · intro f hf
      simp only [mem_coe, mem_filter, mem_univ, true_and, agree_insert_update_iff hq] at hf ⊢
      refine ⟨fun x hx => ?_, by simp [hf.2]⟩
      have hne : x ≠ q := fun h => hq (h ▸ hx)
      rw [Function.update_of_ne hne]
      exact hf.1 x hx
    · intro f₁ _ f₂ _ hEq
      funext x
      by_cases hxq : x = q
      · subst hxq
        have hq' := congrFun hEq x
        simp only [Function.update_self, Bool.not_inj_iff] at hq'
        exact hq'
      · simpa only [Function.update_of_ne hxq] using congrFun hEq x
    · intro f hf
      simp only [mem_coe, mem_filter, mem_univ, true_and, agree_insert_update_iff hq] at hf
      refine ⟨Function.update f q (!f q), ?_, ?_⟩
      · simp only [mem_coe, mem_filter, mem_univ, true_and, agree_insert_update_iff hq]
        refine ⟨fun x hx => ?_, by simp [hf.2]⟩
        have hne : x ≠ q := fun h => hq (h ▸ hx)
        rw [Function.update_of_ne hne]
        exact hf.1 x hx
      · funext x
        by_cases hxq : x = q
        · subst hxq
          simp
        · simp [Function.update_of_ne hxq]
  have hsplit : #{f : (Fin n → Bool) → Bool | ∀ x ∈ S, f x = val x} =
      #{f : (Fin n → Bool) → Bool | ∀ x ∈ insert q S, f x = Function.update val q false x} +
      #{f : (Fin n → Bool) → Bool | ∀ x ∈ insert q S, f x = Function.update val q true x} := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext f
      simp only [mem_filter, mem_univ, true_and, mem_union, agree_insert_update_iff hq]
      cases f q <;> simp
    · rw [disjoint_left]
      intro f h1 h2
      simp only [mem_filter, mem_univ, true_and, agree_insert_update_iff hq] at h1 h2
      exact absurd (h1.2.symm.trans h2.2) (by decide)
  cases b <;> exact_mod_cast (by omega : #{f : (Fin n → Bool) → Bool | ∀ x ∈ S, f x = val x} =
    2 * #{f : (Fin n → Bool) → Bool | ∀ x ∈ insert q S, f x = Function.update val q _ x})

open scoped Classical in
private theorem card_filter_split_node {n : ℕ} (P : ((Fin n → Bool) → Bool) → Prop)
    {S : Finset (Fin n → Bool)} {q : Fin n → Bool} (hq : q ∉ S)
    (val : (Fin n → Bool) → Bool) (t₀ t₁ : DecisionTree (Fin n → Bool) Bool) :
    (#{f : (Fin n → Bool) → Bool |
      P f ∧ (∀ x ∈ S, f x = val x) ∧ (DecisionTree.node q t₀ t₁).eval f = true} : ℝ) =
    (#{f : (Fin n → Bool) → Bool |
      P f ∧ (∀ x ∈ insert q S, f x = Function.update val q false x) ∧ t₀.eval f = true} : ℝ) +
    (#{f : (Fin n → Bool) → Bool |
      P f ∧ (∀ x ∈ insert q S, f x = Function.update val q true x) ∧ t₁.eval f = true} : ℝ) := by
  have hnat : #{f : (Fin n → Bool) → Bool |
      P f ∧ (∀ x ∈ S, f x = val x) ∧ (DecisionTree.node q t₀ t₁).eval f = true} =
    #{f : (Fin n → Bool) → Bool |
      P f ∧ (∀ x ∈ insert q S, f x = Function.update val q false x) ∧ t₀.eval f = true} +
    #{f : (Fin n → Bool) → Bool |
      P f ∧ (∀ x ∈ insert q S, f x = Function.update val q true x) ∧ t₁.eval f = true} := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext f
      simp only [mem_filter, mem_univ, true_and, mem_union, DecisionTree.eval_node,
        agree_insert_update_iff hq]
      cases hfq : f q <;> simp [hfq]
    · rw [disjoint_left]
      intro f h1 h2
      simp only [mem_filter, mem_univ, true_and, agree_insert_update_iff hq] at h1 h2
      exact absurd (h1.2.1.2.symm.trans h2.2.1.2) (by decide)
  exact_mod_cast hnat

open scoped Classical in
private theorem decisionTree_unif_eq_rm {n d : ℕ} (hdn : d ≤ n)
    (t : DecisionTree (Fin n → Bool) Bool) :
    ∀ (S : Finset (Fin n → Bool)) (val : (Fin n → Bool) → Bool),
      #S + t.depth < 2 ^ (d + 1) →
      (#{g : (Fin n → Bool) → Bool |
          ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d ∧ (∀ x ∈ S, g x = val x) ∧
            t.eval g = true} : ℝ) /
        #{g : (Fin n → Bool) → Bool |
          ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d ∧ ∀ x ∈ S, g x = val x} =
      (#{f : (Fin n → Bool) → Bool | (∀ x ∈ S, f x = val x) ∧ t.eval f = true} : ℝ) /
        #{f : (Fin n → Bool) → Bool | ∀ x ∈ S, f x = val x} := by
  classical
  induction t with
  | leaf b =>
    intro S val hS
    have hRM_pos : (0 : ℝ) <
        #{g : (Fin n → Bool) → Bool |
          ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d ∧ ∀ x ∈ S, g x = val x} := by
      exact_mod_cast card_rm_filter_pos hdn S (by simpa using hS) val
    have hAll_pos : (0 : ℝ) < #{f : (Fin n → Bool) → Bool | ∀ x ∈ S, f x = val x} := by
      exact_mod_cast card_pos.2 ⟨val, by simp⟩
    cases b
    · simp
    · simp only [DecisionTree.eval_leaf, and_true, div_self hRM_pos.ne', div_self hAll_pos.ne']
  | node q t₀ t₁ ih₀ ih₁ =>
    intro S val hS
    simp only [DecisionTree.depth_node] at hS
    by_cases hq : q ∈ S
    · let t' : DecisionTree (Fin n → Bool) Bool := cond (val q) t₁ t₀
      have heval_eq : ∀ f : (Fin n → Bool) → Bool, (∀ x ∈ S, f x = val x) →
          (DecisionTree.node q t₀ t₁).eval f = t'.eval f := fun f hf => by
        simp only [DecisionTree.eval_node, t', hf q hq]
        cases val q <;> rfl
      have hRM_eq : (univ.filter fun g : (Fin n → Bool) → Bool =>
          ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d ∧ (∀ x ∈ S, g x = val x) ∧
            (DecisionTree.node q t₀ t₁).eval g = true) =
          univ.filter fun g =>
            ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d ∧ (∀ x ∈ S, g x = val x) ∧
              t'.eval g = true :=
        Finset.filter_congr fun g _ =>
          and_congr_right fun _ => and_congr_right fun h2 => by rw [heval_eq g h2]
      have hAll_eq : (univ.filter fun f : (Fin n → Bool) → Bool =>
          (∀ x ∈ S, f x = val x) ∧ (DecisionTree.node q t₀ t₁).eval f = true) =
          univ.filter fun f => (∀ x ∈ S, f x = val x) ∧ t'.eval f = true :=
        Finset.filter_congr fun f _ => and_congr_right fun h1 => by rw [heval_eq f h1]
      rw [hRM_eq, hAll_eq]
      cases hval : val q
      · simpa only [t', hval, Bool.cond_false] using ih₀ S val (by omega)
      · simpa only [t', hval, Bool.cond_true] using ih₁ S val (by omega)
    · let S' := insert q S
      have hS'card : #S' = #S + 1 := card_insert_of_notMem hq
      have hih0 := ih₀ S' (Function.update val q false) (by omega)
      have hih1 := ih₁ S' (Function.update val q true) (by omega)
      have hRM_half : ∀ b : Bool,
          (#{g : (Fin n → Bool) → Bool |
            ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d ∧ ∀ x ∈ S, g x = val x} : ℝ) =
          2 * #{g : (Fin n → Bool) → Bool |
            ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d ∧
              ∀ x ∈ S', g x = Function.update val q b x} := by
        intro b
        have h1 := card_rm_filter_eq hdn S (by omega) val
        have h2 := card_rm_filter_eq hdn S' (by omega) (Function.update val q b)
        rw [hS'card, pow_succ] at h2
        have hmul : #{g : (Fin n → Bool) → Bool |
            ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d ∧ ∀ x ∈ S, g x = val x} * 2 ^ #S =
          (2 * #{g : (Fin n → Bool) → Bool |
            ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d ∧
              ∀ x ∈ S', g x = Function.update val q b x}) * 2 ^ #S := by
          rw [h1, ← h2]
          ring
        exact_mod_cast Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num) _) hmul
      have hRM_split := card_filter_split_node
        (fun g => ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d) hq val t₀ t₁
      have hAll_split :
          (#{f : (Fin n → Bool) → Bool |
            (∀ x ∈ S, f x = val x) ∧ (DecisionTree.node q t₀ t₁).eval f = true} : ℝ) =
          (#{f : (Fin n → Bool) → Bool |
            (∀ x ∈ S', f x = Function.update val q false x) ∧ t₀.eval f = true} : ℝ) +
          (#{f : (Fin n → Bool) → Bool |
            (∀ x ∈ S', f x = Function.update val q true x) ∧ t₁.eval f = true} : ℝ) := by
        simpa only [true_and] using card_filter_split_node (fun _ => True) hq val t₀ t₁
      rw [hRM_split, hAll_split, add_div, add_div]
      congr 1
      · rw [hRM_half false, card_all_filter_half hq val false,
          div_mul_eq_div_div_swap, div_mul_eq_div_div_swap, hih0]
      · rw [hRM_half true, card_all_filter_half hq val true,
          div_mul_eq_div_div_swap, div_mul_eq_div_div_swap, hih1]

open scoped Classical in
private theorem card_rm_le_two_pow_half {n d : ℕ} (h2d : 2 * d + 1 ≤ n) :
    #{g : (Fin n → Bool) → Bool | ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d} ≤
      2 ^ (2 ^ n / 2) := by
  classical
  set N := 2 ^ n
  have hsets_half : #{S : Finset (Fin n) | #S ≤ d} ≤ N / 2 := by
    have hdisj : Disjoint (univ.filter fun S : Finset (Fin n) => #S ≤ d)
        ((univ.filter fun S : Finset (Fin n) => #S ≤ d).image compl) := by
      rw [disjoint_left]
      intro S hS himg
      simp only [mem_filter, mem_univ, true_and, mem_image] at hS himg
      rcases himg with ⟨T, hT, rfl⟩
      rw [card_compl, Fintype.card_fin] at hS
      omega
    have hunion : 2 * #{S : Finset (Fin n) | #S ≤ d} ≤ N := by
      have h1 : #((univ.filter fun S : Finset (Fin n) => #S ≤ d) ∪
          (univ.filter fun S : Finset (Fin n) => #S ≤ d).image compl) ≤ N :=
        (card_le_univ _).trans_eq (by rw [Fintype.card_finset, Fintype.card_fin])
      rw [card_union_of_disjoint hdisj, card_image_of_injective _ compl_injective, ← two_mul] at h1
      exact h1
    omega
  let Slow := univ.filter fun S : Finset (Fin n) => #S ≤ d
  let evalCoeff : (Slow → ZMod 2) → (Fin n → Bool) → Bool :=
    fun c x => decide ((∑ S : Slow, c S * BitString.monomial (ZMod 2) S.val x) = 1)
  have hsub : (univ.filter fun g : (Fin n → Bool) → Bool =>
      ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d) ⊆ univ.image evalCoeff := by
    intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg
    have hld : (fun b => ofBoolTable g (fun i => if b i then 1 else 0)) ∈
        BitString.lowDegree (ZMod 2) (Fin n) d := by
      obtain ⟨P, hP, hPg⟩ := Code.mem_reedMuller.1 hg
      convert BitString.eval_mem_lowDegree P hP using 1
      funext b
      exact (congrFun hPg (fun i => if b i then 1 else 0)).symm
    have hmob := BitString.eq_sum_subsetMobius_smul_monomial
      (fun b : Fin n → Bool => ofBoolTable g (fun i => if b i then 1 else 0))
    have hvanish := BitString.mem_lowDegree_iff_subsetMobius_eq_zero.1 hld
    let coeff : Slow → ZMod 2 := fun S =>
      BitString.subsetMobius (fun T => ofBoolTable g (fun i => if decide (i ∈ T) then 1 else 0))
        S.val
    refine mem_image.2 ⟨coeff, mem_univ _, ?_⟩
    funext x
    have hx := congrFun hmob x
    have hof : ofBoolTable g (fun i => if x i then (1 : ZMod 2) else 0) =
        if g x then 1 else 0 := by
      have h : (fun i => decide ((if x i then (1 : ZMod 2) else 0) = 1)) = x := by
        ext i
        cases x i <;> rfl
      dsimp only [ofBoolTable]
      simp only [h]
    rw [hof] at hx
    have hsum_eq : (∑ S : Slow, coeff S * BitString.monomial (ZMod 2) S.val x) =
        ∑ S : Finset (Fin n),
          BitString.subsetMobius
            (fun T => ofBoolTable g (fun i => if decide (i ∈ T) then 1 else 0)) S *
            BitString.monomial (ZMod 2) S x := by
      rw [Finset.sum_coe_sort Slow (fun S =>
        BitString.subsetMobius
          (fun T => ofBoolTable g (fun i => if decide (i ∈ T) then 1 else 0)) S *
          BitString.monomial (ZMod 2) S x)]
      refine sum_subset (subset_univ Slow) fun S _ hSnot => ?_
      simp only [Slow, mem_filter, mem_univ, true_and, not_le] at hSnot
      simp only [hvanish S hSnot, zero_mul]
    simp only [evalCoeff, hsum_eq]
    have hx' : (if g x then (1 : ZMod 2) else 0) =
        ∑ S : Finset (Fin n),
          BitString.subsetMobius
            (fun T => ofBoolTable g (fun i => if decide (i ∈ T) then 1 else 0)) S *
            BitString.monomial (ZMod 2) S x := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hx
    rw [← hx']
    cases g x <;> rfl
  calc #{g : (Fin n → Bool) → Bool | ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d}
      ≤ #(univ.image evalCoeff) := card_le_card hsub
    _ ≤ #(univ : Finset (Slow → ZMod 2)) := card_image_le
    _ = 2 ^ #Slow := by rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe]
    _ ≤ 2 ^ (N / 2) := Nat.pow_le_pow_right (by norm_num) hsets_half

open scoped Classical in
private theorem card_hammingBall_tenth_mul_le {n : ℕ} (g : (Fin n → Bool) → Bool) :
    #{f : (Fin n → Bool) → Bool | 10 * hammingDist f g < 2 ^ n} * 9 ^ (2 ^ n - 2 ^ n / 10) ≤
      10 ^ (2 ^ n) := by
  classical
  set N := 2 ^ n
  have hsum10 : ∑ f : (Fin n → Bool) → Bool, 9 ^ #{x : Fin n → Bool | f x = g x} = 10 ^ N := by
    have hterm : ∀ f : (Fin n → Bool) → Bool,
        9 ^ #{x : Fin n → Bool | f x = g x} =
        ∏ x : Fin n → Bool, if f x = g x then (9 : ℕ) else 1 := fun f => by
      rw [prod_ite, prod_const_one, mul_one, prod_const]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun x (b : Bool) => if b = g x then (9 : ℕ) else 1)]
    have hinner : ∀ x : Fin n → Bool, (∑ b : Bool, if b = g x then (9 : ℕ) else 1) = 10 := by
      intro x
      cases g x <;> decide
    rw [prod_congr rfl fun x _ => hinner x, prod_const, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  calc #{f : (Fin n → Bool) → Bool | 10 * hammingDist f g < N} * 9 ^ (N - N / 10)
      = ∑ _f ∈ univ.filter (fun f : (Fin n → Bool) → Bool => 10 * hammingDist f g < N),
          9 ^ (N - N / 10) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ f ∈ univ.filter (fun f : (Fin n → Bool) → Bool => 10 * hammingDist f g < N),
          9 ^ #{x : Fin n → Bool | f x = g x} := by
        refine sum_le_sum fun f hf => ?_
        have hlt : 10 * hammingDist f g < N := (mem_filter.1 hf).2
        have hcompl : #{x : Fin n → Bool | f x = g x} + hammingDist f g = N := by
          have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Bool)))
            (fun x => f x = g x)
          simpa only [hammingDist, card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin] using h
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ ∑ f : (Fin n → Bool) → Bool, 9 ^ #{x : Fin n → Bool | f x = g x} :=
        sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = 10 ^ N := hsum10

open scoped Classical in
private theorem close_rm_subset_biUnion {n d : ℕ} :
    (univ.filter fun f : (Fin n → Bool) → Bool => relDistRM n d (ofBoolTable f) < 1 / 10) ⊆
      (univ.filter fun g : (Fin n → Bool) → Bool =>
        ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d).biUnion
        (fun g => univ.filter fun f : (Fin n → Bool) → Bool => 10 * hammingDist f g < 2 ^ n) := by
  classical
  intro f hf
  simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hf ⊢
  let Sdist : Set ℕ :=
    (fun h => hammingDist (ofBoolTable f) h) '' (Code.reedMuller (ZMod 2) n d : Set _)
  have hSne : Sdist.Nonempty := ⟨hammingDist (ofBoolTable f) 0, 0, Submodule.zero_mem _, rfl⟩
  obtain ⟨P, hP, hPmin⟩ := Nat.sInf_mem hSne
  have hdist : relDistRM n d (ofBoolTable f) = (hammingDist (ofBoolTable f) P : ℝ) / 2 ^ n := by
    unfold relDistRM
    congr 1
    refine IsLeast.csInf_eq ⟨⟨P, hP, rfl⟩, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    have hle : hammingDist (ofBoolTable f) P ≤ hammingDist (ofBoolTable f) h := by
      change (fun q => hammingDist (ofBoolTable f) q) P ≤ _
      rw [hPmin]
      exact Nat.sInf_le ⟨h, hh, rfl⟩
    exact Nat.cast_le.2 hle
  let g : (Fin n → Bool) → Bool := fun b => decide (P (fun i => if b i then 1 else 0) = 1)
  have hgtbl : ofBoolTable g = P := by
    funext x
    have hx : (fun i => if decide (x i = 1) = true then (1 : ZMod 2) else 0) = x := by
      ext i
      rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) (x i) with h | h <;> simp [h]
    dsimp only [ofBoolTable, g]
    simp only [hx]
    rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) (P x) with h | h <;> simp [h]
  refine ⟨g, hgtbl.symm ▸ hP, ?_⟩
  have hd_eq : hammingDist f g = hammingDist (ofBoolTable f) P := by
    rw [← hgtbl, hammingDist, hammingDist]
    refine card_nbij (fun b i => if b i then (1 : ZMod 2) else 0) ?_ ?_ ?_
    · intro b hb
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hb ⊢
      have h : (fun i => decide ((if b i then (1 : ZMod 2) else 0) = 1)) = b := by
        ext i
        cases b i <;> rfl
      dsimp only [ofBoolTable]
      simp only [h]
      cases hfb : f b <;> cases hgb : g b <;> simp_all
    · intro b₁ _ b₂ _ hEq
      ext i
      have hi := congrFun hEq i
      cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp_all
    · intro x hx
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hx
      refine ⟨fun i => decide (x i = 1), ?_, by
        ext i
        rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) (x i) with h | h <;> simp [h]⟩
      simp only [mem_coe, mem_filter, mem_univ, true_and]
      intro hEq
      apply hx
      simp only [ofBoolTable, hEq]
  rw [hd_eq]
  rw [hdist, div_lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n) (by norm_num)] at hf
  have hlt_r : ((10 * hammingDist (ofBoolTable f) P : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
    cast_linarith [hf]
  exact Nat.cast_lt.1 hlt_r

private theorem eight_mul_two_pow_half_mul_ten_pow_lt {n : ℕ} (hn6 : 6 ≤ n) :
    8 * (2 ^ (2 ^ n / 2) * 10 ^ (2 ^ n)) < 2 ^ (2 ^ n) * 9 ^ (2 ^ n - 2 ^ n / 10) := by
  set N := 2 ^ n
  have hN_even : 2 * (N / 2) = N := by
    have hN2 : N = 2 * 2 ^ (n - 1) := by
      simp only [N]
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega
  have hsplit : 2 ^ N = 2 ^ (N / 2) * 2 ^ (N / 2) := by
    rw [← pow_add, show N / 2 + N / 2 = N by omega]
  rw [hsplit, show 8 * (2 ^ (N / 2) * 10 ^ N) = 2 ^ (N / 2) * (8 * 10 ^ N) by ring, mul_assoc]
  refine Nat.mul_lt_mul_of_pos_left ?_ (pow_pos (by norm_num) _)
  by_cases hn6eq : n = 6
  · subst hn6eq
    norm_num [N]
  · have hn7 : 7 ≤ n := by omega
    have hN128 : 128 ≤ N :=
      le_trans (by norm_num : 128 = 2 ^ 7).le (Nat.pow_le_pow_right (by norm_num) hn7)
    have h12 : (10 ^ 10) ^ 12 * 8 < (32 * 9 ^ 9) ^ 12 := by norm_num
    have hbase_le : 10 ^ 10 ≤ 32 * 9 ^ 9 := by norm_num
    have hpow10 : (8 * 10 ^ N) ^ 10 < (2 ^ (N / 2) * 9 ^ (N - N / 10)) ^ 10 := by
      have hlhs : (8 * 10 ^ N) ^ 10 =
          ((10 ^ 10) ^ 12 * 8) ^ 10 * (10 ^ 10) ^ (N - 120) := by
        have hsplitN : N = 12 * 10 + (N - 120) := by omega
        calc (8 * 10 ^ N) ^ 10 = 8 ^ 10 * (10 ^ 10) ^ N := by
              rw [mul_pow, ← pow_mul, mul_comm N 10, pow_mul]
          _ = 8 ^ 10 * (10 ^ 10) ^ (12 * 10 + (N - 120)) := by rw [← hsplitN]
          _ = 8 ^ 10 * (((10 ^ 10) ^ 12) ^ 10 * (10 ^ 10) ^ (N - 120)) := by rw [pow_add, pow_mul]
          _ = ((10 ^ 10) ^ 12 * 8) ^ 10 * (10 ^ 10) ^ (N - 120) := by
              rw [mul_pow]
              ring
      have hrhs : (32 * 9 ^ 9) ^ N ≤ (2 ^ (N / 2) * 9 ^ (N - N / 10)) ^ 10 := by
        have h9 : 9 * N ≤ 10 * (N - N / 10) := by omega
        have h2 : 5 * N = N / 2 * 10 := by omega
        calc (32 * 9 ^ 9) ^ N = (2 ^ 5) ^ N * (9 ^ 9) ^ N := by
              rw [mul_pow]
              rfl
          _ = 2 ^ (5 * N) * 9 ^ (9 * N) := by rw [← pow_mul, ← pow_mul]
          _ ≤ 2 ^ (N / 2 * 10) * 9 ^ (10 * (N - N / 10)) := by
              rw [h2]
              exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h9)
          _ = (2 ^ (N / 2) * 9 ^ (N - N / 10)) ^ 10 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 10]
      calc (8 * 10 ^ N) ^ 10
          = ((10 ^ 10) ^ 12 * 8) ^ 10 * (10 ^ 10) ^ (N - 120) := hlhs
        _ < ((32 * 9 ^ 9) ^ 12) ^ 10 * (32 * 9 ^ 9) ^ (N - 120) := by
            refine lt_of_lt_of_le
              (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h12 (by norm_num))
                (pow_pos (by norm_num) _))
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase_le _))
        _ = (32 * 9 ^ 9) ^ N := by
            rw [← pow_mul, ← pow_add, show 12 * 10 + (N - 120) = N by omega]
        _ ≤ (2 ^ (N / 2) * 9 ^ (N - N / 10)) ^ 10 := hrhs
    exact (Nat.pow_lt_pow_iff_left (by norm_num : 10 ≠ 0)).1 hpow10

open scoped Classical in
private theorem card_close_rm_lt {n d : ℕ} (h2d : 2 * d + 1 ≤ n) (hn6 : 6 ≤ n) :
    8 * #{f : (Fin n → Bool) → Bool | relDistRM n d (ofBoolTable f) < 1 / 10} <
      2 ^ (2 ^ n) := by
  classical
  set N := 2 ^ n
  have hclose_mul : #{f : (Fin n → Bool) → Bool | relDistRM n d (ofBoolTable f) < 1 / 10} *
      9 ^ (N - N / 10) ≤ 2 ^ (N / 2) * 10 ^ N := by
    calc #{f : (Fin n → Bool) → Bool | relDistRM n d (ofBoolTable f) < 1 / 10} * 9 ^ (N - N / 10)
        ≤ (∑ g ∈ univ.filter (fun g : (Fin n → Bool) → Bool =>
            ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d),
            #{f : (Fin n → Bool) → Bool | 10 * hammingDist f g < N}) * 9 ^ (N - N / 10) :=
          Nat.mul_le_mul_right _ ((card_le_card close_rm_subset_biUnion).trans card_biUnion_le)
      _ = ∑ g ∈ univ.filter (fun g : (Fin n → Bool) → Bool =>
            ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d),
            #{f : (Fin n → Bool) → Bool | 10 * hammingDist f g < N} * 9 ^ (N - N / 10) := by
          rw [sum_mul]
      _ ≤ ∑ _g ∈ univ.filter (fun g : (Fin n → Bool) → Bool =>
            ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d), 10 ^ N :=
          sum_le_sum fun g _ => card_hammingBall_tenth_mul_le g
      _ = #{g : (Fin n → Bool) → Bool | ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d} * 10 ^ N := by
          rw [sum_const, smul_eq_mul]
      _ ≤ 2 ^ (N / 2) * 10 ^ N := Nat.mul_le_mul_right _ (card_rm_le_two_pow_half h2d)
  have hlt_mul : (8 * #{f : (Fin n → Bool) → Bool | relDistRM n d (ofBoolTable f) < 1 / 10}) *
      9 ^ (N - N / 10) < 2 ^ N * 9 ^ (N - N / 10) := by
    calc (8 * #{f : (Fin n → Bool) → Bool | relDistRM n d (ofBoolTable f) < 1 / 10}) *
          9 ^ (N - N / 10)
        = 8 * (#{f : (Fin n → Bool) → Bool | relDistRM n d (ofBoolTable f) < 1 / 10} *
            9 ^ (N - N / 10)) := by ring
      _ ≤ 8 * (2 ^ (N / 2) * 10 ^ N) := Nat.mul_le_mul_left 8 hclose_mul
      _ < 2 ^ N * 9 ^ (N - N / 10) := eight_mul_two_pow_half_mul_ten_pow_lt hn6
  exact Nat.lt_of_mul_lt_mul_right hlt_mul

private theorem rm_adaptive_query_lower_oneSided {n d : ℕ}
    (μ : RandomizedDecisionTree (Fin n → Bool) Bool) (hdn : d + 1 ≤ n)
    (hcomp : ∀ g, ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d → μ.errorProb (fun _ => true) g = 0)
    (hsound : ∀ f, (2 : ℝ) ^ (-(d + 1 : ℤ)) ≤ relDistRM n d (ofBoolTable f) →
      0 < μ.errorProb (fun _ => true) f) :
    2 ^ (d + 1) ≤ μ.depth := by
  classical
  by_contra hlt
  push Not at hlt
  let f₀ := shiftedMonomial hdn (fun _ => true)
  have hpos := hsound f₀ (relDistRM_shiftedMonomial hdn (fun _ => true))
  have hzero : μ.errorProb (fun _ => true) f₀ = 0 := by
    rw [RandomizedDecisionTree.errorProb_eq_zero_iff]
    intro t ht
    have hcard : #(t.queries f₀) < 2 ^ (d + 1) :=
      (DecisionTree.card_queries_le_depth t f₀).trans_lt
        ((RandomizedDecisionTree.depth_le_depth ht).trans_lt hlt)
    obtain ⟨g, hg⟩ := card_pos.1 (card_rm_filter_pos (by omega : d ≤ n) (t.queries f₀) hcard f₀)
    simp only [mem_filter, mem_univ, true_and] at hg
    have htg : t.eval g = true :=
      RandomizedDecisionTree.errorProb_eq_zero_iff.1 (hcomp g hg.1) t ht
    rw [← DecisionTree.eval_eq_of_forall_mem_queries t hg.2, htg]
  linarith

private theorem rm_adaptive_query_lower_twoSided {n d : ℕ}
    (μ : RandomizedDecisionTree (Fin n → Bool) Bool) (hdn : d + 1 ≤ n)
    (hcomp : ∀ g, ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d →
      μ.errorProb (fun _ => true) g ≤ 1 / 3)
    (hsound : ∀ f, (2 : ℝ) ^ (-(d + 1 : ℤ)) ≤ relDistRM n d (ofBoolTable f) →
      μ.errorProb (fun _ => false) f ≤ 1 / 3) :
    2 ^ (d + 1) ≤ 3 * μ.depth := by
  classical
  let g₀ : (Fin n → Bool) → Bool := fun _ => false
  have hg₀_mem : ofBoolTable g₀ ∈ Code.reedMuller (ZMod 2) n d := by
    have hzero : ofBoolTable g₀ = 0 := funext fun _ => rfl
    rw [hzero]
    exact Submodule.zero_mem _
  have hacc_g₀ : (2 / 3 : ℝ) ≤ μ.errorProb (fun _ => false) g₀ := by
    linarith [errorProb_true_add_false μ g₀, hcomp g₀ hg₀_mem]
  have hacc_fa : ∀ a : Fin (d + 1) → Bool,
      μ.errorProb (fun _ => false) (shiftedMonomial hdn a) ≤ 1 / 3 := fun a =>
    hsound (shiftedMonomial hdn a) (relDistRM_shiftedMonomial hdn a)
  let proj : (Fin n → Bool) → Fin (d + 1) → Bool := fun x j => x (Fin.castLE hdn j)
  have hdiff_t : ∀ t ∈ μ.weights.support,
      (∑ a : Fin (d + 1) → Bool,
        ((if t.eval g₀ = false then (0 : ℝ) else 1) -
         (if t.eval (shiftedMonomial hdn a) = false then (0 : ℝ) else 1))) ≤
      (μ.depth : ℝ) := by
    intro t ht
    let bad : Finset (Fin (d + 1) → Bool) := (t.queries g₀).image proj
    have hterm : ∀ a : Fin (d + 1) → Bool,
        ((if t.eval g₀ = false then (0 : ℝ) else 1) -
         (if t.eval (shiftedMonomial hdn a) = false then (0 : ℝ) else 1)) ≤
        if a ∈ bad then 1 else 0 := by
      intro a
      by_cases ha : a ∈ bad
      · rw [ite_eq_left ha]
        cases t.eval g₀ <;> cases t.eval (shiftedMonomial hdn a) <;> norm_num
      · rw [ite_eq_right ha]
        have hagree : ∀ x ∈ t.queries g₀, shiftedMonomial hdn a x = g₀ x := by
          intro x hx
          simp only [shiftedMonomial, g₀, decide_eq_false_iff_not]
          intro hall
          exact ha (mem_image.2 ⟨x, hx, funext hall⟩)
        rw [DecisionTree.eval_eq_of_forall_mem_queries t hagree, sub_self]
    calc ∑ a : Fin (d + 1) → Bool,
          ((if t.eval g₀ = false then (0 : ℝ) else 1) -
           (if t.eval (shiftedMonomial hdn a) = false then (0 : ℝ) else 1))
        ≤ ∑ a : Fin (d + 1) → Bool, if a ∈ bad then (1 : ℝ) else 0 :=
          sum_le_sum fun a _ => hterm a
      _ = (#bad : ℝ) := by simp
      _ ≤ (#(t.queries g₀) : ℝ) := by exact_mod_cast card_image_le
      _ ≤ (t.depth : ℝ) := by exact_mod_cast DecisionTree.card_queries_le_depth t g₀
      _ ≤ (μ.depth : ℝ) := by exact_mod_cast RandomizedDecisionTree.depth_le_depth ht
  have havg : (2 : ℝ) ^ (d + 1) * (1 / 3 : ℝ) ≤ (μ.depth : ℝ) := by
    have hsum_ge : (2 : ℝ) ^ (d + 1) * (1 / 3 : ℝ) ≤
        ∑ a : Fin (d + 1) → Bool,
          (μ.errorProb (fun _ => false) g₀ -
            μ.errorProb (fun _ => false) (shiftedMonomial hdn a)) := by
      calc (2 : ℝ) ^ (d + 1) * (1 / 3 : ℝ)
          = ∑ _a : Fin (d + 1) → Bool, (1 / 3 : ℝ) := by
            rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
              nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ ∑ a : Fin (d + 1) → Bool,
              (μ.errorProb (fun _ => false) g₀ -
                μ.errorProb (fun _ => false) (shiftedMonomial hdn a)) :=
            sum_le_sum fun a _ => by linarith [hacc_fa a]
    have hsum_le : (∑ a : Fin (d + 1) → Bool,
          (μ.errorProb (fun _ => false) g₀ -
            μ.errorProb (fun _ => false) (shiftedMonomial hdn a))) ≤ (μ.depth : ℝ) := by
      simp only [RandomizedDecisionTree.errorProb_eq_sum, Finsupp.sum, ← sum_sub_distrib, ← mul_sub]
      rw [sum_comm]
      calc ∑ t ∈ μ.weights.support, ∑ a : Fin (d + 1) → Bool,
            μ.weights t * ((if t.eval g₀ = false then (0 : ℝ) else 1) -
              (if t.eval (shiftedMonomial hdn a) = false then (0 : ℝ) else 1))
          = ∑ t ∈ μ.weights.support, μ.weights t *
              ∑ a : Fin (d + 1) → Bool,
                ((if t.eval g₀ = false then (0 : ℝ) else 1) -
                  (if t.eval (shiftedMonomial hdn a) = false then (0 : ℝ) else 1)) :=
            sum_congr rfl fun t _ => (mul_sum _ _ _).symm
        _ ≤ ∑ t ∈ μ.weights.support, μ.weights t * (μ.depth : ℝ) :=
            sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hdiff_t t ht) (μ.weights_nonneg t)
        _ = (μ.depth : ℝ) := by
            rw [← sum_mul]
            change μ.weights.sum (fun _ r => r) * (μ.depth : ℝ) = (μ.depth : ℝ)
            rw [μ.total, one_mul]
    exact hsum_ge.trans hsum_le
  have hmul3 : ((2 ^ (d + 1) : ℕ) : ℝ) ≤ ((3 * μ.depth : ℕ) : ℝ) := by cast_linarith [havg]
  exact Nat.cast_le.1 hmul3

open scoped Classical in
private theorem avg_errorProb_rm_eq_univ {n d : ℕ} (hdn : d ≤ n)
    (μ : RandomizedDecisionTree (Fin n → Bool) Bool) (hlt : μ.depth < 2 ^ (d + 1)) :
    let RMset : Finset ((Fin n → Bool) → Bool) :=
      univ.filter fun g => ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d
    (∑ g ∈ RMset, μ.errorProb (fun _ => false) g) / (#RMset : ℝ) =
      (∑ f : (Fin n → Bool) → Bool, μ.errorProb (fun _ => false) f) / (2 : ℝ) ^ (2 ^ n) := by
  classical
  intro RMset
  have hAll_card : (Fintype.card ((Fin n → Bool) → Bool) : ℝ) = (2 : ℝ) ^ (2 ^ n) := by
    simp [Fintype.card_fin]
  simp only [RandomizedDecisionTree.errorProb_eq_sum, Finsupp.sum]
  rw [sum_comm, sum_comm (s := univ), Finset.sum_div, Finset.sum_div]
  refine sum_congr rfl fun t ht => ?_
  rw [← mul_sum, ← mul_sum, mul_div_assoc, mul_div_assoc]
  congr 1
  have hdt := decisionTree_unif_eq_rm hdn t ∅ (fun _ => false)
    (by simpa using (RandomizedDecisionTree.depth_le_depth ht).trans_lt hlt)
  have hsum_true : ∀ A : Finset ((Fin n → Bool) → Bool),
      (∑ f ∈ A, if t.eval f = false then (0 : ℝ) else 1) =
        (#(A.filter fun f => t.eval f = true) : ℝ) := fun A => by
    have h1 : ∀ f : (Fin n → Bool) → Bool,
        (if t.eval f = false then (0 : ℝ) else 1) = if t.eval f = true then 1 else 0 := fun f => by
      cases t.eval f <;> simp
    simp_rw [h1]
    rw [sum_boole]
  have hL_num : (∑ g ∈ RMset, if t.eval g = false then (0 : ℝ) else 1) =
      (#{g : (Fin n → Bool) → Bool |
        ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d ∧
          (∀ x ∈ (∅ : Finset (Fin n → Bool)), g x = false) ∧ t.eval g = true} : ℝ) := by
    rw [hsum_true]
    exact congrArg (Nat.cast : ℕ → ℝ) (congrArg card (by ext g; simp [RMset]))
  have hL_den : (#RMset : ℝ) =
      (#{g : (Fin n → Bool) → Bool |
        ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d ∧
          ∀ x ∈ (∅ : Finset (Fin n → Bool)), g x = false} : ℝ) :=
    congrArg (Nat.cast : ℕ → ℝ) (congrArg card (by ext g; simp [RMset]))
  have hR_num : (∑ f : (Fin n → Bool) → Bool, if t.eval f = false then (0 : ℝ) else 1) =
      (#{f : (Fin n → Bool) → Bool |
        (∀ x ∈ (∅ : Finset (Fin n → Bool)), f x = false) ∧ t.eval f = true} : ℝ) := by
    rw [hsum_true]
    exact congrArg (Nat.cast : ℕ → ℝ) (congrArg card (by ext f; simp))
  have hR_den : (2 : ℝ) ^ (2 ^ n) =
      (#{f : (Fin n → Bool) → Bool |
        ∀ x ∈ (∅ : Finset (Fin n → Bool)), f x = false} : ℝ) := by
    rw [← hAll_card, ← card_univ]
    exact congrArg (Nat.cast : ℕ → ℝ) (congrArg card (by ext f; simp))
  rw [hL_num, hL_den, hR_num, hR_den]
  exact hdt

private theorem rm_adaptive_query_lower_constProx {n d : ℕ}
    (μ : RandomizedDecisionTree (Fin n → Bool) Bool) (h2d : 2 * d + 1 ≤ n) (hn6 : 6 ≤ n)
    (hcomp : ∀ g, ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d →
      μ.errorProb (fun _ => true) g ≤ 1 / 3)
    (hsound : ∀ f, (1 / 10 : ℝ) ≤ relDistRM n d (ofBoolTable f) →
      μ.errorProb (fun _ => false) f ≤ 1 / 3) :
    2 ^ (d + 1) ≤ μ.depth := by
  classical
  by_contra hlt
  push Not at hlt
  let RMset : Finset ((Fin n → Bool) → Bool) :=
    univ.filter fun g => ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d
  have hRM_pos : (0 : ℝ) < (#RMset : ℝ) := by
    exact_mod_cast card_pos.2 ⟨fun _ => false, by
      simp only [RMset, mem_filter, mem_univ, true_and]
      have hzero : ofBoolTable (fun _ : Fin n → Bool => false) = 0 := funext fun _ => rfl
      rw [hzero]
      exact Submodule.zero_mem _⟩
  have hAll_card : (Fintype.card ((Fin n → Bool) → Bool) : ℝ) = (2 : ℝ) ^ (2 ^ n) := by
    simp [Fintype.card_fin]
  have hAll_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
  have hexp_eq := avg_errorProb_rm_eq_univ (by omega : d ≤ n) μ hlt
  have hRM_ge : (2 / 3 : ℝ) ≤ (∑ g ∈ RMset, μ.errorProb (fun _ => false) g) / (#RMset : ℝ) := by
    rw [le_div_iff₀ hRM_pos]
    calc (2 / 3 : ℝ) * (#RMset : ℝ)
        = ∑ _g ∈ RMset, (2 / 3 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ g ∈ RMset, μ.errorProb (fun _ => false) g :=
          sum_le_sum fun g hg => by
            linarith [errorProb_true_add_false μ g, hcomp g (mem_filter.1 hg).2]
  let Close : Finset ((Fin n → Bool) → Bool) :=
    univ.filter fun f => relDistRM n d (ofBoolTable f) < 1 / 10
  have hAll_le : (∑ f : (Fin n → Bool) → Bool, μ.errorProb (fun _ => false) f) /
      (2 : ℝ) ^ (2 ^ n) < 1 / 3 + 1 / 8 := by
    have hsum_le : (∑ f : (Fin n → Bool) → Bool, μ.errorProb (fun _ => false) f) ≤
        (#Close : ℝ) + (1 / 3 : ℝ) * (2 : ℝ) ^ (2 ^ n) := by
      rw [← sum_filter_add_sum_filter_not univ (fun f : (Fin n → Bool) → Bool =>
        relDistRM n d (ofBoolTable f) < 1 / 10)]
      have h1 : (∑ f ∈ Close, μ.errorProb (fun _ => false) f) ≤ (#Close : ℝ) :=
        (sum_le_sum fun _ _ => RandomizedDecisionTree.errorProb_le_one).trans_eq (by simp)
      have h2 : (∑ f ∈ univ.filter (fun f : (Fin n → Bool) → Bool =>
            ¬ relDistRM n d (ofBoolTable f) < 1 / 10), μ.errorProb (fun _ => false) f) ≤
          (1 / 3 : ℝ) * (2 : ℝ) ^ (2 ^ n) := by
        calc _ ≤ ∑ _f ∈ univ.filter (fun f : (Fin n → Bool) → Bool =>
              ¬ relDistRM n d (ofBoolTable f) < 1 / 10), (1 / 3 : ℝ) :=
              sum_le_sum fun f hf => hsound f (not_lt.1 (mem_filter.1 hf).2)
          _ = (#(univ.filter fun f : (Fin n → Bool) → Bool =>
              ¬ relDistRM n d (ofBoolTable f) < 1 / 10) : ℝ) * (1 / 3 : ℝ) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ (2 ^ n) * (1 / 3 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
              rw [← hAll_card]
              exact_mod_cast card_le_univ _
          _ = (1 / 3 : ℝ) * (2 : ℝ) ^ (2 ^ n) := mul_comm _ _
      exact add_le_add h1 h2
    have hClose_lt : (#Close : ℝ) / (2 : ℝ) ^ (2 ^ n) < 1 / 8 := by
      rw [div_lt_div_iff₀ hAll_pos (by norm_num)]
      cast_linarith [card_close_rm_lt h2d hn6]
    calc (∑ f : (Fin n → Bool) → Bool, μ.errorProb (fun _ => false) f) / (2 : ℝ) ^ (2 ^ n)
        ≤ ((#Close : ℝ) + (1 / 3 : ℝ) * (2 : ℝ) ^ (2 ^ n)) / (2 : ℝ) ^ (2 ^ n) :=
          div_le_div_of_nonneg_right hsum_le hAll_pos.le
      _ = (#Close : ℝ) / (2 : ℝ) ^ (2 ^ n) + 1 / 3 := by
          rw [add_div, mul_div_cancel_right₀ _ hAll_pos.ne']
      _ < 1 / 3 + 1 / 8 := by linarith
  linarith

/-- Scoped full-table formalization of the degree-dependent `2 ^ (d + 1)` adaptive query lower
bounds for `RM(n, d)` ([AlonKaufmanKrivelevichLitsynRon2005], §4.1, Theorem 2 and Corollary 8,
printed p. 9; Corollary 8 uses the shortened-code model and includes a `1 / ε` factor). -/
theorem rm_adaptive_query_lower {n d : ℕ}
    (μ : RandomizedDecisionTree (Fin n → Bool) Bool) :
    (d + 1 ≤ n →
      (∀ g, ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d → μ.errorProb (fun _ => true) g = 0) →
      (∀ f, (2 : ℝ) ^ (-(d + 1 : ℤ)) ≤ relDistRM n d (ofBoolTable f) →
        0 < μ.errorProb (fun _ => true) f) →
      2 ^ (d + 1) ≤ μ.depth) ∧
    (d + 1 ≤ n →
      (∀ g, ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d → μ.errorProb (fun _ => true) g ≤ 1 / 3) →
      (∀ f, (2 : ℝ) ^ (-(d + 1 : ℤ)) ≤ relDistRM n d (ofBoolTable f) →
        μ.errorProb (fun _ => false) f ≤ 1 / 3) →
      2 ^ (d + 1) ≤ 3 * μ.depth) ∧
    (2 * d + 1 ≤ n → 6 ≤ n →
      (∀ g, ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d → μ.errorProb (fun _ => true) g ≤ 1 / 3) →
      (∀ f, (1 / 10 : ℝ) ≤ relDistRM n d (ofBoolTable f) →
        μ.errorProb (fun _ => false) f ≤ 1 / 3) →
      2 ^ (d + 1) ≤ μ.depth) :=
  ⟨rm_adaptive_query_lower_oneSided μ, rm_adaptive_query_lower_twoSided μ,
    rm_adaptive_query_lower_constProx μ⟩

end Cslib.PropertyTesting.ReedMuller
