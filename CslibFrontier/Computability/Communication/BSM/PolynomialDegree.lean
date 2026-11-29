/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Polynomials of Bounded Degree in Simultaneous-Messages Communication

This module formalizes degree bounds for two-party simultaneous-messages protocols whose referee
evaluates a multivariate polynomial over a commutative ring `R` (or field `F`), establishing the
universal upper bound `d(n, m) ≤ 12 n / log₂(m / n)`, the Equality lower bound
`n / log₂(m + 1) ≤ d_EQ(n, m)`, and the tight `Θ(n / log₂ n)` characterization for polynomial
message lengths `m = ⌊n^C⌋` (`C > 1`).

## Main definitions

* `PolyBSMProtocol`: two-party simultaneous-messages protocol with `m`-bit messages and a
  degree-`≤ d` referee polynomial over `R`.
* `polyBSMDeg`: minimum referee degree `d_f(n, m)` for a Boolean function `f`.
* `maxPolyBSMDeg`: worst-case referee degree `d(n, m)` over all `f : {0,1}^n × {0,1}^n → {0,1}`.
* `eqFun`: `n`-bit equality function.

## Main results

* `maxPolyBSMDeg_le_twelve_mul_div_logb`: for `1 ≤ n < m < 2^n`,
  `d(n, m) ≤ 12 * n / log₂(m / n)`.
* `div_logb_le_polyBSMDeg_eqFun`: for `1 ≤ n` and `1 ≤ m`,
  `n / log₂(m + 1) ≤ d_EQ(n, m)` over any field `F`.
* `maxPolyBSMDeg_poly_isTheta`: for every `C > 1`, `d(n, ⌊n^C⌋) = Θ(n / log₂ n)`.
-/

public section

namespace Cslib.Communication.BSM

open MvPolynomial

/-- Boolean-to-ring indicator `0` / `1`. -/
@[expose] def boolToRing (R : Type*) [Zero R] [One R] (b : Bool) : R :=
  if b then 1 else 0

/-- A polynomial BSM protocol over `R` for `f : (Fin n → Bool) → (Fin n → Bool) → Bool`, where
Alice and Bob each send `m` bits and Carol evaluates a polynomial of total degree at most `d`. -/
structure PolyBSMProtocol (R : Type*) [CommSemiring R] {n : ℕ} (m d : ℕ)
    (f : (Fin n → Bool) → (Fin n → Bool) → Bool) where
  /-- Alice's `m`-bit message. -/
  alice : (Fin n → Bool) → (Fin m → Bool)
  /-- Bob's `m`-bit message. -/
  bob : (Fin n → Bool) → (Fin m → Bool)
  /-- Carol's polynomial over `R` on `m + m` variables. -/
  carol : MvPolynomial (Fin m ⊕ Fin m) R
  /-- Degree bound on Carol's polynomial. -/
  deg_le : carol.totalDegree ≤ d
  /-- Correctness on all Boolean inputs. -/
  correct : ∀ x y : Fin n → Bool,
    MvPolynomial.eval
      (Sum.elim (fun i => boolToRing R (alice x i)) (fun j => boolToRing R (bob y j)))
      carol = boolToRing R (f x y)

/-- `d_f(n, m)`: minimum total degree of Carol in an `m`-bit polynomial BSM protocol for `f`. -/
noncomputable def polyBSMDeg (R : Type*) [CommSemiring R] {n : ℕ} (m : ℕ)
    (f : (Fin n → Bool) → (Fin n → Bool) → Bool) : ℕ :=
  sInf {d : ℕ | Nonempty (PolyBSMProtocol R m d f)}

/-- `d(n, m)`: worst-case polynomial BSM degree over all Boolean functions on `2n` bits. -/
noncomputable def maxPolyBSMDeg (R : Type*) [CommSemiring R] (n m : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ f : (Fin n → Bool) → (Fin n → Bool) → Bool, polyBSMDeg R m f = d}

/-- The `n`-bit equality function `EQ_n(x, y)`. -/
@[expose] def eqFun (n : ℕ) (x y : Fin n → Bool) : Bool :=
  decide (x = y)

/-! ### Universal Degree Upper Bound -/

section UpperBound

variable {R : Type*} [CommRing R]

private lemma card_nonempty_finset_fin (t : ℕ) :
    Fintype.card {S : Finset (Fin t) // S.Nonempty} = 2 ^ t - 1 := by
  classical
  have heq : Fintype.card {S : Finset (Fin t) // S.Nonempty} =
      Fintype.card {S : Finset (Fin t) // S ≠ ∅} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.ne_empty_iff_nonempty.symm)
  have h1 : Fintype.card {S : Finset (Fin t) // S = ∅} = 1 := Fintype.card_unique
  rw [heq, Fintype.card_subtype_compl, h1, Fintype.card_finset, Fintype.card_fin]

/-- Block-monomial degree reduction: splitting `Fin n` into `q = (n + t - 1) / t` blocks of size at
most `t` yields a polynomial BSM protocol of message length `q * (2^t - 1)` and degree `2 * q`. -/
private lemma exists_polyBSMProtocol_block {n t m : ℕ} (ht : 1 ≤ t)
    (hm : ((n + t - 1) / t) * (2 ^ t - 1) ≤ m)
    (f : (Fin n → Bool) → (Fin n → Bool) → Bool) :
    Nonempty (PolyBSMProtocol R m (2 * ((n + t - 1) / t)) f) := by
  classical
  let q := (n + t - 1) / t
  have hqt : n ≤ q * t := by
    have h1 : n + t - 1 < (q + 1) * t := by
      have := Nat.lt_mul_div_succ (n + t - 1) (by omega : 0 < t)
      simpa [q, Nat.mul_comm] using this
    have h2 : (q + 1) * t = q * t + t := by ring
    omega
  let NonemptySub := {S : Finset (Fin t) // S.Nonempty}
  let subEquiv : NonemptySub ≃ Fin (2 ^ t - 1) :=
    Fintype.equivFinOfCardEq (card_nonempty_finset_fin t)
  let pairEquiv : Fin q × NonemptySub ≃ Fin (q * (2 ^ t - 1)) :=
    (Equiv.prodCongr (Equiv.refl (Fin q)) subEquiv).trans finProdFinEquiv
  let msgIdx : Fin q × NonemptySub ↪ Fin m :=
    pairEquiv.toEmbedding.trans (Fin.castLEEmb hm)
  let coordVal (x : Fin n → Bool) (r : Fin q) (j : Fin t) : Bool :=
    if h : r.val * t + j.val < n then x ⟨r.val * t + j.val, h⟩ else false
  let evalBlock (x : Fin n → Bool) (r : Fin q) (S : NonemptySub) : Bool :=
    S.val.fold (· && ·) true (coordVal x r)
  let encode (x : Fin n → Bool) : Fin m → Bool := fun idx =>
    if h : ∃ p : Fin q × NonemptySub, msgIdx p = idx then
      let p := Classical.choose h
      evalBlock x p.fst p.snd
    else false
  have hencode : ∀ x (r : Fin q) (S : NonemptySub),
      encode x (msgIdx (r, S)) = evalBlock x r S := by
    intro x r S
    have hex : ∃ p : Fin q × NonemptySub, msgIdx p = msgIdx (r, S) := ⟨(r, S), rfl⟩
    simp only [encode, dite_eq_left hex]
    have heq : Classical.choose hex = (r, S) := msgIdx.injective (Classical.choose_spec hex)
    rw [heq]
  have hevalBlock_ring : ∀ x (r : Fin q) (S : NonemptySub),
      boolToRing R (evalBlock x r S) = ∏ j ∈ S.val, boolToRing R (coordVal x r j) := by
    intro x r S
    have hfold : ∀ (U : Finset (Fin t)) (g : Fin t → Bool),
        boolToRing R (U.fold (· && ·) true g) = ∏ j ∈ U, boolToRing R (g j) := by
      intro U g
      induction U using Finset.induction_on with
      | empty => simp [boolToRing]
      | insert a U ha ih =>
        rw [Finset.fold_insert ha, Finset.prod_insert ha, ← ih]
        cases g a <;> cases U.fold (· && ·) true g <;> simp [boolToRing]
    exact hfold S.val (coordVal x r)
  let c1 (a : Fin n → Bool) (r : Fin q) (j : Fin t) : R :=
    if h : r.val * t + j.val < n then if a ⟨r.val * t + j.val, h⟩ then 1 else -1 else 0
  let c0 (a : Fin n → Bool) (r : Fin q) (j : Fin t) : R :=
    if h : r.val * t + j.val < n then if a ⟨r.val * t + j.val, h⟩ then 0 else 1 else 1
  let blockPoly (side : Fin m → Fin m ⊕ Fin m) (a : Fin n → Bool) (r : Fin q) :
      MvPolynomial (Fin m ⊕ Fin m) R :=
    ∑ S : Finset (Fin t),
      let coeffS : R := (∏ j ∈ S, c1 a r j) * (∏ j ∈ Sᶜ, c0 a r j)
      if hne : S.Nonempty then
        MvPolynomial.C coeffS * MvPolynomial.X (side (msgIdx (r, ⟨S, hne⟩)))
      else
        MvPolynomial.C coeffS
  have hblock_deg : ∀ side a r, (blockPoly side a r).totalDegree ≤ 1 := by
    intro side a r
    refine MvPolynomial.totalDegree_finsetSum_le fun S _ => ?_
    dsimp only
    split_ifs with hne
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      by_cases hnt : Nontrivial R
      · exact (MvPolynomial.totalDegree_X _).le
      · rw [not_nontrivial_iff_subsingleton] at hnt
        rw [Subsingleton.elim (MvPolynomial.X _ : MvPolynomial (Fin m ⊕ Fin m) R) 0]
        simp
    · rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le 1
  have hblock_eval : ∀ (side : Fin m → Fin m ⊕ Fin m) (env : Fin m ⊕ Fin m → R)
      (a x : Fin n → Bool) (r : Fin q),
      (∀ idx, env (side idx) = boolToRing R (encode x idx)) →
      MvPolynomial.eval env (blockPoly side a r) =
        ∏ j : Fin t,
          if h : r.val * t + j.val < n then
            boolToRing R (decide (x ⟨r.val * t + j.val, h⟩ = a ⟨r.val * t + j.val, h⟩))
          else 1 := by
    intro side env a x r henv
    dsimp only [blockPoly]
    rw [map_sum]
    have hterm : ∀ S : Finset (Fin t),
        MvPolynomial.eval env
          (if hne : S.Nonempty then
            MvPolynomial.C ((∏ j ∈ S, c1 a r j) * (∏ j ∈ Sᶜ, c0 a r j)) *
              MvPolynomial.X (side (msgIdx (r, ⟨S, hne⟩)))
          else
            MvPolynomial.C ((∏ j ∈ S, c1 a r j) * (∏ j ∈ Sᶜ, c0 a r j))) =
        (∏ j ∈ S, (c1 a r j * boolToRing R (coordVal x r j))) * (∏ j ∈ Sᶜ, c0 a r j) := by
      intro S
      split_ifs with hne
      · simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, henv, hencode,
          hevalBlock_ring, Finset.prod_mul_distrib]
        ring
      · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        simp [hSe]
    simp_rw [hterm]
    have hprod_add :
        (∏ j : Fin t, (c1 a r j * boolToRing R (coordVal x r j) + c0 a r j)) =
        ∑ S : Finset (Fin t),
          (∏ j ∈ S, (c1 a r j * boolToRing R (coordVal x r j))) * (∏ j ∈ Sᶜ, c0 a r j) :=
      Fintype.prod_add _ _
    rw [← hprod_add]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [c1, c0, coordVal]
    split_ifs with hlt ha
    · cases x ⟨r.val * t + j.val, hlt⟩ <;> simp [boolToRing, ha]
    · cases x ⟨r.val * t + j.val, hlt⟩ <;> simp [boolToRing, ha]
    · simp
  let sidePoly (side : Fin m → Fin m ⊕ Fin m) (a : Fin n → Bool) :
      MvPolynomial (Fin m ⊕ Fin m) R :=
    ∏ r : Fin q, blockPoly side a r
  have hside_deg : ∀ side a, (sidePoly side a).totalDegree ≤ q := by
    intro side a
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ r : Fin q, (blockPoly side a r).totalDegree
        ≤ ∑ _r : Fin q, 1 := Finset.sum_le_sum fun r _ => hblock_deg side a r
      _ = q := by simp
  have hside_eval : ∀ (side : Fin m → Fin m ⊕ Fin m) (env : Fin m ⊕ Fin m → R)
      (a x : Fin n → Bool),
      (∀ idx, env (side idx) = boolToRing R (encode x idx)) →
      MvPolynomial.eval env (sidePoly side a) = boolToRing R (decide (x = a)) := by
    intro side env a x henv
    dsimp only [sidePoly]
    rw [map_prod]
    simp_rw [hblock_eval side env a x _ henv]
    by_cases hxa : x = a
    · subst hxa
      simp [boolToRing]
    · simp only [hxa, decide_false, boolToRing, Bool.false_eq_true, ↓reduceIte]
      have hdiff : ∃ i : Fin n, x i ≠ a i := by
        by_contra hall
        push Not at hall
        exact hxa (funext hall)
      obtain ⟨i, hi⟩ := hdiff
      have hr : i.val / t < q := by
        have hlt : i.val < q * t := lt_of_lt_of_le i.isLt hqt
        exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hlt)
      have hj : i.val % t < t := Nat.mod_lt _ (by omega)
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨i.val / t, hr⟩) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨i.val % t, hj⟩) ?_
      have hidx : (i.val / t) * t + i.val % t = i.val := by
        have := Nat.div_add_mod i.val t
        have hcomm : (i.val / t) * t = t * (i.val / t) := Nat.mul_comm _ _
        omega
      have hlt : (i.val / t) * t + i.val % t < n := by omega
      rw [dite_eq_left hlt]
      have hfin : (⟨(i.val / t) * t + i.val % t, hlt⟩ : Fin n) = i := Fin.ext hidx
      rw [hfin]
      simp [hi]
  let carol : MvPolynomial (Fin m ⊕ Fin m) R :=
    ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
      MvPolynomial.C (boolToRing R (f a b)) * (sidePoly Sum.inl a * sidePoly Sum.inr b)
  refine ⟨⟨encode, encode, carol, ?_, ?_⟩⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun a _ => ?_
    refine MvPolynomial.totalDegree_finsetSum_le fun b _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := hside_deg Sum.inl a
    have h2 := hside_deg Sum.inr b
    omega
  · intro x y
    let env : Fin m ⊕ Fin m → R :=
      Sum.elim (fun i => boolToRing R (encode x i)) (fun j => boolToRing R (encode y j))
    dsimp only [carol]
    simp only [map_sum, map_mul, MvPolynomial.eval_C]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · rw [hside_eval Sum.inl env x x (fun _ => rfl),
          hside_eval Sum.inr env y y (fun _ => rfl)]
        simp [boolToRing]
      · intro b _ hby
        rw [hside_eval Sum.inr env b y (fun _ => rfl)]
        simp [Ne.symm hby, boolToRing]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ hax
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [hside_eval Sum.inl env a x (fun _ => rfl)]
      simp [Ne.symm hax, boolToRing]
    · intro h; exact (h (Finset.mem_univ _)).elim

end UpperBound

/-- **Universal degree-reduction upper bound**:
Over any commutative ring `R`, for all `1 ≤ n` and `n < m < 2^n`,
`d(n, m) ≤ 12 * n / log₂(m / n)` (in particular `d(n, m) = O(n / log₂(m / n))`). -/
theorem maxPolyBSMDeg_le_twelve_mul_div_logb (R : Type*) [CommRing R]
    {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) (hm2 : m < 2 ^ n) :
    (maxPolyBSMDeg R n m : ℝ) ≤ 12 * (n : ℝ) / Real.logb 2 ((m : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmn_gt1 : (1 : ℝ) < (m : ℝ) / (n : ℝ) := by
    rw [one_lt_div hn_pos]
    exact_mod_cast hnm
  have hlog_pos : 0 < Real.logb 2 ((m : ℝ) / (n : ℝ)) :=
    Real.logb_pos (by norm_num) hmn_gt1
  have hmax_le : ∀ B : ℕ,
      (∀ f : (Fin n → Bool) → (Fin n → Bool) → Bool,
        Nonempty (PolyBSMProtocol R m B f)) →
      maxPolyBSMDeg R n m ≤ B := by
    intro B hB
    refine csSup_le ?_ ?_
    · exact ⟨polyBSMDeg R m (fun _ _ => false), fun _ _ => false, rfl⟩
    · rintro d ⟨f, rfl⟩
      exact Nat.sInf_le (hB f)
  by_cases h4 : m < 4 * n
  · have hm1 : ((n + 1 - 1) / 1) * (2 ^ 1 - 1) ≤ m := by simp; omega
    have hdeg : maxPolyBSMDeg R n m ≤ 2 * n := by
      have := hmax_le (2 * ((n + 1 - 1) / 1)) fun f =>
        exists_polyBSMProtocol_block (R := R) (t := 1) le_rfl hm1 f
      simpa using this
    have hlog_lt2 : Real.logb 2 ((m : ℝ) / (n : ℝ)) < 2 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)]
      have h4r : (m : ℝ) < 4 * (n : ℝ) := by exact_mod_cast h4
      have : (m : ℝ) / (n : ℝ) < 4 := (div_lt_iff₀ hn_pos).mpr h4r
      norm_num
      linarith
    have hdegR : (maxPolyBSMDeg R n m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hdeg
    rw [le_div_iff₀ hlog_pos]
    nlinarith
  · push Not at h4
    let t := Nat.log 2 (m / (2 * n))
    have hdiv_ge2 : 2 ≤ m / (2 * n) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    have ht1 : 1 ≤ t := by
      have hlog2 : Nat.log 2 2 ≤ Nat.log 2 (m / (2 * n)) := Nat.log_mono_right hdiv_ge2
      have h2 : Nat.log 2 2 = 1 := by decide
      exact h2 ▸ hlog2
    have h2t_le : 2 ^ t ≤ m / (2 * n) :=
      Nat.pow_log_le_self 2 (by omega)
    have h2t_mul : (2 * n) * 2 ^ t ≤ m := by
      have := Nat.mul_le_mul_left (2 * n) h2t_le
      exact this.trans (Nat.mul_div_le m (2 * n))
    have ht_lt_n : t ≤ n := by
      by_contra hgt
      push Not at hgt
      have hpow : 2 ^ n ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (le_of_lt hgt)
      have h1 : 2 ^ n ≤ (2 * n) * 2 ^ n := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : (2 * n) * 2 ^ n ≤ m := (Nat.mul_le_mul_left (2 * n) hpow).trans h2t_mul
      omega
    have hm_block : ((n + t - 1) / t) * (2 ^ t - 1) ≤ m := by
      have hq_le : (n + t - 1) / t ≤ 2 * n := by
        calc (n + t - 1) / t ≤ n + t - 1 := Nat.div_le_self _ _
          _ ≤ 2 * n := by omega
      have h2m1 : 2 ^ t - 1 ≤ 2 ^ t := Nat.sub_le _ _
      calc ((n + t - 1) / t) * (2 ^ t - 1)
          ≤ (2 * n) * 2 ^ t := Nat.mul_le_mul hq_le h2m1
        _ ≤ m := h2t_mul
    have hdeg_nat : maxPolyBSMDeg R n m ≤ 2 * ((n + t - 1) / t) :=
      hmax_le _ fun f => exists_polyBSMProtocol_block (R := R) ht1 hm_block f
    have hq_bound : (n + t - 1) / t ≤ 2 * n / t :=
      Nat.div_le_div_right (by omega)
    have hdegR : (maxPolyBSMDeg R n m : ℝ) ≤ 4 * (n : ℝ) / (t : ℝ) := by
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
      have h1 : (maxPolyBSMDeg R n m : ℝ) ≤ 2 * ((2 * n / t : ℕ) : ℝ) := by
        exact_mod_cast hdeg_nat.trans (Nat.mul_le_mul_left 2 hq_bound)
      have h2 : ((2 * n / t : ℕ) : ℝ) ≤ (2 * (n : ℝ)) / (t : ℝ) := by
        rw [le_div_iff₀ ht_pos]
        exact_mod_cast Nat.div_mul_le_self (2 * n) t
      have h3 : 2 * (2 * (n : ℝ) / (t : ℝ)) = 4 * (n : ℝ) / (t : ℝ) := by ring
      linarith
    have hlt_pow : m / (2 * n) < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by omega) _
    have ht_ge : Real.logb 2 ((m : ℝ) / (n : ℝ)) / 3 < (t : ℝ) := by
      have h2n_pos : 0 < 2 * n := by omega
      have hdiv_succ : m < (m / (2 * n) + 1) * (2 * n) := by
        have := Nat.lt_mul_div_succ m h2n_pos
        simpa [Nat.mul_comm] using this
      have hm_nat : m < 2 ^ (t + 1) * (2 * n) :=
        lt_of_lt_of_le hdiv_succ (Nat.mul_le_mul_right (2 * n) hlt_pow)
      have hm_r : (m : ℝ) < (n : ℝ) * (2 : ℝ) ^ (t + 2) := by
        have h1 : (m : ℝ) < (2 : ℝ) ^ (t + 1) * (2 * (n : ℝ)) := by exact_mod_cast hm_nat
        have hpow : (2 : ℝ) ^ (t + 1) * (2 * (n : ℝ)) = (n : ℝ) * (2 : ℝ) ^ (t + 2) := by ring
        linarith
      have hlog_lt2 : Real.logb 2 ((m : ℝ) / (n : ℝ)) < (t : ℝ) + 2 := by
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)]
        rw [div_lt_iff₀ hn_pos]
        rw [show ((t : ℝ) + 2) = ((t + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        linarith
      have ht1r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      linarith
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    calc (maxPolyBSMDeg R n m : ℝ)
        ≤ 4 * (n : ℝ) / (t : ℝ) := hdegR
      _ ≤ 4 * (n : ℝ) / (Real.logb 2 ((m : ℝ) / (n : ℝ)) / 3) := by
          gcongr
      _ = 12 * (n : ℝ) / Real.logb 2 ((m : ℝ) / (n : ℝ)) := by ring

/-! ### Lower Bound for Equality -/

section LowerBound

variable {F : Type*} [Field F]

/-- The number of subsets of `Fin m` of cardinality at most `d` is at most `(m + 1) ^ d`. -/
private lemma card_finset_card_le_le_pow (m d : ℕ) :
    Fintype.card {T : Finset (Fin m) // T.card ≤ d} ≤ (m + 1) ^ d := by
  classical
  let toSub (g : Fin d → Option (Fin m)) : {T : Finset (Fin m) // T.card ≤ d} :=
    ⟨Finset.univ.biUnion fun i => (g i).toFinset, by
      calc (Finset.univ.biUnion fun i => (g i).toFinset).card
          ≤ ∑ i : Fin d, (g i).toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin d, 1 := Finset.sum_le_sum fun i _ => by cases g i <;> simp
        _ = d := by simp⟩
  have hsurj : Function.Surjective toSub := by
    rintro ⟨T, hTd⟩
    let l := T.toList
    have hl : l.length ≤ d := by simpa [l] using hTd
    let g : Fin d → Option (Fin m) := fun i => l[i.val]?
    refine ⟨g, Subtype.ext ?_⟩
    ext x
    simp only [toSub, Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset, g]
    constructor
    · rintro ⟨i, hi⟩
      have hmem : x ∈ l := List.mem_of_getElem? hi
      exact Finset.mem_toList.mp hmem
    · intro hx
      have hmem : x ∈ l := Finset.mem_toList.mpr hx
      obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hmem
      refine ⟨⟨k, lt_of_lt_of_le hk hl⟩, ?_⟩
      simp [List.getElem?_eq_getElem hk, hkx]
  calc Fintype.card {T : Finset (Fin m) // T.card ≤ d}
      ≤ Fintype.card (Fin d → Option (Fin m)) := Fintype.card_le_of_surjective toSub hsurj
    _ = (m + 1) ^ d := by simp [Fintype.card_option]

/-- Every polynomial of total degree `≤ d` over a field `F` computing `EQ_n` with `m`-bit messages
satisfies `2 ^ n ≤ (m + 1) ^ d`. -/
theorem two_pow_le_of_polyBSMProtocol_eqFun {n m d : ℕ}
    (P : PolyBSMProtocol F m d (eqFun n)) :
    2 ^ n ≤ (m + 1) ^ d := by
  classical
  let SubLe := {T : Finset (Fin m) // T.card ≤ d}
  let φ : SubLe → ((Fin n → Bool) → F) := fun T y =>
    ∏ j ∈ T.val, boolToRing F (P.bob y j)
  let W : Submodule F ((Fin n → Bool) → F) := Submodule.span F (Set.range φ)
  let Q : (Fin n → Bool) → ((Fin n → Bool) → F) := fun x y =>
    boolToRing F (eqFun n x y)
  have hQ_mem : ∀ x : Fin n → Bool, Q x ∈ W := by
    intro x
    have hQx_eq : Q x = fun y =>
        MvPolynomial.eval
          (Sum.elim (fun i => boolToRing F (P.alice x i))
            (fun j => boolToRing F (P.bob y j))) P.carol := by
      funext y
      exact (P.correct x y).symm
    rw [hQx_eq]
    have hcarol_eq : (fun y =>
        MvPolynomial.eval
          (Sum.elim (fun i => boolToRing F (P.alice x i))
            (fun j => boolToRing F (P.bob y j))) P.carol) =
        ∑ mon ∈ P.carol.support,
          (P.carol.coeff mon *
            ∏ i : Fin m, (boolToRing F (P.alice x i)) ^ (mon (Sum.inl i))) •
          (fun y => ∏ j : Fin m, (boolToRing F (P.bob y j)) ^ (mon (Sum.inr j))) := by
      funext y
      rw [MvPolynomial.eval_eq']
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun mon _ => ?_
      rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      ring
    rw [hcarol_eq]
    refine Submodule.sum_mem W fun mon hmon => Submodule.smul_mem W _ ?_
    let T : Finset (Fin m) := Finset.univ.filter fun j => mon (Sum.inr j) ≠ 0
    have hTd : T.card ≤ d := by
      have hle_sum : T.card ≤ ∑ j ∈ T, mon (Sum.inr j) := by
        calc T.card = ∑ _j ∈ T, 1 := by simp
          _ ≤ ∑ j ∈ T, mon (Sum.inr j) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hne : mon (Sum.inr j) ≠ 0 := (Finset.mem_filter.mp hj).right
              omega
      have hsum_le_deg : ∑ j ∈ T, mon (Sum.inr j) ≤ mon.sum fun _ k => k := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
        have hsub : ∑ j ∈ T, mon (Sum.inr j) ≤ ∑ j : Fin m, mon (Sum.inr j) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        omega
      have hdeg_le : (mon.sum fun _ k => k) ≤ P.carol.totalDegree :=
        Finset.le_sup (f := fun s : Fin m ⊕ Fin m →₀ ℕ => s.sum fun _ k => k) hmon
      exact hle_sum.trans (hsum_le_deg.trans (hdeg_le.trans P.deg_le))
    have hmon_eq : (fun y : Fin n → Bool =>
        ∏ j : Fin m, (boolToRing F (P.bob y j)) ^ (mon (Sum.inr j))) = φ ⟨T, hTd⟩ := by
      funext y
      dsimp only [φ]
      rw [← Finset.prod_subset (Finset.subset_univ T)]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hne : mon (Sum.inr j) ≠ 0 := (Finset.mem_filter.mp hj).right
        cases P.bob y j <;> simp [boolToRing, zero_pow hne]
      · intro j _ hjT
        have hz : mon (Sum.inr j) = 0 := by
          by_contra hne
          exact hjT (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        simp [hz]
    rw [hmon_eq]
    exact Submodule.subset_span ⟨⟨T, hTd⟩, rfl⟩
  have hlin : LinearIndependent F (fun x : Fin n → Bool => (⟨Q x, hQ_mem x⟩ : W)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x0
    have h0 : (∑ x : Fin n → Bool, c x * Q x x0) = 0 := by
      have hval := congrFun (congrArg Subtype.val hc) x0
      simpa [Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hval
    rw [Finset.sum_eq_single x0] at h0
    · simpa [Q, eqFun, boolToRing] using h0
    · intro x _ hx
      simp [Q, eqFun, hx, boolToRing]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hcard_le : Fintype.card (Fin n → Bool) ≤ Module.finrank F W :=
    LinearIndependent.fintype_card_le_finrank hlin
  have hfinrank_le : Module.finrank F W ≤ Fintype.card SubLe := by
    calc Module.finrank F W
        ≤ (Set.range φ).toFinset.card := finrank_span_le_card (Set.range φ)
      _ ≤ Fintype.card SubLe := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le
  have h2n : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  rw [h2n] at hcard_le
  exact hcard_le.trans (hfinrank_le.trans (card_finset_card_le_le_pow m d))

/-- **Equality degree-reduction lower bound**:
Over any field `F` (including `ZMod 2` and `ℝ`), for all `1 ≤ m` and `n ≤ m`,
`n / log₂(m + 1) ≤ d_EQ(n, m)`. -/
theorem div_logb_le_polyBSMDeg_eqFun (F : Type*) [Field F]
    {n m : ℕ} (hm : 1 ≤ m) (hnm : n ≤ m) :
    (n : ℝ) / Real.logb 2 ((m : ℝ) + 1) ≤ (polyBSMDeg F m (eqFun n) : ℝ) := by
  have hex : Nonempty (PolyBSMProtocol F m (2 * n) (eqFun n)) := by
    have hm1 : ((n + 1 - 1) / 1) * (2 ^ 1 - 1) ≤ m := by simp; omega
    simpa using exists_polyBSMProtocol_block (R := F) (t := 1) le_rfl hm1 (eqFun n)
  have hmem : polyBSMDeg F m (eqFun n) ∈ {d : ℕ | Nonempty (PolyBSMProtocol F m d (eqFun n))} :=
    Nat.sInf_mem ⟨2 * n, hex⟩
  obtain ⟨P⟩ := hmem
  have hpow : 2 ^ n ≤ (m + 1) ^ (polyBSMDeg F m (eqFun n)) :=
    two_pow_le_of_polyBSMProtocol_eqFun P
  have hlog_pos : 0 < Real.logb 2 ((m : ℝ) + 1) :=
    Real.logb_pos (by norm_num) (by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith)
  rw [div_le_iff₀ hlog_pos]
  have hpowR : (2 : ℝ) ^ n ≤ ((m : ℝ) + 1) ^ (polyBSMDeg F m (eqFun n)) := by
    exact_mod_cast hpow
  have hlog_le : Real.logb 2 ((2 : ℝ) ^ n) ≤
      Real.logb 2 (((m : ℝ) + 1) ^ (polyBSMDeg F m (eqFun n))) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hpowR
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog_le
  exact hlog_le

/-- `d_EQ(n, m) ≤ d(n, m)` whenever `n ≤ m`. -/
theorem polyBSMDeg_eqFun_le_maxPolyBSMDeg (R : Type*) [CommRing R] {n m : ℕ} (hnm : n ≤ m) :
    polyBSMDeg R m (eqFun n) ≤ maxPolyBSMDeg R n m := by
  refine le_csSup ?_ ⟨eqFun n, rfl⟩
  refine ⟨2 * n, ?_⟩
  rintro d ⟨f, rfl⟩
  have hm1 : ((n + 1 - 1) / 1) * (2 ^ 1 - 1) ≤ m := by simp; omega
  have h : Nonempty (PolyBSMProtocol R m (2 * n) f) := by
    simpa using exists_polyBSMProtocol_block (R := R) (t := 1) le_rfl hm1 f
  exact Nat.sInf_le h

end LowerBound

/-! ### Tight Bound for Polynomial Message Length -/

/-- **Tight degree bound for polynomial message length**:
Over any field `F`, for every constant `C > 1`, `d(n, ⌊n ^ C⌋) = Θ(n / log₂ n)`. -/
theorem maxPolyBSMDeg_poly_isTheta (F : Type*) [Field F] {C : ℝ} (hC : 1 < C) :
    (fun n : ℕ => (maxPolyBSMDeg F n ⌊(n : ℝ) ^ C⌋₊ : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) / Real.logb 2 (n : ℝ)) := by
  have hC1 : 0 < C - 1 := by linarith
  have hlim_exp : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ n / (n : ℝ) ^ C)
      Filter.atTop Filter.atTop := by
    have h1 := (tendsto_exp_mul_div_rpow_atTop C (Real.log 2)
      (Real.log_pos (by norm_num))).comp tendsto_natCast_atTop_atTop
    refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun n _ => ?_⟩)
    simp only [Function.comp_apply]
    congr 1
    rw [← Real.rpow_natCast (2 : ℝ) n, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlim_nC1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (C - 1))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hC1).comp tendsto_natCast_atTop_atTop
  have hev_small : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ C < (2 : ℝ) ^ n := by
    filter_upwards [Filter.eventually_ge_atTop 1, Filter.tendsto_atTop.mp hlim_exp 2] with n hn h2
    have hpos : 0 < (n : ℝ) ^ C := Real.rpow_pos_of_pos (by exact_mod_cast hn) C
    have := (le_div_iff₀ hpos).mp h2
    linarith
  have hev_big : ∀ᶠ n : ℕ in Filter.atTop, (4 : ℝ) ≤ (n : ℝ) ^ (C - 1) :=
    Filter.tendsto_atTop.mp hlim_nC1 4
  have hev_all : ∀ᶠ n : ℕ in Filter.atTop,
      2 ≤ n ∧ n < ⌊(n : ℝ) ^ C⌋₊ ∧ ⌊(n : ℝ) ^ C⌋₊ < 2 ^ n ∧
      (1 / (2 * C)) * ((n : ℝ) / Real.logb 2 (n : ℝ)) ≤
        (maxPolyBSMDeg F n ⌊(n : ℝ) ^ C⌋₊ : ℝ) ∧
      (maxPolyBSMDeg F n ⌊(n : ℝ) ^ C⌋₊ : ℝ) ≤
        (24 / (C - 1)) * ((n : ℝ) / Real.logb 2 (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 4, hev_small, hev_big] with n hn4 hsm hbg
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) hn1
    have hnC_eq : (n : ℝ) ^ C = (n : ℝ) * (n : ℝ) ^ (C - 1) := by
      rw [← Real.rpow_one_add' hn_pos.le (by linarith)]
      congr 1; ring
    have hnC_ge : 4 * (n : ℝ) ≤ (n : ℝ) ^ C := by
      rw [hnC_eq]; nlinarith
    have hfl_gt : n < ⌊(n : ℝ) ^ C⌋₊ := by
      have h1 : (n : ℝ) + 1 ≤ (n : ℝ) ^ C := by
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        linarith
      have h2 : n + 1 ≤ ⌊(n : ℝ) ^ C⌋₊ := Nat.le_floor (by exact_mod_cast h1)
      omega
    have hfl_lt : ⌊(n : ℝ) ^ C⌋₊ < 2 ^ n :=
      (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast hsm)
    have hupper := maxPolyBSMDeg_le_twelve_mul_div_logb F (by omega) hfl_gt hfl_lt
    have hlower_eq := div_logb_le_polyBSMDeg_eqFun F (by omega) (le_of_lt hfl_gt)
    have hlower_max : (polyBSMDeg F ⌊(n : ℝ) ^ C⌋₊ (eqFun n) : ℝ) ≤
        (maxPolyBSMDeg F n ⌊(n : ℝ) ^ C⌋₊ : ℝ) := by
      exact_mod_cast polyBSMDeg_eqFun_le_maxPolyBSMDeg F (le_of_lt hfl_gt)
    have hlog_ub : Real.logb 2 ((⌊(n : ℝ) ^ C⌋₊ : ℝ) + 1) ≤ (2 * C) * Real.logb 2 (n : ℝ) := by
      have hfl_le : (⌊(n : ℝ) ^ C⌋₊ : ℝ) ≤ (n : ℝ) ^ C := Nat.floor_le (by positivity)
      have hle2 : (⌊(n : ℝ) ^ C⌋₊ : ℝ) + 1 ≤ (n : ℝ) ^ (2 * C) := by
        have hnC_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ C := by
          have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
          linarith
        have hsq : (n : ℝ) ^ C + 1 ≤ (n : ℝ) ^ C * (n : ℝ) ^ C := by nlinarith
        have hpow : (n : ℝ) ^ (2 * C) = (n : ℝ) ^ C * (n : ℝ) ^ C := by
          rw [two_mul, Real.rpow_add hn_pos]
        linarith
      have hlog1 : Real.logb 2 ((⌊(n : ℝ) ^ C⌋₊ : ℝ) + 1) ≤ Real.logb 2 ((n : ℝ) ^ (2 * C)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hle2
      rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at hlog1
      exact hlog1
    have hlog_lb : ((C - 1) / 2) * Real.logb 2 (n : ℝ) ≤
        Real.logb 2 ((⌊(n : ℝ) ^ C⌋₊ : ℝ) / (n : ℝ)) := by
      have hfl_ge : (n : ℝ) ^ C - 1 < (⌊(n : ℝ) ^ C⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      have hhalf : (n : ℝ) ^ ((C - 1) / 2) ≤ (⌊(n : ℝ) ^ C⌋₊ : ℝ) / (n : ℝ) := by
        have h1 : (n : ℝ) ^ ((C - 1) / 2) * (n : ℝ) ^ ((C - 1) / 2) = (n : ℝ) ^ (C - 1) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        have h2 : (2 : ℝ) ≤ (n : ℝ) ^ ((C - 1) / 2) := by
          nlinarith [Real.rpow_nonneg hn_pos.le ((C - 1) / 2)]
        have h3 : (n : ℝ) ^ ((C - 1) / 2) ≤ (1 / 2) * (n : ℝ) ^ (C - 1) := by nlinarith
        have h4 : (1 / 2) * (n : ℝ) ^ (C - 1) ≤ ((n : ℝ) ^ C - 1) / (n : ℝ) := by
          rw [le_div_iff₀ hn_pos, hnC_eq]
          have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
          nlinarith
        have h5 : ((n : ℝ) ^ C - 1) / (n : ℝ) ≤ (⌊(n : ℝ) ^ C⌋₊ : ℝ) / (n : ℝ) := by
          gcongr
        linarith
      have hlog2 : Real.logb 2 ((n : ℝ) ^ ((C - 1) / 2)) ≤
          Real.logb 2 ((⌊(n : ℝ) ^ C⌋₊ : ℝ) / (n : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos hn_pos _) hhalf
      rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at hlog2
      exact hlog2
    refine ⟨by omega, hfl_gt, hfl_lt, ?_, ?_⟩
    · have h1 : (1 / (2 * C)) * ((n : ℝ) / Real.logb 2 (n : ℝ)) =
          (n : ℝ) / ((2 * C) * Real.logb 2 (n : ℝ)) := by ring
      rw [h1]
      have hlog_m_pos : 0 < Real.logb 2 ((⌊(n : ℝ) ^ C⌋₊ : ℝ) + 1) :=
        Real.logb_pos (by norm_num) (by
          have : (1 : ℝ) ≤ (⌊(n : ℝ) ^ C⌋₊ : ℝ) := by
            exact_mod_cast (show 1 ≤ ⌊(n : ℝ) ^ C⌋₊ by omega)
          linarith)
      calc (n : ℝ) / ((2 * C) * Real.logb 2 (n : ℝ))
          ≤ (n : ℝ) / Real.logb 2 ((⌊(n : ℝ) ^ C⌋₊ : ℝ) + 1) := by gcongr
        _ ≤ (polyBSMDeg F ⌊(n : ℝ) ^ C⌋₊ (eqFun n) : ℝ) := hlower_eq
        _ ≤ (maxPolyBSMDeg F n ⌊(n : ℝ) ^ C⌋₊ : ℝ) := hlower_max
    · calc (maxPolyBSMDeg F n ⌊(n : ℝ) ^ C⌋₊ : ℝ)
          ≤ 12 * (n : ℝ) / Real.logb 2 ((⌊(n : ℝ) ^ C⌋₊ : ℝ) / (n : ℝ)) := hupper
        _ ≤ 12 * (n : ℝ) / (((C - 1) / 2) * Real.logb 2 (n : ℝ)) := by gcongr
        _ = (24 / (C - 1)) * ((n : ℝ) / Real.logb 2 (n : ℝ)) := by field_simp; ring
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨24 / (C - 1), hev_all.mono fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (div_nonneg hn_pos.le hlog_pos.le)]
    exact hn.2.2.2.2
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2 * C, hev_all.mono fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
    rw [Real.norm_of_nonneg (div_nonneg hn_pos.le hlog_pos.le),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hmul := mul_le_mul_of_nonneg_left hn.2.2.2.1 (by positivity : (0 : ℝ) ≤ 2 * C)
    have hcancel : (2 * C) * ((1 / (2 * C)) * ((n : ℝ) / Real.logb 2 (n : ℝ))) =
        (n : ℝ) / Real.logb 2 (n : ℝ) := by
      have : (2 * C) ≠ 0 := by linarith
      field_simp
    linarith

/-- Non-degenerate witness: over `ZMod 2`, `AND_n` (`x_1 · ... · x_n · y_1 · ... · y_n`) has a
1-bit polynomial BSM protocol of degree `2`. -/
theorem exists_nondegenerate_polyBSM_and (n : ℕ) :
    Nonempty (PolyBSMProtocol (ZMod 2) 1 2
      (fun x y : Fin n → Bool =>
        decide (∀ i, x i = true) && decide (∀ j, y j = true))) := by
  refine ⟨⟨fun x _ => decide (∀ i, x i = true), fun y _ => decide (∀ j, y j = true),
    MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0), ?_, ?_⟩⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp [MvPolynomial.totalDegree_X]
  · intro x y
    simp only [map_mul, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
    cases decide (∀ i, x i = true) <;> cases decide (∀ j, y j = true) <;> simp [boolToRing]

end Cslib.Communication.BSM
