/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ENat.Lattice
import CslibFrontier.Computability.Communication.MonomialCut
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Polynomials of Bounded Degree in Bounded Simultaneous Messages (BSM)

This module formalizes referee-degree bounds for the **Bounded Simultaneous Messages (BSM)** model
[BogdanovEtAl2023] (`arXiv:2310.00334v4`, Section 4), in which computationally unbounded senders
Alice and Bob each map an `n`-bit input to an `m`-bit message and send them simultaneously to a
referee Carol who evaluates a multivariate polynomial of total degree at most `d` over a
commutative semiring `R` (with bits embedded as `0`/`1` via `Cslib.BitString.bitVal`).

Model conventions relative to Section 4 of [BogdanovEtAl2023]:
* The paper permits Alice and Bob to output *at most* `m` bits each; `PolyBSMProtocol` fixes
  message length to exactly `m` bits, which is equivalent since Carol's polynomial may ignore
  unused variables.
* The paper states the upper bound over `ℝ` and the lower bound over `𝔽₂`; here the universal
  upper bound holds over any commutative ring `R`, and the Equality lower bound and tight
  `Θ(n / log₂ n)` characterization hold over any field `F`.
* `polyBSMDeg` and `maxPolyBSMDeg` take values in `ℕ∞` using `⨅` and `⨆`. When no `m`-bit
  polynomial BSM protocol exists for `f` (for instance `Cslib.Communication.equality` over a field
  when `m = 0` and `n ≥ 1`), `polyBSMDeg R m f = ⊤`, and `maxPolyBSMDeg R n m = ⊤` whenever some
  Boolean function on `2n` bits has no `m`-bit protocol.

## Main definitions

* `PolyBSMProtocol`: bounded simultaneous-messages protocol with `m`-bit messages and a
  degree-`≤ d` referee polynomial over `R`.
* `polyBSMDeg`: minimum referee degree `d_f(n, m) : ℕ∞` for a Boolean function `f` (`⊤` when no
  `m`-bit protocol exists).
* `maxPolyBSMDeg`: worst-case referee degree `d(n, m) : ℕ∞` over all
  `f : (Fin n → Bool) → (Fin n → Bool) → Bool`.

## Main results

* `polyBSMDeg_le_iff`, `polyBSMDeg_eq_top_iff`, `maxPolyBSMDeg_le_iff`: finite-budget protocol
  extraction and infeasibility characterizations in `ℕ∞`.
* `polyBSMDeg_le_maxPolyBSMDeg`: `d_f(n, m) ≤ d(n, m)` for every Boolean function `f` over any
  commutative semiring `R`.
* `maxPolyBSMDeg_le_twelve_mul_div_logb`: over any commutative ring `R`, for `n < m < 2^n`,
  `(d(n, m) : ℝ≥0∞) ≤ ENNReal.ofReal (12 * n / log₂(m / n))` ([BogdanovEtAl2023], Proposition 4.1).
* `two_pow_le_of_polyBSMProtocol_equality`: every `m`-bit, degree-`≤ d` polynomial BSM protocol
  over a field `F` for `n`-bit `Cslib.Communication.equality` satisfies `2^n ≤ (m + 1)^d`.
* `div_logb_le_polyBSMDeg_equality`: over any field `F`, for `1 ≤ m`,
  `ENNReal.ofReal (n / log₂(m + 1)) ≤ (d_EQ(n, m) : ℝ≥0∞)` ([BogdanovEtAl2023], Proposition 4.2).
* `maxPolyBSMDeg_poly_isTheta`: over any field `F`, for every `C > 1`,
  `d(n, ⌊n^C⌋) = Θ(n / log₂ n)` ([BogdanovEtAl2023], Corollary 4.3).

## References

* [A. Bogdanov, K. Dinesh, Y. Filmus, Y. Ishai, A. Kaplan, and S. Sekar,
  *Bounded Simultaneous Messages*][BogdanovEtAl2023]
-/

public section

namespace Cslib.Communication.BSM

open MvPolynomial Cslib.BitString
open scoped ENNReal

/-- A polynomial Bounded Simultaneous Messages (BSM) protocol over `R` for
`f : (Fin n → Bool) → (Fin n → Bool) → Bool`, where computationally unbounded Alice and Bob each
send `m` bits and Carol evaluates a multivariate polynomial of total degree at most `d`
([BogdanovEtAl2023], §4). -/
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
      (Sum.elim (fun i => bitVal R (alice x i)) (fun j => bitVal R (bob y j)))
      carol = bitVal R (f x y)

/-- `d_f(n, m)`: minimum total degree of Carol in an `m`-bit polynomial BSM protocol for `f`
([BogdanovEtAl2023], §4), taking value `⊤ : ℕ∞` when no `m`-bit polynomial BSM protocol exists. -/
@[expose] noncomputable def polyBSMDeg (R : Type*) [CommSemiring R] {n : ℕ} (m : ℕ)
    (f : (Fin n → Bool) → (Fin n → Bool) → Bool) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : Nonempty (PolyBSMProtocol R m d f)), (d : ℕ∞)

/-- `d(n, m)`: worst-case polynomial BSM degree over all Boolean functions on `2n` bits
([BogdanovEtAl2023], §4), taking value `⊤ : ℕ∞` whenever some Boolean function on `2n` bits has no
`m`-bit polynomial BSM protocol. -/
@[expose] noncomputable def maxPolyBSMDeg (R : Type*) [CommSemiring R] (n m : ℕ) : ℕ∞ :=
  ⨆ f : (Fin n → Bool) → (Fin n → Bool) → Bool, polyBSMDeg R m f

/-- `polyBSMDeg R m f ≤ d` iff `f` admits an `m`-bit polynomial BSM protocol of degree at most
`d`. -/
theorem polyBSMDeg_le_iff (R : Type*) [CommSemiring R] {n m d : ℕ}
    {f : (Fin n → Bool) → (Fin n → Bool) → Bool} :
    polyBSMDeg R m f ≤ d ↔ Nonempty (PolyBSMProtocol R m d f) := by
  refine ⟨fun h => ?_, fun h => iInf₂_le d h⟩
  simp only [polyBSMDeg, ENat.iInf_le_natCast_iff, ENat.natCast_le_natCast] at h
  obtain ⟨_, ⟨P⟩, hd'⟩ := h
  exact ⟨⟨P.alice, P.bob, P.carol, P.deg_le.trans hd', P.correct⟩⟩

/-- `polyBSMDeg R m f = ⊤` iff no `m`-bit polynomial BSM protocol computes `f` at any degree. -/
theorem polyBSMDeg_eq_top_iff (R : Type*) [CommSemiring R] {n m : ℕ}
    {f : (Fin n → Bool) → (Fin n → Bool) → Bool} :
    polyBSMDeg R m f = ⊤ ↔ ∀ d, IsEmpty (PolyBSMProtocol R m d f) := by
  simp only [polyBSMDeg, iInf_eq_top, ENat.natCast_ne_top, imp_false, not_nonempty_iff]

/-- `maxPolyBSMDeg R n m ≤ d` iff every Boolean function on `2n` bits admits an `m`-bit polynomial
BSM protocol of degree at most `d`. -/
theorem maxPolyBSMDeg_le_iff (R : Type*) [CommSemiring R] {n m d : ℕ} :
    maxPolyBSMDeg R n m ≤ d ↔
      ∀ f : (Fin n → Bool) → (Fin n → Bool) → Bool, Nonempty (PolyBSMProtocol R m d f) := by
  simp only [maxPolyBSMDeg, iSup_le_iff, polyBSMDeg_le_iff]

/-- For every Boolean function `f` on `2n` bits over a commutative semiring `R`,
`d_f(n, m) ≤ d(n, m)`. -/
theorem polyBSMDeg_le_maxPolyBSMDeg (R : Type*) [CommSemiring R] {n m : ℕ}
    (f : (Fin n → Bool) → (Fin n → Bool) → Bool) :
    polyBSMDeg R m f ≤ maxPolyBSMDeg R n m :=
  le_iSup (polyBSMDeg R m) f

/-! ### Universal Degree Upper Bound -/

section UpperBound

variable {R : Type*} [CommRing R]

/-- Block-monomial degree reduction: splitting `Fin n` into `q = (n + t - 1) / t` blocks of size at
most `t` yields a polynomial BSM protocol of message length `q * (2^t - 1)` and degree `2 * q`. -/
private lemma exists_polyBSMProtocol_block {n t m : ℕ} (ht : 1 ≤ t)
    (hm : ((n + t - 1) / t) * (2 ^ t - 1) ≤ m)
    (f : (Fin n → Bool) → (Fin n → Bool) → Bool) :
    Nonempty (PolyBSMProtocol R m (2 * ((n + t - 1) / t)) f) := by
  classical
  let q := (n + t - 1) / t
  have hqt : n ≤ q * t := by
    have h := Nat.lt_div_mul_add (a := n + t - 1) (by omega : 0 < t)
    dsimp only [q]
    omega
  let NonemptySub := {S : Finset (Fin t) // S.Nonempty}
  let subEquiv : NonemptySub ≃ Fin (2 ^ t - 1) :=
    Fintype.equivFinOfCardEq <| by
      have heq : Fintype.card NonemptySub = Fintype.card {S : Finset (Fin t) // S ≠ ∅} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.ne_empty_iff_nonempty.symm)
      rw [heq, Fintype.card_subtype_compl, Fintype.card_finset, Fintype.card_fin,
        Fintype.card_unique]
  let pairEquiv : Fin q × NonemptySub ≃ Fin (q * (2 ^ t - 1)) :=
    (Equiv.prodCongr (Equiv.refl (Fin q)) subEquiv).trans finProdFinEquiv
  let msgIdx : Fin q × NonemptySub ↪ Fin m :=
    pairEquiv.toEmbedding.trans (Fin.castLEEmb hm)
  let coordVal (x : Fin n → Bool) (r : Fin q) (j : Fin t) : Bool :=
    if h : r.val * t + j.val < n then x ⟨r.val * t + j.val, h⟩ else false
  let encode (x : Fin n → Bool) : Fin m → Bool :=
    Function.extend msgIdx (fun p => ∏ j ∈ p.2.val, coordVal x p.1 j) (fun _ => false)
  have hencode (x : Fin n → Bool) (r : Fin q) (S : NonemptySub) :
      encode x (msgIdx (r, S)) = ∏ j ∈ S.val, coordVal x r j :=
    msgIdx.injective.extend_apply _ _ _
  let c1 (a : Fin n → Bool) (r : Fin q) (j : Fin t) : R := if coordVal a r j then 1 else -1
  let c0 (a : Fin n → Bool) (r : Fin q) (j : Fin t) : R := if coordVal a r j then 0 else 1
  let blockPoly (side : Fin m → Fin m ⊕ Fin m) (a : Fin n → Bool) (r : Fin q) :
      MvPolynomial (Fin m ⊕ Fin m) R :=
    ∑ S : Finset (Fin t),
      let coeffS : R := (∏ j ∈ S, c1 a r j) * (∏ j ∈ Sᶜ, c0 a r j)
      if hne : S.Nonempty then
        MvPolynomial.C coeffS * MvPolynomial.X (side (msgIdx (r, ⟨S, hne⟩)))
      else
        MvPolynomial.C coeffS
  have hblock_deg : ∀ side a r, (blockPoly side a r).totalDegree ≤ 1 := fun side a r => by
    total_degree
  have hblock_eval : ∀ (side : Fin m → Fin m ⊕ Fin m) (env : Fin m ⊕ Fin m → R)
      (a x : Fin n → Bool) (r : Fin q),
      (∀ idx, env (side idx) = bitVal R (encode x idx)) →
      MvPolynomial.eval env (blockPoly side a r) =
        ∏ j : Fin t, bitVal R (decide (coordVal x r j = coordVal a r j)) := by
    intro side env a x r henv
    have factor (j : Fin t) : c1 a r j * bitVal R (coordVal x r j) + c0 a r j =
        bitVal R (decide (coordVal x r j = coordVal a r j)) := by
      cases ha : coordVal a r j <;> cases coordVal x r j <;> simp [c1, c0, ha]
    dsimp only [blockPoly]
    simp_rw [← factor]
    rw [map_sum, Fintype.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs with hne
    · simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, henv, hencode,
        bitVal_prod, Finset.prod_mul_distrib]
      ring
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  let sidePoly (side : Fin m → Fin m ⊕ Fin m) (a : Fin n → Bool) :
      MvPolynomial (Fin m ⊕ Fin m) R :=
    ∏ r : Fin q, blockPoly side a r
  have hside_deg : ∀ side a, (sidePoly side a).totalDegree ≤ q := fun side a => by total_degree
  have hside_eval : ∀ (side : Fin m → Fin m ⊕ Fin m) (env : Fin m ⊕ Fin m → R)
      (a x : Fin n → Bool),
      (∀ idx, env (side idx) = bitVal R (encode x idx)) →
      MvPolynomial.eval env (sidePoly side a) = bitVal R (decide (x = a)) := by
    intro side env a x henv
    dsimp only [sidePoly]
    rw [map_prod]
    simp_rw [hblock_eval side env a x _ henv]
    have same : (∀ r j, coordVal x r j = coordVal a r j) ↔ x = a := by
      constructor
      · intro hall
        funext i
        have hr : i.val / t < q := Nat.div_lt_of_lt_mul (by
          simpa [Nat.mul_comm] using i.isLt.trans_le hqt)
        have hidx : i.val / t * t + i.val % t = i.val := by rw [Nat.mul_comm, Nat.div_add_mod]
        simpa [coordVal, hidx] using hall ⟨i.val / t, hr⟩ ⟨i.val % t, Nat.mod_lt _ (by omega)⟩
      · rintro rfl r j
        rfl
    simp only [bitVal, decide_eq_true_eq, Finset.prod_boole, Finset.mem_univ, true_implies, same]
  let carol : MvPolynomial (Fin m ⊕ Fin m) R :=
    ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
      MvPolynomial.C (bitVal R (f a b)) * (sidePoly Sum.inl a * sidePoly Sum.inr b)
  refine ⟨⟨encode, encode, carol, ?_, ?_⟩⟩
  · total_degree
  · intro x y
    let env : Fin m ⊕ Fin m → R :=
      Sum.elim (fun i => bitVal R (encode x i)) (fun j => bitVal R (encode y j))
    change MvPolynomial.eval env carol = _
    have leftEval (a) := hside_eval Sum.inl env a x (fun _ => rfl)
    have rightEval (b) := hside_eval Sum.inr env b y (fun _ => rfl)
    simp only [carol, map_sum, map_mul, MvPolynomial.eval_C, leftEval, rightEval]
    simp [bitVal, mul_ite]

end UpperBound

/-- **Universal degree-reduction upper bound**
([BogdanovEtAl2023], Proposition 4.1, `arXiv:2310.00334v4`, §4):
Over any commutative ring `R`, for all `n < m < 2^n`,
`(d(n, m) : ℝ≥0∞) ≤ ENNReal.ofReal (12 * n / log₂(m / n))` (in particular `d(n, m) ≠ ⊤` and
`d(n, m) = O(n / log₂(m / n))`). -/
theorem maxPolyBSMDeg_le_twelve_mul_div_logb (R : Type*) [CommRing R]
    {n m : ℕ} (hnm : n < m) (hm2 : m < 2 ^ n) :
    (maxPolyBSMDeg R n m : ℝ≥0∞) ≤
      ENNReal.ofReal (12 * (n : ℝ) / Real.logb 2 ((m : ℝ) / (n : ℝ))) := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, pow_zero] at hm2
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmn_gt1 : (1 : ℝ) < (m : ℝ) / (n : ℝ) := by
    rw [one_lt_div hn_pos]
    exact_mod_cast hnm
  have hlog_pos : 0 < Real.logb 2 ((m : ℝ) / (n : ℝ)) :=
    Real.logb_pos (by norm_num) hmn_gt1
  by_cases h4 : m < 4 * n
  · have hm1 : ((n + 1 - 1) / 1) * (2 ^ 1 - 1) ≤ m := by simpa using hnm.le
    have hdeg : maxPolyBSMDeg R n m ≤ (2 * n : ℕ) := by
      simpa using (maxPolyBSMDeg_le_iff R).mpr fun f =>
        exists_polyBSMProtocol_block (R := R) (t := 1) le_rfl hm1 f
    have hlog_lt2 : Real.logb 2 ((m : ℝ) / (n : ℝ)) < 2 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith), div_lt_iff₀ hn_pos]
      norm_num
      exact_mod_cast h4
    have hreal : ((2 * n : ℕ) : ℝ) ≤ 12 * (n : ℝ) / Real.logb 2 ((m : ℝ) / (n : ℝ)) := by
      rw [le_div_iff₀ hlog_pos]
      cast_nlinarith
    exact (ENat.toENNReal_mono hdeg).trans <|
      (ENNReal.ofReal_natCast _).symm.trans_le (ENNReal.ofReal_le_ofReal hreal)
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
    let B := 2 * ((n + t - 1) / t)
    have hdeg_nat : maxPolyBSMDeg R n m ≤ (B : ℕ) :=
      (maxPolyBSMDeg_le_iff R).mpr fun f => exists_polyBSMProtocol_block (R := R) ht1 hm_block f
    have hq_bound : (n + t - 1) / t ≤ 2 * n / t :=
      Nat.div_le_div_right (by omega)
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have hdegR : (B : ℝ) ≤ 4 * (n : ℝ) / (t : ℝ) := by
      have h2 : ((2 * n / t : ℕ) : ℝ) ≤ (2 * (n : ℝ)) / (t : ℝ) := by
        rw [le_div_iff₀ ht_pos]
        exact_mod_cast Nat.div_mul_le_self (2 * n) t
      have h3 : 2 * (2 * (n : ℝ) / (t : ℝ)) = 4 * (n : ℝ) / (t : ℝ) := by ring
      have hB : B ≤ 2 * (2 * n / t) := Nat.mul_le_mul_left 2 hq_bound
      cast_linarith
    have hlt_pow : m / (2 * n) < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by omega) _
    have ht_ge : Real.logb 2 ((m : ℝ) / (n : ℝ)) / 3 < (t : ℝ) := by
      have h2n_pos : 0 < 2 * n := by omega
      have hdiv_succ : m < (m / (2 * n) + 1) * (2 * n) := by
        have := Nat.lt_mul_div_succ m h2n_pos
        simpa [Nat.mul_comm] using this
      have hm_nat : m < 2 ^ (t + 1) * (2 * n) :=
        lt_of_lt_of_le hdiv_succ (Nat.mul_le_mul_right (2 * n) hlt_pow)
      have hm_r : (m : ℝ) < (n : ℝ) * (2 : ℝ) ^ (t + 2) := by
        rw [pow_succ]
        cast_linarith
      have hlog_lt2 : Real.logb 2 ((m : ℝ) / (n : ℝ)) < (t : ℝ) + 2 := by
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)]
        rw [div_lt_iff₀ hn_pos]
        rw [show ((t : ℝ) + 2) = ((t + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        linarith
      cast_linarith
    have hreal : (B : ℝ) ≤ 12 * (n : ℝ) / Real.logb 2 ((m : ℝ) / (n : ℝ)) :=
      calc (B : ℝ)
          ≤ 4 * (n : ℝ) / (t : ℝ) := hdegR
        _ ≤ 4 * (n : ℝ) / (Real.logb 2 ((m : ℝ) / (n : ℝ)) / 3) := by gcongr
        _ = 12 * (n : ℝ) / Real.logb 2 ((m : ℝ) / (n : ℝ)) := by ring
    exact (ENat.toENNReal_mono hdeg_nat).trans <|
      (ENNReal.ofReal_natCast B).symm.trans_le (ENNReal.ofReal_le_ofReal hreal)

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

/-- Every polynomial of total degree `≤ d` over a field `F` computing `n`-bit
`Cslib.Communication.equality` with `m`-bit messages satisfies `2 ^ n ≤ (m + 1) ^ d`
([BogdanovEtAl2023], §4, proof of Proposition 4.2). -/
theorem two_pow_le_of_polyBSMProtocol_equality {n m d : ℕ}
    (P : PolyBSMProtocol F m d (equality (X := Fin n → Bool))) :
    2 ^ n ≤ (m + 1) ^ d := by
  classical
  let M : Matrix (Fin n → Bool) (Fin n → Bool) F :=
    Matrix.of fun x y =>
      MvPolynomial.eval
        (Sum.elim (fun i => bitVal F (P.alice x i)) (fun j => bitVal F (P.bob y j))) P.carol
  have hone : M = 1 := by
    ext x y
    simp only [M, Matrix.of_apply, Matrix.one_apply, P.correct]
    by_cases hxy : x = y
    · simp [hxy, equality, bitVal_true]
    · simp [hxy, equality, bitVal_false]
  have hrank : M.rank = 2 ^ n := by
    rw [hone, Matrix.rank_one]
    simp
  have hcard (mon : (Fin m ⊕ Fin m) →₀ ℕ) (hmon : mon ∈ P.carol.support) :
      (mon.comapDomain Sum.inl Sum.inl_injective.injOn).support.card ≤ d := by
    let μ := mon.comapDomain Sum.inl Sum.inl_injective.injOn
    have hsub : μ.support.image Sum.inl ⊆ mon.support := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      rw [Finsupp.mem_support_iff] at ha ⊢
      simpa [μ, Finsupp.comapDomain_apply] using ha
    calc μ.support.card
        ≤ (μ.support.image Sum.inl).card :=
          Finset.card_le_card_of_injOn Sum.inl (fun _ ha => Finset.mem_image_of_mem _ ha)
            Sum.inl_injective.injOn
      _ ≤ mon.support.card := Finset.card_le_card hsub
      _ ≤ mon.sum fun _ k => k := by
          rw [Finsupp.sum, Finset.card_eq_sum_ones]
          exact Finset.sum_le_sum fun i hi =>
            Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      _ ≤ d := (MvPolynomial.le_totalDegree hmon).trans P.deg_le
  let supports := P.carol.support.image fun mon =>
    (mon.comapDomain Sum.inl Sum.inl_injective.injOn).support
  have hrank_le : M.rank ≤ supports.card := by
    have h := rank_bitVal_eval_le_ncard_support_comapDomain_inl P.carol P.alice
      (fun b j => bitVal F (P.bob b j))
    rw [← Finset.coe_image, Set.ncard_coe_finset] at h
    simpa [M, supports] using h
  have hcount : supports.card ≤ (m + 1) ^ d := by
    rw [← Fintype.card_coe]
    exact (Fintype.card_le_of_injective
      (fun S : supports => (⟨S.val, by
        obtain ⟨mon, hmon, hS⟩ := Finset.mem_image.mp S.property
        rw [← hS]
        exact hcard mon hmon⟩ : {T : Finset (Fin m) // T.card ≤ d}))
      fun _ _ h =>
        Subtype.ext (congrArg (fun T : {T : Finset (Fin m) // T.card ≤ d} => T.val) h)).trans
      (card_finset_card_le_le_pow m d)
  exact (hrank.symm.trans_le hrank_le).trans hcount

/-- **Equality degree-reduction lower bound**
([BogdanovEtAl2023], Proposition 4.2, `arXiv:2310.00334v4`, §4):
Over any field `F` (including `ZMod 2` and `ℝ`), for all `1 ≤ m`,
`ENNReal.ofReal (n / log₂(m + 1)) ≤ (d_EQ(n, m) : ℝ≥0∞)` (holding trivially as `≤ ⊤` whenever no
`m`-bit protocol exists). -/
theorem div_logb_le_polyBSMDeg_equality (F : Type*) [Field F]
    {n m : ℕ} (hm : 1 ≤ m) :
    ENNReal.ofReal ((n : ℝ) / Real.logb 2 ((m : ℝ) + 1)) ≤
      (polyBSMDeg F m (equality (X := Fin n → Bool)) : ℝ≥0∞) := by
  cases hdeg : polyBSMDeg F m (equality (X := Fin n → Bool)) with
  | top => simp
  | coe d =>
    obtain ⟨P⟩ := (polyBSMDeg_le_iff F).mp hdeg.le
    have hpowR : (2 : ℝ) ^ n ≤ ((m : ℝ) + 1) ^ d := by
      exact_mod_cast two_pow_le_of_polyBSMProtocol_equality P
    have hlog_pos : 0 < Real.logb 2 ((m : ℝ) + 1) :=
      Real.logb_pos (by norm_num) (by cast_linarith)
    have hreal : (n : ℝ) / Real.logb 2 ((m : ℝ) + 1) ≤ (d : ℝ) := by
      rw [div_le_iff₀ hlog_pos]
      real_log [hpowR, Real.logb]
    simpa only [ENat.toENNReal_coe, ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hreal

end LowerBound

/-! ### Tight Bound for Polynomial Message Length -/

/-- **Tight degree bound for polynomial message length**
([BogdanovEtAl2023], Corollary 4.3, `arXiv:2310.00334v4`, §4):
Over any field `F`, for every constant `C > 1`, `d(n, ⌊n ^ C⌋) = Θ(n / log₂ n)`. Because
`ENat.toNat ⊤ = 0`, the lower bound also implies `maxPolyBSMDeg F n ⌊(n : ℝ) ^ C⌋₊ ≠ ⊤`
eventually. -/
theorem maxPolyBSMDeg_poly_isTheta (F : Type*) [Field F] {C : ℝ} (hC : 1 < C) :
    (fun n : ℕ => ((maxPolyBSMDeg F n ⌊(n : ℝ) ^ C⌋₊).toNat : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) / Real.logb 2 (n : ℝ)) := by
  have hC1 : 0 < C - 1 := sub_pos.mpr hC
  have hev_small : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ C < (2 : ℝ) ^ n := by
    filter_upwards [Filter.eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
        (Real.eventually_mul_rpow_le_rpow_rpow 2 C one_lt_two one_pos one_pos)] with n hn h2
    rw [one_mul, Real.rpow_one, Real.rpow_natCast] at h2
    linarith [Real.rpow_pos_of_pos (by exact_mod_cast hn : (0 : ℝ) < n) C]
  have hev_big : ∀ᶠ n : ℕ in Filter.atTop, (4 : ℝ) ≤ (n : ℝ) ^ (C - 1) :=
    ((tendsto_rpow_atTop hC1).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  have hev_all : ∀ᶠ n : ℕ in Filter.atTop,
      2 ≤ n ∧
      (n : ℝ) / Real.logb 2 (n : ℝ) ≤
        (2 * C) * ((maxPolyBSMDeg F n ⌊(n : ℝ) ^ C⌋₊).toNat : ℝ) ∧
      ((maxPolyBSMDeg F n ⌊(n : ℝ) ^ C⌋₊).toNat : ℝ) ≤
        (24 / (C - 1)) * ((n : ℝ) / Real.logb 2 (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 4, hev_small, hev_big] with n hn4 hsm hbg
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
    have hnC_eq : (n : ℝ) ^ C = (n : ℝ) * (n : ℝ) ^ (C - 1) := by
      rw [← Real.rpow_one_add' hn_pos.le (by linarith)]
      congr 1
      ring
    have hnC_ge : 4 * (n : ℝ) ≤ (n : ℝ) ^ C := by nlinarith
    have hfl_gt : n < ⌊(n : ℝ) ^ C⌋₊ := by
      have h2 : n + 1 ≤ ⌊(n : ℝ) ^ C⌋₊ := Nat.le_floor (by cast_linarith)
      omega
    have hfl_lt : ⌊(n : ℝ) ^ C⌋₊ < 2 ^ n :=
      (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast hsm)
    have hupper_enn := maxPolyBSMDeg_le_twelve_mul_div_logb F hfl_gt hfl_lt
    have hfin : maxPolyBSMDeg F n ⌊(n : ℝ) ^ C⌋₊ ≠ ⊤ :=
      ENat.toENNReal_ne_top.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper_enn)
    have hcast : (maxPolyBSMDeg F n ⌊(n : ℝ) ^ C⌋₊ : ℝ≥0∞) =
        ENNReal.ofReal ((maxPolyBSMDeg F n ⌊(n : ℝ) ^ C⌋₊).toNat : ℝ) := by
      rw [ENNReal.ofReal_natCast, ← ENat.toENNReal_coe, ENat.natCast_toNat hfin]
    have hlog_div_pos : 0 < Real.logb 2 ((⌊(n : ℝ) ^ C⌋₊ : ℝ) / (n : ℝ)) :=
      Real.logb_pos (by norm_num) ((one_lt_div hn_pos).mpr (by exact_mod_cast hfl_gt))
    rw [hcast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hupper_enn
    have hlower_enn : ENNReal.ofReal ((n : ℝ) / Real.logb 2 ((⌊(n : ℝ) ^ C⌋₊ : ℝ) + 1)) ≤
        (maxPolyBSMDeg F n ⌊(n : ℝ) ^ C⌋₊ : ℝ≥0∞) :=
      (div_logb_le_polyBSMDeg_equality F (by omega)).trans
        (ENat.toENNReal_mono (polyBSMDeg_le_maxPolyBSMDeg F (equality (X := Fin n → Bool))))
    rw [hcast, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at hlower_enn
    have hlog_ub : Real.logb 2 ((⌊(n : ℝ) ^ C⌋₊ : ℝ) + 1) ≤ (2 * C) * Real.logb 2 (n : ℝ) := by
      have hfl_le : (⌊(n : ℝ) ^ C⌋₊ : ℝ) ≤ (n : ℝ) ^ C := Nat.floor_le (by positivity)
      have hle2 : (⌊(n : ℝ) ^ C⌋₊ : ℝ) + 1 ≤ (n : ℝ) ^ (2 * C) := by
        have hpow : (n : ℝ) ^ (2 * C) = (n : ℝ) ^ C * (n : ℝ) ^ C := by real_log
        cast_nlinarith
      real_log [hle2, Real.logb]
    have hlog_lb : ((C - 1) / 2) * Real.logb 2 (n : ℝ) ≤
        Real.logb 2 ((⌊(n : ℝ) ^ C⌋₊ : ℝ) / (n : ℝ)) := by
      have hfl_ge : (n : ℝ) ^ C - 1 < (⌊(n : ℝ) ^ C⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      have hhalf : (n : ℝ) ^ ((C - 1) / 2) ≤ (⌊(n : ℝ) ^ C⌋₊ : ℝ) / (n : ℝ) := by
        have h1 : (n : ℝ) ^ ((C - 1) / 2) * (n : ℝ) ^ ((C - 1) / 2) = (n : ℝ) ^ (C - 1) := by
          real_log
        have h2 : (2 : ℝ) ≤ (n : ℝ) ^ ((C - 1) / 2) := by
          nlinarith [Real.rpow_nonneg hn_pos.le ((C - 1) / 2)]
        rw [le_div_iff₀ hn_pos]
        cast_nlinarith
      simpa [Real.logb_rpow_eq_mul_logb_of_pos hn_pos] using
        Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos hn_pos _) hhalf
    have hlog_m_pos : 0 < Real.logb 2 ((⌊(n : ℝ) ^ C⌋₊ : ℝ) + 1) :=
      Real.logb_pos (by norm_num) (by cast_linarith [show 1 ≤ ⌊(n : ℝ) ^ C⌋₊ by omega])
    refine ⟨by omega, ?_, ?_⟩
    · have hmul : (n : ℝ) / ((2 * C) * Real.logb 2 (n : ℝ)) ≤
          ((maxPolyBSMDeg F n ⌊(n : ℝ) ^ C⌋₊).toNat : ℝ) :=
        (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hlog_m_pos hlog_ub).trans hlower_enn
      rw [div_mul_eq_div_div_swap, div_le_iff₀ (by positivity)] at hmul
      linarith
    · calc ((maxPolyBSMDeg F n ⌊(n : ℝ) ^ C⌋₊).toNat : ℝ)
          ≤ 12 * (n : ℝ) / Real.logb 2 ((⌊(n : ℝ) ^ C⌋₊ : ℝ) / (n : ℝ)) := hupper_enn
        _ ≤ 12 * (n : ℝ) / (((C - 1) / 2) * Real.logb 2 (n : ℝ)) := by gcongr
        _ = (24 / (C - 1)) * ((n : ℝ) / Real.logb 2 (n : ℝ)) := by
            have : C - 1 ≠ 0 := by linarith
            field_simp
            ring
  have hdiv_nonneg : ∀ {n : ℕ}, 2 ≤ n → 0 ≤ (n : ℝ) / Real.logb 2 (n : ℝ) := fun {n} hn2 =>
    div_nonneg (Nat.cast_nonneg _)
      (Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))).le
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨24 / (C - 1), hev_all.mono fun n ⟨hn2, _, hub⟩ => ?_⟩,
    Asymptotics.isBigO_iff.mpr ⟨2 * C, hev_all.mono fun n ⟨hn2, hlb, _⟩ => ?_⟩⟩
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (hdiv_nonneg hn2)]
    exact hub
  · rw [Real.norm_of_nonneg (hdiv_nonneg hn2), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact hlb

end Cslib.Communication.BSM
