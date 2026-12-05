/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RSAHalfPredicate
public import CslibFrontier.Crypto.Computational.RSALeastSignificantBit
public import CslibFrontier.Crypto.Computational.RSASignature.Concrete
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PPT

/-!
# Concrete `(t, ε)` security of RSA least-significant-bit and half-predicate prediction

This module lifts the certified doubling reductions `Cslib.Crypto.lsbInverter`
(`CslibFrontier.Crypto.Computational.RSALeastSignificantBit`) and
`Cslib.Crypto.halfToLSBPredictor` (`CslibFrontier.Crypto.Computational.RSAHalfPredicate`) into
quantitative concrete `Game.SuccWithin` security bounds.

Unlike the noiseless impossibility theorems in the base modules (which rule out predictors that
are exact on every residue `z : Fin N`), we prove a quantitative average-case union bound over the
`N.size` doubling queries:

* Because multiplication by `2 ^ k` is a bijection on `Fin N` for every odd `N`, each doubling
  query `2 ^ ((k + 1) * e) * y % N` (for `lsbInverter`) and `2 ^ (k * e) * y % N` (for
  `lsbInverter (halfToLSBPredictor H)`, via `lsbInverter_halfToLSBPredictor`) has the same uniform
  marginal distribution as `rsaLSBGame` and `rsaHalfGame`.
* A subtraction-free union bound across the `N.size` queries yields
  `1 ≤ succProbability (rsaInversionGame gen (lsbInverter P) n) + maxBits * (1 - succProbability
  (rsaLSBGame gen P n))` (and the exact analogue for `halfInverter H` and `rsaHalfGame gen H n`)
  whenever every `desc ∈ (gen n).support` is odd with `desc.modulus.size ≤ maxBits`.
* Rearranging gives explicit concrete `Game.SuccWithin` bounds strictly below `1`:
  `succProbability (rsaLSBGame gen P n) ≤ 1 - (1 - ε_rsa) / maxBits` and
  `succProbability (rsaHalfGame gen H n) ≤ 1 - (1 - ε_rsa) / maxBits` (so an average-case
  predictor cannot err with probability smaller than `(1 - ε_rsa) / maxBits`).

## Main definitions

* `Cslib.Crypto.RSABitConcrete.WithinRSAPredictorTime`,
  `Cslib.Crypto.RSABitConcrete.WithinRSAPredictorTimeUpTo`: concrete halting-step predicates on
  `RSAPredictor`.
* `Cslib.Crypto.RSABitConcrete.rsaHalfGame`: the RSA half-predicate prediction game.
* `Cslib.Crypto.RSABitConcrete.halfInverter`: the composed half-predicate inverter
  `lsbInverter (halfToLSBPredictor H)`.

## Main results

* `Cslib.Crypto.RSABitConcrete.isPPT_halfInverter`: uniform strict-PPT certificate for
  `halfInverter H`.
* `Cslib.Crypto.RSABitConcrete.one_le_succProbability_lsbInverter_add_mul_lsbError`,
  `Cslib.Crypto.RSABitConcrete.succProbability_rsaLSBGame_le_of_lsbInverter`: quantitative
  average-case union bound for `lsbInverter`.
* `Cslib.Crypto.RSABitConcrete.one_le_succProbability_halfInverter_add_mul_halfError`,
  `Cslib.Crypto.RSABitConcrete.succProbability_rsaHalfGame_le_of_halfInverter`: quantitative
  average-case union bound for `halfInverter`.
* `Cslib.Crypto.RSABitConcrete.exists_withinRSATime_lsbInverter`,
  `Cslib.Crypto.RSABitConcrete.exists_withinRSATimeUpTo_lsbInverter`,
  `Cslib.Crypto.RSABitConcrete.exists_withinRSATime_halfInverter`,
  `Cslib.Crypto.RSABitConcrete.exists_withinRSATimeUpTo_halfInverter`: monotone polynomial halting
  step schedules.
* `Cslib.Crypto.RSABitConcrete.succWithin_rsaLSBGame_of_rsa`,
  `Cslib.Crypto.RSABitConcrete.succWithin_rsaHalfGame_of_rsa`,
  `Cslib.Crypto.RSABitConcrete.succProbability_rsaLSBGame_le_of_rsaWithinTimeUpTo`,
  `Cslib.Crypto.RSABitConcrete.succProbability_rsaHalfGame_le_of_rsaWithinTimeUpTo`: concrete
  `(t, ε)` `Game.SuccWithin` bounds for RSA LSB and half-predicate prediction.
* `Cslib.Crypto.RSABitConcrete.not_alwaysCorrect_lsbPredictor_of_rsaWithinTimeUpTo`,
  `Cslib.Crypto.RSABitConcrete.not_alwaysCorrect_halfPredictor_of_rsaWithinTimeUpTo`: concrete
  finite impossibility of always-correct PPT predictors whenever `ε_rsa < 1`.
* `Cslib.Crypto.RSABitConcrete.not_frequently_alwaysCorrect_lsbPredictor_of_withinRSATime`,
  `Cslib.Crypto.RSABitConcrete.not_frequently_alwaysCorrect_halfPredictor_of_withinRSATime`:
  asymptotic recovery.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 12.5.3, pp. 443–445.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Exercise 12.21, pp. 519–520.
-/

public section

namespace Cslib.Crypto.RSABitConcrete

open Probability Turing.MultiTapeTM Cslib.Crypto.RSAConcrete
open scoped NNReal ENNReal

/-! ### Resource predicates, half-predicate game, and composed inverter -/

/-- Length-schedule halting step predicate on an `RSAPredictor`: one uniform halting fair-coin
machine reads `encRSAInput` and outputs a bit within `T (encRSAInput x).length` steps. -/
@[expose] def WithinRSAPredictorTime (_n : ℕ) (T : ℕ → ℕ) (P : RSAPredictor) : Prop :=
  ComputesInTimeOn encRSAInput encBool (fun x => T (encRSAInput x).length)
    (fun x => P x.secParam x.publicKey x.challenge)

/-- Scalar halting step predicate on an `RSAPredictor` up to encoded input bit length `maxLen n`
(non-degenerate, supplied by the caller). -/
@[expose] def WithinRSAPredictorTimeUpTo (maxLen : ℕ → ℕ) (n t : ℕ) (P : RSAPredictor) : Prop :=
  ∃ T : ℕ → ℕ, (∀ m ≤ maxLen n, T m ≤ t) ∧ WithinRSAPredictorTime n T P

/-- The RSA half-predicate prediction experiment ([BonehShoup2023], Exercise 12.21, pp. 519–520):
sample `desc ← gen n` and uniform `x : Fin desc.modulus`, feed `(pk, x ^ e % N)` to `predictor`,
and accept when it returns `decide (N < 2 * x)`. -/
@[expose] noncomputable def rsaHalfGame (gen : RSAGen) (predictor : RSAPredictor) (n : ℕ) :
    Game := do
  let desc ← gen n
  ProbComp.eval (predictionExperiment (ProbComp.uniform (Fin desc.modulus)) desc.publicKey.eval
    (fun x => decide (desc.modulus < 2 * x)) (predictor n desc.publicKey))

/-- `rsaHalfGame` written out as a bind over `gen n` and uniform `x : Fin desc.modulus`. -/
theorem rsaHalfGame_eq (gen : RSAGen) (predictor : RSAPredictor) (n : ℕ) :
    rsaHalfGame gen predictor n = (do
      let desc ← gen n
      let x ← PMF.uniformOfFintype (Fin desc.modulus)
      let guess ← ProbComp.eval (predictor n desc.publicKey (desc.publicKey.eval x))
      return guess == decide (desc.modulus < 2 * x)) := by
  simp only [rsaHalfGame, predictionExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  rfl

/-- The RSA inverter built from a half-predicate predictor `H` via `halfToLSBPredictor` and
`lsbInverter`. -/
@[expose] noncomputable def halfInverter (H : RSAPredictor) : RSAInverter :=
  lsbInverter (halfToLSBPredictor H)

/-- `halfInverter H` is a uniform strict PPT `RSAInverter` whenever `H` is PPT. -/
theorem isPPT_halfInverter {H : RSAPredictor} (hH : H.IsPPT) : (halfInverter H).IsPPT :=
  isPPT_lsbInverter (isPPT_halfToLSBPredictor hH)

/-! ### Odd-modulus doubling bijection and subtraction-free `List.mapM` union bound -/

private theorem two_mul_half_modEq_one {N : ℕ} (hN : Odd N) :
    2 * ((N + 1) / 2) ≡ 1 [MOD N] := by
  obtain ⟨t, rfl⟩ := hN
  rw [Nat.ModEq, show (2 * t + 1 + 1) / 2 = t + 1 by omega,
    show 2 * (t + 1) = 1 + (2 * t + 1) * 1 by omega, Nat.add_mul_mod_self_left]

private def mulTwoPowEquiv {N : ℕ} (hN : Odd N) (k : ℕ) : Fin N ≃ Fin N where
  toFun x := ⟨2 ^ k * x % N, Nat.mod_lt _ x.pos⟩
  invFun y := ⟨((N + 1) / 2) ^ k * y % N, Nat.mod_lt _ y.pos⟩
  left_inv x := by
    ext
    have hinv := (two_mul_half_modEq_one hN).pow k
    have hmul : ((N + 1) / 2) ^ k * (2 ^ k * x % N) ≡ x [MOD N] :=
      calc ((N + 1) / 2) ^ k * (2 ^ k * x % N)
          ≡ ((N + 1) / 2) ^ k * (2 ^ k * x) [MOD N] :=
            Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
        _ = (2 * ((N + 1) / 2)) ^ k * x := by rw [mul_pow]; ring
        _ ≡ 1 ^ k * x [MOD N] := hinv.mul_right x
        _ = x := by rw [one_pow, one_mul]
    exact Eq.trans hmul (Nat.mod_eq_of_lt x.isLt)
  right_inv y := by
    ext
    have hinv := (two_mul_half_modEq_one hN).pow k
    have hmul : 2 ^ k * (((N + 1) / 2) ^ k * y % N) ≡ y [MOD N] :=
      calc 2 ^ k * (((N + 1) / 2) ^ k * y % N)
          ≡ 2 ^ k * (((N + 1) / 2) ^ k * y) [MOD N] :=
            Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
        _ = (2 * ((N + 1) / 2)) ^ k * y := by rw [mul_pow]; ring
        _ ≡ 1 ^ k * y [MOD N] := hinv.mul_right y
        _ = y := by rw [one_pow, one_mul]
    exact Eq.trans hmul (Nat.mod_eq_of_lt y.isLt)

private theorem eval_mapM_cons_apply {α β : Type} (f : α → ProbComp β)
    (a : α) (list : List α) (y : β) (ys : List β) :
    ProbComp.eval ((a :: list).mapM f) (y :: ys) =
      ProbComp.eval (f a) y * ProbComp.eval (list.mapM f) ys := by
  rw [List.mapM_cons]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply, PMF.pure_apply,
    List.cons.injEq]
  rw [tsum_eq_single y (fun b hb => by simp [hb.symm])]
  congr 1
  rw [tsum_eq_single ys (fun bs hbs => by simp [hbs.symm])]
  simp

private theorem one_le_eval_mapM_add_sum_false {α : Type}
    (f : α → ProbComp Bool) (g : α → Bool) :
    ∀ list : List α,
      (1 : ℝ≥0∞) ≤ ProbComp.eval (list.mapM f) (list.map g) +
        (list.map fun a => ProbComp.eval (f a) (!g a)).sum
  | [] => by simp
  | a :: list => by
    rw [List.map_cons, List.map_cons, List.sum_cons, eval_mapM_cons_apply]
    set p := ProbComp.eval (f a) (g a)
    set e := ProbComp.eval (f a) (!g a)
    set q := ProbComp.eval (list.mapM f) (list.map g)
    set E := (list.map fun b => ProbComp.eval (f b) (!g b)).sum
    have hpe : p + e = 1 := by
      cases hga : g a
      · simpa only [p, e, hga, Bool.not_false, add_comm] using
          PMF.apply_true_add_apply_false (ProbComp.eval (f a))
      · simpa only [p, e, hga, Bool.not_true] using
          PMF.apply_true_add_apply_false (ProbComp.eval (f a))
    have hp1 : p ≤ 1 := PMF.coe_le_one _ _
    have ih : (1 : ℝ≥0∞) ≤ q + E := one_le_eval_mapM_add_sum_false f g list
    calc (1 : ℝ≥0∞) = p + e := hpe.symm
      _ = p * 1 + e := by rw [mul_one]
      _ ≤ p * (q + E) + e := add_le_add (mul_le_mul_of_nonneg_left ih zero_le) le_rfl
      _ = p * q + p * E + e := by rw [mul_add]
      _ ≤ p * q + 1 * E + e :=
          add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hp1 zero_le)) le_rfl
      _ = p * q + (e + E) := by rw [one_mul]; ring

private theorem sum_map_range_eq_finset_sum (m : ℕ) (h : ℕ → ℝ≥0∞) :
    ((List.range m).map h).sum = ∑ k ∈ Finset.range m, h k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private theorem rsaInversionGame_pure_true_eq (A : RSAInverter) (n : ℕ) (desc : RSADesc) :
    (rsaInversionGame (fun _ => PMF.pure desc) A n) true =
      (desc.modulus : ℝ≥0∞)⁻¹ *
        ∑ x : Fin desc.modulus,
          ProbComp.eval (A n desc.publicKey (desc.publicKey.eval x)) x := by
  rw [rsaInversionGame_eq]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.bind_apply,
    PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.pure_apply, tsum_fintype,
    ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
  simp

private theorem predGame_pure_false_eq (pred : (N : ℕ) → Fin N → Bool)
    (P : RSAPredictor) (n : ℕ) (desc : RSADesc) :
    (ProbComp.eval (predictionExperiment (ProbComp.uniform (Fin desc.modulus))
        desc.publicKey.eval (pred desc.modulus) (P n desc.publicKey))) false =
      (desc.modulus : ℝ≥0∞)⁻¹ *
        ∑ z : Fin desc.modulus,
          ProbComp.eval (P n desc.publicKey (desc.publicKey.eval z)) (!(pred desc.modulus z)) := by
  simp only [predictionExperiment, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.pure_apply, tsum_fintype,
    ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single (!(pred desc.modulus z))
    (fun b _ hb => by cases b <;> cases h : pred desc.modulus z <;> simp_all) (by simp)]
  cases pred desc.modulus z <;> simp

private theorem one_le_doublingInverter_apply_add_sum
    {pred : (N : ℕ) → Fin N → Bool} {shift : ℕ} {P : RSAPredictor} {n : ℕ}
    {pk : RSAPublicKey} (hN : Odd pk.N) (x : Fin pk.N)
    (hrec : lsbRecover pk.N pk.N.size
      ((List.range pk.N.size).map fun k =>
        pred pk.N (mulTwoPowEquiv hN (k + shift) x)) = (x : ℕ)) :
    (1 : ℝ≥0∞) ≤
      ProbComp.eval (do
        let bits ← (List.range pk.N.size).mapM fun k =>
          P n pk (pk.eval (mulTwoPowEquiv hN (k + shift) x))
        return ⟨lsbRecover pk.N pk.N.size bits % pk.N, Nat.mod_lt _ x.pos⟩) x +
      ∑ k ∈ Finset.range pk.N.size,
        ProbComp.eval (P n pk (pk.eval (mulTwoPowEquiv hN (k + shift) x)))
          (!(pred pk.N (mulTwoPowEquiv hN (k + shift) x))) := by
  let f : ℕ → ProbComp Bool := fun k => P n pk (pk.eval (mulTwoPowEquiv hN (k + shift) x))
  let g : ℕ → Bool := fun k => pred pk.N (mulTwoPowEquiv hN (k + shift) x)
  have hfin : (⟨lsbRecover pk.N pk.N.size ((List.range pk.N.size).map g) % pk.N,
      Nat.mod_lt _ x.pos⟩ : Fin pk.N) = x :=
    Fin.ext ((congrArg (· % pk.N) hrec).trans (Nat.mod_eq_of_lt x.isLt))
  have hle : ProbComp.eval ((List.range pk.N.size).mapM f) ((List.range pk.N.size).map g) ≤
      ProbComp.eval (do
        let bits ← (List.range pk.N.size).mapM f
        return ⟨lsbRecover pk.N pk.N.size bits % pk.N, Nat.mod_lt _ x.pos⟩) x := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ ((List.range pk.N.size).map g))
    simp [hfin]
  rw [← sum_map_range_eq_finset_sum]
  exact (one_le_eval_mapM_add_sum_false f g (List.range pk.N.size)).trans (add_le_add hle le_rfl)

private theorem one_le_doublingInverter_desc_ennreal
    {pred : (N : ℕ) → Fin N → Bool} {shift : ℕ} {A : RSAInverter} {P : RSAPredictor}
    {n : ℕ} {desc : RSADesc} (hN : Odd desc.modulus)
    (hform : ∀ x : Fin desc.modulus,
      A n desc.publicKey (desc.publicKey.eval x) = (do
        let bits ← (List.range desc.modulus.size).mapM fun k =>
          P n desc.publicKey (desc.publicKey.eval (mulTwoPowEquiv hN (k + shift) x))
        return ⟨lsbRecover desc.modulus desc.modulus.size bits % desc.modulus,
          Nat.mod_lt _ x.pos⟩))
    (hrec : ∀ x : Fin desc.modulus,
      lsbRecover desc.modulus desc.modulus.size
        ((List.range desc.modulus.size).map fun k =>
          pred desc.modulus (mulTwoPowEquiv hN (k + shift) x)) = (x : ℕ)) :
    (1 : ℝ≥0∞) ≤
      (rsaInversionGame (fun _ => PMF.pure desc) A n) true +
        (desc.modulus.size : ℝ≥0∞) *
          (ProbComp.eval (predictionExperiment (ProbComp.uniform (Fin desc.modulus))
            desc.publicKey.eval (pred desc.modulus) (P n desc.publicKey))) false := by
  have hpos : (desc.modulus : ℝ≥0∞) ≠ 0 := by exact_mod_cast desc.modulus_pos.ne'
  have htop : (desc.modulus : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsum :
      (desc.modulus : ℝ≥0∞) ≤
        (∑ x : Fin desc.modulus,
          ProbComp.eval (A n desc.publicKey (desc.publicKey.eval x)) x) +
        (desc.modulus.size : ℝ≥0∞) *
          ∑ z : Fin desc.modulus,
            ProbComp.eval (P n desc.publicKey (desc.publicKey.eval z))
              (!(pred desc.modulus z)) := by
    calc (desc.modulus : ℝ≥0∞) = ∑ _x : Fin desc.modulus, (1 : ℝ≥0∞) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∑ x : Fin desc.modulus,
            (ProbComp.eval (A n desc.publicKey (desc.publicKey.eval x)) x +
              ∑ k ∈ Finset.range desc.modulus.size,
                ProbComp.eval (P n desc.publicKey
                    (desc.publicKey.eval (mulTwoPowEquiv hN (k + shift) x)))
                  (!(pred desc.modulus (mulTwoPowEquiv hN (k + shift) x)))) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [hform x]
          exact one_le_doublingInverter_apply_add_sum (pred := pred) (shift := shift)
            (P := P) (n := n) (pk := desc.publicKey) hN x (hrec x)
      _ = (∑ x : Fin desc.modulus,
            ProbComp.eval (A n desc.publicKey (desc.publicKey.eval x)) x) +
          ∑ k ∈ Finset.range desc.modulus.size,
            ∑ x : Fin desc.modulus,
              ProbComp.eval (P n desc.publicKey
                  (desc.publicKey.eval (mulTwoPowEquiv hN (k + shift) x)))
                (!(pred desc.modulus (mulTwoPowEquiv hN (k + shift) x))) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
      _ = _ := by
          congr 1
          have hshift (k : ℕ) :
              (∑ x : Fin desc.modulus,
                ProbComp.eval (P n desc.publicKey
                    (desc.publicKey.eval (mulTwoPowEquiv hN (k + shift) x)))
                  (!(pred desc.modulus (mulTwoPowEquiv hN (k + shift) x)))) =
              ∑ z : Fin desc.modulus,
                ProbComp.eval (P n desc.publicKey (desc.publicKey.eval z))
                  (!(pred desc.modulus z)) :=
            Fintype.sum_equiv (mulTwoPowEquiv hN (k + shift)) _ _ fun _ => rfl
          simp_rw [hshift]
          simp [Finset.sum_const, Finset.card_range]
  calc (1 : ℝ≥0∞) = (desc.modulus : ℝ≥0∞)⁻¹ * (desc.modulus : ℝ≥0∞) :=
        (ENNReal.inv_mul_cancel hpos htop).symm
    _ ≤ (desc.modulus : ℝ≥0∞)⁻¹ * _ := mul_le_mul_of_nonneg_left hsum zero_le
    _ = _ := by
        rw [mul_add, rsaInversionGame_pure_true_eq, predGame_pure_false_eq]
        ring

private theorem one_le_succProbability_of_desc_bound
    {gen : RSAGen} {A : RSAInverter} {pred : (N : ℕ) → Fin N → Bool}
    {P : RSAPredictor} {n maxBits : ℕ}
    (hdesc : ∀ desc ∈ (gen n).support,
      (1 : ℝ≥0∞) ≤
        (rsaInversionGame (fun _ => PMF.pure desc) A n) true +
          (maxBits : ℝ≥0∞) *
            (ProbComp.eval (predictionExperiment (ProbComp.uniform (Fin desc.modulus))
              desc.publicKey.eval (pred desc.modulus) (P n desc.publicKey))) false) :
    let predGame : Game := do
      let desc ← gen n
      ProbComp.eval (predictionExperiment (ProbComp.uniform (Fin desc.modulus))
        desc.publicKey.eval (pred desc.modulus) (P n desc.publicKey))
    (1 : ℝ≥0) ≤
      Game.succProbability (rsaInversionGame gen A n) +
        (maxBits : ℝ≥0) * (1 - Game.succProbability predGame) := by
  intro predGame
  have henn :
      (1 : ℝ≥0∞) ≤
        (rsaInversionGame gen A n) true + (maxBits : ℝ≥0∞) * predGame false := by
    have hinv : (rsaInversionGame gen A n) true =
        ∑' desc, gen n desc * (rsaInversionGame (fun _ => PMF.pure desc) A n) true := by
      simp only [rsaInversionGame, PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_apply]
    have hpred : predGame false =
        ∑' desc, gen n desc *
          (ProbComp.eval (predictionExperiment (ProbComp.uniform (Fin desc.modulus))
            desc.publicKey.eval (pred desc.modulus) (P n desc.publicKey))) false := by
      simp only [predGame, PMF.monad_bind_eq_bind, PMF.bind_apply]
    rw [hinv, hpred, ← ENNReal.tsum_mul_left,
      ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable, ← PMF.tsum_coe (gen n)]
    refine CompleteLattice.summable.tsum_le_tsum (fun desc => ?_) CompleteLattice.summable
    by_cases hmem : desc ∈ (gen n).support
    · calc gen n desc = gen n desc * 1 := (mul_one _).symm
        _ ≤ gen n desc * _ := mul_le_mul_of_nonneg_left (hdesc desc hmem) zero_le
        _ = _ := by rw [mul_add, mul_left_comm]
    · simp only [PMF.mem_support_iff, not_not] at hmem
      simp [hmem]
  have hfalse_nn : (predGame false).toNNReal = 1 - Game.succProbability predGame := by
    have hsum : Game.succProbability predGame + (predGame false).toNNReal = 1 := by
      unfold Game.succProbability
      rw [← ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        PMF.apply_true_add_apply_false]
      simp
    exact eq_tsub_of_add_eq (add_comm (Game.succProbability predGame) _ ▸ hsum)
  have hnn := ENNReal.toNNReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)⟩) henn
  rw [ENNReal.toNNReal_one, ENNReal.toNNReal_add (PMF.apply_ne_top _ _)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)),
    ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast, hfalse_nn] at hnn
  exact hnn

private theorem succProbability_le_of_one_le_add_mul {s r : ℝ≥0} {m : ℕ}
    (hs1 : s ≤ 1) (hm : 0 < m) (h1 : (1 : ℝ≥0) ≤ r + (m : ℝ≥0) * (1 - s)) :
    s ≤ 1 - (1 - r) / (m : ℝ≥0) := by
  have hm' : (0 : ℝ≥0) < (m : ℝ≥0) := by exact_mod_cast hm
  have hsub : 1 - r ≤ (m : ℝ≥0) * (1 - s) := tsub_le_iff_left.mpr h1
  have hdiv : (1 - r) / (m : ℝ≥0) ≤ 1 - s := by
    rw [div_le_iff₀ hm', mul_comm]
    exact hsub
  exact le_tsub_of_add_le_right (by
    calc s + (1 - r) / (m : ℝ≥0) ≤ s + (1 - s) := add_le_add le_rfl hdiv
      _ = 1 := add_tsub_cancel_of_le hs1)

/-- **Quantitative average-case union bound for `lsbInverter`:** whenever every key in
`(gen n).support` has an odd modulus of bit length at most `maxBits`, the RSA inversion success
probability of `lsbInverter P` plus `maxBits` times the average-case LSB prediction error
`1 - succProbability (rsaLSBGame gen P n)` is at least `1`. -/
theorem one_le_succProbability_lsbInverter_add_mul_lsbError
    (gen : RSAGen) (P : RSAPredictor) {n maxBits : ℕ}
    (hodd : ∀ desc ∈ (gen n).support, Odd desc.modulus ∧ desc.modulus.size ≤ maxBits) :
    (1 : ℝ≥0) ≤
      Game.succProbability (rsaInversionGame gen (lsbInverter P) n) +
        (maxBits : ℝ≥0) * (1 - Game.succProbability (rsaLSBGame gen P n)) := by
  refine one_le_succProbability_of_desc_bound (pred := fun _ z => (z : ℕ).testBit 0)
    (fun desc hdesc => ?_)
  obtain ⟨hN, hbits⟩ := hodd desc hdesc
  refine (one_le_doublingInverter_desc_ennreal (pred := fun _ z => (z : ℕ).testBit 0)
    (shift := 1) (A := lsbInverter P) (P := P) (n := n) hN ?_ ?_).trans (by gcongr)
  · intro x
    simp only [lsbInverter, lsbQueries, List.mapM_map, Function.comp_def]
    congr 1
    congr 1
    funext k
    congr 1
    ext
    simp only [RSAPublicKey.val_eval, mulTwoPowEquiv, Equiv.coe_fn_mk]
    exact (Nat.mod_mod _ _).trans (two_pow_mul_rsaEval desc.modulus desc.e (k + 1) x)
  · intro x
    exact lsbRecover_eq x.isLt (Nat.lt_size_self desc.modulus).le _
      (binaryValue_testBit_two_pow_mul_mod hN x.isLt desc.modulus.size)

/-- **Quantitative upper bound on `rsaLSBGame` from `lsbInverter`:** whenever `0 < maxBits` and
every modulus in `(gen n).support` is odd with bit length at most `maxBits`,
`succProbability (rsaLSBGame gen P n) ≤ 1 - (1 - succProbability (rsaInversionGame gen
(lsbInverter P) n)) / maxBits`. -/
theorem succProbability_rsaLSBGame_le_of_lsbInverter
    (gen : RSAGen) (P : RSAPredictor) {n maxBits : ℕ} (hpos : 0 < maxBits)
    (hodd : ∀ desc ∈ (gen n).support, Odd desc.modulus ∧ desc.modulus.size ≤ maxBits) :
    Game.succProbability (rsaLSBGame gen P n) ≤
      1 - (1 - Game.succProbability (rsaInversionGame gen (lsbInverter P) n)) /
        (maxBits : ℝ≥0) :=
  succProbability_le_of_one_le_add_mul (Game.succProbability_le_one _) hpos
    (one_le_succProbability_lsbInverter_add_mul_lsbError gen P hodd)

/-- **Quantitative average-case union bound for `halfInverter`:** whenever every key in
`(gen n).support` has an odd modulus of bit length at most `maxBits`, the RSA inversion success
probability of `halfInverter H` plus `maxBits` times the average-case half-predicate error
`1 - succProbability (rsaHalfGame gen H n)` is at least `1`. -/
theorem one_le_succProbability_halfInverter_add_mul_halfError
    (gen : RSAGen) (H : RSAPredictor) {n maxBits : ℕ}
    (hodd : ∀ desc ∈ (gen n).support, Odd desc.modulus ∧ desc.modulus.size ≤ maxBits) :
    (1 : ℝ≥0) ≤
      Game.succProbability (rsaInversionGame gen (halfInverter H) n) +
        (maxBits : ℝ≥0) * (1 - Game.succProbability (rsaHalfGame gen H n)) := by
  refine one_le_succProbability_of_desc_bound (pred := fun N z => decide (N < 2 * (z : ℕ)))
    (fun desc hdesc => ?_)
  obtain ⟨hN, hbits⟩ := hodd desc hdesc
  refine (one_le_doublingInverter_desc_ennreal (pred := fun N z => decide (N < 2 * (z : ℕ)))
    (shift := 0) (A := halfInverter H) (P := H) (n := n) hN ?_ ?_).trans (by gcongr)
  · intro x
    rw [halfInverter, lsbInverter_halfToLSBPredictor hN]
    congr 1
    congr 1
    funext k
    congr 1
    ext
    simp only [RSAPublicKey.val_eval, mulTwoPowEquiv, Equiv.coe_fn_mk, Nat.add_zero]
    exact two_pow_mul_rsaEval desc.modulus desc.e k x
  · intro x
    simpa only [mulTwoPowEquiv, Equiv.coe_fn_mk, Nat.add_zero, mul_comm (2 ^ _)] using
      lsbRecover_map_decide_lt_two_mul hN x.isLt (Nat.lt_size_self desc.modulus).le

/-- **Quantitative upper bound on `rsaHalfGame` from `halfInverter`:** whenever `0 < maxBits` and
every modulus in `(gen n).support` is odd with bit length at most `maxBits`,
`succProbability (rsaHalfGame gen H n) ≤ 1 - (1 - succProbability (rsaInversionGame gen
(halfInverter H) n)) / maxBits`. -/
theorem succProbability_rsaHalfGame_le_of_halfInverter
    (gen : RSAGen) (H : RSAPredictor) {n maxBits : ℕ} (hpos : 0 < maxBits)
    (hodd : ∀ desc ∈ (gen n).support, Odd desc.modulus ∧ desc.modulus.size ≤ maxBits) :
    Game.succProbability (rsaHalfGame gen H n) ≤
      1 - (1 - Game.succProbability (rsaInversionGame gen (halfInverter H) n)) /
        (maxBits : ℝ≥0) :=
  succProbability_le_of_one_le_add_mul (Game.succProbability_le_one _) hpos
    (one_le_succProbability_halfInverter_add_mul_halfError gen H hodd)

/-! ### Monotone polynomial halting schedules -/

/-- Extract a monotone polynomial halting step schedule for `lsbInverter P`. -/
theorem exists_withinRSATime_lsbInverter {P : RSAPredictor} (hP : P.IsPPT) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n, WithinRSATime n T_red (lsbInverter P) :=
  exists_withinRSATime (isPPT_lsbInverter hP)

/-- Extract a monotone polynomial scalar `WithinRSATimeUpTo maxLen` schedule for `lsbInverter P`. -/
theorem exists_withinRSATimeUpTo_lsbInverter (maxLen : ℕ → ℕ)
    {P : RSAPredictor} (hP : P.IsPPT) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n, WithinRSATimeUpTo maxLen n (T_red (maxLen n)) (lsbInverter P) :=
  exists_withinRSATimeUpTo maxLen (isPPT_lsbInverter hP)

/-- Extract a monotone polynomial halting step schedule for `halfInverter H`. -/
theorem exists_withinRSATime_halfInverter {H : RSAPredictor} (hH : H.IsPPT) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n, WithinRSATime n T_red (halfInverter H) :=
  exists_withinRSATime (isPPT_halfInverter hH)

/-- Extract a monotone polynomial scalar `WithinRSATimeUpTo maxLen` schedule for
`halfInverter H`. -/
theorem exists_withinRSATimeUpTo_halfInverter (maxLen : ℕ → ℕ)
    {H : RSAPredictor} (hH : H.IsPPT) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n, WithinRSATimeUpTo maxLen n (T_red (maxLen n)) (halfInverter H) :=
  exists_withinRSATimeUpTo maxLen (isPPT_halfInverter hH)

/-! ### Concrete `Game.SuccWithin` bounds for RSA LSB and half-predicate prediction -/

private theorem one_sub_div_mono_right {a b m : ℝ≥0} (hab : a ≤ b) :
    1 - (1 - a) / m ≤ 1 - (1 - b) / m :=
  tsub_le_tsub_left (div_le_div_of_nonneg_right (tsub_le_tsub_left hab 1) zero_le) 1

/-- **Concrete `Game.SuccWithin` bound for RSA LSB prediction:** under concrete
`WithinRSATimeUpTo maxLen` RSA inversion security with bound `ε_rsa` and odd moduli of bit length
at most `maxBits n > 0`, every predictor `P` within `WithinRSAPredictorTimeUpTo maxLen` whose
doubling inverter `lsbInverter P` halts within `redTime n t` steps satisfies
`succProbability (rsaLSBGame gen P n) ≤ 1 - (1 - ε_rsa n (redTime n t)) / maxBits n`. -/
theorem succWithin_rsaLSBGame_of_rsa
    (gen : RSAGen) (maxLen maxBits : ℕ → ℕ) {ε_rsa : ℕ → ℕ → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) (WithinRSATimeUpTo maxLen) ε_rsa)
    (hpos : ∀ n, 0 < maxBits n)
    (hodd : ∀ n, ∀ desc ∈ (gen n).support, Odd desc.modulus ∧ desc.modulus.size ≤ maxBits n)
    (redTime : ℕ → ℕ → ℕ) :
    Game.SuccWithin (rsaLSBGame gen)
      (fun n t P => WithinRSAPredictorTimeUpTo maxLen n t P ∧
        WithinRSATimeUpTo maxLen n (redTime n t) (lsbInverter P))
      (fun n t => 1 - (1 - ε_rsa n (redTime n t)) / (maxBits n : ℝ≥0)) := by
  rintro n t P ⟨_, hred⟩
  exact (succProbability_rsaLSBGame_le_of_lsbInverter gen P (hpos n) (hodd n)).trans
    (one_sub_div_mono_right (hrsa n (redTime n t) (lsbInverter P) hred))

/-- **Concrete `Game.SuccWithin` bound for RSA half-predicate prediction:** under concrete
`WithinRSATimeUpTo maxLen` RSA inversion security with bound `ε_rsa` and odd moduli of bit length
at most `maxBits n > 0`, every predictor `H` within `WithinRSAPredictorTimeUpTo maxLen` whose
doubling inverter `halfInverter H` halts within `redTime n t` steps satisfies
`succProbability (rsaHalfGame gen H n) ≤ 1 - (1 - ε_rsa n (redTime n t)) / maxBits n`. -/
theorem succWithin_rsaHalfGame_of_rsa
    (gen : RSAGen) (maxLen maxBits : ℕ → ℕ) {ε_rsa : ℕ → ℕ → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) (WithinRSATimeUpTo maxLen) ε_rsa)
    (hpos : ∀ n, 0 < maxBits n)
    (hodd : ∀ n, ∀ desc ∈ (gen n).support, Odd desc.modulus ∧ desc.modulus.size ≤ maxBits n)
    (redTime : ℕ → ℕ → ℕ) :
    Game.SuccWithin (rsaHalfGame gen)
      (fun n t H => WithinRSAPredictorTimeUpTo maxLen n t H ∧
        WithinRSATimeUpTo maxLen n (redTime n t) (halfInverter H))
      (fun n t => 1 - (1 - ε_rsa n (redTime n t)) / (maxBits n : ℝ≥0)) := by
  rintro n t H ⟨_, hred⟩
  exact (succProbability_rsaHalfGame_le_of_halfInverter gen H (hpos n) (hodd n)).trans
    (one_sub_div_mono_right (hrsa n (redTime n t) (halfInverter H) hred))

/-- **Scalar `(t, ε)` RSA LSB prediction bound for any uniform strict PPT predictor:** under
concrete `WithinRSATimeUpTo maxLen` security, every uniform strict PPT `RSAPredictor` admits a
monotone polynomial schedule `T_red` bounding its `rsaLSBGame` success probability by
`1 - (1 - ε_rsa n (T_red (maxLen n))) / maxBits n`. -/
theorem succProbability_rsaLSBGame_le_of_rsaWithinTimeUpTo
    (gen : RSAGen) (maxLen maxBits : ℕ → ℕ) {ε_rsa : ℕ → ℕ → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) (WithinRSATimeUpTo maxLen) ε_rsa)
    (hpos : ∀ n, 0 < maxBits n)
    (hodd : ∀ n, ∀ desc ∈ (gen n).support, Odd desc.modulus ∧ desc.modulus.size ≤ maxBits n)
    {P : RSAPredictor} (hP : P.IsPPT) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n, Game.succProbability (rsaLSBGame gen P n) ≤
        1 - (1 - ε_rsa n (T_red (maxLen n))) / (maxBits n : ℝ≥0) := by
  obtain ⟨T_red, hmono, hpoly, hwithin⟩ := exists_withinRSATimeUpTo_lsbInverter maxLen hP
  refine ⟨T_red, hmono, hpoly, fun n => ?_⟩
  exact (succProbability_rsaLSBGame_le_of_lsbInverter gen P (hpos n) (hodd n)).trans
    (one_sub_div_mono_right (hrsa n (T_red (maxLen n)) (lsbInverter P) (hwithin n)))

/-- **Scalar `(t, ε)` RSA half-predicate prediction bound for any uniform strict PPT predictor:**
under concrete `WithinRSATimeUpTo maxLen` security, every uniform strict PPT `RSAPredictor` admits
a monotone polynomial schedule `T_red` bounding its `rsaHalfGame` success probability by
`1 - (1 - ε_rsa n (T_red (maxLen n))) / maxBits n`. -/
theorem succProbability_rsaHalfGame_le_of_rsaWithinTimeUpTo
    (gen : RSAGen) (maxLen maxBits : ℕ → ℕ) {ε_rsa : ℕ → ℕ → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) (WithinRSATimeUpTo maxLen) ε_rsa)
    (hpos : ∀ n, 0 < maxBits n)
    (hodd : ∀ n, ∀ desc ∈ (gen n).support, Odd desc.modulus ∧ desc.modulus.size ≤ maxBits n)
    {H : RSAPredictor} (hH : H.IsPPT) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n, Game.succProbability (rsaHalfGame gen H n) ≤
        1 - (1 - ε_rsa n (T_red (maxLen n))) / (maxBits n : ℝ≥0) := by
  obtain ⟨T_red, hmono, hpoly, hwithin⟩ := exists_withinRSATimeUpTo_halfInverter maxLen hH
  refine ⟨T_red, hmono, hpoly, fun n => ?_⟩
  exact (succProbability_rsaHalfGame_le_of_halfInverter gen H (hpos n) (hodd n)).trans
    (one_sub_div_mono_right (hrsa n (T_red (maxLen n)) (halfInverter H) (hwithin n)))

/-! ### Concrete finite noiseless impossibility & asymptotic recovery -/

/-- **Concrete finite impossibility for always-correct RSA LSB predictors:** whenever concrete
`WithinRSATimeUpTo maxLen` RSA security gives `ε_rsa n t < 1` for every step budget `t`, no
uniform strict PPT predictor `P` can be always correct on all RSA images modulo odd keys in
`(gen n).support`. -/
theorem not_alwaysCorrect_lsbPredictor_of_rsaWithinTimeUpTo
    {gen : RSAGen} {maxLen : ℕ → ℕ} {ε_rsa : ℕ → ℕ → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) (WithinRSATimeUpTo maxLen) ε_rsa)
    {n : ℕ} (hε : ∀ t, ε_rsa n t < 1)
    (hodd : ∀ desc ∈ (gen n).support, Odd desc.modulus)
    {P : RSAPredictor} (hP : P.IsPPT) :
    ¬ ∀ desc ∈ (gen n).support, ∀ z : Fin desc.modulus,
      ProbComp.eval (P n desc.publicKey (desc.publicKey.eval z)) =
        PMF.pure ((z : ℕ).testBit 0) := by
  intro hcorr
  obtain ⟨T_red, _, _, hwithin⟩ := exists_withinRSATimeUpTo_lsbInverter maxLen hP
  have h1 := succProbability_rsaInversionGame_lsbInverter hodd hcorr
  have hle := hrsa n (T_red (maxLen n)) (lsbInverter P) (hwithin n)
  rw [h1] at hle
  exact not_lt_of_ge hle (hε (T_red (maxLen n)))

/-- **Concrete finite impossibility for always-correct RSA half-predicate predictors:** whenever
concrete `WithinRSATimeUpTo maxLen` RSA security gives `ε_rsa n t < 1` for every step budget `t`,
no uniform strict PPT predictor `H` can be always correct on all RSA images modulo odd keys in
`(gen n).support`. -/
theorem not_alwaysCorrect_halfPredictor_of_rsaWithinTimeUpTo
    {gen : RSAGen} {maxLen : ℕ → ℕ} {ε_rsa : ℕ → ℕ → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) (WithinRSATimeUpTo maxLen) ε_rsa)
    {n : ℕ} (hε : ∀ t, ε_rsa n t < 1)
    (hodd : ∀ desc ∈ (gen n).support, Odd desc.modulus)
    {H : RSAPredictor} (hH : H.IsPPT) :
    ¬ ∀ desc ∈ (gen n).support, ∀ w : Fin desc.modulus,
      ProbComp.eval (H n desc.publicKey (desc.publicKey.eval w)) =
        PMF.pure (decide (desc.modulus < 2 * w)) := by
  intro hcorr
  obtain ⟨T_red, _, _, hwithin⟩ := exists_withinRSATimeUpTo_halfInverter maxLen hH
  have h1 := succProbability_rsaInversionGame_halfToLSBPredictor hodd hcorr
  have hle := hrsa n (T_red (maxLen n)) (halfInverter H) (hwithin n)
  rw [halfInverter, h1] at hle
  exact not_lt_of_ge hle (hε (T_red (maxLen n)))

/-- Concrete `WithinRSATime` security recovers asymptotic noiseless impossibility for RSA LSB
predictors (`RSAOneWay.not_frequently_alwaysCorrect_lsbPredictor`). -/
theorem not_frequently_alwaysCorrect_lsbPredictor_of_withinRSATime {gen : RSAGen}
    {ε_rsa : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) WithinRSATime ε_rsa)
    (hneg : ∀ T : ℕ → ℕ, Monotone T → PolynomiallyBounded T →
      Negligible (fun n => ε_rsa n T))
    (hodd : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support, Odd desc.modulus)
    {P : RSAPredictor} (hP : P.IsPPT) :
    ¬ ∃ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support, ∀ z : Fin desc.modulus,
      ProbComp.eval (P n desc.publicKey (desc.publicKey.eval z)) =
        PMF.pure ((z : ℕ).testBit 0) :=
  (rsaOneWay_of_withinRSATime hrsa hneg).not_frequently_alwaysCorrect_lsbPredictor hodd hP

/-- Concrete `WithinRSATime` security recovers asymptotic noiseless impossibility for RSA
half-predicate predictors (`RSAOneWay.not_frequently_alwaysCorrect_halfPredictor`). -/
theorem not_frequently_alwaysCorrect_halfPredictor_of_withinRSATime {gen : RSAGen}
    {ε_rsa : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) WithinRSATime ε_rsa)
    (hneg : ∀ T : ℕ → ℕ, Monotone T → PolynomiallyBounded T →
      Negligible (fun n => ε_rsa n T))
    (hodd : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support, Odd desc.modulus)
    {H : RSAPredictor} (hH : H.IsPPT) :
    ¬ ∃ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support, ∀ w : Fin desc.modulus,
      ProbComp.eval (H n desc.publicKey (desc.publicKey.eval w)) =
        PMF.pure (decide (desc.modulus < 2 * w)) :=
  (rsaOneWay_of_withinRSATime hrsa hneg).not_frequently_alwaysCorrect_halfPredictor hodd hH

end Cslib.Crypto.RSABitConcrete
