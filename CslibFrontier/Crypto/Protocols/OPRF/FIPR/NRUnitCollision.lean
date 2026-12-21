/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.OPRF.FIPR.PSI

import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.Negligible
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.NoZeroSMulDivisors.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Statistical Collisions of `NRUnitKey` and OPRF-PSI Correctness and Non-Receiver Security

For a prime `q`, a nonzero `g` in a `ZMod q`-module, and two distinct inputs `a ≠ b`, the
unit-exponent Naor–Reingold function `nrUnitEval g k` with a uniform key `k : NRUnitKey q L`
collides on `a` and `b` with probability **exactly** `2 / q` (`nrUnitEval_collision_prob_eq`): the
base scalar `k.base` vanishes with probability `1 / q`, and otherwise a bit position on which `a`
and `b` differ fixes one unit out of `q - 1`.

Because this bound is purely statistical (no pseudorandomness assumption is needed):

1. **Statistical OPRF-PSI correctness** (`nrUnitPSI_crossCollision_prob_le`,
   `nrUnitPSI_error_prob_le_stat`): the OPRF-PSI receiver output differs from `psiAnswer` with
   probability at most `2 * mY * |x 0| / q`, strengthening `nrUnitPSI_error_prob_le` by eliminating
   its PRF-advantage term.
2. **Asymptotic OPRF-PSI correctness from `F.DDH setup` alone**
   (`negligible_nrUnitPSI_error_of_DDH`): via
   `PrimeOrderGroupFamily.DDH.negligible_expected_inv_order`, the setup-averaged receiver error is
   negligible for polynomially bounded set sizes.
3. **Statistical and asymptotic non-receiver (`I ≠ {1}`) OPRF-PSI privacy**
   (`semiHonestAdvantage_oprfPSI_ne_receiver_le_stat`,
   `semiHonestAdvantage_oprfPSIDDHOT_ne_receiver_le_stat`,
   `advantage_oprfPSIDDHOTProb_ne_receiver_le_stat`,
   `negligible_advantage_oprfPSIDDHOTProb_of_ne_receiver_of_DDH`): every non-receiver coalition
   `I ∈ {∅, {0}, Finset.univ}` has unconditional statistical privacy `≤ 2 * mY * |x 0| / q` in the
   OPRF-hybrid and fixed-group DDH-OT models (with no generator-surjectivity assumption), and
   asymptotic plain-model security for `oprfPSIDDHOTProbProtocol` from `F.DDH setup` alone.

## Scope and modeling boundaries

* **Ideal uniform key sampling.** Mirroring `CslibFrontier.Crypto.Protocols.OPRF.FIPR.PRF`, key
  draws use exact uniform `PMF.uniformOfFintype (NRUnitKey (F.order d) L)` sampling (executable
  fair-coin unit-key sampling is tracked under #5293).
* **Exact-uniform-blinding outer FIPR over fair-coin inner `ddhOTProbProtocol`.** In
  `negligible_advantage_oprfPSIDDHOTProb_of_ne_receiver_of_DDH`, the simulator is unrestricted
  `ProbComp` (`oprfPSIDDHOTProbSim`) and the bound holds for arbitrary unbounded distinguishers
  against `I ≠ {1}` using only `F.DDH setup` (through `negligible_expected_inv_order`) and the
  unconditional dyadic sender-OT error `2 / 2 ^ nSec`.

## Main results

* `Cslib.Crypto.Protocols.OPRF.FIPR.nrUnitEval_collision_prob_eq`: exact pairwise collision
  probability `2 / q`.
* `Cslib.Crypto.Protocols.OPRF.FIPR.nrUnitPSI_crossCollision_prob_le`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.nrUnitPSI_error_prob_le_stat`: statistical cross-collision and
  OPRF-PSI correctness error bounds `≤ 2 * mY * |X| / q`.
* `Cslib.Crypto.Protocols.OPRF.FIPR.negligible_nrUnitPSI_error_of_DDH`: setup-averaged correctness
  error is negligible under `F.DDH setup` alone.
* `Cslib.Crypto.Protocols.OPRF.FIPR.semiHonestAdvantage_oprfPSI_ne_receiver_le_stat`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.semiHonestAdvantage_oprfPSIDDHOT_ne_receiver_le_stat`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_oprfPSIDDHOTProb_ne_receiver_le_stat`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.negligible_advantage_oprfPSIDDHOTProb_of_ne_receiver_of_DDH`:
  statistical and asymptotic `F.DDH`-only non-receiver privacy for OPRF-hybrid and plain-model
  DDH-OT PSI.

## References

* [M. Naor and O. Reingold, *Number-Theoretic Constructions of Efficient Pseudo-Random
  Functions*][NaorReingold2004], Journal of the ACM 51(2), 2004, pp. 231–262.
* [M. J. Freedman, Y. Ishai, B. Pinkas, and O. Reingold, *Keyword Search and Oblivious
  Pseudorandom Functions*][FreedmanIshaiPinkasReingold2005], TCC 2005, LNCS 3378, Springer, 2005,
  pp. 303–324.
-/

public section

namespace Cslib.Crypto.Protocols.OPRF.FIPR

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability
open scoped ENNReal NNReal

/-! ### Exact pairwise collision probability of `nrUnitEval` -/

section Collision

variable {q L : ℕ} [Fact q.Prime]

private def unitsSubsetProd (a : BitString L) (u : Fin L → (ZMod q)ˣ) : (ZMod q)ˣ :=
  ∏ i : Fin L, if a i then u i else 1

private theorem coe_unitsSubsetProd (a : BitString L) (u : Fin L → (ZMod q)ˣ) :
    ((unitsSubsetProd a u : (ZMod q)ˣ) : ZMod q) =
      ∏ i : Fin L, if a i then (u i : ZMod q) else 1 := by
  change (Units.coeHom (ZMod q)) (∏ j : Fin L, if a j then u j else 1) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => by cases a j <;> simp

private theorem unitsSubsetProd_update_true {a : BitString L} {i₀ : Fin L} (ha : a i₀ = true)
    (u : Fin L → (ZMod q)ˣ) (v : (ZMod q)ˣ) :
    unitsSubsetProd a (Function.update u i₀ v) * u i₀ = v * unitsSubsetProd a u := by
  unfold unitsSubsetProd
  rw [Fintype.prod_eq_mul_prod_compl i₀, Fintype.prod_eq_mul_prod_compl i₀]
  have hrest : (∏ i ∈ ({i₀}ᶜ : Finset (Fin L)),
      if a i then Function.update u i₀ v i else 1) =
      ∏ i ∈ ({i₀}ᶜ : Finset (Fin L)), if a i then u i else 1 :=
    Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (by simpa using hi)]
  simp only [ha, ite_true, Function.update_self, hrest]
  ac_rfl

private theorem unitsSubsetProd_update_false {b : BitString L} {i₀ : Fin L} (hb : b i₀ = false)
    (u : Fin L → (ZMod q)ˣ) (v : (ZMod q)ˣ) :
    unitsSubsetProd b (Function.update u i₀ v) = unitsSubsetProd b u := by
  unfold unitsSubsetProd
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i = i₀
  · subst h
    simp [hb]
  · rw [Function.update_of_ne h]

/-- Shifting coordinate `i₀` (on which `a` is set and `b` is not) gives a bijection between
`{u // unitsSubsetProd a u = unitsSubsetProd b u} × (ZMod q)ˣ` and `Fin L → (ZMod q)ˣ`. -/
private def collisionShiftEquiv {a b : BitString L} {i₀ : Fin L} (ha : a i₀ = true)
    (hb : b i₀ = false) :
    {u : Fin L → (ZMod q)ˣ // unitsSubsetProd a u = unitsSubsetProd b u} × (ZMod q)ˣ ≃
      (Fin L → (ZMod q)ˣ) where
  toFun p := Function.update p.1.val i₀ (p.2 * p.1.val i₀)
  invFun w :=
    (⟨Function.update w i₀ ((unitsSubsetProd a w * (unitsSubsetProd b w)⁻¹)⁻¹ * w i₀), by
      have h1 := unitsSubsetProd_update_true ha w
        ((unitsSubsetProd a w * (unitsSubsetProd b w)⁻¹)⁻¹ * w i₀)
      rw [unitsSubsetProd_update_false hb]
      have h2 : unitsSubsetProd a (Function.update w i₀
          ((unitsSubsetProd a w * (unitsSubsetProd b w)⁻¹)⁻¹ * w i₀)) =
          (unitsSubsetProd a w * (unitsSubsetProd b w)⁻¹)⁻¹ * w i₀ * unitsSubsetProd a w *
            (w i₀)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, h1]
      rw [h2, mul_right_comm _ (w i₀), mul_inv_cancel_right, mul_inv_rev, inv_inv,
        inv_mul_cancel_right]⟩,
      unitsSubsetProd a w * (unitsSubsetProd b w)⁻¹)
  left_inv p := by
    obtain ⟨⟨u, hu⟩, c⟩ := p
    have hPa : unitsSubsetProd a (Function.update u i₀ (c * u i₀)) = c * unitsSubsetProd a u := by
      have h1 := unitsSubsetProd_update_true ha u (c * u i₀)
      rw [eq_comm, ← mul_inv_eq_iff_eq_mul] at h1
      rw [← h1, mul_right_comm c (u i₀), mul_inv_cancel_right]
    have hPb := unitsSubsetProd_update_false hb u (c * u i₀)
    have hc : unitsSubsetProd a (Function.update u i₀ (c * u i₀)) *
        (unitsSubsetProd b (Function.update u i₀ (c * u i₀)))⁻¹ = c := by
      rw [hPa, hPb, hu]
      simp
    simp only [hc, Function.update_idem, Function.update_self]
    refine Prod.ext (Subtype.ext ?_) rfl
    simp only [inv_mul_cancel_left]
    exact Function.update_eq_self i₀ u
  right_inv w := by
    simp only [Function.update_idem, Function.update_self, mul_inv_cancel_left]
    exact Function.update_eq_self i₀ w

private theorem card_collision_mul {a b : BitString L} {i₀ : Fin L} (ha : a i₀ = true)
    (hb : b i₀ = false) :
    Fintype.card {u : Fin L → (ZMod q)ˣ // unitsSubsetProd a u = unitsSubsetProd b u} *
        Fintype.card (ZMod q)ˣ = Fintype.card (Fin L → (ZMod q)ˣ) := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr (collisionShiftEquiv ha hb)

private theorem card_collision_mul' {a b : BitString L} (hab : a ≠ b) :
    Fintype.card {u : Fin L → (ZMod q)ˣ // unitsSubsetProd a u = unitsSubsetProd b u} *
        Fintype.card (ZMod q)ˣ = Fintype.card (Fin L → (ZMod q)ˣ) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hab
  cases ha : a i₀ <;> cases hb : b i₀ <;> simp only [ha, hb, ne_eq, not_true_eq_false] at hi₀
  · rw [← card_collision_mul hb ha]
    exact congrArg (· * _) (Fintype.card_congr (Equiv.subtypeEquivRight fun _ => eq_comm))
  · exact card_collision_mul ha hb

private theorem uniform_bind_decide_apply_true {α : Type} [Fintype α] [Nonempty α]
    (E : α → Prop) [DecidablePred E] :
    ((PMF.uniformOfFintype α).bind fun k => PMF.pure (decide (E k))) true =
      (Fintype.card {k // E k} : ℝ≥0∞) / Fintype.card α := by
  rw [PMF.bind_pure_decide_apply_true, PMF.toOuterMeasure_uniformOfFintype,
    ENNReal.div_eq_inv_mul, mul_comm, Fintype.card_subtype]
  rfl

private theorem card_nrUnitCollision {a b : BitString L} (hab : a ≠ b) :
    Fintype.card {k : NRUnitKey q L //
        k.base * (unitsSubsetProd a k.factors : ZMod q) =
          k.base * (unitsSubsetProd b k.factors : ZMod q)} =
      2 * Fintype.card (Fin L → (ZMod q)ˣ) := by
  have heq : {k : NRUnitKey q L //
        k.base * (unitsSubsetProd a k.factors : ZMod q) =
          k.base * (unitsSubsetProd b k.factors : ZMod q)} ≃
      {p : ZMod q × (Fin L → (ZMod q)ˣ) //
        p.1 * (unitsSubsetProd a p.2 : ZMod q) = p.1 * (unitsSubsetProd b p.2 : ZMod q)} :=
    Equiv.subtypeEquiv (nrUnitKeyEquiv q L) fun _ => Iff.rfl
  rw [Fintype.card_congr heq,
    Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun (k₁ : ZMod q)
      (u : Fin L → (ZMod q)ˣ) =>
        k₁ * (unitsSubsetProd a u : ZMod q) = k₁ * (unitsSubsetProd b u : ZMod q)),
    Fintype.card_sigma, Fintype.sum_eq_add_sum_compl (0 : ZMod q)]
  have h0 : Fintype.card {u : Fin L → (ZMod q)ˣ //
      (0 : ZMod q) * (unitsSubsetProd a u : ZMod q) = 0 * (unitsSubsetProd b u : ZMod q)} =
      Fintype.card (Fin L → (ZMod q)ˣ) := by
    simp only [zero_mul, Fintype.card_subtype_true]
  have hne (k₁ : ZMod q) (hk : k₁ ∈ ({0}ᶜ : Finset (ZMod q))) :
      Fintype.card {u : Fin L → (ZMod q)ˣ //
        k₁ * (unitsSubsetProd a u : ZMod q) = k₁ * (unitsSubsetProd b u : ZMod q)} =
      Fintype.card {u : Fin L → (ZMod q)ˣ // unitsSubsetProd a u = unitsSubsetProd b u} := by
    have hk0 : k₁ ≠ 0 := by simpa using hk
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun u => by
      rw [mul_right_inj' hk0, Units.val_inj])
  rw [h0, Finset.sum_congr rfl hne, Finset.sum_const, Finset.card_compl, Finset.card_singleton,
    ZMod.card, smul_eq_mul, ← ZMod.card_units q, mul_comm, card_collision_mul' hab, two_mul]

/-- Exact pairwise collision probability of `nrUnitEval`: for prime `q`, nonzero `g`, and distinct
inputs `a ≠ b`, a uniform key `k : NRUnitKey q L` gives `nrUnitEval g k a = nrUnitEval g k b`
with probability exactly `2 / q`. -/
theorem nrUnitEval_collision_prob_eq {G : Type} [AddCommGroup G] [DecidableEq G]
    [Module (ZMod q) G] {g : G} (hg : g ≠ 0) {a b : BitString L} (hab : a ≠ b) :
    ((PMF.uniformOfFintype (NRUnitKey q L)).bind fun k =>
      PMF.pure (decide (nrUnitEval g k a = nrUnitEval g k b))) true = 2 / (q : ℝ≥0∞) := by
  have hiff (k : NRUnitKey q L) : nrUnitEval g k a = nrUnitEval g k b ↔
      k.base * (unitsSubsetProd a k.factors : ZMod q) =
        k.base * (unitsSubsetProd b k.factors : ZMod q) := by
    rw [coe_unitsSubsetProd, coe_unitsSubsetProd]
    exact (smul_left_injective (ZMod q) hg).eq_iff
  simp_rw [hiff]
  rw [uniform_bind_decide_apply_true, card_nrUnitCollision hab,
    Fintype.card_congr (nrUnitKeyEquiv q L), Fintype.card_prod, ZMod.card]
  have hN : (Fintype.card (Fin L → (ZMod q)ˣ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast
  rw [ENNReal.mul_div_mul_right _ _ hN (ENNReal.natCast_ne_top _)]

end Collision

/-! ### Statistical OPRF-PSI correctness and non-receiver privacy -/

section PSICorrectness

variable {G : Type} [AddCommGroup G] [DecidableEq G] {q L mY : ℕ} [Fact q.Prime]
  [Module (ZMod q) G]

/-- Statistical cross-collision bound for `NRUnitKey`: for nonzero `g`, the probability that some
receiver item `y j ∉ Xset` collides under `nrUnitEval g k` with some `x ∈ Xset` is at most
`2 * mY * |Xset| / q`, with no pseudorandomness assumption. -/
theorem nrUnitPSI_crossCollision_prob_le {g : G} (hg : g ≠ 0) (Xset : Finset (BitString L))
    (y : Fin mY → BitString L) :
    Game.succProbability ((PMF.uniformOfFintype (NRUnitKey q L)).bind fun k =>
        psiCrossCollisionTest Xset y (nrUnitEval g k)) ≤
      ((2 * (mY * Xset.card) : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, ENNReal.coe_div hq0,
    ENNReal.coe_natCast, ENNReal.coe_natCast, ENNReal.div_eq_inv_mul]
  change ((PMF.uniformOfFintype (NRUnitKey q L)).map fun k =>
      decide (HasPSICrossCollision (nrUnitEval g k) Xset y)) true ≤ _
  refine (PMF.map_true_le_sum (PMF.uniformOfFintype (NRUnitKey q L))
      ((Finset.univ : Finset (Fin mY)) ×ˢ Xset)
      (F := fun p k => decide (y p.1 ∉ Xset ∧ nrUnitEval g k (y p.1) = nrUnitEval g k p.2))
      fun k _ hcc => ?_).trans ?_
  · rcases of_decide_eq_true hcc with ⟨j, hj, x, hx, heq⟩
    exact ⟨(j, x), Finset.mem_product.mpr ⟨Finset.mem_univ j, hx⟩, decide_eq_true ⟨hj, heq⟩⟩
  · refine (Finset.sum_le_sum (g := fun _ => (2 / (q : ℝ≥0∞))) fun p hp => ?_).trans_eq ?_
    · by_cases hj : y p.1 ∉ Xset
      · have hne : y p.1 ≠ p.2 := fun h => hj (h ▸ (Finset.mem_product.mp hp).2)
        simpa [hj, PMF.map] using (nrUnitEval_collision_prob_eq (q := q) hg hne).le
      · simp [hj, PMF.map_apply]
    · simp only [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ENNReal.div_eq_inv_mul]
      push_cast
      ring

/-- Statistical OPRF-PSI correctness under `NRUnitKey`: the receiver's output differs from
`psiAnswer` with probability at most `2 * mY * |x 0| / q`, with no PRF-advantage term
(strengthening `nrUnitPSI_error_prob_le`). -/
theorem nrUnitPSI_error_prob_le_stat {g : G} (hg : g ≠ 0)
    (x : (i : Fin 2) → PSIIn (BitString L) mY i) :
    Game.succProbability (((oprfPSIProtocol g q L mY).evalWith
          (batchOPRFWorld (nrUnitEval g)) x).map fun r => decide (r.2 1 ≠ psiAnswer x 1)) ≤
      ((2 * (mY * (x 0).card) : ℕ) : ℝ≥0) / (q : ℝ≥0) :=
  (nrUnitPSI_error_prob_le_crossCollision g x).trans
    (nrUnitPSI_crossCollision_prob_le hg (x 0) (x 1))

/-- Statistical non-receiver (`I ≠ {1}`) semi-honest privacy of `oprfPSIProtocol`: bounded by
`2 * mY * |x 0| / q` with no pseudorandomness assumption. -/
theorem semiHonestAdvantage_oprfPSI_ne_receiver_le_stat {g : G} (hg : g ≠ 0)
    {I : Finset (Fin 2)} (hI : I ≠ {1}) (x : (i : Fin 2) → PSIIn (BitString L) mY i) :
    ∀ D, semiHonestAdvantage (oprfPSIProtocol g q L mY) (batchOPRFWorld (nrUnitEval g))
        psiFunctionality I (oprfPSISim g q L mY I) x D ≤
      ((2 * (mY * (x 0).card) : ℕ) : ℝ≥0) / (q : ℝ≥0) := fun D =>
  (semiHonestAdvantage_oprfPSI_ne_receiver_le_crossCollision g q hI x D).trans
    (nrUnitPSI_crossCollision_prob_le hg (x 0) (x 1))

/-- Statistical non-receiver (`I ≠ {1}`) plain-model fixed-group semi-honest privacy of
`oprfPSIDDHOTProtocol` (no generator-surjectivity or DDH assumption): bounded by
`2 * mY * |x 0| / q`. -/
theorem semiHonestAdvantage_oprfPSIDDHOT_ne_receiver_le_stat {B : ℕ} {g : G} (hg : g ≠ 0)
    (hq : q ≤ 2 ^ B) {I : Finset (Fin 2)} (hI : I ≠ {1})
    (x : (i : Fin 2) → PSIIn (BitString L) mY i) :
    ∀ D, semiHonestAdvantage (oprfPSIDDHOTProtocol g q L B mY) noOracleWorld psiFunctionality I
        (oprfPSIDDHOTSim g q L B mY I) x D ≤
      ((2 * (mY * (x 0).card) : ℕ) : ℝ≥0) / (q : ℝ≥0) := fun D =>
  (semiHonestAdvantage_oprfPSIDDHOT_ne_receiver_le_crossCollision g q L B mY hg hq hI x D).trans
    (nrUnitPSI_crossCollision_prob_le hg (x 0) (x 1))

end PSICorrectness

/-! ### Asymptotic correctness and non-receiver security from `F.DDH setup` alone -/

/-- OPRF-PSI correctness from `F.DDH setup` alone: for polynomially bounded receiver and sender set
sizes, the setup-averaged probability that the `NRUnitKey` OPRF-PSI receiver output differs from
`psiAnswer` is negligible, using only `PrimeOrderGroupFamily.DDH.negligible_expected_inv_order`. -/
theorem negligible_nrUnitPSI_error_of_DDH {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup) {L mY maxX : ℕ → ℕ}
    (hmY : PolynomiallyBounded mY) (hmaxX : PolynomiallyBounded maxX)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString (L n)) (mY n) i)
    (hx : ∀ n, ∀ d ∈ (setup n).support, (x n d 0).card ≤ maxX n) :
    Negligible fun n => Game.succProbability ((setup n).bind fun d =>
      ((oprfPSIProtocol (F.generator d) (F.order d) (L n) (mY n)).evalWith
        (batchOPRFWorld (nrUnitEval (F.generator d))) (x n d)).map fun r =>
          decide (r.2 1 ≠ psiAnswer (x n d) 1)) := by
  have hinv := hDDH.negligible_expected_inv_order
  have hle : ∀ n, Game.succProbability ((setup n).bind fun d =>
        ((oprfPSIProtocol (F.generator d) (F.order d) (L n) (mY n)).evalWith
          (batchOPRFWorld (nrUnitEval (F.generator d))) (x n d)).map fun r =>
            decide (r.2 1 ≠ psiAnswer (x n d) 1)) ≤
      ((2 * (mY n * maxX n) : ℕ) : ℝ≥0) *
        (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := fun n =>
    F.succProbability_bind_le_mul_expected_inv_order (setup n) ((2 * (mY n * maxX n) : ℕ) : ℝ≥0) _
      fun d hd => by
        have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
        refine (nrUnitPSI_error_prob_le_stat (F.generator_ne_zero d) (x n d)).trans ?_
        gcongr
        exact hx n d hd
  negligible using hle

/-- Concrete setup-averaged statistical non-receiver (`I ≠ {1}`) bound for
`oprfPSIDDHOTProbProtocol`. -/
theorem advantage_oprfPSIDDHOTProb_ne_receiver_le_stat (F : PrimeOrderGroupFamily)
    (setup : PMF F.Desc) (nSec L B mY maxX : ℕ)
    (hB : ∀ d ∈ setup.support, F.order d ≤ 2 ^ B)
    {I : Finset (Fin 2)} (hI : I ≠ {1})
    (x : (d : F.Desc) → (i : Fin 2) → PSIIn (BitString L) mY i)
    (hX : ∀ d ∈ setup.support, (x d 0).card ≤ maxX) :
    ∀ D, setupSemiHonestAdvantage setup (fun d => oprfPSIDDHOTProbProtocol F nSec d L B mY)
        (fun _ => noOracleWorld) (fun _ => psiFunctionality) I
        (fun d => oprfPSIDDHOTProbSim F nSec d L B mY I) x D ≤
      ((2 * (mY * maxX) : ℕ) : ℝ≥0) * (∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
      if I = {0} then ((mY * (L * B) : ℕ) : ℝ≥0) * (2 / 2 ^ nSec) else 0 := by
  intro D
  refine (advantage_oprfPSIDDHOTProb_ne_receiver_le_crossCollision F setup nSec L B mY hB hI x
    D).trans (add_le_add ?_ le_rfl)
  refine F.succProbability_bind_le_mul_expected_inv_order setup ((2 * (mY * maxX) : ℕ) : ℝ≥0) _
    fun d hd => ?_
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  refine (nrUnitPSI_crossCollision_prob_le (F.generator_ne_zero d) (x d 0) (x d 1)).trans ?_
  gcongr
  exact hX d hd

/-- Asymptotic plain-model non-receiver (`I ≠ {1}`) semi-honest security of
`oprfPSIDDHOTProbProtocol` from `F.DDH setup` alone (unbounded distinguishers; unrestricted
`ProbComp` simulator `oprfPSIDDHOTProbSim` and ideal exact-uniform outer blinding and key sampling
over fair-coin inner `PrimeOrderGroupFamily.ddhOTProbProtocol`, tracked under #5293). -/
theorem negligible_advantage_oprfPSIDDHOTProb_of_ne_receiver_of_DDH {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup) {L B mY maxX : ℕ → ℕ}
    (hL : PolynomiallyBounded L) (hB_poly : PolynomiallyBounded B)
    (hmY : PolynomiallyBounded mY) (hmaxX : PolynomiallyBounded maxX)
    (hB : ∀ nSec, ∀ d ∈ (setup nSec).support, F.order d ≤ 2 ^ B nSec)
    {I : Finset (Fin 2)} (hI : I ≠ {1})
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString (L n)) (mY n) i)
    (hX : ∀ nSec, ∀ d ∈ (setup nSec).support, (x nSec d 0).card ≤ maxX nSec) :
    ∀ D : (n : ℕ) → (d : F.Desc) → _ → ProbComp Bool, Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec)
        (fun d => oprfPSIDDHOTProbProtocol F nSec d (L nSec) (B nSec) (mY nSec))
        (fun _ => noOracleWorld) (fun _ => psiFunctionality) I
        (fun d => oprfPSIDDHOTProbSim F nSec d (L nSec) (B nSec) (mY nSec) I)
        (x nSec) (D nSec) := by
  intro D
  have h1 : Negligible fun nSec => ((2 * (mY nSec * maxX nSec) : ℕ) : ℝ≥0) *
      (∑' d, setup nSec d * (F.order d : ℝ≥0∞)⁻¹).toNNReal :=
    hDDH.negligible_expected_inv_order.polynomiallyBounded_mul
      ((PolynomiallyBounded.const 2).mul (hmY.mul hmaxX))
  have h2 : Negligible fun nSec =>
      (((mY nSec * (L nSec * B nSec) * 2 : ℕ) : ℝ≥0)) / 2 ^ nSec := by
    have hrounds : PolynomiallyBounded fun nSec => mY nSec * (L nSec * B nSec) * 2 :=
      (hmY.mul (hL.mul hB_poly)).mul (PolynomiallyBounded.const 2)
    negligible
  refine negligible_of_le (h1.add h2) fun nSec => ?_
  refine (advantage_oprfPSIDDHOTProb_ne_receiver_le_stat F (setup nSec) nSec (L nSec) (B nSec)
    (mY nSec) (maxX nSec) (hB nSec) hI (x nSec) (hX nSec) (D nSec)).trans (add_le_add le_rfl ?_)
  by_cases h0 : I = {0}
  · simp only [h0, ↓reduceIte]
    exact le_of_eq (by push_cast; ring)
  · simp [h0]

end Cslib.Crypto.Protocols.OPRF.FIPR
