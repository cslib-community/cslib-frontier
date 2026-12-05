/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RSAUnitInversion.Converse
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete security of unit-preimage vs. full-domain RSA inversion

Concrete `Game.SuccWithin` transfers and exact gap sharpness between full-domain RSA inversion
(`rsaInversionGame`) and unit-preimage RSA inversion (`rsaUnitInversionGame`):

* **Forward concrete transfer (`rsaUnitInversion_succWithin_of_rsa`):** Resource-indexed packaging
  of Theorem 10.5 ([BonehShoup2023], §10.6.2, p. 416) via `unitRSAToRSA` (which is strict PPT by
  `isPPT_unitRSAToRSA`). Conditional step transfer (#5285, #11120): leaves computing an explicit
  running-time bound for `unitRSAToRSA` outside this module.
* **Converse concrete transfer (`rsaInversion_succWithin_of_nonUnitFrac_le`,
  `rsaInversion_succWithin_of_size`):** Exercises 10.25–10.26 ([BonehShoup2023], §10.11, p. 431)
  run the target inverter `A` directly in `rsaUnitInversionGame` without wrapping, so every resource
  predicate `Within` transfers with zero resource overhead and additive error bounded by the
  non-unit fraction `(N - φ(N)) / N` (or `4 / 2 ^ ℓ n`).
* **Exact non-unit fraction sharpness (`rsaNonUnitOnlyInverter`):** A strict-PPT inverter
  (`isPPT_rsaNonUnitOnlyInverter`) that returns `0` on units and `rsaNonUnitRoot pk.N pk.e y` on
  non-units. It wins `rsaUnitInversionGame` with probability `0`
  (`succProbability_rsaUnitInversionGame_rsaNonUnitOnlyInverter`) and wins `rsaInversionGame` with
  probability equal to the expected non-unit fraction `(N - φ(N)) / N`
  (`succProbability_rsaInversionGame_rsaNonUnitOnlyInverter`), refuting any full-domain
  `Game.SuccWithin` bound strictly below that non-unit fraction over arbitrary `{Within}`
  admitting `rsaNonUnitOnlyInverter` (`not_rsaInversion_succWithin_lt_nonUnitFrac`).
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Forward and converse concrete `Game.SuccWithin` transfers -/

/-- Step transfer (#5285, #11120) of Theorem 10.5 ([BonehShoup2023], §10.6.2, p. 416): if
`unitRSAToRSA` maps `TargetWithin n r` adversaries into `SourceWithin n (mapRes n r)`, then
concrete `(SourceWithin, ε)` security of `rsaInversionGame gen` gives concrete
`(TargetWithin, fun n r => ε n (mapRes n r))` security of `rsaUnitInversionGame gen`. Leaves any
concrete step-count bound for `unitRSAToRSA` outside this helper. -/
theorem rsaUnitInversion_succWithin_of_rsa {SourceResource TargetResource : Type*}
    {gen : RSAGen} {SourceWithin : ℕ → SourceResource → RSAInverter → Prop}
    {TargetWithin : ℕ → TargetResource → RSAInverter → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsource : Game.SuccWithin (rsaInversionGame gen) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r A, TargetWithin n r A → SourceWithin n (mapRes n r) (unitRSAToRSA A)) :
    Game.SuccWithin (rsaUnitInversionGame gen) TargetWithin (fun n r => ε n (mapRes n r)) := by
  simpa only [one_mul, add_zero] using
    hsource.of_reduction unitRSAToRSA mapRes (fun _ _ => 1) (fun _ _ => 0) hwithin
      fun n _ A _ => by
        simpa only [one_mul, add_zero] using succProbability_rsaUnitInversionGame_le gen A n

/-- Concrete converse bound (after [BonehShoup2023], §10.11, Exercises 10.25–10.26) in terms of a
non-unit fraction bound `δ`: because `A` itself runs in `rsaUnitInversionGame`, any resource
predicate `Within` transfers with zero overhead and additive error `δ n r`. -/
theorem rsaInversion_succWithin_of_nonUnitFrac_le {Resource : Type*}
    {gen : RSAGen} {Within : ℕ → Resource → RSAInverter → Prop}
    {ε δ : ℕ → Resource → ℝ≥0}
    (hunit : Game.SuccWithin (rsaUnitInversionGame gen) Within ε)
    (hδ : ∀ n r, ∀ desc ∈ (gen n).support,
      ((desc.modulus - desc.modulus.totient : ℕ) : ℝ≥0) / desc.modulus ≤ δ n r) :
    Game.SuccWithin (rsaInversionGame gen) Within (fun n r => ε n r + δ n r) :=
  fun n r A hw =>
    (succProbability_rsaInversionGame_le_of_nonUnitFrac_le gen A (hδ n r)).trans
      (add_le_add (hunit n r A hw) le_rfl)

/-- Concrete converse bound ([BonehShoup2023], §10.11, Exercise 10.26, p. 431) for `ℓ n`-bit prime
factors: any concrete `(Within, ε)` security of `rsaUnitInversionGame` gives
`(Within, fun n r => ε n r + 4 / 2 ^ ℓ n)` security of `rsaInversionGame` with zero overhead. -/
theorem rsaInversion_succWithin_of_size {Resource : Type*}
    {gen : RSAGen} {Within : ℕ → Resource → RSAInverter → Prop}
    {ε : ℕ → Resource → ℝ≥0} (ℓ : ℕ → ℕ)
    (hunit : Game.SuccWithin (rsaUnitInversionGame gen) Within ε)
    (hsize : ∀ n, ∀ desc ∈ (gen n).support, ℓ n ≤ desc.p.size ∧ ℓ n ≤ desc.q.size) :
    Game.SuccWithin (rsaInversionGame gen) Within (fun n r => ε n r + 4 / 2 ^ ℓ n) :=
  fun n r A hw =>
    (succProbability_rsaInversionGame_le_of_size gen A (hsize n)).trans
      (add_le_add (hunit n r A hw) le_rfl)

/-! ### Exact non-unit fraction sharpness via `rsaNonUnitOnlyInverter` -/

/-- Strict-PPT RSA inverter that returns `0` on unit challenges and uses `rsaNonUnitRoot` on
non-unit challenges. It never wins `rsaUnitInversionGame`, yet achieves the exact non-unit
fraction `(N - φ(N)) / N` in `rsaInversionGame`. -/
def rsaNonUnitOnlyInverter : RSAInverter := fun _ pk y =>
  if Nat.Coprime y pk.N then pure ⟨0, y.pos⟩
  else pure ⟨rsaNonUnitRoot pk.N pk.e y, rsaNonUnitRoot_lt y.pos _ _⟩

/-- `rsaNonUnitOnlyInverter` is uniform strict PPT. -/
theorem isPPT_rsaNonUnitOnlyInverter : rsaNonUnitOnlyInverter.IsPPT := by
  unfold RSAInverter.IsPPT
  have hcond : ComputableInPolyTime
      (fun x : RSAInput => decide (Nat.Coprime (x.challenge : ℕ) x.publicKey.N))
      encRSAInput encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.binary_gcd' (by fun_prop) (by fun_prop)) (ComputableInPolyTime.const 1)
  have hroot : ComputableInPolyTime
      (fun x : RSAInput => rsaNonUnitRoot x.publicKey.N x.publicKey.e x.challenge)
      encRSAInput encNat :=
    computableInPolyTime_rsaNonUnitRoot (by fun_prop) (by fun_prop) (by fun_prop)
      (fun x => x.challenge.pos)
  refine ((ComputableInPolyTime.ite_decide hcond
      (ComputableInPolyTime.const 0) hroot).isPPTOn).congr fun x => ?_
  unfold rsaNonUnitOnlyInverter
  split <;> simp

/-- `rsaNonUnitOnlyInverter` achieves success probability `0` on uniform units. -/
theorem succProbability_rsaUnitInversionGame_rsaNonUnitOnlyInverter (gen : RSAGen) (n : ℕ) :
    Game.succProbability (rsaUnitInversionGame gen rsaNonUnitOnlyInverter n) = 0 := by
  have hzero : rsaUnitInversionGame gen rsaNonUnitOnlyInverter n = PMF.pure false := by
    rw [rsaUnitInversionGame_eq, ← PMF.bind_const (gen n) (PMF.pure false)]
    refine PMF.bind_congr_on_support _ _ _ fun desc _ => ?_
    rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (PMF.pure false)]
    refine PMF.bind_congr_on_support _ _ _ fun u _ => ?_
    have hcop : Nat.Coprime (desc.publicKey.eval (desc.unitResidue u) : ℕ) desc.modulus :=
      (coprime_rsaEval_iff desc _).mpr ((desc.mem_range_unitResidue_iff _).mp ⟨u, rfl⟩)
    have hne : (⟨0, desc.modulus_pos⟩ : Fin desc.modulus) ≠ desc.unitResidue u := by
      intro h0
      have h0cop : Nat.Coprime 0 desc.modulus := by
        simpa [← h0] using ((desc.mem_range_unitResidue_iff _).mp ⟨u, rfl⟩)
      rw [Nat.coprime_zero_left] at h0cop
      exact absurd h0cop desc.modulus_gt_one.ne'
    simp only [rsaNonUnitOnlyInverter, ite_eq_left hcop, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, decide_eq_false hne]
  rw [hzero]
  simp [Game.succProbability]

private theorem rsaNonUnitOnlyInverter_win_on_desc (desc : RSADesc) (x : Fin desc.modulus) :
    (ProbComp.eval (rsaNonUnitOnlyInverter 0 desc.publicKey (desc.publicKey.eval x))).bind
        (fun x' => PMF.pure (decide (x' = x))) true =
      if ¬ Nat.Coprime (x : ℕ) desc.modulus then (1 : ℝ≥0∞) else 0 := by
  by_cases hx : Nat.Coprime (x : ℕ) desc.modulus
  · have hcop : Nat.Coprime (rsaEval desc.modulus desc.e x) desc.modulus :=
      (coprime_rsaEval_iff desc _).mpr hx
    have hx0 : (⟨0, desc.modulus_pos⟩ : Fin desc.modulus) ≠ x := by
      intro h0
      have h0cop : Nat.Coprime 0 desc.modulus := by simpa [← h0] using hx
      rw [Nat.coprime_zero_left] at h0cop
      exact absurd h0cop desc.modulus_gt_one.ne'
    rw [rsaNonUnitOnlyInverter, ite_eq_left (by simpa only [RSAPublicKey.val_eval] using hcop)]
    simp only [ProbComp.eval_pure, PMF.pure_bind, decide_eq_false hx0, PMF.pure_apply,
      Bool.true_eq_false, ↓reduceIte, ite_eq_right (not_not.mpr hx)]
  · have hcop : ¬ Nat.Coprime (rsaEval desc.modulus desc.e x) desc.modulus := by
      rwa [coprime_rsaEval_iff desc]
    have hroot : (⟨rsaNonUnitRoot desc.modulus desc.e (rsaEval desc.modulus desc.e x),
        rsaNonUnitRoot_lt desc.modulus_pos _ _⟩ : Fin desc.modulus) = x :=
      Fin.ext (rsaNonUnitRoot_rsaEval desc x.isLt hx)
    rw [rsaNonUnitOnlyInverter, ite_eq_right (by simpa only [RSAPublicKey.val_eval] using hcop)]
    simp only [ProbComp.eval_pure, PMF.pure_bind]
    rw [show (⟨rsaNonUnitRoot desc.publicKey.N desc.publicKey.e (desc.publicKey.eval x : ℕ),
        rsaNonUnitRoot_lt (desc.publicKey.eval x).pos _ _⟩ : Fin desc.modulus) = x from hroot]
    simp only [decide_true, PMF.pure_apply, ↓reduceIte, ite_eq_left hx]

private theorem card_nonUnits_fin (desc : RSADesc) :
    (Finset.univ.filter fun x : Fin desc.modulus => ¬ Nat.Coprime (x : ℕ) desc.modulus).card =
      desc.modulus - desc.modulus.totient := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin desc.modulus)))
    (p := fun x : Fin desc.modulus => Nat.Coprime (x : ℕ) desc.modulus)
  have hcop : (Finset.univ.filter fun x : Fin desc.modulus =>
      Nat.Coprime (x : ℕ) desc.modulus).card = desc.modulus.totient := by
    have hinj : (Finset.univ.filter fun x : Fin desc.modulus =>
        Nat.Coprime (x : ℕ) desc.modulus).card =
        ((Finset.range desc.modulus).filter (fun k => Nat.Coprime k desc.modulus)).card := by
      refine Finset.card_bij (fun x _ => (x : ℕ)) (fun x hx => ?_)
        (fun _ _ _ _ h => Fin.ext h) (fun k hk => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
        exact ⟨x.isLt, hx⟩
      · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨⟨k, hk.1⟩, hk.2, rfl⟩
    rw [hinj, Nat.totient_eq_card_coprime]
    exact congrArg Finset.card (Finset.filter_congr fun k _ => Nat.coprime_comm)
  have htot := Finset.card_univ (α := Fin desc.modulus)
  rw [Fintype.card_fin] at htot
  omega

/-- Exact full-domain success probability of `rsaNonUnitOnlyInverter`: the expected non-unit
fraction `(N - φ(N)) / N` under `gen n`. -/
theorem succProbability_rsaInversionGame_rsaNonUnitOnlyInverter (gen : RSAGen) (n : ℕ) :
    (Game.succProbability (rsaInversionGame gen rsaNonUnitOnlyInverter n) : ℝ≥0∞) =
      ∑' desc : RSADesc, gen n desc *
        (((desc.modulus - desc.modulus.totient : ℕ) : ℝ≥0∞) / desc.modulus) := by
  have hne : (rsaInversionGame gen rsaNonUnitOnlyInverter n) true ≠ ⊤ := PMF.apply_ne_top _ _
  rw [ENNReal.coe_toNNReal hne, rsaInversionGame_eq]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [PMF.bind_apply]
  refine tsum_congr fun desc => ?_
  congr 1
  rw [PMF.bind_apply]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, tsum_fintype, ← Finset.mul_sum]
  have hsum : (∑ x : Fin desc.modulus,
      ((ProbComp.eval (rsaNonUnitOnlyInverter n desc.publicKey (desc.publicKey.eval x))).bind
        fun x' => PMF.pure (decide (x' = x))) true) =
      ((desc.modulus - desc.modulus.totient : ℕ) : ℝ≥0∞) := by
    have hconst : ∀ x : Fin desc.modulus,
        ((ProbComp.eval (rsaNonUnitOnlyInverter n desc.publicKey (desc.publicKey.eval x))).bind
          fun x' => PMF.pure (decide (x' = x))) true =
          if ¬ Nat.Coprime (x : ℕ) desc.modulus then (1 : ℝ≥0∞) else 0 :=
      fun x => rsaNonUnitOnlyInverter_win_on_desc desc x
    simp only [hconst, Finset.sum_ite, Finset.sum_const, nsmul_one, nsmul_zero, add_zero,
      card_nonUnits_fin]
  rw [hsum, div_eq_mul_inv, mul_comm]

/-- **Exact sharpness of the non-unit fraction converse bound:** if every key in `(gen n).support`
has non-unit fraction at least `δ`, then `rsaNonUnitOnlyInverter` wins `rsaInversionGame` with
probability at least `δ` (while winning `rsaUnitInversionGame` with probability `0`), refuting any
full-domain `Game.SuccWithin` bound `< δ` over arbitrary `{Within}` admitting it. -/
theorem not_rsaInversion_succWithin_lt_nonUnitFrac {Resource : Type*}
    {gen : RSAGen} {Within : ℕ → Resource → RSAInverter → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource) (δ : ℝ≥0)
    (hδ : ∀ desc ∈ (gen n).support,
      δ ≤ ((desc.modulus - desc.modulus.totient : ℕ) : ℝ≥0) / desc.modulus)
    (hw : Within n r rsaNonUnitOnlyInverter)
    (hε : ε n r < δ) :
    ¬ Game.SuccWithin (rsaInversionGame gen) Within ε := by
  intro hsec
  have hlow : (δ : ℝ≥0∞) ≤
      Game.succProbability (rsaInversionGame gen rsaNonUnitOnlyInverter n) := by
    rw [succProbability_rsaInversionGame_rsaNonUnitOnlyInverter]
    calc (δ : ℝ≥0∞) = ∑' desc : RSADesc, gen n desc * (δ : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ ∑' desc : RSADesc, gen n desc *
            (((desc.modulus - desc.modulus.totient : ℕ) : ℝ≥0∞) / desc.modulus) := by
          refine tsum_le_tsum fun desc => ?_
          by_cases hmem : desc ∈ (gen n).support
          · refine mul_le_mul_of_nonneg_left ?_ zero_le
            have hd : ((desc.modulus - desc.modulus.totient : ℕ) : ℝ≥0∞) / desc.modulus =
                ((((desc.modulus - desc.modulus.totient : ℕ) : ℝ≥0) / desc.modulus : ℝ≥0) :
                  ℝ≥0∞) := by
              rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr desc.modulus_pos.ne')]
              simp
            rw [hd]
            exact ENNReal.coe_le_coe.mpr (hδ desc hmem)
          · have h0 : gen n desc = 0 := by simpa [PMF.mem_support_iff] using hmem
            simp [h0]
  have hle : δ ≤ Game.succProbability (rsaInversionGame gen rsaNonUnitOnlyInverter n) :=
    ENNReal.coe_le_coe.mp hlow
  exact absurd (hle.trans (hsec n r _ hw)) (not_le_of_gt hε)

end Cslib.Crypto
