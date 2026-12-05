/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.StrongRSA
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.Factoring
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.Uniform

/-!
# Concrete security of strong RSA

This module develops finite-resource concrete security (`Cslib.Crypto.Game.SuccWithin`) on top of
the strong RSA game and assumption in `CslibFrontier/Crypto/Computational/StrongRSA.lean`.

It provides:
* general and length-indexed halting-time concrete-to-asymptotic bridges (`StrongRSA.of_succWithin`,
  `StrongRSA.of_computesInTimeWithin`) to `StrongRSA setup`;
* concrete `Game.SuccWithin` refutations (`not_strongRSA_succWithin_of_knownOrder`,
  `not_strongRSA_succWithin_of_orderMultiple`) over arbitrary resource predicates `Within` admitting
  `knownOrderAdversary` or `orderMultipleAdversary`;
* the prime-factoring Strong-RSA attack `rsaFactorAdversary`, certified PPT via
  `isPPT_orderMultipleAdversary`, winning `strongRSAGame (rsaGUOSetup gen)` with probability `1`;
* the `1`-guess trivial root adversary `strongRSATrivialOneAdversary`, certified PPT and achieving
  exact success probability `(∑' desc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹).toNNReal` on
  `rsaGUOSetup gen`, witnessing tightness of `Game.SuccWithin` below `φ(N)⁻¹`.

## Main definitions

* `Cslib.Crypto.rsaTotientOrder`: computes Euler's totient `(a - 1) * (b - 1)` from candidate
  factors `(a, b)` of `p.modulus`.
* `Cslib.Crypto.rsaFactorAdversary`: `orderMultipleAdversary` instantiated with `rsaTotientOrder`.
* `Cslib.Crypto.rsaUnitGUOSetup`: exposed uniform unit-base RSA group generator matching
  `rsaGUOSetup`.
* `Cslib.Crypto.strongRSATrivialOneAdversary`: trivial constant adversary returning `(1, 2)`.

## Main results

* `Cslib.Crypto.StrongRSA.of_succWithin`,
  `Cslib.Crypto.StrongRSA.of_computesInTimeWithin`: concrete-to-asymptotic bridges to `StrongRSA`.
* `Cslib.Crypto.not_strongRSA_succWithin_of_knownOrder`,
  `Cslib.Crypto.not_strongRSA_succWithin_of_orderMultiple`: concrete refutations below `1`.
* `Cslib.Crypto.isPPT_rsaFactorAdversary`, `Cslib.Crypto.strongRSAGame_rsaFactorAdversary`,
  `Cslib.Crypto.not_strongRSA_succWithin_of_rsaFactors`,
  `Cslib.Crypto.not_strongRSA_of_polytime_rsaFactors`: PPT Strong-RSA attack from factoring.
* `Cslib.Crypto.isPPT_strongRSATrivialOneAdversary`,
  `Cslib.Crypto.succProbability_strongRSAGame_trivialOne_ge_of_base_one`,
  `Cslib.Crypto.succProbability_strongRSAGame_trivialOne`,
  `Cslib.Crypto.succProbability_strongRSAGame_trivialOne_ge`,
  `Cslib.Crypto.not_strongRSA_succWithin_of_trivialOne`: exact `φ(N)⁻¹` sharpness witness.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section Bridges

/-- **Concrete-to-asymptotic Strong-RSA bridge.** If concrete `Game.SuccWithin` holds for
`(Within, ε)`, every `StrongRSAAdversary.IsPPT` adversary admits a schedule in `PolyResource`, and
`ε` is negligible along every schedule in `PolyResource`, then `StrongRSA setup` holds. -/
theorem StrongRSA.of_succWithin {setup : ℕ → PMF GUOParams}
    {Resource : Type*} (PolyResource : (ℕ → Resource) → Prop)
    {Within : ℕ → Resource → StrongRSAAdversary → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (h : Game.SuccWithin (strongRSAGame setup) Within ε)
    (hsched : ∀ A : StrongRSAAdversary, A.IsPPT →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) A)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    StrongRSA setup := by
  intro A hA
  obtain ⟨r, hr, hwithin⟩ := hsched A hA
  exact negligible_of_le (hneg r hr) fun n => h n (r n) A (hwithin n)

/-- **Length-indexed halting-time concrete security implies asymptotic `StrongRSA setup`.** Here
the resource `t : ℕ → ℕ` bounds the halting step count as a function of the encoded input length
`|(n, p)|`. -/
theorem StrongRSA.of_computesInTimeWithin {setup : ℕ → PMF GUOParams}
    {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (h : Game.SuccWithin (strongRSAGame setup)
      (fun _ t A => ComputesInTimeOn (encProd encUnary encGUOParams) (encProd encNat encNat)
        (fun input => t (encProd encUnary encGUOParams input).length)
        (fun input => A input.1 input.2)) ε)
    (hneg : ∀ t : ℕ → ℕ, PolynomiallyBounded t → Negligible (fun n => ε n t)) :
    StrongRSA setup := by
  intro A hA
  obtain ⟨s, hs, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA
  obtain ⟨c, d, hle⟩ := hs.exists_le
  let t : ℕ → ℕ := fun len => c * (len + 1) ^ d
  have ht : PolynomiallyBounded t :=
    (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 1)).pow d)
  refine negligible_of_le (hneg t ht) fun n => ?_
  exact h n t A (hcomp.mono fun input => hle input)

end Bridges

section KnownOrderRefutations

/-- **Concrete Strong-RSA refutation from known order exponents `(u, v)`.** Over any resource
predicate `Within` admitting `knownOrderAdversary u v` at `(n, r)`, concrete `Game.SuccWithin` fails
for any error budget `ε n r < 1`. -/
theorem not_strongRSA_succWithin_of_knownOrder {setup : ℕ → PMF GUOParams}
    {Resource : Type*} {Within : ℕ → Resource → StrongRSAAdversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} (u v : ℕ → GUOParams → ℕ) (n : ℕ) (r : Resource)
    (h : ∀ p ∈ (setup n).support,
      p.base ^ u n p ≡ 1 [MOD p.modulus] ∧ Nat.Coprime (v n p) (u n p) ∧ v n p ≠ 1)
    (hw : Within n r (knownOrderAdversary u v)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (strongRSAGame setup) Within ε := by
  intro hsucc
  have hwin : Game.succProbability (strongRSAGame setup (knownOrderAdversary u v) n) = 1 := by
    rw [strongRSAGame_knownOrderAdversary setup u v n h]
    simp [Game.succProbability]
  exact not_lt_of_ge (hwin ▸ hsucc n r (knownOrderAdversary u v) hw) hε

/-- **Concrete Strong-RSA refutation from a known positive order multiple `u`.** Over any resource
predicate `Within` admitting `orderMultipleAdversary u` at `(n, r)`, concrete `Game.SuccWithin`
fails for any error budget `ε n r < 1`. -/
theorem not_strongRSA_succWithin_of_orderMultiple {setup : ℕ → PMF GUOParams}
    {Resource : Type*} {Within : ℕ → Resource → StrongRSAAdversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} (u : ℕ → GUOParams → ℕ) (n : ℕ) (r : Resource)
    (h : ∀ p ∈ (setup n).support, 0 < u n p ∧ p.base ^ u n p ≡ 1 [MOD p.modulus])
    (hw : Within n r (orderMultipleAdversary u)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (strongRSAGame setup) Within ε := by
  intro hsucc
  have hwin : Game.succProbability (strongRSAGame setup (orderMultipleAdversary u) n) = 1 := by
    rw [strongRSAGame_orderMultipleAdversary setup u n h]
    simp [Game.succProbability]
  exact not_lt_of_ge (hwin ▸ hsucc n r (orderMultipleAdversary u) hw) hε

/-- Euler's totient `(a - 1) * (b - 1)` computed from candidate factors `(a, b)` of `p.modulus`. -/
def rsaTotientOrder (factors : ℕ → ℕ × ℕ) (_ : ℕ) (p : GUOParams) : ℕ :=
  let ab := factors p.modulus
  (ab.1 - 1) * (ab.2 - 1)

/-- Strong-RSA adversary attacking `rsaGUOSetup` from a candidate prime-factoring map
`factors : ℕ → ℕ × ℕ`: computes the totient `(a - 1) * (b - 1)` and takes `(u + 1)`-st roots via
`orderMultipleAdversary`. -/
def rsaFactorAdversary (factors : ℕ → ℕ × ℕ) : StrongRSAAdversary :=
  orderMultipleAdversary (rsaTotientOrder factors)

/-- `rsaFactorAdversary factors` is uniformly PPT whenever `factors` is polynomial-time computable.
-/
theorem isPPT_rsaFactorAdversary {factors : ℕ → ℕ × ℕ}
    (hf : ComputableInPolyTime factors encNat (encProd encNat encNat)) :
    (rsaFactorAdversary factors).IsPPT := by
  refine isPPT_orderMultipleAdversary ?_
  have hmod : ComputableInPolyTime (fun x : ℕ × GUOParams => factors x.2.modulus)
      (encProd encUnary encGUOParams) (encProd encNat encNat) :=
    hf.comp (by fun_prop)
  unfold rsaTotientOrder
  fun_prop

private theorem totient_pos_and_pow_eq_one_of_factors {desc : RSADesc} {p : GUOParams}
    {factors : ℕ → ℕ × ℕ} (hmod : p.modulus = desc.modulus)
    (hcop : Nat.Coprime p.base p.modulus)
    (ha : 1 < (factors desc.modulus).1) (hb : 1 < (factors desc.modulus).2)
    (hab : (factors desc.modulus).1 * (factors desc.modulus).2 = desc.modulus) :
    0 < ((factors p.modulus).1 - 1) * ((factors p.modulus).2 - 1) ∧
      p.base ^ (((factors p.modulus).1 - 1) * ((factors p.modulus).2 - 1)) ≡ 1 [MOD p.modulus] := by
  have htot_eq :
      ((factors p.modulus).1 - 1) * ((factors p.modulus).2 - 1) = desc.modulus.totient := by
    rw [hmod, RSADesc.modulus, Nat.totient_mul ((Nat.coprime_primes desc.hp desc.hq).mpr desc.hpq),
      Nat.totient_prime desc.hp, Nat.totient_prime desc.hq]
    rcases mul_eq_mul_primes_cases desc.hp desc.hq ha hb hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, mul_comm]
  rw [htot_eq]
  have hpos : 0 < desc.modulus.totient :=
    Nat.totient_pos.mpr (mul_pos desc.hp.pos desc.hq.pos)
  have : NeZero p.modulus := ⟨hmod ▸ Nat.ne_of_gt (mul_pos desc.hp.pos desc.hq.pos)⟩
  have hpow : p.base ^ desc.modulus.totient ≡ 1 [MOD p.modulus] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one]
    have hunit : (ZMod.unitOfCoprime p.base hcop) ^ p.modulus.totient = 1 := by
      rw [← ZMod.card_units_eq_totient p.modulus]
      exact pow_card_eq_one
    have hval := congrArg (fun u : (ZMod p.modulus)ˣ => (u : ZMod p.modulus)) hunit
    simpa [hmod] using hval
  exact ⟨hpos, hpow⟩

/-- On `rsaGUOSetup gen`, `rsaFactorAdversary factors` wins with probability `1` whenever `factors`
produces nontrivial factors of `desc.modulus` for every `desc` in the support of `gen n`. -/
theorem strongRSAGame_rsaFactorAdversary (gen : RSAGen) (factors : ℕ → ℕ × ℕ) (n : ℕ)
    (hfac : ∀ desc ∈ (gen n).support, 1 < (factors desc.modulus).1 ∧
      1 < (factors desc.modulus).2 ∧
      (factors desc.modulus).1 * (factors desc.modulus).2 = desc.modulus) :
    strongRSAGame (rsaGUOSetup gen) (rsaFactorAdversary factors) n = PMF.pure true := by
  refine strongRSAGame_orderMultipleAdversary (rsaGUOSetup gen) (rsaTotientOrder factors) n ?_
  intro p hp
  obtain ⟨desc, hdesc, hmod, hcop⟩ := exists_of_mem_support_rsaGUOSetup hp
  obtain ⟨ha, hb, hab⟩ := hfac desc hdesc
  exact totient_pos_and_pow_eq_one_of_factors hmod hcop ha hb hab

/-- Concrete `Game.SuccWithin` refutation of `strongRSAGame (rsaGUOSetup gen)` below `1` from
prime-factor recovery. -/
theorem not_strongRSA_succWithin_of_rsaFactors {gen : RSAGen}
    {Resource : Type*} {Within : ℕ → Resource → StrongRSAAdversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} (factors : ℕ → ℕ × ℕ) (n : ℕ) (r : Resource)
    (hfac : ∀ desc ∈ (gen n).support, 1 < (factors desc.modulus).1 ∧
      1 < (factors desc.modulus).2 ∧
      (factors desc.modulus).1 * (factors desc.modulus).2 = desc.modulus)
    (hw : Within n r (rsaFactorAdversary factors)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (strongRSAGame (rsaGUOSetup gen)) Within ε := by
  refine not_strongRSA_succWithin_of_orderMultiple (rsaTotientOrder factors) n r ?_ hw hε
  intro p hp
  obtain ⟨desc, hdesc, hmod, hcop⟩ := exists_of_mem_support_rsaGUOSetup hp
  obtain ⟨ha, hb, hab⟩ := hfac desc hdesc
  exact totient_pos_and_pow_eq_one_of_factors hmod hcop ha hb hab

/-- Asymptotic `StrongRSA (rsaGUOSetup gen)` refutation from polynomial-time prime factorization.
-/
theorem not_strongRSA_of_polytime_rsaFactors {gen : RSAGen} {factors : ℕ → ℕ × ℕ}
    (hf : ComputableInPolyTime factors encNat (encProd encNat encNat))
    (hfac : ∀ n, ∀ desc ∈ (gen n).support, 1 < (factors desc.modulus).1 ∧
      1 < (factors desc.modulus).2 ∧
      (factors desc.modulus).1 * (factors desc.modulus).2 = desc.modulus) :
    ¬ StrongRSA (rsaGUOSetup gen) := by
  intro hS
  have hneg := hS (rsaFactorAdversary factors) (isPPT_rsaFactorAdversary hf)
  simp only [strongRSAGame_rsaFactorAdversary gen factors _ (hfac _)] at hneg
  exact not_negligible_const (by simp [Game.succProbability]) hneg

end KnownOrderRefutations

section TrivialGuessSharpness

/-- Exposed uniform unit-base RSA group setup matching `rsaGUOSetup`: draws `desc ← gen n` and a
uniform unit `g` modulo `desc.modulus`. -/
noncomputable def rsaUnitGUOSetup (gen : RSAGen) (n : ℕ) : PMF GUOParams := do
  let desc ← gen n
  let g ← PMF.uniformOfFintype (ZMod desc.modulus)ˣ
  return ⟨desc.modulus, (g : ZMod desc.modulus).val⟩

/-- Trivial constant Strong-RSA adversary returning `(1, 2)`: wins whenever the sampled base `g`
equals `1`. -/
def strongRSATrivialOneAdversary : StrongRSAAdversary := fun _ _ => pure (1, 2)

/-- `strongRSATrivialOneAdversary` is uniformly PPT. -/
theorem isPPT_strongRSATrivialOneAdversary : strongRSATrivialOneAdversary.IsPPT := by
  have hconst : ComputableInPolyTime (fun _ : ℕ × GUOParams => (1, 2))
      (encProd encUnary encGUOParams) (encProd encNat encNat) := by fun_prop
  exact hconst.isPPTOn

private theorem isStrongRSASolution_trivialOne_iff (desc : RSADesc) (g : (ZMod desc.modulus)ˣ) :
    isStrongRSASolution ⟨desc.modulus, (g : ZMod desc.modulus).val⟩ (1, 2) = true ↔ g = 1 := by
  have h1 : 1 < desc.modulus := by
    have hp := desc.hp.two_le
    have hq := desc.hq.two_le
    have hpq := desc.hpq
    change 1 < desc.p * desc.q
    nlinarith
  have hN0 : 0 < desc.modulus := by omega
  have : Fact (1 < desc.modulus) := ⟨h1⟩
  rw [isStrongRSASolution_eq_true_iff hN0, one_pow]
  refine ⟨fun ⟨hmod, _⟩ => ?_, fun hg => ⟨?_, by decide⟩⟩
  · apply Units.ext
    apply ZMod.val_injective
    have hlt := ZMod.val_lt (g : ZMod desc.modulus)
    rw [Units.val_one, ZMod.val_one]
    simpa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hlt] using hmod.symm
  · subst hg
    simp [Nat.ModEq, ZMod.val_one, Nat.mod_eq_of_lt h1]

/-- For any setup law `setup`, `strongRSATrivialOneAdversary` succeeds with probability at least
`(setup n p₀).toNNReal` for any supported identity-base parameter `p₀` (`1 ≡ p₀.base [MOD
p₀.modulus]`, `0 < p₀.modulus`). -/
theorem succProbability_strongRSAGame_trivialOne_ge_of_base_one (setup : ℕ → PMF GUOParams)
    (n : ℕ) (p₀ : GUOParams) (hN0 : 0 < p₀.modulus) (hp₀ : 1 ≡ p₀.base [MOD p₀.modulus]) :
    (setup n p₀).toNNReal ≤
      Game.succProbability (strongRSAGame setup strongRSATrivialOneAdversary n) := by
  have hsol : isStrongRSASolution p₀ (1, 2) = true := by
    rw [isStrongRSASolution_eq_true_iff hN0, one_pow]
    exact ⟨hp₀, by decide⟩
  have hle : setup n p₀ ≤ strongRSAGame setup strongRSATrivialOneAdversary n true := by
    simp only [strongRSAGame, Game.withSetup, strongRSATrivialOneAdversary, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, PMF.bind_apply, PMF.pure_apply]
    have hterm : setup n p₀ =
        setup n p₀ * (if true = isStrongRSASolution p₀ (1, 2) then 1 else 0) := by
      simp [hsol]
    rw [hterm]
    convert le_tsum (α := ℝ≥0∞)
      (fun p => setup n p * (if true = isStrongRSASolution p (1, 2) then 1 else 0)) p₀
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hle

/-- On `rsaUnitGUOSetup gen`, the `1`-guess adversary `strongRSATrivialOneAdversary` wins with
exact probability `(∑' desc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹).toNNReal`. -/
theorem succProbability_strongRSAGame_trivialOne (gen : RSAGen) (n : ℕ) :
    Game.succProbability
        (strongRSAGame (rsaUnitGUOSetup gen) strongRSATrivialOneAdversary n) =
      (∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹).toNNReal := by
  rw [Game.succProbability, strongRSAGame, Game.withSetup, rsaUnitGUOSetup]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
    strongRSATrivialOneAdversary, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    PMF.bind_apply, PMF.pure_apply, eq_comm (a := true)]
  congr 1
  refine tsum_congr fun desc => ?_
  congr 1
  have : NeZero desc.modulus := ⟨Nat.ne_of_gt (mul_pos desc.hp.pos desc.hq.pos)⟩
  simp [isStrongRSASolution_trivialOne_iff, tsum_fintype, ZMod.card_units_eq_totient]

/-- When every RSA modulus in `(gen n).support` has `desc.modulus.totient ≤ M`,
`strongRSATrivialOneAdversary` wins `strongRSAGame (rsaUnitGUOSetup gen)` with probability at
least `(M : ℝ≥0)⁻¹`. -/
theorem succProbability_strongRSAGame_trivialOne_ge (gen : RSAGen) (n M : ℕ)
    (hle : ∀ desc ∈ (gen n).support, desc.modulus.totient ≤ M) :
    (M : ℝ≥0)⁻¹ ≤
      Game.succProbability
        (strongRSAGame (rsaUnitGUOSetup gen) strongRSATrivialOneAdversary n) := by
  rw [succProbability_strongRSAGame_trivialOne]
  have hsum : (M : ℝ≥0∞)⁻¹ ≤ ∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹ := by
    calc (M : ℝ≥0∞)⁻¹
      _ = (∑' desc : RSADesc, gen n desc) * (M : ℝ≥0∞)⁻¹ := by rw [(gen n).tsum_coe, one_mul]
      _ = ∑' desc : RSADesc, gen n desc * (M : ℝ≥0∞)⁻¹ := ENNReal.tsum_mul_right.symm
      _ ≤ ∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹ := by
          refine tsum_le_tsum fun desc => ?_
          by_cases hdesc : desc ∈ (gen n).support
          · exact mul_le_mul_of_nonneg_left
              (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hle desc hdesc))) zero_le
          · have h0 : gen n desc = 0 :=
              by_contra fun hne => hdesc ((PMF.mem_support_iff _ _).mpr hne)
            simp [h0]
  have hne : ∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹
      _ ≤ ∑' desc : RSADesc, gen n desc * 1 := by
          refine tsum_le_tsum fun desc => ?_
          by_cases hdesc : desc ∈ (gen n).support
          · refine mul_le_mul_of_nonneg_left ?_ zero_le
            have hpos : 1 ≤ desc.modulus.totient :=
              Nat.totient_pos.mpr (mul_pos desc.hp.pos desc.hq.pos)
            exact ENNReal.inv_le_one.mpr (by exact_mod_cast hpos)
          · have h0 : gen n desc = 0 :=
              by_contra fun hne => hdesc ((PMF.mem_support_iff _ _).mpr hne)
            simp [h0]
      _ = 1 := by simp [(gen n).tsum_coe]
  simpa [ENNReal.toNNReal_inv] using ENNReal.toNNReal_mono hne hsum

/-- **Trivial `1`-guess sharpness witness:** over any resource predicate `Within` admitting
`strongRSATrivialOneAdversary` at `(n, r)`, concrete `Game.SuccWithin` on `rsaUnitGUOSetup gen`
fails for any error budget `ε n r < (M : ℝ≥0)⁻¹` when all supported totients are bounded by `M`.
-/
theorem not_strongRSA_succWithin_of_trivialOne {gen : RSAGen}
    {Resource : Type*} {Within : ℕ → Resource → StrongRSAAdversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n M : ℕ) (r : Resource)
    (hle : ∀ desc ∈ (gen n).support, desc.modulus.totient ≤ M)
    (hw : Within n r strongRSATrivialOneAdversary) (hε : ε n r < (M : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (strongRSAGame (rsaUnitGUOSetup gen)) Within ε := by
  intro hsucc
  have hbad := (succProbability_strongRSAGame_trivialOne_ge gen n M hle).trans
    (hsucc n r strongRSATrivialOneAdversary hw)
  exact not_lt_of_ge hbad hε

end TrivialGuessSharpness

end Cslib.Crypto
