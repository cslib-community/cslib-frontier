/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Shared Salted Slice-Planting Split for Salted PoP-BLS

Internal helper module specializing `Cslib.Crypto.AIROM.plantOracle` and
`Cslib.Crypto.AIROM.sum_toReal_plantOracle_eq` to salt-indexed oracles `Salt x X -> R`, providing
the shared `badSalts` averaging bound (`bfrom_salted_goodSalt_le`) used by both `ZeroQuery` and
`Reduction`, plus the internal probability expansion `bfrom_saltedBLSPoP_split` (kept outside the
umbrella-exported `ZeroQuery` surface).
-/

namespace Cslib.Crypto.AIROM.SaltedBLSPoP

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-- Specialize `Cslib.Crypto.AIROM.plantOracle` to a salt-indexed oracle `Salt x M -> X`
(`K := Unit`). -/
public abbrev blsPlantSlice {Salt M X : Type} [DecidableEq Salt]
    (a : Salt) (H0 : Salt × M → X) (h : M → X) (p : Salt × M) : X :=
  plantOracle a () (fun (s, _, m) => H0 (s, m)) h (p.1, (), p.2)

private def liftSaltOracle {Salt X R : Type} {P : ℕ}
    (O : BitFixingOracle (Salt × X) R P) : BitFixingOracle (Salt × Unit × X) R P where
  fixed := O.fixed.map
    ⟨fun p => (p.1, (), p.2), fun ⟨_, _⟩ ⟨_, _⟩ h => by
      cases h
      rfl⟩
  card_le := by simpa using O.card_le
  vals := fun (s, _, x) => O.vals (s, x)

private theorem sum_toReal_blsPlantSlice_eq {Salt X R : Type}
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle (Salt × X) R P) (a : Salt)
    (hfree : ∀ x : X, (a, x) ∉ O.fixed) (g : (Salt × X → R) → ℝ) :
    ∑ H : Salt × X → R, (O.toPMF H).toReal * g H =
      ∑ H0 : Salt × X → R, (O.toPMF H0).toReal *
        ∑ h : X → R, (uniformOracle X R h).toReal * g (blsPlantSlice a H0 h) := by
  let e : (Salt × X → R) ≃ (Salt × Unit × X → R) :=
    { toFun := fun H ⟨s, _, x⟩ => H (s, x)
      invFun := fun H' p => H' (p.1, (), p.2)
      left_inv := fun _ => rfl
      right_inv := fun H' => funext fun ⟨_, _, _⟩ => rfl }
  let eD : (Salt × X) ≃ (Salt × Unit × X) :=
    { toFun := fun p => (p.1, (), p.2)
      invFun := fun ⟨s, _, x⟩ => (s, x)
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have htoPMF (H : Salt × X → R) : (liftSaltOracle O).toPMF (e H) = O.toPMF H := by
    simp only [BitFixingOracle.toPMF_eq_pi, Probability.PMF.pi_apply]
    refine (Fintype.prod_equiv eD _ _ fun p => ?_).symm
    have hmem : eD p ∈ (liftSaltOracle O).fixed ↔ p ∈ O.fixed := by
      simp only [liftSaltOracle, eD, Finset.mem_map]
      exact ⟨fun ⟨q, hq, heq⟩ => by
        cases q
        cases p
        cases heq
        exact hq, fun hp => ⟨p, hp, rfl⟩⟩
    by_cases hp : p ∈ O.fixed
    · rw [ite_eq_left (hmem.mpr hp), ite_eq_left hp]
      rfl
    · rw [ite_eq_right (mt hmem.mp hp), ite_eq_right hp]
      rfl
  have hfree' : ∀ x : X, (a, (), x) ∉ (liftSaltOracle O).fixed := fun x hx => by
    simp only [liftSaltOracle, Finset.mem_map] at hx
    obtain ⟨⟨a', x'⟩, hmem', heq⟩ := hx
    cases heq
    exact hfree x' hmem'
  have hs := sum_toReal_plantOracle_eq (liftSaltOracle O) a () hfree' (fun H' => g (e.symm H'))
  have hlhs : ∑ H' : Salt × Unit × X → R,
      ((liftSaltOracle O).toPMF H').toReal * g (e.symm H') =
      ∑ H : Salt × X → R, (O.toPMF H).toReal * g H :=
    (Fintype.sum_equiv e _ _ fun H => by simp [htoPMF]).symm
  have hrhs : ∑ H' : Salt × Unit × X → R, ((liftSaltOracle O).toPMF H').toReal *
      ∑ h : X → R, (uniformOracle X R h).toReal * g (e.symm (plantOracle a () H' h)) =
      ∑ H0 : Salt × X → R, (O.toPMF H0).toReal *
        ∑ h : X → R, (uniformOracle X R h).toReal * g (blsPlantSlice a H0 h) :=
    (Fintype.sum_equiv e _ _ fun H0 => by
      rw [htoPMF H0]
      rfl).symm
  rw [← hlhs, ← hrhs]
  exact hs

/-- Shared `badSalts` averaging bound for a salt-indexed `P`-bit-fixing oracle `O`: pays
`P / |Salt|` for salts touched by `O.fixed` and applies `hgood` to every untouched salt slice via
`Cslib.Crypto.AIROM.sum_toReal_plantOracle_eq`. -/
public theorem bfrom_salted_goodSalt_le {Salt X R : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle (Salt × X) R P)
    (f : Salt → (Salt × X → R) → ℝ) (sim : Salt → (Salt × X → R) → ℝ) {err : ℝ}
    (hf1 : ∀ a H, f a H ≤ 1) (herr : 0 ≤ err) (hsim0 : ∀ a H0, 0 ≤ sim a H0)
    (hgood : ∀ a H0, (∀ x : X, (a, x) ∉ O.fixed) →
      ∑ h : X → R, (uniformOracle X R h).toReal * f a (blsPlantSlice a H0 h) ≤
        err + sim a H0) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal * f a H ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + err +
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H0, (O.toPMF H0).toReal * sim a H0 := by
  classical
  let badSalts : Finset Salt := O.fixed.image Prod.fst
  have hterm (a : Salt) : ∑ H, (O.toPMF H).toReal * f a H ≤
      (if a ∈ badSalts then (1 : ℝ) else 0) + err + ∑ H0, (O.toPMF H0).toReal * sim a H0 := by
    by_cases ha : a ∈ badSalts
    · rw [ite_eq_left ha]
      have hle1 : ∑ H, (O.toPMF H).toReal * f a H ≤ 1 :=
        (Finset.sum_le_sum fun _ _ =>
          mul_le_of_le_one_right ENNReal.toReal_nonneg (hf1 a _)).trans_eq
            (Probability.PMF.sum_toReal _)
      have hsnn : 0 ≤ ∑ H0, (O.toPMF H0).toReal * sim a H0 :=
        Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (hsim0 a _)
      linarith
    · rw [ite_eq_right ha, zero_add]
      have hfree : ∀ x : X, (a, x) ∉ O.fixed := fun x hx =>
        ha (Finset.mem_image.mpr ⟨(a, x), hx, rfl⟩)
      rw [sum_toReal_blsPlantSlice_eq O a hfree (f a),
        show err = (∑ H0, (O.toPMF H0).toReal) * err by
          rw [Probability.PMF.sum_toReal, one_mul],
        Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun H0 _ => ?_
      rw [← mul_add (O.toPMF H0).toReal]
      exact mul_le_mul_of_nonneg_left (hgood a H0 hfree) ENNReal.toReal_nonneg
  have hbad : (badSalts.card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le
  have hSne : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm a) (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_add, mul_add, inv_mul_eq_div, ← mul_assoc, inv_mul_cancel₀ hSne, one_mul]
  gcongr

/-- Split `bfromGame O (saltedBLSPoPExp pair g1 k q) B` over `sk`, salt `a`, and oracle `H`. -/
public theorem bfrom_saltedBLSPoP_split {F G₀ G₁ Gₜ Salt M State : Type}
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P k q : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P)
    (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) :
    (Game.succProbability (bfromGame O (saltedBLSPoPExp pair g₁ k q) B) : ℝ) =
      (Fintype.card Fˣ : ℝ)⁻¹ * ∑ sk : Fˣ, (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ H : Salt × (M ⊕ G₁) → G₀, (O.toPMF H).toReal *
          Pr[(ProbOracleComp.query (a, Sum.inr ((sk : F) • g₁)) >>= fun hStar =>
            blsMultiSigLoop true pair g₁ k (sk : F) a ((sk : F) • hStar) B q [] none).run
            fun x => pure (H x)] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [saltedBLSPoPExp, run_bind, run_sample, ProbComp.probability_bind,
    ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by
        rw [mul_left_comm]
        exact congrArg _ (mul_left_comm _ _ _))

end Cslib.Crypto.AIROM.SaltedBLSPoP
