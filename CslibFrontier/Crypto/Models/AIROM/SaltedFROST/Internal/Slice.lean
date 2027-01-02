/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Good-Salt Decoupling for Salted FROST

Internal bridge lemmas shared by the zero-query bounds and the forking reductions: planting a
single-salt random-oracle slice over a base oracle, and splitting a `P`-bit-fixing salted oracle
into the bad-salt loss `P / |Salt|` plus an average over fresh salt-`a` slices.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedFROST.Internal.plantFrostSlice`: plant a salt-`a` slice over `H0`.

## Main results

* `Cslib.Crypto.AIROM.SaltedFROST.Internal.bfrom_frost_salt_split_le`: good-salt decoupling.
-/

namespace Cslib.Crypto.AIROM.SaltedFROST.Internal

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal

/-! ### Good-Salt Decoupling Helper -/

/-- Plant a single-salt oracle slice `h` onto salt `a` over a base oracle `H0`. -/
@[expose] public noncomputable def plantFrostSlice {Party G Salt M F : Type}
    (a : Salt) (H0 : Salt × FrostROInput Party G M → F) (h : FrostROInput Party G M → F) :
    Salt × FrostROInput Party G M → F :=
  Function.extend (fun x => (a, x)) h H0

/-- On any queried input with salt `a`, `plantFrostSlice a H0 h` returns `h x`. -/
@[simp] public theorem plantFrostSlice_self {Party G Salt M F : Type}
    (a : Salt) (H0 : Salt × FrostROInput Party G M → F) (h : FrostROInput Party G M → F)
    (x : FrostROInput Party G M) :
    plantFrostSlice a H0 h (a, x) = h x :=
  (Prod.mk_right_injective a).extend_apply h H0 x

/-- On any queried input with salt `a' != a`, `plantFrostSlice a H0 h` returns `H0 (a', x)`. -/
public theorem plantFrostSlice_ne {Party G Salt M F : Type}
    {a a' : Salt} (hne : a' ≠ a) (H0 : Salt × FrostROInput Party G M → F)
    (h : FrostROInput Party G M → F) (x : FrostROInput Party G M) :
    plantFrostSlice a H0 h (a', x) = H0 (a', x) :=
  Function.extend_apply' h H0 (a', x) fun ⟨_, hx⟩ => hne (congrArg Prod.fst hx).symm

/-- Decouple a `P`-bit-fixing salted oracle into the bad-salt loss `P / |Salt|` plus the average
over salts `a`, base oracles `H0 <- O.toPMF`, and independent fresh salt-`a` slices. -/
public theorem bfrom_frost_salt_split_le {Party G Salt M F : Type}
    [Fintype Party] [DecidableEq Party] [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype F] [Nonempty F] {P : ℕ}
    (O : BitFixingOracle (Salt × FrostROInput Party G M) F P)
    (body : Salt → ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F) Bool)
    {ε : ℝ}
    (hgood : ∀ (a : Salt) (H0 : Salt × FrostROInput Party G M → F),
      (Fintype.card (FrostROInput Party G M → F) : ℝ)⁻¹ *
          ∑ h : FrostROInput Party G M → F,
            Pr[(body a).run fun x => pure (plantFrostSlice a H0 h x)] ≤ ε) :
    (Game.succProbability (bfromGame (γ := Unit) O (fun _ => do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      body a) (fun _ => pure ())) : ℝ) ≤ (P : ℝ) / (Fintype.card Salt : ℝ) + ε := by
  classical
  have hε : 0 ≤ ε :=
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).trans
      (hgood (Classical.arbitrary Salt) (fun _ => Classical.arbitrary F))
  let badSalts : Finset Salt := O.fixed.image Prod.fst
  have hsplit : (Game.succProbability (bfromGame (γ := Unit) O (fun _ => do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        body a) (fun _ => pure ())) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ H : Salt × FrostROInput Party G M → F, (O.toPMF H).toReal *
          Pr[(body a).run fun x => pure (H x)] := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun H _ => by ring)
  have hterm (a : Salt) : ∑ H, (O.toPMF H).toReal * Pr[(body a).run fun x => pure (H x)] ≤
      (if a ∈ badSalts then (1 : ℝ) else 0) + ε := by
    by_cases ha : a ∈ badSalts
    · rw [ite_eq_left ha]
      have hle1 : ∑ H, (O.toPMF H).toReal * Pr[(body a).run fun x => pure (H x)] ≤ 1 :=
        (Finset.sum_le_sum fun H _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
          (Probability.PMF.toReal_apply_le_one _ _)).trans_eq (Probability.PMF.sum_toReal _)
      linarith
    · rw [ite_eq_right ha, zero_add]
      have hres := congrArg (fun ν : PMF Bool => (ν true).toReal)
        (O.toPMF_bind_bind_extend (e := fun x : FrostROInput Party G M => (a, x))
          (fun _ _ h => by simpa using h)
          (fun x hx => ha (Finset.mem_image.mpr ⟨(a, x), hx, rfl⟩))
          fun H => ProbComp.eval ((body a).run fun q => pure (H q))).symm
      simp_rw [Probability.PMF.bind_apply_toReal, uniformOracle,
        Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum] at hres
      rw [hres]
      refine (Finset.sum_le_sum fun H0 _ => mul_le_mul_of_nonneg_left (hgood a H0)
        ENNReal.toReal_nonneg).trans_eq ?_
      rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  have hbad : (badSalts.card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le
  have hSne : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm a) (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
    inv_mul_eq_div, ← mul_assoc, inv_mul_cancel₀ hSne, one_mul]
  gcongr

end Cslib.Crypto.AIROM.SaltedFROST.Internal
