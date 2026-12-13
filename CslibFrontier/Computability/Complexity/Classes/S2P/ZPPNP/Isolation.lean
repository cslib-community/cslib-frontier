/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.S2P.ZPPNP.Program

import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.WordCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pairwise-independent isolation and single-round halving analysis for Cai's theorem

This submodule proves the pairwise-independent subset-isolation bound for `LinearHash.affineHash`
and links it to `buildTrialListProgram`, `caiRoundStepProgram`, and the surviving-witness invariant
`goodAt`.

## Main definitions

* `Cslib.Complexity.survivingY`: surviving YES witnesses `y ∈ {0, 1}^m` consistent with `sideZ`.
* `Cslib.Complexity.goodAt`: round-halving invariant asserting either early halting or
  `2 ^ t * #Y_t ≤ 2 ^ m`.
* `Cslib.Complexity.blockBadForZ`: predicate that a round coin block fails to isolate a unique
  witness agreeing with `z` in every trial.

## Main results

* `Cslib.Complexity.cai_union_arith`: arithmetic union bound across all `m + 1` rounds and `2 ^ mZ`
  counterexamples.
* `Cslib.Complexity.round_step_fail_implies`: failure of `goodAt (t + 1)` implies the existence of
  a heavy counterexample `z` for which the round coin block satisfies `blockBadForZ`.
* `Cslib.Complexity.card_filter_blockBadForZ_le`: `(15 / 16) ^ k` tail bound on `blockBadForZ`.

## References

* [J.-Y. Cai, *S₂^p ⊆ ZPP^{NP}*][Cai2007]
-/

public section

namespace Cslib.Complexity

open Finset Probability Turing.MultiTapeTM BitString LinearHash

variable {α : Type}

/-! ### Pairwise-independent isolation and round-halving combinatorics for Cai's proof -/

section CaiCombinatorics

/-- Clear denominators from a density equality `s.dens = (k : ℚ≥0)⁻¹`. -/
private theorem card_mul_eq_of_dens_eq_inv {ι : Type*} [Fintype ι] {s : Finset ι} {k : ℕ}
    (hk : 0 < k) (hι : 0 < Fintype.card ι) (hd : s.dens = (k : ℚ≥0)⁻¹) :
    s.card * k = Fintype.card ι := by
  rw [Finset.dens_eq_card_div_card] at hd
  have h1 : (k : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h2 : (Fintype.card ι : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hι.ne'
  have hq : (s.card : ℚ≥0) * k = Fintype.card ι := by
    calc (s.card : ℚ≥0) * k
        = ((s.card : ℚ≥0) / Fintype.card ι) * ((Fintype.card ι : ℚ≥0) * k) := by
          rw [← mul_assoc, div_mul_cancel₀ _ h2]
      _ = (k : ℚ≥0)⁻¹ * ((Fintype.card ι : ℚ≥0) * k) := by rw [hd]
      _ = Fintype.card ι := by rw [mul_left_comm, inv_mul_cancel₀ h1, mul_one]
  exact_mod_cast hq

private theorem card_isoCell_mul_ge {ι X Out : Type*}
    [Fintype ι] [DecidableEq X] [Fintype Out] [DecidableEq Out]
    {h : ι → X → Out} (hh : IsPairwiseIndependentHash h)
    {Y : Finset X} {b₀ : Out} {y₀ : X} (hy₀Y : y₀ ∈ Y) :
    (Fintype.card Out - (Y.card - 1)) * Fintype.card ι ≤
      Fintype.card Out ^ 2 * #{s : ι | Y.filter (fun y => h s y = b₀) = {y₀}} := by
  classical
  let isoCell : Finset ι := univ.filter fun s => Y.filter (fun y => h s y = b₀) = {y₀}
  let hit : Finset ι := univ.filter fun s => h s y₀ = b₀
  let collide : Finset ι :=
    (Y.erase y₀).biUnion fun y => univ.filter fun s => h s y₀ = b₀ ∧ h s y = b₀
  have hsub : hit ⊆ isoCell ∪ collide := by
    intro s hs
    simp only [hit, mem_filter, mem_univ, true_and] at hs
    by_cases hc : s ∈ collide
    · exact mem_union_right _ hc
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      ext y
      simp only [mem_filter, mem_singleton]
      refine ⟨fun ⟨hyY, hsy⟩ => by_contra fun hne =>
          hc (mem_biUnion.mpr ⟨y, mem_erase.mpr ⟨hne, hyY⟩,
            mem_filter.mpr ⟨mem_univ _, hs, hsy⟩⟩),
        fun h => h ▸ ⟨hy₀Y, hs⟩⟩
  have hpos : 0 < Fintype.card Out := Fintype.card_pos_iff.mpr ⟨b₀⟩
  have hι : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr (hh.nonempty y₀ b₀)
  have hhit_mul : hit.card * Fintype.card Out = Fintype.card ι :=
    card_mul_eq_of_dens_eq_inv hpos hι (hh.dens_filter_apply_eq y₀ b₀)
  have hpair_mul : ∀ y ∈ Y.erase y₀,
      #{s : ι | h s y₀ = b₀ ∧ h s y = b₀} * Fintype.card Out ^ 2 = Fintype.card ι := fun y hy =>
    card_mul_eq_of_dens_eq_inv (pow_pos hpos 2) hι
      (by simpa only [Nat.cast_pow] using
        hh.dens_filter_apply_eq_and_apply_eq (Finset.ne_of_mem_erase hy).symm b₀ b₀)
  have hcollide_mul : collide.card * Fintype.card Out ^ 2 ≤ (Y.card - 1) * Fintype.card ι := by
    calc collide.card * Fintype.card Out ^ 2
        ≤ (∑ y ∈ Y.erase y₀, #{s : ι | h s y₀ = b₀ ∧ h s y = b₀}) * Fintype.card Out ^ 2 :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ y ∈ Y.erase y₀, #{s : ι | h s y₀ = b₀ ∧ h s y = b₀} * Fintype.card Out ^ 2 :=
          Finset.sum_mul _ _ _
      _ = ∑ _y ∈ Y.erase y₀, Fintype.card ι := Finset.sum_congr rfl hpair_mul
      _ = (Y.card - 1) * Fintype.card ι := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hy₀Y]
  have hmul : Fintype.card Out * Fintype.card ι ≤
      Fintype.card Out ^ 2 * isoCell.card + (Y.card - 1) * Fintype.card ι := by
    calc Fintype.card Out * Fintype.card ι
        = hit.card * Fintype.card Out ^ 2 := by
          rw [← hhit_mul]
          ring
      _ ≤ (isoCell.card + collide.card) * Fintype.card Out ^ 2 :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
      _ = Fintype.card Out ^ 2 * isoCell.card + collide.card * Fintype.card Out ^ 2 := by ring
      _ ≤ Fintype.card Out ^ 2 * isoCell.card + (Y.card - 1) * Fintype.card ι :=
          Nat.add_le_add_left hcollide_mul _
  rw [Nat.sub_mul]
  convert Nat.sub_le_iff_le_add.mpr hmul

/-- **Pairwise-independent subset isolation bound**: for any pairwise-independent hash family
`h : ι → X → Out`, subset `G ⊆ Y` of finite sets in `X`, and target `b₀ : Out`,
`#G * (|Out| - (#Y - 1)) * |ι| ≤ |Out|^2 * #{s : ι | ∃ y₀ ∈ G, {y ∈ Y | h s y = b₀} = {y₀}}`. -/
private theorem card_filter_exists_unique_mem_mul_le {ι X Out : Type*}
    [Fintype ι] [DecidableEq X] [Fintype Out] [DecidableEq Out]
    {h : ι → X → Out} (hh : IsPairwiseIndependentHash h)
    {G Y : Finset X} (hGY : G ⊆ Y) (b₀ : Out) :
    G.card * (Fintype.card Out - (Y.card - 1)) * Fintype.card ι ≤
      Fintype.card Out ^ 2 *
        #{s : ι | ∃ y₀ ∈ G, Y.filter (fun y => h s y = b₀) = {y₀}} := by
  classical
  let isoCell (y₀ : X) : Finset ι := univ.filter fun s => Y.filter (fun y => h s y = b₀) = {y₀}
  have hdisj : (G : Set X).PairwiseDisjoint isoCell := by
    intro y₁ _ y₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [isoCell, mem_filter, mem_univ, true_and] at hs₁ hs₂
    exact hne (Finset.singleton_injective (hs₁.symm.trans hs₂))
  have hsum : #{s : ι | ∃ y₀ ∈ G, Y.filter (fun y => h s y = b₀) = {y₀}} =
      ∑ y₀ ∈ G, (isoCell y₀).card := by
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext s
    simp only [isoCell, mem_filter, mem_univ, true_and, mem_biUnion]
  calc G.card * (Fintype.card Out - (Y.card - 1)) * Fintype.card ι
      = ∑ _y₀ ∈ G, (Fintype.card Out - (Y.card - 1)) * Fintype.card ι := by
          rw [Finset.sum_const, smul_eq_mul, mul_assoc]
    _ ≤ ∑ y₀ ∈ G, Fintype.card Out ^ 2 * (isoCell y₀).card :=
          Finset.sum_le_sum fun y₀ hy₀G => by
            convert card_isoCell_mul_ge hh (hGY hy₀G)
    _ = Fintype.card Out ^ 2 *
          #{s : ι | ∃ y₀ ∈ G, Y.filter (fun y => h s y = b₀) = {y₀}} := by
          rw [← Finset.mul_sum, hsum]

private theorem card_good_succ_mul_le {m t d' YCard GCard goodCard : ℕ}
    (htd : t + (d' + 1) = m) (hY : 2 ^ t * YCard ≤ 2 ^ m)
    (hG : 2 ^ m < 2 ^ (t + 1) * GCard)
    (hiso : GCard * (2 ^ (d' + 1 + 1) - (YCard - 1)) *
        2 ^ ((d' + 1 + 1) * m + (d' + 1 + 1)) ≤
      (2 ^ (d' + 1 + 1)) ^ 2 * goodCard) :
    2 ^ ((d' + 1 + 1) * m + (d' + 1 + 1)) ≤ 16 * goodCard := by
  have hm : 2 ^ m = 2 ^ t * (2 * 2 ^ d') := by
    rw [← htd, pow_add, show d' + 1 = 1 + d' from Nat.add_comm d' 1, pow_add, pow_one]
  have hm1 : 2 ^ m = 2 ^ (t + 1) * 2 ^ d' := by
    rw [← htd, pow_add, pow_add, pow_one]
    ring
  have hY_le : YCard ≤ 2 * 2 ^ d' :=
    Nat.le_of_mul_le_mul_left (hm ▸ hY) (pow_pos (by decide) _)
  have hG_ge : 2 ^ d' + 1 ≤ GCard := Nat.lt_of_mul_lt_mul_left (hm1 ▸ hG)
  have hOut : 2 ^ (d' + 1 + 1) = 4 * 2 ^ d' := by
    rw [pow_add, pow_add]
    ring
  have hposd : 0 < 2 ^ d' := pow_pos (by decide) _
  have hsub : 2 * 2 ^ d' + 1 ≤ 2 ^ (d' + 1 + 1) - (YCard - 1) := by
    rw [hOut]
    omega
  have hprod : 2 * (2 ^ d') ^ 2 ≤ GCard * (2 ^ (d' + 1 + 1) - (YCard - 1)) :=
    (show 2 * (2 ^ d') ^ 2 ≤ (2 ^ d' + 1) * (2 * 2 ^ d' + 1) by nlinarith).trans
      (Nat.mul_le_mul hG_ge hsub)
  have hmul : (2 ^ (d' + 1 + 1)) ^ 2 * 2 ^ ((d' + 1 + 1) * m + (d' + 1 + 1)) ≤
      (2 ^ (d' + 1 + 1)) ^ 2 * (16 * goodCard) := by
    calc (2 ^ (d' + 1 + 1)) ^ 2 * 2 ^ ((d' + 1 + 1) * m + (d' + 1 + 1))
        = (16 * (2 ^ d') ^ 2) * 2 ^ ((d' + 1 + 1) * m + (d' + 1 + 1)) := by
          rw [hOut]
          ring
      _ ≤ (16 * (2 * (2 ^ d') ^ 2)) * 2 ^ ((d' + 1 + 1) * m + (d' + 1 + 1)) := by
          have : (2 ^ d') ^ 2 ≤ 2 * (2 ^ d') ^ 2 := Nat.le_mul_of_pos_left _ (by decide)
          gcongr
      _ ≤ 16 * (GCard * (2 ^ (d' + 1 + 1) - (YCard - 1))) *
            2 ^ ((d' + 1 + 1) * m + (d' + 1 + 1)) := by gcongr
      _ = 16 * (GCard * (2 ^ (d' + 1 + 1) - (YCard - 1)) *
            2 ^ ((d' + 1 + 1) * m + (d' + 1 + 1))) := by ring
      _ ≤ 16 * ((2 ^ (d' + 1 + 1)) ^ 2 * goodCard) := Nat.mul_le_mul_left 16 hiso
      _ = (2 ^ (d' + 1 + 1)) ^ 2 * (16 * goodCard) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (pow_pos (pow_pos (by decide) _) _)

/-- In round `t ≤ m` with hash dimension `d + 1` (`t + d = m`), if `#Y ≤ 2 ^ d` and
`#G > 2 ^ (d - 1)` (`G ⊆ Y`), then at most `15 / 16` of affine hash seeds of length
`(d + 1) * m + (d + 1)` fail to isolate a unique `y₀ ∈ G` inside `Y`
(`hashZero (d + 1) m s y = true`). -/
private theorem card_filter_seed_not_isolates_le {m t d : ℕ} (htd : t + d = m)
    {G Y : Finset (BitString m)} (hGY : G ⊆ Y)
    (hY : 2 ^ t * Y.card ≤ 2 ^ m) (hG : 2 ^ m < 2 ^ (t + 1) * G.card) :
    16 * #{s : BitString ((d + 1) * m + (d + 1)) |
      ¬ ∃ y₀ ∈ G, Y.filter (fun y => hashZero (d + 1) m (List.ofFn s) (List.ofFn y) = true) =
        {y₀}} ≤ 15 * 2 ^ ((d + 1) * m + (d + 1)) := by
  let hFam : BitString ((d + 1) * m + (d + 1)) → BitString m → BitString (d + 1) :=
    fun s y => LinearHash.affineHash (LinearHash.affineSeedEquiv (d + 1) m s) y
  have hiso := card_filter_exists_unique_mem_mul_le
    ((LinearHash.isPairwiseIndependentHash_affineHash (d + 1) m).comp_seedEquiv
      (LinearHash.affineSeedEquiv (d + 1) m)) hGY (0 : BitString (d + 1))
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hiso
  let good : Finset (BitString ((d + 1) * m + (d + 1))) := univ.filter fun s =>
    ∃ y₀ ∈ G, Y.filter (fun y => hashZero (d + 1) m (List.ofFn s) (List.ofFn y) = true) = {y₀}
  have heq : good.card =
      #{s : BitString ((d + 1) * m + (d + 1)) |
        ∃ y₀ ∈ G, Y.filter (fun y => hFam s y = 0) = {y₀}} :=
    congrArg Finset.card (Finset.filter_congr fun s _ =>
      exists_congr fun _ => and_congr_right fun _ => by
        rw [Finset.filter_congr fun y _ => hashZero_ofFn s y])
  rw [← heq] at hiso
  have hcomp : good.card +
      #{s : BitString ((d + 1) * m + (d + 1)) |
        ¬ ∃ y₀ ∈ G, Y.filter (fun y => hashZero (d + 1) m (List.ofFn s) (List.ofFn y) = true) =
          {y₀}} = 2 ^ ((d + 1) * m + (d + 1)) := by
    rw [Finset.card_filter_add_card_filter_not, card_univ, BitString.card]
  have hgood_bound : 2 ^ ((d + 1) * m + (d + 1)) ≤ 16 * good.card := by
    rcases d with _ | d'
    · have htm : t = m := by omega
      rw [htm] at hY hG
      have hpos : 0 < 2 ^ m := pow_pos (by decide) _
      have hY1 : Y.card ≤ 1 := by nlinarith
      have hGpos : 0 < G.card := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hG
        exact Nat.not_lt_zero _ hG
      have hGYcard : G.card ≤ Y.card := Finset.card_le_card hGY
      have hG1 : G.card = 1 := by omega
      have hY1' : Y.card = 1 := by omega
      rw [hG1, hY1'] at hiso
      simp only [zero_add, pow_one, one_mul, Nat.sub_self, Nat.sub_zero] at hiso ⊢
      omega
    · exact card_good_succ_mul_le htd hY hG hiso
  omega

/-- Arithmetic union bound: across all `m + 1` rounds and all `2 ^ mZ` candidate NO witnesses,
`k = 16 * (m + mZ + 4)` trials with per-trial error `15 / 16` give total failure fraction at most
`1 / 16`. -/
theorem cai_union_arith (m mZ : ℕ) :
    16 * (m + 1) * 2 ^ mZ * 15 ^ (16 * (m + mZ + 4)) ≤ 16 ^ (16 * (m + mZ + 4)) := by
  have hm : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self (n := m)
  have h16 : 2 * 15 ^ 16 ≤ 16 ^ 16 := by decide
  have hpow : (2 * 15 ^ 16) ^ (m + mZ + 4) ≤ (16 ^ 16) ^ (m + mZ + 4) :=
    Nat.pow_le_pow_left h16 (m + mZ + 4)
  have hlhs : 16 * (m + 1) * 2 ^ mZ * 15 ^ (16 * (m + mZ + 4)) ≤
      (2 * 15 ^ 16) ^ (m + mZ + 4) := by
    calc 16 * (m + 1) * 2 ^ mZ * 15 ^ (16 * (m + mZ + 4))
        ≤ 16 * 2 ^ m * 2 ^ mZ * 15 ^ (16 * (m + mZ + 4)) := by gcongr
      _ = 2 ^ (m + mZ + 4) * (15 ^ 16) ^ (m + mZ + 4) := by
          rw [pow_add, pow_add, show (2 : ℕ) ^ 4 = 16 from by decide, ← pow_mul]
          ring
      _ = (2 * 15 ^ 16) ^ (m + mZ + 4) := by rw [← mul_pow]
  refine hlhs.trans (hpow.trans_eq ?_)
  rw [← pow_mul]

end CaiCombinatorics

/-! ### Surviving witness sets, trial isolation, and round-halving failure bounds -/

/-- Surviving YES-witness set `Y(S)` at counterexample list `sideZ` for raw verifier `V_raw` and
instance `a`. -/
@[expose] def survivingY (V_raw : List Bool × List Bool → Bool) (a : α)
    (enc : α ↪ List Bool) (m : ℕ) (sideZ : List (List Bool)) : Finset (BitString m) :=
  univ.filter fun y => sideZ.all fun z => V_raw (enc a, List.ofFn y ++ z)

/-- Round-halving invariant at round `t`: either `caiStateAt` has already halted with a definitive
result, or the surviving witness set satisfies `2 ^ t * #(survivingY ...) ≤ 2 ^ p(|enc a|)`. -/
@[expose] def goodAt (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (t : ℕ) (coins : List Bool) : Prop :=
  let st := caiStateAt enc p q V_raw a t coins
  st.result.isSome ∨
    2 ^ t * (survivingY V_raw a enc (p.eval (enc a).length) st.sideZ).card ≤
      2 ^ p.eval (enc a).length

private noncomputable def trialStateAt (V_raw : List Bool × List Bool → Bool)
    (inp : CaiTrialInput) (j : ℕ) : CaiTrialState :=
  OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
    (OracleComp.iterate j (caiTrialStepProgram inp) ⟨0, []⟩)

private theorem trialStateAt_idx_mono (V_raw : List Bool × List Bool → Bool)
    (inp : CaiTrialInput) (j : ℕ) :
    (trialStateAt V_raw inp j).trialIdx = j ∧
      (trialStateAt V_raw inp j).found ⊆ (trialStateAt V_raw inp (j + 1)).found := by
  have stateAt_succ : ∀ k, trialStateAt V_raw inp (k + 1) =
      OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (caiTrialStepProgram inp (trialStateAt V_raw inp k)) := by
    intro k
    dsimp only [trialStateAt]
    rw [OracleComp.interpret_id_iterate, Function.iterate_succ_apply',
      ← OracleComp.interpret_id_iterate]
  have hstep (s : CaiTrialState) :
      let s' := (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (caiTrialStepProgram inp s)).run
      s'.trialIdx = s.trialIdx + 1 ∧ s.found ⊆ s'.found := by
    dsimp only [caiTrialStepProgram]
    simp only [OracleComp.interpret_bind, Id.run_bind]
    split_ifs <;> simp only [OracleComp.interpret_map, OracleComp.interpret_pure,
      Id.run_map, Id.run_pure, List.subset_append_left, List.Subset.refl, and_self]
  refine ⟨?_, ?_⟩
  · induction j with
    | zero =>
      dsimp only [trialStateAt]
      rw [OracleComp.interpret_id_iterate, Function.iterate_zero_apply]
    | succ k ih =>
      rw [stateAt_succ k]
      exact (hstep (trialStateAt V_raw inp k)).1.trans (congrArg (· + 1) ih)
  · rw [stateAt_succ j]
    exact (hstep (trialStateAt V_raw inp j)).2

private theorem mem_trialStateAt_succ {V_raw : List Bool × List Bool → Bool}
    (inp : CaiTrialInput) (i : ℕ) (y₀ : List Bool) (hy₀Len : y₀.length = inp.lenY)
    (hy₀Hash : hashZero inp.hashDim inp.lenY
      ((BitString.listBlock inp.seedStride inp.roundCoins i).take
        (inp.hashDim * inp.lenY + inp.hashDim)) y₀ = true)
    (hy₀All : ∀ z ∈ inp.sideList, V_raw (inp.instWord, y₀ ++ z) = true)
    (huniq : ∀ y : List Bool, y.length = inp.lenY →
      hashZero inp.hashDim inp.lenY
        ((BitString.listBlock inp.seedStride inp.roundCoins i).take
          (inp.hashDim * inp.lenY + inp.hashDim)) y = true →
      (∀ z ∈ inp.sideList, V_raw (inp.instWord, y ++ z) = true) → y = y₀) :
    y₀ ∈ (trialStateAt V_raw inp (i + 1)).found := by
  classical
  have hidx : (trialStateAt V_raw inp i).trialIdx = i := (trialStateAt_idx_mono V_raw inp i).1
  have hsucc : trialStateAt V_raw inp (i + 1) =
      OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (caiTrialStepProgram inp (trialStateAt V_raw inp i)) := by
    dsimp only [trialStateAt]
    rw [OracleComp.interpret_id_iterate, Function.iterate_succ_apply',
      ← OracleComp.interpret_id_iterate]
  rw [hsucc]
  change y₀ ∈ (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
    (caiTrialStepProgram inp (trialStateAt V_raw inp i))).run.found
  dsimp only [caiTrialStepProgram]
  simp only [hidx, OracleComp.interpret_bind, Id.run_bind]
  have hqMem : { trialSeedQuery inp i with prefixBits := [] } ∈
      encCaiOracleQuery ⁻¹' caiOracle V_raw := by
    rw [Set.mem_preimage, caiOracle, encCaiOracleQuery.injective.mem_set_image]
    simp only [Set.mem_ofPred_eq, caiQueryHolds, trialSeedQuery, Bool.false_eq_true, ↓reduceIte]
    exact ⟨y₀, hy₀Len, List.nil_prefix, hy₀Hash, hy₀All⟩
  have hqBit : (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (queryBit (encCaiOracleQuery (trialSeedQuery inp i)))).run = true := by
    dsimp only [Id.run]
    rw [interpret_queryBit_encCaiOracleQuery, decide_eq_true_eq]
    rw [Set.mem_preimage, caiOracle, encCaiOracleQuery.injective.mem_set_image] at hqMem
    simpa only [trialSeedQuery] using hqMem
  rw [hqBit]
  simp only [↓reduceIte, OracleComp.interpret_map, Id.run_map]
  have hextr := interpret_extractBitsProgram hqMem
  have hyLen : (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (extractBitsProgram (trialSeedQuery inp i))).length = inp.lenY := by
    simpa only [trialSeedQuery, Bool.false_eq_true, ↓reduceIte] using hextr.1
  have hyMem := hextr.2
  simp only [Set.mem_preimage, caiOracle, encCaiOracleQuery.injective.mem_set_image,
    Set.mem_ofPred_eq, caiQueryHolds, trialSeedQuery, Bool.false_eq_true, ↓reduceIte] at hyMem
  obtain ⟨w, hwLen, hwPref, hwHash, hwAll⟩ := hyMem
  have hweq : w = OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (extractBitsProgram (trialSeedQuery inp i)) := by
    obtain ⟨t, ht⟩ := hwPref
    have htnil : t = [] := by
      have hlen := congrArg List.length ht
      rw [List.length_append, hwLen] at hlen
      have hyLen' : (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
          (extractBitsProgram (trialSeedQuery inp i))).length = inp.lenY := hyLen
      simp only [caiOracle, caiQueryHolds, trialSeedQuery] at hyLen'
      rw [hyLen'] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [htnil, List.append_nil] at ht
    exact ht.symm
  have hyEq : OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (extractBitsProgram (trialSeedQuery inp i)) = y₀ := by
    rw [← hweq]
    exact huniq w hwLen hwHash hwAll
  simp only [hyEq, Id.run, List.mem_append, List.mem_singleton, or_true]

private theorem mem_found_buildTrialListProgram {V_raw : List Bool × List Bool → Bool}
    (inp : CaiTrialInput) (i : ℕ) (hi : i < inp.numTrials) (y₀ : List Bool)
    (hy₀Len : y₀.length = inp.lenY)
    (hy₀Hash : hashZero inp.hashDim inp.lenY
      ((BitString.listBlock inp.seedStride inp.roundCoins i).take
        (inp.hashDim * inp.lenY + inp.hashDim)) y₀ = true)
    (hy₀All : ∀ z ∈ inp.sideList, V_raw (inp.instWord, y₀ ++ z) = true)
    (huniq : ∀ y : List Bool, y.length = inp.lenY →
      hashZero inp.hashDim inp.lenY
        ((BitString.listBlock inp.seedStride inp.roundCoins i).take
          (inp.hashDim * inp.lenY + inp.hashDim)) y = true →
      (∀ z ∈ inp.sideList, V_raw (inp.instWord, y ++ z) = true) → y = y₀) :
    y₀ ∈ (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (buildTrialListProgram inp)).found := by
  have hmemAt := mem_trialStateAt_succ inp i y₀ hy₀Len hy₀Hash hy₀All huniq
  have hlift : ∀ d, y₀ ∈ (trialStateAt V_raw inp (i + 1 + d)).found := by
    intro d
    induction d with
    | zero => simpa only [Nat.add_zero] using hmemAt
    | succ d ih => exact (trialStateAt_idx_mono V_raw inp (i + 1 + d)).2 ih
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
  change y₀ ∈ (trialStateAt V_raw inp inp.numTrials).found
  rw [hd]
  exact hlift d

/-- Predicate holding when all `k` hash trials in round coin block `w` fail to isolate a unique
witness `y₀ ∈ Y` agreeing with `z`. -/
@[expose] def blockBadForZ {α : Type} (enc : α ↪ List Bool)
    (V_raw : List Bool × List Bool → Bool) (a : α) (m mZ k stride d : ℕ)
    (Y : Finset (BitString m)) (z : BitString mZ) (w : BitString (k * stride)) : Prop :=
  ∀ i : Fin k, ¬ ∃ y₀ ∈ Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true,
    Y.filter (fun y => hashZero (d + 1) m
      ((List.ofFn (BitString.block w i)).take ((d + 1) * m + (d + 1)))
      (List.ofFn y) = true) = {y₀}

open Classical in
/-- Unfolding a non-halting round step of `caiRoundStepProgram`: if neither `st` nor the next
state has a definitive result, then the step extracts a counterexample `zList` of length `inp.lenZ`
that kills every candidate in the round's trial list and appends it to `st.sideZ`. -/
private theorem caiRoundStep_not_halted_spec {V_raw : List Bool × List Bool → Bool}
    (inp : CaiRoundInput) (st : CaiRoundState)
    (hst : st.result.isSome = false)
    (hnext : (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (caiRoundStepProgram inp st)).result.isSome = false) :
    let trialSt := OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (buildTrialListProgram (caiRoundTrialInput inp st))
    let zList : List Bool := OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (extractBitsProgram (caiQueryZ inp trialSt.found))
    (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (caiRoundStepProgram inp st)).sideZ = st.sideZ ++ [zList] ∧
      zList.length = inp.lenZ ∧
      ∀ y ∈ trialSt.found, V_raw (inp.instWord, y ++ zList) = false := by
  intro trialSt zList
  have hnotRes : ¬ st.result.isSome = true := by
    rw [hst]
    exact Bool.false_ne_true
  change ((OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (caiRoundStepProgram inp st)).run).result.isSome = false at hnext
  change ((OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (caiRoundStepProgram inp st)).run).sideZ = _ ∧ _
  dsimp only [caiRoundStepProgram] at hnext ⊢
  simp only [ite_eq_right hnotRes, OracleComp.interpret_bind, Id.run_bind] at hnext ⊢
  set hasY : Bool := (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
    (queryBit (encCaiOracleQuery (caiQueryY inp st.sideZ)))).run
  have hhasY : hasY = true := by
    by_contra hYf
    have hYf' : (!hasY) = true := by
      rw [Bool.eq_false_iff.mpr hYf]
      rfl
    simp only [ite_eq_left hYf', OracleComp.interpret_pure, Id.run_pure] at hnext
    exact Bool.noConfusion hnext
  have hYfFalse : ¬ (!hasY) = true := by
    rw [hhasY]
    exact Bool.false_ne_true
  simp only [ite_eq_right hYfFalse, OracleComp.interpret_bind, Id.run_bind] at hnext ⊢
  set hasZ : Bool := (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
    (queryBit (encCaiOracleQuery (caiQueryZ inp (Id.run trialSt).found)))).run
  have hhasZ : hasZ = true := by
    by_contra hZf
    have hZf' : (!hasZ) = true := by
      rw [Bool.eq_false_iff.mpr hZf]
      rfl
    simp only [ite_eq_left hZf', OracleComp.interpret_pure, Id.run_pure] at hnext
    exact Bool.noConfusion hnext
  have hZfFalse : ¬ (!hasZ) = true := by
    rw [hhasZ]
    exact Bool.false_ne_true
  simp only [ite_eq_right hZfFalse, OracleComp.interpret_map, Id.run_map]
  have hqZmem : { caiQueryZ inp trialSt.found with prefixBits := [] } ∈
      encCaiOracleQuery ⁻¹' caiOracle V_raw := by
    dsimp only [hasZ, Id.run] at hhasZ
    rw [interpret_queryBit_encCaiOracleQuery, decide_eq_true_eq] at hhasZ
    rw [Set.mem_preimage, caiOracle, encCaiOracleQuery.injective.mem_set_image]
    simpa only [caiQueryZ] using hhasZ
  have hextr := interpret_extractBitsProgram hqZmem
  have hzLen : zList.length = inp.lenZ := by
    simpa only [zList, caiQueryZ, ↓reduceIte] using hextr.1
  have hzMem := hextr.2
  simp only [Set.mem_preimage, caiOracle, encCaiOracleQuery.injective.mem_set_image,
    Set.mem_ofPred_eq, caiQueryHolds, caiQueryZ, ↓reduceIte] at hzMem
  obtain ⟨zFull, hzFullLen, ⟨tail, ht⟩, hzFullAll⟩ := hzMem
  have hnil : tail = [] := by
    have hl := congrArg List.length ht
    have hzLen' : zList.length = inp.lenZ := hzLen
    simp only [zList, caiOracle, caiQueryHolds, caiQueryZ] at hzLen'
    rw [List.length_append, hzLen', hzFullLen] at hl
    exact List.eq_nil_of_length_eq_zero (by omega)
  rw [hnil, List.append_nil] at ht
  refine ⟨rfl, hzLen, fun y hy => ?_⟩
  have hzEq : zFull = zList := ht.symm
  simpa only [hzEq] using hzFullAll y hy

open Classical in
/-- If a surviving witness `y₀` is uniquely isolated in `Y` by trial `i` of round coin block `w`,
then `List.ofFn y₀` is collected into the round's trial list `buildTrialListProgram`. -/
private theorem mem_trialFound_of_isolated {enc : α ↪ List Bool}
    {V_raw : List Bool × List Bool → Bool} {a : α} {m k stride d : ℕ}
    {sideZ : List (List Bool)} {trialInp : CaiTrialInput}
    (hinst : trialInp.instWord = enc a) (hlenY : trialInp.lenY = m)
    (hdim : trialInp.hashDim = d + 1) (hstride : trialInp.seedStride = stride)
    (htrials : trialInp.numTrials = k) (hside : trialInp.sideList = sideZ)
    (w : BitString (k * stride)) (hcoins : trialInp.roundCoins = List.ofFn w)
    (i : Fin k) {y₀ : BitString m}
    (hy₀Mem : y₀ ∈ survivingY V_raw a enc m sideZ)
    (hiso : (survivingY V_raw a enc m sideZ).filter (fun y =>
      hashZero (d + 1) m ((List.ofFn (BitString.block w i)).take ((d + 1) * m + (d + 1)))
        (List.ofFn y) = true) = {y₀}) :
    List.ofFn y₀ ∈ (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (buildTrialListProgram trialInp)).found := by
  have hslice : (BitString.listBlock trialInp.seedStride trialInp.roundCoins i.val).take
      (trialInp.hashDim * trialInp.lenY + trialInp.hashDim) =
      (List.ofFn (BitString.block w i)).take ((d + 1) * m + (d + 1)) := by
    rw [hstride, hcoins, hdim, hlenY, BitString.listBlock_ofFn]
  refine mem_found_buildTrialListProgram trialInp i.val (htrials ▸ i.isLt)
    (List.ofFn y₀) (by rw [List.length_ofFn, hlenY]) ?_ ?_ ?_
  · rw [hslice, hdim, hlenY]
    have hy₀In : y₀ ∈ (survivingY V_raw a enc m sideZ).filter fun y =>
        hashZero (d + 1) m ((List.ofFn (BitString.block w i)).take ((d + 1) * m + (d + 1)))
          (List.ofFn y) = true := by
      rw [hiso]
      exact mem_singleton_self y₀
    exact (mem_filter.mp hy₀In).2
  · intro z hz
    rw [hside] at hz
    rw [hinst]
    have hYall := (mem_filter.mp hy₀Mem).2
    simp only [List.all_eq_true] at hYall
    exact hYall z hz
  · intro y hyLen hyHash hyAll
    let yVec : BitString m := BitString.ofList m y
    have hyVec : List.ofFn yVec = y := BitString.ofFn_ofList (hlenY ▸ hyLen)
    have hyY : yVec ∈ survivingY V_raw a enc m sideZ := by
      simp only [survivingY, mem_filter, mem_univ, true_and, List.all_eq_true, hyVec]
      intro z hz
      exact hinst ▸ hyAll z (hside ▸ hz)
    have hyFilter : yVec ∈ (survivingY V_raw a enc m sideZ).filter fun y' =>
        hashZero (d + 1) m ((List.ofFn (BitString.block w i)).take ((d + 1) * m + (d + 1)))
          (List.ofFn y') = true := by
      refine mem_filter.mpr ⟨hyY, ?_⟩
      rw [hyVec, ← hslice, ← hdim, ← hlenY]
      exact hyHash
    rw [hiso, mem_singleton] at hyFilter
    rw [← hyVec, hyFilter]

open Classical in
/-- If round `t` satisfies `goodAt` on coin prefix `u` and round `t + 1` fails `goodAt` on
`u ++ (w ++ v)`, then `2 ^ t * #Y ≤ 2 ^ m` and some heavy counterexample `z` makes `blockBadForZ`
hold on `w`. -/
theorem round_step_fail_implies {enc : α ↪ List Bool} {p q : Polynomial ℕ}
    {V_raw : List Bool × List Bool → Bool} (a : α) {t m mZ k stride d : ℕ}
    (hm : m = p.eval (enc a).length) (hmZ : mZ = q.eval (enc a).length)
    (hk : k = 16 * (m + mZ + 4)) (hstride : stride = (m + 1) * m + (m + 1)) (hd : d = m - t)
    (u : BitString (t * (k * stride))) (w : BitString (k * stride))
    (v : BitString (d * (k * stride)))
    (Y : Finset (BitString m))
    (hY : Y = survivingY V_raw a enc m (caiStateAt enc p q V_raw a t (List.ofFn u)).sideZ)
    (hgood : goodAt enc p q V_raw a t (List.ofFn u))
    (hfail : ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn u ++ (List.ofFn w ++ List.ofFn v))) :
    2 ^ t * Y.card ≤ 2 ^ m ∧
      ∃ z : BitString mZ,
        2 ^ m < 2 ^ (t + 1) *
          (Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true).card ∧
        blockBadForZ enc V_raw a m mZ k stride d Y z w := by
  subst hY
  set coins := List.ofFn u ++ (List.ofFn w ++ List.ofFn v)
  have hlenU : t * (16 * (p.eval (enc a).length + q.eval (enc a).length + 4) *
      ((p.eval (enc a).length + 1) * p.eval (enc a).length + (p.eval (enc a).length + 1))) =
      (List.ofFn u).length := by
    simp only [List.length_ofFn, ← hm, ← hmZ, ← hk, ← hstride]
  have hstU : caiStateAt enc p q V_raw a t coins = caiStateAt enc p q V_raw a t (List.ofFn u) :=
    caiStateAt_append_left enc p q V_raw a t (List.ofFn u) (List.ofFn w ++ List.ofFn v) hlenU.le
  set st := caiStateAt enc p q V_raw a t (List.ofFn u)
  set inp := caiRoundInputOf enc p q (a, coins)
  have hidxU : st.roundIdx = t := caiStateAt_roundIdx enc p q V_raw a t (List.ofFn u)
  have hstepEq : caiStateAt enc p q V_raw a (t + 1) coins =
      OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (caiRoundStepProgram inp st) := by
    rw [caiStateAt_succ, hstU]
  have hnotIsSome : st.result.isSome = false := by
    by_contra hne
    have htr : st.result.isSome = true := Bool.eq_true_of_not_eq_false hne
    refine hfail (Or.inl ?_)
    rw [hstepEq, caiRoundStepProgram, ite_eq_left htr, OracleComp.interpret_pure]
    exact htr
  have hYbound : 2 ^ t * (survivingY V_raw a enc m st.sideZ).card ≤ 2 ^ m :=
    hm ▸ hgood.resolve_left (fun h => Bool.noConfusion (hnotIsSome.symm.trans h))
  have hnotResNext : (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (caiRoundStepProgram inp st)).result.isSome = false :=
    Bool.eq_false_iff.mpr fun htr => hfail (Or.inl (hstepEq ▸ htr))
  obtain ⟨hsideNext, hzLen, hzKillsT⟩ := caiRoundStep_not_halted_spec inp st hnotIsSome hnotResNext
  set trialSt := OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
    (buildTrialListProgram (caiRoundTrialInput inp st))
  set zList : List Bool := OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
    (extractBitsProgram (caiQueryZ inp trialSt.found))
  let zVec : BitString mZ := BitString.ofList mZ zList
  have hzVec : List.ofFn zVec = zList := BitString.ofFn_ofList (hzLen.trans hmZ.symm)
  refine ⟨hYbound, zVec, ?_, ?_⟩
  · have hsurv : survivingY V_raw a enc m (st.sideZ ++ [zList]) =
        (survivingY V_raw a enc m st.sideZ).filter fun y =>
          V_raw (enc a, List.ofFn y ++ List.ofFn zVec) = true := by
      ext y
      simp only [survivingY, mem_filter, mem_univ, true_and, List.all_append, List.all_cons,
        List.all_nil, Bool.and_true, Bool.and_eq_true, hzVec]
    have hnotLe : ¬ 2 ^ (t + 1) * (survivingY V_raw a enc m (st.sideZ ++ [zList])).card ≤ 2 ^ m :=
      fun hle => hfail (Or.inr (hstepEq ▸ hsideNext ▸ hm ▸ hle))
    rw [hsurv] at hnotLe
    exact Nat.lt_of_not_le hnotLe
  · intro i ⟨y₀, hy₀G, hiso⟩
    have hcoins_block : (caiRoundTrialInput inp st).roundCoins = List.ofFn w := by
      dsimp only [caiRoundTrialInput, inp, caiRoundInputOf, BitString.listBlock, coins]
      rw [hidxU, ← hm, ← hmZ, ← hk, ← hstride,
        List.drop_left' List.length_ofFn, List.take_left' List.length_ofFn]
    have hfound := mem_trialFound_of_isolated (a := a) (enc := enc) (V_raw := V_raw)
      rfl hm.symm
      (by simp only [caiRoundTrialInput, inp, caiRoundInputOf, hidxU, ← hm, hd])
      (by simp only [caiRoundTrialInput, inp, caiRoundInputOf, ← hm, ← hstride])
      (by simp only [caiRoundTrialInput, inp, caiRoundInputOf, ← hm, ← hmZ, ← hk])
      rfl w hcoins_block i (mem_filter.mp hy₀G).1 hiso
    have hkill := hzKillsT (List.ofFn y₀) hfound
    dsimp only [inp, caiRoundInputOf] at hkill
    rw [← hzVec, (mem_filter.mp hy₀G).2] at hkill
    exact Bool.noConfusion hkill

open Classical in
/-- For fixed surviving set `Y` of size `≤ 2 ^ (m - t)` and heavy counterexample `z`, at most
`(15 / 16) ^ k` of round coin blocks fail to isolate some `y₀ ∈ Y` agreeing with `z` across all `k`
independent trials. -/
theorem card_filter_blockBadForZ_le {enc : α ↪ List Bool}
    {V_raw : List Bool × List Bool → Bool} (a : α) {t m mZ k stride d : ℕ}
    (htd : t + d = m) (hstride : stride = (m + 1) * m + (m + 1))
    {Y : Finset (BitString m)} (hYcard : 2 ^ t * Y.card ≤ 2 ^ m)
    {z : BitString mZ}
    (hz' : 2 ^ m < 2 ^ (t + 1) *
      (Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true).card) :
    16 ^ k * #{w : BitString (k * stride) | blockBadForZ enc V_raw a m mZ k stride d Y z w} ≤
      15 ^ k * 2 ^ (k * stride) := by
  let badTrial (s : BitString stride) : Prop :=
    ¬ ∃ y₀ ∈ Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true,
      Y.filter (fun y => hashZero (d + 1) m
        ((List.ofFn s).take ((d + 1) * m + (d + 1))) (List.ofFn y) = true) = {y₀}
  have hlenTake : (d + 1) * m + (d + 1) ≤ stride := by
    have hd1 : d + 1 ≤ m + 1 := by omega
    rw [hstride]
    nlinarith
  have hiso :
      16 * #{s : BitString ((d + 1) * m + (d + 1)) |
          ¬ ∃ y₀ ∈ Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true,
            Y.filter (fun y => hashZero (d + 1) m (List.ofFn s) (List.ofFn y) = true) =
              {y₀}} ≤ 15 * 2 ^ ((d + 1) * m + (d + 1)) := by
    convert card_filter_seed_not_isolates_le htd (Finset.filter_subset _ _) hYcard hz'
  have htake := BitString.card_filter_take hlenTake (fun s =>
    ¬ ∃ y₀ ∈ Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true,
      Y.filter (fun y => hashZero (d + 1) m s (List.ofFn y) = true) = {y₀})
  have hbadS : 16 * #{s : BitString stride | badTrial s} ≤ 15 * 2 ^ stride := by
    have htake' : #{s : BitString stride | badTrial s} =
        2 ^ (stride - ((d + 1) * m + (d + 1))) *
          #{s : BitString ((d + 1) * m + (d + 1)) |
            ¬ ∃ y₀ ∈ Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true,
              Y.filter (fun y => hashZero (d + 1) m (List.ofFn s) (List.ofFn y) = true) =
                {y₀}} := by
      convert htake
    calc 16 * #{s : BitString stride | badTrial s}
        = 2 ^ (stride - ((d + 1) * m + (d + 1))) *
            (16 * #{s : BitString ((d + 1) * m + (d + 1)) |
              ¬ ∃ y₀ ∈ Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true,
                Y.filter (fun y => hashZero (d + 1) m (List.ofFn s) (List.ofFn y) = true) =
                  {y₀}}) := by
                    rw [htake']
                    ring
      _ ≤ 2 ^ (stride - ((d + 1) * m + (d + 1))) * (15 * 2 ^ ((d + 1) * m + (d + 1))) :=
          Nat.mul_le_mul_left _ hiso
      _ = 15 * (2 ^ (stride - ((d + 1) * m + (d + 1))) * 2 ^ ((d + 1) * m + (d + 1))) := by ring
      _ = 15 * 2 ^ stride := by rw [← pow_add, Nat.sub_add_cancel hlenTake]
  have hblock : #{w : BitString (k * stride) | blockBadForZ enc V_raw a m mZ k stride d Y z w} =
      #{s : BitString stride | badTrial s} ^ k := by
    rw [← BitString.card_filter_forall_block k stride badTrial]
    exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
  rw [hblock, ← mul_pow]
  exact (Nat.pow_le_pow_left hbadS k).trans_eq (by rw [mul_pow, ← pow_mul, mul_comm stride k])

end Cslib.Complexity
