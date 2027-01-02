/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform

/-!
# Domain-Equivalence Transport and Pointwise Helpers for `BitFixingOracle`

This module provides generic infrastructure for transporting `BitFixingOracle` distributions and
`ProbOracleComp` oracle programs across a domain equivalence `e : D₁ ≃ D₂`, together with
pointwise mass and empty-oracle lemmas for `BitFixingOracle.toPMF`.

## Main definitions

* `Cslib.Crypto.AIROM.extendBitFixingOracle`: extend a `P`-bit-fixing oracle by fixing `J` to `z`.
* `Cslib.Crypto.AIROM.mapBitFixingOracle`: transport a `P`-bit-fixing oracle across `e : D₁ ≃ D₂`.
* `Cslib.Crypto.AIROM.reindexProg`: reindex external oracle queries of a `ProbOracleComp` along
  `e : D₁ ≃ D₂`.

## Main results

* `Cslib.Crypto.AIROM.toPMF_apply_eq`: pointwise real mass of `O.toPMF H` (no `[DecidableEq R]`).
* `Cslib.Crypto.AIROM.toPMF_emptyOracle`: any `BitFixingOracle` with `O.fixed = ∅` equals
  `uniformOracle`.
* `Cslib.Crypto.AIROM.toPMF_map_comp_equiv`: pulling back `(mapBitFixingOracle e O).toPMF` along
  `(· ∘ e)` recovers `O.toPMF`.
* `Cslib.Crypto.AIROM.cylinderAcc_eq_scaled_bfrom`: exact identity expressing
  `cylinderAcc O.toPMF J z prog` as `(1 / |R| ^ |J|) * Pr[evalAgainstOracle O'.toPMF prog]`.
* `Cslib.Crypto.AIROM.bitFixingOracle_toPMF_double_resample`: two-coordinate resampling identity
  for `BitFixingOracle.toPMF` under range equivalences.
* `Cslib.Crypto.AIROM.bfrom_reindex_avg_eq`: slice-average decomposition of a `BF-ROM` success
  probability along a slice equivalence `e : D ≃ Salt × K × X`.
* `Cslib.Crypto.AIROM.isQueryBounded_reindexProg`, `Cslib.Crypto.AIROM.run_reindexProg`,
  `Cslib.Crypto.AIROM.evalAgainstOracle_reindex`: query-bound, execution, and `BF-ROM` evaluation
  transport for `reindexProg`.
* `Cslib.Crypto.AIROM.evalAgainstOracle_sample_bind`,
  `Cslib.Crypto.AIROM.evalAgainstOracle_sample_pair`: commute `evalAgainstOracle` past uniform
  samples.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-- Transport a `P`-bit-fixing oracle specification across a domain equivalence `e : D₁ ≃ D₂`. -/
@[expose] public def mapBitFixingOracle {D₁ D₂ R : Type} {P : ℕ} (e : D₁ ≃ D₂)
    (O : BitFixingOracle D₁ R P) : BitFixingOracle D₂ R P where
  fixed := O.fixed.map e.toEmbedding
  card_le := by simpa using O.card_le
  vals := O.vals ∘ e.symm

/-- Explicit pointwise probability mass of a `BitFixingOracle` distribution, derived from the
public `BitFixingOracle.mem_support_toPMF_iff` and `toPMF_cylinder_toReal` interface. -/
public theorem toPMF_apply_eq {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {P : ℕ} (O : BitFixingOracle D R P) (H : D → R) :
    open scoped Classical in
    (O.toPMF H).toReal =
      if ∀ x ∈ O.fixed, H x = O.vals x then
        1 / (Fintype.card R : ℝ) ^ (Fintype.card D - O.fixed.card)
      else 0 := by
  classical
  by_cases hH : ∀ x ∈ O.fixed, H x = O.vals x
  · rw [ite_eq_left hH]
    let J : Finset D := Finset.univ \ O.fixed
    have hdisj : Disjoint J O.fixed := disjoint_sdiff_self_left
    have hset : {H' : D → R | ∀ x ∈ J, H' x = H x} ∩ O.toPMF.support = {H} := by
      ext H'
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, O.mem_support_toPMF_iff,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨hJ, hF⟩ => funext fun x => ?_, fun h => by
        subst h
        exact ⟨fun _ _ => rfl, hH⟩⟩
      by_cases hx : x ∈ O.fixed
      · exact (hF x hx).trans (hH x hx).symm
      · exact hJ x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
    have hcyl := O.toPMF_cylinder_toReal hdisj H
    have hprob : Pr[O.toPMF, {H' | ∀ x ∈ J, H' x = H x}] = (O.toPMF H).toReal := by
      rw [Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_eq_single H]
      · simp [J]
      · intro H' _ hne
        by_cases hmem : H' ∈ {H' : D → R | ∀ x ∈ J, H' x = H x}
        · have hnot : H' ∉ O.toPMF.support := fun hs =>
            hne (Set.mem_singleton_iff.mp (hset ▸ ⟨hmem, hs⟩))
          rw [ite_eq_left hmem, (O.toPMF.apply_eq_zero_iff H').mpr hnot, ENNReal.toReal_zero]
        · exact ite_eq_right hmem
      · intro h
        exact absurd (Finset.mem_univ H) h
    have hcard : J.card = Fintype.card D - O.fixed.card := by simp [J, Finset.card_sdiff]
    rw [← hprob, hcyl, hcard]
  · rw [ite_eq_right hH]
    have hnot : H ∉ O.toPMF.support := fun hs => hH ((O.mem_support_toPMF_iff H).mp hs)
    rw [(O.toPMF.apply_eq_zero_iff H).mpr hnot, ENNReal.toReal_zero]

/-- Any `BitFixingOracle` with no fixed coordinates coincides with `uniformOracle`. -/
public theorem toPMF_emptyOracle {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {P : ℕ} (O : BitFixingOracle D R P) (h : O.fixed = ∅) :
    O.toPMF = uniformOracle D R := by
  ext H
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [toPMF_apply_eq, h]
  simp [uniformOracle]

/-- Pulling back the transported bit-fixing oracle distribution along `(· ∘ e)` recovers
`O.toPMF`. -/
public theorem toPMF_map_comp_equiv {D₁ D₂ R : Type}
    [Fintype D₁] [DecidableEq D₁] [Fintype D₂] [DecidableEq D₂] [Fintype R] [Nonempty R]
    {P : ℕ} (e : D₁ ≃ D₂) (O : BitFixingOracle D₁ R P) :
    (mapBitFixingOracle e O).toPMF.map (fun H' => H' ∘ e) = O.toPMF := by
  classical
  ext H
  refine ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) |>.mp ?_
  let pe : (D₂ → R) ≃ (D₁ → R) := Equiv.arrowCongr e.symm (Equiv.refl R)
  rw [show (mapBitFixingOracle e O).toPMF.map (fun H' => H' ∘ e) =
      (mapBitFixingOracle e O).toPMF.map pe from rfl, PMF.map_apply, tsum_eq_single (pe.symm H)]
  · rw [ite_eq_left (pe.apply_symm_apply H).symm, toPMF_apply_eq, toPMF_apply_eq]
    have hiff : (∀ x ∈ (mapBitFixingOracle e O).fixed, pe.symm H x =
        (mapBitFixingOracle e O).vals x) ↔ ∀ x ∈ O.fixed, H x = O.vals x := by
      simp only [mapBitFixingOracle, Finset.mem_map, Equiv.toEmbedding_apply,
        Function.comp_apply, pe, Equiv.arrowCongr_symm, Equiv.symm_symm, Equiv.refl_symm,
        Equiv.arrowCongr_apply, Equiv.refl_apply]
      exact ⟨fun h x hx => by simpa using h (e x) ⟨x, hx, rfl⟩,
        fun h _ ⟨x, hx, heq⟩ => by simpa [← heq] using h x hx⟩
    have hcard : Fintype.card D₂ - (mapBitFixingOracle e O).fixed.card =
        Fintype.card D₁ - O.fixed.card := by
      simp [mapBitFixingOracle, Fintype.card_congr e]
    simp only [hiff, hcard]
  · intro H' hne
    exact ite_eq_right fun h => hne (pe.injective (h.symm.trans (pe.apply_symm_apply H).symm))

/-- Extend a `P`-bit-fixing oracle `O` by additionally fixing the coordinates in `J` to `z`. -/
@[expose] public def extendBitFixingOracle {D R : Type} [DecidableEq D] {P : ℕ}
    (O : BitFixingOracle D R P) (J : Finset D) (z : D → R) :
    BitFixingOracle D R (P + J.card) where
  fixed := O.fixed ∪ J
  card_le := (Finset.card_union_le O.fixed J).trans (Nat.add_le_add_right O.card_le J.card)
  vals x := if x ∈ O.fixed then O.vals x else z x

/-- On any cylinder `J` disjoint from `O.fixed`, `cylinderAcc O.toPMF J z prog` equals
`(1 / |R| ^ |J|) * Pr[evalAgainstOracle (extendBitFixingOracle O J z).toPMF prog]`. -/
public theorem cylinderAcc_eq_scaled_bfrom {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R] {P : ℕ}
    (O : BitFixingOracle D R P) {J : Finset D} (hJI : Disjoint J O.fixed) (z : D → R)
    (prog : ProbOracleComp (fun _ : D => R) Bool) :
    cylinderAcc O.toPMF J z prog =
      ((1 : ℝ) / (Fintype.card R : ℝ) ^ J.card) *
        Pr[evalAgainstOracle (extendBitFixingOracle O J z).toPMF prog] := by
  classical
  have hcardU : (O.fixed ∪ J).card = O.fixed.card + J.card :=
    Finset.card_union_of_disjoint hJI.symm
  have hleD : O.fixed.card + J.card ≤ Fintype.card D :=
    hcardU ▸ Finset.card_le_univ (O.fixed ∪ J)
  have hpow : ((1 : ℝ) / (Fintype.card R : ℝ) ^ J.card) *
      ((1 : ℝ) / (Fintype.card R : ℝ) ^ (Fintype.card D - (O.fixed ∪ J).card)) =
      (1 : ℝ) / (Fintype.card R : ℝ) ^ (Fintype.card D - O.fixed.card) := by
    rw [hcardU, one_div_mul_one_div, ← pow_add]
    congr 2
    omega
  rw [cylinderAcc, evalAgainstOracle, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [toPMF_apply_eq O H, toPMF_apply_eq (extendBitFixingOracle O J z) H]
  by_cases hJ : ∀ x ∈ J, H x = z x
  · by_cases hF : ∀ x ∈ O.fixed, H x = O.vals x
    · have hU : ∀ x ∈ (extendBitFixingOracle O J z).fixed,
          H x = (extendBitFixingOracle O J z).vals x := fun x hx => by
        rcases Finset.mem_union.mp hx with hxF | hxJ
        · simp only [extendBitFixingOracle, hxF, ↓reduceIte, hF x hxF]
        · have hxNotF : x ∉ O.fixed := Finset.disjoint_left.mp hJI hxJ
          simp only [extendBitFixingOracle, hxNotF, ↓reduceIte, hJ x hxJ]
      rw [ite_eq_left hJ, ite_eq_left hF, ite_eq_left hU]
      dsimp only [extendBitFixingOracle]
      rw [← mul_assoc, hpow]
    · have hnotU : ¬ ∀ x ∈ (extendBitFixingOracle O J z).fixed,
          H x = (extendBitFixingOracle O J z).vals x := fun h => hF fun x hx => by
        simpa only [extendBitFixingOracle, hx, ↓reduceIte] using h x (Finset.mem_union_left J hx)
      rw [ite_eq_left hJ, ite_eq_right hF, ite_eq_right hnotU, zero_mul, mul_zero]
  · have hnotU : ¬ ∀ x ∈ (extendBitFixingOracle O J z).fixed,
        H x = (extendBitFixingOracle O J z).vals x := fun h => hJ fun x hx => by
      have hxNotF : x ∉ O.fixed := Finset.disjoint_left.mp hJI hx
      simpa only [extendBitFixingOracle, hxNotF, ↓reduceIte] using
        h x (Finset.mem_union_right O.fixed hx)
    rw [ite_eq_right hJ, ite_eq_right hnotU, zero_mul, mul_zero]

/-- Two-coordinate resampling identity for `BitFixingOracle.toPMF`: updating two unfixed
coordinates `q0, q1` via independent uniform samples mapped through range equivalences `e0, e1`
preserves `O'.toPMF`. -/
public theorem bitFixingOracle_toPMF_double_resample {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] {P' : ℕ}
    (O' : BitFixingOracle D R P') {q0 q1 : D} (hq0 : q0 ∉ O'.fixed) (hq1 : q1 ∉ O'.fixed)
    (e0 e1 : R ≃ R) :
    O'.toPMF = PMF.bind O'.toPMF fun H =>
      (PMF.uniformOfFintype R).bind fun y0 =>
        (PMF.uniformOfFintype R).map fun y1 =>
          Function.update (Function.update H q1 (e1 y1)) q0 (e0 y0) := by
  classical
  conv_lhs => rw [← O'.toPMF_bind_update_uniform hq0, ← O'.toPMF_bind_update_uniform hq1]
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind O'.toPMF) (funext fun H => ?_)
  rw [PMF.bind_map]
  conv_lhs =>
    arg 1
    rw [← Probability.PMF.uniformOfFintype_map_equiv e1]
  rw [PMF.bind_map]
  conv_lhs =>
    arg 2
    ext y1
    rw [Function.comp_apply, Function.comp_apply,
      ← Probability.PMF.uniformOfFintype_map_equiv e0, PMF.map_comp]
  exact PMF.bind_comm _ _ fun y1 y0 =>
    PMF.pure (Function.update (Function.update H q1 (e1 y1)) q0 (e0 y0))

/-- Reindex external oracle queries of a `ProbOracleComp` along a domain equivalence `e`. -/
@[expose] public def reindexProg {D₁ D₂ R α : Type} (e : D₁ ≃ D₂)
    (p : ProbOracleComp (fun _ : D₁ => R) α) : ProbOracleComp (fun _ : D₂ => R) α :=
  ProbOracleComp.simulate (fun q => ProbOracleComp.query (e q)) p

/-- Reindexing external oracle queries along a domain equivalence preserves query bounds. -/
public theorem isQueryBounded_reindexProg {D₁ D₂ R α : Type} (e : D₁ ≃ D₂)
    {p : ProbOracleComp (fun _ : D₁ => R) α} {n : ℕ} (hp : p.IsQueryBounded n) :
    (reindexProg e p).IsQueryBounded n :=
  hp.simulate fun q => IsQueryBounded.query (e q)

/-- Running a reindexed program against an oracle `O` agrees with running the original against
`O ∘ e`. -/
public theorem run_reindexProg {D₁ D₂ R α : Type} (e : D₁ ≃ D₂)
    (O : D₂ → ProbComp R) (p : ProbOracleComp (fun _ : D₁ => R) α) :
    (reindexProg e p).run O = p.run (fun q => O (e q)) := by
  simp [reindexProg]

/-- Average decomposition of a `BF-ROM` success probability along a slice equivalence
`e : D ≃ Salt × K × X`: if every reindexed run averages `g a k` over salts `a` and keys `k`, then
so does the success probability against `O.toPMF`, weighted by the transported oracle. -/
public theorem bfrom_reindex_avg_eq {D Salt K X R : Type} [Fintype D] [DecidableEq D]
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
    [Fintype R] [Nonempty R] {P : ℕ} (e : D ≃ Salt × K × X) (O : BitFixingOracle D R P)
    (p : ProbOracleComp (fun _ : D => R) Bool) (g : Salt → K → (Salt × K × X → R) → ℝ)
    (hrun : ∀ H', Pr[(reindexProg e p).run fun x => pure (H' x)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a, (Fintype.card K : ℝ)⁻¹ * ∑ k, g a k H') :
    (Game.succProbability (evalAgainstOracle O.toPMF p) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a, (Fintype.card K : ℝ)⁻¹ * ∑ k,
        ∑ H', ((mapBitFixingOracle e O).toPMF H').toReal * g a k H' := by
  have hrun' (H' : Salt × K × X → R) :
      (ProbComp.eval (p.run fun q => pure (H' (e q))) true).toReal =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a, (Fintype.card K : ℝ)⁻¹ * ∑ k, g a k H' := by
    rw [← hrun H', run_reindexProg]
  rw [Game.coe_succProbability, evalAgainstOracle, ← toPMF_map_comp_equiv e O, PMF.bind_map,
    Probability.PMF.bind_apply_toReal]
  simp_rw [Function.comp_apply, hrun', Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

private theorem reindexProg_symm_cancel {D D' R α : Type} (e : D' ≃ D)
    (p : ProbOracleComp (fun _ : D' => R) α) :
    reindexProg e.symm (reindexProg e p) = p := by
  simp only [reindexProg, ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_query,
    Equiv.symm_apply_apply, ProbOracleComp.simulate_query_self]

/-- Translate an `AI-ROM` adversary from domain `D` to domain `D'` along an equivalence
`e : D' ≃ D`. -/
@[expose] public noncomputable def reindexAdversary {D D' R γ α : Type} {S : ℕ} (e : D' ≃ D)
    (A : AIROMAdversary D R S γ α) : AIROMAdversary D' R S γ α where
  preprocess H' := A.preprocess (fun q => H' (e.symm q))
  online σ c := reindexProg e.symm (A.online σ c)

/-- `reindexAdversary` preserves `AIROMAdversary.IsQueryBounded`. -/
public theorem isQueryBounded_reindexAdversary {D D' R γ α : Type} {S T : ℕ} (e : D' ≃ D)
    {A : AIROMAdversary D R S γ α} (hA : A.IsQueryBounded T) :
    (reindexAdversary e A).IsQueryBounded T :=
  AIROMAdversary.isQueryBounded_of_forall fun σ c =>
    isQueryBounded_reindexProg e.symm (hA.online_bounded σ c)

/-- Reindexing an `AI-ROM` adversary along `e.symm` and then `e` recovers the original adversary. -/
public theorem reindexAdversary_symm_cancel {D D' R γ α : Type} {S : ℕ} (e : D' ≃ D)
    (A : AIROMAdversary D' R S γ α) :
    reindexAdversary e (reindexAdversary e.symm A) = A := by
  cases A with
  | mk pre onl =>
    simp only [reindexAdversary, Equiv.symm_symm]
    congr 1
    · funext H
      simp [e.symm_apply_apply]
    · funext σ c
      exact reindexProg_symm_cancel e (onl σ c)

/-- Reindexing a `BitFixingOracle` preserves `bfromGame` when the experiment evaluation commutes
with `e.symm`. -/
public theorem bfromGame_reindex_eq {D D' R γ α γ' α' : Type} {P : ℕ}
    [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D'] [Fintype R] [Nonempty R]
    (e : D' ≃ D) (O : BitFixingOracle D R P)
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (exp' : (γ' → ProbOracleComp (fun _ : D' => R) α') → ProbOracleComp (fun _ : D' => R) Bool)
    (B : γ → ProbOracleComp (fun _ : D => R) α)
    (B' : γ' → ProbOracleComp (fun _ : D' => R) α')
    (heq : ∀ H' : D' → R,
      ProbComp.eval ((exp' B').run fun q => pure (H' q)) =
        ProbComp.eval ((exp B).run fun q => pure (H' (e.symm q)))) :
    bfromGame O exp B = bfromGame (mapBitFixingOracle e.symm O) exp' B' := by
  rw [bfromGame, bfromGame, evalAgainstOracle, evalAgainstOracle,
    ← toPMF_map_comp_equiv e.symm O, PMF.bind_map]
  exact congrArg ((mapBitFixingOracle e.symm O).toPMF.bind ·) (funext fun H' => (heq H').symm)

/-- Reindexing an `AIROMAdversary` preserves `airomGame` when the experiment evaluation commutes
with `e.symm`. -/
public theorem airomGame_reindex_eq {D D' R γ α : Type} {S : ℕ}
    [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D'] [Fintype R] [Nonempty R]
    (e : D' ≃ D)
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (exp' : (γ → ProbOracleComp (fun _ : D' => R) α) → ProbOracleComp (fun _ : D' => R) Bool)
    (A : AIROMAdversary D R S γ α)
    (heq : ∀ (σ : BitString S) (H' : D' → R),
      ProbComp.eval ((exp' (fun c => reindexProg e.symm (A.online σ c))).run fun q => pure (H' q)) =
        ProbComp.eval ((exp (A.online σ)).run fun q => pure (H' (e.symm q)))) :
    airomGame exp A = airomGame exp' (reindexAdversary e A) := by
  let O0 : BitFixingOracle D R 0 := ⟨∅, by simp, fun _ => Classical.choice ‹Nonempty R›⟩
  have hmap : (uniformOracle D' R).map (fun H' => H' ∘ e.symm) = uniformOracle D R := by
    rw [← toPMF_emptyOracle O0 (by simp [O0]),
      ← toPMF_emptyOracle (mapBitFixingOracle e.symm O0) (by simp [mapBitFixingOracle, O0])]
    exact toPMF_map_comp_equiv e.symm O0
  simp only [airomGame, reindexAdversary]
  rw [← hmap, PMF.bind_map]
  exact congrArg (PMF.bind (uniformOracle D' R)) (funext fun H' => (heq _ H').symm)

/-- Sum over salts of the number of distinct projected keys appearing in fixed coordinates of a
`P`-bit-fixing oracle is at most `P`. -/
public theorem card_fiber_biUnion_le {Salt K X R : Type} {P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [DecidableEq K]
    (O : BitFixingOracle (Salt × X) R P) (proj : X → Option K) :
    ∑ a : Salt, ((O.fixed.filter fun q => q.1 = a).biUnion fun q =>
      match proj q.2 with
      | some k => {k}
      | none => ∅).card ≤ P := by
  have hopt (x : X) : (match proj x with | some k => ({k} : Finset K) | none => ∅).card ≤ 1 := by
    cases proj x <;> simp
  have hfib (a : Salt) :
      ((O.fixed.filter fun q => q.1 = a).biUnion fun q =>
        match proj q.2 with
        | some k => ({k} : Finset K)
        | none => ∅).card ≤ (O.fixed.filter fun q => q.1 = a).card :=
    Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun q _ => hopt q.2).trans_eq (by simp)
  exact (Finset.sum_le_sum fun a _ => hfib a).trans <|
    (Finset.card_eq_sum_card_fiberwise
      (f := fun q => q.1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm.le.trans
      O.card_le

/-- Evaluating a program against `O.toPMF` equals evaluating the reindexed program against the
transported bit-fixing oracle. -/
public theorem evalAgainstOracle_reindex {D₁ D₂ R : Type}
    [Fintype D₁] [DecidableEq D₁] [Fintype D₂] [DecidableEq D₂] [Fintype R] [Nonempty R]
    {P : ℕ} (e : D₁ ≃ D₂) (O : BitFixingOracle D₁ R P)
    (p : ProbOracleComp (fun _ : D₁ => R) Bool) :
    evalAgainstOracle O.toPMF p =
      evalAgainstOracle (mapBitFixingOracle e O).toPMF (reindexProg e p) := by
  rw [evalAgainstOracle, ← toPMF_map_comp_equiv e O, PMF.bind_map]
  exact congrArg ((mapBitFixingOracle e O).toPMF.bind ·)
    (funext fun H' => congrArg ProbComp.eval (run_reindexProg e (fun x => pure (H' x)) p).symm)

/-- Evaluating a `ProbOracleComp.sample` followed by `f` against an oracle distribution `μ`
commutes with sampling from `PMF.uniformOfFintype`. -/
public theorem evalAgainstOracle_sample_bind {D R α : Type} [Fintype α] [Nonempty α]
    (μ : PMF (D → R)) (f : α → ProbOracleComp (fun _ : D => R) Bool) :
    evalAgainstOracle μ (ProbOracleComp.sample ($ᵗ α) >>= f) =
      (PMF.uniformOfFintype α).bind fun a => evalAgainstOracle μ (f a) := by
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  exact PMF.bind_comm ..

/-- Evaluating two independent `ProbOracleComp.sample` calls followed by `f` against `μ` collapses
to a single uniform draw from `α × β`. -/
public theorem evalAgainstOracle_sample_pair {D R α β : Type} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (μ : PMF (D → R))
    (f : α → β → ProbOracleComp (fun _ : D => R) Bool) :
    evalAgainstOracle μ
        (ProbOracleComp.sample ($ᵗ α) >>= fun a => ProbOracleComp.sample ($ᵗ β) >>= f a) =
      (PMF.uniformOfFintype (α × β)).bind fun (a, b) => evalAgainstOracle μ (f a b) := by
  simp only [evalAgainstOracle_sample_bind]
  exact Probability.PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl _)
    fun (a, b) => evalAgainstOracle μ (f a b)

end Cslib.Crypto.AIROM
