/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.BallsToSlots.KickTree
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.ConcHelpers
import CslibFrontier.DataStructure.Dictionary.KickTree.SmallUniversePerm
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.KWiseIndependent.Restriction
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Probability.UniformEmbedding
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Cubby 7-Block Naor–Reingold `UniformEmbedding` Probe Expectation Bound

Pure mathematical building block toward the STOC 2022 `k`-kick tree dynamic dictionary tracked in
#5186 (no `Memory.Prog` compilation and no `n_max ≤ U` assumption). This module establishes:

1. Heterogeneous `7`-block intra-cubby Naor–Reingold tuple-event approximation
   (`abs_dens_nrIntra_sub_uniform_embedding_le`) on `Fin (2 ^ (6 * ell))` within `1 / (2 ^ (6 *
   ell)) ^ 3` of `PMF.uniformOfFintype (T ↪ Fin (2 ^ (6 * ell)))` for `Fintype.card T ≤ 3` and
   `65 ≤ ell`, via `SmallUniversePerm.dist_permTupleKernel_nrBlock_le` and
   `UniformEmbedding.dist_permTupleKernel_composePermDist_le`.
2. Pure `23`-seed bottom-seed restriction `bot23Equiv`, `botCubbyHash`, and the composition bridge
   `cubbyKickHash_eq_composed` relating `QuotientCode.cubbyKickHash` on `KickSeedPrefix c U n_max
   32` to `nrComposedEquiv` and `BitPackedDoubleTabulation.evalSalted` whenever
   `SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
   FeistelQuotient.keyBits U`.
3. Single-cubby expected `BallsToSlots.KickTree.Params.snapshotProbeBound` bound
   `expect_cubbySnapshotProbeBound_bot_le`: `𝔼 θ, (standardParams (6 * ell) k').snapshotProbeBound
   (botCubbyHash ...) S x ≤ 164 * max (Nat.iterLog (k' + 1) (2 ^ (6 * ell))) 1` via
   `UniformEmbedding.uniform_embedding_two_sameBin_bounds`,
   `UniformEmbedding.uniform_embedding_sameBin_le`, and second-moment Chebyshev concentration.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.bot23Equiv`: canonical decomposition of
  `Fin 23 → Bot` into `(Seed 2, 7 NR blocks, Seed 24)`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.nrBlocksSalted`: salted `7`-block
  `NRBlockFuncs` evaluated at fixed cubby prefix `(f, cl)` across `Seeds 3..23`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.botCubbyHash`: abstract bottom-seed intra-cubby
  hash pairing `Seed 2` pre-whitening, `7` NR blocks, and `Seed 24` depth-cap hash.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.abs_dens_nrIntra_sub_uniform_embedding_le`:
  `7`-block NR tuple-event statistical-distance bound `≤ 1 / (2 ^ (6 * ell)) ^ 3`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.cubbyKickHash_eq_composed`: rewrites
  `cubbyKickHash` into `(nrComposedEquiv, evalSalted)` for sufficiently wide
  `FeistelQuotient.keyBits U`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.expect_cubbySnapshotProbeBound_bot_le`:
  single-cubby `≤ 164 * max (Nat.iterLog (k' + 1) (2 ^ (6 * ell))) 1` probe expectation bound.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`, Section 5.3).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.DataStructure
open Cslib.DataStructure.BallsToSlots
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability
open scoped Cslib.Probability.PMF
open Finset Fintype
open scoped BigOperators

/-! ### Section 1: Heterogeneous NR composition and tuple-event approximation -/

private theorem dens_filter_congr_dec {α : Type*} [Fintype α] {p : α → Prop}
    (d₁ d₂ : DecidablePred p) :
    (dens (@Finset.filter α p d₁ Finset.univ) : ℝ) =
      (dens (@Finset.filter α p d₂ Finset.univ) : ℝ) := by
  have hflt : @Finset.filter α p d₁ Finset.univ = @Finset.filter α p d₂ Finset.univ := by
    ext x
    simp
  rw [hflt]

private theorem composePermDist_nrBlockSeedDist_eq {Bot : Type*} [Fintype Bot] [Nonempty Bot]
    (a' : ℕ) :
    ∀ (t : ℕ)
      (h₀ : Fin t → Bot → Fin (2 ^ nrHalfLow a') → Fin (2 ^ nrHalfHigh a'))
      (h₁ : Fin t → Bot → Fin (2 ^ nrHalfHigh a') → Fin (2 ^ nrHalfLow a'))
      (h₂ : Fin t → Bot → Fin (2 ^ nrHalfLow a') → Fin (2 ^ nrHalfHigh a')),
      composePermDist t (fun r => nrBlockSeedDist a' (h₀ r) (h₁ r) (h₂ r)) =
        (PMF.uniformOfFintype (Fin t → NRBlockSeed Bot Bot Bot)).map fun s =>
          nrComposedEquiv a' t (fun r => ⟨h₀ r (s r).s₀, h₁ r (s r).s₁, h₂ r (s r).s₂⟩)
  | 0, _, _, _ => by
    rw [composePermDist_zero]
    simp only [nrComposedEquiv_zero]
    exact (PMF.map_const _ (Equiv.refl (Fin (2 ^ a')))).symm
  | t + 1, h₀, h₁, h₂ => by
    let splitFin : (Fin (t + 1) → NRBlockSeed Bot Bot Bot) ≃
        (Fin t → NRBlockSeed Bot Bot Bot) × NRBlockSeed Bot Bot Bot :=
      { toFun := fun f => (fun i => f i.castSucc, f (Fin.last t))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun f => by
          ext i
          cases i using Fin.lastCases <;> simp
        right_inv := fun p => by
          rcases p with ⟨f, x⟩
          ext <;> simp }
    have hunif :
        (PMF.uniformOfFintype (Fin (t + 1) → NRBlockSeed Bot Bot Bot)).map splitFin =
          PMF.uniformOfFintype ((Fin t → NRBlockSeed Bot Bot Bot) × NRBlockSeed Bot Bot Bot) :=
      PMF.uniformOfFintype_map_equiv splitFin
    rw [composePermDist_succ,
      composePermDist_nrBlockSeedDist_eq a' t
        (fun i => h₀ i.castSucc) (fun i => h₁ i.castSucc) (fun i => h₂ i.castSucc),
      nrBlockSeedDist_eq]
    have hbind :
        (((PMF.uniformOfFintype (Fin t → NRBlockSeed Bot Bot Bot)).map fun s =>
            nrComposedEquiv a' t (fun r =>
              ⟨h₀ r.castSucc (s r).s₀, h₁ r.castSucc (s r).s₁,
               h₂ r.castSucc (s r).s₂⟩)).bind
          fun π₁ =>
            ((PMF.uniformOfFintype (NRBlockSeed Bot Bot Bot)).map fun b =>
              nrBlockEquiv a' ⟨h₀ (Fin.last t) b.s₀, h₁ (Fin.last t) b.s₁,
                h₂ (Fin.last t) b.s₂⟩).map fun π₂ => π₁.trans π₂) =
        (PMF.uniformOfFintype ((Fin t → NRBlockSeed Bot Bot Bot) × NRBlockSeed Bot Bot Bot)).map
          fun p =>
            (nrComposedEquiv a' t
              (fun r => ⟨h₀ r.castSucc (p.1 r).s₀, h₁ r.castSucc (p.1 r).s₁,
                h₂ r.castSucc (p.1 r).s₂⟩)).trans
              (nrBlockEquiv a' ⟨h₀ (Fin.last t) p.2.s₀, h₁ (Fin.last t) p.2.s₁,
                h₂ (Fin.last t) p.2.s₂⟩) := by
      rw [← PMF.uniformOfFintype_prod]
      simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    rw [hbind, ← hunif, PMF.map_comp]
    refine PMF.map_congr_on_support _ _ _ fun s _ => ?_
    simp only [Function.comp_def, nrComposedEquiv_succ, splitFin, Equiv.coe_fn_mk]

private theorem nrBlock_dist_le {Bot T : Type*} [Fintype Bot] [Fintype T] {ell : ℕ}
    (h₀ : Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hh₀ : IsKWiseIndependentHash 3 h₀) (hh₁ : IsKWiseIndependentHash 3 h₁)
    (hh₂ : IsKWiseIndependentHash 3 h₂) (hT : Fintype.card T ≤ 3)
    (y : T ↪ Fin (2 ^ (6 * ell))) :
    haveI : Nonempty Bot := hh₀.nonempty
    haveI : Nonempty (T ↪ Fin (2 ^ (6 * ell))) := ⟨y⟩
    dist (permTupleKernel (nrBlockSeedDist (6 * ell) h₀ h₁ h₂) y)
      (PMF.uniformOfFintype (T ↪ Fin (2 ^ (6 * ell)))) ≤ 9 / (2 ^ (3 * ell) : ℝ) := by
  have : Nonempty Bot := hh₀.nonempty
  have : Nonempty (T ↪ Fin (2 ^ (6 * ell))) := ⟨y⟩
  have hlow : nrHalfLow (6 * ell) = 3 * ell := by
    unfold nrHalfLow
    omega
  have hd := dist_permTupleKernel_nrBlock_le (hh₀.mono (by decide)) hh₁ hh₂ hT y
  refine hd.trans ?_
  rw [hlow]
  have hc6 : Fintype.card T * (Fintype.card T - 1) ≤ 6 := by
    rcases (by omega : Fintype.card T = 0 ∨ Fintype.card T = 1 ∨
      Fintype.card T = 2 ∨ Fintype.card T = 3) with h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
  have hr6 : ((Fintype.card T * (Fintype.card T - 1) : ℕ) : ℝ) ≤ 6 := by exact_mod_cast hc6
  have hden_pos : (0 : ℝ) < 2 ^ (3 * ell) := by positivity
  rw [div_le_div_iff₀ (by positivity) hden_pos]
  nlinarith

private theorem nrIntra_tail_calc {ell : ℕ} (hell : 65 ≤ ell) :
    (1 / 2 : ℝ) * (2 * (9 / (2 ^ (3 * ell) : ℝ))) ^ 7 ≤ 1 / ((2 ^ (6 * ell) : ℝ) ^ 3) := by
  rw [show (2 : ℝ) * (9 / (2 ^ (3 * ell) : ℝ)) = 18 / (2 ^ (3 * ell) : ℝ) by ring, div_pow]
  have hpow21 : ((2 ^ (3 * ell) : ℝ) ^ 7) = (2 ^ (3 * ell) : ℝ) * ((2 ^ (6 * ell) : ℝ) ^ 3) := by
    norm_cast
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    omega
  have h18 : (18 : ℝ) ^ 7 ≤ 2 * (2 ^ (3 * ell) : ℝ) := by
    have h65 : (18 : ℕ) ^ 7 ≤ 2 * 2 ^ (3 * 65) := by decide
    have hm : 2 ^ (3 * 65) ≤ 2 ^ (3 * ell) := Nat.pow_le_pow_right two_pos (by omega)
    exact_mod_cast h65.trans (Nat.mul_le_mul_left 2 hm)
  rw [hpow21, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (0 : ℝ) < (2 ^ (6 * ell) : ℝ) ^ 3 by positivity]

/-- `7`-block Naor–Reingold tuple-event approximation on `Fin (2 ^ (6 * ell))` (`65 ≤ ell`): for
`Fintype.card T ≤ 3`, `emb : T ↪ Fin (2 ^ (6 * ell))`, and any event `E`, seed density under `7`
heterogeneous `3`-wise independent NR blocks is within `1 / (2 ^ (6 * ell)) ^ 3` of uniform on
`T ↪ Fin (2 ^ (6 * ell))`. -/
theorem abs_dens_nrIntra_sub_uniform_embedding_le {Bot T : Type*}
    [Fintype Bot] [Fintype T] {ell : ℕ} (hell : 65 ≤ ell)
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hh₀ : ∀ r, IsKWiseIndependentHash 3 (h₀ r))
    (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r))
    (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r))
    (hT : Fintype.card T ≤ 3) (emb : T ↪ Fin (2 ^ (6 * ell)))
    (E : Set (T ↪ Fin (2 ^ (6 * ell))))
    [inst : DecidablePred (fun s : Fin 7 → NRBlockSeed Bot Bot Bot =>
      (Equiv.refl T).embeddingCongr
        (nrComposedEquiv (6 * ell) 7
          (fun r => ⟨h₀ r (s r).s₀, h₁ r (s r).s₁, h₂ r (s r).s₂⟩)) emb ∈ E)] :
    haveI : Nonempty (T ↪ Fin (2 ^ (6 * ell))) := ⟨emb⟩
    |(dens ({s : Fin 7 → NRBlockSeed Bot Bot Bot |
        (Equiv.refl T).embeddingCongr
          (nrComposedEquiv (6 * ell) 7
            (fun r => ⟨h₀ r (s r).s₀, h₁ r (s r).s₁, h₂ r (s r).s₂⟩)) emb ∈ E} :
        Finset _) : ℝ) -
      ((PMF.uniformOfFintype (T ↪ Fin (2 ^ (6 * ell)))).toOuterMeasure E).toReal| ≤
      1 / ((2 ^ (6 * ell) : ℝ) ^ 3) := by
  have : Nonempty (T ↪ Fin (2 ^ (6 * ell))) := ⟨emb⟩
  rw [dens_filter_congr_dec inst (Classical.decPred _)]
  clear inst
  classical
  have : Nonempty Bot := (hh₀ ⟨0, by decide⟩).nonempty
  let ρs (r : Fin 7) : PMF (Equiv.Perm (Fin (2 ^ (6 * ell)))) :=
    nrBlockSeedDist (6 * ell) (h₀ r) (h₁ r) (h₂ r)
  have hblk (r : Fin 7) (y : T ↪ Fin (2 ^ (6 * ell))) :
      dist (permTupleKernel (ρs r) y) (PMF.uniformOfFintype (T ↪ Fin (2 ^ (6 * ell)))) ≤
        9 / (2 ^ (3 * ell) : ℝ) :=
    nrBlock_dist_le (h₀ r) (h₁ r) (h₂ r) (hh₀ r) (hh₁ r) (hh₂ r) hT y
  have hcomp := dist_permTupleKernel_composePermDist_le (by decide : 1 ≤ 7) ρs hblk emb
  let fEmb (s : Fin 7 → NRBlockSeed Bot Bot Bot) : T ↪ Fin (2 ^ (6 * ell)) :=
    (Equiv.refl T).embeddingCongr
      (nrComposedEquiv (6 * ell) 7
        (fun r => ⟨h₀ r (s r).s₀, h₁ r (s r).s₁, h₂ r (s r).s₂⟩)) emb
  have hker_eq : permTupleKernel (composePermDist 7 ρs) emb =
      (PMF.uniformOfFintype (Fin 7 → NRBlockSeed Bot Bot Bot)).map fEmb := by
    dsimp only [ρs]
    rw [permTupleKernel_eq, composePermDist_nrBlockSeedDist_eq (6 * ell) 7 h₀ h₁ h₂,
      PMF.map_comp]
    rfl
  have hprob_eq : ((permTupleKernel (composePermDist 7 ρs) emb).toOuterMeasure E).toReal =
      (dens ({s : Fin 7 → NRBlockSeed Bot Bot Bot | fEmb s ∈ E} : Finset _) : ℝ) := by
    rw [hker_eq, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_toReal,
      nnratCast_dens]
    congr 2
  have hdist_ev := PMF.abs_toOuterMeasure_toReal_sub_le_dist
    (permTupleKernel (composePermDist 7 ρs) emb) (PMF.uniformOfFintype _) E
  rw [hprob_eq] at hdist_ev
  exact hdist_ev.trans (hcomp.trans (nrIntra_tail_calc hell))

/-! ### Section 2: Bottom-seed hash and `cubbyKickHash` composition bridge -/

/-- Canonical equivalence splitting `Fin 23 → Bot` into
`Bot × (Fin 7 → NRBlockSeed Bot Bot Bot) × Bot` (`Seed 2`, `7` NR blocks `Seeds 3..23`,
and `Seed 24`). -/
@[expose] def bot23Equiv (Bot : Type*) :
    (Fin 23 → Bot) ≃ Bot × (Fin 7 → NRBlockSeed Bot Bot Bot) × Bot where
  toFun θ :=
    (θ ⟨0, by decide⟩,
     (fun r =>
       ⟨θ ⟨1 + 3 * r.val, by omega⟩,
        θ ⟨1 + 3 * r.val + 1, by omega⟩,
        θ ⟨1 + 3 * r.val + 2, by omega⟩⟩),
     θ ⟨22, by decide⟩)
  invFun
    | (b2, blks, b24) => fun j =>
      if j.val = 0 then b2
      else if hj22 : j.val < 22 then
        let r : Fin 7 := ⟨(j.val - 1) / 3, by omega⟩
        match (j.val - 1) % 3 with
        | 0 => (blks r).s₀
        | 1 => (blks r).s₁
        | _ => (blks r).s₂
      else b24
  left_inv θ := by
    funext j
    fin_cases j <;> rfl
  right_inv := by
    rintro ⟨b2, blks, b24⟩
    refine Prod.ext rfl (Prod.ext (funext fun r => ?_) rfl)
    fin_cases r <;> rfl

/-- Abstract bottom-seed intra-cubby hash pairing `Seed 2` XOR pre-whitening, `7` heterogeneous
NR blocks, and `Seed 24` depth-cap evaluation into `standardParams (6 * ell) k'`. -/
@[expose] def botCubbyHash {Bot α X₂ X₂₄ : Type*} (ell k' : ℕ)
    (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ (6 * ell))) (capArgOf : α → X₂₄)
    (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hCap : Bot → X₂₄ → Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits))
    (θ : Fin 23 → Bot) (a : α) :
    Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ell) k').hashBits) :=
  let ⟨b2, blks, b24⟩ := bot23Equiv Bot θ
  let s1 : Fin (2 ^ (6 * ell)) :=
    ⟨(uSlotOf a).val ^^^ (h2 b2 (inPreOf a)).val,
     Nat.xor_lt_two_pow (uSlotOf a).isLt (h2 b2 (inPreOf a)).isLt⟩
  let sPref := nrComposedEquiv (6 * ell) 7
    (fun r => ⟨h₀ r (blks r).s₀, h₁ r (blks r).s₁, h₂ r (blks r).s₂⟩) s1
  (BallsToSlots.KickTree.standardParams (6 * ell) k').hashEquiv.symm
    (sPref, hCap b24 (capArgOf a))

/-- Bounds the packed `Seed 3..23` evaluation input word below `2 ^ SuccinctWhp.w0Whp U` when
`SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
FeistelQuotient.keyBits U`. -/
theorem nr_word_lt_w0Whp {U n_max : ℕ}
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U)
    {f : Fin (SuccinctWhp.numBucketsWhp n_max)} {cl : Fin (cubbiesPerFac n_max)} {v : ℕ}
    (hv : v < 2 ^ (3 * Dynamic.logLogFactor n_max)) :
    ((f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)) |||
        (v <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1))) <
      2 ^ SuccinctWhp.w0Whp U := by
  let sh := SuccinctWhp.bWhp n_max + cubbyExp n_max + 1
  have hcl_lt : cl.val < 2 ^ (cubbyExp n_max + 1) := cl.isLt.trans (cubbiesPerFac_lt n_max)
  have hsh_cl : cl.val <<< SuccinctWhp.bWhp n_max < 2 ^ sh := by
    rw [Nat.shiftLeft_eq]
    calc cl.val * 2 ^ SuccinctWhp.bWhp n_max
        < 2 ^ (cubbyExp n_max + 1) * 2 ^ SuccinctWhp.bWhp n_max :=
          Nat.mul_lt_mul_of_pos_right hcl_lt (Nat.two_pow_pos _)
      _ = 2 ^ sh := by
        rw [← Nat.pow_add]
        congr 1
        dsimp only [sh]
        omega
  have hpfx : (f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)) < 2 ^ sh :=
    Nat.or_lt_two_pow
      (f.isLt.trans_le (Nat.pow_le_pow_right two_pos (by
        dsimp [sh]
        omega))) hsh_cl
  have hv_sh : v <<< sh < 2 ^ (sh + 3 * Dynamic.logLogFactor n_max) := by
    rw [Nat.shiftLeft_eq]
    calc v * 2 ^ sh < 2 ^ (3 * Dynamic.logLogFactor n_max) * 2 ^ sh :=
          Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos sh)
      _ = 2 ^ (sh + 3 * Dynamic.logLogFactor n_max) := by rw [← Nat.pow_add, Nat.add_comm]
  have hadd_le : sh + 3 * Dynamic.logLogFactor n_max ≤ FeistelQuotient.keyBits U := by
    dsimp only [sh]
    omega
  exact (Nat.or_lt_two_pow
    (hpfx.trans_le (Nat.pow_le_pow_right two_pos (by omega))) hv_sh).trans_le
    (Nat.pow_le_pow_right two_pos (hadd_le.trans (le_max_right 1 _)))

/-- Salted `7`-block `NRBlockFuncs` evaluated at fixed cubby prefix `(f, cl)` across `Seeds 3..23`.
-/
@[expose] def nrBlocksSalted {c U n_max : ℕ}
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U)
    (θ : KickSeedPrefix c U n_max 32) (f : Fin (SuccinctWhp.numBucketsWhp n_max))
    (cl : Fin (cubbiesPerFac n_max)) :
    Fin 7 → NRBlockFuncs (6 * Dynamic.logLogFactor n_max) := fun r =>
  let ell := Dynamic.logLogFactor n_max
  let pfx := f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)
  let sh := SuccinctWhp.bWhp n_max + cubbyExp n_max + 1
  let jr (d : Fin 3) : Fin 32 := ⟨3 + 3 * r.val + d.val, by omega⟩
  have hlow : nrHalfLow (6 * ell) = 3 * ell := by
    unfold nrHalfLow
    omega
  have hhigh : nrHalfHigh (6 * ell) = 3 * ell := by
    unfold nrHalfHigh
    omega
  { f₀ := fun lo =>
      ⟨(BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ (jr 0))
          (⟨0, Nat.two_pow_pos _⟩,
           ⟨pfx ||| (lo.val <<< sh), nr_word_lt_w0Whp hkey (hlow ▸ lo.isLt)⟩)).val &&&
        (2 ^ nrHalfHigh (6 * ell) - 1), Nat.and_two_pow_sub_one_lt _ _⟩
    f₁ := fun hi =>
      ⟨(BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ (jr 1))
          (⟨0, Nat.two_pow_pos _⟩,
           ⟨pfx ||| (hi.val <<< sh), nr_word_lt_w0Whp hkey (hhigh ▸ hi.isLt)⟩)).val &&&
        (2 ^ nrHalfLow (6 * ell) - 1), Nat.and_two_pow_sub_one_lt _ _⟩
    f₂ := fun lo =>
      ⟨(BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ (jr 2))
          (⟨0, Nat.two_pow_pos _⟩,
           ⟨pfx ||| (lo.val <<< sh), nr_word_lt_w0Whp hkey (hlow ▸ lo.isLt)⟩)).val &&&
        (2 ^ nrHalfHigh (6 * ell) - 1), Nat.and_two_pow_sub_one_lt _ _⟩ }

private theorem intraNREquiv_eq_salted {c U n_max : ℕ}
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U)
    (θ : KickSeedPrefix c U n_max 32) {f : Fin (SuccinctWhp.numBucketsWhp n_max)}
    {cl : Fin (cubbiesPerFac n_max)} :
    intraNREquiv c U n_max θ (f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)) =
      nrComposedEquiv (6 * Dynamic.logLogFactor n_max) 7 (nrBlocksSalted hkey θ f cl) := by
  let ell := Dynamic.logLogFactor n_max
  let pfx := f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)
  let sh := SuccinctWhp.bWhp n_max + cubbyExp n_max + 1
  have hlow : nrHalfLow (6 * ell) = 3 * ell := by
    unfold nrHalfLow
    omega
  have hhigh : nrHalfHigh (6 * ell) = 3 * ell := by
    unfold nrHalfHigh
    omega
  unfold intraNREquiv
  refine congrArg (nrComposedEquiv (6 * ell) 7) (funext fun r => ?_)
  have hs0 : (⟨0 % 2 ^ SuccinctWhp.bCharWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :
      Fin (2 ^ SuccinctWhp.bCharWhp n_max)) = ⟨0, Nat.two_pow_pos _⟩ := Fin.ext (Nat.zero_mod _)
  have hround (d : Fin 3) (v : ℕ) (hv : v < 2 ^ (3 * ell)) :
      evalSingleSeed c U n_max ⟨3 + 3 * r.val + d.val, by omega⟩ θ 0 (pfx ||| (v <<< sh))
          (3 * ell) =
        (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max)
          (θ ⟨3 + 3 * r.val + d.val, by omega⟩)
          (⟨0, Nat.two_pow_pos _⟩,
           ⟨pfx ||| (v <<< sh), nr_word_lt_w0Whp hkey hv⟩)).val &&& (2 ^ (3 * ell) - 1) := by
    have hmod : (⟨(pfx ||| (v <<< sh)) % 2 ^ SuccinctWhp.w0Whp U,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ SuccinctWhp.w0Whp U)) =
        ⟨pfx ||| (v <<< sh), nr_word_lt_w0Whp hkey hv⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (nr_word_lt_w0Whp hkey hv))
    unfold evalSingleSeed
    dsimp only
    rw [hs0, hmod]
  unfold intraNRBlocks nrBlocksSalted cubbyExp
  rw [NRBlockFuncs.mk.injEq]
  refine ⟨funext fun lo => Fin.ext ?_, funext fun hi => Fin.ext ?_,
    funext fun lo => Fin.ext ?_⟩
  · dsimp only
    rw [hhigh]
    exact hround 0 lo.val (hlow ▸ lo.isLt)
  · dsimp only
    rw [hlow]
    exact hround 1 hi.val (hhigh ▸ hi.isLt)
  · dsimp only
    rw [hhigh]
    exact hround 2 lo.val (hlow ▸ lo.isLt)

private theorem encodeKey_s1_arg_eq {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey01 : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ FeistelQuotient.keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    (⟨((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) ^^^
      evalSingleSeed c U n_max 2 θ 0
        (((encodeKey c U n_max θ u).fac |||
          ((encodeKey c U n_max θ u).cLocal <<< SuccinctWhp.bWhp n_max)) |||
          ((((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) /
            max 1 (cubbiesPerFac n_max)) <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)) |||
          ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<<
            (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2)))
        (cubbyExp n_max)) % cubbySize n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :
      Fin (cubbySize n_max)) =
      ⟨(((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) ^^^
        ((BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ 2)
          (⟨0, Nat.two_pow_pos _⟩,
           ⟨inPre01Seed hs5 (θ 0) (θ 1) u,
            inPre01Seed_lt hth hkey01 hs5 (θ 0) (θ 1) u⟩)).val &&& (cubbySize n_max - 1)),
       Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max))
         (Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max))⟩ := by
  have hmax_cf : max 1 (cubbiesPerFac n_max) = cubbiesPerFac n_max :=
    max_eq_right (Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth))
  have hs0 : (⟨0 % 2 ^ SuccinctWhp.bCharWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :
      Fin (2 ^ SuccinctWhp.bCharWhp n_max)) = ⟨0, Nat.two_pow_pos _⟩ := Fin.ext (Nat.zero_mod _)
  have hin_lt := inPre01Seed_lt hth hkey01 hs5 (θ 0) (θ 1) u
  have hx_mod : (⟨inPre01Seed hs5 (θ 0) (θ 1) u % 2 ^ SuccinctWhp.w0Whp U,
      Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ SuccinctWhp.w0Whp U)) =
      ⟨inPre01Seed hs5 (θ 0) (θ 1) u, hin_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hin_lt)
  apply Fin.ext
  dsimp only [cubbySize]
  simp only [encodeKey_fac_eq_facOfSeed0 hs5 θ u, encodeKey_cLocal_eq_cLoc01Seed hth hs5 θ u,
    hmax_cf]
  change (_ ^^^ evalSingleSeed c U n_max 2 θ 0 (inPre01Seed hs5 (θ 0) (θ 1) u)
    (cubbyExp n_max)) % 2 ^ cubbyExp n_max = _
  unfold evalSingleSeed
  dsimp only
  rw [Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max))
    (Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max))), hs0, hx_mod]

private theorem encodeKey_sPref_eq_salted {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (θ : KickSeedPrefix c U n_max 32)
    {f : Fin (SuccinctWhp.numBucketsWhp n_max)} {cl : Fin (cubbiesPerFac n_max)} {u : Fin U}
    (hfac : facOfSeed0 hs5 (θ 0) u = f.val)
    (hcLoc : cLoc01Seed hs5 (θ 0) (θ 1) u = cl.val) :
    let ell := Dynamic.logLogFactor n_max
    let hkey01 : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ FeistelQuotient.keyBits U := by
      have := Dynamic.one_le_logLogFactor n_max
      omega
    let s1 : Fin (2 ^ (6 * ell)) :=
      ⟨(((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) ^^^
        ((BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ 2)
          (⟨0, Nat.two_pow_pos _⟩,
           ⟨inPre01Seed hs5 (θ 0) (θ 1) u,
            inPre01Seed_lt hth hkey01 hs5 (θ 0) (θ 1) u⟩)).val &&& (cubbySize n_max - 1)),
       Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max))
         (Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max))⟩
    (encodeKey c U n_max θ u).sPref =
      (intraNREquiv c U n_max θ (f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)) s1).val := by
  intro ell hkey01 s1
  have h1 : (encodeKey c U n_max θ u).fac |||
      ((encodeKey c U n_max θ u).cLocal <<< SuccinctWhp.bWhp n_max) =
      f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max) := by
    rw [encodeKey_fac_eq_facOfSeed0 hs5 θ u, encodeKey_cLocal_eq_cLoc01Seed hth hs5 θ u, hfac,
      hcLoc]
  exact congrArg Fin.val (congr_arg₂ (fun px x => intraNREquiv c U n_max θ px x) h1
    (encodeKey_s1_arg_eq hth hkey01 hs5 θ u))

/-- Rewrites `cubbyKickHash` into `(nrComposedEquiv, evalSalted)` on a fixed cubby `(f, cl)`
whenever `SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
FeistelQuotient.keyBits U` (with no `n_max ≤ U` premise). -/
theorem cubbyKickHash_eq_composed {c U k n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (θ : KickSeedPrefix c U n_max 32)
    {f : Fin (SuccinctWhp.numBucketsWhp n_max)} {cl : Fin (cubbiesPerFac n_max)} {u : Fin U}
    (hfac : facOfSeed0 hs5 (θ 0) u = f.val)
    (hcLoc : cLoc01Seed hs5 (θ 0) (θ 1) u = cl.val) :
    let ell := Dynamic.logLogFactor n_max
    let hkey01 : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ FeistelQuotient.keyBits U := by
      have := Dynamic.one_le_logLogFactor n_max
      omega
    let hu_lt : u.val < 2 ^ SuccinctWhp.w0Whp U :=
      (u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
        (Nat.pow_le_pow_right two_pos (le_max_right 1 _))
    cubbyKickHash c U k n_max θ u =
      (cubbyKickParams k n_max).hashEquiv.symm
        (nrComposedEquiv (6 * ell) 7 (nrBlocksSalted hkey θ f cl)
          ⟨(((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) ^^^
            ((BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
              (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
              (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ 2)
              (⟨0, Nat.two_pow_pos _⟩,
               ⟨inPre01Seed hs5 (θ 0) (θ 1) u,
                inPre01Seed_lt hth hkey01 hs5 (θ 0) (θ 1) u⟩)).val &&& (cubbySize n_max - 1)),
           Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max))
             (Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max))⟩,
         ⟨(BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
            (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
            (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ 24)
            (⟨0, Nat.two_pow_pos _⟩, ⟨u.val, hu_lt⟩)).val &&&
          (2 ^ cubbyCapBits k n_max - 1), Nat.and_two_pow_sub_one_lt _ _⟩) := by
  intro ell hkey01 hu_lt
  unfold cubbyKickHash
  congr 1
  refine Prod.ext ?_ ?_
  · apply Fin.ext
    dsimp only
    rw [Nat.mod_eq_of_lt (valid_encodeKey hth θ u).2.2.2.1,
      encodeKey_sPref_eq_salted hth hkey hs5 θ hfac hcLoc, intraNREquiv_eq_salted hkey θ]
    rfl
  · apply Fin.ext
    unfold evalAuxKey evalSingleSeed
    dsimp only
    have hs0 : (⟨0 % 2 ^ SuccinctWhp.bCharWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :
        Fin (2 ^ SuccinctWhp.bCharWhp n_max)) = ⟨0, Nat.two_pow_pos _⟩ := Fin.ext (Nat.zero_mod _)
    have hx_mod : (⟨u.val % 2 ^ SuccinctWhp.w0Whp U, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :
        Fin (2 ^ SuccinctWhp.w0Whp U)) = ⟨u.val, hu_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hu_lt)
    rw [hs0, hx_mod]

/-! ### Section 3: Second-moment Chebyshev concentration for indicator sums -/

private theorem indicator_sum_expect_le {Ω α : Type*} [Fintype Ω] [Nonempty Ω]
    (S : Finset α) (Z : α → Ω → ℝ) {B K Q : ℝ} (hB64 : 64 ≤ B) (hK64 : 64 ≤ K)
    (hQ_pos : 0 < Q) (hQ_ge1 : 1 ≤ Q) (hBQ_ge16 : 16 ≤ B / Q) (hS_K : (#S : ℝ) ≤ K)
    (p_y : α → ℝ) (hexp_Z : ∀ y ∈ S, (𝔼 ω : Ω, Z y ω) = (1 - 1 / Q) * p_y y)
    (hp_y_ub : ∀ y ∈ S, p_y y ≤ (B + 1) / K + 1 / K ^ 3) :
    (𝔼 ω : Ω, ∑ y ∈ S, Z y ω) ≤ B - (7 / 8 : ℝ) * (B / Q) := by
  have hK_pos : 0 < K := by linarith
  have hB_nn : 0 ≤ B := by linarith
  let q_prob : ℝ := 1 - 1 / Q
  have hq_nn : 0 ≤ q_prob := by
    dsimp only [q_prob]
    rw [sub_nonneg, div_le_one hQ_pos]
    exact hQ_ge1
  have h1K2 : 1 / K ^ 2 ≤ 1 := (div_le_one (pow_pos hK_pos 2)).mpr (one_le_pow₀ (by linarith))
  have h2_le : B + 1 + 1 / K ^ 2 ≤ B + 2 := by linarith
  have hstep1 : (𝔼 ω : Ω, ∑ y ∈ S, Z y ω) ≤ (#S : ℝ) * (q_prob * ((B + 1) / K + 1 / K ^ 3)) := by
    rw [Finset.expect_sum_comm Finset.univ S (fun ω y => Z y ω)]
    refine (Finset.sum_le_sum fun y hy => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    rw [hexp_Z y hy]
    exact mul_le_mul_of_nonneg_left (hp_y_ub y hy) hq_nn
  have hstep2 : (#S : ℝ) * (q_prob * ((B + 1) / K + 1 / K ^ 3)) ≤ B - B / Q + 2 := by
    calc (#S : ℝ) * (q_prob * ((B + 1) / K + 1 / K ^ 3))
        ≤ K * (q_prob * ((B + 1) / K + 1 / K ^ 3)) :=
          mul_le_mul_of_nonneg_right hS_K (by positivity)
      _ = q_prob * (B + 1 + 1 / K ^ 2) := by field_simp [hK_pos.ne']
      _ ≤ q_prob * (B + 2) := mul_le_mul_of_nonneg_left h2_le hq_nn
      _ = B - B / Q + 2 - 2 / Q := by
        dsimp only [q_prob]
        ring
      _ ≤ B - B / Q + 2 := by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hQ_pos.le]
  linarith [hstep1.trans hstep2]

private theorem cov_term_off_diag_le {B K q_prob p1 p2 p12 : ℝ} (hB64 : 64 ≤ B) (hK64 : 64 ≤ K)
    (hq_nn : 0 ≤ q_prob) (hq_le1 : q_prob ≤ 1)
    (hp1_lo : B / K - 1 / K - 1 / K ^ 3 ≤ p1) (hp2_lo : B / K - 1 / K - 1 / K ^ 3 ≤ p2)
    (hpp_ub : p12 ≤ (B / K) ^ 2 + 4 * B / K ^ 2) :
    q_prob ^ 2 * p12 - (q_prob * p1) * (q_prob * p2) ≤ 7 * B / K ^ 2 := by
  have hK_pos : 0 < K := by linarith
  have hlo_pos : 0 ≤ B / K - 1 / K - 1 / K ^ 3 := by
    rw [show B / K - 1 / K - 1 / K ^ 3 = ((B - 1) * K ^ 2 - 1) / K ^ 3 by
      field_simp [hK_pos.ne']]
    refine div_nonneg ?_ (pow_pos hK_pos 3).le
    have h1 : (1 : ℝ) ≤ (B - 1) * K ^ 2 :=
      one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
    linarith
  have hprod_lo : B ^ 2 / K ^ 2 - 3 * B / K ^ 2 ≤ p1 * p2 := by
    have hsq_le : (B / K - 1 / K - 1 / K ^ 3) ^ 2 ≤ p1 * p2 := by
      rw [sq]
      exact mul_le_mul hp1_lo hp2_lo hlo_pos (hlo_pos.trans hp1_lo)
    refine (?_ : _ ≤ (B / K - 1 / K - 1 / K ^ 3) ^ 2).trans hsq_le
    have hhalf : 1 / K ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (pow_pos hK_pos 2) (by norm_num)]
      have h2_le : (2 : ℝ) ≤ K ^ 2 :=
        (by linarith : (2 : ℝ) ≤ K).trans (le_self_pow₀ (by linarith) (by decide))
      linarith
    have hexp_sq :
        (B / K - 1 / K - 1 / K ^ 3) ^ 2 =
          B ^ 2 / K ^ 2 - (2 + 2 / K ^ 2) * (B / K ^ 2) + (1 / K + 1 / K ^ 3) ^ 2 := by
      field_simp [hK_pos.ne']
      ring
    rw [hexp_sq]
    have h3_le : (2 + 2 / K ^ 2) * (B / K ^ 2) ≤ 3 * B / K ^ 2 := by
      rw [show 3 * B / K ^ 2 = 3 * (B / K ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right
        (by linarith [hhalf, show 2 / K ^ 2 = 2 * (1 / K ^ 2) by ring]) (by positivity)
    linarith [sq_nonneg (1 / K + 1 / K ^ 3)]
  rw [div_pow B K 2] at hpp_ub
  have hdiff : p12 - p1 * p2 ≤ 7 * B / K ^ 2 :=
    (sub_le_sub hpp_ub hprod_lo).trans_eq (by ring)
  have hq2_le1 : q_prob ^ 2 ≤ 1 := pow_le_one₀ hq_nn hq_le1
  rw [show q_prob ^ 2 * p12 - (q_prob * p1) * (q_prob * p2) = q_prob ^ 2 * (p12 - p1 * p2) by ring]
  by_cases hpos_d : 0 ≤ p12 - p1 * p2
  · exact (mul_le_mul_of_nonneg_right hq2_le1 hpos_d).trans (by linarith)
  · have hle0 : q_prob ^ 2 * (p12 - p1 * p2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_ge hpos_d)
    linarith [show (0 : ℝ) ≤ 7 * B / K ^ 2 by positivity]

private theorem indicator_sum_cov_eq {Ω α : Type*} [Fintype Ω] [Nonempty Ω]
    (Z : α → Ω → ℝ) (y₁ y₂ : α) :
    (𝔼 ω : Ω, (Z y₁ ω - 𝔼 q, Z y₁ q) * (Z y₂ ω - 𝔼 q, Z y₂ q)) =
      (𝔼 ω, Z y₁ ω * Z y₂ ω) - (𝔼 q, Z y₁ q) * (𝔼 q, Z y₂ q) := by
  have halg (ω : Ω) : (Z y₁ ω - 𝔼 q, Z y₁ q) * (Z y₂ ω - 𝔼 q, Z y₂ q) =
      Z y₁ ω * Z y₂ ω - (𝔼 q, Z y₂ q) * Z y₁ ω -
      (𝔼 q, Z y₁ q) * Z y₂ ω + (𝔼 q, Z y₁ q) * (𝔼 q, Z y₂ q) := by ring
  simp_rw [halg]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, Finset.expect_sub_distrib,
    Fintype.expect_const, ← Finset.mul_expect, ← Finset.mul_expect]
  ring

private theorem indicator_sum_inner_le {α : Type*} [DecidableEq α] (S : Finset α) {B K : ℝ}
    (hK_pos : 0 < K) (hB0 : 0 ≤ B) (hS_K : (#S : ℝ) ≤ K) {y₁ : α} (hy₁ : y₁ ∈ S) :
    (∑ y₂ ∈ S, if y₁ = y₂ then ((B + 1) / K + 1 / K ^ 3) else 7 * B / K ^ 2) ≤
      ((B + 1) / K + 1 / K ^ 3) + K * (7 * B / K ^ 2) := by
  rw [← Finset.add_sum_erase S _ hy₁]
  simp only [↓reduceIte]
  have her : ∀ y₂ ∈ S.erase y₁,
      (if y₁ = y₂ then ((B + 1) / K + 1 / K ^ 3) else 7 * B / K ^ 2) = 7 * B / K ^ 2 :=
    fun y₂ hy₂ => ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_erase.mp hy₂).1.symm
  rw [Finset.sum_congr rfl her, Finset.sum_const, nsmul_eq_mul]
  have hcard_er : (#(S.erase y₁) : ℝ) ≤ K := (Nat.cast_le.mpr Finset.card_erase_le).trans hS_K
  linarith [mul_le_mul_of_nonneg_right hcard_er (by positivity : (0 : ℝ) ≤ 7 * B / K ^ 2)]

private theorem indicator_sum_var_le {Ω α : Type*} [Fintype Ω] [Nonempty Ω]
    (S : Finset α) (Z : α → Ω → ℝ) {B K Q : ℝ} (hB64 : 64 ≤ B) (hK64 : 64 ≤ K)
    (hQ_ge1 : 1 ≤ Q) (hS_K : (#S : ℝ) ≤ K) (p_y : α → ℝ) (p_pair : α → α → ℝ)
    (hZ_sq : ∀ y ∈ S, ∀ ω : Ω, Z y ω * Z y ω = Z y ω) (hp_nn : ∀ y ∈ S, 0 ≤ p_y y)
    (hexp_Z : ∀ y ∈ S, (𝔼 ω : Ω, Z y ω) = (1 - 1 / Q) * p_y y)
    (hexp_Z_pair : ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ →
      (𝔼 ω : Ω, Z y₁ ω * Z y₂ ω) = (1 - 1 / Q) ^ 2 * p_pair y₁ y₂)
    (hp_y_bounds : ∀ y ∈ S, B / K - 1 / K - 1 / K ^ 3 ≤ p_y y ∧ p_y y ≤ (B + 1) / K + 1 / K ^ 3)
    (hp_pair_le : ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ → p_pair y₁ y₂ ≤ (B / K) ^ 2 + 4 * B / K ^ 2) :
    (𝔼 ω : Ω, (∑ y ∈ S, Z y ω - 𝔼 q, ∑ y ∈ S, Z y q) ^ 2) ≤ 9 * B := by
  classical
  have hK_pos : 0 < K := by linarith
  have hQ_pos : 0 < Q := by linarith
  let q_prob : ℝ := 1 - 1 / Q
  have hq_nn : 0 ≤ q_prob := by
    dsimp only [q_prob]
    rw [sub_nonneg, div_le_one hQ_pos]
    exact hQ_ge1
  have hq_le1 : q_prob ≤ 1 := by
    dsimp only [q_prob]
    linarith [div_pos (by norm_num : (0 : ℝ) < 1) hQ_pos]
  have h1K2 : 1 / K ^ 2 ≤ 1 := (div_le_one (pow_pos hK_pos 2)).mpr (one_le_pow₀ (by linarith))
  have hexpand (ω : Ω) : (∑ y ∈ S, Z y ω - 𝔼 q, ∑ y ∈ S, Z y q) ^ 2 =
      ∑ y₁ ∈ S, ∑ y₂ ∈ S, (Z y₁ ω - 𝔼 q, Z y₁ q) * (Z y₂ ω - 𝔼 q, Z y₂ q) := by
    rw [Finset.expect_sum_comm Finset.univ S (fun q y => Z y q), ← Finset.sum_sub_distrib, sq,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun y₁ _ => Finset.mul_sum _ _ _
  simp_rw [hexpand, Finset.expect_sum_comm]
  have hterm_cov (y₁ : α) (hy₁ : y₁ ∈ S) (y₂ : α) (hy₂ : y₂ ∈ S) :
      (𝔼 ω : Ω, (Z y₁ ω - 𝔼 q, Z y₁ q) * (Z y₂ ω - 𝔼 q, Z y₂ q)) ≤
        if y₁ = y₂ then ((B + 1) / K + 1 / K ^ 3) else 7 * B / K ^ 2 := by
    rw [indicator_sum_cov_eq Z y₁ y₂]
    split_ifs with heq12
    · subst heq12
      simp_rw [hZ_sq y₁ hy₁]
      have hexp1 : 𝔼 ω, Z y₁ ω ≤ (B + 1) / K + 1 / K ^ 3 := by
        rw [hexp_Z y₁ hy₁]
        exact (mul_le_mul_of_nonneg_right hq_le1 (hp_nn y₁ hy₁)).trans
          ((one_mul _).trans_le (hp_y_bounds y₁ hy₁).2)
      linarith [mul_self_nonneg (𝔼 q, Z y₁ q)]
    · rw [hexp_Z_pair y₁ hy₁ y₂ hy₂ heq12, hexp_Z y₁ hy₁, hexp_Z y₂ hy₂]
      exact cov_term_off_diag_le hB64 hK64 hq_nn hq_le1 (hp_y_bounds y₁ hy₁).1
        (hp_y_bounds y₂ hy₂).1 (hp_pair_le y₁ hy₁ y₂ hy₂ heq12)
  refine (Finset.sum_le_sum fun y₁ hy₁ =>
    Finset.sum_le_sum fun y₂ hy₂ => hterm_cov y₁ hy₁ y₂ hy₂).trans ?_
  refine (Finset.sum_le_sum fun y₁ hy₁ =>
    indicator_sum_inner_le S hK_pos (by linarith) hS_K hy₁).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hmul_K : (#S : ℝ) * (((B + 1) / K + 1 / K ^ 3) + K * (7 * B / K ^ 2)) ≤
      B + 1 + 1 / K ^ 2 + 7 * B := by
    calc (#S : ℝ) * _
        ≤ K * (((B + 1) / K + 1 / K ^ 3) + K * (7 * B / K ^ 2)) :=
          mul_le_mul_of_nonneg_right hS_K (by positivity)
      _ = B + 1 + 1 / K ^ 2 + 7 * B := by field_simp [hK_pos.ne']
  linarith

private theorem indicator_sum_dens_ge_le {Ω α : Type*} [Fintype Ω] [Nonempty Ω]
    (S : Finset α) (Z : α → Ω → ℝ) {B K Q : ℝ} (hB64 : 64 ≤ B) (hK64 : 64 ≤ K)
    (hQ_ge1 : 1 ≤ Q) (hBQ_ge16 : 16 ≤ B / Q) (hS_K : (#S : ℝ) ≤ K)
    (p_y : α → ℝ) (p_pair : α → α → ℝ)
    (hZ_sq : ∀ y ∈ S, ∀ ω : Ω, Z y ω * Z y ω = Z y ω) (hp_nn : ∀ y ∈ S, 0 ≤ p_y y)
    (hexp_Z : ∀ y ∈ S, (𝔼 ω : Ω, Z y ω) = (1 - 1 / Q) * p_y y)
    (hexp_Z_pair : ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ →
      (𝔼 ω : Ω, Z y₁ ω * Z y₂ ω) = (1 - 1 / Q) ^ 2 * p_pair y₁ y₂)
    (hp_y_bounds : ∀ y ∈ S, B / K - 1 / K - 1 / K ^ 3 ≤ p_y y ∧ p_y y ≤ (B + 1) / K + 1 / K ^ 3)
    (hp_pair_le : ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ → p_pair y₁ y₂ ≤ (B / K) ^ 2 + 4 * B / K ^ 2)
    [inst : DecidablePred (fun ω : Ω => B ≤ ∑ y ∈ S, Z y ω)] :
    (dens ({ω : Ω | B ≤ ∑ y ∈ S, Z y ω} : Finset Ω) : ℝ) ≤ 12 * Q ^ 2 / B := by
  refine (le_of_eq (dens_filter_congr_dec inst (Classical.decPred _))).trans ?_
  classical
  have hB_pos : 0 < B := by linarith
  have hK_pos : 0 < K := by linarith
  have hQ_pos : 0 < Q := by linarith
  let X_sum (ω : Ω) : ℝ := ∑ y ∈ S, Z y ω
  let μ_X : ℝ := 𝔼 ω : Ω, X_sum ω
  have hμ_le := indicator_sum_expect_le S Z hB64 hK64 hQ_pos hQ_ge1 hBQ_ge16 hS_K p_y hexp_Z
    (fun y hy => (hp_y_bounds y hy).2)
  have hvar_le := indicator_sum_var_le S Z hB64 hK64 hQ_ge1 hS_K p_y p_pair hZ_sq hp_nn hexp_Z
    hexp_Z_pair hp_y_bounds hp_pair_le
  let Δ_gap : ℝ := (7 / 8 : ℝ) * (B / Q)
  have hΔ_pos : 0 < Δ_gap := by positivity
  have hΔ2_pos : 0 < Δ_gap ^ 2 := pow_pos hΔ_pos 2
  have hmarkov := Fintype.mul_dens_filter_le_expect
    (f := fun ω : Ω => (X_sum ω - μ_X) ^ 2) (fun _ => sq_nonneg _) (Δ_gap ^ 2)
  have hsub_ev : ({ω : Ω | B ≤ ∑ y ∈ S, Z y ω} : Finset Ω) ⊆
      ({ω : Ω | Δ_gap ^ 2 ≤ (X_sum ω - μ_X) ^ 2} : Finset Ω) := by
    intro ω hω
    rw [Finset.mem_filter] at hω ⊢
    refine ⟨Finset.mem_univ _, pow_le_pow_left₀ hΔ_pos.le ?_ 2⟩
    dsimp only [Δ_gap, X_sum]
    linarith [hω.2, hμ_le]
  have hdens_sub : (dens ({ω : Ω | B ≤ ∑ y ∈ S, Z y ω} : Finset Ω) : ℝ) ≤
      (dens ({ω : Ω | Δ_gap ^ 2 ≤ (X_sum ω - μ_X) ^ 2} : Finset Ω) : ℝ) := by
    exact_mod_cast Finset.dens_le_dens hsub_ev
  have hcheb : (dens ({ω : Ω | B ≤ ∑ y ∈ S, Z y ω} : Finset Ω) : ℝ) ≤ 9 * B / Δ_gap ^ 2 := by
    rw [le_div_iff₀ hΔ2_pos, mul_comm]
    exact (mul_le_mul_of_nonneg_left hdens_sub hΔ2_pos.le).trans (hmarkov.trans hvar_le)
  refine (le_of_eq (dens_filter_congr_dec _ _)).trans (hcheb.trans ?_)
  dsimp only [Δ_gap]
  rw [div_le_div_iff₀ hΔ2_pos hB_pos]
  have halg : 12 * Q ^ 2 * ((7 / 8 : ℝ) * (B / Q)) ^ 2 = (588 / 64 : ℝ) * B ^ 2 := by
    field_simp [hQ_pos.ne']
    ring
  rw [halg]
  nlinarith [sq_nonneg B]

/-! ### Section 4: Single-cubby expected `snapshotProbeBound` bound -/

private theorem expect_le_of_hash_fiber {ι α Y : Type*} [Fintype ι] [Nonempty ι]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] {k : ℕ} {h : ι → α → Y}
    (hh : IsKWiseIndependentHash (k + 1) h) (x : α) (f : ι → ℝ) {B : ℝ}
    (hfib : ∀ v₀ : Y, ∀ (_ : Nonempty {θ : ι // h θ x = v₀}),
      IsKWiseIndependentHash k
        (fun (θ : {θ : ι // h θ x = v₀}) (y : {y : α // y ≠ x}) => h θ.val y.val) →
      (𝔼 θ : {θ : ι // h θ x = v₀}, f θ.val) ≤ B) :
    (𝔼 θ : ι, f θ) ≤ B := by
  rw [hh.expect_eq_expect_fiber x]
  refine (Finset.expect_le_expect fun v₀ _ => ?_).trans_eq (Fintype.expect_const B)
  obtain ⟨hne_v₀, hind_v₀⟩ := hh.fiber x v₀
  exact hfib v₀ hne_v₀ hind_v₀

private def botS1Fn {Bot α X₂ : Type*} (m₀ : ℕ) (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ m₀))
    (h2 : Bot → X₂ → Fin (2 ^ m₀)) (b2 : Bot) (a : α) : Fin (2 ^ m₀) :=
  ⟨(uSlotOf a).val ^^^ (h2 b2 (inPreOf a)).val,
    Nat.xor_lt_two_pow (uSlotOf a).isLt (h2 b2 (inPreOf a)).isLt⟩

private def botPiFn {Bot : Type*} (m₀ : ℕ)
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow m₀) → Fin (2 ^ nrHalfHigh m₀))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh m₀) → Fin (2 ^ nrHalfLow m₀))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow m₀) → Fin (2 ^ nrHalfHigh m₀))
    (blks : Fin 7 → NRBlockSeed Bot Bot Bot) : Equiv.Perm (Fin (2 ^ m₀)) :=
  nrComposedEquiv m₀ 7 (fun r => ⟨h₀ r (blks r).s₀, h₁ r (blks r).s₁, h₂ r (blks r).s₂⟩)

private theorem bot_cap_fail_dens_eq {Bot α X₂ X₂₄ : Type*} [Fintype Bot] [Nonempty Bot]
    {ell k' e_i : ℕ} (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ (6 * ell)))
    (capArgOf : α → X₂₄) (x : α)
    (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hCap : Bot → X₂₄ → Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits))
    (hhCap : IsKWiseIndependentHash 3 hCap)
    (i : Fin (BallsToSlots.KickTree.standardParams (6 * ell) k').depth)
    (hce : (BallsToSlots.KickTree.standardParams (6 * ell) k').capExp i = 2 * e_i) :
    let P := BallsToSlots.KickTree.standardParams (6 * ell) k'
    let hFull := botCubbyHash ell k' inPreOf uSlotOf capArgOf h2 h₀ h₁ h₂ hCap
    (dens ({θ : Fin 23 → Bot | (P.depthCap (hFull θ x)).val < i.val + 1} : Finset _) : ℝ) =
      1 / (2 : ℝ) ^ (2 * e_i) := by
  classical
  intro P hFull
  rw [← Fintype.expect_boole]
  have hpt2 (θ : Fin 23 → Bot) :
      (if (P.depthCap (hFull θ x)).val < i.val + 1 then (1 : ℝ) else 0) =
        if (hCap (bot23Equiv Bot θ).2.2 (capArgOf x)).val % 2 ^ P.capExp i = 0 then 1 else 0 := by
    congr 1
    apply propext
    dsimp only [hFull, botCubbyHash]
    rw [P.depthCap_lt_succ_iff]
    dsimp only [P, BallsToSlots.KickTree.Params.capHash]
    rw [Equiv.apply_symm_apply]
  simp_rw [hpt2]
  rw [Fintype.expect_equiv (bot23Equiv Bot) _
      (fun p => if (hCap p.2.2 (capArgOf x)).val % 2 ^ P.capExp i = 0 then (1 : ℝ) else 0)
      (fun _ => rfl),
    Fintype.expect_comp_snd (fun q : (Fin 7 → NRBlockSeed Bot Bot Bot) × Bot =>
      if (hCap q.2 (capArgOf x)).val % 2 ^ P.capExp i = 0 then (1 : ℝ) else 0),
    Fintype.expect_comp_snd (fun b24 : Bot =>
      if (hCap b24 (capArgOf x)).val % 2 ^ P.capExp i = 0 then (1 : ℝ) else 0)]
  have h1w := (hhCap.mono (by decide : 1 ≤ 3)).expect_prod (T := {capArgOf x}) (by simp)
    (fun _ cVal => if cVal.val % 2 ^ P.capExp i = 0 then (1 : ℝ) else 0)
  simp only [Finset.prod_singleton] at h1w
  rw [h1w]
  have hce_le : P.capExp i ≤ P.capBits := P.capExp_le_capBits i
  have : Nonempty (Fin (2 ^ (P.capBits - P.capExp i))) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  let eqvCap := (finCongr (show 2 ^ P.capBits =
      2 ^ (P.capExp i + (P.capBits - P.capExp i)) by rw [Nat.add_sub_cancel' hce_le])).trans
    (dyadicSplitEquiv (P.capExp i) (P.capBits - P.capExp i))
  rw [Fintype.expect_equiv eqvCap _
      (fun p : Fin (2 ^ P.capExp i) × Fin (2 ^ (P.capBits - P.capExp i)) =>
        if p.1 = ⟨0, Nat.two_pow_pos _⟩ then (1 : ℝ) else 0)
      (fun cVal => by simp [eqvCap, Fin.ext_iff]),
    Fintype.expect_comp_fst (fun a : Fin (2 ^ P.capExp i) =>
      if a = ⟨0, Nat.two_pow_pos _⟩ then (1 : ℝ) else 0),
    Fintype.expect_ite_eq']
  dsimp only [P]
  simp [hce, NNRat.smul_def]

private theorem bot_nr_pair_bounds {Bot : Type*} [Fintype Bot] {ell bExp : ℕ} (hell : 65 ≤ ell)
    (hbExp_le : bExp ≤ 6 * ell)
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hh₀ : ∀ r, IsKWiseIndependentHash 3 (h₀ r)) (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r))
    (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r))
    (u v : Fin (2 ^ (6 * ell))) (hne : u ≠ v) :
    let K : ℕ := 2 ^ (6 * ell)
    let B : ℕ := 2 ^ bExp
    (B : ℝ) / (K : ℝ) - 1 / (K : ℝ) - 1 / (K : ℝ) ^ 3 ≤
      (dens ({blks : Fin 7 → NRBlockSeed Bot Bot Bot |
        (botPiFn (6 * ell) h₀ h₁ h₂ blks u).val / B =
          (botPiFn (6 * ell) h₀ h₁ h₂ blks v).val / B} : Finset _) : ℝ) ∧
    (dens ({blks : Fin 7 → NRBlockSeed Bot Bot Bot |
        (botPiFn (6 * ell) h₀ h₁ h₂ blks u).val / B =
          (botPiFn (6 * ell) h₀ h₁ h₂ blks v).val / B} : Finset _) : ℝ) ≤
      (B : ℝ) / (K : ℝ) + 1 / (K : ℝ) ^ 3 := by
  classical
  intro K B
  let emb2 : Fin 2 ↪ Fin (2 ^ (6 * ell)) :=
    { toFun := fun j => if j = 0 then u else v
      inj' := fun j₁ j₂ hj => by
        fin_cases j₁ <;> fin_cases j₂
        · rfl
        · exact absurd hj hne
        · exact absurd hj.symm hne
        · rfl }
  let Ev2 : Set (Fin 2 ↪ Fin (2 ^ (6 * ell))) := {e | (e 0).val / B = (e 1).val / B}
  have habs := abs_dens_nrIntra_sub_uniform_embedding_le hell h₀ h₁ h₂ hh₀ hh₁ hh₂
    (by
      rw [Fintype.card_fin]
      decide) emb2 Ev2
  have : Nonempty (Fin 2 ↪ Fin (2 ^ (6 * ell))) := ⟨emb2⟩
  have hub := uniform_embedding_two_sameBin_bounds (m := 6 * ell) (e := bExp) (by omega) hbExp_le
  have hub_ev : (2 : ℝ) ^ bExp / (2 : ℝ) ^ (6 * ell) - 1 / (2 : ℝ) ^ (6 * ell) ≤
      ((PMF.uniformOfFintype (Fin 2 ↪ Fin (2 ^ (6 * ell)))).toOuterMeasure Ev2).toReal ∧
      ((PMF.uniformOfFintype (Fin 2 ↪ Fin (2 ^ (6 * ell)))).toOuterMeasure Ev2).toReal ≤
        (2 : ℝ) ^ bExp / (2 : ℝ) ^ (6 * ell) := by
    dsimp only [B, Ev2]
    convert hub
  have heq_d : (dens ({blks : Fin 7 → NRBlockSeed Bot Bot Bot |
      (botPiFn (6 * ell) h₀ h₁ h₂ blks u).val / B =
        (botPiFn (6 * ell) h₀ h₁ h₂ blks v).val / B} : Finset _) : ℝ) =
      (dens ({s : Fin 7 → NRBlockSeed Bot Bot Bot |
        (Equiv.refl (Fin 2)).embeddingCongr
          (nrComposedEquiv (6 * ell) 7
            (fun r => ⟨h₀ r (s r).s₀, h₁ r (s r).s₁, h₂ r (s r).s₂⟩)) emb2 ∈ Ev2} :
        Finset _) : ℝ) := by
    congr 2
  rw [heq_d]
  obtain ⟨hlo_abs, hhi_abs⟩ := abs_sub_le_iff.mp habs
  dsimp only [K, B]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact ⟨by linarith [hlo_abs, hub_ev.1], by linarith [hhi_abs, hub_ev.2]⟩

private def botTripleEmb {α : Type*} (u v w : α) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    Fin 3 ↪ α where
  toFun j := match j.val with | 0 => u | 1 => v | _ => w
  inj' j₁ j₂ hj := by
    fin_cases j₁ <;> fin_cases j₂ <;> dsimp only at hj
    · rfl
    · exact absurd hj huv
    · exact absurd hj huw
    · exact absurd hj.symm huv
    · rfl
    · exact absurd hj hvw
    · exact absurd hj.symm huw
    · exact absurd hj.symm hvw
    · rfl

private theorem bot_nr_triple_le {Bot : Type*} [Fintype Bot] {ell bExp : ℕ} (hell : 65 ≤ ell)
    (hbExp_le : bExp ≤ 6 * ell)
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hh₀ : ∀ r, IsKWiseIndependentHash 3 (h₀ r)) (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r))
    (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r))
    (u v w : Fin (2 ^ (6 * ell))) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    let K : ℕ := 2 ^ (6 * ell)
    let B : ℕ := 2 ^ bExp
    (dens ({blks : Fin 7 → NRBlockSeed Bot Bot Bot |
        (botPiFn (6 * ell) h₀ h₁ h₂ blks v).val / B = (botPiFn (6 * ell) h₀ h₁ h₂ blks u).val / B ∧
        (botPiFn (6 * ell) h₀ h₁ h₂ blks w).val / B =
          (botPiFn (6 * ell) h₀ h₁ h₂ blks u).val / B} : Finset _) : ℝ) ≤
      ((B : ℝ) / (K : ℝ)) ^ 2 + 1 / (K : ℝ) ^ 3 := by
  classical
  intro K B
  let emb3 : Fin 3 ↪ Fin (2 ^ (6 * ell)) := botTripleEmb u v w huv huw hvw
  let Ev3 : Set (Fin 3 ↪ Fin (2 ^ (6 * ell))) :=
    {e | ∀ j : Fin 3, (e j).val / B = (e ⟨0, by decide⟩).val / B}
  have habs := abs_dens_nrIntra_sub_uniform_embedding_le hell h₀ h₁ h₂ hh₀ hh₁ hh₂
    (by rw [Fintype.card_fin]) emb3 Ev3
  have h3m : 3 ≤ 2 ^ (6 * ell) :=
    (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right two_pos (by omega))
  have : Nonempty (Fin 3 ↪ Fin (2 ^ (6 * ell))) := ⟨emb3⟩
  have hub_ev : ((PMF.uniformOfFintype (Fin 3 ↪ Fin (2 ^ (6 * ell)))).toOuterMeasure Ev3).toReal ≤
      ((2 : ℝ) ^ bExp / (2 : ℝ) ^ (6 * ell)) ^ 2 := by
    dsimp only [B, Ev3]
    simpa only [show (3 - 1 : ℕ) = 2 from rfl] using
      uniform_embedding_sameBin_le (t := 3) (m := 6 * ell) (e := bExp) (by decide) h3m hbExp_le
  have heq_d : (dens ({blks : Fin 7 → NRBlockSeed Bot Bot Bot |
      (botPiFn (6 * ell) h₀ h₁ h₂ blks v).val / B =
        (botPiFn (6 * ell) h₀ h₁ h₂ blks u).val / B ∧
      (botPiFn (6 * ell) h₀ h₁ h₂ blks w).val / B =
        (botPiFn (6 * ell) h₀ h₁ h₂ blks u).val / B} : Finset _) : ℝ) =
      (dens ({s : Fin 7 → NRBlockSeed Bot Bot Bot |
        (Equiv.refl (Fin 3)).embeddingCongr
          (nrComposedEquiv (6 * ell) 7
            (fun r => ⟨h₀ r (s r).s₀, h₁ r (s r).s₁, h₂ r (s r).s₂⟩)) emb3 ∈ Ev3} :
        Finset _) : ℝ) := by
    congr 2
    ext blks
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change _ ↔ ∀ j : Fin 3, ((botPiFn (6 * ell) h₀ h₁ h₂ blks) (emb3 j)).val / B =
      ((botPiFn (6 * ell) h₀ h₁ h₂ blks) (emb3 ⟨0, by decide⟩)).val / B
    constructor
    · intro h j
      fin_cases j
      · rfl
      · exact h.1
      · exact h.2
    · intro h
      simpa only [show emb3 ⟨0, by decide⟩ = u from rfl, show emb3 ⟨1, by decide⟩ = v from rfl,
        show emb3 ⟨2, by decide⟩ = w from rfl] using And.intro (h ⟨1, by decide⟩) (h ⟨2, by decide⟩)
  rw [heq_d]
  dsimp only [K, B]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  linarith [hub_ev, (abs_sub_le_iff.mp habs).1]

private theorem bot_s1_coll_empty {Bot α X₂ : Type*} [Fintype Bot] [DecidableEq α] {m₀ : ℕ}
    {S : Finset α} {x : α} (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ m₀))
    (hinj_pair : ∀ a ∈ insert x S, ∀ b ∈ insert x S,
      inPreOf a = inPreOf b → uSlotOf a = uSlotOf b → a = b)
    (h2 : Bot → X₂ → Fin (2 ^ m₀)) {a b : α}
    (ha : a ∈ insert x S) (hb : b ∈ insert x S) (hne : a ≠ b) (hinp : inPreOf a = inPreOf b) :
    ({b2 : Bot | botS1Fn m₀ inPreOf uSlotOf h2 b2 a =
      botS1Fn m₀ inPreOf uSlotOf h2 b2 b} : Finset Bot) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro b2 hmem
  have hv := congrArg Fin.val (Finset.mem_filter.mp hmem).2
  dsimp only [botS1Fn] at hv
  rw [hinp] at hv
  have hus : uSlotOf a = uSlotOf b := Fin.ext (by
    have hc := congrArg (· ^^^ (h2 b2 (inPreOf b)).val) hv
    rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero,
      Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at hc)
  exact hne (hinj_pair a ha b hb hinp hus)

private theorem bot_s1_coll_le {Bot α X₂ : Type*} [Fintype Bot] [DecidableEq α]
    {m₀ : ℕ} {S : Finset α} {x : α} (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ m₀))
    (hinj_pair : ∀ a ∈ insert x S, ∀ b ∈ insert x S,
      inPreOf a = inPreOf b → uSlotOf a = uSlotOf b → a = b)
    (h2 : Bot → X₂ → Fin (2 ^ m₀)) (hh2 : IsKWiseIndependentHash 3 h2)
    {a b : α} (ha : a ∈ insert x S) (hb : b ∈ insert x S) (hne : a ≠ b) :
    (dens ({b2 : Bot | botS1Fn m₀ inPreOf uSlotOf h2 b2 a =
      botS1Fn m₀ inPreOf uSlotOf h2 b2 b} : Finset Bot) : ℝ) ≤ 1 / (2 ^ m₀ : ℝ) := by
  classical
  have : Nonempty Bot := hh2.nonempty
  by_cases hinp : inPreOf a = inPreOf b
  · rw [bot_s1_coll_empty inPreOf uSlotOf hinj_pair h2 ha hb hne hinp,
      Finset.dens_empty, NNRat.cast_zero]
    positivity
  · let T2 : Finset X₂ := {inPreOf a, inPreOf b}
    rw [← Fintype.expect_boole]
    let h2Sub : Bot → T2 → Fin (2 ^ m₀) := fun b2 z => h2 b2 z.val
    have hh2Sub : IsKWiseIndependentHash 2 h2Sub :=
      (hh2.mono (by decide : 2 ≤ 3)).comp Subtype.val_injective
    let za : T2 := ⟨inPreOf a, Finset.mem_insert_self _ _⟩
    let zb : T2 := ⟨inPreOf b, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    have hza_ne : zb ≠ za := fun h => hinp (Subtype.mk.inj h).symm
    refine expect_le_of_hash_fiber (k := 1) hh2Sub za
      (fun b2 => if botS1Fn m₀ inPreOf uSlotOf h2 b2 a =
        botS1Fn m₀ inPreOf uSlotOf h2 b2 b then (1 : ℝ) else 0)
      fun v₀ _ hind1 => ?_
    let zb' : {z : T2 // z ≠ za} := ⟨zb, hza_ne⟩
    let target : Fin (2 ^ m₀) :=
      ⟨(uSlotOf b).val ^^^ ((uSlotOf a).val ^^^ v₀.val),
       Nat.xor_lt_two_pow (uSlotOf b).isLt (Nat.xor_lt_two_pow (uSlotOf a).isLt v₀.isLt)⟩
    have hpt_fib (θf : {b2 : Bot // h2Sub b2 za = v₀}) :
        (if botS1Fn m₀ inPreOf uSlotOf h2 θf.val a =
          botS1Fn m₀ inPreOf uSlotOf h2 θf.val b then (1 : ℝ) else 0) =
          if h2Sub θf.val zb'.val = target then 1 else 0 := by
      congr 1
      apply propext
      have hva : (h2 θf.val (inPreOf a)).val = v₀.val := congrArg Fin.val θf.property
      dsimp only [botS1Fn, h2Sub, zb', zb, target]
      rw [Fin.ext_iff, Fin.ext_iff]
      dsimp only
      rw [hva]
      exact ⟨fun heq => by
          have hc := congrArg (fun t => (uSlotOf b).val ^^^ t) heq.symm
          rwa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at hc,
        fun heq => by
          have hc := congrArg (fun t => (uSlotOf b).val ^^^ t) heq
          rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at hc
          exact hc.symm⟩
    simp_rw [hpt_fib]
    have h1 := hind1.expect_prod (T := {zb'}) (by simp)
      (fun _ v => if v = target then (1 : ℝ) else 0)
    simp only [Finset.prod_singleton] at h1
    rw [h1, Fintype.expect_ite_eq']
    simp

private theorem bot_s1_allEq_empty {Bot α X₂ : Type*} [Fintype Bot] [DecidableEq α] {m₀ : ℕ}
    {S : Finset α} {x : α} (hx : x ∉ S) (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ m₀))
    (hinj_pair : ∀ a ∈ insert x S, ∀ b ∈ insert x S,
      inPreOf a = inPreOf b → uSlotOf a = uSlotOf b → a = b)
    (h2 : Bot → X₂ → Fin (2 ^ m₀)) {y₁ y₂ : α}
    (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) (hne12 : y₁ ≠ y₂)
    (hnd : ¬ (inPreOf x ≠ inPreOf y₁ ∧ inPreOf x ≠ inPreOf y₂ ∧ inPreOf y₁ ≠ inPreOf y₂)) :
    ({b2 : Bot | botS1Fn m₀ inPreOf uSlotOf h2 b2 y₁ = botS1Fn m₀ inPreOf uSlotOf h2 b2 x ∧
      botS1Fn m₀ inPreOf uSlotOf h2 b2 y₂ = botS1Fn m₀ inPreOf uSlotOf h2 b2 x} :
      Finset Bot) = ∅ := by
  have hy₁_x : y₁ ≠ x := fun h => hx (h ▸ hy₁)
  have hy₂_x : y₂ ≠ x := fun h => hx (h ▸ hy₂)
  rw [Finset.eq_empty_iff_forall_notMem]
  intro b2 hmem
  obtain ⟨_, heq1, heq2⟩ := Finset.mem_filter.mp hmem
  apply hnd
  have hcancel {a b : α}
      (heq : botS1Fn m₀ inPreOf uSlotOf h2 b2 a = botS1Fn m₀ inPreOf uSlotOf h2 b2 b)
      (hpre : inPreOf a = inPreOf b) : uSlotOf a = uSlotOf b := by
    have hv := congrArg Fin.val heq
    dsimp only [botS1Fn] at hv
    rw [hpre] at hv
    have hc := congrArg (· ^^^ (h2 b2 (inPreOf b)).val) hv
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero,
      Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at hc
    exact Fin.ext hc
  exact ⟨fun hxy1 => hy₁_x (hinj_pair y₁ (Finset.mem_insert_of_mem hy₁) x
      (Finset.mem_insert_self x S) hxy1.symm (hcancel heq1 hxy1.symm)),
    fun hxy2 => hy₂_x (hinj_pair y₂ (Finset.mem_insert_of_mem hy₂) x
      (Finset.mem_insert_self x S) hxy2.symm (hcancel heq2 hxy2.symm)),
    fun hy12 => hne12 (hinj_pair y₁ (Finset.mem_insert_of_mem hy₁) y₂
      (Finset.mem_insert_of_mem hy₂) hy12 (hcancel (heq1.trans heq2.symm) hy12))⟩

private theorem bot_s1_allEq_fiber {Bot α X₂ : Type*} [Fintype Bot] [DecidableEq X₂] {m₀ : ℕ}
    (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ m₀)) (h2 : Bot → X₂ → Fin (2 ^ m₀))
    {x y₁ y₂ : α} (hxy1 : inPreOf x ≠ inPreOf y₁) (hxy2 : inPreOf x ≠ inPreOf y₂)
    (hy12 : inPreOf y₁ ≠ inPreOf y₂) (v₀ : Fin (2 ^ m₀))
    (hind2 : IsKWiseIndependentHash 2
      (fun (θf : {b2 : Bot // h2 b2 (inPreOf x) = v₀})
        (z : {z : ({inPreOf x, inPreOf y₁, inPreOf y₂} : Finset X₂) //
          z ≠ ⟨inPreOf x, Finset.mem_insert_self _ _⟩}) =>
        h2 θf.val z.val.val)) :
    (𝔼 θf : {b2 : Bot // h2 b2 (inPreOf x) = v₀},
      if botS1Fn m₀ inPreOf uSlotOf h2 θf.val y₁ = botS1Fn m₀ inPreOf uSlotOf h2 θf.val x ∧
        botS1Fn m₀ inPreOf uSlotOf h2 θf.val y₂ = botS1Fn m₀ inPreOf uSlotOf h2 θf.val x then
        (1 : ℝ) else 0) = 1 / (2 ^ m₀ : ℝ) ^ 2 := by
  let z1 : ({inPreOf x, inPreOf y₁, inPreOf y₂} : Finset X₂) :=
    ⟨inPreOf y₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  let z2 : ({inPreOf x, inPreOf y₁, inPreOf y₂} : Finset X₂) :=
    ⟨inPreOf y₂, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  let z1' : {z : ({inPreOf x, inPreOf y₁, inPreOf y₂} : Finset X₂) //
      z ≠ ⟨inPreOf x, Finset.mem_insert_self _ _⟩} :=
    ⟨z1, fun h => hxy1.symm (Subtype.mk.inj h)⟩
  let z2' : {z : ({inPreOf x, inPreOf y₁, inPreOf y₂} : Finset X₂) //
      z ≠ ⟨inPreOf x, Finset.mem_insert_self _ _⟩} :=
    ⟨z2, fun h => hxy2.symm (Subtype.mk.inj h)⟩
  have hz12' : z1' ≠ z2' := fun h => hy12 (Subtype.mk.inj (Subtype.mk.inj h))
  let tgt (y : α) : Fin (2 ^ m₀) :=
    ⟨(uSlotOf y).val ^^^ ((uSlotOf x).val ^^^ v₀.val),
     Nat.xor_lt_two_pow (uSlotOf y).isLt (Nat.xor_lt_two_pow (uSlotOf x).isLt v₀.isLt)⟩
  have hiff (θf : {b2 : Bot // h2 b2 (inPreOf x) = v₀}) (y : α) :
      botS1Fn m₀ inPreOf uSlotOf h2 θf.val y = botS1Fn m₀ inPreOf uSlotOf h2 θf.val x ↔
        h2 θf.val (inPreOf y) = tgt y := by
    have hva : (h2 θf.val (inPreOf x)).val = v₀.val := congrArg Fin.val θf.property
    dsimp only [botS1Fn, tgt]
    rw [Fin.ext_iff, Fin.ext_iff]
    dsimp only
    rw [hva]
    exact ⟨fun heq => by
        have hc := congrArg (fun t => (uSlotOf y).val ^^^ t) heq
        rwa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at hc,
      fun heq => by
        have hc := congrArg (fun t => (uSlotOf y).val ^^^ t) heq
        rwa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at hc⟩
  have hpt (θf : {b2 : Bot // h2 b2 (inPreOf x) = v₀}) :
      (if botS1Fn m₀ inPreOf uSlotOf h2 θf.val y₁ = botS1Fn m₀ inPreOf uSlotOf h2 θf.val x ∧
        botS1Fn m₀ inPreOf uSlotOf h2 θf.val y₂ = botS1Fn m₀ inPreOf uSlotOf h2 θf.val x then
        (1 : ℝ) else 0) =
        (if h2 θf.val z1'.val.val = tgt y₁ then (1 : ℝ) else 0) *
        (if h2 θf.val z2'.val.val = tgt y₂ then 1 else 0) := by
    dsimp only [z1', z1, z2', z2]
    by_cases c1 : h2 θf.val (inPreOf y₁) = tgt y₁ <;>
      by_cases c2 : h2 θf.val (inPreOf y₂) = tgt y₂ <;>
      simp [hiff θf y₁, hiff θf y₂, c1, c2]
  simp_rw [hpt]
  have hprod2 := hind2.expect_prod (T := {z1', z2'}) (by rw [Finset.card_pair hz12'])
    (fun z v => if z = z1' then (if v = tgt y₁ then (1 : ℝ) else 0)
      else (if v = tgt y₂ then 1 else 0))
  have hne21 : (z2' = z1') = False := propext ⟨hz12'.symm, False.elim⟩
  simp only [Finset.prod_pair hz12', hne21, ↓reduceIte] at hprod2
  rw [hprod2, Fintype.expect_ite_eq', Fintype.expect_ite_eq']
  simp [NNRat.smul_def, sq]

private theorem bot_s1_allEq_le {Bot α X₂ : Type*} [Fintype Bot] [DecidableEq α]
    {m₀ : ℕ} {S : Finset α} {x : α} (hx : x ∉ S) (inPreOf : α → X₂)
    (uSlotOf : α → Fin (2 ^ m₀))
    (hinj_pair : ∀ a ∈ insert x S, ∀ b ∈ insert x S,
      inPreOf a = inPreOf b → uSlotOf a = uSlotOf b → a = b)
    (h2 : Bot → X₂ → Fin (2 ^ m₀)) (hh2 : IsKWiseIndependentHash 3 h2)
    {y₁ y₂ : α} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) (hne12 : y₁ ≠ y₂) :
    (dens ({b2 : Bot | botS1Fn m₀ inPreOf uSlotOf h2 b2 y₁ = botS1Fn m₀ inPreOf uSlotOf h2 b2 x ∧
      botS1Fn m₀ inPreOf uSlotOf h2 b2 y₂ = botS1Fn m₀ inPreOf uSlotOf h2 b2 x} :
      Finset Bot) : ℝ) ≤ 1 / (2 ^ m₀ : ℝ) ^ 2 := by
  classical
  have : Nonempty Bot := hh2.nonempty
  by_cases hdist_inp : inPreOf x ≠ inPreOf y₁ ∧ inPreOf x ≠ inPreOf y₂ ∧ inPreOf y₁ ≠ inPreOf y₂
  · obtain ⟨hxy1, hxy2, hy12⟩ := hdist_inp
    let T3 : Finset X₂ := {inPreOf x, inPreOf y₁, inPreOf y₂}
    let h3Sub : Bot → T3 → Fin (2 ^ m₀) := fun b2 z => h2 b2 z.val
    have hh3Sub : IsKWiseIndependentHash 3 h3Sub := hh2.comp Subtype.val_injective
    let zx : T3 := ⟨inPreOf x, Finset.mem_insert_self _ _⟩
    rw [← Fintype.expect_boole]
    refine expect_le_of_hash_fiber (k := 2) hh3Sub zx _ fun v₀ _ hind2 => ?_
    exact (bot_s1_allEq_fiber inPreOf uSlotOf h2 hxy1 hxy2 hy12 v₀ hind2).le
  · rw [bot_s1_allEq_empty hx inPreOf uSlotOf hinj_pair h2 hy₁ hy₂ hne12 hdist_inp,
      Finset.dens_empty, NNRat.cast_zero]
    positivity

private theorem bot_p_y_b2_bounds {Bot α X₂ : Type*} [Fintype Bot] {ell bExp : ℕ}
    (hell : 65 ≤ ell) (hbExp_le : bExp ≤ 6 * ell) (inPreOf : α → X₂)
    (uSlotOf : α → Fin (2 ^ (6 * ell))) (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hh₀ : ∀ r, IsKWiseIndependentHash 3 (h₀ r)) (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r))
    (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r)) (x y : α) (b2 : Bot) :
    let K : ℕ := 2 ^ (6 * ell)
    let B : ℕ := 2 ^ bExp
    let s1Fn := botS1Fn (6 * ell) inPreOf uSlotOf h2
    let πFn := botPiFn (6 * ell) h₀ h₁ h₂
    let E := 𝔼 blks : Fin 7 → NRBlockSeed Bot Bot Bot,
      if (πFn blks (s1Fn b2 y)).val / B = (πFn blks (s1Fn b2 x)).val / B then (1 : ℝ) else 0
    (B : ℝ) / (K : ℝ) - 1 / (K : ℝ) - 1 / (K : ℝ) ^ 3 ≤ E ∧
      E ≤ (if s1Fn b2 y = s1Fn b2 x then (1 : ℝ) else 0) +
        ((B : ℝ) / (K : ℝ) + 1 / (K : ℝ) ^ 3) := by
  have : Nonempty Bot := (hh₀ ⟨0, by decide⟩).nonempty
  have : Nonempty (NRBlockSeed Bot Bot Bot) :=
    ⟨⟨Classical.arbitrary Bot, Classical.arbitrary Bot, Classical.arbitrary Bot⟩⟩
  intro K B s1Fn πFn E
  dsimp only [E]
  have hK_pos_r : (0 : ℝ) < K := by positivity
  by_cases heq_s1 : s1Fn b2 y = s1Fn b2 x
  · simp only [heq_s1, ↓reduceIte, Fintype.expect_const]
    have hBK1 : (B : ℝ) / (K : ℝ) ≤ 1 := by
      dsimp only [B, K]
      exact (div_le_one hK_pos_r).mpr (by exact_mod_cast Nat.pow_le_pow_right two_pos hbExp_le)
    refine ⟨?_, ?_⟩
    · linarith [hBK1, div_pos (by norm_num : (0 : ℝ) < 1) hK_pos_r,
        div_pos (by norm_num : (0 : ℝ) < 1) (pow_pos hK_pos_r 3)]
    · linarith [show (0 : ℝ) ≤ (B : ℝ) / (K : ℝ) + 1 / (K : ℝ) ^ 3 by positivity]
  · simp only [heq_s1, ↓reduceIte, zero_add]
    rw [Fintype.expect_boole]
    have hbd := bot_nr_pair_bounds hell hbExp_le h₀ h₁ h₂ hh₀ hh₁ hh₂ (s1Fn b2 y) (s1Fn b2 x)
      heq_s1
    simpa only [B, K, s1Fn, πFn] using hbd

private theorem bot_p_y_bounds {Bot α X₂ : Type*} [Fintype Bot] [DecidableEq α]
    {ell bExp : ℕ} (hell : 65 ≤ ell) (hbExp_le : bExp ≤ 6 * ell) {S : Finset α} {x : α}
    (hx : x ∉ S) (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ (6 * ell)))
    (hinj_pair : ∀ a ∈ insert x S, ∀ b ∈ insert x S,
      inPreOf a = inPreOf b → uSlotOf a = uSlotOf b → a = b)
    (h2 : Bot → X₂ → Fin (2 ^ (6 * ell))) (hh2 : IsKWiseIndependentHash 3 h2)
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hh₀ : ∀ r, IsKWiseIndependentHash 3 (h₀ r)) (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r))
    (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r)) {y : α} (hy : y ∈ S) :
    let K : ℕ := 2 ^ (6 * ell)
    let B : ℕ := 2 ^ bExp
    let s1Fn := botS1Fn (6 * ell) inPreOf uSlotOf h2
    let πFn := botPiFn (6 * ell) h₀ h₁ h₂
    let p_y : ℝ := 𝔼 p12 : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot),
      if (πFn p12.2 (s1Fn p12.1 y)).val / B = (πFn p12.2 (s1Fn p12.1 x)).val / B then (1 : ℝ)
      else 0
    (B : ℝ) / (K : ℝ) - 1 / (K : ℝ) - 1 / (K : ℝ) ^ 3 ≤ p_y ∧
      p_y ≤ ((B : ℝ) + 1) / (K : ℝ) + 1 / (K : ℝ) ^ 3 := by
  classical
  have hBot := hh2.nonempty
  have : Nonempty (NRBlockSeed Bot Bot Bot) := ⟨⟨hBot.some, hBot.some, hBot.some⟩⟩
  intro K B s1Fn πFn p_y
  dsimp only [p_y]
  rw [Fintype.expect_prod_type]
  refine ⟨(Fintype.expect_const _).symm.le.trans (Finset.expect_le_expect fun b2 _ =>
      (bot_p_y_b2_bounds hell hbExp_le inPreOf uSlotOf h2 h₀ h₁ h₂ hh₀ hh₁ hh₂ x y b2).1),
    (Finset.expect_le_expect fun b2 _ =>
      (bot_p_y_b2_bounds hell hbExp_le inPreOf uSlotOf h2 h₀ h₁ h₂ hh₀ hh₁ hh₂ x y b2).2).trans
      ?_⟩
  rw [Finset.expect_add_distrib, Fintype.expect_const, Fintype.expect_boole]
  have hcoll_raw := bot_s1_coll_le inPreOf uSlotOf hinj_pair h2 hh2
    (Finset.mem_insert_of_mem hy) (Finset.mem_insert_self x S) (fun h => hx (h ▸ hy))
  have hcoll : (dens ({i : Bot | s1Fn i y = s1Fn i x} : Finset Bot) : ℝ) ≤
      1 / (2 ^ (6 * ell) : ℝ) := by
    convert hcoll_raw
  dsimp only [K, B, s1Fn] at hcoll ⊢
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  have hsplit : ((2 : ℝ) ^ bExp + 1) / (2 : ℝ) ^ (6 * ell) =
      (2 : ℝ) ^ bExp / (2 : ℝ) ^ (6 * ell) + 1 / (2 : ℝ) ^ (6 * ell) := by ring
  linarith [hcoll, hsplit]

private theorem bot_p_pair_pt_coll {Bot α X₂ : Type*} [Fintype Bot] {ell bExp : ℕ}
    (hell : 65 ≤ ell) (hbExp_le : bExp ≤ 6 * ell) (inPreOf : α → X₂)
    (uSlotOf : α → Fin (2 ^ (6 * ell))) (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hh₀ : ∀ r, IsKWiseIndependentHash 3 (h₀ r)) (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r))
    (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r)) (x y₁ y₂ : α) (b2 : Bot)
    (hnot_all : ¬ (botS1Fn (6 * ell) inPreOf uSlotOf h2 b2 y₁ =
        botS1Fn (6 * ell) inPreOf uSlotOf h2 b2 x ∧
      botS1Fn (6 * ell) inPreOf uSlotOf h2 b2 y₂ = botS1Fn (6 * ell) inPreOf uSlotOf h2 b2 x)) :
    let K : ℕ := 2 ^ (6 * ell)
    let B : ℕ := 2 ^ bExp
    let s1Fn := botS1Fn (6 * ell) inPreOf uSlotOf h2
    let πFn := botPiFn (6 * ell) h₀ h₁ h₂
    (𝔼 blks : Fin 7 → NRBlockSeed Bot Bot Bot,
      if (πFn blks (s1Fn b2 y₁)).val / B = (πFn blks (s1Fn b2 x)).val / B ∧
         (πFn blks (s1Fn b2 y₂)).val / B = (πFn blks (s1Fn b2 x)).val / B then (1 : ℝ) else 0) ≤
      (B : ℝ) / (K : ℝ) + 1 / (K : ℝ) ^ 3 := by
  have : Nonempty Bot := (hh₀ ⟨0, by decide⟩).nonempty
  have : Nonempty (NRBlockSeed Bot Bot Bot) :=
    ⟨⟨Classical.arbitrary Bot, Classical.arbitrary Bot, Classical.arbitrary Bot⟩⟩
  intro K B s1Fn πFn
  let cSlot : Fin K := if s1Fn b2 y₁ ≠ s1Fn b2 x then s1Fn b2 y₁ else s1Fn b2 y₂
  have hc_ne : cSlot ≠ s1Fn b2 x := by
    dsimp only [cSlot]
    split_ifs with hne1
    · exact hne1
    · push Not at hne1
      exact fun heq2 => hnot_all ⟨hne1, heq2⟩
  refine (Finset.expect_le_expect (g := fun blks =>
      if (πFn blks cSlot).val / B = (πFn blks (s1Fn b2 x)).val / B then (1 : ℝ)
      else 0) fun blks _ => ?_).trans ?_
  · split_ifs with hboth hc_ok
    · exact le_rfl
    · exfalso
      apply hc_ok
      dsimp only [cSlot]
      split_ifs
      · exact hboth.1
      · exact hboth.2
    · norm_num
    · exact le_rfl
  · rw [Fintype.expect_boole]
    have hbd := bot_nr_pair_bounds hell hbExp_le h₀ h₁ h₂ hh₀ hh₁ hh₂ cSlot (s1Fn b2 x) hc_ne
    simpa only [B, K, s1Fn, πFn] using hbd.2

private theorem bot_p_pair_pt_ind_ge1 {a b c : Prop} [Decidable a] [Decidable b] [Decidable c]
    (h : a ∨ b ∨ c) :
    (1 : ℝ) ≤ (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by
  rcases h with ha | hb | hc
  · simp only [ha, ↓reduceIte]
    split_ifs <;> norm_num
  · simp only [hb, ↓reduceIte]
    split_ifs <;> norm_num
  · simp only [hc, ↓reduceIte]
    split_ifs <;> norm_num

private theorem bot_p_pair_pt_b2 {Bot α X₂ : Type*} [Fintype Bot] {ell bExp : ℕ}
    (hell : 65 ≤ ell) (hbExp_le : bExp ≤ 6 * ell) (inPreOf : α → X₂)
    (uSlotOf : α → Fin (2 ^ (6 * ell))) (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hh₀ : ∀ r, IsKWiseIndependentHash 3 (h₀ r)) (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r))
    (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r)) (x y₁ y₂ : α) (b2 : Bot) :
    let K : ℕ := 2 ^ (6 * ell)
    let B : ℕ := 2 ^ bExp
    let s1Fn := botS1Fn (6 * ell) inPreOf uSlotOf h2
    let πFn := botPiFn (6 * ell) h₀ h₁ h₂
    (𝔼 blks : Fin 7 → NRBlockSeed Bot Bot Bot,
      if (πFn blks (s1Fn b2 y₁)).val / B = (πFn blks (s1Fn b2 x)).val / B ∧
         (πFn blks (s1Fn b2 y₂)).val / B = (πFn blks (s1Fn b2 x)).val / B then (1 : ℝ) else 0) ≤
      (if s1Fn b2 y₁ = s1Fn b2 x ∧ s1Fn b2 y₂ = s1Fn b2 x then 1 else 0) +
      ((B : ℝ) / (K : ℝ) + 1 / (K : ℝ) ^ 3) *
        ((if s1Fn b2 y₁ = s1Fn b2 x then 1 else 0) + (if s1Fn b2 y₂ = s1Fn b2 x then 1 else 0) +
         (if s1Fn b2 y₁ = s1Fn b2 y₂ then 1 else 0)) +
      (((B : ℝ) / (K : ℝ)) ^ 2 + 1 / (K : ℝ) ^ 3) := by
  have : Nonempty Bot := (hh₀ ⟨0, by decide⟩).nonempty
  have : Nonempty (NRBlockSeed Bot Bot Bot) :=
    ⟨⟨Classical.arbitrary Bot, Classical.arbitrary Bot, Classical.arbitrary Bot⟩⟩
  intro K B s1Fn πFn
  have hub_prob : (0 : ℝ) ≤ (B : ℝ) / (K : ℝ) + 1 / (K : ℝ) ^ 3 := by positivity
  have hub_tri : (0 : ℝ) ≤ ((B : ℝ) / (K : ℝ)) ^ 2 + 1 / (K : ℝ) ^ 3 := by positivity
  by_cases hall : s1Fn b2 y₁ = s1Fn b2 x ∧ s1Fn b2 y₂ = s1Fn b2 x
  · simp only [hall.1, hall.2, and_self, ↓reduceIte, Fintype.expect_const]
    have hsum_ind : (0 : ℝ) ≤ 1 + 1 + (if s1Fn b2 y₁ = s1Fn b2 y₂ then 1 else 0) := by
      split_ifs <;> norm_num
    nlinarith [mul_nonneg hub_prob hsum_ind, hub_tri]
  · simp only [hall, ↓reduceIte, zero_add]
    by_cases hany : s1Fn b2 y₁ = s1Fn b2 x ∨ s1Fn b2 y₂ = s1Fn b2 x ∨ s1Fn b2 y₁ = s1Fn b2 y₂
    · have hind_ge1 := bot_p_pair_pt_ind_ge1 hany
      have hle_c := bot_p_pair_pt_coll hell hbExp_le inPreOf uSlotOf h2 h₀ h₁ h₂ hh₀ hh₁ hh₂
        x y₁ y₂ b2 hall
      nlinarith [hle_c, hind_ge1, hub_prob, hub_tri]
    · push Not at hany
      obtain ⟨hne1x, hne2x, hne12_s1⟩ := hany
      simp only [hne1x, hne2x, hne12_s1, ↓reduceIte, add_zero, mul_zero, zero_add]
      rw [Fintype.expect_boole]
      exact bot_nr_triple_le hell hbExp_le h₀ h₁ h₂ hh₀ hh₁ hh₂
        (s1Fn b2 x) (s1Fn b2 y₁) (s1Fn b2 y₂) hne1x.symm hne2x.symm hne12_s1

private theorem bot_p_pair_small_le {B K : ℕ} (hB64 : 64 ≤ B) (hBK : B ≤ K) :
    1 / (K : ℝ) ^ 2 + 1 / (K : ℝ) ^ 3 + 3 / (K : ℝ) ^ 4 ≤ (B : ℝ) / (K : ℝ) ^ 2 := by
  have hK64 : 64 ≤ K := hB64.trans hBK
  have hK_pos_r : (0 : ℝ) < K := by positivity
  have hK4_pos : (0 : ℝ) < (K : ℝ) ^ 4 := pow_pos hK_pos_r 4
  have hB64_r : (64 : ℝ) ≤ B := by exact_mod_cast hB64
  have hK64_r : (64 : ℝ) ≤ K := by exact_mod_cast hK64
  rw [show 1 / (K : ℝ) ^ 2 + 1 / (K : ℝ) ^ 3 + 3 / (K : ℝ) ^ 4 =
      ((K : ℝ) ^ 2 + (K : ℝ) + 3) / (K : ℝ) ^ 4 by field_simp [hK_pos_r.ne'],
    show (B : ℝ) / (K : ℝ) ^ 2 = ((B : ℝ) * (K : ℝ) ^ 2) / (K : ℝ) ^ 4 by
      field_simp [hK_pos_r.ne']]
  exact div_le_div_of_nonneg_right (by nlinarith) hK4_pos.le

private theorem bot_p_pair_arith {bExp ell : ℕ} {a b c d : ℝ}
    (ha : a ≤ 1 / (2 : ℝ) ^ (6 * ell)) (hb : b ≤ 1 / (2 : ℝ) ^ (6 * ell))
    (hc : c ≤ 1 / (2 : ℝ) ^ (6 * ell)) (hd : d ≤ 1 / ((2 : ℝ) ^ (6 * ell)) ^ 2)
    (hsmall : 1 / ((2 : ℝ) ^ (6 * ell)) ^ 2 + 1 / ((2 : ℝ) ^ (6 * ell)) ^ 3 +
      3 / ((2 : ℝ) ^ (6 * ell)) ^ 4 ≤ (2 : ℝ) ^ bExp / ((2 : ℝ) ^ (6 * ell)) ^ 2) :
    d + ((2 : ℝ) ^ bExp / (2 : ℝ) ^ (6 * ell) + 1 / ((2 : ℝ) ^ (6 * ell)) ^ 3) * (a + b + c) +
      (((2 : ℝ) ^ bExp / (2 : ℝ) ^ (6 * ell)) ^ 2 + 1 / ((2 : ℝ) ^ (6 * ell)) ^ 3) ≤
      ((2 : ℝ) ^ bExp / (2 : ℝ) ^ (6 * ell)) ^ 2 +
        4 * (2 : ℝ) ^ bExp / ((2 : ℝ) ^ (6 * ell)) ^ 2 := by
  have hk0 : (2 : ℝ) ^ (6 * ell) ≠ 0 := by positivity
  have hsum : a + b + c ≤ 3 / (2 : ℝ) ^ (6 * ell) := by
    have hs : (1 : ℝ) / (2 : ℝ) ^ (6 * ell) + 1 / (2 : ℝ) ^ (6 * ell) +
        1 / (2 : ℝ) ^ (6 * ell) = 3 / (2 : ℝ) ^ (6 * ell) := by ring
    linarith
  have hmeq : ((2 : ℝ) ^ bExp / (2 : ℝ) ^ (6 * ell) + 1 / ((2 : ℝ) ^ (6 * ell)) ^ 3) *
      (3 / (2 : ℝ) ^ (6 * ell)) =
      3 * (2 : ℝ) ^ bExp / ((2 : ℝ) ^ (6 * ell)) ^ 2 + 3 / ((2 : ℝ) ^ (6 * ell)) ^ 4 := by
    field_simp [hk0]
  have hmul := (mul_le_mul_of_nonneg_left hsum (by positivity :
    0 ≤ (2 : ℝ) ^ bExp / (2 : ℝ) ^ (6 * ell) + 1 / ((2 : ℝ) ^ (6 * ell)) ^ 3)).trans_eq hmeq
  have h4B : 3 * (2 : ℝ) ^ bExp / ((2 : ℝ) ^ (6 * ell)) ^ 2 +
      (2 : ℝ) ^ bExp / ((2 : ℝ) ^ (6 * ell)) ^ 2 =
      4 * (2 : ℝ) ^ bExp / ((2 : ℝ) ^ (6 * ell)) ^ 2 := by ring
  linarith

private theorem bot_p_pair_le {Bot α X₂ : Type*} [Fintype Bot] [DecidableEq α]
    {ell bExp : ℕ} (hell : 65 ≤ ell) (hbExp_le : bExp ≤ 6 * ell) (hB64 : 64 ≤ 2 ^ bExp)
    {S : Finset α} {x : α} (hx : x ∉ S) (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ (6 * ell)))
    (hinj_pair : ∀ a ∈ insert x S, ∀ b ∈ insert x S,
      inPreOf a = inPreOf b → uSlotOf a = uSlotOf b → a = b)
    (h2 : Bot → X₂ → Fin (2 ^ (6 * ell))) (hh2 : IsKWiseIndependentHash 3 h2)
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hh₀ : ∀ r, IsKWiseIndependentHash 3 (h₀ r)) (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r))
    (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r))
    {y₁ y₂ : α} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) (hne12 : y₁ ≠ y₂) :
    let K : ℕ := 2 ^ (6 * ell)
    let B : ℕ := 2 ^ bExp
    let s1Fn := botS1Fn (6 * ell) inPreOf uSlotOf h2
    let πFn := botPiFn (6 * ell) h₀ h₁ h₂
    (𝔼 p12 : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot),
      if (πFn p12.2 (s1Fn p12.1 y₁)).val / B = (πFn p12.2 (s1Fn p12.1 x)).val / B ∧
         (πFn p12.2 (s1Fn p12.1 y₂)).val / B = (πFn p12.2 (s1Fn p12.1 x)).val / B then (1 : ℝ)
      else 0) ≤ ((B : ℝ) / (K : ℝ)) ^ 2 + 4 * (B : ℝ) / (K : ℝ) ^ 2 := by
  have hBot := hh2.nonempty
  have : Nonempty (NRBlockSeed Bot Bot Bot) := ⟨⟨hBot.some, hBot.some, hBot.some⟩⟩
  intro K B s1Fn πFn
  rw [Fintype.expect_prod_type]
  refine (Finset.expect_le_expect fun b2 _ =>
    bot_p_pair_pt_b2 hell hbExp_le inPreOf uSlotOf h2 h₀ h₁ h₂ hh₀ hh₁ hh₂ x y₁ y₂ b2).trans ?_
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Fintype.expect_const,
    ← Finset.mul_expect, Finset.expect_add_distrib, Finset.expect_add_distrib,
    Fintype.expect_boole, Fintype.expect_boole, Fintype.expect_boole, Fintype.expect_boole]
  have hsmall := bot_p_pair_small_le hB64 (Nat.pow_le_pow_right two_pos hbExp_le)
  dsimp only [K, B, s1Fn] at hsmall ⊢
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hsmall ⊢
  have h1 : (dens {i : Bot | botS1Fn (6 * ell) inPreOf uSlotOf h2 i y₁ =
      botS1Fn (6 * ell) inPreOf uSlotOf h2 i x} : ℝ) ≤ 1 / (2 : ℝ) ^ (6 * ell) := by
    convert bot_s1_coll_le inPreOf uSlotOf hinj_pair h2 hh2 (Finset.mem_insert_of_mem hy₁)
      (Finset.mem_insert_self x S) (fun h => hx (h ▸ hy₁))
  have h2' : (dens {i : Bot | botS1Fn (6 * ell) inPreOf uSlotOf h2 i y₂ =
      botS1Fn (6 * ell) inPreOf uSlotOf h2 i x} : ℝ) ≤ 1 / (2 : ℝ) ^ (6 * ell) := by
    convert bot_s1_coll_le inPreOf uSlotOf hinj_pair h2 hh2 (Finset.mem_insert_of_mem hy₂)
      (Finset.mem_insert_self x S) (fun h => hx (h ▸ hy₂))
  have h3 : (dens {i : Bot | botS1Fn (6 * ell) inPreOf uSlotOf h2 i y₁ =
      botS1Fn (6 * ell) inPreOf uSlotOf h2 i y₂} : ℝ) ≤ 1 / (2 : ℝ) ^ (6 * ell) := by
    convert bot_s1_coll_le inPreOf uSlotOf hinj_pair h2 hh2 (Finset.mem_insert_of_mem hy₁)
      (Finset.mem_insert_of_mem hy₂) hne12
  refine bot_p_pair_arith h1 h2' h3 ?_ hsmall
  convert bot_s1_allEq_le hx inPreOf uSlotOf hinj_pair h2 hh2 hy₁ hy₂ hne12

private theorem bot_cap_one_eq {Bot α X₂₄ : Type*} [Fintype Bot] [Nonempty Bot]
    {capBits capExp : ℕ} (hce_le : capExp ≤ capBits) (capArgOf : α → X₂₄)
    (hCap : Bot → X₂₄ → Fin (2 ^ capBits)) (hhCap : IsKWiseIndependentHash 3 hCap) (y : α) :
    (𝔼 b24 : Bot, if (hCap b24 (capArgOf y)).val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0) =
      1 - 1 / (2 ^ capExp : ℝ) := by
  classical
  have h1 := (hhCap.mono (by decide : 1 ≤ 3)).expect_prod (T := {capArgOf y}) (by simp)
    (fun _ cVal => if cVal.val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0)
  simp only [Finset.prod_singleton] at h1
  rw [h1]
  have hcompl (cVal : Fin (2 ^ capBits)) :
      (if cVal.val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0) =
        1 - if cVal.val % 2 ^ capExp = 0 then 1 else 0 := by
    by_cases hc : cVal.val % 2 ^ capExp = 0
    · simp [hc]
    · simp [hc]
  simp_rw [hcompl, Finset.expect_sub_distrib, Fintype.expect_const]
  have : Nonempty (Fin (2 ^ (capBits - capExp))) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  let eqvCap := (finCongr (show 2 ^ capBits =
      2 ^ (capExp + (capBits - capExp)) by rw [Nat.add_sub_cancel' hce_le])).trans
    (dyadicSplitEquiv capExp (capBits - capExp))
  rw [Fintype.expect_equiv eqvCap _
      (fun p : Fin (2 ^ capExp) × Fin (2 ^ (capBits - capExp)) =>
        if p.1 = ⟨0, Nat.two_pow_pos _⟩ then (1 : ℝ) else 0)
      (fun cVal => by simp [eqvCap, Fin.ext_iff]),
    Fintype.expect_comp_fst (fun a : Fin (2 ^ capExp) =>
      if a = ⟨0, Nat.two_pow_pos _⟩ then (1 : ℝ) else 0),
    Fintype.expect_ite_eq']
  simp

private theorem bot_cap_two_eq {Bot α X₂₄ : Type*} [Fintype Bot] [Nonempty Bot]
    {capBits capExp : ℕ} (hce_le : capExp ≤ capBits) {S : Finset α} {x : α}
    (capArgOf : α → X₂₄) (hinj_cap : Set.InjOn capArgOf (insert x S : Set α))
    (hCap : Bot → X₂₄ → Fin (2 ^ capBits)) (hhCap : IsKWiseIndependentHash 3 hCap)
    {y₁ y₂ : α} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) (hne12 : y₁ ≠ y₂) :
    (𝔼 b24 : Bot, if (hCap b24 (capArgOf y₁)).val % 2 ^ capExp ≠ 0 ∧
        (hCap b24 (capArgOf y₂)).val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0) =
      (1 - 1 / (2 ^ capExp : ℝ)) ^ 2 := by
  classical
  have hc_ne : capArgOf y₁ ≠ capArgOf y₂ := fun h =>
    hne12 (hinj_cap (Set.mem_insert_of_mem x (Finset.mem_coe.mpr hy₁))
      (Set.mem_insert_of_mem x (Finset.mem_coe.mpr hy₂)) h)
  have hpt (b24 : Bot) :
      (if (hCap b24 (capArgOf y₁)).val % 2 ^ capExp ≠ 0 ∧
          (hCap b24 (capArgOf y₂)).val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0) =
        (if (hCap b24 (capArgOf y₁)).val % 2 ^ capExp ≠ 0 then 1 else 0) *
        (if (hCap b24 (capArgOf y₂)).val % 2 ^ capExp ≠ 0 then 1 else 0) := by
    by_cases c1 : (hCap b24 (capArgOf y₁)).val % 2 ^ capExp ≠ 0 <;>
      by_cases c2 : (hCap b24 (capArgOf y₂)).val % 2 ^ capExp ≠ 0 <;> simp [c1, c2]
  simp_rw [hpt]
  have h2w := (hhCap.mono (by decide : 2 ≤ 3)).expect_prod (T := {capArgOf y₁, capArgOf y₂})
    (by rw [Finset.card_pair hc_ne])
    (fun _ cVal => if cVal.val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0)
  simp only [Finset.prod_pair hc_ne] at h2w
  rw [h2w]
  have h1 := (hhCap.mono (by decide : 1 ≤ 3)).expect_prod (T := {capArgOf y₁}) (by simp)
    (fun _ cVal => if cVal.val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0)
  simp only [Finset.prod_singleton] at h1
  rw [← h1, bot_cap_one_eq hce_le capArgOf hCap hhCap y₁, sq]

private def botZInd {Bot α X₂ X₂₄ : Type*} (ell k' capExp bExp : ℕ)
    (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ (6 * ell))) (capArgOf : α → X₂₄) (x : α)
    (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hCap : Bot → X₂₄ → Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits))
    (y : α) (p : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot) × Bot) : ℝ :=
  if (botPiFn (6 * ell) h₀ h₁ h₂ p.2.1 (botS1Fn (6 * ell) inPreOf uSlotOf h2 p.1 y)).val /
        2 ^ bExp =
      (botPiFn (6 * ell) h₀ h₁ h₂ p.2.1 (botS1Fn (6 * ell) inPreOf uSlotOf h2 p.1 x)).val /
        2 ^ bExp ∧
      (hCap p.2.2 (capArgOf y)).val % 2 ^ capExp ≠ 0 then 1 else 0

private theorem bot_exp_Z_eq {Bot α X₂ X₂₄ : Type*} [Fintype Bot] [Nonempty Bot]
    (ell k' capExp bExp : ℕ)
    (hce_le : capExp ≤ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits)
    (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ (6 * ell))) (capArgOf : α → X₂₄) (x : α)
    (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hCap : Bot → X₂₄ → Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits))
    (hhCap : IsKWiseIndependentHash 3 hCap) (y : α) :
    (𝔼 p : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot) × Bot,
      botZInd ell k' capExp bExp inPreOf uSlotOf capArgOf x h2 h₀ h₁ h₂ hCap y p) =
      (1 - 1 / (2 ^ capExp : ℝ)) *
        𝔼 p12 : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot),
          if (botPiFn (6 * ell) h₀ h₁ h₂ p12.2
              (botS1Fn (6 * ell) inPreOf uSlotOf h2 p12.1 y)).val / 2 ^ bExp =
            (botPiFn (6 * ell) h₀ h₁ h₂ p12.2
              (botS1Fn (6 * ell) inPreOf uSlotOf h2 p12.1 x)).val / 2 ^ bExp then (1 : ℝ)
          else 0 := by
  have : Nonempty (NRBlockSeed Bot Bot Bot) :=
    ⟨⟨Classical.arbitrary Bot, Classical.arbitrary Bot, Classical.arbitrary Bot⟩⟩
  have hpt (p : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot) × Bot) :
      botZInd ell k' capExp bExp inPreOf uSlotOf capArgOf x h2 h₀ h₁ h₂ hCap y p =
        (if (botPiFn (6 * ell) h₀ h₁ h₂ p.2.1
            (botS1Fn (6 * ell) inPreOf uSlotOf h2 p.1 y)).val / 2 ^ bExp =
          (botPiFn (6 * ell) h₀ h₁ h₂ p.2.1
            (botS1Fn (6 * ell) inPreOf uSlotOf h2 p.1 x)).val / 2 ^ bExp then (1 : ℝ) else 0) *
        (if (hCap p.2.2 (capArgOf y)).val % 2 ^ capExp ≠ 0 then 1 else 0) := by
    dsimp only [botZInd]
    split_ifs <;> simp_all
  rw [Fintype.expect_equiv (Equiv.prodAssoc _ _ _).symm _ (fun q =>
      (if (botPiFn (6 * ell) h₀ h₁ h₂ q.1.2
          (botS1Fn (6 * ell) inPreOf uSlotOf h2 q.1.1 y)).val / 2 ^ bExp =
        (botPiFn (6 * ell) h₀ h₁ h₂ q.1.2
          (botS1Fn (6 * ell) inPreOf uSlotOf h2 q.1.1 x)).val / 2 ^ bExp then (1 : ℝ) else 0) *
      (if (hCap q.2 (capArgOf y)).val % 2 ^ capExp ≠ 0 then 1 else 0)) hpt,
    Fintype.expect_prod_type]
  have hinner (q : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot)) :
      (𝔼 b24 : Bot,
        (if (botPiFn (6 * ell) h₀ h₁ h₂ q.2
            (botS1Fn (6 * ell) inPreOf uSlotOf h2 q.1 y)).val / 2 ^ bExp =
          (botPiFn (6 * ell) h₀ h₁ h₂ q.2
            (botS1Fn (6 * ell) inPreOf uSlotOf h2 q.1 x)).val / 2 ^ bExp then (1 : ℝ) else 0) *
        (if (hCap b24 (capArgOf y)).val % 2 ^ capExp ≠ 0 then 1 else 0)) =
      (1 - 1 / (2 ^ capExp : ℝ)) * (if (botPiFn (6 * ell) h₀ h₁ h₂ q.2
          (botS1Fn (6 * ell) inPreOf uSlotOf h2 q.1 y)).val / 2 ^ bExp =
        (botPiFn (6 * ell) h₀ h₁ h₂ q.2
          (botS1Fn (6 * ell) inPreOf uSlotOf h2 q.1 x)).val / 2 ^ bExp then (1 : ℝ) else 0) := by
    rw [← Finset.mul_expect, bot_cap_one_eq hce_le capArgOf hCap hhCap y, mul_comm]
  simp_rw [hinner, ← Finset.mul_expect]

private def botS1PairInd {Bot α X₂ : Type*} (ell bExp : ℕ) (inPreOf : α → X₂)
    (uSlotOf : α → Fin (2 ^ (6 * ell))) (x y₁ y₂ : α) (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (b2 : Bot) (blks : Fin 7 → NRBlockSeed Bot Bot Bot) : ℝ :=
  if (botPiFn (6 * ell) h₀ h₁ h₂ blks (botS1Fn (6 * ell) inPreOf uSlotOf h2 b2 y₁)).val /
        2 ^ bExp =
      (botPiFn (6 * ell) h₀ h₁ h₂ blks (botS1Fn (6 * ell) inPreOf uSlotOf h2 b2 x)).val /
        2 ^ bExp ∧
      (botPiFn (6 * ell) h₀ h₁ h₂ blks (botS1Fn (6 * ell) inPreOf uSlotOf h2 b2 y₂)).val /
        2 ^ bExp =
      (botPiFn (6 * ell) h₀ h₁ h₂ blks (botS1Fn (6 * ell) inPreOf uSlotOf h2 b2 x)).val /
        2 ^ bExp then 1 else 0

private theorem botZInd_pair_split {Bot α X₂ X₂₄ : Type*}
    (ell k' capExp bExp : ℕ) (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ (6 * ell)))
    (capArgOf : α → X₂₄) (x : α) (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hCap : Bot → X₂₄ → Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits))
    (y₁ y₂ : α) (p : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot) × Bot) :
    botZInd ell k' capExp bExp inPreOf uSlotOf capArgOf x h2 h₀ h₁ h₂ hCap y₁ p *
    botZInd ell k' capExp bExp inPreOf uSlotOf capArgOf x h2 h₀ h₁ h₂ hCap y₂ p =
      (if (hCap p.2.2 (capArgOf y₁)).val % 2 ^ capExp ≠ 0 ∧
          (hCap p.2.2 (capArgOf y₂)).val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0) *
      botS1PairInd ell bExp inPreOf uSlotOf x y₁ y₂ h2 h₀ h₁ h₂ p.1 p.2.1 := by
  dsimp only [botZInd, botS1PairInd]
  split_ifs <;> simp_all

private theorem bot_exp_Z_pair_eq {Bot α X₂ X₂₄ : Type*} [Fintype Bot] [Nonempty Bot]
    (ell k' capExp bExp : ℕ)
    (hce_le : capExp ≤ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits)
    {S : Finset α} (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ (6 * ell)))
    (capArgOf : α → X₂₄) {x : α} (hinj_cap : Set.InjOn capArgOf (insert x S : Set α))
    (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hCap : Bot → X₂₄ → Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits))
    (hhCap : IsKWiseIndependentHash 3 hCap)
    {y₁ y₂ : α} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) (hne12 : y₁ ≠ y₂) :
    (𝔼 p : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot) × Bot,
      botZInd ell k' capExp bExp inPreOf uSlotOf capArgOf x h2 h₀ h₁ h₂ hCap y₁ p *
      botZInd ell k' capExp bExp inPreOf uSlotOf capArgOf x h2 h₀ h₁ h₂ hCap y₂ p) =
      (1 - 1 / (2 ^ capExp : ℝ)) ^ 2 *
        𝔼 p12 : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot),
          if (botPiFn (6 * ell) h₀ h₁ h₂ p12.2
              (botS1Fn (6 * ell) inPreOf uSlotOf h2 p12.1 y₁)).val / 2 ^ bExp =
            (botPiFn (6 * ell) h₀ h₁ h₂ p12.2
              (botS1Fn (6 * ell) inPreOf uSlotOf h2 p12.1 x)).val / 2 ^ bExp ∧
            (botPiFn (6 * ell) h₀ h₁ h₂ p12.2
              (botS1Fn (6 * ell) inPreOf uSlotOf h2 p12.1 y₂)).val / 2 ^ bExp =
            (botPiFn (6 * ell) h₀ h₁ h₂ p12.2
              (botS1Fn (6 * ell) inPreOf uSlotOf h2 p12.1 x)).val / 2 ^ bExp then (1 : ℝ)
          else 0 := by
  have : Nonempty (NRBlockSeed Bot Bot Bot) :=
    ⟨⟨Classical.arbitrary Bot, Classical.arbitrary Bot, Classical.arbitrary Bot⟩⟩
  rw [Fintype.expect_equiv (Equiv.prodAssoc _ _ _).symm _ (fun q =>
      (if (hCap q.2 (capArgOf y₁)).val % 2 ^ capExp ≠ 0 ∧
          (hCap q.2 (capArgOf y₂)).val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0) *
      botS1PairInd ell bExp inPreOf uSlotOf x y₁ y₂ h2 h₀ h₁ h₂ q.1.1 q.1.2)
    (fun p => botZInd_pair_split ell k' capExp bExp inPreOf uSlotOf capArgOf x h2 h₀ h₁ h₂ hCap
      y₁ y₂ p),
    Fintype.expect_prod_type]
  have hinner (q : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot)) :
      (𝔼 b24 : Bot,
        (if (hCap b24 (capArgOf y₁)).val % 2 ^ capExp ≠ 0 ∧
            (hCap b24 (capArgOf y₂)).val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0) *
        botS1PairInd ell bExp inPreOf uSlotOf x y₁ y₂ h2 h₀ h₁ h₂ q.1 q.2) =
      (1 - 1 / (2 ^ capExp : ℝ)) ^ 2 *
        botS1PairInd ell bExp inPreOf uSlotOf x y₁ y₂ h2 h₀ h₁ h₂ q.1 q.2 := by
    rw [← Finset.expect_mul, bot_cap_two_eq hce_le capArgOf hinj_cap hCap hhCap hy₁ hy₂ hne12]
  simp_rw [hinner, ← Finset.mul_expect]
  rfl

private theorem bot_binLoad_eq_X_sum {Bot α X₂ X₂₄ : Type*}
    (ell k' : ℕ) (S : Finset α) (x : α)
    (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ (6 * ell))) (capArgOf : α → X₂₄)
    (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hCap : Bot → X₂₄ → Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits))
    (i : Fin (BallsToSlots.KickTree.standardParams (6 * ell) k').depth) (θ : Fin 23 → Bot) :
    let P := BallsToSlots.KickTree.standardParams (6 * ell) k'
    let hFull := botCubbyHash ell k' inPreOf uSlotOf capArgOf h2 h₀ h₁ h₂ hCap
    (P.binLoad (hFull θ) S (hFull θ x) i.succ : ℝ) =
      ∑ y ∈ S, botZInd ell k' (P.capExp i) (P.binExp i.succ)
        inPreOf uSlotOf capArgOf x h2 h₀ h₁ h₂ hCap y (bot23Equiv Bot θ) := by
  intro P hFull
  unfold BallsToSlots.KickTree.Params.binLoad
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine Finset.sum_congr rfl fun y _ => if_congr ?_ rfl rfl
  rcases h_eq : bot23Equiv Bot θ with ⟨b2, blks, b24⟩
  have hslot_eq (a : α) : P.preferredSlot (hFull θ a) = botPiFn (6 * ell) h₀ h₁ h₂ blks
      (botS1Fn (6 * ell) inPreOf uSlotOf h2 b2 a) := by
    dsimp only [hFull, botCubbyHash, P, BallsToSlots.KickTree.Params.preferredSlot]
    rw [Equiv.apply_symm_apply, h_eq]
    rfl
  have hcap_iff (a : α) : i.succ ≤ P.depthCap (hFull θ a) ↔
      (hCap b24 (capArgOf a)).val % 2 ^ P.capExp i ≠ 0 := by
    rw [← not_lt, ← Fin.val_fin_lt, Fin.val_succ, P.depthCap_lt_succ_iff]
    dsimp only [hFull, botCubbyHash, P, BallsToSlots.KickTree.Params.capHash]
    rw [Equiv.apply_symm_apply, h_eq]
  dsimp only [BallsToSlots.KickTree.Params.InBin, botZInd]
  rw [show P.binSize i.succ = 2 ^ P.binExp i.succ from rfl, hslot_eq y, hslot_eq x, hcap_iff y]
  exact and_congr_left' eq_comm

private theorem bot_sat_dens_eq {Bot α X₂ X₂₄ : Type*} [Fintype Bot]
    (ell k' : ℕ) (S : Finset α) (x : α) (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ (6 * ell)))
    (capArgOf : α → X₂₄) (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hCap : Bot → X₂₄ → Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits))
    (i : Fin (BallsToSlots.KickTree.standardParams (6 * ell) k').depth) :
    let P := BallsToSlots.KickTree.standardParams (6 * ell) k'
    let hFull := botCubbyHash ell k' inPreOf uSlotOf capArgOf h2 h₀ h₁ h₂ hCap
    let Z := botZInd ell k' (P.capExp i) (P.binExp i.succ) inPreOf uSlotOf capArgOf x
      h2 h₀ h₁ h₂ hCap
    (dens ({θ : Fin 23 → Bot | P.binSize i.succ ≤ P.binLoad (hFull θ) S (hFull θ x) i.succ} :
      Finset _) : ℝ) =
      (dens ({p : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot) × Bot |
        (2 ^ P.binExp i.succ : ℝ) ≤ ∑ y ∈ S, Z y p} : Finset _) : ℝ) := by
  classical
  intro P hFull Z
  rw [← Fintype.expect_boole, ← Fintype.expect_boole]
  have hpt (θ : Fin 23 → Bot) :
      (if P.binSize i.succ ≤ P.binLoad (hFull θ) S (hFull θ x) i.succ then (1 : ℝ) else 0) =
        if (2 ^ P.binExp i.succ : ℝ) ≤ ∑ y ∈ S, Z y (bot23Equiv Bot θ) then 1 else 0 := by
    refine if_congr ?_ rfl rfl
    rw [show P.binSize i.succ = 2 ^ P.binExp i.succ from rfl, ← Nat.cast_le (α := ℝ),
      bot_binLoad_eq_X_sum ell k' S x inPreOf uSlotOf capArgOf h2 h₀ h₁ h₂ hCap i θ]
    push_cast
    rfl
  simp_rw [hpt]
  convert Fintype.expect_equiv (bot23Equiv Bot) _
    (fun p => if (2 ^ P.binExp i.succ : ℝ) ≤ ∑ y ∈ S, Z y p then (1 : ℝ) else 0) (fun _ => rfl)

private theorem bot_sat_BQ_ge16 {B Q e_i : ℕ} (hLi_ge1 : 1 ≤ e_i)
    (hQ : Q = 2 ^ (2 * e_i)) (hB : B = 2 ^ (6 * e_i)) :
    (16 : ℝ) ≤ (B : ℝ) / (Q : ℝ) := by
  have hQ_pos : (0 : ℝ) < Q := by
    rw [hQ]
    positivity
  rw [le_div_iff₀ hQ_pos]
  exact_mod_cast (by
    rw [hB, hQ]
    calc 16 * 2 ^ (2 * e_i) = 2 ^ 4 * 2 ^ (2 * e_i) := rfl
      _ ≤ 2 ^ (4 * e_i) * 2 ^ (2 * e_i) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by omega))
      _ = 2 ^ (6 * e_i) := by
          rw [← Nat.pow_add]
          congr 1
          omega)

private theorem bot_sat_dens_rhs_eq (e_i : ℕ) :
    12 * ((2 ^ (2 * e_i) : ℕ) : ℝ) ^ 2 / ((2 ^ (6 * e_i) : ℕ) : ℝ) =
      12 / (2 : ℝ) ^ (2 * e_i) := by
  push_cast
  have hp_ne : (2 : ℝ) ^ (2 * e_i) ≠ 0 := by positivity
  rw [show 6 * e_i = (2 * e_i) * 3 by omega, pow_mul (2 : ℝ) (2 * e_i) 3]
  generalize (2 : ℝ) ^ (2 * e_i) = X at hp_ne ⊢
  field_simp [hp_ne]

private theorem botZInd_mul_self {Bot α X₂ X₂₄ : Type*} (ell k' capExp bExp : ℕ)
    (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ (6 * ell))) (capArgOf : α → X₂₄) (x : α)
    (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hCap : Bot → X₂₄ → Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits))
    (y : α) (p : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot) × Bot) :
    botZInd ell k' capExp bExp inPreOf uSlotOf capArgOf x h2 h₀ h₁ h₂ hCap y p *
      botZInd ell k' capExp bExp inPreOf uSlotOf capArgOf x h2 h₀ h₁ h₂ hCap y p =
      botZInd ell k' capExp bExp inPreOf uSlotOf capArgOf x h2 h₀ h₁ h₂ hCap y p := by
  unfold botZInd
  split_ifs <;> norm_num

private noncomputable def botPY {Bot α X₂ : Type*} [Fintype Bot] (ell bExp : ℕ)
    (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ (6 * ell))) (x : α)
    (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (y : α) : ℝ :=
  𝔼 p12 : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot),
    if (botPiFn (6 * ell) h₀ h₁ h₂ p12.2 (botS1Fn (6 * ell) inPreOf uSlotOf h2 p12.1 y)).val /
        2 ^ bExp =
      (botPiFn (6 * ell) h₀ h₁ h₂ p12.2 (botS1Fn (6 * ell) inPreOf uSlotOf h2 p12.1 x)).val /
        2 ^ bExp then (1 : ℝ) else 0

private noncomputable def botPPair {Bot α X₂ : Type*} [Fintype Bot] (ell bExp : ℕ)
    (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ (6 * ell))) (x : α)
    (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (y₁ y₂ : α) : ℝ :=
  𝔼 p12 : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot),
    if (botPiFn (6 * ell) h₀ h₁ h₂ p12.2 (botS1Fn (6 * ell) inPreOf uSlotOf h2 p12.1 y₁)).val /
        2 ^ bExp =
      (botPiFn (6 * ell) h₀ h₁ h₂ p12.2 (botS1Fn (6 * ell) inPreOf uSlotOf h2 p12.1 x)).val /
        2 ^ bExp ∧
      (botPiFn (6 * ell) h₀ h₁ h₂ p12.2 (botS1Fn (6 * ell) inPreOf uSlotOf h2 p12.1 y₂)).val /
        2 ^ bExp =
      (botPiFn (6 * ell) h₀ h₁ h₂ p12.2 (botS1Fn (6 * ell) inPreOf uSlotOf h2 p12.1 x)).val /
        2 ^ bExp then (1 : ℝ) else 0

private theorem botPY_nonneg {Bot α X₂ : Type*} [Fintype Bot] (ell bExp : ℕ)
    (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ (6 * ell))) (x y : α)
    (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell))) :
    0 ≤ botPY ell bExp inPreOf uSlotOf x h2 h₀ h₁ h₂ y := by
  dsimp only [botPY]
  exact Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num

private theorem bot_sat_dens_le {Bot α X₂ X₂₄ : Type*} [Fintype Bot] [DecidableEq α]
    {ell k' e_i : ℕ} (hell : 65 ≤ ell) {S : Finset α} (hS_le : #S ≤ 2 ^ (6 * ell))
    (hLi_ge1 : 1 ≤ e_i) {x : α} (hx : x ∉ S) (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ (6 * ell)))
    (hinj_pair : ∀ a ∈ insert x S, ∀ b ∈ insert x S,
      inPreOf a = inPreOf b → uSlotOf a = uSlotOf b → a = b)
    (capArgOf : α → X₂₄) (hinj_cap : Set.InjOn capArgOf (insert x S : Set α))
    (h2 : Bot → X₂ → Fin (2 ^ (6 * ell))) (hh2 : IsKWiseIndependentHash 3 h2)
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hh₀ : ∀ r, IsKWiseIndependentHash 3 (h₀ r)) (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r))
    (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r))
    (hCap : Bot → X₂₄ → Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits))
    (hhCap : IsKWiseIndependentHash 3 hCap)
    (i : Fin (BallsToSlots.KickTree.standardParams (6 * ell) k').depth)
    (hce : (BallsToSlots.KickTree.standardParams (6 * ell) k').capExp i = 2 * e_i)
    (hbExp_raw : (BallsToSlots.KickTree.standardParams (6 * ell) k').binExp i.succ = 6 * e_i) :
    let P := BallsToSlots.KickTree.standardParams (6 * ell) k'
    let hFull := botCubbyHash ell k' inPreOf uSlotOf capArgOf h2 h₀ h₁ h₂ hCap
    (dens ({θ : Fin 23 → Bot | P.binSize i.succ ≤ P.binLoad (hFull θ) S (hFull θ x) i.succ} :
      Finset _) : ℝ) ≤ 12 / (2 : ℝ) ^ (2 * e_i) := by
  classical
  have hBot := hh2.nonempty
  have : Nonempty (NRBlockSeed Bot Bot Bot) := ⟨⟨hBot.some, hBot.some, hBot.some⟩⟩
  intro P hFull
  have hB_ge64 : 64 ≤ 2 ^ P.binExp i.succ :=
    (by decide : 64 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right two_pos (hbExp_raw ▸ by omega))
  have hK_ge64 : 64 ≤ 2 ^ (6 * ell) :=
    hB_ge64.trans (Nat.pow_le_pow_right two_pos (P.binExp_le_slotBits i.succ))
  have hBQ := bot_sat_BQ_ge16 hLi_ge1 (congrArg (2 ^ ·) hce) (congrArg (2 ^ ·) hbExp_raw)
  rw [bot_sat_dens_eq ell k' S x inPreOf uSlotOf capArgOf h2 h₀ h₁ h₂ hCap i]
  refine (indicator_sum_dens_ge_le S
    (botZInd ell k' (P.capExp i) (P.binExp i.succ) inPreOf uSlotOf capArgOf x h2 h₀ h₁ h₂ hCap)
    (B := (2 : ℝ) ^ P.binExp i.succ) (K := (2 : ℝ) ^ (6 * ell)) (Q := (2 : ℝ) ^ P.capExp i)
    (by exact_mod_cast hB_ge64) (by exact_mod_cast hK_ge64)
    (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ P.capExp i))
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hBQ) (by exact_mod_cast hS_le)
    (botPY ell (P.binExp i.succ) inPreOf uSlotOf x h2 h₀ h₁ h₂)
    (botPPair ell (P.binExp i.succ) inPreOf uSlotOf x h2 h₀ h₁ h₂)
    (fun y _ p => botZInd_mul_self _ _ _ _ _ _ _ _ _ _ _ _ _ y p)
    (fun y _ => botPY_nonneg _ _ _ _ _ y _ _ _ _)
    (fun y _ => by
      simpa only [botPY] using bot_exp_Z_eq ell k' (P.capExp i) (P.binExp i.succ)
        (P.capExp_le_capBits i) inPreOf uSlotOf capArgOf x h2 h₀ h₁ h₂ hCap hhCap y)
    (fun y₁ hy₁ y₂ hy₂ hne => by
      simpa only [botPPair] using bot_exp_Z_pair_eq ell k' (P.capExp i) (P.binExp i.succ)
        (P.capExp_le_capBits i) inPreOf uSlotOf capArgOf hinj_cap h2 h₀ h₁ h₂ hCap hhCap hy₁ hy₂
        hne)
    (fun y hy => by
      simpa only [botPY, Nat.cast_pow, Nat.cast_ofNat] using bot_p_y_bounds hell
        (P.binExp_le_slotBits i.succ) hx _ _ hinj_pair _ hh2 _ _ _ hh₀ hh₁ hh₂ hy)
    (fun y₁ hy₁ y₂ hy₂ hne => by
      simpa only [botPPair, Nat.cast_pow, Nat.cast_ofNat] using bot_p_pair_le hell
        (P.binExp_le_slotBits i.succ) hB_ge64 hx _ _ hinj_pair _ hh2 _ _ _ hh₀ hh₁ hh₂ hy₁ hy₂
        hne)).trans_eq ?_
  simpa only [P, hbExp_raw, hce, Nat.cast_pow, Nat.cast_ofNat] using bot_sat_dens_rhs_eq e_i

private theorem sum_half_pow_sub_le (n : ℕ) :
    ∑ j ∈ Finset.range n, ((1 : ℝ) / 2) ^ (n - j) ≤ 1 := by
  cases n with
  | zero => simp
  | succ n =>
    have hpow (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
        ((1 : ℝ) / 2) ^ (n + 1 - j) = (1 / (2 : ℝ)) ^ (n - j + 1) := by
      congr 1
      rw [Finset.mem_range] at hj
      omega
    calc ∑ j ∈ Finset.range (n + 1), ((1 : ℝ) / 2) ^ (n + 1 - j)
        = ∑ j ∈ Finset.range (n + 1), (1 / (2 : ℝ)) ^ (n - j + 1) := Finset.sum_congr rfl hpow
      _ = ∑ j ∈ Finset.range (n + 1), (1 / (2 : ℝ)) ^ (j + 1) :=
          Finset.sum_range_reflect (fun r => (1 / (2 : ℝ)) ^ (r + 1)) (n + 1)
      _ = (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1), (1 / (2 : ℝ)) ^ j := by
          simp_rw [pow_succ' (1 / (2 : ℝ)), ← Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left (sum_geometric_two_le (n + 1)) (by norm_num)
      _ = 1 := by ring

private theorem expect_cubbySnapshotProbeBound_bot_zero {Bot α X₂ X₂₄ : Type*}
    [Fintype Bot] {ell k' : ℕ} (hell : 65 ≤ ell)
    (hD : BallsToSlots.KickTree.effectiveDepth (6 * ell) k' = 0)
    (S : Finset α) (x : α) (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ (6 * ell)))
    (capArgOf : α → X₂₄) (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hCap : Bot → X₂₄ → Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits))
    (hh2 : IsKWiseIndependentHash 3 h2) :
    𝔼 θ : Fin 23 → Bot,
      ((BallsToSlots.KickTree.standardParams (6 * ell) k').snapshotProbeBound
        (botCubbyHash ell k' inPreOf uSlotOf capArgOf h2 h₀ h₁ h₂ hCap θ) S x : ℝ) ≤
      164 * (max (Nat.iterLog (k' + 1) (2 ^ (6 * ell))) 1 : ℝ) := by
  have : Nonempty Bot := hh2.nonempty
  let P := BallsToSlots.KickTree.standardParams (6 * ell) k'
  let hFull := botCubbyHash ell k' inPreOf uSlotOf capArgOf h2 h₀ h₁ h₂ hCap
  have hm₀_nlt : ¬ 6 * ell < 32 := by omega
  have h4s := Nat.four_le_floorLogStar_two_pow (by omega : 32 ≤ 6 * ell)
  obtain rfl : k' = 0 := by
    have hD' := hD
    unfold BallsToSlots.KickTree.effectiveDepth at hD'
    simp only [hm₀_nlt, ↓reduceIte] at hD'
    omega
  have hm1 : (1 : ℝ) ≤ ((6 * ell : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 6 * ell)
  have hlog_eq : 6 * ell ≤ max (Nat.iterLog (0 + 1) (2 ^ (6 * ell))) 1 := by
    simp [Nat.log_pow Nat.one_lt_two]
  refine ((Finset.expect_le_expect (g := fun _ => (1 + ((6 * ell : ℕ) : ℝ))) fun θ _ => by
      exact_mod_cast P.snapshotProbeBound_le (hFull θ) S x).trans_eq
      (Fintype.expect_const _)).trans ?_
  exact (by linarith [hm1] : (1 : ℝ) + ((6 * ell : ℕ) : ℝ) ≤ 164 * ((6 * ell : ℕ) : ℝ)).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hlog_eq) (by norm_num))

private theorem bot_binExp_castSucc_le {ell k' : ℕ} (hell : 65 ≤ ell)
    (i : Fin (BallsToSlots.KickTree.standardParams (6 * ell) k').depth) :
    let P := BallsToSlots.KickTree.standardParams (6 * ell) k'
    let D := BallsToSlots.KickTree.effectiveDepth (6 * ell) k'
    let K := 2 ^ (6 * ell)
    (P.binExp i.castSucc : ℝ) ≤ 12 * (2 : ℝ) ^ Nat.iterLog (i.val + 2) K ∧
      D - i.val ≤ Nat.iterLog (i.val + 2) K ∧ 1 ≤ Nat.iterLog (i.val + 2) K := by
  let P := BallsToSlots.KickTree.standardParams (6 * ell) k'
  let D := BallsToSlots.KickTree.effectiveDepth (6 * ell) k'
  let K := 2 ^ (6 * ell)
  let L (r : ℕ) : ℕ := Nat.iterLog r K
  have h4star := Nat.four_le_floorLogStar_two_pow (by omega : 32 ≤ 6 * ell)
  have hlt_star : D < Nat.floorLogStar K := by
    have hm_nlt : ¬ 6 * ell < 32 := by omega
    simp only [D, K, BallsToSlots.KickTree.effectiveDepth, hm_nlt, ↓reduceIte]
    exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
  have hsub_L : D - i.val ≤ L (i.val + 2) := by
    simpa [L, show D + 1 - (i.val + 1) = D - i.val by omega] using
      Nat.sub_le_iterLog_of_lt_floorLogStar (r := i.val + 1) hlt_star
        (by
          have hi := i.isLt
          change i.val < D at hi
          omega)
  have hLi_ge1 : 1 ≤ L (i.val + 2) := by
    have hi := i.isLt
    change i.val < D at hi
    omega
  have hlt2 : L (i.val + 1) < 2 * 2 ^ L (i.val + 2) := by
    have h := Nat.lt_pow_succ_log_self Nat.one_lt_two (L (i.val + 1))
    simpa only [L, Nat.iterLog_succ, Nat.pow_succ, Nat.mul_comm] using h
  have hle6 : P.binExp i.castSucc ≤ 6 * L (i.val + 1) := by
    change (if i.val = 0 then 6 * ell else 6 * L (i.val + 1)) ≤ _
    split_ifs with hi0
    · rw [hi0, show L (0 + 1) = 6 * ell by simp [L, K, Nat.log_pow Nat.one_lt_two]]
      omega
    · exact le_rfl
  dsimp only [L, K] at hlt2 hle6
  exact ⟨by exact_mod_cast hle6.trans (by omega), hsub_L, hLi_ge1⟩

private theorem bot_err_term_le {Bot α X₂ X₂₄ : Type*} [Fintype Bot] [DecidableEq α]
    {ell k' : ℕ} (hell : 65 ≤ ell)
    (_hD : BallsToSlots.KickTree.effectiveDepth (6 * ell) k' ≠ 0)
    {S : Finset α} (hS_le : #S ≤ 2 ^ (6 * ell)) {x : α} (hx : x ∉ S)
    (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ (6 * ell)))
    (hinj_pair : ∀ a ∈ insert x S, ∀ b ∈ insert x S,
      inPreOf a = inPreOf b → uSlotOf a = uSlotOf b → a = b)
    (capArgOf : α → X₂₄) (hinj_cap : Set.InjOn capArgOf (insert x S : Set α))
    (h2 : Bot → X₂ → Fin (2 ^ (6 * ell))) (hh2 : IsKWiseIndependentHash 3 h2)
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hh₀ : ∀ r, IsKWiseIndependentHash 3 (h₀ r)) (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r))
    (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r))
    (hCap : Bot → X₂₄ → Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits))
    (hhCap : IsKWiseIndependentHash 3 hCap)
    (i : Fin (BallsToSlots.KickTree.standardParams (6 * ell) k').depth) :
    let P := BallsToSlots.KickTree.standardParams (6 * ell) k'
    let hFull := botCubbyHash ell k' inPreOf uSlotOf capArgOf h2 h₀ h₁ h₂ hCap
    let D := BallsToSlots.KickTree.effectiveDepth (6 * ell) k'
    𝔼 θ : Fin 23 → Bot, (P.binExp i.castSucc : ℝ) *
      ((if P.binSize i.succ ≤ P.binLoad (hFull θ) S (hFull θ x) i.succ then (1 : ℝ) else 0) +
       (if (P.depthCap (hFull θ x)).val < i.val + 1 then 1 else 0)) ≤
      156 * ((1 : ℝ) / 2) ^ (D - i.val) := by
  classical
  have : Nonempty Bot := hh2.nonempty
  intro P hFull D
  let K := 2 ^ (6 * ell)
  let L (r : ℕ) : ℕ := Nat.iterLog r K
  obtain ⟨hBi, hsub_L, hLi_ge1⟩ := bot_binExp_castSucc_le hell i
  have hexp_i : 𝔼 θ : Fin 23 → Bot, (P.binExp i.castSucc : ℝ) *
      ((if P.binSize i.succ ≤ P.binLoad (hFull θ) S (hFull θ x) i.succ then (1 : ℝ) else 0) +
       (if (P.depthCap (hFull θ x)).val < i.val + 1 then 1 else 0)) =
      (P.binExp i.castSucc : ℝ) *
        ((dens {θ | P.binSize i.succ ≤ P.binLoad (hFull θ) S (hFull θ x) i.succ} : ℝ) +
         (dens {θ | (P.depthCap (hFull θ x)).val < i.val + 1} : ℝ)) := by
    rw [← Finset.mul_expect, Finset.expect_add_distrib, Fintype.expect_boole, Fintype.expect_boole]
  have hcap_p := bot_cap_fail_dens_eq inPreOf uSlotOf capArgOf x h2 h₀ h₁ h₂ hCap hhCap i
    (rfl : P.capExp i = 2 * L (i.val + 2))
  have hsat_p := bot_sat_dens_le hell hS_le hLi_ge1 hx inPreOf uSlotOf hinj_pair capArgOf hinj_cap
    h2 hh2 h₀ h₁ h₂ hh₀ hh₁ hh₂ hCap hhCap i rfl rfl
  rw [hexp_i]
  calc (P.binExp i.castSucc : ℝ) * _
      ≤ (12 * (2 : ℝ) ^ L (i.val + 2)) * (13 / (2 : ℝ) ^ (2 * L (i.val + 2))) :=
        mul_le_mul hBi ((add_le_add hsat_p hcap_p.le).trans_eq (by ring))
          (by positivity) (by positivity)
    _ = 156 / (2 : ℝ) ^ L (i.val + 2) := by
        have hp_ne : (2 : ℝ) ^ L (i.val + 2) ≠ 0 := by positivity
        rw [show 2 * L (i.val + 2) = L (i.val + 2) + L (i.val + 2) by omega, pow_add]
        field_simp [hp_ne]
        ring
    _ ≤ 156 / (2 : ℝ) ^ (D - i.val) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_right₀ (by norm_num) hsub_L)
    _ = 156 * ((1 : ℝ) / 2) ^ (D - i.val) := by rw [div_eq_mul_inv, ← inv_pow, one_div]

private theorem bot_snapshotProbeBound_pw {Bot α X₂ X₂₄ : Type*}
    {ell k' : ℕ} (hD : BallsToSlots.KickTree.effectiveDepth (6 * ell) k' ≠ 0)
    (S : Finset α) (x : α) (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ (6 * ell)))
    (capArgOf : α → X₂₄) (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hCap : Bot → X₂₄ → Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits))
    (θ : Fin 23 → Bot) :
    let P := BallsToSlots.KickTree.standardParams (6 * ell) k'
    let hFull := botCubbyHash ell k' inPreOf uSlotOf capArgOf h2 h₀ h₁ h₂ hCap
    let D := BallsToSlots.KickTree.effectiveDepth (6 * ell) k'
    (P.snapshotProbeBound (hFull θ) S x : ℝ) ≤
      (1 + 6 * (Nat.iterLog (D + 1) (2 ^ (6 * ell)) : ℝ)) +
      ∑ i : Fin P.depth, (P.binExp i.castSucc : ℝ) *
        ((if P.binSize i.succ ≤ P.binLoad (hFull θ) S (hFull θ x) i.succ then (1 : ℝ) else 0) +
         (if (P.depthCap (hFull θ x)).val < i.val + 1 then 1 else 0)) := by
  intro P hFull D
  have hnat : P.snapshotProbeBound (hFull θ) S x ≤
      (1 + P.binExp (Fin.last P.depth)) +
      ∑ i : Fin P.depth, if P.binSize i.succ ≤ P.binLoad (hFull θ) S (hFull θ x) i.succ ∨
        (P.depthCap (hFull θ x)).val < i.val + 1 then P.binExp i.castSucc else 0 := by
    unfold BallsToSlots.KickTree.Params.snapshotProbeBound
    exact min_le_right _ _
  have hlast_be : P.binExp (Fin.last P.depth) = 6 * Nat.iterLog (D + 1) (2 ^ (6 * ell)) := by
    dsimp only [P, BallsToSlots.KickTree.standardParams, D]
    rw [Fin.val_last]
    split_ifs with h0
    · exact absurd h0 hD
    · rfl
  have hsum_err : (∑ i : Fin P.depth, if P.binSize i.succ ≤ P.binLoad (hFull θ) S
      (hFull θ x) i.succ ∨ (P.depthCap (hFull θ x)).val < i.val + 1 then
      (P.binExp i.castSucc : ℝ) else 0) ≤
      ∑ i : Fin P.depth, (P.binExp i.castSucc : ℝ) *
        ((if P.binSize i.succ ≤ P.binLoad (hFull θ) S (hFull θ x) i.succ then (1 : ℝ) else 0) +
         (if (P.depthCap (hFull θ x)).val < i.val + 1 then 1 else 0)) :=
    Finset.sum_le_sum fun i _ => by
      by_cases c1 : P.binSize i.succ ≤ P.binLoad (hFull θ) S (hFull θ x) i.succ <;>
        by_cases c2 : (P.depthCap (hFull θ x)).val < i.val + 1 <;>
        simp [c1, c2]
      linarith [show (0 : ℝ) ≤ P.binExp i.castSucc by positivity]
  have hmin : (P.snapshotProbeBound (hFull θ) S x : ℝ) ≤
      (1 + (P.binExp (Fin.last P.depth) : ℝ)) +
        ∑ i : Fin P.depth, if P.binSize i.succ ≤ P.binLoad (hFull θ) S (hFull θ x) i.succ ∨
          (P.depthCap (hFull θ x)).val < i.val + 1 then (P.binExp i.castSucc : ℝ) else 0 := by
    exact_mod_cast hnat
  rw [hlast_be] at hmin
  cast_linarith

/-- Core bottom-seed `snapshotProbeBound` expectation bound (`≤ 164 * max (iterLog (k' + 1) K) 1`)
for a single cubby under `3`-wise independent `Seed 2` (`h2`), `7` heterogeneous `3`-wise
independent NR blocks (`h₀, h₁, h₂`), and `3`-wise independent `Seed 24` (`hCap`). -/
theorem expect_cubbySnapshotProbeBound_bot_le {Bot α X₂ X₂₄ : Type*}
    [Fintype Bot] [DecidableEq α] {ell : ℕ} (hell : 65 ≤ ell) (k' : ℕ)
    {S : Finset α} (hS_le : #S ≤ 2 ^ (6 * ell)) {x : α} (hx : x ∉ S)
    (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ (6 * ell)))
    (hinj_pair : ∀ a ∈ insert x S, ∀ b ∈ insert x S,
      inPreOf a = inPreOf b → uSlotOf a = uSlotOf b → a = b)
    (capArgOf : α → X₂₄) (hinj_cap : Set.InjOn capArgOf (insert x S : Set α))
    (h2 : Bot → X₂ → Fin (2 ^ (6 * ell))) (hh2 : IsKWiseIndependentHash 3 h2)
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hh₀ : ∀ r, IsKWiseIndependentHash 3 (h₀ r)) (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r))
    (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r))
    (hCap : Bot → X₂₄ → Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits))
    (hhCap : IsKWiseIndependentHash 3 hCap) :
    𝔼 θ : Fin 23 → Bot,
      ((BallsToSlots.KickTree.standardParams (6 * ell) k').snapshotProbeBound
        (botCubbyHash ell k' inPreOf uSlotOf capArgOf h2 h₀ h₁ h₂ hCap θ) S x : ℝ) ≤
      164 * (max (Nat.iterLog (k' + 1) (2 ^ (6 * ell))) 1 : ℝ) := by
  classical
  have : Nonempty Bot := hh2.nonempty
  let P := BallsToSlots.KickTree.standardParams (6 * ell) k'
  let hFull := botCubbyHash ell k' inPreOf uSlotOf capArgOf h2 h₀ h₁ h₂ hCap
  let D := BallsToSlots.KickTree.effectiveDepth (6 * ell) k'
  by_cases hD : D = 0
  · exact expect_cubbySnapshotProbeBound_bot_zero hell hD S x inPreOf uSlotOf capArgOf
      h2 h₀ h₁ h₂ hCap hh2
  · have hm₀_nlt : ¬ 6 * ell < 32 := by omega
    have h4star := Nat.four_le_floorLogStar_two_pow (by omega : 32 ≤ 6 * ell)
    have hdef : D = min k' (Nat.floorLogStar (2 ^ (6 * ell)) - 1) := by
      simp [D, BallsToSlots.KickTree.effectiveDepth, hm₀_nlt]
    have hLD_le : Nat.iterLog (D + 1) (2 ^ (6 * ell)) ≤
        max (Nat.iterLog (k' + 1) (2 ^ (6 * ell))) 1 := by
      rcases le_or_gt k' (Nat.floorLogStar (2 ^ (6 * ell)) - 1) with hk_le | hk_gt
      · rw [hdef, min_eq_left hk_le]
        exact le_max_left _ _
      · rw [hdef, min_eq_right hk_gt.le,
          show Nat.floorLogStar (2 ^ (6 * ell)) - 1 + 1 = Nat.floorLogStar (2 ^ (6 * ell)) by omega]
        exact (Nat.iterLog_floorLogStar_le_one _).trans (le_max_right _ _)
    have hsum_le : (𝔼 θ : Fin 23 → Bot, ∑ i : Fin P.depth, (P.binExp i.castSucc : ℝ) *
        ((if P.binSize i.succ ≤ P.binLoad (hFull θ) S (hFull θ x) i.succ then (1 : ℝ) else 0) +
         (if (P.depthCap (hFull θ x)).val < i.val + 1 then 1 else 0))) ≤ 156 := by
      rw [Finset.expect_sum_comm]
      refine (Finset.sum_le_sum fun i _ => bot_err_term_le hell hD hS_le hx inPreOf uSlotOf
        hinj_pair capArgOf hinj_cap h2 hh2 h₀ h₁ h₂ hh₀ hh₁ hh₂ hCap hhCap i).trans ?_
      rw [← Finset.mul_sum,
        Fin.sum_univ_eq_sum_range (fun j => ((1 : ℝ) / 2) ^ (D - j)) P.depth]
      exact (mul_le_mul_of_nonneg_left (sum_half_pow_sub_le D) (by norm_num)).trans_eq (by ring)
    refine ((Finset.expect_le_expect fun θ _ =>
      bot_snapshotProbeBound_pw hD S x inPreOf uSlotOf capArgOf h2 h₀ h₁ h₂ hCap θ).trans_eq
      (by rw [Finset.expect_add_distrib, Fintype.expect_const])).trans ?_
    have hM_ge1 : (1 : ℝ) ≤ max (Nat.iterLog (k' + 1) (2 ^ (6 * ell)) : ℝ) 1 := le_max_right _ _
    change _ ≤ 164 * max (Nat.iterLog (k' + 1) (2 ^ (6 * ell)) : ℝ) 1
    cast_linarith

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
