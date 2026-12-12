/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.NRProbeBound

/-!
# Concrete Unit Tests for `KickTree.NRProbeBound`

Plain `public import` checks covering:
1. Nontrivial `abs_dens_nrIntra_sub_uniform_embedding_le` instantiation at `ell = 10, T = Fin 2`
   using `isKWiseIndependentHash_id` (`2`-wise on `h₀, 3`-wise on `h₁, h₂`).
2. `cubbyKickHash_eq_composed` check at `c = 0, n_max = kickThreshold 0` and
   `U = 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1) <
   n_max` (verifying no `n_max ≤ U` assumption is required, using `ConcHelpers.uSlotOf` and
   `ConcHelpers.toW0`).
3. Nontrivial `expect_cubbySnapshotProbeBound_bot_le` instantiation at `ell = 10, k' = 2` on
   `S = {0}, x = 1` with `IsKWiseIndependentHash 2` for `h₀` and `hCap` and
   `IsKWiseIndependentHash 3` for `h2, h₁, h₂`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.KickTreeNRProbeBound

open Cslib.DataStructure
open Cslib.DataStructure.BallsToSlots
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.KickTree
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability
open Finset Fintype
open scoped BigOperators

/-- Concrete `abs_dens_nrIntra_sub_uniform_embedding_le` witness at `ell = 10` and `T = Fin 2`
using `IsKWiseIndependentHash 2` on `h₀` and `IsKWiseIndependentHash 3` on `h₁, h₂`. -/
theorem test_abs_dens_nrIntra_le :
    let ell := 10
    let Bot := Fin (2 ^ 30) → Fin (2 ^ 30)
    let hId : Bot → Fin (2 ^ 30) → Fin (2 ^ 30) := id
    have hlow : nrHalfLow (6 * ell) = 30 := by decide
    have hhigh : nrHalfHigh (6 * ell) = 30 := by decide
    let h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)) :=
      fun _ b x => Fin.cast (congrArg (2 ^ ·) hhigh.symm)
        (hId b (Fin.cast (congrArg (2 ^ ·) hlow) x))
    let h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)) :=
      fun _ b x => Fin.cast (congrArg (2 ^ ·) hlow.symm)
        (hId b (Fin.cast (congrArg (2 ^ ·) hhigh) x))
    let emb : Fin 2 ↪ Fin (2 ^ (6 * ell)) :=
      { toFun := Fin.castLE (le_trans (by decide : 2 ≤ 2 ^ 1)
          (Nat.pow_le_pow_right (by decide) (by decide : 1 ≤ 6 * 10)))
        inj' := fun _ _ h => Fin.ext (Fin.mk.inj h) }
    have : Nonempty (Fin 2 ↪ Fin (2 ^ (6 * ell))) := ⟨emb⟩
    |(dens ({s : Fin 7 → NRBlockSeed Bot Bot Bot |
        (Equiv.refl (Fin 2)).embeddingCongr
          (nrComposedEquiv (6 * ell) 7
            (fun r => ⟨h₀ r (s r).s₀, h₁ r (s r).s₁, h₀ r (s r).s₂⟩)) emb ∈
        ({e : Fin 2 ↪ Fin (2 ^ (6 * ell)) | (e 0).val = 0} : Set _)} : Finset _) : ℝ) -
      ((PMF.uniformOfFintype (Fin 2 ↪ Fin (2 ^ (6 * ell)))).toOuterMeasure
        {e : Fin 2 ↪ Fin (2 ^ (6 * ell)) | (e 0).val = 0}).toReal| ≤
      1 / ((2 ^ (6 * ell) : ℝ) ^ 3) := by
  intro ell Bot hId hlow hhigh h₀ h₁ emb _
  have hhId3 : IsKWiseIndependentHash 3 hId := isKWiseIndependentHash_id 3
  have hhId2 : IsKWiseIndependentHash 2 hId := hhId3.mono (by decide)
  have hh₀ : ∀ r, IsKWiseIndependentHash 2 (h₀ r) := fun _ =>
    (hhId2.comp (finCongr (congrArg (2 ^ ·) hlow)).injective).map_equiv
      (finCongr (congrArg (2 ^ ·) hhigh.symm))
  have hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r) := fun _ =>
    (hhId3.comp (finCongr (congrArg (2 ^ ·) hhigh)).injective).map_equiv
      (finCongr (congrArg (2 ^ ·) hlow.symm))
  have hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₀ r) := fun _ =>
    (hhId3.comp (finCongr (congrArg (2 ^ ·) hlow)).injective).map_equiv
      (finCongr (congrArg (2 ^ ·) hhigh.symm))
  exact abs_dens_nrIntra_sub_uniform_embedding_le (by decide) h₀ h₁ h₀ hh₀ hh₁ hh₂
    (by decide) emb _

/-- `cubbyKickHash_eq_composed` applies at `c = 0, n_max = kickThreshold 0` even when
`U = 2 ^ (bWhp + cubbyExp + 3 * logLogFactor + 1) < n_max`, with `cubbyKickHash` matching
`nrBlocksSalted`. -/
theorem test_cubbyKickHash_eq_composed_smallU :
    let c := 0
    let n_max := kickThreshold c
    let w := SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1
    let U := 2 ^ w
    U < n_max ∧
      ∀ (θ : KickSeedPrefix c U n_max 32) (u : Fin U)
        (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
        facOfSeed0 (bkt_hs5 (c := c) le_rfl) (θ 0) u = f.val →
        cLoc01Seed (bkt_hs5 (c := c) le_rfl) (θ 0) (θ 1) u = cl.val →
        (cubbyKickParams 2 n_max).preferredSlot (cubbyKickHash c U 2 n_max θ u) =
          nrComposedEquiv (6 * Dynamic.logLogFactor n_max) 7
            (nrBlocksSalted (c := c) (U := U) (n_max := n_max) (by
              unfold FeistelQuotient.keyBits
              rw [Nat.clog_pow 2 w Nat.one_lt_two]) θ f cl)
            ⟨uSlotOf n_max u ^^^
              ((BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U)
                (SuccinctWhp.w0Whp U) (redBitsKick c n_max) (cTabKick c) (dTabKick c)
                (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)
                (2 ^ SuccinctWhp.bCharWhp n_max) (θ 2)
                (⟨0, Nat.two_pow_pos _⟩,
                 ⟨inPre01Seed (bkt_hs5 (c := c) le_rfl) (θ 0) (θ 1) u,
                  inPre01Seed_lt (n_max := n_max) le_rfl (by
                    unfold FeistelQuotient.keyBits
                    dsimp only [U, w]
                    rw [Nat.clog_pow 2 _ Nat.one_lt_two]
                    have := Dynamic.one_le_logLogFactor n_max
                    omega)
                    (bkt_hs5 (c := c) le_rfl) (θ 0) (θ 1) u⟩)).val &&&
                (cubbySize n_max - 1)),
             Nat.xor_lt_two_pow (uSlotOf_lt n_max u)
               (Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max))⟩ := by
  intro c n_max w U
  have hth : kickThreshold c ≤ n_max := le_rfl
  have h640 := bCharWhp_ge_mul_ell hth
  have h4b : 4 * SuccinctWhp.bCharWhp n_max ≤ Nat.log 2 n_max := Nat.mul_div_le _ 4
  have hell := sixtyFive_le_logLogFactor hth
  have hw_lt : w < Nat.log 2 n_max := by
    dsimp only [w]
    unfold SuccinctWhp.bWhp cubbyExp
    omega
  have hU_lt : U < n_max :=
    (Nat.pow_lt_pow_right Nat.one_lt_two hw_lt).trans_le
      (Nat.pow_log_le_self 2 (Nat.two_pow_pos _).ne')
  have hkey : w ≤ FeistelQuotient.keyBits U := by
    unfold FeistelQuotient.keyBits
    rw [Nat.clog_pow 2 w Nat.one_lt_two]
  refine ⟨hU_lt, fun θ u f cl hfac hcLoc => ?_⟩
  have hcomp := cubbyKickHash_eq_composed (c := c) (U := U) (k := 2) (n_max := n_max)
    hth hkey θ hfac hcLoc
  rw [hcomp]
  dsimp only [BallsToSlots.KickTree.Params.preferredSlot]
  rw [Equiv.apply_symm_apply]

private theorem isKWise_fst {A B X Y : Type*} [Fintype A] [Fintype B] [Nonempty B]
    [Fintype Y] [DecidableEq Y] {k : ℕ} {h : A → X → Y} (hh : IsKWiseIndependentHash k h) :
    IsKWiseIndependentHash k (fun p : A × B => h p.1) where
  dens_filter_restrict_eq {T} _ y := by
    have hset : (Finset.univ.filter fun p : A × B => T.restrict (h p.1) = y) =
        (Finset.univ.filter fun a : A => T.restrict (h a) = y) ×ˢ (Finset.univ : Finset B) := by
      ext ⟨a, b⟩
      simp
    rw [Finset.dens_eq_card_div_card, hset, Finset.card_product, Finset.card_univ,
      Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      ← Finset.dens_eq_card_div_card]
    exact hh.dens_filter_restrict_eq ‹_› y

private theorem isKWise_snd {A B X Y : Type*} [Fintype A] [Nonempty A] [Fintype B]
    [Fintype Y] [DecidableEq Y] {k : ℕ} {h : B → X → Y} (hh : IsKWiseIndependentHash k h) :
    IsKWiseIndependentHash k (fun p : A × B => h p.2) :=
  (isKWise_fst hh).comp_seedEquiv (Equiv.prodComm A B)

/-- Nontrivial `expect_cubbySnapshotProbeBound_bot_le` check at `ell = 10, k' = 2` on `S = {0}`
and `x = 1`. -/
theorem test_expect_cubbySnapshotProbeBound_bot_le :
    let ell := 10
    let k' := 2
    let capB := (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits
    let Bot := (Fin 2 → Fin (2 ^ (6 * ell))) ×
      (Fin (2 ^ 30) → Fin (2 ^ 30)) × (Fin 2 → Fin (2 ^ capB))
    have hlow : nrHalfLow (6 * ell) = 30 := by decide
    have hhigh : nrHalfHigh (6 * ell) = 30 := by decide
    let h2 : Bot → Fin 2 → Fin (2 ^ (6 * ell)) := fun b => b.1
    let h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)) :=
      fun _ b x => Fin.cast (congrArg (2 ^ ·) hhigh.symm)
        (b.2.1 (Fin.cast (congrArg (2 ^ ·) hlow) x))
    let h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)) :=
      fun _ b x => Fin.cast (congrArg (2 ^ ·) hlow.symm)
        (b.2.1 (Fin.cast (congrArg (2 ^ ·) hhigh) x))
    let hCap : Bot → Fin 2 → Fin (2 ^ capB) := fun b => b.2.2
    𝔼 θ : Fin 23 → Bot,
      ((BallsToSlots.KickTree.standardParams (6 * ell) k').snapshotProbeBound
        (botCubbyHash ell k' id (fun _ => 0) id h2 h₀ h₁ h₀ hCap θ) {0} 1 : ℝ) ≤
      164 * (max (Nat.iterLog (k' + 1) (2 ^ (6 * ell))) 1 : ℝ) := by
  intro ell k' capB Bot hlow hhigh h2 h₀ h₁ hCap
  have hh2 : IsKWiseIndependentHash 3 h2 := isKWise_fst (isKWiseIndependentHash_id 3)
  have hhMid3 : IsKWiseIndependentHash 3 (fun b : Bot => b.2.1) :=
    isKWise_snd (isKWise_fst (isKWiseIndependentHash_id 3))
  have hhMid2 : IsKWiseIndependentHash 2 (fun b : Bot => b.2.1) := hhMid3.mono (by decide)
  have hh₀ : ∀ r, IsKWiseIndependentHash 2 (h₀ r) := fun _ =>
    (hhMid2.comp (finCongr (congrArg (2 ^ ·) hlow)).injective).map_equiv
      (finCongr (congrArg (2 ^ ·) hhigh.symm))
  have hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r) := fun _ =>
    (hhMid3.comp (finCongr (congrArg (2 ^ ·) hhigh)).injective).map_equiv
      (finCongr (congrArg (2 ^ ·) hlow.symm))
  have hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₀ r) := fun _ =>
    (hhMid3.comp (finCongr (congrArg (2 ^ ·) hlow)).injective).map_equiv
      (finCongr (congrArg (2 ^ ·) hhigh.symm))
  have hhCap : IsKWiseIndependentHash 2 hCap :=
    isKWise_snd (isKWise_snd (isKWiseIndependentHash_id 2))
  refine expect_cubbySnapshotProbeBound_bot_le (by decide) k' (S := {0})
    (by simpa using Nat.one_le_two_pow) (x := 1) (by decide) id (fun _ => 0)
    (fun a _ b _ h _ => h) id (Set.injOn_id _) h2 hh2 h₀ h₁ h₀ hh₀ hh₁ hh₂ hCap hhCap

-- `expect_cubbySnapshotProbeBound_bot_le` requires `InjOn capArgOf S` without excluding
-- collisions between `x ∉ S` and `y ∈ S` (here `capArgOf 1 = capArgOf 0 = 0`).
example :
    let ell := 10
    let k' := 2
    let capB := (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits
    let Bot := (Fin 2 → Fin (2 ^ (6 * ell))) ×
      (Fin (2 ^ 30) → Fin (2 ^ 30)) × (Fin 2 → Fin (2 ^ capB))
    have hlow : nrHalfLow (6 * ell) = 30 := by decide
    have hhigh : nrHalfHigh (6 * ell) = 30 := by decide
    let h2 : Bot → Fin 2 → Fin (2 ^ (6 * ell)) := fun b => b.1
    let h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)) :=
      fun _ b x => Fin.cast (congrArg (2 ^ ·) hhigh.symm)
        (b.2.1 (Fin.cast (congrArg (2 ^ ·) hlow) x))
    let h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)) :=
      fun _ b x => Fin.cast (congrArg (2 ^ ·) hlow.symm)
        (b.2.1 (Fin.cast (congrArg (2 ^ ·) hhigh) x))
    let hCap : Bot → Fin 2 → Fin (2 ^ capB) := fun b => b.2.2
    𝔼 θ : Fin 23 → Bot,
      ((BallsToSlots.KickTree.standardParams (6 * ell) k').snapshotProbeBound
        (botCubbyHash ell k' id (fun _ => 0) (fun _ => (0 : Fin 2)) h2 h₀ h₁ h₀ hCap θ)
          {0} 1 : ℝ) ≤
      164 * (max (Nat.iterLog (k' + 1) (2 ^ (6 * ell))) 1 : ℝ) := by
  intro ell k' capB Bot hlow hhigh h2 h₀ h₁ hCap
  have hh2 : IsKWiseIndependentHash 3 h2 := isKWise_fst (isKWiseIndependentHash_id 3)
  have hhMid3 : IsKWiseIndependentHash 3 (fun b : Bot => b.2.1) :=
    isKWise_snd (isKWise_fst (isKWiseIndependentHash_id 3))
  have hhMid2 : IsKWiseIndependentHash 2 (fun b : Bot => b.2.1) := hhMid3.mono (by decide)
  have hh₀ : ∀ r, IsKWiseIndependentHash 2 (h₀ r) := fun _ =>
    (hhMid2.comp (finCongr (congrArg (2 ^ ·) hlow)).injective).map_equiv
      (finCongr (congrArg (2 ^ ·) hhigh.symm))
  have hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r) := fun _ =>
    (hhMid3.comp (finCongr (congrArg (2 ^ ·) hhigh)).injective).map_equiv
      (finCongr (congrArg (2 ^ ·) hlow.symm))
  have hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₀ r) := fun _ =>
    (hhMid3.comp (finCongr (congrArg (2 ^ ·) hlow)).injective).map_equiv
      (finCongr (congrArg (2 ^ ·) hhigh.symm))
  have hhCap : IsKWiseIndependentHash 2 hCap :=
    isKWise_snd (isKWise_snd (isKWiseIndependentHash_id 2))
  refine expect_cubbySnapshotProbeBound_bot_le (by decide) k' (S := {0})
    (by simpa using Nat.one_le_two_pow) (x := 1) (by decide) id (fun _ => 0)
    (fun a _ b _ h _ => h) (fun _ => (0 : Fin 2)) (by simp)
    h2 hh2 h₀ h₁ h₀ hh₀ hh₁ hh₂ hCap hhCap

end CslibFrontierTests.DataStructure.WordRAM.KickTreeNRProbeBound

end
