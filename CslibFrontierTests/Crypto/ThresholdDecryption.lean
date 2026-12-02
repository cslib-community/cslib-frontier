/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.Threshold.Decryption
import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests for public-key threshold decryption (`BonehShoup2023`, Section 22.3)

Covers:
1. Executable `(2, 3)` Shamir linear-masking threshold decryption over `ZMod 11`: correctness,
   threshold access structure, Lagrange combination across all 2-of-3 coalitions, and corrupted
   share rejection under `canonicalSubset` and `verifiedParties`.
2. Inconsistent naive-Shamir scheme without share verification (`shareVerify := true`): proves
   vacuous `AccurateBlaming` yet refutes typed consistency via an explicit adversary
   (`succProbability = 1`), and refutes word-level `Consistent` via an `IsPPT` adversary.
3. False-blaming scheme: proves `¬ AccurateBlaming`, refutes `Robust`, and refutes
   `OperationallyRobust` via an empty-corruption `WordRobustnessAdversary` (`succProbability = 1`).
4. Leaky scheme failing Attack Game 22.5: refutes `WordThresholdCCAADSecure` via
   `WordSchemeFamily.thresholdCPA_of_ccaAD`, plus executable AD-replay, corrupt-party, and
   oversize-coalition boundary tests on `ccaADOracle`/`ccaADGameOn`.
-/

public section

namespace ThresholdDecryptionTests

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.ThresholdDecryption
open Turing.MultiTapeTM
open scoped NNReal

private theorem eval_samplePartyTable_const_pure {Party α : Type} [Fintype Party]
    (f : Party → α) :
    ProbComp.eval (samplePartyTable (fun i => pure (f i))) = PMF.pure f := by
  classical
  have hsub : ∀ g ∈ (ProbComp.eval (samplePartyTable (fun i => pure (f i)))).support,
      g = f := by
    intro g hg
    rw [mem_support_samplePartyTable_iff] at hg
    funext i
    simpa [ProbComp.eval_pure, PMF.mem_support_pure_iff] using hg i
  have hzero : ∀ g, g ≠ f → (ProbComp.eval (samplePartyTable (fun i => pure (f i)))) g = 0 := by
    intro g hg
    exact not_not.mp ((not_congr (PMF.mem_support_iff _ _)).mp fun hm => hg (hsub g hm))
  ext g
  by_cases hg : g = f
  · subst hg
    have htsum : (∑' x, (ProbComp.eval (samplePartyTable (fun i => pure (g i)))) x) = 1 :=
      PMF.tsum_coe _
    rw [tsum_eq_single g (fun x hx => hzero x hx)] at htsum
    simp [htsum]
  · simp [hzero g hg, PMF.pure_apply, hg]

/-! ### 1. Concrete executable `(2, 3)` Shamir threshold decryption over `ZMod 11` -/

/-- Evaluation points `1, 2, 3 ∈ ZMod 11` for parties `0, 1, 2 : Fin 3`. -/
@[expose] def shamirPt (i : Fin 3) : ZMod 11 := (i.val : ZMod 11) + 1

/-- Explicit Lagrange coefficients at `0` for two distinct points in `Fin 3` over `ZMod 11`:
`λ_{0,{0,1}} = 2, λ_{1,{0,1}} = 10`, `λ_{0,{0,2}} = 7, λ_{2,{0,2}} = 5`,
`λ_{1,{1,2}} = 3, λ_{2,{1,2}} = 9`. -/
@[expose] def lagrangePair (i j : Fin 3) (σi σj : ZMod 11) : ZMod 11 :=
  match i, j with
  | 0, 1 => 2 * σi + 10 * σj
  | 1, 0 => 10 * σi + 2 * σj
  | 0, 2 => 7 * σi + 5 * σj
  | 2, 0 => 5 * σi + 7 * σj
  | 1, 2 => 3 * σi + 9 * σj
  | 2, 1 => 9 * σi + 3 * σj
  | _, _ => 0

/-- Combine shares from a partial share map `Fin 3 → Option (ZMod 11)` by picking the 2-element
verified subset and applying `lagrangePair`. -/
@[expose] def shamirCombine (verified : Finset (Fin 3)) (shares : Fin 3 → Option (ZMod 11)) :
    Option (ZMod 11) :=
  match verified.card with
  | 2 =>
    match ([0, 1, 2] : List (Fin 3)).filter (fun i => decide (i ∈ verified)) with
    | [i, j] =>
      match shares i, shares j with
      | some σi, some σj => some (lagrangePair i j σi σj)
      | _, _ => none
    | _ => none
  | _ => none

/-- Check whether an optional share equals `expected`. -/
@[expose] def shareMatches (expected : ZMod 11) : Option (ZMod 11) → Bool
  | some σ => decide (σ = expected)
  | none => false

/-- Deterministic `(2, 3)` Shamir threshold decryption scheme over `ZMod 11` for testing
correctness, verification, coalition filtering, and accurate blaming. -/
noncomputable def shamirMod11 :
    Scheme (Fin 3) (ZMod 11) (Fin 3 → ZMod 11) (ZMod 11)
      (ZMod 11) (List Bool) (ZMod 11 × ZMod 11) (ZMod 11) where
  threshold := 2
  threshold_pos := by decide
  threshold_le_card := by decide
  keyGen := do
    let s ← ProbComp.uniform (ZMod 11)
    let a ← ProbComp.uniform (ZMod 11)
    let sk : Fin 3 → ZMod 11 := fun i => s + a * shamirPt i
    return ⟨s, sk, sk⟩
  encrypt pk m _ := do
    let u ← ProbComp.uniform (ZMod 11)
    return (u, m + u * pk)
  shareDecrypt _ ski c _ := return c.fst * ski
  shareVerify _ vk i c _ σ := decide (σ = c.fst * vk i)
  combine _ vk c _ shares :=
    let ver := Finset.univ.filter (fun i => shareMatches (c.fst * vk i) (shares i) = true)
    (shamirCombine ver shares).map (fun us => c.snd - us)

theorem shamirMod11_lagrange_all_pairs (s a u : ZMod 11) :
    lagrangePair 0 1 (u * (s + a * shamirPt 0)) (u * (s + a * shamirPt 1)) = u * s ∧
      lagrangePair 0 2 (u * (s + a * shamirPt 0)) (u * (s + a * shamirPt 2)) = u * s ∧
      lagrangePair 1 2 (u * (s + a * shamirPt 1)) (u * (s + a * shamirPt 2)) = u * s := by
  simp only [lagrangePair, shamirPt, Fin.val_zero, Fin.val_one, Fin.val_two]
  refine ⟨?_, ?_, ?_⟩ <;>
  · ring_nf
    simp [show (12 : ZMod 11) = 1 by decide, show (22 : ZMod 11) = 0 by decide,
      show (33 : ZMod 11) = 0 by decide]

theorem shamirMod11_canonical_corrupt_filter (s a u m : ZMod 11) (badShare : ZMod 11)
    (hbad : badShare ≠ u * (s + a * shamirPt 0)) :
    let vk : Fin 3 → ZMod 11 := fun i => s + a * shamirPt i
    let c : ZMod 11 × ZMod 11 := (u, m + u * s)
    let allShares : Fin 3 → Option (ZMod 11) := fun i =>
      if i = 0 then some badShare else some (u * vk i)
    shamirMod11.combine s vk c [] allShares = some m := by
  intro vk c allShares
  have hver : Finset.univ.filter (fun i => shareMatches (c.fst * vk i) (allShares i) = true) =
      ({1, 2} : Finset (Fin 3)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases i
    · dsimp only [vk]
      simp [allShares, c, shareMatches, hbad]
    · simp [allShares, c, shareMatches]
    · simp [allShares, c, shareMatches]
  dsimp only [shamirMod11]
  rw [hver]
  have hlag : lagrangePair 1 2 (u * vk 1) (u * vk 2) = u * s :=
    (shamirMod11_lagrange_all_pairs s a u).right.right
  have hpts : ([0, 1, 2] : List (Fin 3)).filter
      (fun i => decide (i ∈ ({1, 2} : Finset (Fin 3)))) = [1, 2] := by decide
  have hs1 : allShares 1 = some (u * vk 1) := by simp [allShares]
  have hs2 : allShares 2 = some (u * vk 2) := by simp [allShares]
  simp only [shamirCombine, show ({1, 2} : Finset (Fin 3)).card = 2 by decide, hpts,
    hs1, hs2, c]
  rw [hlag]
  simp only [Option.map_some]
  congr 1
  ring

-- Executable boundary check: concrete Shamir shares, verified filtering, and 1-share failure.
example :
    let vk : Fin 3 → ZMod 11 := fun i => 7 + 3 * shamirPt i
    let corruptZeroShares : Fin 3 → Option (ZMod 11) :=
      fun i => if i = 0 then some 0 else some (5 * vk i)
    let singleShare : Fin 3 → Option (ZMod 11) := fun i => if i = 1 then some (5 * vk 1) else none
    shamirCombine {0, 1} (fun i => some (5 * vk i)) = some (5 * 7) ∧
      shamirCombine {0, 2} (fun i => some (5 * vk i)) = some (5 * 7) ∧
      shamirCombine {1, 2} (fun i => some (5 * vk i)) = some (5 * 7) ∧
      shamirCombine {1} singleShare = none ∧
      (5 * vk 0 ≠ 0) ∧
      (([0, 1, 2] : List (Fin 3)).filter (fun i => i ≠ 0) = [1, 2]) ∧
      corruptZeroShares 0 = some 0 := by
  decide

/-- Concrete `shamirMod11` satisfies accurate blaming (`Definition 22.13`) and PKE correctness
(`Definition 22.11`). -/
theorem shamirMod11_accurateBlaming : shamirMod11.AccurateBlaming := by
  intro keys hkeys i c d σ hσ
  simp only [shamirMod11, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
  rcases hkeys with ⟨s, _, a, _, rfl⟩
  simp only [shamirMod11, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ
  simp only [shamirMod11, hσ, decide_true]

theorem shamirMod11_correct : shamirMod11.Correct := by
  intro keys hkeys m d c hc
  simp only [shamirMod11, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys hc
  rcases hkeys with ⟨s, _, a, _, rfl⟩
  rcases hc with ⟨u, _, rfl⟩
  refine ⟨fun i σ hσ => ?_, fun J hJ σ hσ => ?_⟩
  · simp only [shamirMod11, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ
    simp only [shamirMod11, hσ, decide_true]
  · have hσ' : ∀ i ∈ J, σ i = u * (s + a * shamirPt i) := by
      intro i hi
      have hmem := hσ i hi
      simpa only [shamirMod11, ProbComp.eval_pure, PMF.mem_support_pure_iff] using hmem
    have hver : Finset.univ.filter
        (fun i => shareMatches ((u, m + u * s).fst * (s + a * shamirPt i))
          (shareMap J σ i) = true) = J := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ J
      · simp [shareMap, hi, shareMatches, hσ' i hi]
      · simp [shareMap, hi, shareMatches]
    dsimp only [shamirMod11]
    rw [hver]
    have hcases : J = {0, 1} ∨ J = {0, 2} ∨ J = {1, 2} := by
      have hall : ∀ K : Finset (Fin 3), K.card = 2 → K = {0, 1} ∨ K = {0, 2} ∨ K = {1, 2} := by
        decide
      exact hall J hJ
    rcases hcases with rfl | rfl | rfl
    · have hpts : ([0, 1, 2] : List (Fin 3)).filter
          (fun i => decide (i ∈ ({0, 1} : Finset (Fin 3)))) = [0, 1] := by decide
      have hlag := (shamirMod11_lagrange_all_pairs s a u).left
      have hs0 : shareMap ({0, 1} : Finset (Fin 3)) σ 0 = some (u * (s + a * shamirPt 0)) := by
        simp [shareMap, hσ' 0 (by simp)]
      have hs1 : shareMap ({0, 1} : Finset (Fin 3)) σ 1 = some (u * (s + a * shamirPt 1)) := by
        simp [shareMap, hσ' 1 (by simp)]
      simp only [shamirCombine, show ({0, 1} : Finset (Fin 3)).card = 2 by decide, hpts,
        hs0, hs1]
      rw [hlag]
      simp only [Option.map_some]
      congr 1
      ring
    · have hpts : ([0, 1, 2] : List (Fin 3)).filter
          (fun i => decide (i ∈ ({0, 2} : Finset (Fin 3)))) = [0, 2] := by decide
      have hlag := (shamirMod11_lagrange_all_pairs s a u).right.left
      have hs0 : shareMap ({0, 2} : Finset (Fin 3)) σ 0 = some (u * (s + a * shamirPt 0)) := by
        simp [shareMap, hσ' 0 (by simp)]
      have hs2 : shareMap ({0, 2} : Finset (Fin 3)) σ 2 = some (u * (s + a * shamirPt 2)) := by
        simp [shareMap, hσ' 2 (by simp)]
      simp only [shamirCombine, show ({0, 2} : Finset (Fin 3)).card = 2 by decide, hpts,
        hs0, hs2]
      rw [hlag]
      simp only [Option.map_some]
      congr 1
      ring
    · have hpts : ([0, 1, 2] : List (Fin 3)).filter
          (fun i => decide (i ∈ ({1, 2} : Finset (Fin 3)))) = [1, 2] := by decide
      have hlag := (shamirMod11_lagrange_all_pairs s a u).right.right
      have hs1 : shareMap ({1, 2} : Finset (Fin 3)) σ 1 = some (u * (s + a * shamirPt 1)) := by
        simp [shareMap, hσ' 1 (by simp)]
      have hs2 : shareMap ({1, 2} : Finset (Fin 3)) σ 2 = some (u * (s + a * shamirPt 2)) := by
        simp [shareMap, hσ' 2 (by simp)]
      simp only [shamirCombine, show ({1, 2} : Finset (Fin 3)).card = 2 by decide, hpts,
        hs1, hs2]
      rw [hlag]
      simp only [Option.map_some]
      congr 1
      ring

/-! ### 2. Inconsistent naive-Shamir scheme (vacuous accurate blaming, not consistent) -/

/-- A naive Shamir variant whose `shareVerify` blindly returns `true` for every share. -/
noncomputable def naiveShamirMod11 :
    Scheme (Fin 3) (ZMod 11) (Fin 3 → ZMod 11) (ZMod 11)
      (ZMod 11) (List Bool) (ZMod 11 × ZMod 11) (ZMod 11) where
  threshold := 2
  threshold_pos := by decide
  threshold_le_card := by decide
  keyGen := shamirMod11.keyGen
  encrypt := shamirMod11.encrypt
  shareDecrypt := shamirMod11.shareDecrypt
  shareVerify _ _ _ _ _ _ := true
  combine _ _ c _ shares :=
    let dom := Finset.univ.filter (fun i => (shares i).isSome = true)
    (shamirCombine dom shares).map (fun us => c.snd - us)

theorem naiveShamirMod11_accurateBlaming : naiveShamirMod11.AccurateBlaming := by
  intro _ _ _ _ _ _ _; rfl

theorem naiveShamirMod11_inconsistent :
    let adv : KeyMaterial (Fin 3) (ZMod 11) (Fin 3 → ZMod 11) (ZMod 11) →
        ProbComp (ConsistencyOut (Fin 3) (ZMod 11 × ZMod 11) (List Bool) (ZMod 11)) :=
      fun keys => pure
        ⟨(1, 0), [], shareMap {0, 1} (fun i => if i = 0 then keys.sk 0 + 1 else keys.sk i),
          shareMap {1, 2} keys.sk⟩
    Game.succProbability (ProbComp.eval (naiveShamirMod11.consistencyExperiment adv)) = 1 := by
  intro adv
  have hone : ProbComp.eval (naiveShamirMod11.consistencyExperiment adv) = PMF.pure true := by
    have hkeys : ∀ s a : ZMod 11,
        let sk : Fin 3 → ZMod 11 := fun i => s + a * shamirPt i
        naiveShamirMod11.consistencyWin ⟨s, sk, sk⟩
          ⟨(1, 0), [], shareMap {0, 1} (fun i => if i = 0 then sk 0 + 1 else sk i),
            shareMap {1, 2} sk⟩ = true := by
      intro s a sk
      have hdom₁ : Finset.univ.filter (fun i =>
          (shareMap ({0, 1} : Finset (Fin 3))
            (fun j => if j = 0 then sk 0 + 1 else sk j) i).isSome = true) =
          ({0, 1} : Finset (Fin 3)) := by
        ext i; fin_cases i <;> simp [shareMap]
      have hdom₂ : Finset.univ.filter (fun i =>
          (shareMap ({1, 2} : Finset (Fin 3)) sk i).isSome = true) =
          ({1, 2} : Finset (Fin 3)) := by
        ext i; fin_cases i <;> simp [shareMap]
      have hpts₁ : ([0, 1, 2] : List (Fin 3)).filter
          (fun i => decide (i ∈ ({0, 1} : Finset (Fin 3)))) = [0, 1] := by decide
      have hpts₂ : ([0, 1, 2] : List (Fin 3)).filter
          (fun i => decide (i ∈ ({1, 2} : Finset (Fin 3)))) = [1, 2] := by decide
      have hval₁ : lagrangePair 0 1 (sk 0 + 1) (sk 1) = s + 2 := by
        dsimp only [sk, lagrangePair, shamirPt, Fin.val_zero, Fin.val_one]
        ring_nf
        simp [show (12 : ZMod 11) = 1 by decide, show (22 : ZMod 11) = 0 by decide]
      have hval₂ : lagrangePair 1 2 (sk 1) (sk 2) = s := by
        dsimp only [sk, lagrangePair, shamirPt, Fin.val_one, Fin.val_two]
        ring_nf
        simp [show (12 : ZMod 11) = 1 by decide, show (33 : ZMod 11) = 0 by decide]
      have hdiff : lagrangePair 0 1 (sk 0 + 1) (sk 1) ≠ lagrangePair 1 2 (sk 1) (sk 2) := by
        rw [hval₁, hval₂]
        intro h
        have h2 : (2 : ZMod 11) = 0 := by linear_combination h
        exact absurd h2 (by decide)
      have hv₁ : naiveShamirMod11.ValidShareMap s sk (1, 0) []
          (shareMap {0, 1} (fun i => if i = 0 then sk 0 + 1 else sk i)) := by
        rw [naiveShamirMod11.validShareMap_shareMap_iff]
        exact ⟨by decide, fun _ _ => rfl⟩
      have hv₂ : naiveShamirMod11.ValidShareMap s sk (1, 0) [] (shareMap {1, 2} sk) := by
        rw [naiveShamirMod11.validShareMap_shareMap_iff]
        exact ⟨by decide, fun _ _ => rfl⟩
      have hne : naiveShamirMod11.combine s sk (1, 0) []
            (shareMap {0, 1} (fun i => if i = 0 then sk 0 + 1 else sk i)) ≠
          naiveShamirMod11.combine s sk (1, 0) [] (shareMap {1, 2} sk) := by
        have hs10 : shareMap ({0, 1} : Finset (Fin 3))
            (fun i => if i = 0 then sk 0 + 1 else sk i) 0 = some (sk 0 + 1) := by
          simp [shareMap]
        have hs11 : shareMap ({0, 1} : Finset (Fin 3))
            (fun i => if i = 0 then sk 0 + 1 else sk i) 1 = some (sk 1) := by
          simp [shareMap]
        have hs21 : shareMap ({1, 2} : Finset (Fin 3)) sk 1 = some (sk 1) := by simp [shareMap]
        have hs22 : shareMap ({1, 2} : Finset (Fin 3)) sk 2 = some (sk 2) := by simp [shareMap]
        dsimp only [naiveShamirMod11]
        rw [hdom₁, hdom₂]
        simp only [shamirCombine, show ({0, 1} : Finset (Fin 3)).card = 2 by decide,
          show ({1, 2} : Finset (Fin 3)).card = 2 by decide, hpts₁, hpts₂,
          hs10, hs11, hs21, hs22, Option.map_some]
        intro heq
        apply hdiff
        have hsub : (0 : ZMod 11) - lagrangePair 0 1 (sk 0 + 1) (sk 1) =
            0 - lagrangePair 1 2 (sk 1) (sk 2) := Option.some.inj heq
        linear_combination -hsub
      simp only [Scheme.consistencyWin, Bool.and_eq_true, decide_eq_true_eq,
        naiveShamirMod11.validShareMapBool_eq_true_iff]
      exact ⟨⟨hv₁, hv₂⟩, hne⟩
    have hkg : naiveShamirMod11.keyGen = shamirMod11.keyGen := rfl
    rw [Scheme.consistencyExperiment, hkg]
    simp only [adv, shamirMod11, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
    simp only [hkeys, PMF.bind_const]
  rw [hone]
  simp [Game.succProbability, PMF.pure_apply]

/-- Word-level trivial inconsistent scheme family: `shareVerify` accepts every share, `combine`
returns `shares 0` if present and `shares 1` otherwise, so flipping `shares 0` breaks consistency
with probability `1`. -/
@[expose] def inconsistentWordScheme : WordScheme (Fin 2) where
  threshold := 1
  threshold_pos := by decide
  threshold_le_card := by decide
  keyGen := return ⟨[false], [false], fun _ => [false]⟩
  encrypt _ m _ := return m
  shareDecrypt _ ski c _ := return c ++ ski
  shareVerify _ _ _ _ _ _ := true
  combine _ _ _ _ shares :=
    match shares 0 with
    | some σ => some σ
    | none => shares 1

/-- Constant family wrapper around `inconsistentWordScheme`. -/
@[expose] def inconsistentWordFamily : WordSchemeFamily (Fin 2) := fun _ => inconsistentWordScheme

theorem inconsistentWordFamily_not_consistent : ¬ inconsistentWordFamily.Consistent := by
  let adv : ConsistencyAdversary (Fin 2) := fun _ _ =>
    return ⟨[false], [false], shareMap {0} (fun _ => [true]), shareMap {1} (fun _ => [false])⟩
  have hA : adv.IsPPT :=
    (ComputableInPolyTime.const (⟨[false], [false], shareMap {0} (fun _ => [true]),
      shareMap {1} (fun _ => [false])⟩ :
        ConsistencyOut (Fin 2) (List Bool) (List Bool) (List Bool))).isPPTOn
  refine WordSchemeFamily.not_consistent_of_le_succProbability (c := 1) one_ne_zero adv hA ?_
  intro n
  have hone : ProbComp.eval (consistencyGame inconsistentWordFamily adv n) = PMF.pure true := by
    have hwin : inconsistentWordScheme.consistencyWin ⟨[false], [false], fun _ => [false]⟩
        ⟨[false], [false], shareMap {0} (fun _ => [true]),
          shareMap {1} (fun _ => [false])⟩ = true := by
      simp only [Scheme.consistencyWin, Bool.and_eq_true, decide_eq_true_eq,
        inconsistentWordScheme.validShareMapBool_eq_true_iff]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [inconsistentWordScheme.validShareMap_shareMap_iff]
        exact ⟨by decide, fun _ _ => rfl⟩
      · rw [inconsistentWordScheme.validShareMap_shareMap_iff]
        exact ⟨by decide, fun _ _ => rfl⟩
      · decide
    have hkg : inconsistentWordScheme.keyGen = return ⟨[false], [false], fun _ => [false]⟩ := rfl
    simp only [consistencyGame, Scheme.consistencyExperiment, adv, inconsistentWordFamily,
      hkg, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hwin]
  rw [hone]
  simp [Game.succProbability, PMF.pure_apply]

/-! ### 3. False-blaming scheme refuting `AccurateBlaming`, `Robust`, and `OperationallyRobust` -/

/-- A word scheme whose `shareVerify` rejects every share (`false`), violating accurate blaming. -/
@[expose] def falseBlameWordScheme : WordScheme (Fin 2) where
  threshold := 1
  threshold_pos := by decide
  threshold_le_card := by decide
  keyGen := return ⟨[false], [false], fun _ => [false]⟩
  encrypt _ m _ := return m
  shareDecrypt _ _ _ _ := return [false]
  shareVerify _ _ _ _ _ σ := decide (σ = [true])
  combine _ _ _ _ shares := shares 0

/-- Constant family wrapper around `falseBlameWordScheme`. -/
@[expose] def falseBlameWordFamily : WordSchemeFamily (Fin 2) := fun _ => falseBlameWordScheme

theorem falseBlameWordScheme_not_accurateBlaming : ¬ falseBlameWordScheme.AccurateBlaming := by
  intro hblame
  have hv := hblame ⟨[false], [false], fun _ => [false]⟩
    (by simp [falseBlameWordScheme, ProbComp.eval_pure]) 0 [false] [false] [false]
    (by simp [falseBlameWordScheme, ProbComp.eval_pure])
  simp [falseBlameWordScheme] at hv

theorem falseBlameWordFamily_not_operationallyRobust :
    ¬ falseBlameWordFamily.OperationallyRobust := by
  let adv : WordRobustnessAdversary (Fin 2) :=
    { chooseCorrupt := fun _ => return ∅
      attack := fun _ _ => return ⟨[false], [false], fun _ => none, {0}⟩ }
  have hA : adv.IsPPT :=
    ⟨(ComputableInPolyTime.const (∅ : Finset (Fin 2))).isPPTOn,
      (ComputableInPolyTime.const (⟨[false], [false], fun _ => none, {0}⟩ :
        RobustnessOut (Fin 2) (List Bool) (List Bool) (List Bool))).isPPTOn.isOraclePPTOn⟩
  refine WordSchemeFamily.not_operationallyRobust_of_le_succProbability (c := 1) one_ne_zero adv
    hA ?_
  intro n
  have hone : ProbComp.eval (robustnessGame falseBlameWordFamily adv n) = PMF.pure true := by
    have hcard : (1 : ℕ) ≤ (Finset.univ \ (∅ : Finset (Fin 2))).card := by decide
    have hwin : falseBlameWordScheme.robustnessWin ⟨[false], [false], fun _ => [false]⟩
        ∅ ⟨[false], [false], fun _ => none, {0}⟩ (fun _ => [false]) = true := by
      simp only [Scheme.robustnessWin, Finset.notMem_empty, not_false_eq_true, true_and,
        Bool.or_eq_true, decide_eq_true_eq]
      left
      refine ⟨0, by simp [falseBlameWordScheme]⟩
    have hthresh : falseBlameWordScheme.threshold = 1 := rfl
    have hkg : falseBlameWordScheme.keyGen = return ⟨[false], [false], fun _ => [false]⟩ := rfl
    have hdec : ∀ pk sk c d, falseBlameWordScheme.shareDecrypt pk sk c d = return [false] :=
      fun _ _ _ _ => rfl
    simp only [robustnessGame, adv, falseBlameWordFamily, hthresh, hkg, hdec,
      runWith_norm, pmf_norm, ProbComp.eval_bind, ProbComp.eval_pure, hcard, ↓reduceIte,
      eval_samplePartyTable_const_pure, PMF.pure_bind, hwin]
  rw [hone]
  simp [Game.succProbability, PMF.pure_apply]

/-! ### 4. Leaky scheme failing Attack Game 22.5 and AD-replay boundary checks -/

/-- A plaintext-leaking word scheme (`encrypt pk m d := pure m`). -/
@[expose] def leakyWordScheme : WordScheme (Fin 2) where
  threshold := 2
  threshold_pos := by decide
  threshold_le_card := by decide
  keyGen := return ⟨[false], [false], fun _ => [false]⟩
  encrypt _ m _ := return m
  shareDecrypt _ _ c _ := return c
  shareVerify _ _ _ _ _ _ := true
  combine _ _ c _ _ := some c

/-- Constant family wrapper around `leakyWordScheme`. -/
@[expose] def leakyWordFamily : WordSchemeFamily (Fin 2) := fun _ => leakyWordScheme

theorem leakyWordFamily_not_thresholdCCAADSecure :
    ¬ leakyWordFamily.WordThresholdCCAADSecure := by
  let adv : ThresholdCPAAdversary (Fin 2) :=
    { chooseCorrupt := fun _ => return ∅
      choose := fun _ _ => return ⟨[false], [true], [false], []⟩
      guess := fun _ _ ct => return decide (ct = [true]) }
  have hA : adv.IsPPT := by
    refine ⟨(ComputableInPolyTime.const (∅ : Finset (Fin 2))).isPPTOn,
      (ComputableInPolyTime.const (⟨[false], [true], [false], []⟩ : CPAChoice)).isPPTOn, ?_⟩
    have hct : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.snd.snd)
        (encPair encUnary (encPair encBits encBits)) encBits :=
      (ComputableInPolyTime.snd encUnary (encPair encBits encBits)).snd'
    exact (ComputableInPolyTime.decide_eq' hct (ComputableInPolyTime.const [true])).isPPTOn
  have hencrypt : IsPPTOn encEncryptInput encBits
      (fun p => (leakyWordFamily p.fst).encrypt p.snd.fst p.snd.snd.fst p.snd.snd.snd) := by
    have hm : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List Bool => p.snd.snd.fst)
        encEncryptInput encBits :=
      (ComputableInPolyTime.snd encUnary (encPair encBits (encPair encBits encBits))).snd'.fst'
    exact hm.isPPTOn
  intro hcca
  have hcpa := WordSchemeFamily.thresholdCPA_of_ccaAD hcca hencrypt
  have hneg := hcpa adv hA
  have hadv : ∀ n, (1 : ℝ≥0) ≤ Game.advantage
      (ProbComp.eval (cpaGameOn leakyWordFamily (fun _ m₀ m₁ => m₀.length == m₁.length)
        adv false n))
      (ProbComp.eval (cpaGameOn leakyWordFamily (fun _ m₀ m₁ => m₀.length == m₁.length)
        adv true n)) := by
    intro n
    have h0 : ProbComp.eval (cpaGameOn leakyWordFamily
        (fun _ m₀ m₁ => m₀.length == m₁.length) adv false n) = PMF.pure false := by
      simp [cpaGameOn, adv, leakyWordFamily, leakyWordScheme, ProbComp.eval_pure]
    have h1 : ProbComp.eval (cpaGameOn leakyWordFamily
        (fun _ m₀ m₁ => m₀.length == m₁.length) adv true n) = PMF.pure true := by
      simp [cpaGameOn, adv, leakyWordFamily, leakyWordScheme, ProbComp.eval_pure]
    rw [h0, h1]
    simp [Game.advantage, Game.succProbability, PMF.pure_apply]
  exact not_negligible_const one_ne_zero (negligible_of_le hneg hadv)

-- Boundary tests on `ccaADOracle`:
-- 1. Querying `.shareDecrypt` on AD `[false]` prevents a subsequent `.encrypt` on AD `[false]`.
-- 2. Querying `.shareDecrypt` on a corrupted party returns `[]` without updating `decADs`.
-- 3. Corrupting `corrupt.card ≥ threshold` causes `ccaADGameOn` to output `false` with prob `1`.
example :
    let keys : KeyMaterial (Fin 2) (List Bool) (List Bool) (List Bool) :=
      ⟨[false], [false], fun _ => [true]⟩
    let corrupt : Finset (Fin 2) := {0}
    let ad : List Bool := [false]
    let valid : List Bool → List Bool → Bool := fun _ _ => true
    let qShare0 := ProbComp.eval (ccaADOracle leakyWordScheme keys corrupt valid false
      (.shareDecrypt, encPair encBits (encPair encBits encBits)
        (encFinEnum (Fin 2) 0, [true], ad)) { encADs := [], decADs := [] })
    let qShare1 := ProbComp.eval (ccaADOracle leakyWordScheme keys corrupt valid false
      (.shareDecrypt, encPair encBits (encPair encBits encBits)
        (encFinEnum (Fin 2) 1, [true], ad)) { encADs := [], decADs := [] })
    let qEncAfter := ProbComp.eval (ccaADOracle leakyWordScheme keys corrupt valid false
      (.encrypt, encPair encBits (encPair encBits encBits) ([false], [true], ad))
      { encADs := [], decADs := [ad] })
    qShare0 = PMF.pure ([], { encADs := [], decADs := [] }) ∧
      qShare1 = PMF.pure (encOption encBits (some [true]),
        { encADs := [], decADs := [ad] }) ∧
      qEncAfter = PMF.pure ([], { encADs := [], decADs := [ad] }) := by
  simp only [ccaADOracle, leakyWordScheme, encPair_apply, encBits_apply, encOption_some]
  refine ⟨congrArg PMF.pure rfl, congrArg PMF.pure ?_, congrArg PMF.pure rfl⟩
  simp only [Prod.mk.injEq, CCAADState.mk.injEq]
  exact ⟨by decide, by decide, by decide⟩

theorem oversize_corruption_ccaADGameOn_zero :
    let adv : CCAADAdversary (Fin 2) :=
      { chooseCorrupt := fun _ => return Finset.univ
        attack := fun _ _ => return true }
    ProbComp.eval (ccaADGameOn leakyWordFamily (fun _ _ _ => true) adv false 0) =
      PMF.pure false := by
  simp [ccaADGameOn, leakyWordFamily, leakyWordScheme, ProbComp.eval_pure]

end ThresholdDecryptionTests
