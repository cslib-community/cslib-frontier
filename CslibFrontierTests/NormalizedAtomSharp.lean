/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
-- upstream: candidate

import CslibFrontier.Computability.LogSpaceDerandomization.NormalizedAtomRows.RequestSharp

/-! A zero-start actual increment consumes the sharp no-overflow comparison at a positive
floor. This tests the weighted preloss/final-error conclusion with exact raw prefixes. -/

open Finset Cslib Matrix Cslib.LogSpaceDerandomization Cslib.RowCompression
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.NormalizedRow
open scoped BigOperators

namespace NormalizedAtomSharpTests

private lemma singleton_rank (HP : FourthRootHierarchyParams 16 1 16 32 8)
    (d : Unit → ℝ) : kthLargest HP.K univ d = 0 := by
  apply le_antisymm _ kthLargest_nonneg
  apply le_of_not_gt
  intro h
  have hh := (lt_kthLargest_iff (rank_pos HP) (le_refl (0 : ℝ))).mp h
  have hc := card_filter_le (s := (univ : Finset Unit)) (p := fun y => 0 < d y)
  have hk := rank_gt_one HP
  simp only [card_univ, Fintype.card_unit] at hc
  omega

/-- An exact first raw prefix gives zero root discrepancy after actual positive-floor
compression, starting from the zero state. The true first entry can be arbitrarily large. -/
theorem exact_increment (HP : FourthRootHierarchyParams 16 1 16 32 8)
    (D : ℝ) (hD : 0 ≤ D) :
    let scale := HP.η / 2
    let ζ := scale / 4
    let w : Unit → Fin 2 → ℝ := fun _ ν => if ν = 0 then D else ζ * (3/4 : ℝ)
    let a := iterate univ (fun _ => HP.K) (fun _ => HP.K) (dyadicFloor scale 1)
      (fun _ => w) ⟨0, 0⟩ 1
    stateRootError (output HP ζ) univ HP.K a ⟨0, w⟩ () = 0 := by
  classical
  let scale := HP.η / 2
  let ζ := scale / 4
  let w : Unit → Fin 2 → ℝ := fun _ ν => if ν = 0 then D else ζ * (3/4 : ℝ)
  have hs : 0 < scale := half_pos HP.η_pos
  have hζ : 0 < ζ := div_pos hs (by norm_num)
  have hmargin : scale ≤ HP.η := by dsimp only [scale]; linarith [HP.η_pos]
  obtain ⟨_, hfun⟩ := exists_rowFunction HP hζ
  obtain ⟨Cf, _, hfinal⟩ := hfun.sharp_noOverflow (rank_pos HP) hs hmargin
  obtain ⟨Cp, _, hbound⟩ := hfinal scale hs le_rfl
  have hno : ∀ i < 1, stepThreshold univ (fun _ => HP.K) (fun _ => HP.K)
      (dyadicFloor scale 1) (fun _ => w) (⟨0, 0⟩ : State Unit) i ≤ dyadicFloor scale 1 i := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    simp only [stepThreshold, inputRow, iterate_zero, zero_add, threshold, singleton_rank HP]
    rw [max_eq_left (dyadicFloor_nonneg hs.le 1 0),
      max_eq_right (dyadicFloor_nonneg hs.le 1 0)]
  have he (i : ℕ) (_hi : i < 1) (y : Unit) (_hy : y ∈ (univ : Finset Unit))
      (_hd : scale / 2 ≤ w y 0) :
      clippedError (w y 0) (w y 1) (uncompressedRow (fun _ => w) 0 (i+1) y) ≤ 0 := by
    have hi0 : i = 0 := by omega
    subst i
    have hw : uncompressedRow (fun _ => w) 0 1 y = w y := by
      funext ν
      simp only [uncompressedRow, sum_range_one, Pi.zero_apply, zero_add]
    rw [hw, clippedError_self (w y 0) (w y 1) (w y) rfl rfl]
  have hf : ∀ y ∈ (univ : Finset Unit),
      clippedError (w y 0) (w y 1) (uncompressedRow (fun _ => w) 0 1 y) ≤ 0 := by
    intro y hy
    have hw : uncompressedRow (fun _ => w) 0 1 y = w y := by
      funext ν
      simp only [uncompressedRow, sum_range_one, Pi.zero_apply, zero_add]
    rw [hw, clippedError_self (w y 0) (w y 1) (w y) rfl rfl]
  have hb := hbound univ (fun _ => HP.K) (fun _ => w) 0 w 1 hno
    (fun _ _ => hD) (fun _ => 0) (by intros; exact le_rfl) he 0 le_rfl hf () (mem_univ _)
  simp only [mul_zero, sum_const_zero, add_zero] at hb
  exact abs_nonpos_iff.mp hb

/-- Extracting `Cfinal` and `Cpre` once from `normalizedRequest_sharp_noOverflow` yields a single
pair of constants that instantiates both `(P = 2, J = 2, V = Fin 1)` and
`(P = 3, J = 3, V = Fin 4)`. -/
theorem uniform_noOverflow_two_instances (HP : FourthRootHierarchyParams 16 1 16 32 8) :
    let scale := HP.η / 2
    let ζ := scale / 4
    let r2 : HierarchyParams.HierarchyTask.Request 0 (Fin 2) (ZMod 2) :=
      ⟨.row 0 .base, ⟨0, 1, []⟩, ⟨1, 1, []⟩, ⟨1, 1, []⟩⟩
    let r3 : HierarchyParams.HierarchyTask.Request 0 (Fin 3) (ZMod 3) :=
      ⟨.row 0 .base, ⟨0, 1, []⟩, ⟨1, 1, []⟩, ⟨1, 1, []⟩⟩
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ Cfinal Cpre : ℝ, 0 ≤ Cfinal ∧ 0 ≤ Cpre ∧
      (∀ (σ : HierarchyParams.H4RankEnvironment.Environment 2 2) (x y : Fin 1),
        let s := ({z | r2.terminal.retains (HierarchyParams.H4RankEnvironment.channels (0 : ZMod 2))
          σ ((fun _ : Fin 1 => (0 : ZMod 2)) z)} : Finset (Fin 1))
        y ∈ s →
        let signals := HierarchyParams.H4RankEnvironment.requestSignals ζ (0 : ZMod 2)
          (fun _ : Fin 1 => (0 : ZMod 2)) r2 0 0 σ x
        let a := iterate s (fun _ => HP.K) (fun _ => HP.K) (dyadicFloor scale 0) (fun _ => 0)
          ⟨0, signals⟩ 0
        |(if r2.usage.retains (HierarchyParams.H4RankEnvironment.channels (0 : ZMod 2)) σ 0 then
            output HP ζ (a.row y 0) (a.row y 1) (firstRank s HP.K a.defaultValue a.row)
          else 0) ^ (4⁻¹ : ℝ) -
          HierarchyParams.H4RankEnvironment.normalizedRequest (0 : ZMod 2)
            (fun _ : Fin 1 => (0 : ZMod 2)) r2 HP.toHierarchyParams.atomCutoff HP.ρ HP.K
            0 0 σ x y ^ (4⁻¹ : ℝ)| ≤
          Cpre * ∑ i ∈ range 0, dyadicFloor scale 0 i * (0 : ℝ) + Cfinal * 0) ∧
      (∀ (σ : HierarchyParams.H4RankEnvironment.Environment 3 3) (x y : Fin 4),
        let s := ({z | r3.terminal.retains (HierarchyParams.H4RankEnvironment.channels (0 : ZMod 3))
          σ (z.val : ZMod 3)} : Finset (Fin 4))
        y ∈ s →
        let signals := HierarchyParams.H4RankEnvironment.requestSignals ζ (0 : ZMod 3)
          (fun v : Fin 4 => (v.val : ZMod 3)) r3 0 0 σ x
        let a := iterate s (fun _ => HP.K) (fun _ => HP.K) (dyadicFloor scale 0) (fun _ => 0)
          ⟨0, signals⟩ 0
        |(if r3.usage.retains (HierarchyParams.H4RankEnvironment.channels (0 : ZMod 3)) σ
            (y.val : ZMod 3) then
            output HP ζ (a.row y 0) (a.row y 1) (firstRank s HP.K a.defaultValue a.row)
          else 0) ^ (4⁻¹ : ℝ) -
          HierarchyParams.H4RankEnvironment.normalizedRequest (0 : ZMod 3)
            (fun v : Fin 4 => (v.val : ZMod 3)) r3 HP.toHierarchyParams.atomCutoff HP.ρ HP.K
            0 0 σ x y ^ (4⁻¹ : ℝ)| ≤
          Cpre * ∑ i ∈ range 0, dyadicFloor scale 0 i * (0 : ℝ) + Cfinal * 0) := by
  classical
  let scale := HP.η / 2
  let ζ := scale / 4
  have hs : 0 < scale := half_pos HP.η_pos
  have hζ : 0 < ζ := div_pos hs (by norm_num)
  have hmargin : scale ≤ HP.η := by dsimp only [scale]; linarith [HP.η_pos]
  obtain ⟨Cf, hCf, hno⟩ :=
    HierarchyParams.H4RankEnvironment.normalizedRequest_sharp_noOverflow HP hζ hs hmargin
  obtain ⟨Cp, hCp, hbound⟩ := hno scale hs le_rfl
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨Cf, Cp, hCf, hCp, fun σ x y hy => ?_, fun σ x y hy => ?_⟩
  · exact hbound (P := 2) (J := 2) (V := Fin 1) (0 : ZMod 2) (fun _ => 0)
      ⟨.row 0 .base, ⟨0, 1, []⟩, ⟨1, 1, []⟩, ⟨1, 1, []⟩⟩ ⟨by decide, rfl, rfl⟩
      0 0 0 0 σ x (fun _ => HP.K) (fun _ => 0) 0
      (fun _ hi => (Nat.not_lt_zero _ hi).elim) (fun _ _ => by simp only [Pi.zero_apply,
        Matrix.zero_apply, zero_div, le_rfl])
      (fun _ => 0) (fun _ _ => le_rfl) (fun _ hi => (Nat.not_lt_zero _ hi).elim)
      0 le_rfl (fun _ _ => by simp only [uncompressedRow, sum_range_zero, add_zero,
        clippedError_self, le_rfl])
      y hy
  · exact hbound (P := 3) (J := 3) (V := Fin 4) (0 : ZMod 3) (fun v => (v.val : ZMod 3))
      ⟨.row 0 .base, ⟨0, 1, []⟩, ⟨1, 1, []⟩, ⟨1, 1, []⟩⟩ ⟨by decide, rfl, rfl⟩
      0 0 0 0 σ x (fun _ => HP.K) (fun _ => 0) 0
      (fun _ hi => (Nat.not_lt_zero _ hi).elim) (fun _ _ => by simp only [Pi.zero_apply,
        Matrix.zero_apply, zero_div, le_rfl])
      (fun _ => 0) (fun _ _ => le_rfl) (fun _ hi => (Nat.not_lt_zero _ hi).elim)
      0 le_rfl (fun _ _ => by simp only [uncompressedRow, sum_range_zero, add_zero,
        clippedError_self, le_rfl])
      y hy

/-- Extracting `Ctail` and `Cpre` once from `normalizedRequest_sharp_firstOverflow` yields a single
pair of constants that specializes to both `(P = 2, J = 2, V = Fin 1)` and
`(P = 3, J = 3, V = Fin 4)`. -/
theorem uniform_firstOverflow_two_instances (HP : FourthRootHierarchyParams 16 1 16 32 8) :
    let scale := min (HP.η / 2) (HP.toHierarchyParams.atomCap / 10000)
    let ζ := scale / 4
    let r2 : HierarchyParams.HierarchyTask.Request 0 (Fin 2) (ZMod 2) :=
      ⟨.row 0 .base, ⟨0, 1, []⟩, ⟨1, 1, []⟩, ⟨1, 1, []⟩⟩
    let r3 : HierarchyParams.HierarchyTask.Request 0 (Fin 3) (ZMod 3) :=
      ⟨.row 0 .base, ⟨0, 1, []⟩, ⟨1, 1, []⟩, ⟨1, 1, []⟩⟩
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ Ctail Cpre : ℝ, 0 ≤ Ctail ∧ 0 ≤ Cpre ∧
      (∀ (raw prep trueRaw truePrep :
          HierarchyParams.H4RankEnvironment.Environment 2 2 → Matrix (Fin 1) (Fin 1) ℝ)
        (σ : HierarchyParams.H4RankEnvironment.Environment 2 2) (x : Fin 1) (n : ℕ → ℕ)
        (Δ : ℕ → Fin 1 → Fin 2 → ℝ) (m j : ℕ), j < m →
        let s := ({z | r2.terminal.retains (HierarchyParams.H4RankEnvironment.channels (0 : ZMod 2))
          σ ((fun _ : Fin 1 => (0 : ZMod 2)) z)} : Finset (Fin 1))
        let signals := HierarchyParams.H4RankEnvironment.requestSignals ζ (0 : ZMod 2)
          (fun _ : Fin 1 => (0 : ZMod 2)) r2 raw prep σ x
        let truth := HierarchyParams.H4RankEnvironment.requestSignals ζ (0 : ZMod 2)
          (fun _ : Fin 1 => (0 : ZMod 2)) r2 trueRaw truePrep σ x
        IsFirstOverflow s n (fun _ => HP.K) (dyadicFloor scale m) Δ ⟨0, signals⟩ j →
        (∀ y ∈ s, 0 ≤ trueRaw σ x y / r2.terminal.rate) →
        (∀ τ a b, truePrep τ a b ∈ Set.Icc 0 1) →
        (∀ i, j ≤ i → i < m → HP.K ≤ n i) →
        ∀ ε : ℕ → ℝ, (∀ i < m, 0 ≤ ε i) →
        (∀ i < j, ∀ y ∈ s, scale / 2 ≤ truth y 0 →
          clippedError (truth y 0) (truth y 1) (uncompressedRow Δ signals (i + 1) y) ≤ ε i) →
        (∀ i, j ≤ i → i < m → ∀ y ∈ s,
          clippedError (truth y 0) (truth y 1) (uncompressedRow Δ signals (i + 1) y) ≤ ε i) →
        ∀ y ∈ s,
        let a := iterate s n (fun _ => HP.K) (dyadicFloor scale m) Δ ⟨0, signals⟩ m
        |(if r2.usage.retains (HierarchyParams.H4RankEnvironment.channels (0 : ZMod 2)) σ 0 then
            output HP ζ (a.row y 0) (a.row y 1) (firstRank s HP.K a.defaultValue a.row)
          else 0) ^ (4⁻¹ : ℝ) -
          HierarchyParams.H4RankEnvironment.normalizedRequest (0 : ZMod 2)
            (fun _ : Fin 1 => (0 : ZMod 2)) r2 HP.toHierarchyParams.atomCutoff HP.ρ HP.K
            trueRaw truePrep σ x y ^ (4⁻¹ : ℝ)| ≤
          Cpre * ∑ i ∈ range j, dyadicFloor scale m i * ε i +
            Ctail * ∑ i ∈ Ico j m, 28 ^ (m - i) * ε i) ∧
      (∀ (raw prep trueRaw truePrep :
          HierarchyParams.H4RankEnvironment.Environment 3 3 → Matrix (Fin 4) (Fin 4) ℝ)
        (σ : HierarchyParams.H4RankEnvironment.Environment 3 3) (x : Fin 4) (n : ℕ → ℕ)
        (Δ : ℕ → Fin 4 → Fin 2 → ℝ) (m j : ℕ), j < m →
        let s := ({z | r3.terminal.retains (HierarchyParams.H4RankEnvironment.channels (0 : ZMod 3))
          σ (z.val : ZMod 3)} : Finset (Fin 4))
        let signals := HierarchyParams.H4RankEnvironment.requestSignals ζ (0 : ZMod 3)
          (fun v : Fin 4 => (v.val : ZMod 3)) r3 raw prep σ x
        let truth := HierarchyParams.H4RankEnvironment.requestSignals ζ (0 : ZMod 3)
          (fun v : Fin 4 => (v.val : ZMod 3)) r3 trueRaw truePrep σ x
        IsFirstOverflow s n (fun _ => HP.K) (dyadicFloor scale m) Δ ⟨0, signals⟩ j →
        (∀ y ∈ s, 0 ≤ trueRaw σ x y / r3.terminal.rate) →
        (∀ τ a b, truePrep τ a b ∈ Set.Icc 0 1) →
        (∀ i, j ≤ i → i < m → HP.K ≤ n i) →
        ∀ ε : ℕ → ℝ, (∀ i < m, 0 ≤ ε i) →
        (∀ i < j, ∀ y ∈ s, scale / 2 ≤ truth y 0 →
          clippedError (truth y 0) (truth y 1) (uncompressedRow Δ signals (i + 1) y) ≤ ε i) →
        (∀ i, j ≤ i → i < m → ∀ y ∈ s,
          clippedError (truth y 0) (truth y 1) (uncompressedRow Δ signals (i + 1) y) ≤ ε i) →
        ∀ y ∈ s,
        let a := iterate s n (fun _ => HP.K) (dyadicFloor scale m) Δ ⟨0, signals⟩ m
        |(if r3.usage.retains (HierarchyParams.H4RankEnvironment.channels (0 : ZMod 3)) σ
            (y.val : ZMod 3) then
            output HP ζ (a.row y 0) (a.row y 1) (firstRank s HP.K a.defaultValue a.row)
          else 0) ^ (4⁻¹ : ℝ) -
          HierarchyParams.H4RankEnvironment.normalizedRequest (0 : ZMod 3)
            (fun v : Fin 4 => (v.val : ZMod 3)) r3 HP.toHierarchyParams.atomCutoff HP.ρ HP.K
            trueRaw truePrep σ x y ^ (4⁻¹ : ℝ)| ≤
          Cpre * ∑ i ∈ range j, dyadicFloor scale m i * ε i +
            Ctail * ∑ i ∈ Ico j m, 28 ^ (m - i) * ε i) := by
  classical
  let scale := min (HP.η / 2) (HP.toHierarchyParams.atomCap / 10000)
  let ζ := scale / 4
  have hatom_pos : 0 < HP.toHierarchyParams.atomCap :=
    lt_trans HP.θ_pos (lt_of_lt_of_le HP.θ_lt_θ₂
      ((le_max_right _ _).trans HP.toHierarchyParams.atomCap_gt.le))
  have hs : 0 < scale := lt_min (half_pos HP.η_pos) (by positivity)
  have hζ : 0 < ζ := div_pos hs (by norm_num)
  have hmargin : scale ≤ HP.η := (min_le_left _ _).trans (by linarith [HP.η_pos])
  have hsmall : ζ ≤ scale / 2 := by dsimp only [ζ]; linarith
  have hcapscale : scale ≤ HP.toHierarchyParams.atomCap / 10000 := min_le_right _ _
  obtain ⟨Ct, hCt, hfo⟩ := HierarchyParams.H4RankEnvironment.normalizedRequest_sharp_firstOverflow
    HP hζ hs hmargin hsmall hcapscale
  obtain ⟨Cp, hCp, hbound⟩ := hfo scale hs le_rfl
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨Ct, Cp, hCt, hCp,
    fun raw prep trueRaw truePrep σ x n Δ m j hj hover hd hc hn ε hε hp ht y hy =>
      hbound (P := 2) (J := 2) (V := Fin 1) (0 : ZMod 2) (fun _ => 0)
        ⟨.row 0 .base, ⟨0, 1, []⟩, ⟨1, 1, []⟩, ⟨1, 1, []⟩⟩ ⟨by decide, rfl, rfl⟩
        raw prep trueRaw truePrep σ x n Δ m j hj hover hd hc hn ε hε hp ht y hy,
    fun raw prep trueRaw truePrep σ x n Δ m j hj hover hd hc hn ε hε hp ht y hy =>
      hbound (P := 3) (J := 3) (V := Fin 4) (0 : ZMod 3) (fun v => (v.val : ZMod 3))
        ⟨.row 0 .base, ⟨0, 1, []⟩, ⟨1, 1, []⟩, ⟨1, 1, []⟩⟩ ⟨by decide, rfl, rfl⟩
        raw prep trueRaw truePrep σ x n Δ m j hj hover hd hc hn ε hε hp ht y hy⟩

end NormalizedAtomSharpTests
