/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.IntegerMultWireLB.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

/-!
# Structural invariants, symmetry, and reachability for arbitrary-gate circuits

This module establishes the foundational structural invariants of unpruned, non-layered
`ArbCircuit` DAGs without any circuit-pruning preprocessing pass:

1. **Input-swap symmetry (`ArbCircuit.swapAB`):** preserves depth, live/layer gate sets,
   internal fan-out, wire count, `wiresM1ToGe2`, `ComputesMult`, and `ComputesConv`.
2. **Unconditional linear baseline (`ArbCircuit.wireCount_ge_n_of_oneHotShift`):** every circuit
   computing `SHIFT_n^{one-hot}` satisfies `n ≤ C.wireCount`.
3. **Depth conservation & constant-gate invariance:** `inputDepth v + maxDistToY v ≤ depth` on
   live gates, constant behavior at `inputDepth v = 0`, and automatic zero internal fan-out at
   depth `≤ 2` on `liveGates` and depth `≤ 3` on `layerGe2Gates`.
4. **Reachability cascade bound (`ArbCircuit.card_reachIn_le`):** bounds `|(C.reachIn U v)|` by
   `∑_{r ≤ R - ℓ(v)} Δ^r` under internal fan-out `Δ` on `U`.
5. **Disjoint wire-class inequalities:** reusable bounds relating `wiresBM`, `wiresM1ToGe2`,
   `wiresAMToY`, and `wireCount`.
-/

public section

namespace Cslib.Circuits.Boolean.IntegerMultWireLB

open Finset Cslib

/-! ## Input-Swap Symmetry -/

/-- Swap the roles of inputs `A` and `B` in an `ArbCircuit`. -/
abbrev ArbCircuit.swapAB {n m : ℕ} (C : ArbCircuit n m) : ArbCircuit n m where
  numInternal := C.numInternal
  inAM := C.inBM
  inBM := C.inAM
  inMM := C.inMM
  acyclic := C.acyclic
  gateM := fun v fA fB fM => C.gateM v fB fA fM
  inAY := C.inBY
  inBY := C.inAY
  inMY := C.inMY
  gateY := fun j fA fB fM => C.gateY j fB fA fM

/-- Internal gate evaluation under `swapAB` exchanges `(a, b)`. -/
theorem ArbCircuit.evalM_swapAB {n m : ℕ} (C : ArbCircuit n m) (a b : BitString n)
    (v : Fin C.numInternal) :
    C.swapAB.evalM a b v = C.evalM b a v := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    rw [ArbCircuit.evalM_def C.swapAB, ArbCircuit.evalM_def C]
    dsimp [ArbCircuit.swapAB]
    congr 1
    funext u
    exact ih u.val.val (by have := C.acyclic v u.val u.property; omega) u.val rfl

/-- Output gate evaluation under `swapAB` exchanges `(a, b)`. -/
theorem ArbCircuit.evalY_swapAB {n m : ℕ} (C : ArbCircuit n m) (a b : BitString n) (j : Fin m) :
    C.swapAB.evalY a b j = C.evalY b a j := by
  unfold ArbCircuit.evalY
  dsimp [ArbCircuit.swapAB]
  congr 1
  funext u
  exact C.evalM_swapAB a b u.val

/-- `swapAB` preserves `inputDepth`. -/
theorem ArbCircuit.inputDepth_swapAB {n m : ℕ} (C : ArbCircuit n m) (v : Fin C.numInternal) :
    C.swapAB.inputDepth v = C.inputDepth v := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    rw [ArbCircuit.inputDepth_def C.swapAB, ArbCircuit.inputDepth_def C]
    have hsup : (C.swapAB.inMM v).sup (fun u =>
        if h : u ∈ C.swapAB.inMM v then
          let d := C.swapAB.inputDepth u
          if d = 0 then 0 else d + 1
        else 0) =
      (C.inMM v).sup (fun u =>
        if h : u ∈ C.inMM v then
          let d := C.inputDepth u
          if d = 0 then 0 else d + 1
        else 0) := by
      apply Finset.sup_congr rfl
      intro u hu
      have hu' : u ∈ C.inMM v := hu
      simp only [hu', ↓reduceDIte]
      rw [ih u.val (by have := C.acyclic v u hu'; omega) u rfl]
    dsimp only []
    rw [hsup]
    have hor : ((C.swapAB.inAM v).Nonempty ∨ (C.swapAB.inBM v).Nonempty) ↔
        ((C.inAM v).Nonempty ∨ (C.inBM v).Nonempty) := by
      dsimp [ArbCircuit.swapAB]; exact or_comm
    simp [hor]

/-- `swapAB` preserves `outDepth`. -/
theorem ArbCircuit.outDepth_swapAB {n m : ℕ} (C : ArbCircuit n m) (j : Fin m) :
    C.swapAB.outDepth j = C.outDepth j := by
  unfold ArbCircuit.outDepth
  have hsup : (C.swapAB.inMY j).sup (fun u =>
      let d := C.swapAB.inputDepth u
      if d = 0 then 0 else d + 1) =
    (C.inMY j).sup (fun u =>
      let d := C.inputDepth u
      if d = 0 then 0 else d + 1) := by
    apply Finset.sup_congr rfl
    intro u _
    rw [C.inputDepth_swapAB u]
  dsimp only []
  rw [hsup]
  have hor : ((C.swapAB.inAY j).Nonempty ∨ (C.swapAB.inBY j).Nonempty) ↔
      ((C.inAY j).Nonempty ∨ (C.inBY j).Nonempty) := by
    dsimp [ArbCircuit.swapAB]; exact or_comm
  simp [hor]

/-- `swapAB` preserves circuit `depth`. -/
theorem ArbCircuit.depth_swapAB {n m : ℕ} (C : ArbCircuit n m) :
    C.swapAB.depth = C.depth := by
  unfold ArbCircuit.depth
  apply Finset.sup_congr rfl
  intro j _
  exact C.outDepth_swapAB j

/-- `swapAB` preserves `maxDistToY`. -/
theorem ArbCircuit.maxDistToY_swapAB {n m : ℕ} (C : ArbCircuit n m) (v : Fin C.numInternal) :
    C.swapAB.maxDistToY v = C.maxDistToY v := by
  induction hv : C.numInternal - 1 - v.val using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    rw [ArbCircuit.maxDistToY_def C.swapAB, ArbCircuit.maxDistToY_def C]
    have hsup : (Finset.univ.filter
        (fun w : Fin C.swapAB.numInternal => v ∈ C.swapAB.inMM w)).sup (fun w =>
        if h : v ∈ C.swapAB.inMM w then
          let d := C.swapAB.maxDistToY w
          if d = 0 then 0 else d + 1
        else 0) =
      (Finset.univ.filter (fun w : Fin C.numInternal => v ∈ C.inMM w)).sup (fun w =>
        if h : v ∈ C.inMM w then
          let d := C.maxDistToY w
          if d = 0 then 0 else d + 1
        else 0) := by
      apply Finset.sup_congr rfl
      intro w hw
      have hmem : v ∈ C.inMM w := (Finset.mem_filter.mp hw).right
      simp only [hmem, ↓reduceDIte]
      have hlt := C.acyclic w v hmem
      rw [ih (C.numInternal - 1 - w.val) (by omega) w rfl]
    dsimp only []
    rw [hsup]

/-- `swapAB` preserves `liveGates`. -/
theorem ArbCircuit.liveGates_swapAB {n m : ℕ} (C : ArbCircuit n m) :
    C.swapAB.liveGates = C.liveGates := by
  ext v
  simp only [ArbCircuit.liveGates, mem_filter, mem_univ, true_and]
  rw [C.inputDepth_swapAB v, C.maxDistToY_swapAB v]

/-- `swapAB` preserves `layer1Gates`. -/
theorem ArbCircuit.layer1Gates_swapAB {n m : ℕ} (C : ArbCircuit n m) :
    C.swapAB.layer1Gates = C.layer1Gates := by
  ext v
  simp only [ArbCircuit.layer1Gates, mem_filter]
  rw [C.liveGates_swapAB, C.inputDepth_swapAB v]

/-- `swapAB` preserves `layerGe2Gates`. -/
theorem ArbCircuit.layerGe2Gates_swapAB {n m : ℕ} (C : ArbCircuit n m) :
    C.swapAB.layerGe2Gates = C.layerGe2Gates := by
  ext v
  simp only [ArbCircuit.layerGe2Gates, mem_filter]
  rw [C.liveGates_swapAB, C.inputDepth_swapAB v]

/-- `swapAB` preserves `InternalFanOutLe`. -/
theorem ArbCircuit.internalFanOutLe_swapAB {n m : ℕ} (C : ArbCircuit n m)
    (U : Finset (Fin C.numInternal)) (Δ : ℕ) :
    C.swapAB.InternalFanOutLe U Δ ↔ C.InternalFanOutLe U Δ := Iff.rfl

/-- `swapAB` preserves total `wireCount`. -/
theorem ArbCircuit.wireCount_swapAB {n m : ℕ} (C : ArbCircuit n m) :
    C.swapAB.wireCount = C.wireCount := by
  unfold ArbCircuit.wireCount
  dsimp [ArbCircuit.swapAB]
  congr 1
  · apply Finset.sum_congr rfl; intro v _; omega
  · apply Finset.sum_congr rfl; intro j _; omega

/-- `swapAB` preserves `wiresM1ToGe2`. -/
theorem ArbCircuit.wiresM1ToGe2_swapAB {n m : ℕ} (C : ArbCircuit n m) :
    C.swapAB.wiresM1ToGe2 = C.wiresM1ToGe2 := by
  unfold ArbCircuit.wiresM1ToGe2
  rw [C.layerGe2Gates_swapAB, C.layer1Gates_swapAB]

/-- `swapAB` preserves `ComputesMult`. -/
theorem ArbCircuit.computesMult_swapAB {n : ℕ} {C : ArbCircuit n (2 * n)}
    (h : C.ComputesMult) : C.swapAB.ComputesMult := by
  intro a b j
  rw [C.evalY_swapAB, h b a j, multBits_comm]

/-- `swapAB` preserves `ComputesConv`. -/
theorem ArbCircuit.computesConv_swapAB {n : ℕ} {C : ArbCircuit n (2 * n - 1)}
    (h : C.ComputesConv) : C.swapAB.ComputesConv := by
  intro a b j
  rw [C.evalY_swapAB, h b a j, convBits_comm]

/-! ## Linear Wire Baseline and Depth Invariants -/

/-- Unconditional baseline: any circuit computing `SHIFT_n^{one-hot}` has at least `n` wires. -/
theorem ArbCircuit.wireCount_ge_n_of_oneHotShift {n m : ℕ} (hn : 1 ≤ n)
    {C : ArbCircuit n m} (hcomp : C.ComputesOneHotShift) :
    n ≤ C.wireCount := by
  rcases hcomp with ⟨hm, _, hshift⟩
  let s0 : Fin n := ⟨0, by omega⟩
  have hdeg : ∀ i : Fin n,
      1 ≤ (Finset.univ.filter (fun v : Fin C.numInternal => i ∈ C.inAM v)).card +
          (Finset.univ.filter (fun j : Fin m => i ∈ C.inAY j)).card := by
    intro i
    by_contra h0
    have hM0 : ∀ v : Fin C.numInternal, i ∉ C.inAM v := by
      intro v hv
      have : 1 ≤ (Finset.univ.filter (fun v : Fin C.numInternal => i ∈ C.inAM v)).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
      omega
    have hY0 : ∀ j : Fin m, i ∉ C.inAY j := by
      intro j hj
      have : 1 ≤ (Finset.univ.filter (fun j : Fin m => i ∈ C.inAY j)).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      omega
    have hevalM : ∀ v : Fin C.numInternal,
        C.evalM (Pi.single i true) (Pi.single s0 true) v =
          C.evalM (fun _ => false) (Pi.single s0 true) v := by
      intro v
      induction hv : v.val using Nat.strong_induction_on generalizing v with
      | _ k ih =>
        conv_lhs => rw [ArbCircuit.evalM]
        conv_rhs => rw [ArbCircuit.evalM]
        congr 1
        · funext x
          have hne : x.val ≠ i := fun heq => hM0 v (heq ▸ x.property)
          rw [Pi.single_eq_of_ne hne]; rfl
        · funext u
          exact ih u.val.val (by have := C.acyclic v u.val u.property; omega) u.val rfl
    let j0 : Fin (2 * n - 1) := ⟨i.val, by omega⟩
    have hevalY : C.evalY (Pi.single i true) (Pi.single s0 true) ⟨j0.val, by omega⟩ =
        C.evalY (fun _ => false) (Pi.single s0 true) ⟨j0.val, by omega⟩ := by
      unfold ArbCircuit.evalY
      congr 1
      · funext x
        have hne : x.val ≠ i := fun heq => hY0 ⟨j0.val, by omega⟩ (heq ▸ x.property)
        rw [Pi.single_eq_of_ne hne]; rfl
      · funext u
        exact hevalM u.val
    rw [hshift (Pi.single i true) s0 j0, hshift (fun _ => false) s0 j0] at hevalY
    have hcond : s0.val ≤ j0.val ∧ j0.val < s0.val + n := by dsimp [s0, j0]; omega
    rw [dite_eq_left hcond, dite_eq_left hcond] at hevalY
    have hidx : (⟨j0.val - s0.val, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [s0, j0])
    rw [hidx, Pi.single_eq_same] at hevalY
    exact Bool.noConfusion hevalY
  have hsum : n ≤
      (∑ i : Fin n, (Finset.univ.filter (fun v : Fin C.numInternal => i ∈ C.inAM v)).card) +
      (∑ i : Fin n, (Finset.univ.filter (fun j : Fin m => i ∈ C.inAY j)).card) := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, ((Finset.univ.filter (fun v : Fin C.numInternal => i ∈ C.inAM v)).card +
            (Finset.univ.filter (fun j : Fin m => i ∈ C.inAY j)).card) :=
          Finset.sum_le_sum (fun i _ => hdeg i)
      _ = _ := Finset.sum_add_distrib
  rw [sum_card_filter_mem_eq_sum_card Finset.univ C.inAM,
      sum_card_filter_mem_eq_sum_card Finset.univ C.inAY] at hsum
  have hle1 : ∑ v : Fin C.numInternal, (C.inAM v).card ≤
      ∑ v : Fin C.numInternal, ((C.inAM v).card + (C.inBM v).card + (C.inMM v).card) :=
    Finset.sum_le_sum (fun v _ => by omega)
  have hle2 : ∑ j : Fin m, (C.inAY j).card ≤
      ∑ j : Fin m, ((C.inAY j).card + (C.inBY j).card + (C.inMY j).card) :=
    Finset.sum_le_sum (fun j _ => by omega)
  unfold ArbCircuit.wireCount
  omega

/-- Any gate with an incoming `A`-wire has `inputDepth ≥ 1`. -/
theorem ArbCircuit.inputDepth_pos_of_mem_inA {n m : ℕ} (C : ArbCircuit n m)
    {v : Fin C.numInternal} {i : Fin n} (hi : i ∈ C.inAM v) :
    1 ≤ C.inputDepth v := by
  rw [ArbCircuit.inputDepth]
  have hne : (C.inAM v).Nonempty ∨ (C.inBM v).Nonempty := Or.inl ⟨i, hi⟩
  simp [hne]

/-- Any gate with an incoming `B`-wire has `inputDepth ≥ 1`. -/
theorem ArbCircuit.inputDepth_pos_of_mem_inB {n m : ℕ} (C : ArbCircuit n m)
    {v : Fin C.numInternal} {s : Fin n} (hs : s ∈ C.inBM v) :
    1 ≤ C.inputDepth v := by
  rw [ArbCircuit.inputDepth]
  have hne : (C.inAM v).Nonempty ∨ (C.inBM v).Nonempty := Or.inr ⟨s, hs⟩
  simp [hne]

/-- `inputDepth` strictly increases along internal edges leaving reachable gates. -/
theorem ArbCircuit.inputDepth_step {n m : ℕ} (C : ArbCircuit n m)
    {u v : Fin C.numInternal} (hu : u ∈ C.inMM v) (hpos : 1 ≤ C.inputDepth u) :
    C.inputDepth u + 1 ≤ C.inputDepth v := by
  conv_rhs => rw [ArbCircuit.inputDepth]
  have hne0 : C.inputDepth u ≠ 0 := by omega
  have hle_sup : C.inputDepth u + 1 ≤
      (C.inMM v).sup (fun w =>
        if h : w ∈ C.inMM v then
          let d := C.inputDepth w
          if d = 0 then 0 else d + 1
        else 0) := by
    have h1 := Finset.le_sup (f := fun w =>
      if h : w ∈ C.inMM v then
        let d := C.inputDepth w
        if d = 0 then 0 else d + 1
      else 0) hu
    simpa [hu, hne0] using h1
  dsimp only []
  split_ifs
  · exact le_trans hle_sup (le_max_right _ _)
  · exact hle_sup

/-- `outDepth j` is at least `inputDepth v + 1` for every reachable gate `v ∈ inMY j`. -/
theorem ArbCircuit.outDepth_ge_of_mem_inM_Y {n m : ℕ} (C : ArbCircuit n m)
    {j : Fin m} {v : Fin C.numInternal} (hv : v ∈ C.inMY j) (hpos : 1 ≤ C.inputDepth v) :
    C.inputDepth v + 1 ≤ C.outDepth j := by
  unfold ArbCircuit.outDepth
  have hne0 : C.inputDepth v ≠ 0 := by omega
  have hle_sup : C.inputDepth v + 1 ≤
      (C.inMY j).sup (fun w =>
        let d := C.inputDepth w
        if d = 0 then 0 else d + 1) := by
    have h1 := Finset.le_sup (f := fun w =>
      let d := C.inputDepth w
      if d = 0 then 0 else d + 1) hv
    simpa [hne0] using h1
  dsimp only []
  split_ifs
  · exact le_trans hle_sup (le_max_right _ _)
  · exact hle_sup

/-- Any internal gate feeding an output gate has `maxDistToY ≥ 1`. -/
theorem ArbCircuit.maxDistToY_pos_of_mem_inM_Y {n m : ℕ} (C : ArbCircuit n m)
    {j : Fin m} {v : Fin C.numInternal} (hv : v ∈ C.inMY j) :
    1 ≤ C.maxDistToY v := by
  rw [ArbCircuit.maxDistToY]
  have hex : ∃ j : Fin m, v ∈ C.inMY j := ⟨j, hv⟩
  simp [hex]

/-- `maxDistToY` strictly increases backward along internal edges into gates reaching `Y`. -/
theorem ArbCircuit.maxDistToY_step {n m : ℕ} (C : ArbCircuit n m)
    {u v : Fin C.numInternal} (hu : u ∈ C.inMM v) (hpos : 1 ≤ C.maxDistToY v) :
    C.maxDistToY v + 1 ≤ C.maxDistToY u := by
  conv_rhs => rw [ArbCircuit.maxDistToY]
  have hne0 : C.maxDistToY v ≠ 0 := by omega
  have hmem : v ∈ Finset.univ.filter (fun w : Fin C.numInternal => u ∈ C.inMM w) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, hu⟩
  have hle_sup : C.maxDistToY v + 1 ≤
      (Finset.univ.filter (fun w : Fin C.numInternal => u ∈ C.inMM w)).sup (fun w =>
        if h : u ∈ C.inMM w then
          let d := C.maxDistToY w
          if d = 0 then 0 else d + 1
        else 0) := by
    have h1 := Finset.le_sup (f := fun w =>
      if h : u ∈ C.inMM w then
        let d := C.maxDistToY w
        if d = 0 then 0 else d + 1
      else 0) hmem
    simpa [hu, hne0] using h1
  dsimp only []
  split_ifs
  · exact le_trans hle_sup (le_max_right _ _)
  · exact hle_sup

/-- Depth conservation on live gates: `inputDepth v + maxDistToY v ≤ depth`. -/
theorem ArbCircuit.inputDepth_add_maxDistToY_le_depth {n m : ℕ} (C : ArbCircuit n m)
    (v : Fin C.numInternal) (h1 : 1 ≤ C.inputDepth v) (h2 : 1 ≤ C.maxDistToY v) :
    C.inputDepth v + C.maxDistToY v ≤ C.depth := by
  induction hv : C.numInternal - 1 - v.val using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    set viaM := (Finset.univ.filter (fun w : Fin C.numInternal => v ∈ C.inMM w)).sup (fun w =>
      if h : v ∈ C.inMM w then
        let d := C.maxDistToY w
        if d = 0 then 0 else d + 1
      else 0)
    have hvia_zero_or : viaM = 0 ∨ C.inputDepth v + viaM ≤ C.depth := by
      by_cases hv0 : viaM = 0
      · exact Or.inl hv0
      · right
        have hmem_ex : ∃ w ∈ Finset.univ.filter (fun w : Fin C.numInternal => v ∈ C.inMM w),
            viaM ≤ (if h : v ∈ C.inMM w then
              let d := C.maxDistToY w
              if d = 0 then 0 else d + 1
            else 0) := by
          by_contra hnone
          push Not at hnone
          have hle : viaM ≤ viaM - 1 := by
            apply Finset.sup_le
            intro w hw
            have hlt := hnone w hw
            omega
          omega
        rcases hmem_ex with ⟨w, hw, hle⟩
        have hmem : v ∈ C.inMM w := (Finset.mem_filter.mp hw).right
        simp only [hmem, ↓reduceDIte] at hle
        by_cases hdw : C.maxDistToY w = 0
        · simp only [hdw, ↓reduceIte] at hle; omega
        · simp only [hdw, ↓reduceIte] at hle
          have hstep := C.inputDepth_step hmem h1
          have hlt := C.acyclic w v hmem
          have hw_ih := ih (C.numInternal - 1 - w.val) (by omega) w (by omega) (by omega) rfl
          omega
    rw [ArbCircuit.maxDistToY] at h2 ⊢
    change 1 ≤ (if ∃ j : Fin m, v ∈ C.inMY j then max 1 viaM else viaM) at h2
    change C.inputDepth v + (if ∃ j : Fin m, v ∈ C.inMY j then max 1 viaM else viaM) ≤ C.depth
    by_cases hex : ∃ j : Fin m, v ∈ C.inMY j
    · simp only [hex, ↓reduceIte] at h2 ⊢
      rcases hex with ⟨j, hj⟩
      have hdir : C.inputDepth v + 1 ≤ C.depth :=
        le_trans (C.outDepth_ge_of_mem_inM_Y hj h1)
          (Finset.le_sup (f := fun j : Fin m => C.outDepth j) (Finset.mem_univ j))
      rcases hvia_zero_or with hv0 | hvb
      · rw [hv0]; simpa using hdir
      · omega
    · simp only [hex, ↓reduceIte] at h2 ⊢
      rcases hvia_zero_or with hv0 | hvb
      · omega
      · exact hvb

/-- Constant-gate invariance: gates with `inputDepth v = 0` are independent of `(a, b)`. -/
theorem ArbCircuit.evalM_const_of_inputDepth_zero {n m : ℕ} (C : ArbCircuit n m)
    (a₁ b₁ a₂ b₂ : BitString n) (v : Fin C.numInternal) (h0 : C.inputDepth v = 0) :
    C.evalM a₁ b₁ v = C.evalM a₂ b₂ v := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    conv_lhs => rw [ArbCircuit.evalM]
    conv_rhs => rw [ArbCircuit.evalM]
    congr 1
    · funext i
      exfalso
      have := C.inputDepth_pos_of_mem_inA i.property
      omega
    · funext s
      exfalso
      have := C.inputDepth_pos_of_mem_inB s.property
      omega
    · funext u
      have hu0 : C.inputDepth u.val = 0 := by
        by_contra hne
        have := C.inputDepth_step u.property (by omega)
        omega
      exact ih u.val.val (by have := C.acyclic v u.val u.property; omega) u.val hu0 rfl

/-! ## Induced Reachability and Cascade Factors -/

/-- Vertices in `U` reachable from `v` via directed paths inside `U` (including `v`). -/
@[expose] def ArbCircuit.reachIn {n m : ℕ} (C : ArbCircuit n m)
    (U : Finset (Fin C.numInternal)) (v : Fin C.numInternal) : Finset (Fin C.numInternal) :=
  insert v ((C.outM v ∩ U).attach.biUnion (fun w => C.reachIn U w.val))
termination_by C.numInternal - 1 - v.val
decreasing_by
  have hw : w.val ∈ C.outM v := (Finset.mem_inter.mp w.property).left
  have hmem : v ∈ C.inMM w.val := (Finset.mem_filter.mp hw).right
  have hlt := C.acyclic w.val v hmem
  omega

/-- Every vertex belongs to its own `reachIn` set. -/
theorem ArbCircuit.self_mem_reachIn {n m : ℕ} (C : ArbCircuit n m)
    (U : Finset (Fin C.numInternal)) (v : Fin C.numInternal) :
    v ∈ C.reachIn U v := by
  rw [ArbCircuit.reachIn]
  exact Finset.mem_insert_self v _

/-- If `v ∈ U`, then `C.reachIn U v ⊆ U`. -/
theorem ArbCircuit.reachIn_subset {n m : ℕ} (C : ArbCircuit n m)
    (U : Finset (Fin C.numInternal)) (v : Fin C.numInternal) (hv : v ∈ U) :
    C.reachIn U v ⊆ U := by
  induction hk : C.numInternal - 1 - v.val using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    rw [ArbCircuit.reachIn]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hv
    · rcases Finset.mem_biUnion.mp hx' with ⟨w, _, hxw⟩
      have hwU : w.val ∈ U := (Finset.mem_inter.mp w.property).right
      have hwout : v ∈ C.inMM w.val :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp w.property).left).right
      have hlt := C.acyclic w.val v hwout
      exact ih (C.numInternal - 1 - w.val.val) (by omega) w.val hwU rfl hxw

/-- Forward step containment for `reachIn`. -/
theorem ArbCircuit.reachIn_step {n m : ℕ} (C : ArbCircuit n m)
    (U : Finset (Fin C.numInternal)) {v w : Fin C.numInternal}
    (hw_edge : v ∈ C.inMM w) (hwU : w ∈ U) :
    C.reachIn U w ⊆ C.reachIn U v := by
  intro x hx
  rw [ArbCircuit.reachIn]
  apply Finset.mem_insert_of_mem
  apply Finset.mem_biUnion.mpr
  have hwmem : w ∈ C.outM v ∩ U :=
    Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_edge⟩, hwU⟩
  exact ⟨⟨w, hwmem⟩, Finset.mem_attach _ _, hx⟩

/-- `C.reachIn U v` is closed under forward edges staying inside `U`. -/
theorem ArbCircuit.reachIn_closed {n m : ℕ} (C : ArbCircuit n m)
    (U : Finset (Fin C.numInternal)) {v u w : Fin C.numInternal}
    (hu : u ∈ C.reachIn U v) (hw_edge : u ∈ C.inMM w) (hwU : w ∈ U) :
    w ∈ C.reachIn U v := by
  induction hk : C.numInternal - 1 - v.val using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    rw [ArbCircuit.reachIn] at hu ⊢
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      have hwmem : w ∈ C.outM u ∩ U :=
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_edge⟩, hwU⟩
      exact ⟨⟨w, hwmem⟩, Finset.mem_attach _ _, C.self_mem_reachIn U w⟩
    · rcases Finset.mem_biUnion.mp hu' with ⟨y, hy, huy⟩
      apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      have hyout : v ∈ C.inMM y.val :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp y.property).left).right
      have hlt := C.acyclic y.val v hyout
      exact ⟨y, hy, ih (C.numInternal - 1 - y.val.val) (by omega) huy rfl⟩

/-- Geometric sum recurrence `∑_{r ≤ k} Δ^r = 1 + Δ * ∑_{r < k} Δ^r`. -/
theorem sum_pow_succ (Δ k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), Δ ^ r = 1 + Δ * ∑ r ∈ Finset.range k, Δ ^ r := by
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Finset.mul_sum, pow_succ']
  omega

/-- For `d ≥ 2`, `1 ≤ cascadeFactor d Δ`. -/
theorem cascadeFactor_pos {d Δ : ℕ} (hd : 2 ≤ d) : 1 ≤ cascadeFactor d Δ := by
  unfold cascadeFactor
  have h0 : 0 ∈ Finset.range (d - 1) := Finset.mem_range.mpr (by omega)
  have := Finset.single_le_sum (f := fun r => Δ ^ r) (fun _ _ => Nat.zero_le _) h0
  simpa using this

/-- At depth `2`, `cascadeFactor 2 Δ = 1`. -/
theorem cascadeFactor_two (Δ : ℕ) : cascadeFactor 2 Δ = 1 := by
  simp [cascadeFactor]

/-- Binary geometric sum `∑_{r < k} 2^r = 2^k - 1`. -/
theorem sum_two_pow (k : ℕ) : ∑ r ∈ Finset.range k, 2 ^ r = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

/-- At fan-out `Δ = 2`, `cascadeFactor d 2 = 2^(d - 1) - 1`. -/
theorem cascadeFactor_fanout2 (d : ℕ) :
    cascadeFactor d 2 = 2 ^ (d - 1) - 1 := by
  unfold cascadeFactor
  exact sum_two_pow (d - 1)

/-- Reachability cascade bound inside a bounded-depth, bounded-fanout subset `U`. -/
theorem ArbCircuit.card_reachIn_le {n m : ℕ} (C : ArbCircuit n m)
    {U : Finset (Fin C.numInternal)} {R Δ : ℕ}
    (hU_pos : ∀ w ∈ U, 1 ≤ C.inputDepth w)
    (hU_le : ∀ w ∈ U, C.inputDepth w ≤ R)
    (hfan : C.InternalFanOutLe U Δ)
    {v : Fin C.numInternal} (hv : v ∈ U) :
    (C.reachIn U v).card ≤ ∑ r ∈ Finset.range (R - C.inputDepth v + 1), Δ ^ r := by
  induction hk : C.numInternal - 1 - v.val using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    rw [ArbCircuit.reachIn]
    have hv_le : C.inputDepth v ≤ R := hU_le v hv
    have hv_pos : 1 ≤ C.inputDepth v := hU_pos v hv
    by_cases htop : R - C.inputDepth v = 0
    · have hemp : C.outM v ∩ U = ∅ := by
        ext w
        simp only [mem_inter, ArbCircuit.outM, mem_filter, mem_univ, true_and, notMem_empty,
          iff_false, not_and]
        intro hw_edge hwU
        have hstep := C.inputDepth_step hw_edge hv_pos
        have hwle := hU_le w hwU
        omega
      rw [hemp]
      simp [htop]
    · have hge1 : 1 ≤ R - C.inputDepth v := by omega
      have hcard1 :
          (insert v ((C.outM v ∩ U).attach.biUnion (fun w => C.reachIn U w.val))).card ≤
            1 + ((C.outM v ∩ U).attach.biUnion (fun w => C.reachIn U w.val)).card := by
        have := Finset.card_insert_le v
          ((C.outM v ∩ U).attach.biUnion (fun w => C.reachIn U w.val))
        omega
      have hcard2 : ((C.outM v ∩ U).attach.biUnion (fun w => C.reachIn U w.val)).card ≤
          ∑ w ∈ (C.outM v ∩ U).attach, (C.reachIn U w.val).card := Finset.card_biUnion_le
      have hsub_le : ∀ w ∈ (C.outM v ∩ U).attach,
          (C.reachIn U w.val).card ≤ ∑ r ∈ Finset.range (R - C.inputDepth v), Δ ^ r := by
        intro w _
        have hwU : w.val ∈ U := (Finset.mem_inter.mp w.property).right
        have hw_edge : v ∈ C.inMM w.val :=
          (Finset.mem_filter.mp (Finset.mem_inter.mp w.property).left).right
        have hlt := C.acyclic w.val v hw_edge
        have hstep := C.inputDepth_step hw_edge hv_pos
        have hw_ih := ih (C.numInternal - 1 - w.val.val) (by omega) hwU rfl
        have hmono : R - C.inputDepth w.val + 1 ≤ R - C.inputDepth v := by omega
        exact le_trans hw_ih
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmono)
            (fun _ _ _ => Nat.zero_le _))
      have hsum_le : ∑ w ∈ (C.outM v ∩ U).attach, (C.reachIn U w.val).card ≤
          (C.outM v ∩ U).card * ∑ r ∈ Finset.range (R - C.inputDepth v), Δ ^ r := by
        calc ∑ w ∈ (C.outM v ∩ U).attach, (C.reachIn U w.val).card
            ≤ ∑ _w ∈ (C.outM v ∩ U).attach, ∑ r ∈ Finset.range (R - C.inputDepth v), Δ ^ r :=
              Finset.sum_le_sum hsub_le
          _ = (C.outM v ∩ U).attach.card * ∑ r ∈ Finset.range (R - C.inputDepth v), Δ ^ r := by
              rw [Finset.sum_const, smul_eq_mul]
          _ = (C.outM v ∩ U).card * ∑ r ∈ Finset.range (R - C.inputDepth v), Δ ^ r := by
              rw [Finset.card_attach]
      have hfanv : (C.outM v ∩ U).card ≤ Δ := hfan v hv
      calc (insert v ((C.outM v ∩ U).attach.biUnion (fun w => C.reachIn U w.val))).card
          ≤ 1 + (C.outM v ∩ U).card * ∑ r ∈ Finset.range (R - C.inputDepth v), Δ ^ r := by omega
        _ ≤ 1 + Δ * ∑ r ∈ Finset.range (R - C.inputDepth v), Δ ^ r :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hfanv) 1
        _ = ∑ r ∈ Finset.range (R - C.inputDepth v + 1), Δ ^ r := (sum_pow_succ Δ _).symm

/-- Every live gate in a depth-`≤ d` circuit has `1 ≤ inputDepth v ≤ d - 1`. -/
theorem ArbCircuit.liveGates_inputDepth_le {n m d : ℕ} {C : ArbCircuit n m}
    (hdepth : C.depth ≤ d) {v : Fin C.numInternal} (hv : v ∈ C.liveGates) :
    1 ≤ C.inputDepth v ∧ C.inputDepth v ≤ d - 1 := by
  have hmem := (Finset.mem_filter.mp hv).right
  have hsum := C.inputDepth_add_maxDistToY_le_depth v hmem.left hmem.right
  omega

/-- Every depth-`≤ 2` circuit automatically has internal fan-out `0` on `liveGates`. -/
theorem ArbCircuit.depth2_internalFanOut_zero {n m : ℕ} {C : ArbCircuit n m}
    (hdepth : C.depth ≤ 2) : C.InternalFanOutLe C.liveGates 0 := by
  intro v hv
  have hv_le := C.liveGates_inputDepth_le hdepth hv
  have hemp : C.outM v ∩ C.liveGates = ∅ := by
    ext w
    simp only [mem_inter, ArbCircuit.outM, mem_filter, mem_univ, true_and, notMem_empty,
      iff_false, not_and]
    intro hw_edge hw_live
    have hstep := C.inputDepth_step hw_edge hv_le.left
    have hw_le := C.liveGates_inputDepth_le hdepth hw_live
    omega
  simp [hemp]

/-- Every depth-`≤ 3` circuit automatically has internal fan-out `0` on `layerGe2Gates`. -/
theorem ArbCircuit.depth3_layerGe2_internalFanOut_zero {n m : ℕ} {C : ArbCircuit n m}
    (hdepth : C.depth ≤ 3) : C.InternalFanOutLe C.layerGe2Gates 0 := by
  intro v hv
  have hv_ge2 : 2 ≤ C.inputDepth v := (Finset.mem_filter.mp hv).right
  have hemp : C.outM v ∩ C.layerGe2Gates = ∅ := by
    ext w
    simp only [mem_inter, ArbCircuit.outM, mem_filter, mem_univ, true_and, notMem_empty,
      iff_false, not_and]
    intro hw_edge hw_ge2
    have hw_live : w ∈ C.liveGates := (Finset.mem_filter.mp hw_ge2).left
    have hstep := C.inputDepth_step hw_edge (by omega)
    have hw_le := C.liveGates_inputDepth_le hdepth hw_live
    omega
  simp [hemp]

/-! ## Disjoint Wire-Class Inequalities -/

/-- `wiresM1ToGe2` is bounded by the total number of internal-to-internal wires. -/
theorem ArbCircuit.wiresM1ToGe2_le_sum_inM {n m : ℕ} (C : ArbCircuit n m) :
    C.wiresM1ToGe2 ≤ ∑ v : Fin C.numInternal, (C.inMM v).card := by
  unfold ArbCircuit.wiresM1ToGe2
  calc ∑ v ∈ C.layerGe2Gates, (C.inMM v ∩ C.layer1Gates).card
      ≤ ∑ v ∈ C.layerGe2Gates, (C.inMM v).card :=
        Finset.sum_le_sum (fun v _ => Finset.card_le_card Finset.inter_subset_left)
    _ ≤ ∑ v : Fin C.numInternal, (C.inMM v).card :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-- `wiresM1ToGe2` is bounded by `wireCount`. -/
theorem ArbCircuit.wiresM1ToGe2_le_wireCount {n m : ℕ} (C : ArbCircuit n m) :
    C.wiresM1ToGe2 ≤ C.wireCount := by
  have h1 := C.wiresM1ToGe2_le_sum_inM
  have h2 : ∑ v : Fin C.numInternal, (C.inMM v).card ≤
      ∑ v : Fin C.numInternal, ((C.inAM v).card + (C.inBM v).card + (C.inMM v).card) :=
    Finset.sum_le_sum (fun v _ => by omega)
  unfold ArbCircuit.wireCount
  omega

/-- `wiresAMToY` is bounded by `wireCount`. -/
theorem ArbCircuit.wiresAMToY_le_wireCount {n m : ℕ} (C : ArbCircuit n m) :
    C.wiresAMToY ≤ C.wireCount := by
  unfold ArbCircuit.wiresAMToY ArbCircuit.wireCount
  rw [← Finset.sum_add_distrib]
  have h1 : ∑ j : Fin m, ((C.inAY j).card + (C.inMY j).card) ≤
      ∑ j : Fin m, ((C.inAY j).card + (C.inBY j).card + (C.inMY j).card) :=
    Finset.sum_le_sum (fun j _ => by omega)
  omega

/-- Summing `|inAY j| + |inMY j|` over any prefix `k ≤ m` of outputs is bounded by
`C.wiresAMToY`. -/
theorem ArbCircuit.sum_inA_Y_add_inM_Y_prefix_le_wiresAMToY {n m k : ℕ} (C : ArbCircuit n m)
    (hk : k ≤ m) :
    ∑ j : Fin k, ((C.inAY ⟨j.val, by omega⟩).card + (C.inMY ⟨j.val, by omega⟩).card) ≤
      C.wiresAMToY := by
  let emb : Fin k ↪ Fin m :=
    ⟨fun j => ⟨j.val, by omega⟩, fun a b h => Fin.ext (by simpa using congr_arg Fin.val h)⟩
  have heq : ∑ j : Fin k, ((C.inAY (emb j)).card + (C.inMY (emb j)).card) =
      ∑ j ∈ Finset.univ.map emb, ((C.inAY j).card + (C.inMY j).card) :=
    (Finset.sum_map Finset.univ emb (fun j => (C.inAY j).card + (C.inMY j).card)).symm
  calc ∑ j : Fin k, ((C.inAY ⟨j.val, by omega⟩).card + (C.inMY ⟨j.val, by omega⟩).card)
      = ∑ j ∈ Finset.univ.map emb, ((C.inAY j).card + (C.inMY j).card) := heq
    _ ≤ ∑ j : Fin m, ((C.inAY j).card + (C.inMY j).card) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = C.wiresAMToY := by unfold ArbCircuit.wiresAMToY; exact Finset.sum_add_distrib

/-- Either `C` or `C.swapAB` satisfies `2 * wiresBM + wiresM1ToGe2 + wiresAMToY ≤ wireCount`. -/
theorem ArbCircuit.swap_for_smaller_wiresBM {n m : ℕ} (C : ArbCircuit n m) :
    (2 * C.wiresBM + C.wiresM1ToGe2 + C.wiresAMToY ≤ C.wireCount) ∨
    (2 * C.swapAB.wiresBM + C.swapAB.wiresM1ToGe2 + C.swapAB.wiresAMToY ≤ C.swapAB.wireCount) := by
  have hsum_split : ∀ D : ArbCircuit n m,
      (∑ v : Fin D.numInternal, (D.inAM v).card) + D.wiresBM + D.wiresM1ToGe2 + D.wiresAMToY ≤
        D.wireCount := by
    intro D
    have hW2 := D.wiresM1ToGe2_le_sum_inM
    unfold ArbCircuit.wireCount ArbCircuit.wiresBM ArbCircuit.wiresAMToY
    have hM : (∑ v : Fin D.numInternal, (D.inAM v).card) +
        (∑ v : Fin D.numInternal, (D.inBM v).card) +
        (∑ v : Fin D.numInternal, (D.inMM v).card) =
        ∑ v : Fin D.numInternal, ((D.inAM v).card + (D.inBM v).card + (D.inMM v).card) := by
      simp_rw [Finset.sum_add_distrib]
    have hY : (∑ j : Fin m, (D.inAY j).card) + (∑ j : Fin m, (D.inMY j).card) ≤
        ∑ j : Fin m, ((D.inAY j).card + (D.inBY j).card + (D.inMY j).card) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun j _ => by omega)
    omega
  have h1 := hsum_split C
  have h2 := hsum_split C.swapAB
  have hswapA : (∑ v : Fin C.swapAB.numInternal, (C.swapAB.inAM v).card) = C.wiresBM := rfl
  have hswapB : C.swapAB.wiresBM = ∑ v : Fin C.numInternal, (C.inAM v).card := rfl
  by_cases hle : C.wiresBM ≤ ∑ v : Fin C.numInternal, (C.inAM v).card
  · left; omega
  · right; omega

end Cslib.Circuits.Boolean.IntegerMultWireLB
