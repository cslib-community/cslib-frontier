/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Frontier.SeparatorBounds
import CslibFrontier.Logics.Propositional.CSP.PartitionFunction.OpenSeparator
import CslibFrontier.Probability.MutualInformation.SeparatorBottleneck
import Mathlib.Tactic.NormNum

/-!
# Checked tests for separator factorization, cover, rank, and information bounds

Concrete checked witnesses exercising all milestones of separator factorization:

1. **Singleton and empty CSP separators** (`OpenSeparator`): open-variable factorization
   `F(x, y) = ∑ s, L(x, s) * R(s, y)`, relational factorization, closing exterior variables back to
   `partitionFunctionOn_separator`, and tight rank / nonnegative-rank / cover bounds.
2. **Read-once NBP with two distinct accepting paths sharing one boundary state**
   (`SeparatorBounds`): two distinct accepting paths on the same input pass through a single
   layer-`1` state (`activeLayerStates 1 = {false}`), counting once in the cover
   (`coverNumber ≤ 1`).
3. **Network cut with two feasible crossing states vs. unambiguous `PairAtlas` cut**
   (`SeparatorBounds`): explicit separation between arithmetic feasible-state multiplicity (`2`)
   and Boolean cover support (`1`) on an ambiguous `1`-edge cut, contrasted with an unambiguous
   equality cut matching `Basis.HasUnambiguousRectangles` from `PairAtlas`.
4. **Uniform shared bit attaining `I(X; Y) = H(S) = 1`** (`SeparatorBottleneck`): direct `sepJoint`
   attainment of `I(X; Y) = H(S) = log₂ |S| = 1`, plus a `3`-state `Option Bool` nonnegative
   factorization with a zero-mass `none` state discarded before normalization.
-/

set_option linter.privateModule false

open Matrix Set
open Cslib.Circuits.Frontier
open Cslib.Communication.Nondeterministic
open Cslib.Logic.PL
open Cslib.Logic.PL.CSP
open Cslib.Probability.PMF

namespace CslibFrontierTests.SeparatorFactorBounds

/-! ### 1. Singleton and empty CSP separators -/

section SingletonSeparator

private def eqWt : Unit → List Bool → ℝ
  | (), [a, b] => if a = b then 1 else 0
  | (), _ => 0

private def eqSem : Unit → List Bool → Prop
  | (), [a, b] => a = b
  | (), _ => False

private def singletonF₁ : CSP Unit (Fin 3) := [⟨(), [0, 1]⟩]
private def singletonF₂ : CSP Unit (Fin 3) := [⟨(), [1, 2]⟩]

private theorem singleton_openPartitionFunctionOn_rank_and_nonnegRank :
    let X : Finset (Fin 3) := {0}
    let Y : Finset (Fin 3) := {2}
    let hXY : Disjoint X Y := by decide
    (Matrix.of fun (x : X → Bool) (y : Y → Bool) =>
        openPartitionFunctionOn eqWt (singletonF₁ ++ singletonF₂) Finset.univ (X ∪ Y)
          (Equiv.piFinsetUnion (fun _ => Bool) hXY (x, y))).rank ≤ 2 ∧
      (Matrix.of fun (x : X → Bool) (y : Y → Bool) =>
        openPartitionFunctionOn eqWt (singletonF₁ ++ singletonF₂) Finset.univ (X ∪ Y)
          (Equiv.piFinsetUnion (fun _ => Bool) hXY (x, y))).nonnegRank ≤ 2 := by
  intro X Y hXY
  have hB : ({1} : Finset (Fin 3)) ⊆ (Finset.univ : Finset (Fin 3)) \ (X ∪ Y) := by decide
  have hpart : (∅ : Finset (Fin 3)) ∪ ∅ =
      ((Finset.univ : Finset (Fin 3)) \ (X ∪ Y)) \ {1} := by decide
  have hdisj : Disjoint (∅ : Finset (Fin 3)) ∅ := by decide
  have h₁ : singletonF₁.vars.toFinset ⊆ X ∪ {1} ∪ ∅ := by decide
  have h₂ : singletonF₂.vars.toFinset ⊆ Y ∪ {1} ∪ ∅ := by decide
  have hwt : ∀ r w, 0 ≤ eqWt r w := by
    intro r w
    cases r
    match w with
    | [a, b] =>
      dsimp only [eqWt]
      split_ifs <;> norm_num
    | [] => simp [eqWt]
    | [_] => simp [eqWt]
    | _ :: _ :: _ :: _ => simp [eqWt]
  refine ⟨by simpa using rank_openPartitionFunctionOn_le eqWt hXY hB hpart hdisj h₁ h₂, ?_⟩
  have hfac :=
    hasNonnegFactorization_openPartitionFunctionOn eqWt hwt hXY hB hpart hdisj h₁ h₂
  simpa using hfac.nonnegRank_le

private theorem singleton_openPartitionFunctionOn_sum_eq_two :
    (singletonF₁ ++ singletonF₂).partitionFunctionOn eqWt Finset.univ = 2 := by
  let X : Finset (Fin 3) := {0}
  let Y : Finset (Fin 3) := {2}
  let B : Finset (Fin 3) := {1}
  have hsum := sum_openPartitionFunctionOn_separator eqWt (X := X) (Y := Y) (B := B)
    (d₁ := ∅) (d₂ := ∅) (declared := Finset.univ) (F₁ := singletonF₁) (F₂ := singletonF₂)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum.1, hsum.2]
  have hBcard : (∑ s : B → Bool,
      let ext : Fin 3 → Bool := fun v => if h : v ∈ B then s ⟨v, h⟩ else default
      (singletonF₁.restrictOn B ext).partitionFunctionOn (pinnedWeight eqWt) (X ∪ ∅) *
        (singletonF₂.restrictOn B ext).partitionFunctionOn (pinnedWeight eqWt) (Y ∪ ∅)) =
      ∑ _s : B → Bool, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have hL : (singletonF₁.restrictOn B
        fun v => if h : v ∈ B then s ⟨v, h⟩ else default).partitionFunctionOn
        (pinnedWeight eqWt) (X ∪ ∅) = 1 := by
      rw [Finset.union_empty, partitionFunctionOn]
      simp_rw [weight_restrictOn]
      rw [Fintype.sum_eq_single (fun _ : X => s ⟨1, by decide⟩)]
      · simp [singletonF₁, weight, eqWt, X, B]
      · intro τ hτ
        have hne : τ ⟨0, by decide⟩ ≠ s ⟨1, by decide⟩ := fun heq => hτ <| funext fun ⟨i, hi⟩ => by
          have hi0 : i = 0 := by simpa [X] using hi
          subst hi0
          exact heq
        simp [singletonF₁, weight, eqWt, X, B, hne]
    have hR : (singletonF₂.restrictOn B
        fun v => if h : v ∈ B then s ⟨v, h⟩ else default).partitionFunctionOn
        (pinnedWeight eqWt) (Y ∪ ∅) = 1 := by
      rw [Finset.union_empty, partitionFunctionOn]
      simp_rw [weight_restrictOn]
      rw [Fintype.sum_eq_single (fun _ : Y => s ⟨1, by decide⟩)]
      · simp [singletonF₂, weight, eqWt, Y, B]
      · intro τ hτ
        have hne : s ⟨1, by decide⟩ ≠ τ ⟨2, by decide⟩ := fun heq => hτ <| funext fun ⟨i, hi⟩ => by
          have hi2 : i = 2 := by simpa [Y] using hi
          subst hi2
          exact heq.symm
        simp [singletonF₂, weight, eqWt, Y, B, hne]
    dsimp only
    rw [hL, hR, mul_one]
  rw [hBcard]
  simp [B]

open Classical in
private theorem singleton_openSatisfiable_cover_le :
    let X : Finset (Fin 3) := {0}
    let Y : Finset (Fin 3) := {2}
    let hXY : Disjoint X Y := by decide
    coverNumberFun true
        (fun (x : X → Bool) (y : Y → Bool) =>
          decide (OpenSatisfiable eqSem (singletonF₁ ++ singletonF₂) Finset.univ (X ∪ Y)
            (Equiv.piFinsetUnion (fun _ => Bool) hXY (x, y))))
        Set.univ Set.univ ≤ 2 := by
  intro X Y hXY
  have h := coverNumberFun_openSatisfiable_le eqSem (X := X) (Y := Y) (B := ({1} : Finset (Fin 3)))
    (d₁ := ∅) (d₂ := ∅) (declared := Finset.univ) (F₁ := singletonF₁) (F₂ := singletonF₂)
    hXY (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa using h

private def unaryTrueWt : Unit → List Bool → ℝ
  | (), [a] => if a then 1 else 0
  | (), _ => 0

private def emptySepF₁ : CSP Unit (Fin 2) := [⟨(), [0]⟩]
private def emptySepF₂ : CSP Unit (Fin 2) := [⟨(), [1]⟩]

/-- Empty-separator boundary case (`B = ∅`, budget `|D| ^ 0 = 1`): rank is at most `1`. -/
private theorem empty_separator_rank_le_one :
    let X : Finset (Fin 2) := {0}
    let Y : Finset (Fin 2) := {1}
    let hXY : Disjoint X Y := by decide
    (Matrix.of fun (x : X → Bool) (y : Y → Bool) =>
        openPartitionFunctionOn unaryTrueWt (emptySepF₁ ++ emptySepF₂) Finset.univ (X ∪ Y)
          (Equiv.piFinsetUnion (fun _ => Bool) hXY (x, y))).rank ≤ 1 := by
  intro X Y hXY
  have h := rank_openPartitionFunctionOn_le unaryTrueWt (X := X) (Y := Y)
    (B := (∅ : Finset (Fin 2))) (d₁ := ∅) (d₂ := ∅) (declared := Finset.univ)
    (F₁ := emptySepF₁) (F₂ := emptySepF₂)
    hXY (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa using h

end SingletonSeparator

/-! ### 2. Read-once NBP with two accepting paths through one boundary state -/

section SharedBoundaryNBP

private def sharedBoundaryNBP : ReadOnceNBP (Fin 2) Bool Bool where
  length := 3
  revealed t :=
    if t = 0 then ∅
    else if t ≤ 2 then {0}
    else univ
  revealed_zero := by simp
  revealed_length := by simp
  revealed_mono := by
    intro a b hab
    by_cases ha0 : a = 0
    · simp [ha0]
    · by_cases ha2 : a ≤ 2
      · by_cases hb2 : b ≤ 2
        · have hb0 : b ≠ 0 := by omega
          simp [ha0, ha2, hb0, hb2]
        · have hb0 : b ≠ 0 := by omega
          simp [ha0, ha2, hb0, hb2]
      · have hb0 : b ≠ 0 := by omega
        have hb2 : ¬b ≤ 2 := by omega
        simp [ha0, ha2, hb0, hb2]
  start := false
  accept := true
  Edge t m a m' :=
    match t with
    | 0 => m = false ∧ m' = false ∧ a ⟨0, by simp⟩ = true
    | 1 => m = false
    | 2 => m' = true ∧ a ⟨1, by simp⟩ = true
    | _ => False

private def pathLow : ℕ → Bool
  | 3 => true
  | _ => false

private def pathHigh : ℕ → Bool
  | 2 => true
  | 3 => true
  | _ => false

private theorem sharedBoundaryNBP_two_paths_one_state :
    pathLow ≠ pathHigh ∧
    sharedBoundaryNBP.IsAcceptingPath (fun _ => true) pathLow ∧
    sharedBoundaryNBP.IsAcceptingPath (fun _ => true) pathHigh ∧
    pathLow 1 = false ∧
    pathHigh 1 = false ∧
    sharedBoundaryNBP.activeLayerStates 1 = {false} ∧
    coverNumberFun true
        (cutFun sharedBoundaryNBP.accepted (sharedBoundaryNBP.revealed 1))
        Set.univ Set.univ ≤ 1 := by
  have hne : pathLow ≠ pathHigh := fun h => by
    have h2 := congrFun h 2
    simp [pathLow, pathHigh] at h2
  have hlow : sharedBoundaryNBP.IsAcceptingPath (fun _ => true) pathLow := by
    refine ⟨rfl, rfl, fun t ht => ?_⟩
    have ht3 : t < 3 := ht
    interval_cases t <;> simp [sharedBoundaryNBP, pathLow]
  have hhigh : sharedBoundaryNBP.IsAcceptingPath (fun _ => true) pathHigh := by
    refine ⟨rfl, rfl, fun t ht => ?_⟩
    have ht3 : t < 3 := ht
    interval_cases t <;> simp [sharedBoundaryNBP, pathHigh]
  have hactive : sharedBoundaryNBP.activeLayerStates 1 = {false} := by
    ext m
    constructor
    · rintro ⟨x, γ, hγ, rfl⟩
      have h0 := hγ.edge 0 (by decide)
      simp only [sharedBoundaryNBP] at h0
      exact h0.2.1
    · rintro rfl
      exact ⟨fun _ => true, pathLow, hlow, rfl⟩
  have hcov :
      coverNumberFun true
          (cutFun sharedBoundaryNBP.accepted (sharedBoundaryNBP.revealed 1))
          Set.univ Set.univ ≤ 1 := by
    have h := sharedBoundaryNBP.coverNumberFun_accepted_le_encard_activeLayerStates 1
    simpa [hactive] using h
  exact ⟨hne, hlow, hhigh, rfl, rfl, hactive, hcov⟩

end SharedBoundaryNBP

/-! ### 3. Two feasible cut states (feasibility vs. multiplicity) and `PairAtlas` unambiguity -/

section NetworkCutMultiplicity

private def ambigNet : Network Bool Bool Bool Unit where
  src _ := false
  tgt _ := true
  site i := some i
  Constraint v x _ := x v = true
  constraint_congr v x x' _ _ hx _ h := by
    rw [← hx v rfl]
    exact h

private theorem ambigNet_edgeCut : ambigNet.edgeCut {false} = univ := by
  ext e
  simp [Multigraph.edgeCut, ambigNet]

open Classical in
private theorem ambigNet_two_feasible_states :
    (ambigNet.feasibleCutStates {false} (fun _ => true)).ncard = 2 ∧
    ambigNet.cutMultiplicityMatrix ℝ {false} (fun _ => true) (fun _ => true) = 2 ∧
    Cslib.Communication.communicationMatrix ℝ
      (cutFun ambigNet.accepted (ambigNet.readIn {false}))
      (fun _ => true) (fun _ => true) = 1 ∧
    ambigNet.cutMultiplicityMatrix ℝ {false} ≠
      Cslib.Communication.communicationMatrix ℝ
        (cutFun ambigNet.accepted (ambigNet.readIn {false})) ∧
    (ambigNet.cutMultiplicityMatrix ℝ {false}).rank ≤ 2 ∧
    (ambigNet.cutMultiplicityMatrix ℝ {false}).nonnegRank ≤ 2 := by
  have hfeas : ambigNet.feasibleCutStates {false} (fun _ => true) = univ := by
    ext s
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    refine ⟨fun _ => s ⟨(), by simp [ambigNet_edgeCut]⟩, fun v => rfl, ?_⟩
    funext ⟨⟨⟩, _⟩
    rfl
  have hcard : (ambigNet.feasibleCutStates {false} (fun _ => true)).ncard = 2 := by
    rw [hfeas, Set.ncard_univ, Nat.card_eq_fintype_card]
    simp [Set.fintypeCard_eq_ncard, ambigNet_edgeCut]
  have hglue :
      (Equiv.piEquivPiSubtypeProd (· ∈ ambigNet.readIn {false}) fun _ => Bool).symm
        ((fun _ : ↥(ambigNet.readIn {false}) => true),
         (fun _ : ↥(ambigNet.readIn {false})ᶜ => true)) = (fun _ => true) := by
    funext i
    simp [Equiv.piEquivPiSubtypeProd]
  have hmult :
      ambigNet.cutMultiplicityMatrix ℝ {false} (fun _ => true) (fun _ => true) = 2 := by
    rw [Network.cutMultiplicityMatrix_apply, hglue, hcard]
    norm_num
  have hacc : (fun _ : Bool => true) ∈ ambigNet.accepted :=
    ⟨fun _ => false, fun _ => rfl⟩
  have hcomm :
      Cslib.Communication.communicationMatrix ℝ
        (cutFun ambigNet.accepted (ambigNet.readIn {false}))
        (fun _ => true) (fun _ => true) = 1 := by
    simp only [Cslib.Communication.communicationMatrix, Matrix.of_apply, cutFun_eq_true_iff]
    rw [hglue]
    exact ite_eq_left hacc
  have hneq :
      ambigNet.cutMultiplicityMatrix ℝ {false} ≠
        Cslib.Communication.communicationMatrix ℝ
          (cutFun ambigNet.accepted (ambigNet.readIn {false})) := by
    intro h
    have h21 := congrArg (fun M => M (fun _ => true) (fun _ => true)) h
    rw [hmult, hcomm] at h21
    norm_num at h21
  have hcut : (ambigNet.edgeCut {false}).ncard = 1 := by
    rw [ambigNet_edgeCut, Set.ncard_univ, Nat.card_eq_fintype_card]
    simp
  have hrank : (ambigNet.cutMultiplicityMatrix ℝ {false}).rank ≤ 2 := by
    simpa [hcut] using ambigNet.rank_cutMultiplicityMatrix_le ℝ {false}
  have hnn : (ambigNet.cutMultiplicityMatrix ℝ {false}).nonnegRank ≤ 2 := by
    simpa [hcut] using ambigNet.nonnegRank_cutMultiplicityMatrix_le ℝ {false}
  exact ⟨hcard, hmult, hcomm, hneq, hrank, hnn⟩

private def eqNet : Network Bool Bool Bool Unit where
  src _ := false
  tgt _ := true
  site i := some i
  Constraint v x α := α () = x v
  constraint_congr v x x' α α' hx hα h := by
    have he : α () = α' () := hα () (by cases v <;> simp)
    rw [← he, ← hx v rfl]
    exact h

private theorem eqNet_unambiguous_pairAtlas :
    (∀ x, (eqNet.feasibleCutStates {false} x).Subsingleton) ∧
    eqNet.cutMultiplicityMatrix ℝ {false} =
      Cslib.Communication.communicationMatrix ℝ
        (cutFun eqNet.accepted (eqNet.readIn {false})) ∧
    Basis.HasUnambiguousRectangles (cutFun eqNet.accepted (eqNet.readIn {false})) 2 ∧
    (Cslib.Communication.communicationMatrix ℝ
      (cutFun eqNet.accepted (eqNet.readIn {false}))).rank ≤ 2 ∧
    (Cslib.Communication.communicationMatrix ℝ
      (cutFun eqNet.accepted (eqNet.readIn {false}))).nonnegRank ≤ 2 := by
  have hsub : ∀ x, (eqNet.feasibleCutStates {false} x).Subsingleton := by
    rintro x s ⟨α, hα, rfl⟩ t ⟨β, hβ, rfl⟩
    funext ⟨⟨⟩, _⟩
    exact (hα false).trans (hβ false).symm
  have hcut : (eqNet.edgeCut {false}).ncard = 1 := by
    have he : eqNet.edgeCut {false} = univ := by
      ext e
      simp [Multigraph.edgeCut, eqNet]
    rw [he, Set.ncard_univ, Nat.card_eq_fintype_card]
    simp
  have heq := (eqNet.cutMultiplicityMatrix_eq_communicationMatrix_iff_subsingleton ℝ {false}).2 hsub
  have hrect :
      Basis.HasUnambiguousRectangles (cutFun eqNet.accepted (eqNet.readIn {false})) 2 := by
    simpa [hcut] using eqNet.hasUnambiguousRectangles_of_subsingleton {false} hsub
  exact ⟨hsub, heq, hrect, hrect.rank_le ℝ, hrect.nonnegRank_le ℝ⟩

/-- Infinite-column `[CommSemiring]` regression: `HasUnambiguousRectangles.rank_le` holds without
`[Finite n]` or `[CommRing R]`. -/
private theorem hasUnambiguousRectangles_rank_le_infinite (R : Type*) [CommSemiring R]
    [StrongRankCondition R] :
    (Cslib.Communication.communicationMatrix R
      (Matrix.of fun (b : Bool) (n : ℕ) => b && decide (n = 0))).rank ≤ 1 := by
  have hrect :
      Basis.HasUnambiguousRectangles
        (Matrix.of fun (b : Bool) (n : ℕ) => b && decide (n = 0)) 1 :=
    ⟨fun _ b => b, fun _ n => decide (n = 0), fun b n => by
      cases b <;> by_cases hn : n = 0 <;> simp [hn]⟩
  exact hrect.rank_le R

end NetworkCutMultiplicity

/-! ### 4. Uniform shared bit attaining `I(X; Y) = H(S) = 1` (and zero-mass state discarding) -/

section UniformSharedBit

private theorem uniform_shared_bit_attains_bottleneck :
    let pS : _root_.PMF Bool := uniformOfFintype Bool
    let joint : _root_.PMF (Bool × Bool) := sepJoint pS _root_.PMF.pure _root_.PMF.pure
    mutualInfo joint = 1 ∧ entropy pS = 1 ∧ Real.logb 2 (Fintype.card Bool) = 1 := by
  intro pS joint
  have hlog : Real.logb 2 (Fintype.card Bool) = 1 := by
    simp [Real.logb_self_eq_one]
  have hH : entropy pS = 1 := by
    simp [pS]
  have hjoint : joint = pS.map fun s => (s, s) := by
    simp only [joint, sepJoint, _root_.PMF.pure_bind, _root_.PMF.pure_map]
    exact (_root_.PMF.bind_pure_comp (fun s => (s, s)) pS).symm
  have hinj : Function.Injective (fun s : Bool => (s, s)) := fun _ _ h => (Prod.mk.inj h).1
  have hI : mutualInfo joint = 1 := by
    rw [hjoint, mutualInfo_map pS (fun s => s) (fun s => s),
      show pS.map (fun s => s) = pS from _root_.PMF.map_id pS,
      entropy_map_of_injective pS hinj, hH]
    ring
  exact ⟨hI, hH, hlog⟩

private def sharedBitL : Matrix Bool (Option Bool) ℝ :=
  Matrix.of fun x s =>
    match s with
    | some b => if x = b then 1 else 0
    | none => 0

private def sharedBitR : Matrix (Option Bool) Bool ℝ :=
  Matrix.of fun s y =>
    match s with
    | some b => if b = y then 1 else 0
    | none => 0

private theorem sharedBit_nonneg_factor_discards_zero_mass :
    ∃ (hL : ∀ x s, 0 ≤ sharedBitL x s) (hR : ∀ s y, 0 ≤ sharedBitR s y)
      (hZ : 0 < ∑ x : Bool, ∑ y : Bool, (sharedBitL * sharedBitR) x y),
      Nat.card {s : Option Bool //
        0 < (∑ x : Bool, sharedBitL x s) * (∑ y : Bool, sharedBitR s y)} = 2 ∧
      mutualInfo (factorJointPMF sharedBitL sharedBitR hL hR hZ) = 1 ∧
      entropy (factorStateLaw sharedBitL sharedBitR hL hR hZ) = 1 := by
  have hL : ∀ x s, 0 ≤ sharedBitL x s := fun x s => by
    cases x <;> cases s <;> simp [sharedBitL]
    all_goals split_ifs <;> norm_num
  have hR : ∀ s y, 0 ≤ sharedBitR s y := fun s y => by
    cases s <;> cases y <;> simp [sharedBitR]
    all_goals split_ifs <;> norm_num
  have hmul : ∀ x y : Bool, (sharedBitL * sharedBitR) x y = if x = y then 1 else 0 := fun x y => by
    cases x <;> cases y <;>
      simp [Matrix.mul_apply, Fintype.sum_option, sharedBitL, sharedBitR]
  have hsum : (∑ x : Bool, ∑ y : Bool, (sharedBitL * sharedBitR) x y) = 2 := by simp [hmul]
  have hZ : 0 < ∑ x : Bool, ∑ y : Bool, (sharedBitL * sharedBitR) x y := by linarith
  have hpos_iff : ∀ s : Option Bool,
      0 < (∑ x : Bool, sharedBitL x s) * (∑ y : Bool, sharedBitR s y) ↔ s.isSome := fun s => by
    cases s with
    | none => simp [sharedBitL, sharedBitR]
    | some b => cases b <;> simp [sharedBitL, sharedBitR]
  have hcard :
      Nat.card {s : Option Bool //
        0 < (∑ x : Bool, sharedBitL x s) * (∑ y : Bool, sharedBitR s y)} = 2 := by
    classical
    rw [Nat.card_eq_fintype_card]
    let e : Bool ≃ {s : Option Bool //
        0 < (∑ x : Bool, sharedBitL x s) * (∑ y : Bool, sharedBitR s y)} :=
      { toFun := fun b => ⟨some b, (hpos_iff (some b)).2 rfl⟩
        invFun := fun s => match h : s.val with
          | some b => b
          | none => False.elim (Bool.noConfusion ((hpos_iff none).mp (h ▸ s.property)))
        left_inv := fun _ => rfl
        right_inv := fun ⟨s, hs⟩ => by
          cases s with
          | none => exact False.elim (Bool.noConfusion ((hpos_iff none).mp hs))
          | some b => rfl }
    simpa using (Fintype.card_congr e).symm
  have hjoint :
      factorJointPMF sharedBitL sharedBitR hL hR hZ =
        sepJoint (uniformOfFintype Bool) _root_.PMF.pure _root_.PMF.pure := by
    refine _root_.PMF.ext fun ⟨x, y⟩ => ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (_root_.PMF.apply_ne_top _ _) (_root_.PMF.apply_ne_top _ _),
      factorJointPMF_apply_toReal, sepJoint_apply_toReal, hmul, hsum]
    cases x <;> cases y <;> simp [uniformOfFintype_apply, _root_.PMF.pure_apply]
  have hI : mutualInfo (factorJointPMF sharedBitL sharedBitR hL hR hZ) = 1 :=
    hjoint ▸ uniform_shared_bit_attains_bottleneck.1
  have hH : entropy (factorStateLaw sharedBitL sharedBitR hL hR hZ) = 1 := by
    have hle := mutualInfo_factorJointPMF_le_entropy sharedBitL sharedBitR hL hR hZ
    have hge : entropy (factorStateLaw sharedBitL sharedBitR hL hR hZ) ≤ 1 := by
      classical
      have h1 := entropy_le_log_card (factorStateLaw sharedBitL sharedBitR hL hR hZ)
      rw [← Nat.card_eq_fintype_card, hcard] at h1
      simpa [Real.logb_self_eq_one] using h1
    linarith
  exact ⟨hL, hR, hZ, hcard, hI, hH⟩

private theorem sharedBit_factorKernels_apply_toReal (b : Bool) :
    ∃ (hL : ∀ x s, 0 ≤ sharedBitL x s) (hR : ∀ s y, 0 ≤ sharedBitR s y)
      (hb : 0 < (∑ x : Bool, sharedBitL x (some b)) * (∑ y : Bool, sharedBitR (some b) y)),
      (∀ x : Bool,
        (factorLeftKernel sharedBitL sharedBitR hL ⟨some b, hb⟩ x).toReal =
          if x = b then 1 else 0) ∧
      (∀ y : Bool,
        (factorRightKernel sharedBitL sharedBitR hR ⟨some b, hb⟩ y).toReal =
          if b = y then 1 else 0) := by
  obtain ⟨hL, hR, _, _⟩ := sharedBit_nonneg_factor_discards_zero_mass
  refine ⟨hL, hR, by cases b <;> simp [sharedBitL, sharedBitR], fun x => ?_, fun y => ?_⟩
  · rw [factorLeftKernel_apply_toReal]
    cases b <;> cases x <;> simp [sharedBitL]
  · rw [factorRightKernel_apply_toReal]
    cases b <;> cases y <;> simp [sharedBitR]

end UniformSharedBit

end CslibFrontierTests.SeparatorFactorBounds
