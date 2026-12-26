/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Basis.PairAtlas
public import CslibFrontier.Computability.Circuit.Frontier.BranchingProgram
public import CslibFrontier.Computability.Circuit.Frontier.Correlation.CutMultiplicity
public import CslibFrontier.Computability.Communication.Nondeterministic.CoverNumber
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank
import CslibFrontier.Computability.Circuit.Frontier.Correlation.BinomialBasis
import CslibFrontier.Foundations.LinearAlgebra.Matrix.SeparatorFactor

/-!
# Separator cover, rank, and nonnegative-rank bounds for networks and branching programs

Instantiates the rectangular-fiber cover bound
(`Cslib.Communication.Nondeterministic.coverNumber_le_encard_of_rectangularFibers`) and the
separator matrix-factorization bounds (`Cslib.ForMathlib.Matrix.rank_le_card_of_eq_sum_mul`,
`Matrix.HasNonnegFactorization`) on constraint networks and layered read-once nondeterministic
branching programs:

* **Constraint-network cuts (`Network`).** Using `Network.mem_feasibleCutStates_iff`, every
  crossing-edge assignment has a rectangular feasibility fiber across the cut `N.readIn L`, so the
  communication cover number of acceptance is bounded by `(N.activeCutStates L).encard` and hence
  by `|U| ^ |(N.edgeCut L)|` (`1` when `N.edgeCut L = ∅`), with multiple witnesses sharing a cut
  assignment counted once (`Network.coverNumberFun_accepted_le_encard_activeCutStates`,
  `Network.coverNumberFun_accepted_le_card_cut`,
  `Network.coverNumberFun_accepted_le_one_of_edgeCut_empty`). For Boolean networks,
  `Network.coverNumberFun_accepted_bool_le_two_pow` also records the direct derivation from
  `Network.exists_feasibleCutStateData`.
* **Read-once nondeterministic branching programs (`ReadOnceNBP`).** Fixing layer `t` fixes the
  input bipartition `P.revealed t | (P.revealed t)ᶜ` across **all** states through which some
  accepting path passes (`ReadOnceNBP.activeLayerStates`). By `IsAcceptingPath.splice`, every
  layer state has a rectangular feasibility fiber (`ReadOnceNBP.mem_feasibleLayerStates_iff`),
  bounding the cover number by `(P.activeLayerStates t).encard`
  (`ReadOnceNBP.coverNumberFun_accepted_le_encard_activeLayerStates`).
* **Cut multiplicity vs. Boolean cover support and `PairAtlas` unambiguity.** Over any semiring,
  the arithmetic feasible-state multiplicity matrix `N.cutMultiplicityMatrix R L` factors through
  the crossing assignments `N.edgeCut L → U`, bounding both its matrix rank and its nonnegative
  rank by `|U| ^ |(N.edgeCut L)|` (`Network.rank_cutMultiplicityMatrix_le`,
  `Network.hasNonnegFactorization_cutMultiplicityMatrix`,
  `Network.nonnegRank_cutMultiplicityMatrix_le`). In characteristic zero, its nonzero support is
  exact acceptance (`Network.cutAcceptFun_eq_true_iff_cutMultiplicityMatrix_ne_zero`), and it
  equals the `{0, 1}` communication matrix if and only if every input has at most one feasible cut
  state (`Network.cutMultiplicityMatrix_eq_communicationMatrix_iff_subsingleton`). In that
  unambiguous regime, `Network.hasUnambiguousRectangles_of_subsingleton` matches the
  `Basis.HasUnambiguousRectangles` interface of `PairAtlas`, recovering its rank and nonnegative
  rank bounds on the Boolean acceptance matrix.

## Main definitions

* `Cslib.Circuits.Frontier.cutAcceptFun`: Boolean acceptance function of `T ⊆ (ι → U)` across a
  coordinate cut `X : Set ι`.
* `Cslib.Circuits.Frontier.Network.activeCutStates`: crossing-edge assignments feasible on at
  least one input.
* `Cslib.Circuits.Frontier.Network.cutMultiplicityMatrix`: arithmetic feasible-state multiplicity
  matrix across a network cut.
* `Cslib.Circuits.Frontier.ReadOnceNBP.feasibleLayerStates`,
  `Cslib.Circuits.Frontier.ReadOnceNBP.activeLayerStates`: states visited at layer `t` by
  accepting paths.

## Main results

* `Cslib.Circuits.Frontier.Network.coverNumberFun_accepted_le_encard_activeCutStates`,
  `Cslib.Circuits.Frontier.Network.coverNumberFun_accepted_le_card_cut`,
  `Cslib.Circuits.Frontier.Network.coverNumberFun_accepted_le_one_of_edgeCut_empty`,
  `Cslib.Circuits.Frontier.Network.coverNumberFun_accepted_bool_le_two_pow`: cover bounds across
  network cuts.
* `Cslib.Circuits.Frontier.ReadOnceNBP.mem_feasibleLayerStates_iff`,
  `Cslib.Circuits.Frontier.ReadOnceNBP.coverNumberFun_accepted_le_encard_activeLayerStates`,
  `Cslib.Circuits.Frontier.ReadOnceNBP.coverNumberFun_accepted_le_card_states`: cover bounds at a
  fixed branching-program layer.
* `Cslib.Circuits.Frontier.Network.rank_cutMultiplicityMatrix_le`,
  `Cslib.Circuits.Frontier.Network.hasNonnegFactorization_cutMultiplicityMatrix`,
  `Cslib.Circuits.Frontier.Network.nonnegRank_cutMultiplicityMatrix_le`: matrix rank and
  nonnegative rank bounds on cut multiplicity.
* `Cslib.Circuits.Frontier.Network.cutAcceptFun_eq_true_iff_cutMultiplicityMatrix_ne_zero`,
  `Cslib.Circuits.Frontier.Network.cutMultiplicityMatrix_eq_communicationMatrix_iff_subsingleton`:
  Boolean support vs. arithmetic multiplicity.
* `Cslib.Circuits.Frontier.Network.hasUnambiguousRectangles_of_subsingleton`,
  `Cslib.Circuits.Frontier.Network.rank_communicationMatrix_le_of_subsingleton`,
  `Cslib.Circuits.Frontier.Network.nonnegRank_communicationMatrix_le_of_subsingleton`: unambiguous
  cut agreement with `PairAtlas`.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix

section CutAcceptFun

variable {ι U : Type*}

/-- Boolean acceptance function of `T ⊆ (ι → U)` across the coordinate cut `X : Set ι`, gluing
`p : X → U` and `q : ↥Xᶜ → U` via `Equiv.piEquivPiSubtypeProd`. -/
noncomputable def cutAcceptFun (T : Set (ι → U)) (X : Set ι) (p : X → U) (q : ↥Xᶜ → U) : Bool :=
  letI := Classical.propDecidable
  decide ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => U).symm (p, q) ∈ T)

open Classical in
/-- `cutAcceptFun T X p q = true` iff the glued input belongs to `T`. -/
@[simp] theorem cutAcceptFun_eq_true_iff (T : Set (ι → U)) (X : Set ι) (p : X → U) (q : ↥Xᶜ → U) :
    cutAcceptFun T X p q = true ↔
      (Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => U).symm (p, q) ∈ T := by
  simp only [cutAcceptFun, decide_eq_true_eq]

end CutAcceptFun

namespace Network

variable {U ι V E : Type*}

/-- Crossing-edge assignments that are feasible on at least one input. -/
@[expose] def activeCutStates (N : Network U ι V E) (L : Set V) : Set (N.edgeCut L → U) :=
  {s | ∃ x, s ∈ N.feasibleCutStates L x}

open Classical in
/-- **Network-cut cover bound by realized crossing states.** Every crossing assignment has a
rectangular feasibility fiber (`Network.mem_feasibleCutStates_iff`), so the nondeterministic
`true`-cover number of acceptance across `N.readIn L` is at most `(N.activeCutStates L).encard`.
Multiple witnesses inducing the same crossing assignment count once. -/
theorem coverNumberFun_accepted_le_encard_activeCutStates (N : Network U ι V E) (L : Set V) :
    Communication.Nondeterministic.coverNumberFun true
        (cutAcceptFun N.accepted (N.readIn L)) Set.univ Set.univ ≤
      (N.activeCutStates L).encard := by
  let X := N.readIn L
  let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => U
  refine (Communication.Nondeterministic.coverNumber_le_encard_of_rectangularFibers
    (S := N.edgeCut L → U)
    (fun p q s => s ∈ N.feasibleCutStates L (e.symm (p, q)))
    (fun s p₁ _ q₁ _ p₂ _ q₂ _ h₁ h₂ => (N.mem_feasibleCutStates_iff L s _).2
      ⟨⟨e.symm (p₁, q₁), by
          rw [show X.domRestrict (e.symm (p₁, q₁)) = p₁ from
                congrArg Prod.fst (e.apply_symm_apply _),
              show X.domRestrict (e.symm (p₁, q₂)) = p₁ from
                congrArg Prod.fst (e.apply_symm_apply _)], h₁⟩,
        ⟨e.symm (p₂, q₂), by
          rw [show Xᶜ.domRestrict (e.symm (p₂, q₂)) = q₂ from
                congrArg Prod.snd (e.apply_symm_apply _),
              show Xᶜ.domRestrict (e.symm (p₁, q₂)) = q₂ from
                congrArg Prod.snd (e.apply_symm_apply _)], h₂⟩⟩)
    (fun p _ q _ hs => by
      simpa only [cutAcceptFun_eq_true_iff] using (N.nonempty_feasibleCutStates_iff L _).1 hs)
    (fun p _ q _ hne => (N.nonempty_feasibleCutStates_iff L _).2 <| by
      have ht : cutAcceptFun N.accepted X p q = true := by simpa [Bool.eq_not] using hne
      exact (cutAcceptFun_eq_true_iff N.accepted X p q).1 ht)).trans ?_
  exact Set.encard_le_encard fun s ⟨p, _, q, _, hs⟩ => ⟨e.symm (p, q), hs⟩

/-- **Network-cut cover bound by the crossing assignment budget.** With finite alphabet `U` and
finitely many edges `E`, the `true`-cover number of acceptance across `N.readIn L` is at most
`|U| ^ |(N.edgeCut L)|`. -/
theorem coverNumberFun_accepted_le_card_cut [Fintype U] [Finite E] (N : Network U ι V E)
    (L : Set V) :
    Communication.Nondeterministic.coverNumberFun true
        (cutAcceptFun N.accepted (N.readIn L)) Set.univ Set.univ ≤
      (Fintype.card U ^ (N.edgeCut L).ncard : ℕ) := by
  classical
  let := Fintype.ofFinite ↥(N.edgeCut L)
  refine (N.coverNumberFun_accepted_le_encard_activeCutStates L).trans ?_
  have hcard : Fintype.card (N.edgeCut L → U) = Fintype.card U ^ (N.edgeCut L).ncard := by
    simp [Set.fintypeCard_eq_ncard]
  rw [← hcard]
  exact (Set.encard_le_encard (Set.subset_univ _)).trans_eq (by simp)

/-- **Empty-cut boundary case.** When no edge crosses `L`, there is a unique empty crossing
assignment (`|S| = 1`), so the `true`-cover number of acceptance is at most `1`. -/
theorem coverNumberFun_accepted_le_one_of_edgeCut_empty (N : Network U ι V E) {L : Set V}
    (hempty : N.edgeCut L = ∅) :
    Communication.Nondeterministic.coverNumberFun true
        (cutAcceptFun N.accepted (N.readIn L)) Set.univ Set.univ ≤ 1 := by
  have hsub : (N.activeCutStates L).Subsingleton := fun s _ t _ =>
    funext fun e => False.elim (by simpa [hempty] using e.property)
  exact (N.coverNumberFun_accepted_le_encard_activeCutStates L).trans
    (Set.encard_le_one_iff.mpr fun _ _ ha hb => hsub ha hb)

open Classical in
/-- **Boolean network cover bound via `exists_feasibleCutStateData`.** Directly instantiates
`coverNumberFun_le_card_of_rectangularFibers` using the rectangular feasible-state family from
`BinomialBasis.lean`. -/
theorem coverNumberFun_accepted_bool_le_two_pow [Finite E] (N : Network Bool ι V E) (L : Set V) :
    Communication.Nondeterministic.coverNumberFun true
        (cutAcceptFun N.accepted (N.readIn L)) Set.univ Set.univ ≤
      (2 ^ (N.edgeCut L).ncard : ℕ) := by
  let := Fintype.ofFinite ↥(N.edgeCut L)
  let e := Equiv.piEquivPiSubtypeProd (· ∈ N.readIn L) fun _ => Bool
  obtain ⟨A, _, hacc, hrect⟩ := N.exists_feasibleCutStateData L
  have hcard : Fintype.card (N.edgeCut L → Bool) = 2 ^ (N.edgeCut L).ncard := by
    simp [Set.fintypeCard_eq_ncard]
  rw [← hcard]
  refine Communication.Nondeterministic.coverNumberFun_le_card_of_rectangularFibers
    (S := N.edgeCut L → Bool) (fun p q s => s ∈ A (e.symm (p, q))) (fun s => ?_) fun p _ q _ => ?_
  · obtain ⟨U, V, huv⟩ := hrect s
    refine ⟨U, V, fun p _ q _ => ?_⟩
    have h := Set.ext_iff.mp huv (e.symm (p, q))
    have hp : (N.readIn L).domRestrict (e.symm (p, q)) = p :=
      congrArg Prod.fst (e.apply_symm_apply _)
    have hq : (N.readIn L)ᶜ.domRestrict (e.symm (p, q)) = q :=
      congrArg Prod.snd (e.apply_symm_apply _)
    simpa [rectangle, hp, hq] using h
  · rw [cutAcceptFun_eq_true_iff, hacc, Finset.card_ne_zero, Finset.Nonempty]

/-! ### Cut multiplicity matrix, rank, nonnegative rank, and `PairAtlas` unambiguity -/

open Classical in
/-- Arithmetic feasible-state multiplicity matrix of `N` across the cut `L`: entry `(p, q)` counts
the number of distinct feasible crossing-edge assignments for the glued input `e.symm (p, q)`,
cast into the semiring `R`. -/
noncomputable def cutMultiplicityMatrix (R : Type*) [Semiring R] (N : Network U ι V E) (L : Set V) :
    Matrix (N.readIn L → U) (↥(N.readIn L)ᶜ → U) R :=
  let e := Equiv.piEquivPiSubtypeProd (· ∈ N.readIn L) fun _ => U
  Matrix.of fun p q => ((N.feasibleCutStates L (e.symm (p, q))).ncard : R)

open Classical in
/-- Entry `(p, q)` of `cutMultiplicityMatrix R N L` is the feasible-state count on the glued
input. -/
@[simp] theorem cutMultiplicityMatrix_apply (R : Type*) [Semiring R] (N : Network U ι V E)
    (L : Set V) (p : N.readIn L → U) (q : ↥(N.readIn L)ᶜ → U) :
    N.cutMultiplicityMatrix R L p q =
      ((N.feasibleCutStates L
        ((Equiv.piEquivPiSubtypeProd (· ∈ N.readIn L) fun _ => U).symm (p, q))).ncard : R) := by
  simp only [cutMultiplicityMatrix, Matrix.of_apply]

open Classical in
/-- Pointwise separator factorization of `cutMultiplicityMatrix` across `N.edgeCut L → U`. -/
theorem cutMultiplicityMatrix_apply_eq_sum (R : Type*) [Semiring R] [Fintype U]
    (N : Network U ι V E) (L : Set V) [Fintype ↥(N.edgeCut L)]
    (p : N.readIn L → U) (q : ↥(N.readIn L)ᶜ → U) :
    N.cutMultiplicityMatrix R L p q =
      ∑ s : N.edgeCut L → U,
        (if ∃ x, (N.readIn L).domRestrict x = p ∧ s ∈ N.feasibleCutStates L x then (1 : R) else 0) *
        (if ∃ y, (N.readIn L)ᶜ.domRestrict y = q ∧ s ∈ N.feasibleCutStates L y then 1 else 0) := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ N.readIn L) fun _ => U
  have hs (s : N.edgeCut L → U) := N.mem_feasibleCutStates_iff L s (e.symm (p, q))
  rw [show (N.readIn L).domRestrict (e.symm (p, q)) = p from
        congrArg Prod.fst (e.apply_symm_apply _),
    show (N.readIn L)ᶜ.domRestrict (e.symm (p, q)) = q from
        congrArg Prod.snd (e.apply_symm_apply _)] at hs
  simp only [cutMultiplicityMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul, ← ite_and, ← hs,
    Finset.sum_boole, Set.ncard_eq_toFinset_card']
  exact congrArg (fun S : Finset _ => (S.card : R)) (Finset.ext fun s => by simp [e])

/-- **Matrix rank bound for cut multiplicity.** Over any commutative semiring with the strong rank
condition (in particular any field), the cut multiplicity matrix has rank at most
`|U| ^ |(N.edgeCut L)|`. -/
theorem rank_cutMultiplicityMatrix_le (R : Type*) [CommSemiring R] [StrongRankCondition R]
    [Fintype U] [Finite E] (N : Network U ι V E) (L : Set V) :
    (N.cutMultiplicityMatrix R L).rank ≤ Fintype.card U ^ (N.edgeCut L).ncard := by
  classical
  let := Fintype.ofFinite ↥(N.edgeCut L)
  have hcard : Fintype.card (N.edgeCut L → U) = Fintype.card U ^ (N.edgeCut L).ncard := by
    simp [Set.fintypeCard_eq_ncard]
  rw [← hcard]
  exact Cslib.ForMathlib.Matrix.rank_le_card_of_eq_sum_mul _ _ fun p q =>
    N.cutMultiplicityMatrix_apply_eq_sum R L p q

open Classical in
/-- **Nonnegative factorization for cut multiplicity.** Over any ordered semiring with `0 ≤ 1`,
`N.cutMultiplicityMatrix R L` has a `{0, 1}` nonnegative factorization indexed by
`N.edgeCut L → U`. -/
theorem hasNonnegFactorization_cutMultiplicityMatrix (R : Type*) [Semiring R] [PartialOrder R]
    [ZeroLEOneClass R] [Fintype U] (N : Network U ι V E) (L : Set V) [Fintype ↥(N.edgeCut L)] :
    (N.cutMultiplicityMatrix R L).HasNonnegFactorization (N.edgeCut L → U) := by
  have h01 (P : Prop) : (0 : R) ≤ if P then 1 else 0 := by split_ifs <;> simp
  refine ⟨Matrix.of fun p s =>
      if ∃ x, (N.readIn L).domRestrict x = p ∧ s ∈ N.feasibleCutStates L x then 1 else 0,
    Matrix.of fun s q =>
      if ∃ y, (N.readIn L)ᶜ.domRestrict y = q ∧ s ∈ N.feasibleCutStates L y then 1 else 0,
    fun _ _ => h01 _, fun _ _ => h01 _, Matrix.ext fun p q => by
      simpa only [Matrix.mul_apply, Matrix.of_apply] using
        (N.cutMultiplicityMatrix_apply_eq_sum R L p q).symm⟩

/-- **Nonnegative rank bound for cut multiplicity.** -/
theorem nonnegRank_cutMultiplicityMatrix_le (R : Type*) [Semiring R] [PartialOrder R]
    [ZeroLEOneClass R] [Fintype U] [Finite E] (N : Network U ι V E) (L : Set V) :
    (N.cutMultiplicityMatrix R L).nonnegRank ≤ (Fintype.card U ^ (N.edgeCut L).ncard : ℕ) := by
  classical
  let := Fintype.ofFinite ↥(N.edgeCut L)
  have hcard : Fintype.card (N.edgeCut L → U) = Fintype.card U ^ (N.edgeCut L).ncard := by
    simp [Set.fintypeCard_eq_ncard]
  rw [← hcard]
  exact (N.hasNonnegFactorization_cutMultiplicityMatrix R L).nonnegRank_le

/-- **Boolean support vs. arithmetic multiplicity.** In characteristic zero, the nonzero support of
`N.cutMultiplicityMatrix R L` is exactly `cutAcceptFun N.accepted (N.readIn L)`. -/
theorem cutAcceptFun_eq_true_iff_cutMultiplicityMatrix_ne_zero (R : Type*) [Semiring R]
    [CharZero R] [Finite U] [Finite E] (N : Network U ι V E) (L : Set V)
    (p : N.readIn L → U) (q : ↥(N.readIn L)ᶜ → U) :
    cutAcceptFun N.accepted (N.readIn L) p q = true ↔ N.cutMultiplicityMatrix R L p q ≠ 0 := by
  classical
  rw [cutAcceptFun_eq_true_iff, cutMultiplicityMatrix, Matrix.of_apply, Nat.cast_ne_zero,
    ← Nat.pos_iff_ne_zero, Set.ncard_pos, N.nonempty_feasibleCutStates_iff]

/-- **Exact characterization of when cut multiplicity equals the Boolean acceptance matrix.** Over
any characteristic-zero semiring, `N.cutMultiplicityMatrix R L` coincides with
`Communication.communicationMatrix R (cutAcceptFun N.accepted (N.readIn L))` if and only if every
input has at most one feasible crossing-edge assignment (unambiguous cut). Whenever some input has
two or more feasible crossing assignments, the multiplicity matrix exceeds the `{0, 1}` Boolean
support matrix at that entry. -/
theorem cutMultiplicityMatrix_eq_communicationMatrix_iff_subsingleton (R : Type*) [Semiring R]
    [CharZero R] [Finite U] [Finite E] (N : Network U ι V E) (L : Set V) :
    N.cutMultiplicityMatrix R L =
        Communication.communicationMatrix R (cutAcceptFun N.accepted (N.readIn L)) ↔
      ∀ x, (N.feasibleCutStates L x).Subsingleton := by
  classical
  set e := Equiv.piEquivPiSubtypeProd (· ∈ N.readIn L) fun _ => U
  constructor
  · intro h x
    have hent := congrArg (fun M => M ((N.readIn L).domRestrict x) ((N.readIn L)ᶜ.domRestrict x)) h
    have hback : e.symm ((N.readIn L).domRestrict x, (N.readIn L)ᶜ.domRestrict x) = x :=
      e.symm_apply_apply x
    simp only [cutMultiplicityMatrix, Communication.communicationMatrix, Matrix.of_apply,
      cutAcceptFun_eq_true_iff] at hent
    change ((N.feasibleCutStates L (e.symm _)).ncard : R) =
      if e.symm _ ∈ N.accepted then 1 else 0 at hent
    rw [hback] at hent
    have hcard : (N.feasibleCutStates L x).ncard ≤ 1 := by
      by_cases hx : x ∈ N.accepted
      · simp only [hx, ↓reduceIte] at hent
        exact (Nat.cast_injective (R := R) (by simpa using hent)).le
      · simp only [hx, ↓reduceIte, Nat.cast_eq_zero] at hent
        omega
    exact (Set.ncard_le_one_iff_eq).mp hcard |> fun hsub =>
      hsub.elim (fun he => he ▸ Set.subsingleton_empty)
        fun ⟨a, ha⟩ => ha ▸ Set.subsingleton_singleton
  · intro hsub
    ext p q
    simp only [cutMultiplicityMatrix, Communication.communicationMatrix, Matrix.of_apply,
      cutAcceptFun_eq_true_iff]
    change ((N.feasibleCutStates L (e.symm (p, q))).ncard : R) =
      if e.symm (p, q) ∈ N.accepted then 1 else 0
    by_cases hx : e.symm (p, q) ∈ N.accepted
    · obtain ⟨s, hs⟩ := (N.nonempty_feasibleCutStates_iff L _).2 hx
      have hsing : N.feasibleCutStates L (e.symm (p, q)) = {s} :=
        Set.Subset.antisymm (fun t ht => hsub _ ht hs) (Set.singleton_subset_iff.2 hs)
      simp [hx, hsing]
    · have hemp : N.feasibleCutStates L (e.symm (p, q)) = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun s hs =>
          hx ((N.nonempty_feasibleCutStates_iff L _).1 ⟨s, hs⟩)
      simp [hx, hemp]

/-- **Unambiguous cut agreement with `PairAtlas`.** When every input has at most one feasible
crossing-edge assignment across `L`, the Boolean acceptance matrix across `N.readIn L` admits an
unambiguous `|U| ^ |(N.edgeCut L)|`-rectangle partition (`Basis.HasUnambiguousRectangles`). -/
theorem hasUnambiguousRectangles_of_subsingleton [Fintype U] [Finite E] (N : Network U ι V E)
    (L : Set V) (hsub : ∀ x, (N.feasibleCutStates L x).Subsingleton) :
    Basis.HasUnambiguousRectangles (cutAcceptFun N.accepted (N.readIn L))
      (Fintype.card U ^ (N.edgeCut L).ncard) := by
  classical
  let := Fintype.ofFinite ↥(N.edgeCut L)
  let e := Equiv.piEquivPiSubtypeProd (· ∈ N.readIn L) fun _ => U
  let k := Fintype.card U ^ (N.edgeCut L).ncard
  let es : Fin k ≃ (N.edgeCut L → U) :=
    (Fintype.equivFinOfCardEq (by simp [k, Set.fintypeCard_eq_ncard])).symm
  refine ⟨fun r p => decide (∃ x, (N.readIn L).domRestrict x = p ∧ es r ∈ N.feasibleCutStates L x),
    fun r q => decide (∃ y, (N.readIn L)ᶜ.domRestrict y = q ∧ es r ∈ N.feasibleCutStates L y),
    fun p q => ?_⟩
  have hfilt : (Finset.univ.filter fun r : Fin k =>
        decide (∃ x, (N.readIn L).domRestrict x = p ∧ es r ∈ N.feasibleCutStates L x) &&
        decide (∃ y, (N.readIn L)ᶜ.domRestrict y = q ∧ es r ∈ N.feasibleCutStates L y)).card =
      (N.feasibleCutStates L (e.symm (p, q))).ncard := by
    rw [Set.ncard_eq_toFinset_card']
    refine Finset.card_equiv es fun r => ?_
    have hs := N.mem_feasibleCutStates_iff L (es r) (e.symm (p, q))
    rw [show (N.readIn L).domRestrict (e.symm (p, q)) = p from
          congrArg Prod.fst (e.apply_symm_apply _),
      show (N.readIn L)ᶜ.domRestrict (e.symm (p, q)) = q from
          congrArg Prod.snd (e.apply_symm_apply _)] at hs
    simp [hs]
  rw [hfilt]
  have heq := congrArg (fun M => M p q)
    ((N.cutMultiplicityMatrix_eq_communicationMatrix_iff_subsingleton ℕ L).2 hsub)
  simpa only [cutMultiplicityMatrix, Communication.communicationMatrix, Matrix.of_apply,
    Nat.cast_id] using heq

/-- **Unambiguous-cut rank bound via `PairAtlas`.** -/
theorem rank_communicationMatrix_le_of_subsingleton (R : Type*) [CommRing R]
    [StrongRankCondition R] [Fintype U] [Finite ι] [Finite E] (N : Network U ι V E) (L : Set V)
    (hsub : ∀ x, (N.feasibleCutStates L x).Subsingleton) :
    (Communication.communicationMatrix R (cutAcceptFun N.accepted (N.readIn L))).rank ≤
      Fintype.card U ^ (N.edgeCut L).ncard :=
  (N.hasUnambiguousRectangles_of_subsingleton L hsub).rank_le R

/-- **Unambiguous-cut nonnegative rank bound via `PairAtlas`.** -/
theorem nonnegRank_communicationMatrix_le_of_subsingleton (R : Type*) [Semiring R] [PartialOrder R]
    [ZeroLEOneClass R] [Fintype U] [Finite E] (N : Network U ι V E) (L : Set V)
    (hsub : ∀ x, (N.feasibleCutStates L x).Subsingleton) :
    (Communication.communicationMatrix R (cutAcceptFun N.accepted (N.readIn L))).nonnegRank ≤
      (Fintype.card U ^ (N.edgeCut L).ncard : ℕ) :=
  (N.hasUnambiguousRectangles_of_subsingleton L hsub).nonnegRank_le R

end Network

namespace ReadOnceNBP

variable {ι U M : Type*}

/-- States at layer `t` through which some accepting path for `x` passes. -/
@[expose] def feasibleLayerStates (P : ReadOnceNBP ι U M) (t : ℕ) (x : ι → U) : Set M :=
  {m | ∃ γ, P.IsAcceptingPath x γ ∧ γ t = m}

/-- All states at layer `t` through which some accepting path passes (the active layer width). -/
@[expose] def activeLayerStates (P : ReadOnceNBP ι U M) (t : ℕ) : Set M :=
  {m | ∃ x, m ∈ P.feasibleLayerStates t x}

/-- An input is accepted if and only if some layer-`t` state is feasible on it. -/
theorem nonempty_feasibleLayerStates_iff (P : ReadOnceNBP ι U M) (t : ℕ) (x : ι → U) :
    (P.feasibleLayerStates t x).Nonempty ↔ x ∈ P.accepted :=
  ⟨fun ⟨_, γ, hγ, _⟩ => ⟨γ, hγ⟩, fun ⟨γ, hγ⟩ => ⟨γ t, γ, hγ, rfl⟩⟩

/-- **Rectangular feasibility fibers at a fixed branching-program layer.** By
`IsAcceptingPath.splice`, every layer-`t` state `m` has a rectangular feasibility fiber across the
fixed input bipartition `P.revealed t | (P.revealed t)ᶜ`. -/
theorem mem_feasibleLayerStates_iff (P : ReadOnceNBP ι U M) (t : ℕ) (m : M) (z : ι → U) :
    m ∈ P.feasibleLayerStates t z ↔
      (∃ x, (P.revealed t).domRestrict x = (P.revealed t).domRestrict z ∧
        m ∈ P.feasibleLayerStates t x) ∧
      (∃ y, (P.revealed t)ᶜ.domRestrict y = (P.revealed t)ᶜ.domRestrict z ∧
        m ∈ P.feasibleLayerStates t y) := by
  refine ⟨fun h => ⟨⟨z, rfl, h⟩, ⟨z, rfl, h⟩⟩, ?_⟩
  rintro ⟨⟨x, hx, γ, hγ, hγm⟩, ⟨y, hy, δ, hδ, hδm⟩⟩
  refine ⟨fun s => if s ≤ t then γ s else δ s,
    hγ.splice hδ (hγm.trans hδm.symm)
      (domRestrict_eq_domRestrict_iff.mp hx.symm)
      (domRestrict_eq_domRestrict_iff.mp hy.symm), ?_⟩
  simp [hγm]

open Classical in
/-- **Read-once NBP cover bound by active layer width.** Fixing layer `t` fixes the input partition
`P.revealed t | (P.revealed t)ᶜ` across all states in `P.activeLayerStates t`. Multiple accepting
paths passing through the same boundary state count once, giving `C¹ ≤ |(P.activeLayerStates t)|`.
-/
theorem coverNumberFun_accepted_le_encard_activeLayerStates (P : ReadOnceNBP ι U M) (t : ℕ) :
    Communication.Nondeterministic.coverNumberFun true
        (cutAcceptFun P.accepted (P.revealed t)) Set.univ Set.univ ≤
      (P.activeLayerStates t).encard := by
  let X := P.revealed t
  let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => U
  refine (Communication.Nondeterministic.coverNumber_le_encard_of_rectangularFibers
    (S := M)
    (fun p q m => m ∈ P.feasibleLayerStates t (e.symm (p, q)))
    (fun m p₁ _ q₁ _ p₂ _ q₂ _ h₁ h₂ => (P.mem_feasibleLayerStates_iff t m _).2
      ⟨⟨e.symm (p₁, q₁), by
          rw [show X.domRestrict (e.symm (p₁, q₁)) = p₁ from
                congrArg Prod.fst (e.apply_symm_apply _),
              show X.domRestrict (e.symm (p₁, q₂)) = p₁ from
                congrArg Prod.fst (e.apply_symm_apply _)], h₁⟩,
        ⟨e.symm (p₂, q₂), by
          rw [show Xᶜ.domRestrict (e.symm (p₂, q₂)) = q₂ from
                congrArg Prod.snd (e.apply_symm_apply _),
              show Xᶜ.domRestrict (e.symm (p₁, q₂)) = q₂ from
                congrArg Prod.snd (e.apply_symm_apply _)], h₂⟩⟩)
    (fun p _ q _ hm => by
      simpa only [cutAcceptFun_eq_true_iff] using (P.nonempty_feasibleLayerStates_iff t _).1 hm)
    (fun p _ q _ hne => (P.nonempty_feasibleLayerStates_iff t _).2 <| by
      have ht : cutAcceptFun P.accepted X p q = true := by simpa [Bool.eq_not] using hne
      exact (cutAcceptFun_eq_true_iff P.accepted X p q).1 ht)).trans ?_
  exact Set.encard_le_encard fun m ⟨p, _, q, _, hm⟩ => ⟨e.symm (p, q), hm⟩

/-- **Read-once NBP cover bound by ambient state cardinality.** -/
theorem coverNumberFun_accepted_le_card_states [Fintype M] (P : ReadOnceNBP ι U M) (t : ℕ) :
    Communication.Nondeterministic.coverNumberFun true
        (cutAcceptFun P.accepted (P.revealed t)) Set.univ Set.univ ≤
      Fintype.card M :=
  (P.coverNumberFun_accepted_le_encard_activeLayerStates t).trans <|
    (Set.encard_le_encard (Set.subset_univ _)).trans_eq (by simp)

end ReadOnceNBP

end Cslib.Circuits.Frontier
