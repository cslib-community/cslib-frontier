/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.SetAgreement.ImmediateSnapshot
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Computability.Distributed.SetAgreement.Involution
import CslibFrontier.Foundations.Combinatorics.Sperner.Kuhn
import CslibFrontier.Foundations.Data.Finset.Involution
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.Finset.Prod

/-!
# Combinatorial Sperner Parity for `R`-Round `IIS` Executions

By induction on `#U`, combining `Cslib.Sperner.odd_card_doors_iff_surjective` with the interior
execution involution `flipIISExec` on interior doors and `boundaryExecEquiv` on boundary doors,
this module proves that every carrier-valid coloring `c : IISView V Input R → V`
(`∀ v, c v ∈ v.carrier`) admits an odd number (hence at least one) of panchromatic `R`-round `IIS`
executions hitting all `#U` colors (after [HerlihyShavit1999], §3.3, Lemma 3.2, p. 880, and §5.2,
Definitions 5.3–5.4, pp. 897–898).

## Main definitions

* `Cslib.Distributed.SetAgreement.IsCarrierColoring`,
  `Cslib.Distributed.SetAgreement.IsCarrierColoringOn`: global and subface-relativized
  carrier-valid `IIS` view colorings.
* `Cslib.Distributed.SetAgreement.IsPanchromaticIIS`: panchromatic `R`-round `IIS` executions.

## Main results

* `Cslib.Distributed.SetAgreement.odd_card_panchromatic_iis_of_on`,
  `Cslib.Distributed.SetAgreement.odd_card_panchromatic_iis`,
  `Cslib.Distributed.SetAgreement.exists_panchromatic_iis`: odd parity and existence of
  panchromatic `R`-round `IIS` executions.

## References

* [M. Herlihy, N. Shavit, *The Topological Structure of Asynchronous
  Computability*][HerlihyShavit1999]
-/

public section

namespace Cslib.Distributed.SetAgreement

open Finset

section SpernerParity

variable {V Input : Type*} [DecidableEq V] [DecidableEq Input]

/-- Global carrier-validity of an `R`-round `IIS` view coloring (`Sperner` condition on the
iterated chromatic subdivision): every view `v` is colored by a process in `v.carrier`. -/
@[expose]
def IsCarrierColoring {R : ℕ} (c : IISView V Input R → V) : Prop :=
  ∀ v : IISView V Input R, c v ∈ v.carrier

/-- Subface-relativized carrier-validity on `U : Finset V` at input `inp`: for every active subset
`U' ⊆ U` and every `R`-round `IIS` execution on `U'`, each process `p ∈ U'` is colored by a member
of `(iisRun inp E p).carrier`. -/
@[expose]
def IsCarrierColoringOn (U : Finset V) (inp : V → Input) {R : ℕ}
    (c : IISView V Input R → V) : Prop :=
  ∀ U' ⊆ U, ∀ (E : Fin R → ISSchedule U') (p : V),
    p ∈ U' → c (iisRun inp E p) ∈ (iisRun inp E p).carrier

private theorem IsCarrierColoring.on {R : ℕ} {c : IISView V Input R → V} (hc : IsCarrierColoring c)
    (U : Finset V) (inp : V → Input) : IsCarrierColoringOn U inp c :=
  fun _ _ E p _ => hc (iisRun inp E p)

/-- An `R`-round `IIS` execution `E` on `U` is *panchromatic* under coloring `c` at input `inp`
when every process color `b ∈ U` is decided by some active process `p ∈ U`. -/
@[expose]
def IsPanchromaticIIS (U : Finset V) (inp : V → Input) {R : ℕ}
    (c : IISView V Input R → V) (E : Fin R → ISSchedule U) : Prop :=
  ∀ b ∈ U, ∃ p ∈ U, c (iisRun inp E p) = b

instance instDecidableIsPanchromaticIIS (U : Finset V) (inp : V → Input) {R : ℕ}
    (c : IISView V Input R → V) (E : Fin R → ISSchedule U) :
    Decidable (IsPanchromaticIIS U inp c E) :=
  inferInstanceAs (Decidable (∀ b ∈ U, ∃ p ∈ U, c (iisRun inp E p) = b))

/-- Door predicate for `E : Fin R → ISSchedule U` at facet `k ∈ U` avoiding color `q₀`: every
color `b ∈ U \ {q₀}` appears at some vertex `j ∈ U \ {k}`. -/
private def IsIISDoor (U : Finset V) (inp : V → Input) {R : ℕ}
    (c : IISView V Input R → V) (q₀ : V) (E : Fin R → ISSchedule U) (k : V) : Prop :=
  ∀ b ∈ U, b ≠ q₀ → ∃ j ∈ U, j ≠ k ∧ c (iisRun inp E j) = b

private instance instDecidableIsIISDoor (U : Finset V) (inp : V → Input) {R : ℕ}
    (c : IISView V Input R → V) (q₀ : V) (E : Fin R → ISSchedule U) (k : V) :
    Decidable (IsIISDoor U inp c q₀ E k) :=
  inferInstanceAs (Decidable (∀ b ∈ U, b ≠ q₀ → ∃ j ∈ U, j ≠ k ∧ c (iisRun inp E j) = b))

/-- Finset of all `(execution, facet)` doors on `U` avoiding color `q₀`. -/
private def iisDoorSet (U : Finset V) (inp : V → Input) {R : ℕ}
    (c : IISView V Input R → V) (q₀ : V) : Finset ((Fin R → ISSchedule U) × V) :=
  ((univ : Finset (Fin R → ISSchedule U)) ×ˢ U).filter fun p => IsIISDoor U inp c q₀ p.1 p.2

private theorem mem_iisDoorSet {U : Finset V} {inp : V → Input} {R : ℕ}
    {c : IISView V Input R → V} {q₀ : V} {p : (Fin R → ISSchedule U) × V} :
    p ∈ iisDoorSet U inp c q₀ ↔ p.2 ∈ U ∧ IsIISDoor U inp c q₀ p.1 p.2 := by
  simp only [iisDoorSet, mem_filter, mem_product, mem_univ, true_and]

/-- Single-execution door parity from `Cslib.Sperner.odd_card_doors_iff_surjective`. -/
private theorem odd_card_iisDoors_iff_panchromatic {U : Finset V} {inp : V → Input} {R : ℕ}
    {c : IISView V Input R → V} (hc : IsCarrierColoringOn U inp c) {q₀ : V} (hq₀ : q₀ ∈ U)
    (E : Fin R → ISSchedule U) :
    Odd #{k ∈ U | IsIISDoor U inp c q₀ E k} ↔ IsPanchromaticIIS U inp c E := by
  let f : U → U := fun x =>
    ⟨c (iisRun inp E x.val),
      carrier_iisRun_subset inp E x.property (hc U Subset.rfl E x.val x.property)⟩
  let b₀ : U := ⟨q₀, hq₀⟩
  have hsperner := Cslib.Sperner.odd_card_doors_iff_surjective f b₀ rfl
  have hcard_eq : #{k : U | ∀ b ≠ b₀, ∃ j ≠ k, f j = b} =
      #{k ∈ U | IsIISDoor U inp c q₀ E k} := by
    refine card_nbij' (fun x => x.val)
      (fun k => if hk : k ∈ U then ⟨k, hk⟩ else b₀) ?_ ?_ ?_ ?_
    · rintro ⟨k, hk⟩ hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      refine ⟨hk, fun b hbU hbq₀ => ?_⟩
      obtain ⟨⟨j, hjU⟩, hjk, hfj⟩ := hx ⟨b, hbU⟩ (fun h => hbq₀ (congrArg Subtype.val h))
      exact ⟨j, hjU, fun h => hjk (Subtype.ext h), congrArg Subtype.val hfj⟩
    · intro k hk_in
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hk_in ⊢
      obtain ⟨hkU, hdoor⟩ := hk_in
      simp only [hkU, ↓reduceDIte]
      rintro ⟨b, hbU⟩ hbb₀
      obtain ⟨j, hjU, hjk, hcj⟩ := hdoor b hbU (fun h => hbb₀ (Subtype.ext h))
      exact ⟨⟨j, hjU⟩, fun h => hjk (congrArg Subtype.val h), Subtype.ext hcj⟩
    · rintro ⟨k, hk⟩ _
      simp only [hk, ↓reduceDIte]
    · intro k hk_in
      simp only [coe_filter, Set.mem_ofPred_eq] at hk_in
      simp only [hk_in.1, ↓reduceDIte]
  have hsurj_iff : Function.Surjective f ↔ IsPanchromaticIIS U inp c E := by
    constructor
    · intro hsurj b hbU
      obtain ⟨⟨p, hpU⟩, hp⟩ := hsurj ⟨b, hbU⟩
      exact ⟨p, hpU, congrArg Subtype.val hp⟩
    · intro hpanch ⟨b, hbU⟩
      obtain ⟨p, hpU, hp⟩ := hpanch b hbU
      exact ⟨⟨p, hpU⟩, Subtype.ext hp⟩
  rw [← hcard_eq, hsperner, hsurj_iff]

/-- Interior doors (`¬ IsBoundaryExecAt k E`) have even cardinality since `flipIISExec` pairs them
without fixed points while preserving all views away from `k`. -/
private theorem even_card_interior_iisDoors (U : Finset V) (inp : V → Input) {R : ℕ}
    (c : IISView V Input R → V) (q₀ : V) :
    Even #((iisDoorSet U inp c q₀).filter fun p => ¬ IsBoundaryExecAt p.2 p.1) := by
  let g : (Fin R → ISSchedule U) × V → (Fin R → ISSchedule U) × V :=
    fun p => if hk : p.2 ∈ U then (flipIISExec hk p.1, p.2) else p
  refine Finset.even_card_of_involution g ?_ ?_ ?_
  · rintro ⟨E, k⟩ hp
    simp only [mem_filter, mem_iisDoorSet] at hp ⊢
    obtain ⟨⟨hkU, hdoor⟩, hint⟩ := hp
    simp only [g, hkU, ↓reduceDIte, true_and]
    refine ⟨fun b hbU hbq₀ => ?_, (isBoundaryExecAt_flipIISExec_iff hkU E).not.mpr hint⟩
    obtain ⟨j, hjU, hjk, hcj⟩ := hdoor b hbU hbq₀
    exact ⟨j, hjU, hjk, (congrArg c (iisRun_flipIISExec_of_ne hkU inp E hjk)).trans hcj⟩
  · rintro ⟨E, k⟩ hp
    have hkU : k ∈ U := (mem_iisDoorSet.mp (mem_filter.mp hp).1).1
    simp only [g, hkU, ↓reduceDIte, flipIISExec_flipIISExec]
  · rintro ⟨E, k⟩ hp hcon
    obtain ⟨⟨hkU, -⟩, hint⟩ := by simpa only [mem_filter, mem_iisDoorSet] using hp
    simp only [g, hkU, ↓reduceDIte] at hcon
    exact hint ((flipIISExec_eq_self_iff hkU E).mp (congrArg Prod.fst hcon))

/-- Under a carrier-valid coloring, every `k`-boundary door avoiding color `q₀` must lie on the
`q₀`-boundary facet (`k = q₀`), since no process `j ≠ k` can receive color `k`. -/
private theorem eq_of_isIISDoor_of_isBoundaryExecAt {U : Finset V} {inp : V → Input} {R : ℕ}
    {c : IISView V Input R → V} (hc : IsCarrierColoringOn U inp c) {q₀ : V}
    {E : Fin R → ISSchedule U} {k : V} (hkU : k ∈ U)
    (hdoor : IsIISDoor U inp c q₀ E k) (hbound : IsBoundaryExecAt k E) :
    k = q₀ := by
  by_contra hkq₀
  obtain ⟨j, hjU, hjk, hcj⟩ := hdoor k hkU hkq₀
  let E₀ : Fin R → ISSchedule (U.erase k) := fun r => (E r).dropBoundary (hbound r)
  have hj_er : j ∈ U.erase k := mem_erase.mpr ⟨hjk, hjU⟩
  have hmem_er : c (iisRun inp E j) ∈ U.erase k := by
    rw [← iisRun_dropBoundary_of_ne inp E hbound hjk]
    exact carrier_iisRun_subset inp E₀ hj_er (hc (U.erase k) (erase_subset k U) E₀ j hj_er)
  exact notMem_erase k U (hcj ▸ hmem_er)

/-- A `q₀`-boundary execution `E` forms a door at `q₀` iff its reduced execution on `U.erase q₀`
is panchromatic. -/
private theorem isIISDoor_boundary_iff {U : Finset V} {inp : V → Input} {R : ℕ}
    {c : IISView V Input R → V} {q₀ : V} (hq₀ : q₀ ∈ U)
    {E : Fin R → ISSchedule U} (hbound : IsBoundaryExecAt q₀ E) :
    IsIISDoor U inp c q₀ E q₀ ↔
      IsPanchromaticIIS (U.erase q₀) inp c (boundaryExecEquiv hq₀ R ⟨E, hbound⟩) := by
  constructor
  · intro hdoor b hb
    obtain ⟨hbq₀, hbU⟩ := mem_erase.mp hb
    obtain ⟨j, hjU, hjq₀, hcj⟩ := hdoor b hbU hbq₀
    exact ⟨j, mem_erase.mpr ⟨hjq₀, hjU⟩,
      (congrArg c (iisRun_dropBoundary_of_ne inp E hbound hjq₀)).trans hcj⟩
  · intro hpanch b hbU hbq₀
    obtain ⟨j, hj, hcj⟩ := hpanch b (mem_erase.mpr ⟨hbq₀, hbU⟩)
    obtain ⟨hjq₀, hjU⟩ := mem_erase.mp hj
    exact ⟨j, hjU, hjq₀,
      (congrArg c (iisRun_dropBoundary_of_ne inp E hbound hjq₀)).symm.trans hcj⟩

/-- Subface-relativized odd panchromatic execution parity on `U` under
`IsCarrierColoringOn U inp c`. -/
theorem odd_card_panchromatic_iis_of_on (U : Finset V) (inp : V → Input) {R : ℕ}
    {c : IISView V Input R → V} (hc : IsCarrierColoringOn U inp c) :
    Odd #{E : Fin R → ISSchedule U | IsPanchromaticIIS U inp c E} := by
  induction hn : #U generalizing U with
  | zero =>
    obtain rfl : U = ∅ := card_eq_zero.mp hn
    rw [filter_true_of_mem fun _ _ _ hb => absurd hb (notMem_empty _), card_univ,
      Fintype.card_unique]
    exact odd_one
  | succ n ih =>
    obtain ⟨q₀, hq₀⟩ := card_pos.mp (by omega : 0 < #U)
    have hsum : #(iisDoorSet U inp c q₀) =
        ∑ E : Fin R → ISSchedule U, #{k ∈ U | IsIISDoor U inp c q₀ E k} := by
      simp only [iisDoorSet, card_filter, sum_product]
    rw [show Odd #{E : Fin R → ISSchedule U | IsPanchromaticIIS U inp c E} ↔
        Odd #(iisDoorSet U inp c q₀) by
      simp only [hsum, odd_sum_iff_odd_card_odd, odd_card_iisDoors_iff_panchromatic hc hq₀],
      ← card_filter_add_card_filter_not fun p => ¬ IsBoundaryExecAt p.2 p.1]
    refine (even_card_interior_iisDoors U inp c q₀).add_odd ?_
    simp only [Classical.not_not]
    have hU₀_card : #(U.erase q₀) = n := by rw [card_erase_of_mem hq₀, hn, Nat.add_sub_cancel]
    have hc₀ : IsCarrierColoringOn (U.erase q₀) inp c :=
      fun U' hU' => hc U' (Subset.trans hU' (erase_subset q₀ U))
    convert ih (U.erase q₀) hc₀ hU₀_card using 1
    symm
    refine Finset.card_bij (fun E₀ _ => (((boundaryExecEquiv hq₀ R).symm E₀).val, q₀)) ?_ ?_ ?_
    · intro E₀ hE₀
      simp only [mem_filter, mem_univ, true_and, mem_iisDoorSet] at hE₀ ⊢
      have hb := ((boundaryExecEquiv hq₀ R).symm E₀).property
      refine ⟨⟨hq₀, (isIISDoor_boundary_iff hq₀ hb).mpr ?_⟩, hb⟩
      simpa only [Subtype.coe_eta, Equiv.apply_symm_apply] using hE₀
    · intro _ _ _ _ h
      exact (boundaryExecEquiv hq₀ R).symm.injective (Subtype.ext (Prod.mk.inj h).1)
    · rintro ⟨E, k⟩ hp
      obtain ⟨⟨hkU, hdoor⟩, hbound⟩ := by simpa only [mem_filter, mem_iisDoorSet] using hp
      obtain rfl : k = q₀ := eq_of_isIISDoor_of_isBoundaryExecAt hc hkU hdoor hbound
      refine ⟨boundaryExecEquiv hq₀ R ⟨E, hbound⟩,
        mem_filter.mpr ⟨mem_univ _, (isIISDoor_boundary_iff hq₀ hbound).mp hdoor⟩,
        Prod.ext (congrArg Subtype.val
          ((boundaryExecEquiv hq₀ R).symm_apply_apply ⟨E, hbound⟩)) rfl⟩

/-- Subface-relativized panchromatic existence on `U` under `IsCarrierColoringOn U inp c`. -/
theorem exists_panchromatic_iis_of_on (U : Finset V) (inp : V → Input) {R : ℕ}
    {c : IISView V Input R → V} (hc : IsCarrierColoringOn U inp c) :
    ∃ E : Fin R → ISSchedule U, IsPanchromaticIIS U inp c E := by
  obtain ⟨E, hE⟩ := card_pos.mp (odd_card_panchromatic_iis_of_on U inp hc).pos
  exact ⟨E, (mem_filter.mp hE).2⟩

/-- Iterated immediate snapshot (`IIS`) chromatic-subdivision Sperner parity step for #7504 (after
[Herlihy and Shavit, Lemma 3.2, p. 880, and §5.2, Definitions 5.3–5.4,
pp. 897–898][HerlihyShavit1999]): for every carrier-valid coloring `c : IISView V Input R → V`
(`∀ v, c v ∈ v.carrier`), finite process set `U : Finset V`, and input `inp : V → Input`, the
number of `R`-round `IIS` executions on `U` hitting all `#U` colors is odd. -/
theorem odd_card_panchromatic_iis {R : ℕ} {c : IISView V Input R → V} (hc : IsCarrierColoring c)
    (U : Finset V) (inp : V → Input) :
    Odd #{E : Fin R → ISSchedule U | IsPanchromaticIIS U inp c E} :=
  odd_card_panchromatic_iis_of_on U inp (hc.on U inp)

/-- Iterated immediate snapshot (`IIS`) panchromatic existence step for #7504 (after
[Herlihy and Shavit, Lemma 3.2, p. 880][HerlihyShavit1999]): every carrier-valid coloring admits at
least one panchromatic `R`-round `IIS` execution on `U`. -/
theorem exists_panchromatic_iis {R : ℕ} {c : IISView V Input R → V} (hc : IsCarrierColoring c)
    (U : Finset V) (inp : V → Input) :
    ∃ E : Fin R → ISSchedule U, IsPanchromaticIIS U inp c E :=
  exists_panchromatic_iis_of_on U inp (hc.on U inp)

end SpernerParity

end Cslib.Distributed.SetAgreement
