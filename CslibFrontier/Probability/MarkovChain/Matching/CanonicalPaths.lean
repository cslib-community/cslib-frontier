/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.Conductance
public import CslibFrontier.Probability.MarkovChain.Matching.CanonicalPaths.Walk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical paths and rapid mixing for the monomer-dimer chain (Jerrum and Sinclair, 1989)

This module proves the canonical-path weight bound, conductance, spectral-gap, and mixing-time
bounds of [JerrumSinclair1989], Section 4 (pp. 1164-1166), for the monomer-dimer Markov chain
(`CslibFrontier.Probability.MarkovChain.Matching.MonomerDimer`) on any finite simple graph `G`
with positive edge weights `c : Sym2 V → ℝ`. Building on `monomerDimerCanonicalPath` in
`CslibFrontier.Probability.MarkovChain.Matching.CanonicalPaths.Walk`, we define the injective
complementary matching encoding `monomerDimerCanonicalEncoding`, prove JS89 Eq. (13) for the
non-lazy base-chain ergodic flow (`monomerDimerCanonicalPaths_weight_le`), and eliminate the
auxiliary vertex ordering via `Fintype.equivFin V` to obtain JS89 Theorem 4.2's conductance lower
bound `1 / (8 |E| C_max²)` for the lazy chain (`conductance_monomerDimerChain_ge`), the
corresponding non-lazy base-chain variant `1 / (4 |E| C_max²)`
(`conductance_monomerDimerBaseChain_ge`), canonical-paths spectral-gap lower bounds, and a
lazy mixing-time upper bound (`mixingTime_monomerDimerChain_le`).

The mixing-time upper bound in `mixingTime_monomerDimerChain_le` is polynomial in `|V|`, `|E|`,
numeric `C_max = maxEdgeWeight G c`, `log((1 + C_max) / minEdgeWeight G c)`, and `log(1 / ε)`:
polynomial dependence on numeric `C_max` alone does not yield bit-polynomial runtime for arbitrary
binary-encoded edge weights.

## Main definitions

* `Cslib.Probability.MarkovChain.monomerDimerCanonicalEncoding`: complementary matching encoding
  `σ_t(I, F)` on canonical-path transitions.

## Main results

* `Cslib.Probability.MarkovChain.injOn_monomerDimerCanonicalEncoding`,
  `Cslib.Probability.MarkovChain.monomerDimerCanonicalPaths_weight_le`: encoding injectivity and
  JS89 Eq. (13) weight bound.
* `Cslib.Probability.MarkovChain.conductance_monomerDimerChain_ge`: JS89 Theorem 4.2 lazy
  conductance lower bound `1 / (8 |E| C_max²)`.
* `Cslib.Probability.MarkovChain.conductance_monomerDimerBaseChain_ge`: non-lazy base-chain
  conductance variant `1 / (4 |E| C_max²)`.
* `Cslib.Probability.MarkovChain.spectralGap_monomerDimerBaseChain_ge`,
  `Cslib.Probability.MarkovChain.spectralGap_monomerDimerChain_ge`,
  `Cslib.Probability.MarkovChain.mixingTime_monomerDimerChain_le`: canonical-paths spectral-gap
  bounds and lazy mixing-time bound (polynomial in `|V|`, `|E|`, numeric `C_max`,
  `log((1 + C_max) / c_min)`, and `log(1 / ε)`).

## References

* [M. Jerrum and A. Sinclair, *Approximating the Permanent*][JerrumSinclair1989], Section 4
  (pp. 1164-1166, Eqs. (10)-(13), Theorem 4.2).
* [A. Sinclair, *Improved Bounds for Mixing Rates of Markov Chains and Multicommodity
  Flow*][Sinclair1992].
* [D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*][LevinPeres2017], Sections 12.2
  and 13.3-13.4.
* Reuses the `MarkovChain.mixingTime` API from `CslibFrontier/Probability/MarkovChain/Mixing.lean`
  (Samuel Schlesinger, Renfei Zhou).
-/

public section

open scoped BigOperators ENNReal Cslib.Probability.PMF symmDiff

namespace Cslib.Probability.MarkovChain

open Finset SimpleGraph Cslib.Combinatorics.HamiltonianAndGallai

/-! ### Complementary matching encoding, injectivity, and JS89 Eq. (13) weight bound -/

section EncodingAndWeights

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

private def cycleEraseEdges (I F M M' : Finset (Sym2 V)) : Finset (Sym2 V) :=
  if (M \ M').card = 1 ∧ (M' \ M).card = 1 then
    ((symmDiffCompsOf (symmDiff I F)).filter fun Q =>
      symmDiffCompEndpoints I F Q = ∅ ∧
        (edgesWithin (symmDiff I F) Q ∩ (M' \ M)).Nonempty).biUnion fun Q =>
      match symmDiffCompVertices I F Q with
      | v₀ :: v₁ :: _ => {s(v₀, v₁)}
      | _ => ∅
  else
    ∅

private def canonicalEncodingSet (I F M M' : Finset (Sym2 V)) : Finset (Sym2 V) :=
  symmDiff (symmDiff I F) (M ∪ M') \ cycleEraseEdges I F M M'

/-- The JS89 complementary matching encoding `σ_t(I, F)` ([JerrumSinclair1989], Section 4,
pp. 1165-1166): `(I ∆ F) ∆ (M ∪ M')` for Type 1, Type 2, and open-path Type 0 transitions, and
`((I ∆ F) ∆ (M ∪ M')).erase e₀` for cycle Type 0 transitions. -/
def monomerDimerCanonicalEncoding (G : SimpleGraph V) [DecidableRel G.Adj]
    (I F : GraphMatching G) (t : GraphMatching G × GraphMatching G) : GraphMatching G :=
  toGraphMatching G (canonicalEncodingSet I.val F.val t.1.val t.2.val)

private theorem cycleEraseEdges_eq_empty_of_sdiff_empty {I F A B : Finset (Sym2 V)}
    (h : A \ B = ∅ ∨ B \ A = ∅) : cycleEraseEdges I F A B = ∅ := by
  rcases h with h | h <;> simp [cycleEraseEdges, h]

omit [LinearOrder V] in
private theorem eq_comp_of_mem_edgesWithin_sdiff {I F A B : Finset (Sym2 V)} {K Q : Finset V}
    (hKc : K ∈ symmDiffCompsOf (symmDiff I F)) (hQc : Q ∈ symmDiffCompsOf (symmDiff I F))
    {u v : V} (heQ : s(u, v) ∈ edgesWithin (F \ I) Q) (h21 : B \ A = {s(u, v)})
    (hne : (edgesWithin (symmDiff I F) K ∩ (B \ A)).Nonempty) : K = Q := by
  obtain ⟨f, hf⟩ := hne
  obtain ⟨hfK, hf21⟩ := Finset.mem_inter.mp hf
  rw [h21, Finset.mem_singleton] at hf21
  subst hf21
  by_contra hneK
  exact Finset.disjoint_left.mp (symmDiffCompsOf_pairwiseDisjoint hKc hQc hneK)
    ((Finset.mem_filter.mp hfK).2 u (Sym2.mem_mk_left _ _))
    ((Finset.mem_filter.mp heQ).2 u (Sym2.mem_mk_left _ _))

private theorem cycleEraseEdges_of_shift_open {I F A B : Finset (Sym2 V)} {Q : Finset V}
    (hQc : Q ∈ symmDiffCompsOf (symmDiff I F)) (hEne : (symmDiffCompEndpoints I F Q).Nonempty)
    {u v : V} (heQ : s(u, v) ∈ edgesWithin (F \ I) Q) (h21 : B \ A = {s(u, v)}) :
    cycleEraseEdges I F A B = ∅ := by
  unfold cycleEraseEdges
  split_ifs
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro f hf
    obtain ⟨K, hK, _⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨hKc, hKE, hne⟩ := Finset.mem_filter.mp hK
    exact absurd (eq_comp_of_mem_edgesWithin_sdiff hKc hQc heQ h21 hne ▸ hKE) hEne.ne_empty
  · rfl

private theorem cycleEraseEdges_of_shift_cycle {I F A B : Finset (Sym2 V)} {Q : Finset V}
    (hQc : Q ∈ symmDiffCompsOf (symmDiff I F)) (hE0 : symmDiffCompEndpoints I F Q = ∅)
    {u v : V} (heQ : s(u, v) ∈ edgesWithin (F \ I) Q) {e' : Sym2 V}
    (h12 : A \ B = {e'}) (h21 : B \ A = {s(u, v)})
    {v₀ v₁ : V} {rest : List V} (hcv : symmDiffCompVertices I F Q = v₀ :: v₁ :: rest) :
    cycleEraseEdges I F A B = {s(v₀, v₁)} := by
  have hfil : ((symmDiffCompsOf (symmDiff I F)).filter fun K =>
      symmDiffCompEndpoints I F K = ∅ ∧
      (edgesWithin (symmDiff I F) K ∩ (B \ A)).Nonempty) = {Q} := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hKc, _, hne⟩ => eq_comp_of_mem_edgesWithin_sdiff hKc hQc heQ h21 hne,
      fun h => h ▸ ⟨hQc, hE0, s(u, v), Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp (Finset.mem_filter.mp heQ).1)),
          (Finset.mem_filter.mp heQ).2⟩, h21 ▸ Finset.mem_singleton_self _⟩⟩⟩
  have hcond : (A \ B).card = 1 ∧ (B \ A).card = 1 :=
    ⟨by rw [h12, Finset.card_singleton], by rw [h21, Finset.card_singleton]⟩
  simp only [cycleEraseEdges, hcond, and_self, ↓reduceIte, hfil, Finset.singleton_biUnion, hcv]

omit [Fintype V] [LinearOrder V] in
private theorem shift_sdiffs {A B : Finset (Sym2 V)} {e e' : Sym2 V}
    (henot : e ∉ A) (he'A : e' ∈ A) (hB : B = insert e (A.erase e')) :
    A \ B = {e'} ∧ B \ A = {e} := by
  have hne : e ≠ e' := fun h => henot (h ▸ he'A)
  refine ⟨?_, ?_⟩
  · ext f
    simp only [hB, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    grind
  · ext f
    simp only [hB, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    grind

omit [Fintype V] [LinearOrder V] in
private theorem symmDiff_symmDiff_left (a b c : Finset (Sym2 V)) :
    symmDiff (symmDiff a b) (symmDiff a c) = symmDiff b c := by
  rw [symmDiff_comm a b, symmDiff_assoc, symmDiff_symmDiff_cancel_left]

private theorem encoding_valid_combine {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : GraphMatching G} {pref : List (Finset V)} {Q : Finset V} {A B σQ : Finset (Sym2 V)}
    (hQc : Q ∈ symmDiffCompsOf (symmDiff I.val F.val)) (h2 : 2 ≤ Q.card)
    (hsub : pref.toFinset ⊆ symmDiffCompsOf (symmDiff I.val F.val)) (hQnot : Q ∉ pref.toFinset)
    (hσ : IsEdgeMatching G σQ) (hsubQ : σQ ⊆ edgesWithin (symmDiff I.val F.val) Q)
    (heq : canonicalEncodingSet I.val F.val A B =
      (symmDiff (symmDiff I.val F.val)
        (symmDiff I.val (pref.toFinset.biUnion fun Q' => edgesWithin (symmDiff I.val F.val) Q')) \
          edgesWithin (symmDiff I.val F.val) Q) ∪ σQ) :
    IsEdgeMatching G (canonicalEncodingSet I.val F.val A B) := by
  set M₀ := symmDiff I.val (pref.toFinset.biUnion fun Q' => edgesWithin (symmDiff I.val F.val) Q')
  have hcomp_eq : symmDiff (symmDiff I.val F.val) M₀ =
      symmDiff F.val (pref.toFinset.biUnion fun Q' => edgesWithin (symmDiff I.val F.val) Q') :=
    symmDiff_symmDiff_left I.val F.val _
  have hNmatch : IsEdgeMatching G (symmDiff (symmDiff I.val F.val) M₀) :=
    hcomp_eq ▸ (flipComps_isEdgeMatching I.property F.property hsub).2
  have hcomm : symmDiff F.val I.val = symmDiff I.val F.val := symmDiff_comm F.val I.val
  have hnt := (not_touch_of_flipComps_sdiff F.property I.property (hcomm ▸ hsub)
    (hcomm ▸ hQc) h2 hQnot).2
  rw [heq]
  refine isEdgeMatching_union_disjoint (edgeMatching_subset hNmatch Finset.sdiff_subset) hσ
    fun e₁ he₁ e₂ he₂ v hv1 hv2 => ?_
  obtain ⟨h1, h2'⟩ := Finset.mem_sdiff.mp he₁
  exact hnt e₁ (Finset.mem_sdiff.mpr ⟨by simpa [hcomp_eq, hcomm] using h1, fun h =>
    h2' (Finset.mem_filter.mpr ⟨Finset.mem_symmDiff.mpr (Or.inr
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1)), (Finset.mem_filter.mp h).2⟩)⟩)
    v ((Finset.mem_filter.mp (hsubQ he₂)).2 v hv2) hv1

private theorem encoding_valid_shift {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : GraphMatching G} {pref : List (Finset V)} {Q : Finset V} {A B : Finset (Sym2 V)}
    (hQc : Q ∈ symmDiffCompsOf (symmDiff I.val F.val)) (h2 : 2 ≤ Q.card)
    (hsub : pref.toFinset ⊆ symmDiffCompsOf (symmDiff I.val F.val)) (hQnot : Q ∉ pref.toFinset)
    (hout : ∀ e ∉ edgesWithin (symmDiff I.val F.val) Q,
      (e ∈ A ↔ e ∈ symmDiff I.val
        (pref.toFinset.biUnion fun Q' => edgesWithin (symmDiff I.val F.val) Q')) ∧
      (e ∈ B ↔ e ∈ symmDiff I.val
        (pref.toFinset.biUnion fun Q' => edgesWithin (symmDiff I.val F.val) Q')))
    {ps : List V} {hne : ps ≠ []} {r : ℕ} {hr : r + 2 < ps.length}
    (heQ : s(ps[r], ps[r + 1]) ∈ edgesWithin (F.val \ I.val) Q)
    (henot : s(ps[r], ps[r + 1]) ∉ A) (he'A : s(ps[r + 1], ps[r + 2]) ∈ A)
    (hB : B = insert s(ps[r], ps[r + 1]) (A.erase s(ps[r + 1], ps[r + 2])))
    (hkind0 : ShiftStepKind G I.val F.val Q A B ps hne) :
    IsEdgeMatching G (canonicalEncodingSet I.val F.val A B) := by
  have ⟨h12, h21⟩ := shift_sdiffs henot he'A hB
  rcases hkind0 with ⟨hEne, _, _, hmatchQ⟩ |
    ⟨hE0, he₀Q, _, ⟨v₀, v₁, rest, hcv, he₀eq⟩, hle_er, _, hmatchQ⟩
  · have hce := cycleEraseEdges_of_shift_open hQc hEne heQ h21
    refine encoding_valid_combine hQc h2 hsub hQnot hmatchQ (fun f hf =>
      (Finset.mem_symmDiff.mp hf).elim (fun h => h.1) (fun h => (Finset.mem_inter.mp h.1).2)) ?_
    ext f
    simp only [canonicalEncodingSet, hce, Finset.sdiff_empty, Finset.mem_union,
      Finset.mem_sdiff, Finset.mem_symmDiff, Finset.mem_inter]
    by_cases hfQ : f ∈ edgesWithin (symmDiff I.val F.val) Q
    · have hfD : f ∈ symmDiff I.val F.val := (Finset.mem_filter.mp hfQ).1
      simp only [Finset.mem_symmDiff] at hfD
      grind
    · have ⟨h1, h2'⟩ := hout f hfQ
      simp only [Finset.mem_symmDiff] at h1 h2'
      grind
  · have hce := cycleEraseEdges_of_shift_cycle hQc hE0 heQ h12 h21 hcv
    refine encoding_valid_combine hQc h2 hsub hQnot hmatchQ (fun f hf => by
      have hfl : f ∈ listEdges ps := (Finset.mem_symmDiff.mp hf).elim
        (fun h => h.1) (fun h => (Finset.mem_inter.mp h.1).2)
      rw [hle_er] at hfl
      exact Finset.erase_subset _ _ hfl) ?_
    ext f
    simp only [canonicalEncodingSet, hce, hle_er, ← he₀eq, Finset.mem_union,
      Finset.mem_sdiff, Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_singleton,
      Finset.mem_erase]
    by_cases hfQ : f ∈ edgesWithin (symmDiff I.val F.val) Q
    · have hfD : f ∈ symmDiff I.val F.val := (Finset.mem_filter.mp hfQ).1
      simp only [Finset.mem_symmDiff] at hfD
      grind
    · have ⟨h1, h2'⟩ := hout f hfQ
      simp only [Finset.mem_symmDiff] at h1 h2'
      have hf0 : f ≠ s(ps.getLast hne, ps.head hne) := fun h => hfQ (h ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp (Finset.mem_filter.mp he₀Q).1)),
          (Finset.mem_filter.mp he₀Q).2⟩)
      grind

private theorem monomerDimerCanonicalEncoding_val {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : GraphMatching G} {t : GraphMatching G × GraphMatching G}
    (ht : t ∈ monomerDimerCanonicalPath G I F) :
    IsEdgeMatching G (canonicalEncodingSet I.val F.val t.1.val t.2.val) ∧
    (monomerDimerCanonicalEncoding G I F t).val =
      canonicalEncodingSet I.val F.val t.1.val t.2.val := by
  obtain ⟨pref, Q, _, _, hQc, h2, hsub, hQnot, hspec⟩ := canonicalPath_step_spec ht
  set M₀ := symmDiff I.val (pref.toFinset.biUnion fun Q' => edgesWithin (symmDiff I.val F.val) Q')
  have hvalid : IsEdgeMatching G (canonicalEncodingSet I.val F.val t.1.val t.2.val) := by
    rcases hspec.kind with ⟨e, _, _, hB, hAM₀⟩ | ⟨e, _, _, _, hB, hBM₀⟩ |
      ⟨ps, hne, r, hr, _, _, heQ, _, henot, he'A, _, hB, hkind0⟩
    · have hce := cycleEraseEdges_eq_empty_of_sdiff_empty (I := I.val) (F := F.val)
        (Or.inr (hB ▸ Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset e t.1.val)))
      have hU : t.1.val ∪ t.2.val = M₀ :=
        hAM₀ ▸ hB ▸ Finset.union_eq_left.mpr (Finset.erase_subset e t.1.val)
      have hcomp_eq : symmDiff (symmDiff I.val F.val) M₀ =
          symmDiff F.val
            (pref.toFinset.biUnion fun Q' => edgesWithin (symmDiff I.val F.val) Q') :=
        symmDiff_symmDiff_left I.val F.val _
      simpa [canonicalEncodingSet, hce, hU, hcomp_eq] using
        (flipComps_isEdgeMatching I.property F.property hsub).2
    · have hce := cycleEraseEdges_eq_empty_of_sdiff_empty (I := I.val) (F := F.val)
        (Or.inl (hB ▸ Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_insert e t.1.val)))
      have hU : t.1.val ∪ t.2.val = flipCompSet I.val F.val Q M₀ :=
        hBM₀ ▸ hB ▸ Finset.union_eq_right.mpr (Finset.subset_insert e t.1.val)
      have heq_f : symmDiff (symmDiff I.val F.val) (flipCompSet I.val F.val Q M₀) =
          symmDiff F.val ((insert Q pref.toFinset).biUnion
            fun Q' => edgesWithin (symmDiff I.val F.val) Q') := by
        rw [flipCompSet, symmDiff_biUnion_insert_eq hsub hQc hQnot]
        exact symmDiff_symmDiff_left I.val F.val _
      have hsubQ := Finset.insert_subset_iff.mpr ⟨hQc, hsub⟩
      simpa [canonicalEncodingSet, hce, hU, heq_f] using
        (flipComps_isEdgeMatching I.property F.property hsubQ).2
    · exact encoding_valid_shift hQc h2 hsub hQnot hspec.outside heQ henot he'A hB hkind0
  exact ⟨hvalid, toGraphMatching_val hvalid⟩

private theorem monomerDimerCanonicalEncoding_val_of_sdiff_empty {G : SimpleGraph V}
    [DecidableRel G.Adj]
    {I F : GraphMatching G} {t : GraphMatching G × GraphMatching G}
    (ht : t ∈ monomerDimerCanonicalPath G I F)
    (h : t.1.val \ t.2.val = ∅ ∨ t.2.val \ t.1.val = ∅) :
    (monomerDimerCanonicalEncoding G I F t).val =
      symmDiff (symmDiff I.val F.val) (t.1.val ∪ t.2.val) := by
  rw [(monomerDimerCanonicalEncoding_val ht).2, canonicalEncodingSet,
    cycleEraseEdges_eq_empty_of_sdiff_empty h, Finset.sdiff_empty]

/-- Complete value characterization of `monomerDimerCanonicalEncoding G I F t` on any
canonical-path transition `t ∈ monomerDimerCanonicalPath G I F` ([JerrumSinclair1989], Section 4,
pp. 1165-1166): it equals `(I ∆ F) ∆ (t.1 ∪ t.2)` unless `t` is a Type 0 shift on an even-cycle
component `Q` with `symmDiffCompVertices I F Q = v₀ :: v₁ :: rest`, in which case the initial
cycle edge `s(v₀, v₁)` is erased. -/
theorem monomerDimerCanonicalEncoding_val_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : GraphMatching G} {t : GraphMatching G × GraphMatching G}
    (ht : t ∈ monomerDimerCanonicalPath G I F) :
    ((¬ ∃ Q ∈ symmDiffCompsOf (symmDiff I.val F.val),
        symmDiffCompEndpoints I.val F.val Q = ∅ ∧
        (t.1.val \ t.2.val).card = 1 ∧ (t.2.val \ t.1.val).card = 1 ∧
        (edgesWithin (symmDiff I.val F.val) Q ∩ (t.2.val \ t.1.val)).Nonempty) ∧
      (monomerDimerCanonicalEncoding G I F t).val =
        symmDiff (symmDiff I.val F.val) (t.1.val ∪ t.2.val)) ∨
    (∃ Q ∈ symmDiffCompsOf (symmDiff I.val F.val),
      symmDiffCompEndpoints I.val F.val Q = ∅ ∧
      (t.1.val \ t.2.val).card = 1 ∧ (t.2.val \ t.1.val).card = 1 ∧
      (edgesWithin (symmDiff I.val F.val) Q ∩ (t.2.val \ t.1.val)).Nonempty ∧
      ∃ v₀ v₁ rest, symmDiffCompVertices I.val F.val Q = v₀ :: v₁ :: rest ∧
        (monomerDimerCanonicalEncoding G I F t).val =
          (symmDiff (symmDiff I.val F.val) (t.1.val ∪ t.2.val)).erase s(v₀, v₁)) := by
  have hval := (monomerDimerCanonicalEncoding_val ht).2
  obtain ⟨_, Q, _, _, hQc, _, _, _, hspec⟩ := canonicalPath_step_spec ht
  rcases hspec.kind with ⟨e, _, _, hB, _⟩ | ⟨e, _, _, _, hB, _⟩ |
    ⟨ps, hne, r, hr, _, _, heQ, _, henot, he'A, _, hB, hkind0⟩
  · have h0 : t.2.val \ t.1.val = ∅ :=
      hB ▸ Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset e t.1.val)
    exact Or.inl ⟨fun ⟨_, _, _, _, h21, _⟩ => by simp [h0] at h21,
      monomerDimerCanonicalEncoding_val_of_sdiff_empty ht (Or.inr h0)⟩
  · have h0 : t.1.val \ t.2.val = ∅ :=
      hB ▸ Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_insert e t.1.val)
    exact Or.inl ⟨fun ⟨_, _, _, h12, _, _⟩ => by simp [h0] at h12,
      monomerDimerCanonicalEncoding_val_of_sdiff_empty ht (Or.inl h0)⟩
  · have ⟨h12, h21⟩ := shift_sdiffs henot he'A hB
    rcases hkind0 with ⟨hEne, _, _, _⟩ | ⟨hE0, _, _, ⟨v₀, v₁, rest, hcv, _⟩, _, _, _⟩
    · refine Or.inl ⟨fun ⟨K, hKc, hKE, _, _, hne'⟩ =>
        absurd (eq_comp_of_mem_edgesWithin_sdiff hKc hQc heQ h21 hne' ▸ hKE) hEne.ne_empty, ?_⟩
      rw [hval, canonicalEncodingSet, cycleEraseEdges_of_shift_open hQc hEne heQ h21,
        Finset.sdiff_empty]
    · refine Or.inr ⟨Q, hQc, hE0, by rw [h12, Finset.card_singleton],
        by rw [h21, Finset.card_singleton], ⟨s(ps[r], ps[r + 1]), Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_symmDiff.mpr
            (Or.inr (Finset.mem_sdiff.mp (Finset.mem_filter.mp heQ).1)),
            (Finset.mem_filter.mp heQ).2⟩, h21 ▸ Finset.mem_singleton_self _⟩⟩,
        v₀, v₁, rest, hcv, ?_⟩
      rw [hval, canonicalEncodingSet, cycleEraseEdges_of_shift_cycle hQc hE0 heQ h12 h21 hcv,
        Finset.sdiff_singleton_eq_erase]

omit [Fintype V] [LinearOrder V] in
private theorem drop_eq_of_pair {U : Finset (Sym2 V)} {ps₁ ps₂ : List V}
    (hnd₁ : ps₁.Nodup) (hnd₂ : ps₂.Nodup)
    (hsub₁ : listEdges ps₁ ⊆ U) (hsub₂ : listEdges ps₂ ⊆ U)
    (hcl₁ : ∀ u ∈ ps₁, ∀ w, s(u, w) ∈ U → s(u, w) ∈ listEdges ps₁)
    (hcl₂ : ∀ u ∈ ps₂, ∀ w, s(u, w) ∈ U → s(u, w) ∈ listEdges ps₂)
    {r₁ r₂ : ℕ} (hr₁ : r₁ + 1 < ps₁.length) (hr₂ : r₂ + 1 < ps₂.length)
    (heq0 : ps₁[r₁] = ps₂[r₂]) (heq1 : ps₁[r₁ + 1] = ps₂[r₂ + 1]) :
    ps₁.drop r₁ = ps₂.drop r₂ := by
  have hstep : ∀ k, (r₁ + k < ps₁.length ↔ r₂ + k < ps₂.length) ∧
      ∀ (h1 : r₁ + k < ps₁.length) (h2 : r₂ + k < ps₂.length), ps₁[r₁ + k]'h1 = ps₂[r₂ + k]'h2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 => exact ⟨by omega, fun _ _ => heq0⟩
      | 1 => exact ⟨by omega, fun _ _ => heq1⟩
      | m + 2 =>
        have hiff1 := (ih (m + 1) (by omega)).1
        have heq_m := (ih m (by omega)).2
        have heq_m1 := (ih (m + 1) (by omega)).2
        have hdir : ∀ {l₁ l₂ : List V} {a₁ a₂ : ℕ}, l₁.Nodup → l₂.Nodup →
            listEdges l₁ ⊆ U → (∀ u ∈ l₂, ∀ w, s(u, w) ∈ U → s(u, w) ∈ listEdges l₂) →
            (ha₁ : a₁ + (m + 2) < l₁.length) → (ha₂ : a₂ + (m + 1) < l₂.length) →
            l₁[a₁ + m]'(by omega) = l₂[a₂ + m]'(by omega) →
            l₁[a₁ + (m + 1)]'(by omega) = l₂[a₂ + (m + 1)]'ha₂ →
            ∃ hb : a₂ + (m + 2) < l₂.length, l₁[a₁ + (m + 2)]'ha₁ = l₂[a₂ + (m + 2)]'hb := by
          intro l₁ l₂ a₁ a₂ hn₁ hn₂ hs₁ hc₂ ha₁ ha₂ hm0 hm1
          have hidx1 : l₁[a₁ + (m + 2)]'ha₁ = l₁[a₁ + (m + 1) + 1]'(by omega) := by congr 1
          have hedge : s(l₂[a₂ + (m + 1)]'ha₂, l₁[a₁ + (m + 2)]'ha₁) ∈ listEdges l₂ :=
            hc₂ _ (List.getElem_mem ha₂) _ (hs₁ (mem_listEdges_iff.mpr
              ⟨a₁ + (m + 1), by omega, by rw [hm1, hidx1]⟩))
          rcases listEdges_incident_eq hn₂ ha₂ hedge with ⟨hb, hnext⟩ | ⟨_, hprev⟩
          · have hidx2 : l₂[a₂ + (m + 1) + 1]'hb = l₂[a₂ + (m + 2)]'(by omega) := by congr 1
            exact ⟨by omega, hnext.trans hidx2⟩
          · exfalso
            have hidx : l₂[a₂ + (m + 1) - 1]'(by omega) = l₂[a₂ + m]'(by omega) := by congr 1
            rw [hidx, ← hm0] at hprev
            have hinj := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hn₁)
              (a₁ := ⟨a₁ + (m + 2), ha₁⟩) (a₂ := ⟨a₁ + m, by omega⟩) hprev)
            dsimp only at hinj
            omega
        refine ⟨⟨fun h1 => (hdir hnd₁ hnd₂ hsub₁ hcl₂ h1 (hiff1.mp (by omega))
            (heq_m (by omega) (by omega)) (heq_m1 (by omega) (hiff1.mp (by omega)))).1,
          fun h2 => (hdir hnd₂ hnd₁ hsub₂ hcl₁ h2 (hiff1.mpr (by omega))
            (heq_m (by omega) (by omega)).symm (heq_m1 (hiff1.mpr (by omega)) (by omega)).symm).1⟩,
          fun h1 h2 => (hdir hnd₁ hnd₂ hsub₁ hcl₂ h1 (by omega)
            (heq_m (by omega) (by omega)) (heq_m1 (by omega) (by omega))).2⟩
  refine List.ext_getElem ?_ fun k hk1 hk2 => ?_
  · simp only [List.length_drop]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (hstep (ps₁.length - r₁)).1.mpr (by omega)
      omega
    · have := (hstep (ps₂.length - r₂)).1.mp (by omega)
      omega
  · simp only [List.getElem_drop]
    exact (hstep k).2 (Nat.add_lt_of_lt_sub' (List.length_drop ▸ hk1))
      (Nat.add_lt_of_lt_sub' (List.length_drop ▸ hk2))

omit [Fintype V] [LinearOrder V] in
private theorem path_eq_of_local_edges {U : Finset (Sym2 V)} {ps₁ ps₂ : List V}
    (hnd₁ : ps₁.Nodup) (hnd₂ : ps₂.Nodup)
    (hsub₁ : listEdges ps₁ ⊆ U) (hsub₂ : listEdges ps₂ ⊆ U)
    (hcl₁ : ∀ u ∈ ps₁, ∀ w, s(u, w) ∈ U → s(u, w) ∈ listEdges ps₁)
    (hcl₂ : ∀ u ∈ ps₂, ∀ w, s(u, w) ∈ U → s(u, w) ∈ listEdges ps₂)
    {r₁ r₂ : ℕ} (hr₁ : r₁ + 1 < ps₁.length) (hr₂ : r₂ + 1 < ps₂.length)
    (h0 : ps₁[r₁] = ps₂[r₂]) (h1 : ps₁[r₁ + 1] = ps₂[r₂ + 1]) : ps₁ = ps₂ := by
  have hdrop := drop_eq_of_pair hnd₁ hnd₂ hsub₁ hsub₂ hcl₁ hcl₂ hr₁ hr₂ h0 h1
  have hrev₁ : ∀ u ∈ ps₁.reverse, ∀ w, s(u, w) ∈ U → s(u, w) ∈ listEdges ps₁.reverse :=
    fun u hu w hw => listEdges_reverse ps₁ ▸ hcl₁ u (List.mem_reverse.mp hu) w hw
  have hrev₂ : ∀ u ∈ ps₂.reverse, ∀ w, s(u, w) ∈ U → s(u, w) ∈ listEdges ps₂.reverse :=
    fun u hu w hw => listEdges_reverse ps₂ ▸ hcl₂ u (List.mem_reverse.mp hu) w hw
  set s₁ := ps₁.length - (r₁ + 2)
  set s₂ := ps₂.length - (r₂ + 2)
  have hdrop_rev : ps₁.reverse.drop s₁ = ps₂.reverse.drop s₂ := by
    refine drop_eq_of_pair (List.nodup_reverse.mpr hnd₁) (List.nodup_reverse.mpr hnd₂)
      (listEdges_reverse ps₁ ▸ hsub₁) (listEdges_reverse ps₂ ▸ hsub₂) hrev₁ hrev₂
      (List.length_reverse.symm ▸ by omega) (List.length_reverse.symm ▸ by omega) ?_ ?_
    · simpa only [List.getElem_reverse, show ps₁.length - 1 - s₁ = r₁ + 1 by omega,
        show ps₂.length - 1 - s₂ = r₂ + 1 by omega] using h1
    · simpa only [List.getElem_reverse, show ps₁.length - 1 - (s₁ + 1) = r₁ by omega,
        show ps₂.length - 1 - (s₂ + 1) = r₂ by omega] using h0
  have hr (l : List V) (r : ℕ) (hr : r + 1 < l.length) :
      (l.reverse.drop (l.length - (r + 2))).reverse = l.take (r + 2) := by
    have hlen : (l.reverse.drop (l.length - (r + 2))).reverse.length = (l.take (r + 2)).length := by
      simp only [List.length_reverse, List.length_drop, List.length_take]
      omega
    refine List.ext_getElem hlen fun i hi1 hi2 => ?_
    simp only [List.getElem_reverse, List.getElem_drop, List.getElem_take, List.length_drop,
      List.length_reverse]
    simp only [List.length_take] at hi2
    congr 1
    omega
  have htake : ps₁.take (r₁ + 2) = ps₂.take (r₂ + 2) := by
    have hrev_eq := congrArg List.reverse hdrop_rev
    rwa [hr ps₁ r₁ hr₁, hr ps₂ r₂ hr₂] at hrev_eq
  have hdrop2 : ps₁.drop (r₁ + 2) = ps₂.drop (r₂ + 2) := by
    simpa [List.drop_drop] using congrArg (List.drop 2) hdrop
  rw [← List.take_append_drop (r₁ + 2) ps₁, ← List.take_append_drop (r₂ + 2) ps₂, htake, hdrop2]

private theorem type0_step_encoding_data {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : GraphMatching G} {t : GraphMatching G × GraphMatching G} {Q : Finset V}
    {M₀ : Finset (Sym2 V)} (hQc : Q ∈ symmDiffCompsOf (symmDiff I.val F.val))
    (hs : CanonicalPathStepSpec G I.val F.val Q M₀ t.1.val t.2.val)
    (hne1 : t.1.val \ t.2.val ≠ ∅) (hne2 : t.2.val \ t.1.val ≠ ∅) :
    let U := symmDiff (t.1.val ∪ t.2.val) (canonicalEncodingSet I.val F.val t.1.val t.2.val)
    ∃ (ps : List V) (hne : ps ≠ []) (r : ℕ) (hr : r + 2 < ps.length),
      ps.Nodup ∧ listEdges ps ⊆ U ∧ (∀ u ∈ ps, ∀ w, s(u, w) ∈ U → s(u, w) ∈ listEdges ps) ∧
      t.2.val \ t.1.val = {s(ps[r], ps[r + 1])} ∧
      t.1.val \ t.2.val = {s(ps[r + 1], ps[r + 2])} ∧
      ((ps.head hne < ps.getLast hne ∧ U = symmDiff I.val F.val) ∨
       (ps.getLast hne < ps.head hne ∧
        U = (symmDiff I.val F.val).erase s(ps.getLast hne, ps.head hne) ∧
        s(ps.getLast hne, ps.head hne) ∈ symmDiff I.val F.val)) := by
  rcases hs.kind with ⟨_, _, _, hB, _⟩ | ⟨_, _, _, _, hB, _⟩ |
    ⟨ps, hne, r, hr, hnd, hfin, heQ, _, henot, he'A, _, hB, hkind⟩
  · exact absurd (hB ▸ Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset _ _)) hne2
  · exact absurd (hB ▸ Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_insert _ _)) hne1
  · have ⟨h12, h21⟩ := shift_sdiffs henot he'A hB
    have hmemQ : ∀ u ∈ Q, ∀ w, s(u, w) ∈ symmDiff I.val F.val →
        s(u, w) ∈ edgesWithin (symmDiff I.val F.val) Q := fun u hu w hw =>
      Finset.mem_filter.mpr ⟨hw, fun x hx => (Sym2.mem_iff.mp hx).elim
        (fun h => h ▸ hu) (fun h => h ▸ symmDiffCompsOf_closed hQc hu hw)⟩
    rcases hkind with ⟨hEne, hle, hlt, _⟩ |
      ⟨hE0, he₀Q, he₀not, ⟨v₀, v₁, rest, hcv, he₀eq⟩, hle, hlt, _⟩
    · have hce := cycleEraseEdges_of_shift_open hQc hEne heQ h21
      have hU : symmDiff (t.1.val ∪ t.2.val) (canonicalEncodingSet I.val F.val t.1.val t.2.val) =
          symmDiff I.val F.val := by
        rw [canonicalEncodingSet, hce, Finset.sdiff_empty, symmDiff_comm (symmDiff I.val F.val),
          symmDiff_symmDiff_cancel_left]
      refine ⟨ps, hne, r, hr, hnd, hU ▸ hle ▸ Finset.filter_subset _ _,
        fun u hu w hw => hle ▸ hmemQ u (hfin ▸ List.mem_toFinset.mpr hu) w (hU ▸ hw),
        h21, h12, Or.inl ⟨hlt, hU⟩⟩
    · have hce := cycleEraseEdges_of_shift_cycle hQc hE0 heQ h12 h21 hcv
      have hU : symmDiff (t.1.val ∪ t.2.val) (canonicalEncodingSet I.val F.val t.1.val t.2.val) =
          (symmDiff I.val F.val).erase s(ps.getLast hne, ps.head hne) := by
        ext f
        simp only [canonicalEncodingSet, hce, ← he₀eq, Finset.mem_symmDiff, Finset.mem_sdiff,
          Finset.mem_singleton, Finset.mem_erase]
        by_cases hf : f = s(ps.getLast hne, ps.head hne)
        · simp [hf, he₀not]
        · simp [hf]
          grind
      refine ⟨ps, hne, r, hr, hnd,
        hU ▸ hle ▸ Finset.erase_subset_erase _ (Finset.filter_subset _ _),
        fun u hu w hw => hle ▸ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hU ▸ hw)).1,
          hmemQ u (hfin ▸ List.mem_toFinset.mpr hu) w (Finset.mem_erase.mp (hU ▸ hw)).2⟩,
        h21, h12, Or.inr ⟨hlt, hU, Finset.mem_symmDiff.mpr
          (Or.inl (Finset.mem_sdiff.mp (Finset.mem_filter.mp he₀Q).1))⟩⟩

/-- Equal complementary matching encodings on a shared canonical-path transition force equal
symmetric differences `I₁ ∆ F₁ = I₂ ∆ F₂`. -/
theorem symmDiff_eq_of_same_monomerDimerEncoding {G : SimpleGraph V} [DecidableRel G.Adj]
    {I₁ F₁ I₂ F₂ : GraphMatching G} {t : GraphMatching G × GraphMatching G}
    (ht₁ : t ∈ monomerDimerCanonicalPath G I₁ F₁) (ht₂ : t ∈ monomerDimerCanonicalPath G I₂ F₂)
    (heq : monomerDimerCanonicalEncoding G I₁ F₁ t = monomerDimerCanonicalEncoding G I₂ F₂ t) :
    symmDiff I₁.val F₁.val = symmDiff I₂.val F₂.val := by
  set U := symmDiff (t.1.val ∪ t.2.val) (monomerDimerCanonicalEncoding G I₁ F₁ t).val
  have hU₁ : U = _ :=
    congrArg (symmDiff (t.1.val ∪ t.2.val)) (monomerDimerCanonicalEncoding_val ht₁).2
  have hU₂ : U = _ := congrArg (symmDiff (t.1.val ∪ t.2.val))
    ((congrArg Subtype.val heq).trans (monomerDimerCanonicalEncoding_val ht₂).2)
  by_cases h0 : t.1.val \ t.2.val = ∅ ∨ t.2.val \ t.1.val = ∅
  · rw [canonicalEncodingSet, cycleEraseEdges_eq_empty_of_sdiff_empty h0, Finset.sdiff_empty,
      symmDiff_comm (symmDiff I₁.val F₁.val), symmDiff_symmDiff_cancel_left] at hU₁
    rw [canonicalEncodingSet, cycleEraseEdges_eq_empty_of_sdiff_empty h0, Finset.sdiff_empty,
      symmDiff_comm (symmDiff I₂.val F₂.val), symmDiff_symmDiff_cancel_left] at hU₂
    exact hU₁.symm.trans hU₂
  · obtain ⟨hne1, hne2⟩ := not_or.mp h0
    obtain ⟨_, Q₁, _, _, hQ₁, _, _, _, hs₁⟩ := canonicalPath_step_spec ht₁
    obtain ⟨_, Q₂, _, _, hQ₂, _, _, _, hs₂⟩ := canonicalPath_step_spec ht₂
    obtain ⟨ps₁, hne₁, r₁, hr₁, hnd₁, hsub₁, hcl₁, he21₁, he12₁, hdis₁⟩ :=
      type0_step_encoding_data hQ₁ hs₁ hne1 hne2
    obtain ⟨ps₂, hne₂, r₂, hr₂, hnd₂, hsub₂, hcl₂, he21₂, he12₂, hdis₂⟩ :=
      type0_step_encoding_data hQ₂ hs₂ hne1 hne2
    have hmid : ps₁[r₁] = ps₂[r₂] ∧ ps₁[r₁ + 1] = ps₂[r₂ + 1] := by
      rcases Sym2.eq_iff.mp (Finset.singleton_injective (he21₁.symm.trans he21₂)) with
        ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨ha, hb⟩
      · exfalso
        have hinj₂ := List.nodup_iff_injective_getElem.mp hnd₂
        have hmem : ps₂[r₂] ∈ s(ps₂[r₂ + 1], ps₂[r₂ + 2]) :=
          hb ▸ Finset.singleton_injective (he12₁.symm.trans he12₂) ▸ Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.mp hmem with h | h
        · have hinj := congrArg Fin.val
            (hinj₂ (a₁ := ⟨r₂, by omega⟩) (a₂ := ⟨r₂ + 1, by omega⟩) h)
          dsimp only at hinj
          omega
        · have hinj := congrArg Fin.val (hinj₂ (a₁ := ⟨r₂, by omega⟩) (a₂ := ⟨r₂ + 2, hr₂⟩) h)
          dsimp only at hinj
          omega
    rw [← hU₁] at hsub₁ hcl₁
    rw [← hU₂] at hsub₂ hcl₂
    have hps_eq : ps₁ = ps₂ :=
      path_eq_of_local_edges hnd₁ hnd₂ hsub₁ hsub₂ hcl₁ hcl₂ (by omega) (by omega) hmid.1 hmid.2
    subst hps_eq
    rcases hdis₁ with ⟨hlt₁, hUe₁⟩ | ⟨hlt₁, hUe₁, hm₁⟩ <;>
      rcases hdis₂ with ⟨hlt₂, hUe₂⟩ | ⟨hlt₂, hUe₂, hm₂⟩
    · rw [← hUe₁, ← hU₁, hU₂, hUe₂]
    · exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
    · exact absurd (lt_trans hlt₂ hlt₁) (lt_irrefl _)
    · rw [← Finset.insert_erase hm₁, ← Finset.insert_erase hm₂, ← hUe₁, ← hU₁, hU₂, hUe₂]

omit [LinearOrder V] in
private theorem matchings_agree_on_comp_of_one_edge {G : SimpleGraph V} [DecidableRel G.Adj]
    {I₁ F₁ I₂ F₂ : Finset (Sym2 V)} (hI₁ : IsEdgeMatching G I₁) (hF₁ : IsEdgeMatching G F₁)
    (hI₂ : IsEdgeMatching G I₂) (hF₂ : IsEdgeMatching G F₂)
    (hD : symmDiff I₁ F₁ = symmDiff I₂ F₂) {Q : Finset V}
    (hQ : Q ∈ symmDiffCompsOf (symmDiff I₁ F₁))
    {f₀ : Sym2 V} (hf₀ : f₀ ∈ edgesWithin (symmDiff I₁ F₁) Q) (hagree : f₀ ∈ I₁ ↔ f₀ ∈ I₂) :
    ∀ f ∈ edgesWithin (symmDiff I₁ F₁) Q, f ∈ I₁ ↔ f ∈ I₂ := by
  have hstep : ∀ {u v w : V}, s(u, v) ∈ symmDiff I₁ F₁ → s(v, w) ∈ symmDiff I₁ F₁ →
      u ≠ w → (s(u, v) ∈ I₁ ↔ s(u, v) ∈ I₂) → (s(v, w) ∈ I₁ ↔ s(v, w) ∈ I₂) := by
    intro u v w huv hvw huw hEq
    have hne : s(u, v) ≠ s(v, w) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact G.loopless.irrefl u (SimpleGraph.mem_edgeFinset.mp
          ((Finset.mem_symmDiff.mp huv).elim (fun a => hI₁.1 a.1) (fun a => hF₁.1 a.1)))
      · exact huw rfl
    have hopp : ∀ (I F : Finset (Sym2 V)), IsEdgeMatching G I → IsEdgeMatching G F →
        s(u, v) ∈ symmDiff I F → s(v, w) ∈ symmDiff I F → (s(v, w) ∈ I ↔ s(u, v) ∉ I) := by
      intro I F hI hF h1 h2
      refine ⟨fun hwI huI => hI.2 _ huI _ hwI hne v ⟨Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩,
        fun huNot => ?_⟩
      by_contra hwNot
      have huF : s(u, v) ∈ F :=
        (Finset.mem_symmDiff.mp h1).elim (fun a => (huNot a.1).elim) (fun a => a.1)
      have hwF : s(v, w) ∈ F :=
        (Finset.mem_symmDiff.mp h2).elim (fun a => (hwNot a.1).elim) (fun a => a.1)
      exact hF.2 _ huF _ hwF hne v ⟨Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
    rw [hopp I₁ F₁ hI₁ hF₁ huv hvw, hopp I₂ F₂ hI₂ hF₂ (hD ▸ huv) (hD ▸ hvw), hEq]
  have hP : ∀ (u : V), (∃ w, s(u, w) ∈ symmDiff I₁ F₁ ∧ (s(u, w) ∈ I₁ ↔ s(u, w) ∈ I₂)) →
      ∀ w, s(u, w) ∈ symmDiff I₁ F₁ → (s(u, w) ∈ I₁ ↔ s(u, w) ∈ I₂) := by
    intro u ⟨w₀, hw₀, hEq₀⟩ w hw
    by_cases he : w₀ = w
    · exact he ▸ hEq₀
    · exact hstep (by simpa [Sym2.eq_swap] using hw₀) hw he (by simpa [Sym2.eq_swap] using hEq₀)
  obtain ⟨u₀, v₀, rfl⟩ : ∃ u₀ v₀, f₀ = s(u₀, v₀) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) f₀
  have hu₀Q : u₀ ∈ Q := (Finset.mem_filter.mp hf₀).2 u₀ (Sym2.mem_mk_left _ _)
  have hreach_prop : ∀ x ∈ Q, ∀ w, s(x, w) ∈ symmDiff I₁ F₁ → (s(x, w) ∈ I₁ ↔ s(x, w) ∈ I₂) := by
    intro x hxQ
    obtain ⟨p⟩ := symmDiffCompsOf_connected hQ hu₀Q hxQ
    have hwalk : ∀ {a b : (Q : Set V)}, ((symmDiffGraph I₁ F₁).induce (Q : Set V)).Walk a b →
        (∀ w, s(a.val, w) ∈ symmDiff I₁ F₁ → (s(a.val, w) ∈ I₁ ↔ s(a.val, w) ∈ I₂)) →
        (∀ w, s(b.val, w) ∈ symmDiff I₁ F₁ → (s(b.val, w) ∈ I₁ ↔ s(b.val, w) ∈ I₂)) := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons u v _ hadj _ ih =>
        intro ha
        have hab : s(u.val, v.val) ∈ symmDiff I₁ F₁ := by
          simpa [symmDiffGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_symmDiff,
            Finset.mem_symmDiff] using hadj.1
        exact ih (hP v.val ⟨u.val, by simpa [Sym2.eq_swap] using hab,
          by simpa [Sym2.eq_swap] using ha v.val hab⟩)
    exact hwalk p (hP u₀ ⟨v₀, (Finset.mem_filter.mp hf₀).1, hagree⟩)
  intro f hf
  induction f using Sym2.ind with | _ x y =>
  exact hreach_prop x ((Finset.mem_filter.mp hf).2 x (Sym2.mem_mk_left _ _)) y
    (Finset.mem_filter.mp hf).1

private theorem list_append_cons_eq_left {α : Type*} :
    ∀ {a b c d : List α} {x : α}, (a ++ x :: c).Nodup → a ++ x :: c = b ++ x :: d → a = b
  | [], [], _, _, _, _, _ => rfl
  | [], y :: r, c, d, x, hnd, heq => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
    obtain ⟨rfl, htail⟩ := heq
    have hmem : x ∈ r ++ x :: d := by simp
    rw [← htail] at hmem
    exact ((List.nodup_cons.mp hnd).1 hmem).elim
  | y :: r, [], c, d, x, hnd, heq => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    obtain ⟨rfl, _⟩ := heq
    exact ((List.nodup_cons.mp hnd).1 (by simp)).elim
  | y :: r, z :: s, c, d, x, hnd, heq => by
    simp only [List.cons_append, List.cons.injEq] at heq
    obtain ⟨rfl, htail⟩ := heq
    exact congrArg (List.cons y) (list_append_cons_eq_left (List.nodup_cons.mp hnd).2 htail)

private theorem canonicalPath_step_sdiff_mem_I {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : GraphMatching G} {Q : Finset V} {M₀ A B : Finset (Sym2 V)}
    (hs : CanonicalPathStepSpec G I.val F.val Q M₀ A B) :
    (∃ f₀ ∈ edgesWithin (symmDiff I.val F.val) Q, f₀ ∈ A \ B ∨ f₀ ∈ B \ A) ∧
    ∀ f, (f ∈ A \ B → f ∈ I.val) ∧ (f ∈ B \ A → f ∉ I.val) := by
  rcases hs.kind with ⟨e, heQ, heA, hB, _⟩ | ⟨e, heQ, henot, _, hB, _⟩ |
    ⟨ps, _, r, _, _, _, heQ, he'Q, henot, he'A, _, hB, _⟩
  · refine ⟨⟨e, Finset.mem_filter.mpr ⟨Finset.mem_symmDiff.mpr (Or.inl
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp heQ).1)), (Finset.mem_filter.mp heQ).2⟩,
      Or.inl (Finset.mem_sdiff.mpr ⟨heA, by simp [hB]⟩)⟩, fun f => ⟨fun h => ?_, fun h => by
        simp only [hB, Finset.mem_sdiff, Finset.mem_erase] at h
        exact absurd h.1.2 h.2⟩⟩
    have hf : f = e := by
      simp only [hB, Finset.mem_sdiff, Finset.mem_erase] at h
      grind
    exact hf ▸ (Finset.mem_sdiff.mp (Finset.mem_filter.mp heQ).1).1
  · refine ⟨⟨e, Finset.mem_filter.mpr ⟨Finset.mem_symmDiff.mpr (Or.inr
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp heQ).1)), (Finset.mem_filter.mp heQ).2⟩,
      Or.inr (Finset.mem_sdiff.mpr ⟨by simp [hB], henot⟩)⟩, fun f => ⟨fun h => by
        simp only [hB, Finset.mem_sdiff, Finset.mem_insert] at h
        exact absurd (Or.inr h.1) h.2, fun h => ?_⟩⟩
    have hf : f = e := by
      simp only [hB, Finset.mem_sdiff, Finset.mem_insert] at h
      grind
    exact hf ▸ (Finset.mem_sdiff.mp (Finset.mem_filter.mp heQ).1).2
  · have ⟨h12, h21⟩ := shift_sdiffs henot he'A hB
    refine ⟨⟨s(ps[r], ps[r + 1]), Finset.mem_filter.mpr ⟨Finset.mem_symmDiff.mpr (Or.inr
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp heQ).1)), (Finset.mem_filter.mp heQ).2⟩,
      Or.inr (h21 ▸ Finset.mem_singleton_self _)⟩, fun f => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact (Finset.mem_singleton.mp (h12 ▸ h)) ▸
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp he'Q).1).1
    · exact (Finset.mem_singleton.mp (h21 ▸ h)) ▸
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp heQ).1).2

/-- **Injectivity of the complementary matching encoding** ([JerrumSinclair1989], Section 4,
pp. 1165-1166): for any fixed transition `t`, `(I, F) ↦ monomerDimerCanonicalEncoding G I F t` is
injective on pairs `(I, F)` whose canonical path traverses `t`. -/
theorem injOn_monomerDimerCanonicalEncoding (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : GraphMatching G × GraphMatching G) :
    Set.InjOn
      (fun p : GraphMatching G × GraphMatching G => monomerDimerCanonicalEncoding G p.1 p.2 t)
      {p | t ∈ monomerDimerCanonicalPath G p.1 p.2} := by
  rintro ⟨I₁, F₁⟩ ht₁ ⟨I₂, F₂⟩ ht₂ heq
  have hD : symmDiff I₁.val F₁.val = symmDiff I₂.val F₂.val :=
    symmDiff_eq_of_same_monomerDimerEncoding ht₁ ht₂ heq
  obtain ⟨pref₁, Q₁, suff₁, hsp₁, hQc₁, _, _, _, hs₁⟩ := canonicalPath_step_spec ht₁
  obtain ⟨pref₂, Q₂, suff₂, hsp₂, hQc₂, _, _, _, hs₂⟩ := canonicalPath_step_spec ht₂
  obtain ⟨⟨f₀, hf₀Q₁, hf₀t⟩, hside₁⟩ := canonicalPath_step_sdiff_mem_I hs₁
  have hside₂ := (canonicalPath_step_sdiff_mem_I hs₂).2
  have hQeq : Q₁ = Q₂ := by
    by_contra hne
    have hf₀_notQ₂ : f₀ ∉ edgesWithin (symmDiff I₂.val F₂.val) Q₂ := fun h => by
      obtain ⟨u, v, rfl⟩ : ∃ u v, f₀ = s(u, v) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) f₀
      exact Finset.disjoint_left.mp (symmDiffCompsOf_pairwiseDisjoint hQc₁ (hD ▸ hQc₂) hne)
        ((Finset.mem_filter.mp hf₀Q₁).2 u (Sym2.mem_mk_left _ _))
        ((Finset.mem_filter.mp h).2 u (Sym2.mem_mk_left _ _))
    have ⟨h1, h2⟩ := hs₂.outside f₀ hf₀_notQ₂
    rcases hf₀t with hsd | hsd
    · exact (Finset.mem_sdiff.mp hsd).2 (h2.mpr (h1.mp (Finset.mem_sdiff.mp hsd).1))
    · exact (Finset.mem_sdiff.mp hsd).2 (h1.mpr (h2.mp (Finset.mem_sdiff.mp hsd).1))
  subst Q₂
  have hpref_eq : pref₁ = pref₂ := list_append_cons_eq_left
    (hsp₁ ▸ (orderedNontrivSymmDiffComps_spec (symmDiff I₁.val F₁.val)).1)
    (by rw [← hsp₁, ← hsp₂, hD])
  subst pref₂
  have hIeq : I₁.val = I₂.val := by
    ext e
    by_cases heQ₁ : e ∈ edgesWithin (symmDiff I₁.val F₁.val) Q₁
    · have hagree : f₀ ∈ I₁.val ↔ f₀ ∈ I₂.val := hf₀t.elim
        (fun hsd => iff_of_true ((hside₁ f₀).1 hsd) ((hside₂ f₀).1 hsd))
        (fun hsd => iff_of_false ((hside₁ f₀).2 hsd) ((hside₂ f₀).2 hsd))
      exact matchings_agree_on_comp_of_one_edge I₁.property F₁.property I₂.property F₂.property
        hD hQc₁ hf₀Q₁ hagree e heQ₁
    · have h1 := (hs₁.outside e heQ₁).1
      have h2 := (hs₂.outside e (hD ▸ heQ₁)).1
      rw [h1] at h2
      simp only [Finset.mem_symmDiff, ← hD] at h2
      grind
  have hFeq : F₁.val = F₂.val := by
    rw [← symmDiff_symmDiff_cancel_left I₁.val F₁.val, hD, hIeq, symmDiff_symmDiff_cancel_left]
  exact Prod.ext (Subtype.ext hIeq) (Subtype.ext hFeq)

omit [Fintype V] [LinearOrder V] in
/-- Multiplicative weight conservation under symmetric-difference complementation whenever
`I ∩ F ⊆ A ⊆ I ∪ F`. -/
theorem matchingWeight_mul_symmDiff_eq (c : Sym2 V → ℝ) {I F A : Finset (Sym2 V)}
    (hsub : A ⊆ I ∪ F) (hinter : I ∩ F ⊆ A) :
    matchingWeight c I * matchingWeight c F =
      matchingWeight c A * matchingWeight c (symmDiff (symmDiff I F) A) := by
  set B := symmDiff (symmDiff I F) A
  have hU : A ∪ B = I ∪ F := by
    ext e
    have h1 := @hsub e
    have h2 := @hinter e
    simp only [B, Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter] at h1 h2 ⊢
    grind
  have hI' : A ∩ B = I ∩ F := by
    ext e
    have h1 := @hsub e
    have h2 := @hinter e
    simp only [B, Finset.mem_inter, Finset.mem_union, Finset.mem_symmDiff] at h1 h2 ⊢
    grind
  calc matchingWeight c I * matchingWeight c F
      = (∏ e ∈ I ∪ F, c e) * ∏ e ∈ I ∩ F, c e := by
        rw [matchingWeight_eq_prod, matchingWeight_eq_prod, Finset.prod_union_inter]
    _ = (∏ e ∈ A ∪ B, c e) * ∏ e ∈ A ∩ B, c e := by rw [hU, hI']
    _ = matchingWeight c A * matchingWeight c B := by
        rw [matchingWeight_eq_prod, matchingWeight_eq_prod, Finset.prod_union_inter]

private theorem canonicalPath_step_union_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : GraphMatching G} {pref : List (Finset V)} {Q : Finset V} {A B : Finset (Sym2 V)}
    (hspec : CanonicalPathStepSpec G I.val F.val Q
      (symmDiff I.val (pref.toFinset.biUnion fun Q' => edgesWithin (symmDiff I.val F.val) Q'))
      A B) :
    A ∪ B ⊆ I.val ∪ F.val ∧ I.val ∩ F.val ⊆ A ∪ B := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · by_cases hfQ : f ∈ edgesWithin (symmDiff I.val F.val) Q
    · exact (Finset.mem_symmDiff.mp (Finset.mem_filter.mp hfQ).1).elim
        (fun h => Finset.mem_union_left _ h.1) (fun h => Finset.mem_union_right _ h.1)
    · have hfM₀ :=
        (Finset.mem_union.mp hf).elim (hspec.outside f hfQ).1.mp (hspec.outside f hfQ).2.mp
      rcases Finset.mem_symmDiff.mp hfM₀ with ⟨h, _⟩ | ⟨h, _⟩
      · exact Finset.mem_union_left _ h
      · obtain ⟨_, _, hQ'⟩ := Finset.mem_biUnion.mp h
        exact (Finset.mem_symmDiff.mp (Finset.mem_filter.mp hQ').1).elim
          (fun a => Finset.mem_union_left _ a.1) (fun a => Finset.mem_union_right _ a.1)
  · obtain ⟨hI', hF'⟩ := Finset.mem_inter.mp hf
    have hfnotD : f ∉ symmDiff I.val F.val := by simp [Finset.mem_symmDiff, hI', hF']
    exact Finset.mem_union_left _ ((hspec.outside f fun h =>
      hfnotD (Finset.mem_filter.mp h).1).1.mpr (Finset.mem_symmDiff.mpr (Or.inl ⟨hI', fun h => by
        obtain ⟨_, _, hQ'⟩ := Finset.mem_biUnion.mp h
        exact hfnotD (Finset.mem_filter.mp hQ').1⟩)))

private theorem gibbs_mul_le_of_ergodicFlow (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeFinset, 0 < c e) {I F : GraphMatching G}
    {t : GraphMatching G × GraphMatching G} (hE : G.edgeFinset.Nonempty)
    {wU d α : ℝ} (hwU : 0 < wU) (hd : 0 < d) (hα : d * α ≤ 2 * maxEdgeWeight G c ^ 2)
    (hQ : (monomerDimerGibbs G c hc t.1).toReal * (monomerDimerBaseChain G c t.1 t.2).toReal =
      wU / (monomerDimerPartitionFn G c * (G.edgeFinset.card : ℝ) * d))
    (hW : matchingWeight c I.val * matchingWeight c F.val =
      wU * (α * matchingWeight c (monomerDimerCanonicalEncoding G I F t).val)) :
    0 < (monomerDimerGibbs G c hc t.1).toReal * (monomerDimerBaseChain G c t.1 t.2).toReal ∧
    (monomerDimerGibbs G c hc I).toReal * (monomerDimerGibbs G c hc F).toReal ≤
      2 * (G.edgeFinset.card : ℝ) * maxEdgeWeight G c ^ 2 *
        ((monomerDimerGibbs G c hc t.1).toReal * (monomerDimerBaseChain G c t.1 t.2).toReal) *
        (monomerDimerGibbs G c hc (monomerDimerCanonicalEncoding G I F t)).toReal := by
  have hZ := monomerDimerPartitionFn_pos G fun e he => (hc e he).le
  have hEp : (0 : ℝ) < G.edgeFinset.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  have hWσ : 0 ≤ matchingWeight c (monomerDimerCanonicalEncoding G I F t).val :=
    (matchingWeight_pos fun f hf => hc f ((monomerDimerCanonicalEncoding G I F t).property.1 hf)).le
  refine ⟨?_, ?_⟩
  · rw [hQ]
    positivity
  · rw [hQ, monomerDimerGibbs_apply_toReal, monomerDimerGibbs_apply_toReal,
      monomerDimerGibbs_apply_toReal]
    have hratio : (matchingWeight c I.val / monomerDimerPartitionFn G c) *
        (matchingWeight c F.val / monomerDimerPartitionFn G c) =
        ((G.edgeFinset.card : ℝ) * (d * α)) *
          (wU / (monomerDimerPartitionFn G c * (G.edgeFinset.card : ℝ) * d)) *
          (matchingWeight c (monomerDimerCanonicalEncoding G I F t).val /
            monomerDimerPartitionFn G c) := by
      rw [div_mul_div_comm, hW]
      field_simp [hZ.ne', hEp.ne', hd.ne']
    rw [hratio]
    have hK : (G.edgeFinset.card : ℝ) * (d * α) ≤
        2 * (G.edgeFinset.card : ℝ) * maxEdgeWeight G c ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hα hEp.le]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by positivity)) (by positivity)

private theorem monomerDimerCanonicalPaths_weight_le_shift (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeFinset, 0 < c e) {I F : GraphMatching G}
    {t : GraphMatching G × GraphMatching G} {Q : Finset V}
    (hQc : Q ∈ symmDiffCompsOf (symmDiff I.val F.val))
    (hσ_val : (monomerDimerCanonicalEncoding G I F t).val =
      canonicalEncodingSet I.val F.val t.1.val t.2.val)
    (hWmul : matchingWeight c I.val * matchingWeight c F.val =
      matchingWeight c (t.1.val ∪ t.2.val) *
        matchingWeight c (symmDiff (symmDiff I.val F.val) (t.1.val ∪ t.2.val)))
    {ps : List V} {hne : ps ≠ []} {r : ℕ} {hr : r + 2 < ps.length}
    (heQ : s(ps[r], ps[r + 1]) ∈ edgesWithin (F.val \ I.val) Q)
    (henot : s(ps[r], ps[r + 1]) ∉ t.1.val) (he'A : s(ps[r + 1], ps[r + 2]) ∈ t.1.val)
    (hinc : incidentMatchingEdges t.1.val s(ps[r], ps[r + 1]) = {s(ps[r + 1], ps[r + 2])})
    (hB : t.2.val = insert s(ps[r], ps[r + 1]) (t.1.val.erase s(ps[r + 1], ps[r + 2])))
    (hkind0 : ShiftStepKind G I.val F.val Q t.1.val t.2.val ps hne) :
    0 < (monomerDimerGibbs G c hc t.1).toReal * (monomerDimerBaseChain G c t.1 t.2).toReal ∧
    (monomerDimerGibbs G c hc I).toReal * (monomerDimerGibbs G c hc F).toReal ≤
      2 * (G.edgeFinset.card : ℝ) * maxEdgeWeight G c ^ 2 *
        ((monomerDimerGibbs G c hc t.1).toReal * (monomerDimerBaseChain G c t.1 t.2).toReal) *
        (monomerDimerGibbs G c hc (monomerDimerCanonicalEncoding G I F t)).toReal := by
  set e := s(ps[r], ps[r + 1])
  set e' := s(ps[r + 1], ps[r + 2])
  have heG : e ∈ G.edgeFinset := F.property.1 (Finset.mem_sdiff.mp (Finset.mem_filter.mp heQ).1).1
  have he'G : e' ∈ G.edgeFinset := t.1.property.1 he'A
  have hQ := (Subtype.ext (hB.trans (shiftMatching_val t.1 heG hinc).symm) :
    t.2 = shiftMatching t.1 heG hinc) ▸
      ergodicFlow_monomerDimerBaseChain_shift G hc t.1 heG henot hinc
  have hce := hc e heG
  have hce' := hc e' he'G
  have hWU : matchingWeight c (t.1.val ∪ t.2.val) =
      matchingWeight c (t.1.val.erase e') * c e * c e' := by
    rw [hB, Finset.union_insert, Finset.union_eq_left.mpr (Finset.erase_subset _ _),
      matchingWeight_insert c henot, matchingWeight_eq_mul_erase c he'A]
    ring
  have hWpos : 0 < matchingWeight c (t.1.val.erase e') * c e * c e' :=
    mul_pos (mul_pos (matchingWeight_pos fun f hf =>
      hc f (t.1.property.1 (Finset.mem_of_mem_erase hf))) hce) hce'
  have ⟨h12, h21⟩ := shift_sdiffs henot he'A hB
  rcases hkind0 with ⟨hEne, _, _, _⟩ | ⟨hE0, he₀Q, he₀not, ⟨v₀, v₁, rest, hcv, he₀eq⟩, _, _, _⟩
  · refine gibbs_mul_le_of_ergodicFlow G hc ⟨e, heG⟩ hWpos (by linarith) (α := 1) (by
        nlinarith [one_le_maxEdgeWeight G c, le_maxEdgeWeight G c heG, le_maxEdgeWeight G c he'G])
      hQ ?_
    rw [one_mul, ← hWU]
    simpa [hσ_val, canonicalEncodingSet, cycleEraseEdges_of_shift_open hQc hEne heQ h21] using hWmul
  · set e₀ := s(ps.getLast hne, ps.head hne)
    have he₀G : e₀ ∈ G.edgeFinset :=
      I.property.1 (Finset.mem_sdiff.mp (Finset.mem_filter.mp he₀Q).1).1
    have he₀_in : e₀ ∈ symmDiff (symmDiff I.val F.val) (t.1.val ∪ t.2.val) :=
      Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.mem_symmDiff.mpr
        (Or.inl (Finset.mem_sdiff.mp (Finset.mem_filter.mp he₀Q).1)), he₀not⟩)
    refine gibbs_mul_le_of_ergodicFlow G hc ⟨e, heG⟩ hWpos (by linarith) (α := c e₀) (by
        nlinarith [le_maxEdgeWeight G c heG, le_maxEdgeWeight G c he'G, le_maxEdgeWeight G c he₀G,
          (hc e₀ he₀G).le]) hQ ?_
    rw [← hWU, hWmul, hσ_val, canonicalEncodingSet,
      cycleEraseEdges_of_shift_cycle hQc hE0 heQ h12 h21 hcv, ← he₀eq,
      Finset.sdiff_singleton_eq_erase, matchingWeight_eq_mul_erase c he₀_in]

/-- **JS89 Eq. (13) pointwise weight inequality** ([JerrumSinclair1989], Section 4, p. 1165):
every transition `t` along `monomerDimerCanonicalPath G I F` has strictly positive ergodic flow
`Q_0(t)` in the non-lazy base chain `monomerDimerBaseChain` (twice the lazy chain's ergodic flow)
and satisfies `π(I) π(F) ≤ 2 |E| C_max² Q_0(t) π(σ_t(I, F))`. -/
theorem monomerDimerCanonicalPaths_weight_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeFinset, 0 < c e) {I F : GraphMatching G}
    {t : GraphMatching G × GraphMatching G} (ht : t ∈ monomerDimerCanonicalPath G I F) :
    0 < (monomerDimerGibbs G c hc t.1).toReal * (monomerDimerBaseChain G c t.1 t.2).toReal ∧
    (monomerDimerGibbs G c hc I).toReal * (monomerDimerGibbs G c hc F).toReal ≤
      2 * (G.edgeFinset.card : ℝ) * maxEdgeWeight G c ^ 2 *
        ((monomerDimerGibbs G c hc t.1).toReal * (monomerDimerBaseChain G c t.1 t.2).toReal) *
        (monomerDimerGibbs G c hc (monomerDimerCanonicalEncoding G I F t)).toReal := by
  obtain ⟨_, Q, _, _, hQc, _, _, _, hspec⟩ := canonicalPath_step_spec ht
  have hσ_val := (monomerDimerCanonicalEncoding_val ht).2
  have ⟨hU_sub, hU_inter⟩ := canonicalPath_step_union_bounds hspec
  have hWmul := matchingWeight_mul_symmDiff_eq c hU_sub hU_inter
  rcases hspec.kind with ⟨e, _, heA, hB, _⟩ | ⟨e, heQ, _, hinc, hB, _⟩ |
    ⟨ps, hne, r, hr, _, _, heQ, _, henot, he'A, hinc, hB, hkind0⟩
  · have heG : e ∈ G.edgeFinset := t.1.property.1 heA
    have ht2 : t.2 = eraseMatching t.1 e := Subtype.ext (hB.trans (eraseMatching_val t.1 e).symm)
    have hU : t.1.val ∪ t.2.val = t.1.val :=
      hB ▸ Finset.union_eq_left.mpr (Finset.erase_subset e t.1.val)
    have hce0 := monomerDimerCanonicalEncoding_val_of_sdiff_empty ht
      (Or.inr (hB ▸ Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset e t.1.val)))
    exact gibbs_mul_le_of_ergodicFlow G hc ⟨e, heG⟩
      (matchingWeight_pos fun f hf => hc f (t.1.property.1 hf)) (by linarith [hc e heG]) (α := 1)
      (by nlinarith [one_le_maxEdgeWeight G c, le_maxEdgeWeight G c heG])
      (ht2 ▸ ergodicFlow_monomerDimerBaseChain_remove G hc t.1 heA)
      (by simpa [hce0, hU] using hWmul)
  · have heG : e ∈ G.edgeFinset := F.property.1 (Finset.mem_sdiff.mp (Finset.mem_filter.mp heQ).1).1
    have ht2 : t.2 = insertMatching t.1 heG hinc :=
      Subtype.ext (hB.trans (insertMatching_val t.1 heG hinc).symm)
    have hU : t.1.val ∪ t.2.val = insert e t.1.val :=
      (hB ▸ Finset.union_eq_right.mpr (Finset.subset_insert e t.1.val)).trans hB
    have hce0 := monomerDimerCanonicalEncoding_val_of_sdiff_empty ht
      (Or.inl (hB ▸ Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_insert e t.1.val)))
    exact gibbs_mul_le_of_ergodicFlow G hc ⟨e, heG⟩
      (matchingWeight_pos fun f hf => hc f ((insertMatching t.1 heG hinc).property.1
        (by rwa [insertMatching_val]))) (by linarith [hc e heG]) (α := 1)
      (by nlinarith [one_le_maxEdgeWeight G c, le_maxEdgeWeight G c heG])
      (ht2 ▸ ergodicFlow_monomerDimerBaseChain_add G hc t.1 heG hinc)
      (by simpa [hce0, hU] using hWmul)
  · exact monomerDimerCanonicalPaths_weight_le_shift G hc hQc hσ_val hWmul heQ henot he'A hinc hB
      hkind0

end EncodingAndWeights

/-! ### Conductance (JS89 Theorem 4.2), spectral gap, and lazy mixing time -/

section ConductanceAndMixing

private theorem exists_crossing_of_isWalk {S : Type*} {A : Finset S}
    {es : List (S × S)} {x y : S} (hwalk : IsWalk es x y) (hx : x ∈ A) (hy : y ∉ A) :
    ∃ t ∈ es, t.1 ∈ A ∧ t.2 ∉ A := by
  classical
  induction es generalizing x with
  | nil => exact absurd (hwalk ▸ hx) hy
  | cons e rest ih =>
    rcases hwalk with ⟨rfl, htail⟩
    by_cases h2 : e.2 ∈ A
    · obtain ⟨t, ht, h1, h2'⟩ := ih htail h2
      exact ⟨t, List.mem_cons_of_mem e ht, h1, h2'⟩
    · exact ⟨e, List.mem_cons_self, hx, h2⟩

private theorem sum_gibbs_mul_le_of_encoding {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeFinset, 0 < c e) (t : GraphMatching G × GraphMatching G)
    (S : Finset (GraphMatching G × GraphMatching G))
    (hS : ∀ p ∈ S, t ∈ monomerDimerCanonicalPath G p.1 p.2) :
    ∑ p ∈ S, (monomerDimerGibbs G c hc p.1).toReal * (monomerDimerGibbs G c hc p.2).toReal ≤
      2 * (G.edgeFinset.card : ℝ) * maxEdgeWeight G c ^ 2 *
        ((monomerDimerGibbs G c hc t.1).toReal * (monomerDimerBaseChain G c t.1 t.2).toReal) := by
  set π := monomerDimerGibbs G c hc
  set B := 2 * (G.edgeFinset.card : ℝ) * maxEdgeWeight G c ^ 2 *
    ((π t.1).toReal * (monomerDimerBaseChain G c t.1 t.2).toReal)
  have hBnn : 0 ≤ B := mul_nonneg (by positivity)
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hinj : Set.InjOn (fun p : GraphMatching G × GraphMatching G =>
      monomerDimerCanonicalEncoding G p.1 p.2 t) (S : Set _) :=
    (injOn_monomerDimerCanonicalEncoding G t).mono fun p hp => hS p (Finset.mem_coe.mp hp)
  calc ∑ p ∈ S, (π p.1).toReal * (π p.2).toReal
      ≤ ∑ p ∈ S, B * (π (monomerDimerCanonicalEncoding G p.1 p.2 t)).toReal :=
        Finset.sum_le_sum fun p hp => (monomerDimerCanonicalPaths_weight_le G hc (hS p hp)).2
    _ = B * ∑ p ∈ S, (π (monomerDimerCanonicalEncoding G p.1 p.2 t)).toReal := by
        rw [Finset.mul_sum]
    _ = B * ∑ σ ∈ S.image (fun p => monomerDimerCanonicalEncoding G p.1 p.2 t), (π σ).toReal := by
        rw [Finset.sum_image hinj]
    _ ≤ B * ∑ σ : GraphMatching G, (π σ).toReal := mul_le_mul_of_nonneg_left
        (Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg) hBnn
    _ = B := by rw [PMF.sum_toReal, mul_one]

private theorem support_nontrivial_of_edgeFinset_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeFinset, 0 < c e) (hE : G.edgeFinset.Nonempty) :
    (monomerDimerGibbs G c hc).support.Nontrivial := by
  obtain ⟨e, he⟩ := hE
  let M₁ : GraphMatching G := ⟨{e}, Finset.singleton_subset_iff.mpr he,
    fun _ h1 _ h2 hne => (hne ((Finset.mem_singleton.mp h1).trans
      (Finset.mem_singleton.mp h2).symm)).elim⟩
  refine ⟨emptyMatching G, (PMF.mem_support_iff _ _).mpr (monomerDimerGibbs_ne_zero G hc _),
    M₁, (PMF.mem_support_iff _ _).mpr (monomerDimerGibbs_ne_zero G hc M₁), fun h =>
      (Finset.singleton_nonempty e).ne_empty (emptyMatching_val G ▸ congrArg Subtype.val h.symm)⟩

private theorem sum_crossing_le_double_sum {S : Type*}
    (s : Finset (S × S)) (P : S × S → S × S → Prop) [∀ p t, Decidable (P p t)]
    (w : S × S → ℝ) (hw : ∀ p ∈ s, 0 ≤ w p) (hex : ∀ p ∈ s, ∃ t ∈ s, P p t) :
    ∑ p ∈ s, w p ≤ ∑ t ∈ s, ∑ p ∈ s.filter fun p => P p t, w p := by
  have hswap : ∑ t ∈ s, ∑ p ∈ s.filter fun p => P p t, w p =
      ∑ p ∈ s, ((s.filter fun t => P p t).card : ℝ) * w p := by
    calc ∑ t ∈ s, ∑ p ∈ s.filter fun p => P p t, w p
        = ∑ t ∈ s, ∑ p ∈ s, if P p t then w p else 0 := by simp_rw [Finset.sum_filter]
      _ = ∑ p ∈ s, ∑ t ∈ s, if P p t then w p else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun p _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨t, ht, hpt⟩ := hex p hp
  exact le_mul_of_one_le_left (hw p hp)
    (Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hpt⟩⟩))

/-- **Conductance lower bound for the non-lazy base monomer-dimer chain** (non-lazy variant of
[JerrumSinclair1989], Section 4, Theorem 4.2, pp. 1164-1166): on any graph with at least one edge,
`1 / (4 |E| C_max²) ≤ (monomerDimerBaseChain G c).conductance (monomerDimerGibbs G c hc)`. -/
theorem conductance_monomerDimerBaseChain_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeFinset, 0 < c e) (hE : G.edgeFinset.Nonempty) :
    1 / (4 * (G.edgeFinset.card : ℝ) * maxEdgeWeight G c ^ 2) ≤
      (monomerDimerBaseChain G c).conductance (monomerDimerGibbs G c hc) := by
  let _ : LinearOrder V :=
    LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  set π := monomerDimerGibbs G c hc
  set P₀ := monomerDimerBaseChain G c
  have hEpos : (0 : ℝ) < G.edgeFinset.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  have hCpos : 0 < maxEdgeWeight G c := maxEdgeWeight_pos G c
  rw [le_conductance_iff P₀ (support_nontrivial_of_edgeFinset_nonempty G hc hE)]
  intro A hApos hAhalf
  have hcompl : 1 / 2 ≤ ∑ F ∈ Aᶜ, (π F).toReal := by
    linarith [Finset.sum_add_sum_compl A (fun x => (π x).toReal), PMF.sum_toReal π]
  have hprod : (1 / 2) * (∑ I ∈ A, (π I).toReal) ≤
      ∑ p ∈ A ×ˢ Aᶜ, (π p.1).toReal * (π p.2).toReal := by
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hcompl hApos.le
  have hcross : ∑ p ∈ A ×ˢ Aᶜ, (π p.1).toReal * (π p.2).toReal ≤
      ∑ t ∈ A ×ˢ Aᶜ, ∑ p ∈ (A ×ˢ Aᶜ).filter fun p => t ∈ monomerDimerCanonicalPath G p.1 p.2,
        (π p.1).toReal * (π p.2).toReal :=
    sum_crossing_le_double_sum (A ×ˢ Aᶜ) (fun p t => t ∈ monomerDimerCanonicalPath G p.1 p.2)
      (fun p => (π p.1).toReal * (π p.2).toReal)
      (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      fun p hp => by
        obtain ⟨t, ht, h1, h2⟩ := exists_crossing_of_isWalk
          (isWalk_monomerDimerCanonicalPath G p.1 p.2)
          (Finset.mem_product.mp hp).1 (Finset.mem_compl.mp (Finset.mem_product.mp hp).2)
        exact ⟨t, Finset.mem_product.mpr ⟨h1, Finset.mem_compl.mpr h2⟩, ht⟩
  have hbound : ∑ t ∈ A ×ˢ Aᶜ,
      ∑ p ∈ (A ×ˢ Aᶜ).filter fun p => t ∈ monomerDimerCanonicalPath G p.1 p.2,
        (π p.1).toReal * (π p.2).toReal ≤
      2 * (G.edgeFinset.card : ℝ) * maxEdgeWeight G c ^ 2 * P₀.edgeFlow π A Aᶜ := by
    rw [edgeFlow_eq_sum, ← Finset.sum_product', Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => sum_gibbs_mul_le_of_encoding G hc t _
      fun p hp => (Finset.mem_filter.mp hp).2
  have hden : (0 : ℝ) < 4 * (G.edgeFinset.card : ℝ) * maxEdgeWeight G c ^ 2 := by positivity
  rw [one_div, inv_mul_le_iff₀ hden]
  nlinarith

/-- **JS89 Theorem 4.2 conductance lower bound for the lazy monomer-dimer chain**
([JerrumSinclair1989], Section 4, Theorem 4.2, pp. 1164-1166): on any graph with at least one edge,
`1 / (8 |E| C_max²) ≤ (monomerDimerChain G c).conductance (monomerDimerGibbs G c hc)`. -/
theorem conductance_monomerDimerChain_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeFinset, 0 < c e) (hE : G.edgeFinset.Nonempty) :
    1 / (8 * (G.edgeFinset.card : ℝ) * maxEdgeWeight G c ^ 2) ≤
      (monomerDimerChain G c).conductance (monomerDimerGibbs G c hc) := by
  rw [monomerDimerChain_eq_lazy, conductance_lazy]
  exact (le_of_eq (by ring)).trans
    (div_le_div_of_nonneg_right (conductance_monomerDimerBaseChain_ge G hc hE) zero_le_two)

private theorem count_cast_of_nodup {α : Type*} (b : BEq α) [inst : @LawfulBEq α b] {l : List α}
    (hnd : l.Nodup) (x : α) : (@List.count α b x l : ℝ) = if x ∈ l then 1 else 0 := by
  let _ : BEq α := b
  let _ : LawfulBEq α := inst
  by_cases hx : x ∈ l
  · simp [hx, List.count_eq_one_of_mem hnd hx]
  · simp [hx, List.count_eq_zero.mpr hx]

private theorem monomerDimer_unweighted_congestion_le {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeFinset, 0 < c e) {t : GraphMatching G × GraphMatching G}
    (ht_ex : ∃ I F, 0 < (monomerDimerGibbs G c hc I).toReal * (monomerDimerGibbs G c hc F).toReal ∧
      t ∈ monomerDimerCanonicalPath G I F) :
    pathCongestion (monomerDimerBaseChain G c) (indepChain (monomerDimerGibbs G c hc))
        (monomerDimerGibbs G c hc) (monomerDimerGibbs G c hc) (fun _ => 1)
        (monomerDimerCanonicalPath G) t ≤
      2 * (G.edgeFinset.card : ℝ) * (min (Fintype.card V) G.edgeFinset.card : ℝ) *
        maxEdgeWeight G c ^ 2 := by
  set π := monomerDimerGibbs G c hc
  set P₀ := monomerDimerBaseChain G c
  set L : ℝ := min (Fintype.card V : ℝ) (G.edgeFinset.card : ℝ)
  obtain ⟨I₀, F₀, _, ht₀⟩ := ht_ex
  have hQpos : 0 < (π t.1).toReal * (P₀ t.1 t.2).toReal :=
    (monomerDimerCanonicalPaths_weight_le G hc ht₀).1
  simp only [pathCongestion_one, indepChain_apply]
  have hB := sum_gibbs_mul_le_of_encoding G hc t
    ((Finset.univ : Finset (GraphMatching G × GraphMatching G)).filter
      fun p => t ∈ monomerDimerCanonicalPath G p.1 p.2)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  have hLnn : 0 ≤ L := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left hB hLnn))
    (by positivity)).trans_eq ?_
  · rw [← Finset.sum_product', Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [count_cast_of_nodup (@instBEqProd _ _ instBEqOfDecidableEq instBEqOfDecidableEq)
      (nodup_monomerDimerCanonicalPath G p.1 p.2) t]
    by_cases hp : t ∈ monomerDimerCanonicalPath G p.1 p.2
    · have hlen : ((monomerDimerCanonicalPath G p.1 p.2).length : ℝ) ≤ L := by
        simpa [L, Nat.cast_min] using
          (Nat.cast_le (α := ℝ)).mpr (length_monomerDimerCanonicalPath_le G p.1 p.2)
      simp only [hp, ↓reduceIte, mul_one]
      rw [mul_comm L]
      exact mul_le_mul_of_nonneg_left hlen (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    · simp [hp]
  · rw [one_div, inv_mul_eq_div, ← mul_assoc, mul_div_cancel_right₀ _ hQpos.ne']
    ring

/-- **Canonical-paths spectral-gap lower bound for the base monomer-dimer chain**
([JerrumSinclair1989]; [Sinclair1992]): on any graph with at least one edge,
`1 / (2 |E| min(|V|, |E|) C_max²) ≤ (monomerDimerBaseChain G c).spectralGap _`. -/
theorem spectralGap_monomerDimerBaseChain_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeFinset, 0 < c e) (hE : G.edgeFinset.Nonempty) :
    1 / (2 * (G.edgeFinset.card : ℝ) * (min (Fintype.card V) G.edgeFinset.card : ℝ) *
        maxEdgeWeight G c ^ 2) ≤
      (monomerDimerBaseChain G c).spectralGap (monomerDimerGibbs G c hc) := by
  let _ : LinearOrder V :=
    LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  rw [one_div]
  exact inv_congestion_le_spectralGap (monomerDimerBaseChain G c) (monomerDimerGibbs G c hc)
    (support_nontrivial_of_edgeFinset_nonempty G hc hE) (fun _ => 1) (monomerDimerCanonicalPath G)
    (fun I F _ => isWalk_monomerDimerCanonicalPath G I F) (fun _ _ _ _ _ => zero_lt_one)
    (fun _ _ _ _ ht => (monomerDimerCanonicalPaths_weight_le G hc ht).1)
    (fun _ ht => monomerDimer_unweighted_congestion_le G hc ht)

/-- **Canonical-paths spectral-gap lower bound for the lazy monomer-dimer chain**
([JerrumSinclair1989]; [Sinclair1992]): on any graph with at least one edge,
`1 / (4 |E| min(|V|, |E|) C_max²) ≤ (monomerDimerChain G c).spectralGap _`. -/
theorem spectralGap_monomerDimerChain_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeFinset, 0 < c e) (hE : G.edgeFinset.Nonempty) :
    1 / (4 * (G.edgeFinset.card : ℝ) * (min (Fintype.card V) G.edgeFinset.card : ℝ) *
        maxEdgeWeight G c ^ 2) ≤
      (monomerDimerChain G c).spectralGap (monomerDimerGibbs G c hc) := by
  rw [monomerDimerChain_eq_lazy, spectralGap_lazy]
  exact (le_of_eq (by ring)).trans
    (div_le_div_of_nonneg_right (spectralGap_monomerDimerBaseChain_ge G hc hE) zero_le_two)

/-- **Mixing-time upper bound for the lazy monomer-dimer chain** ([JerrumSinclair1989], Section 4,
Theorem 4.2; [Sinclair1992]; [LevinPeres2017], Theorem 12.4 and Corollary 13.21): the bound is
polynomial in `|V|`, `|E|`, numeric `C_max = maxEdgeWeight G c`,
`log((1 + C_max) / minEdgeWeight G c)`, and `log(1 / ε)`. Polynomial dependence on numeric `C_max`
alone does not yield bit-polynomial runtime for arbitrary binary-encoded edge weights. -/
theorem mixingTime_monomerDimerChain_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeFinset, 0 < c e) {ε : ℝ} (hε : 0 < ε) :
    (monomerDimerChain G c).mixingTime (monomerDimerGibbs G c hc) ε ≤
      (⌈(4 * (G.edgeFinset.card : ℝ) * (min (Fintype.card V) G.edgeFinset.card : ℝ) *
          maxEdgeWeight G c ^ 2) *
        ((1 / 2) * (G.edgeFinset.card : ℝ) *
            Real.log ((1 + maxEdgeWeight G c) / minEdgeWeight G c) +
          Real.log (1 / (2 * ε)))⌉₊ : ℕ) := by
  let _ : LinearOrder V :=
    LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  set π_min := (minEdgeWeight G c / (1 + maxEdgeWeight G c)) ^ G.edgeFinset.card
  have hπ_pos : 0 < π_min :=
    pow_pos (div_pos (minEdgeWeight_pos G hc) (by linarith [one_le_maxEdgeWeight G c])) _
  have hlog : Real.log (1 / π_min) =
      (G.edgeFinset.card : ℝ) * Real.log ((1 + maxEdgeWeight G c) / minEdgeWeight G c) := by
    rw [show 1 / π_min = ((1 + maxEdgeWeight G c) / minEdgeWeight G c) ^ G.edgeFinset.card by
      simp only [π_min, one_div, ← inv_pow, inv_div], Real.log_pow]
  have hmix := (isReversible_monomerDimerBaseChain G hc).mixingTime_lazy_le_of_canonicalPaths
    hπ_pos (monomerDimerGibbs_ge_minRatio G hc) (fun _ => 1) (monomerDimerCanonicalPath G)
    (fun I F _ => isWalk_monomerDimerCanonicalPath G I F) (fun _ _ _ _ _ => zero_lt_one)
    (fun _ _ _ _ ht => (monomerDimerCanonicalPaths_weight_le G hc ht).1)
    (fun _ ht => monomerDimer_unweighted_congestion_le G hc ht) hε
  rw [← monomerDimerChain_eq_lazy, hlog] at hmix
  refine hmix.trans (le_of_eq (congrArg (fun x : ℝ => (⌈x⌉₊ : ENat)) ?_))
  ring

end ConductanceAndMixing

/-! ### Concrete non-vacuity and boundary witnesses -/

-- Empty graph (`Fin 0`): exact 0-step mixing on the 1-state chain.
private example :
    (monomerDimerChain (⊥ : SimpleGraph (Fin 0)) (fun _ => 1)).mixingTime
      (monomerDimerGibbs (⊥ : SimpleGraph (Fin 0)) (fun _ => 1) (fun _ _ => zero_lt_one))
      (1 / 4) ≤ 0 := by
  have h := mixingTime_monomerDimerChain_le (⊥ : SimpleGraph (Fin 0)) (c := fun _ => 1)
    (fun _ _ => zero_lt_one) (by norm_num : (0 : ℝ) < 1 / 4)
  have h0 : ∀ s : Finset (Sym2 (Fin 0)), s = ∅ := fun _ =>
    Finset.eq_empty_iff_forall_notMem.mpr fun e _ => Sym2.ind (fun u _ => Fin.elim0 u) e
  simpa [h0 _] using h

-- Complete graph `K_3` at unit weights (`|E| = 3`, `C_max = 1`): conductance `≥ 1 / 24`.
private example :
    (1 / 24 : ℝ) ≤
      (monomerDimerChain (⊤ : SimpleGraph (Fin 3)) (fun _ => 1)).conductance
        (monomerDimerGibbs (⊤ : SimpleGraph (Fin 3)) (fun _ => 1) (fun _ _ => zero_lt_one)) := by
  have hcard : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  have h := conductance_monomerDimerChain_ge (⊤ : SimpleGraph (Fin 3)) (c := fun _ => 1)
    (fun _ _ => zero_lt_one) (Finset.card_pos.mp (by omega))
  rw [hcard, maxEdgeWeight_one] at h
  exact (by norm_num : (1 / 24 : ℝ) ≤ 1 / (8 * (3 : ℝ) * 1 ^ 2)).trans h

-- 3-vertex path `P_3` (`0 - 1 - 2`, `|E| = 2`, `C_max = 1`): lazy spectral gap `≥ 1 / 16`.
private example :
    let P3 : SimpleGraph (Fin 3) :=
      SimpleGraph.fromRel fun u v : Fin 3 => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)
    (1 / 16 : ℝ) ≤ (monomerDimerChain P3 (fun _ => 1)).spectralGap
      (monomerDimerGibbs P3 (fun _ => 1) (fun _ _ => zero_lt_one)) := by
  intro P3
  have hcard : P3.edgeFinset.card = 2 := by decide
  have h := spectralGap_monomerDimerChain_ge P3 (c := fun _ => 1) (fun _ _ => zero_lt_one)
    (Finset.card_pos.mp (by omega))
  rw [hcard, maxEdgeWeight_one] at h
  exact (by norm_num : (1 / 16 : ℝ) ≤ 1 / (4 * (2 : ℝ) * min (3 : ℝ) 2 * 1 ^ 2)).trans h

-- Non-unit weights on `P_3` (`c(0, 1) = 2`, `c(1, 2) = 1 / 2`): exercises `maxEdgeWeight = 2 > 1`
-- and `minEdgeWeight = 1 / 2 < 1`, giving lazy conductance `≥ 1 / 64`.
private example :
    let P3 : SimpleGraph (Fin 3) :=
      SimpleGraph.fromRel fun u v : Fin 3 => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)
    let c : Sym2 (Fin 3) → ℝ := fun e => if e = s(0, 1) then 2 else 1 / 2
    maxEdgeWeight P3 c = 2 ∧ minEdgeWeight P3 c = 1 / 2 ∧
      (1 / 64 : ℝ) ≤ (monomerDimerChain P3 c).conductance
        (monomerDimerGibbs P3 c fun e _ => by
          dsimp only [c]
          split_ifs <;> norm_num) := by
  intro P3 c
  have hcard : P3.edgeFinset.card = 2 := by decide
  have hc : ∀ e ∈ P3.edgeFinset, 0 < c e := by
    intro e _
    dsimp only [c]
    split_ifs <;> norm_num
  have hmax : maxEdgeWeight P3 c = 2 := by
    refine le_antisymm ((maxEdgeWeight_le_iff P3 c 2).mpr ⟨by norm_num, fun e _ => ?_⟩) ?_
    · dsimp only [c]
      split_ifs <;> norm_num
    · have h01 : s((0 : Fin 3), (1 : Fin 3)) ∈ P3.edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr (by decide)
      simpa [c] using le_maxEdgeWeight P3 c h01
  have hmin : minEdgeWeight P3 c = 1 / 2 := by
    refine le_antisymm ?_ ((le_minEdgeWeight_iff P3 c (1 / 2)).mpr ⟨by norm_num, fun e _ => ?_⟩)
    · have h12 : s((1 : Fin 3), (2 : Fin 3)) ∈ P3.edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr (by decide)
      simpa [c] using minEdgeWeight_le P3 c h12
    · dsimp only [c]
      split_ifs <;> norm_num
  have hcond := conductance_monomerDimerChain_ge P3 hc (Finset.card_pos.mp (by omega))
  rw [hcard, hmax] at hcond
  exact ⟨hmax, hmin, (by norm_num : (1 / 64 : ℝ) ≤ 1 / (8 * (2 : ℝ) * 2 ^ 2)).trans hcond⟩

end Cslib.Probability.MarkovChain
