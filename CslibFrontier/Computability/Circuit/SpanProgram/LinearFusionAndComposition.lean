/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SpanProgram.Basic
public import CslibFrontier.Computability.Circuit.SpanProgram.RankLowerBound
public import CslibFrontier.Computability.Circuit.SpanProgram.EqualityLifting
public import CslibFrontier.Computability.Circuit.Fusion.Basic
public import CslibFrontier.Computability.Circuit.SumOfTerms.Basic
public import CslibFrontier.Computability.Circuit.Formula.Composition
public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.Circuit.Monotone.Formula
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Circuit.Boolean.Spira
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Algebraic Fusion, Counting Barriers, Block Composition, and Non-Monotone Span Programs

This module unifies Wigderson's linear-algebraic fusion framework with
`Cslib.Circuits.MonotoneSpanProgram`, `Cslib.Circuits.Fusion`, and
`Cslib.BooleanFunction.blockCompose`, establishing both positive algebraic composition laws and
quantitative barriers in the monotone and non-monotone regimes:

1. **Canonical linear-algebraic fusion = monotone span programs** (after Karchmer–Wigderson
   [KarchmerWigderson1993], Gál [Gal2001], [Jukna2012], Chapter 8):
   - A `LinearFusionCover x y` is a finite family of supported atoms `(i, b)` defeating every
     normalized affine functional `(u, α)` (`∑ v, α v = 1`).
   - Over every field `F` and nonempty rejecting domain `V`, the existence of a
     `LinearFusionCover x y` of size `≤ s` is equivalent to the existence of a
     `MonotoneSpanProgram F Party` of size `≤ s` accepting every `x u` and rejecting every `y v`
     (`exists_linearFusionCover_iff_exists_monotoneSpanProgram`), proved via a division-free
     coordinate isomorphism.
   - Interpreting `SumOfTerms.signature (SupportedLinearFusionAtom y)` in
     `U → Submodule F (V → F)` (`spanFusionInterpretation`) yields an exact three-way
     characterization: `Fusion.coverComplexity` with `SumOfTerms.termCost` equals both minimum
     `LinearFusionCover` size and minimum `MonotoneSpanProgram` size
     (`coverComplexity_spanFusion_le_iff_exists_monotoneSpanProgram`).
2. **All-field fixed-distribution single-witness linear-fusion barrier (`≤ 2 n`)** (original):
   - Sampling a uniform party `i` and a uniform masked vector `b : V → S` (for any finite
     `S : Finset F` with `2 ≤ S.card`) defeats every `LinearFusionWitness` with probability at
     least `(S.card - 1) / (S.card * Fintype.card Party)` (`le_linearAtomSample_expect_finset`),
     assuming only monotone separation `∀ u v, ∃ i, i ∈ x u ∧ i ∉ y v`.
   - Averaging against any fixed distribution `μ` on witnesses caps the reciprocal capacity at
     `≤ (S.card / (S.card - 1)) * Fintype.card Party`
     (`fixedDistribution_linearFusion_counting_bound_finset`), specializing to `≤ 2 * n` over
     every field `F` (`fixedDistribution_linearFusion_counting_bound`) and `≤ n` over every
     infinite field (`fixedDistribution_linearFusion_counting_bound_infinite`) — even for monotone
     functions.
   - Contrasted formally against bilinear rank-partition fusion on `GenReachable n`
     (`linearFusion_barrier_vs_gen_lowerBound`), where single-witness linear fusion is capped at
     `≤ 2 * n ^ 3` while `two_pow_half_rpow_quarter_le_size_gen` proves
     `2 ^ ((1 / 2) * n ^ (1 / 4)) ≤ P.size`.
3. **Two-element field gap (`|F| = 2` vs `|F| ≥ 3`) between Gál's rank measure and `mSP` size on
   `MAJ_3`** (after `(2, 3)`-Shamir threshold secret sharing [Shamir1979], [BonehShoup2023],
   Section 22.5, [KarchmerWigderson1993], [Gal2001], [Jukna2012], Chapter 8):
   - Over any two-element field `|F| = 2` (`five_le_size_maj3_of_card_eq_two`,
     `five_le_size_maj3_zmod2`), every monotone span program computing `MAJ_3` has size at least
     `5`, whereas over every field of size `|F| ≥ 3` (`∃ a ∉ {0, 1}`, including `ZMod 3` and
     characteristic-`2` extensions such as `GF(4)`) `MAJ_3` admits an ideal `(2, 3)`-Shamir
     monotone span program of size `3` (`exists_size_three_maj3_of_exists_ne_zero_ne_one`).
   - On canonical non-duplicated inputs `{s // 2 ≤ s.card} × {t // t.card ≤ 1}`, Gál's rank ratio
     is at most `3 < 5` over every field, including `ZMod 2` (`gal_rank_ratio_maj3_le_three`),
     attained by the `3 × 3` cyclic permutation matrix.
4. **Block composition `f ⋄ g`, Kronecker multiplicativity of Gál's rank measure, and non-monotone
   negative-slice blowup** (after [KarchmerWigderson1993], [KarchmerRazWigderson1995], and
   original):
   - `MonotoneSpanProgram.blockCompose` composes `P` and `Q` into a monotone span program of exact
     size `P.size * Q.size` (`size_blockCompose`) computing block composition
     (`accepts_blockCompose`).
   - Under the dummy-witness embeddings `blockComposeAlice` and `blockComposeBob`, positive witness
     slices factor as exact Kronecker products (`posWitnessSlice_blockCompose_kronecker`), giving
     exact Kronecker multiplicativity of Gál's rank lower bound over every field `F`
     (`rank_blockCompose_kronecker_multiplicative`), together with monotone formula leaf-size and
     depth transfer (`clog_le_eformulaDepth_of_mSP_lowerBound`).
   - On `MAJ_3 ⋄ MAJ_3` with `P₃ ⊗ₖ P₃`, all nine positive witness slices have rank `1` while all
     nine negative witness slices blow up to rank `2`
     (`negWitnessSlice_blockCompose_kronecker_blowup`), witnessing why dummy-witness Kronecker
     lifting breaks in the non-monotone setting.
5. **Non-monotone span programs on `Fin n × Bool` and Razborov's `4 n` two-sided rank barrier**
   (after [KarchmerWigderson1993], [Razborov1990], [Razborov1992Submodular], [Gal2001]):
   - Representing general (non-monotone) span programs with zero parallel structures as
     `MonotoneSpanProgram F (Fin n × Bool)` evaluated on `literalCoalition x` compiles every
     non-tautological De Morgan formula `φ` into a span program of size `≤ φ.leafSize`
     (`exists_spanProgram_of_deMorganFormula`) and yields the two-sided rank lower bound
     `A.rank ≤ P.size * max (sup posSlice.rank) (sup negSlice.rank)`
     (`rank_le_size_mul_sup_twoSided_witnessSlice`), completing the lower-bound half paired with
     `rank_le_four_mul_card_mul_sup_witnessSlice` (`rank_le_formulaSize_and_four_mul_card`).

## Main definitions

* `Cslib.Circuits.MonotoneSpanProgram.LinearFusionAtom`,
  `Cslib.Circuits.MonotoneSpanProgram.SupportedLinearFusionAtom`,
  `Cslib.Circuits.MonotoneSpanProgram.LinearFusionWitness`,
  `Cslib.Circuits.MonotoneSpanProgram.LinearFusionAtom.Defeats`,
  `Cslib.Circuits.MonotoneSpanProgram.LinearFusionCover`: canonical linear-algebraic fusion atoms,
  witnesses, defeat relation, and finite covers.
* `Cslib.Circuits.MonotoneSpanProgram.spanFusionInterpretation`,
  `Cslib.Circuits.MonotoneSpanProgram.linearFusionInvariant`: subspace-join interpretation in
  `Cslib.Circuits.Fusion.Basic`.
* `Cslib.Circuits.MonotoneSpanProgram.blockCompose`: block composition `P ⋄ Q` of monotone span
  programs.
* `Cslib.Circuits.MonotoneSpanProgram.blockComposeAlice`,
  `Cslib.Circuits.MonotoneSpanProgram.blockComposeBob`: dummy-witness coalition embeddings for
  block composition.
* `Cslib.Circuits.MonotoneSpanProgram.maj3Alice`, `Cslib.Circuits.MonotoneSpanProgram.maj3Bob`,
  `Cslib.Circuits.MonotoneSpanProgram.maj3CompAlice`,
  `Cslib.Circuits.MonotoneSpanProgram.maj3CompBob`: canonical `MAJ_3` and `MAJ_3 ⋄ MAJ_3` witness
  coalitions.
* `Cslib.Circuits.MonotoneSpanProgram.literalCoalition`: literal coalition representation of
  non-monotone span programs on `Fin n × Bool`.

## Main results

* `Cslib.Circuits.MonotoneSpanProgram.exists_linearFusionCover_iff_exists_monotoneSpanProgram`,
  `Cslib.Circuits.MonotoneSpanProgram.coverComplexity_spanFusion_le_iff_exists_monotoneSpanProgram`:
  exact equivalence of `MonotoneSpanProgram`, `LinearFusionCover`, and `Fusion.coverComplexity`.
* `Cslib.Circuits.MonotoneSpanProgram.le_linearAtomSample_expect_finset`,
  `Cslib.Circuits.MonotoneSpanProgram.fixedDistribution_linearFusion_counting_bound_finset`,
  `Cslib.Circuits.MonotoneSpanProgram.fixedDistribution_linearFusion_counting_bound`,
  `Cslib.Circuits.MonotoneSpanProgram.fixedDistribution_linearFusion_counting_bound_infinite`,
  `Cslib.Circuits.MonotoneSpanProgram.linearFusion_barrier_vs_gen_lowerBound`: all-field
  fixed-distribution single-witness linear-fusion counting barrier and formal separation from
  bilinear rank fusion on `GEN_n`.
* `Cslib.Circuits.MonotoneSpanProgram.five_le_size_maj3_of_card_eq_two`,
  `Cslib.Circuits.MonotoneSpanProgram.five_le_size_maj3_zmod2`,
  `Cslib.Circuits.MonotoneSpanProgram.exists_size_three_maj3_of_exists_ne_zero_ne_one`,
  `Cslib.Circuits.MonotoneSpanProgram.gal_rank_ratio_maj3_le_three`: two-element field gap on
  `MAJ_3` (`mSP_F(MAJ_3) ≥ 5` for `|F| = 2` vs `3` for `|F| ≥ 3`, with canonical Gál rank ratio
  `≤ 3`).
* `Cslib.Circuits.MonotoneSpanProgram.size_blockCompose`,
  `Cslib.Circuits.MonotoneSpanProgram.accepts_blockCompose`,
  `Cslib.Circuits.MonotoneSpanProgram.posWitnessSlice_blockCompose_kronecker`,
  `Cslib.Circuits.MonotoneSpanProgram.rank_blockCompose_kronecker_multiplicative`,
  `Cslib.Circuits.MonotoneSpanProgram.clog_le_eformulaDepth_of_mSP_lowerBound`,
  `Cslib.Circuits.MonotoneSpanProgram.negWitnessSlice_blockCompose_kronecker_blowup`: span-program
  block composition, Kronecker multiplicativity of Gál's rank measure, depth transfer, and the
  `MAJ_3 ⋄ MAJ_3` negative-slice obstruction.
* `Cslib.Circuits.MonotoneSpanProgram.exists_spanProgram_of_deMorganFormula`,
  `Cslib.Circuits.MonotoneSpanProgram.rank_le_size_mul_sup_twoSided_witnessSlice`,
  `Cslib.Circuits.MonotoneSpanProgram.rank_le_formulaSize_and_four_mul_card`: non-monotone span
  programs for De Morgan formulas and the completed two-sided Razborov `4 n` rank barrier.

## References

* [BonehShoup2023] Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, v0.6,
  Section 22.5.2.
* [Gal2001] Anna Gál, *A Characterization of Span Program Size and Improved Lower Bounds for
  Monotone Span Programs*, Computational Complexity 10(4), 2001.
* [Jukna2012] Stasys Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapters 6 and 8.
* [KarchmerRazWigderson1995] Mauricio Karchmer, Ran Raz, and Avi Wigderson, *Super-Logarithmic
  Depth Lower Bounds Via the Direct Sum in Communication Complexity*, Computational Complexity
  5(3–4), 1995.
* [KarchmerWigderson1993] Mauricio Karchmer and Avi Wigderson, *On Span Programs*, Structures 1993.
* [Oliveira2018Approximation] Igor Carboni Oliveira, *Notes on the Method of Approximations and the
  Emergence of the Fusion Method*, 2018.
* [Razborov1989] Alexander A. Razborov, *On the method of approximations*, STOC 1989.
* [Razborov1990] Alexander A. Razborov, *Applications of Matrix Methods to the Theory of Lower
  Bounds in Computational Complexity*, Combinatorica 10(1), 1990.
* [Razborov1992Submodular] Alexander A. Razborov, *On Submodular Complexity Measures*, LMS Lecture
  Note Series 169, 1992.
* [Shamir1979] Adi Shamir, *How to Share a Secret*, Communications of the ACM 22(11), 1979.
-/

public section

open scoped BigOperators Kronecker Matrix

namespace Cslib.Circuits.MonotoneSpanProgram

/-! ### Section 1: Canonical linear-algebraic fusion and monotone span programs -/

section LinearFusion

/-- A monotone linear-fusion atom: a party label and a vector over rejecting inputs `V`. -/
structure LinearFusionAtom (F Party V : Type*) where
  /-- The party (positive input coordinate) to which this atom is assigned. -/
  party : Party
  /-- The dual vector over rejecting input indices `V`. -/
  vec : V → F

/-- A monotone linear-fusion atom supported outside `y`: if `party ∈ y v` then `vec v = 0`. -/
structure SupportedLinearFusionAtom {F Party V : Type*} [Zero F] (y : V → Finset Party)
    extends LinearFusionAtom F Party V where
  /-- Support condition: `vec` vanishes on every rejecting input containing `party`. -/
  supported : ∀ v, party ∈ y v → vec v = 0

/-- A linear-fusion witness: an accepting input index `posIdx : U` and an affine functional
`functional : V → F` normalized by `∑ v, functional v = 1`. -/
structure LinearFusionWitness (F U V : Type*) [Fintype V] [AddCommMonoid F] [One F] where
  /-- The accepting input index `u : U`. -/
  posIdx : U
  /-- The linear functional `α : V → F`. -/
  functional : V → F
  /-- Normalization `∑ v, α v = 1` (mapping the all-ones vector to `1`). -/
  sum_eq_one : ∑ v : V, functional v = 1

/-- Whether a linear-fusion atom `a` defeats a witness `w` with respect to `x`:
`a.party ∈ x w.posIdx` and `dotProduct a.vec w.functional ≠ 0`. -/
@[expose] def LinearFusionAtom.Defeats {F Party U V : Type*} [Semiring F] [Fintype V]
    (x : U → Finset Party) (a : LinearFusionAtom F Party V)
    (w : LinearFusionWitness F U V) : Prop :=
  a.party ∈ x w.posIdx ∧ dotProduct a.vec w.functional ≠ 0

/-- A finite linear-fusion cover separating `x : U → Finset Party` from `y : V → Finset Party`. -/
structure LinearFusionCover {F Party U V : Type*} [Field F] [Fintype V]
    (x : U → Finset Party) (y : V → Finset Party) where
  /-- Number of atoms in the cover. -/
  size : ℕ
  /-- Atoms of the cover, indexed by `Fin size`. -/
  atoms : Fin size → LinearFusionAtom F Party V
  /-- Support condition: every atom assigned to `i` vanishes on rejecting inputs containing `i`. -/
  supported : ∀ k v, (atoms k).party ∈ y v → (atoms k).vec v = 0
  /-- Covering condition: every linear-fusion witness `(u, α)` is defeated by some atom whose
  party lies in `x u` and whose vector is non-orthogonal to `α`. -/
  defeats : ∀ w : LinearFusionWitness F U V, ∃ k : Fin size, (atoms k).Defeats x w

private theorem one_mem_span_of_linearFusionCover {F Party U V : Type*} [Field F] [Fintype V]
    {x : U → Finset Party} {y : V → Finset Party} (c : LinearFusionCover (F := F) x y) (u : U) :
    (fun _ : V => (1 : F)) ∈
      Submodule.span F (Set.range fun p : {k : Fin c.size // (c.atoms k).party ∈ x u} =>
        (c.atoms p.val).vec) := by
  classical
  by_contra hnot
  obtain ⟨φ, hφ1, hφ_span⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem hnot (inferInstance : Module.Projective F _)
  let α : V → F := fun v => φ (Pi.single v 1) / φ (fun _ => 1)
  have hones : (∑ v : V, Pi.single v (1 : F)) = fun _ : V => (1 : F) := by
    ext v
    simp [Finset.sum_apply]
  have hsum : ∑ v : V, α v = 1 := by
    simp only [α, ← Finset.sum_div, ← map_sum, hones, div_self hφ1]
  obtain ⟨k, hk_mem, hk_ne⟩ := c.defeats ⟨u, α, hsum⟩
  have hφ_atom : φ (c.atoms k).vec = 0 := by
    rw [← Submodule.mem_bot F, ← hφ_span]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨⟨k, hk_mem⟩, rfl⟩)
  have hdot : dotProduct (c.atoms k).vec α = 0 := by
    rw [pi_eq_sum_univ' (c.atoms k).vec, map_sum] at hφ_atom
    simp only [map_smul, smul_eq_mul] at hφ_atom
    simp only [dotProduct, α, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, hφ_atom, zero_mul]
  exact hk_ne hdot

private theorem exists_equiv_fin_succ_zero {α : Type*} [Finite α] (a₀ : α) :
    ∃ (d : ℕ) (e : Fin (d + 1) ≃ α), e 0 = a₀ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a₀⟩
  let d : ℕ := Fintype.card α - 1
  have hcard : Fintype.card α = d + 1 := (Nat.sub_add_cancel hpos).symm
  let e₀ : α ≃ Fin (d + 1) := Fintype.equivFinOfCardEq hcard
  exact ⟨d, (Equiv.swap 0 (e₀ a₀)).trans e₀.symm, by simp⟩

/-- Exact equivalence between canonical linear-fusion covers and monotone span programs separating
`x` from `y` over any field `F` (`[Nonempty V]`) (after [KarchmerWigderson1993], [Gal2001],
[Jukna2012], Chapter 8). -/
theorem exists_linearFusionCover_iff_exists_monotoneSpanProgram
    {F Party U V : Type*} [Field F] [Fintype Party] [Fintype V] [Nonempty V]
    (x : U → Finset Party) (y : V → Finset Party) (s : ℕ) :
    (∃ c : LinearFusionCover (F := F) x y, c.size ≤ s) ↔
      ∃ P : MonotoneSpanProgram F Party,
        P.size ≤ s ∧ (∀ u, P.Accepts (x u)) ∧ (∀ v, ¬ P.Accepts (y v)) := by
  classical
  constructor
  · rintro ⟨c, hcs⟩
    let v₀ : V := Classical.arbitrary V
    obtain ⟨tailDim, e, he0⟩ := exists_equiv_fin_succ_zero v₀
    let idx (i : Party) : Finset (Fin c.size) :=
      Finset.univ.filter fun k => (c.atoms k).party = i
    let ek (i : Party) : Fin (idx i).card ≃ ↥(idx i) :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe (idx i))).symm
    let Φ (b : V → F) : Fin (tailDim + 1) → F :=
      fun j => if j = 0 then b v₀ else b (e j) - b v₀
    let P : MonotoneSpanProgram F Party :=
      { tailDim := tailDim
        rowDim := fun i => (idx i).card
        matrix := fun i => Matrix.of fun r j => Φ (c.atoms (ek i r).val).vec j }
    have hPsize : P.size = c.size := by
      have hpart : ∑ i : Party, (idx i).card = (Finset.univ : Finset (Fin c.size)).card := by
        simpa [idx] using
          (Finset.card_eq_sum_card_fiberwise (f := fun k : Fin c.size => (c.atoms k).party)
            (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
      simpa [size, P] using hpart
    refine ⟨P, hPsize.le.trans hcs, fun u => ?_, fun v => ?_⟩
    · have hmem := one_mem_span_of_linearFusionCover c u
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨coeff, hcoeff⟩ := hmem
      rw [P.accepts_iff_exists_vecMul]
      let gcoeff (k : Fin c.size) : F :=
        if hk : (c.atoms k).party ∈ x u then coeff ⟨k, hk⟩ else 0
      refine ⟨fun i r => gcoeff (ek i.val r).val, ?_⟩
      have hraw (v : V) :
          (∑ i : ↥(x u), ∑ r : Fin (P.rowDim i.val),
            gcoeff (ek i.val r).val * (c.atoms (ek i.val r).val).vec v) = 1 := by
        have hinner (i : ↥(x u)) :
            (∑ r : Fin (P.rowDim i.val),
              gcoeff (ek i.val r).val * (c.atoms (ek i.val r).val).vec v) =
            ∑ k ∈ idx i.val, gcoeff k * (c.atoms k).vec v := by
          rw [Fintype.sum_equiv (ek i.val) _ (fun q : ↥(idx i.val) =>
              gcoeff q.val * (c.atoms q.val).vec v) (fun _ => rfl)]
          exact Finset.sum_coe_sort (idx i.val) (fun k => gcoeff k * (c.atoms k).vec v)
        have hbiU : (x u).biUnion idx = Finset.univ.filter fun k : Fin c.size =>
            (c.atoms k).party ∈ x u := by
          ext k
          simp [idx]
        have hdisj : ((x u : Set Party)).PairwiseDisjoint idx := by
          intro i _ j _ hij
          refine Finset.disjoint_left.mpr fun k hki hkj => hij ?_
          exact (Finset.mem_filter.mp hki).2.symm.trans (Finset.mem_filter.mp hkj).2
        have hsum_bi :
            (∑ i : ↥(x u), ∑ r : Fin (P.rowDim i.val),
              gcoeff (ek i.val r).val * (c.atoms (ek i.val r).val).vec v) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin c.size => (c.atoms k).party ∈ x u),
              gcoeff k * (c.atoms k).vec v := by
          calc (∑ i : ↥(x u), ∑ r : Fin (P.rowDim i.val),
                  gcoeff (ek i.val r).val * (c.atoms (ek i.val r).val).vec v)
              = ∑ i : ↥(x u), ∑ k ∈ idx i.val, gcoeff k * (c.atoms k).vec v :=
                Finset.sum_congr rfl fun i _ => hinner i
            _ = ∑ i ∈ x u, ∑ k ∈ idx i, gcoeff k * (c.atoms k).vec v :=
                Finset.sum_coe_sort (x u) (fun i => ∑ k ∈ idx i, gcoeff k * (c.atoms k).vec v)
            _ = ∑ k ∈ (x u).biUnion idx, gcoeff k * (c.atoms k).vec v :=
                (Finset.sum_biUnion hdisj).symm
            _ = ∑ k ∈ Finset.univ.filter (fun k : Fin c.size => (c.atoms k).party ∈ x u),
                  gcoeff k * (c.atoms k).vec v := by rw [hbiU]
        rw [hsum_bi, ← Finset.sum_attach]
        have hsum_sub :
            (∑ k ∈ (Finset.univ.filter fun k : Fin c.size => (c.atoms k).party ∈ x u).attach,
              gcoeff k.val * (c.atoms k.val).vec v) =
            ∑ q : {k : Fin c.size // (c.atoms k).party ∈ x u},
              coeff q * (c.atoms q.val).vec v := by
          refine Finset.sum_bij (fun k _ => ⟨k.val, (Finset.mem_filter.mp k.property).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
            (fun q _ => ⟨⟨q.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.property⟩⟩,
              Finset.mem_attach _ _, rfl⟩)
            (fun k _ => by
              have hk : (c.atoms k.val).party ∈ x u := (Finset.mem_filter.mp k.property).2
              simp [gcoeff, hk])
        rw [hsum_sub]
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcoeff v
      ext j
      simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, P, Matrix.of_apply, Φ, target,
        Pi.single_apply]
      by_cases hj : j = 0
      · subst hj
        simpa using hraw v₀
      · simp only [hj, ↓reduceIte, mul_sub, Finset.sum_sub_distrib]
        rw [hraw (e j), hraw v₀, sub_self]
    · let jv : Fin (tailDim + 1) := e.symm v
      let nv : Fin (tailDim + 1) → F :=
        if jv = 0 then Pi.single 0 1 else Pi.single 0 1 + Pi.single jv 1
      have hnv0 : nv 0 = 1 := by
        by_cases hj : jv = 0
        · simp [nv, hj]
        · simp only [nv, hj, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hj),
            add_zero, ↓reduceIte]
      refine P.not_accepts_of_exists_nullVector nv hnv0 (fun i hi => ?_)
      ext r
      have hparty : (c.atoms (ek i r).val).party = i :=
        (Finset.mem_filter.mp (ek i r).property).2
      have hzero : (c.atoms (ek i r).val).vec v = 0 :=
        c.supported (ek i r).val v (by rw [hparty]; exact hi)
      by_cases hj : jv = 0
      · have hv_eq : v = v₀ := by
          have := congrArg e hj
          simpa [jv, he0] using this
        simp only [Matrix.mulVec, dotProduct, nv, hj, ↓reduceIte, mul_ite, mul_one, mul_zero,
          Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, P, Matrix.of_apply, Φ,
          Pi.zero_apply]
        simpa [hv_eq] using hzero
      · have hejv : e jv = v := e.apply_symm_apply v
        simp only [Matrix.mulVec, dotProduct, nv, hj, ↓reduceIte, Pi.add_apply, mul_add,
          Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, P, Matrix.of_apply, Φ, Pi.zero_apply]
        rw [hejv, add_sub_cancel, hzero]
  · rintro ⟨P, hPs, hx, hy⟩
    choose kv hkv0 hkv_null using fun v => P.exists_nullVector_of_not_accepts (hy v)
    let ι := (i : Party) × Fin (P.rowDim i)
    have hcard : Fintype.card ι = P.size := by
      simp [ι, size]
    let eι : Fin P.size ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨{
      size := P.size
      atoms := fun k =>
        let p := eι k
        ⟨p.fst, fun v => Matrix.mulVec (P.matrix p.fst) (kv v) p.snd⟩
      supported := fun k v hv => by
        dsimp only
        rw [hkv_null v (eι k).fst hv, Pi.zero_apply]
      defeats := fun w => by
        obtain ⟨coeff, hcoeff⟩ := (P.accepts_iff_exists_vecMul (x w.posIdx)).mp (hx w.posIdx)
        have hsum_one :
            (∑ i : ↥(x w.posIdx), ∑ r : Fin (P.rowDim i.val),
              coeff i r *
                dotProduct (fun v => Matrix.mulVec (P.matrix i.val) (kv v) r)
                  w.functional) = 1 := by
          have hswap :
              (∑ i : ↥(x w.posIdx), ∑ r : Fin (P.rowDim i.val),
                coeff i r *
                  dotProduct (fun v => Matrix.mulVec (P.matrix i.val) (kv v) r) w.functional) =
              ∑ v : V,
                dotProduct (∑ i : ↥(x w.posIdx), Matrix.vecMul (coeff i) (P.matrix i.val))
                  (kv v) * w.functional v := by
            have hrhs (v : V) :
                dotProduct (∑ i : ↥(x w.posIdx), Matrix.vecMul (coeff i) (P.matrix i.val)) (kv v) *
                    w.functional v =
                  ∑ i : ↥(x w.posIdx), ∑ r : Fin (P.rowDim i.val),
                    coeff i r * (Matrix.mulVec (P.matrix i.val) (kv v) r * w.functional v) := by
              rw [sum_dotProduct, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Matrix.dotProduct_mulVec, dotProduct, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => by ring
            simp_rw [hrhs]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [dotProduct, Finset.mul_sum]
          rw [hswap, hcoeff]
          have hdot : ∀ v : V, dotProduct P.target (kv v) = 1 := fun v => by
            rw [target, single_one_dotProduct, hkv0 v]
          simp only [hdot, one_mul, w.sum_eq_one]
        have hne :
            (∑ i : ↥(x w.posIdx), ∑ r : Fin (P.rowDim i.val),
              coeff i r *
                dotProduct (fun v => Matrix.mulVec (P.matrix i.val) (kv v) r)
                  w.functional) ≠ 0 := by
          rw [hsum_one]
          exact one_ne_zero
        obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
        have heq : eι (eι.symm ⟨i.val, r⟩) = ⟨i.val, r⟩ := eι.apply_symm_apply ⟨i.val, r⟩
        refine ⟨eι.symm ⟨i.val, r⟩, ?_, ?_⟩
        · dsimp only
          rw [heq]
          exact i.property
        · dsimp only
          rw [heq]
          exact right_ne_zero_of_mul hr
    }, hPs⟩

/-- Subspace-join interpretation of supported linear-fusion atoms in `U → Submodule F (V → F)`:
`.add` joins subspaces pointwise (`⊔`) and `.term a` maps `u` to `span {a.vec}` when
`a.party ∈ x u` and `⊥` otherwise. -/
@[expose] noncomputable def spanFusionInterpretation {F Party U V : Type*} [Field F]
    (x : U → Finset Party) (y : V → Finset Party) :
    Interpretation (SumOfTerms.signature (SupportedLinearFusionAtom (F := F) y))
      (U → Submodule F (V → F))
  | .add, args => fun u => args 0 u ⊔ args 1 u
  | .term a, _ => fun u =>
      letI := Classical.propDecidable
      if a.party ∈ x u then Submodule.span F {a.vec} else ⊥

/-- Candidate invariant associated with a linear-fusion witness `w`: every vector in the subspace
assigned to `w.posIdx` is orthogonal to `w.functional`. -/
@[expose] def linearFusionInvariant {F U V : Type*} [Field F] [Fintype V]
    (w : LinearFusionWitness F U V) (S : U → Submodule F (V → F)) : Prop :=
  ∀ b ∈ S w.posIdx, dotProduct b w.functional = 0

/-- Every subspace-join (`.add`) gate preserves every `linearFusionInvariant` with zero failures. -/
theorem preserves_spanFusionInterpretation_add {F Party U V : Type*} [Field F] [Fintype V]
    (x : U → Finset Party) (y : V → Finset Party)
    (args : Fin 2 → U → Submodule F (V → F)) (w : LinearFusionWitness F U V) :
    (Fusion.Atom.mk (SumOfTerms.Op.add) args).Preserves
      (spanFusionInterpretation (F := F) x y) (linearFusionInvariant w) := by
  intro hargs b hb
  rcases Submodule.mem_sup.mp hb with ⟨b₀, hb₀, b₁, hb₁, rfl⟩
  rw [add_dotProduct, hargs 0 b₀ hb₀, hargs 1 b₁ hb₁, add_zero]

/-- A dictionary gate `.term a` fails to preserve `linearFusionInvariant w` if and only if
`a.toLinearFusionAtom.Defeats x w`. -/
theorem not_preserves_spanFusionInterpretation_term_iff {F Party U V : Type*} [Field F] [Fintype V]
    (x : U → Finset Party) (y : V → Finset Party)
    (a : SupportedLinearFusionAtom (F := F) y) (args : Fin 0 → U → Submodule F (V → F))
    (w : LinearFusionWitness F U V) :
    ¬ (Fusion.Atom.mk (SumOfTerms.Op.term a) args).Preserves
        (spanFusionInterpretation (F := F) x y) (linearFusionInvariant w) ↔
      a.toLinearFusionAtom.Defeats x w := by
  classical
  simp only [Fusion.Atom.Preserves, spanFusionInterpretation, linearFusionInvariant,
    LinearFusionAtom.Defeats, not_forall]
  constructor
  · rintro ⟨-, b, hb, hne⟩
    by_cases hp : a.party ∈ x w.posIdx
    · refine ⟨hp, fun hzero => hne ?_⟩
      simp only [hp, ↓reduceIte, Submodule.mem_span_singleton] at hb
      rcases hb with ⟨c, rfl⟩
      rw [smul_dotProduct, hzero, smul_zero]
    · simp only [hp, ↓reduceIte, Submodule.mem_bot] at hb
      subst hb
      exact absurd (zero_dotProduct w.functional) hne
  · rintro ⟨hp, hne⟩
    refine ⟨fun i => Fin.elim0 i, a.vec, ?_, hne⟩
    simp only [hp, ↓reduceIte]
    exact Submodule.subset_span (Set.mem_singleton a.vec)

/-- Direct conversion of a `LinearFusionCover` into a `Fusion.Cover` of identical size and
dictionary cost `SumOfTerms.termCost`. -/
def LinearFusionCover.toFusionCover {F Party U V : Type*} [Field F] [Fintype V]
    {x : U → Finset Party} {y : V → Finset Party} (c : LinearFusionCover (F := F) x y) :
    Fusion.Cover (spanFusionInterpretation (F := F) x y)
      (linearFusionInvariant (F := F) (U := U)) where
  size := c.size
  atoms k := ⟨.term ⟨c.atoms k, c.supported k⟩, Fin.elim0⟩
  isCover w h := by
    obtain ⟨k, hk_mem, hk_ne⟩ := c.defeats w
    exact (not_preserves_spanFusionInterpretation_term_iff x y ⟨c.atoms k, c.supported k⟩
      Fin.elim0 w).mpr ⟨hk_mem, hk_ne⟩ (h k)

@[simp]
theorem LinearFusionCover.cost_toFusionCover {F Party U V : Type*} [Field F] [Fintype V]
    {x : U → Finset Party} {y : V → Finset Party} (c : LinearFusionCover (F := F) x y) :
    c.toFusionCover.cost SumOfTerms.termCost = c.size := by
  rw [Fusion.Cover.cost]
  simp only [LinearFusionCover.toFusionCover, SumOfTerms.termCost, SumOfTerms.dictionaryCost_term,
    Finset.sum_const, smul_eq_mul, mul_one]
  exact Finset.card_fin c.size

/-- Converse extraction: every `Fusion.Cover` for `spanFusionInterpretation x y` yields a
`LinearFusionCover x y` whose size equals its dictionary cost `fc.cost SumOfTerms.termCost`
(since `.add` gates never defeat any `linearFusionInvariant`). -/
theorem exists_linearFusionCover_of_fusionCover {F Party U V : Type*} [Field F] [Fintype V]
    {x : U → Finset Party} {y : V → Finset Party}
    (fc : Fusion.Cover (spanFusionInterpretation (F := F) x y)
      (linearFusionInvariant (F := F) (U := U))) :
    ∃ c : LinearFusionCover (F := F) x y, c.size = fc.cost SumOfTerms.termCost := by
  classical
  let isTerm (k : Fin fc.size) : Bool :=
    match (fc.atoms k).op with
    | .add => false
    | .term _ => true
  let termIdx : Finset (Fin fc.size) := Finset.univ.filter fun k => isTerm k = true
  have hcard : termIdx.card = fc.cost SumOfTerms.termCost := by
    rw [Fusion.Cover.cost, Finset.card_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases h : (fc.atoms k).op <;> simp [isTerm, h, SumOfTerms.termCost]
  let et : Fin termIdx.card ≃ ↥termIdx :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe termIdx)).symm
  let getAtom (k : ↥termIdx) : SupportedLinearFusionAtom (F := F) y :=
    match h : (fc.atoms k.val).op with
    | .term a => a
    | .add => False.elim (by
        have hk := (Finset.mem_filter.mp k.property).2
        simp [isTerm, h] at hk)
  refine ⟨{
    size := termIdx.card
    atoms := fun j => (getAtom (et j)).toLinearFusionAtom
    supported := fun j v hv => (getAtom (et j)).supported v hv
    defeats := fun w => by
      have hnot := fc.isCover w
      rw [not_forall] at hnot
      obtain ⟨k, hk⟩ := hnot
      cases hop : (fc.atoms k).op with
      | add =>
        exfalso
        refine hk ?_
        rcases hat : fc.atoms k with ⟨op, args⟩
        simp only [hat] at hop
        subst hop
        exact preserves_spanFusionInterpretation_add x y args w
      | term a =>
        have hk_mem : k ∈ termIdx :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [isTerm, hop]⟩
        have hget : getAtom ⟨k, hk_mem⟩ = a := by
          dsimp only [getAtom]
          split
          · rename_i a' ha'
            rw [hop] at ha'
            exact SumOfTerms.Op.term.inj ha'.symm
          · rename_i hadd
            rw [hop] at hadd
            cases hadd
        have hfail : ¬ (Fusion.Atom.mk (SumOfTerms.Op.term a) Fin.elim0).Preserves
            (spanFusionInterpretation (F := F) x y) (linearFusionInvariant w) := by
          intro hp
          refine hk ?_
          have hatom : fc.atoms k = ⟨.term a, Fin.elim0⟩ := by
            cases ha : fc.atoms k with
            | mk op args =>
              simp only [ha] at hop
              subst hop
              congr 1
              ext i
              exact Fin.elim0 i
          rwa [hatom]
        obtain ⟨hmem, hne⟩ :=
          (not_preserves_spanFusionInterpretation_term_iff x y a Fin.elim0 w).mp hfail
        refine ⟨et.symm ⟨k, hk_mem⟩, ?_, ?_⟩
        · simpa [hget] using hmem
        · simpa [hget] using hne
  }, hcard⟩

/-- Exact three-way characterization: `Fusion.coverComplexity` for `spanFusionInterpretation x y`
with `SumOfTerms.termCost` is at most `s` if and only if a `MonotoneSpanProgram` of size `≤ s`
separates `x` from `y`. -/
theorem coverComplexity_spanFusion_le_iff_exists_monotoneSpanProgram
    {F Party U V : Type*} [Field F] [Fintype Party] [Fintype V] [Nonempty V]
    (x : U → Finset Party) (y : V → Finset Party) (s : ℕ) :
    Fusion.coverComplexity (spanFusionInterpretation (F := F) x y)
        (linearFusionInvariant (F := F) (U := U)) SumOfTerms.termCost ≤ (s : ℕ∞) ↔
      ∃ P : MonotoneSpanProgram F Party,
        P.size ≤ s ∧ (∀ u, P.Accepts (x u)) ∧ (∀ v, ¬ P.Accepts (y v)) := by
  rw [← exists_linearFusionCover_iff_exists_monotoneSpanProgram x y s]
  constructor
  · intro hle
    by_contra hnone
    have hgt : ∀ fc : Fusion.Cover (spanFusionInterpretation (F := F) x y)
        (linearFusionInvariant (F := F) (U := U)),
        ((s + 1 : ℕ) : ℕ∞) ≤ (fc.cost SumOfTerms.termCost : ℕ∞) := by
      intro fc
      obtain ⟨c, hc⟩ := exists_linearFusionCover_of_fusionCover fc
      have hlt : s < c.size := not_le.mp fun hcs => hnone ⟨c, hcs⟩
      rw [← hc]
      exact_mod_cast hlt
    have hge : ((s + 1 : ℕ) : ℕ∞) ≤
        Fusion.coverComplexity (spanFusionInterpretation (F := F) x y)
          (linearFusionInvariant (F := F) (U := U)) SumOfTerms.termCost :=
      Fusion.le_coverComplexity_iff.mpr hgt
    have hbad : ((s + 1 : ℕ) : ℕ∞) ≤ (s : ℕ∞) := hge.trans hle
    have hbad' : s + 1 ≤ s := by exact_mod_cast hbad
    omega
  · rintro ⟨c, hcs⟩
    exact (Fusion.coverComplexity_le c.toFusionCover SumOfTerms.termCost).trans
      (by rw [c.cost_toFusionCover]; exact_mod_cast hcs)

end LinearFusion

/-! ### Section 2: All-field single-witness linear-fusion fixed-distribution counting barrier -/

section SingleWitnessBarrier

/-- All-field fixed-distribution counting barrier for single-witness linear fusion (even for
monotone functions): sampling `i ~ Unif(Party)` and `b ~ Unif(V → S)` for any finite `S : Finset F`
with `2 ≤ S.card` defeats every `LinearFusionWitness` with probability at least
`(S.card - 1) / (S.card * Fintype.card Party)`. -/
theorem le_linearAtomSample_expect_finset
    {F Party U V : Type*} [Field F] [DecidableEq F] [Fintype Party] [DecidableEq Party]
    [Nonempty Party] [Fintype V] [DecidableEq V]
    (x : U → Finset Party) (y : V → Finset Party)
    (hsep : ∀ u v, ∃ i, i ∈ x u ∧ i ∉ y v)
    (S : Finset F) (hS : 2 ≤ S.card) (w : LinearFusionWitness F U V) :
    ((S.card - 1 : ℝ) / ((S.card : ℝ) * (Fintype.card Party : ℝ))) ≤
      𝔼 i : Party, 𝔼 b : V → S,
        if i ∈ x w.posIdx ∧
            dotProduct (fun v => if i ∉ y v then (b v).val else 0) w.functional ≠ 0
          then (1 : ℝ) else 0 := by
  have hsum_ne : ∑ v : V, w.functional v ≠ 0 := by
    rw [w.sum_eq_one]
    exact one_ne_zero
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  obtain ⟨i₀, hi₀x, hi₀y⟩ := hsep w.posIdx v₀
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  have hPpos : (0 : ℝ) < Fintype.card Party := by exact_mod_cast Fintype.card_pos (α := Party)
  have hSne : Nonempty ↥S := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ⟨⟨a, ha⟩⟩
  let g (i : Party) (b : V → S) : ℝ :=
    if i ∈ x w.posIdx ∧
        dotProduct (fun v => if i ∉ y v then (b v).val else 0) w.functional ≠ 0
      then 1 else 0
  have hg_nonneg (i : Party) (b : V → S) : 0 ≤ g i b := by
    dsimp only [g]
    split_ifs <;> norm_num
  have hsingle_party :
      (𝔼 b : V → S, g i₀ b) / (Fintype.card Party : ℝ) ≤ 𝔼 i : Party, 𝔼 b : V → S, g i b := by
    rw [Fintype.expect_eq_sum_div_card (f := fun i : Party => 𝔼 b : V → S, g i b)]
    refine div_le_div_of_nonneg_right ?_ hPpos.le
    exact Finset.single_le_sum (f := fun i : Party => 𝔼 b : V → S, g i b)
      (fun i _ => Finset.expect_nonneg fun b _ => hg_nonneg i b) (Finset.mem_univ i₀)
  let splitEquiv : (V → S) ≃ ↥S × ({v : V // v ≠ v₀} → ↥S) :=
    { toFun := fun b => (b v₀, fun v => b v.val)
      invFun := fun p v => if hv : v = v₀ then p.fst else p.snd ⟨v, hv⟩
      left_inv := fun b => by
        funext v
        by_cases hv : v = v₀
        · subst hv; simp
        · simp [hv]
      right_inv := fun ⟨c, rest⟩ => by
        refine Prod.ext (by simp) ?_
        funext ⟨v, hv⟩
        simp [hv] }
  have hfiber (rest : {v : V // v ≠ v₀} → ↥S) :
      ((S.card - 1 : ℝ) / (S.card : ℝ)) ≤ 𝔼 c : ↥S, g i₀ (splitEquiv.symm (c, rest)) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe]
    refine div_le_div_of_nonneg_right ?_ hSpos.le
    let tailSum : F :=
      ∑ v ∈ Finset.univ.erase v₀,
        (if i₀ ∉ y v then (splitEquiv.symm (Classical.arbitrary ↥S, rest) v).val else 0) *
          w.functional v
    have hdot_eq (c : ↥S) :
        dotProduct (fun v => if i₀ ∉ y v then (splitEquiv.symm (c, rest) v).val else 0)
          w.functional = c.val * w.functional v₀ + tailSum := by
      unfold dotProduct
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
      congr 1
      · simp [splitEquiv, hi₀y]
      · refine Finset.sum_congr rfl fun v hv => ?_
        have hne : v ≠ v₀ := Finset.ne_of_mem_erase hv
        simp [splitEquiv, hne]
    let bad : Finset ↥S := Finset.univ.filter fun c =>
      dotProduct (fun v => if i₀ ∉ y v then (splitEquiv.symm (c, rest) v).val else 0)
        w.functional = 0
    have hbad_le : bad.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ => ?_
      have h1 := (Finset.mem_filter.mp hc₁).2
      have h2 := (Finset.mem_filter.mp hc₂).2
      rw [hdot_eq c₁] at h1
      rw [hdot_eq c₂] at h2
      have hmul : (c₁.val - c₂.val) * w.functional v₀ = 0 := by
        calc (c₁.val - c₂.val) * w.functional v₀
            = (c₁.val * w.functional v₀ + tailSum) - (c₂.val * w.functional v₀ + tailSum) := by
              ring
          _ = 0 := by rw [h1, h2, sub_self]
      have hsub : c₁.val - c₂.val = 0 := (mul_eq_zero.mp hmul).resolve_right hv₀
      exact Subtype.ext (sub_eq_zero.mp hsub)
    let good : Finset ↥S := Finset.univ.filter fun c =>
      dotProduct (fun v => if i₀ ∉ y v then (splitEquiv.symm (c, rest) v).val else 0)
        w.functional ≠ 0
    have hsum_good : ∑ c : ↥S, g i₀ (splitEquiv.symm (c, rest)) = (good.card : ℝ) := by
      have hcard_eq :
          (∑ c : ↥S, g i₀ (splitEquiv.symm (c, rest))) = ∑ _c ∈ good, (1 : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [g, hi₀x, true_and]
      rw [hcard_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hdisj : Disjoint good bad := by
      refine Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    have hunion : good ∪ bad = Finset.univ := by
      ext c
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, good,
        bad]
      exact ne_or_eq _ 0
    have htot : good.card + bad.card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_coe]
    rw [hsum_good]
    have hnat : S.card - 1 ≤ good.card := by omega
    have hcast : ((S.card - 1 : ℕ) : ℝ) ≤ (good.card : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one] at hcast
  have hinner : ((S.card - 1 : ℝ) / (S.card : ℝ)) ≤ 𝔼 b : V → S, g i₀ b := by
    have heq :
        (𝔼 b : V → S, g i₀ b) =
          𝔼 rest : ({v : V // v ≠ v₀} → ↥S), 𝔼 c : ↥S, g i₀ (splitEquiv.symm (c, rest)) := by
      rw [Fintype.expect_eq_sum_div_card (f := fun b : V → S => g i₀ b),
        Fintype.expect_eq_sum_div_card (f := fun rest : {v : V // v ≠ v₀} → ↥S =>
          𝔼 c : ↥S, g i₀ (splitEquiv.symm (c, rest)))]
      have hsum :
          (∑ b : V → S, g i₀ b) =
            ∑ rest : ({v : V // v ≠ v₀} → ↥S), ∑ c : ↥S, g i₀ (splitEquiv.symm (c, rest)) := by
        rw [Fintype.sum_equiv splitEquiv _ (fun p => g i₀ (splitEquiv.symm p))
          (fun b => by simp)]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hcard :
          Fintype.card (V → S) =
            Fintype.card ↥S * Fintype.card ({v : V // v ≠ v₀} → ↥S) := by
        rw [Fintype.card_congr splitEquiv, Fintype.card_prod]
      simp_rw [Fintype.expect_eq_sum_div_card (f := fun c : ↥S => g i₀ (splitEquiv.symm (c, _)))]
      rw [← Finset.sum_div, div_div, ← Nat.cast_mul, ← hcard, hsum]
    rw [heq]
    have hne_rest : (Finset.univ : Finset ({v : V // v ≠ v₀} → ↥S)).Nonempty :=
      ⟨fun _ => Classical.arbitrary ↥S, Finset.mem_univ _⟩
    have hle := Finset.expect_le_expect (s := Finset.univ)
      (f := fun _ : {v : V // v ≠ v₀} → ↥S => ((S.card - 1 : ℝ) / (S.card : ℝ)))
      (g := fun rest => 𝔼 c : ↥S, g i₀ (splitEquiv.symm (c, rest)))
      (fun rest _ => hfiber rest)
    simpa [Finset.expect_const hne_rest] using hle
  calc ((S.card - 1 : ℝ) / ((S.card : ℝ) * (Fintype.card Party : ℝ)))
      = ((S.card - 1 : ℝ) / (S.card : ℝ)) / (Fintype.card Party : ℝ) := by rw [div_div]
    _ ≤ (𝔼 b : V → S, g i₀ b) / (Fintype.card Party : ℝ) :=
        div_le_div_of_nonneg_right hinner hPpos.le
    _ ≤ 𝔼 i : Party, 𝔼 b : V → S, g i b := hsingle_party

/-- Weighted double counting for single-witness linear fusion over any finite value set `S` with
`2 ≤ S.card`: some valid supported atom covers at least `(S.card - 1) / (S.card * |Party|)` of the
total witness weight. -/
theorem exists_linearAtom_weight_ge_finset
    {F Party U V W : Type*} [Field F] [Fintype Party] [Nonempty Party]
    [Fintype V] [Fintype W]
    (x : U → Finset Party) (y : V → Finset Party)
    (hsep : ∀ u v, ∃ i, i ∈ x u ∧ i ∉ y v)
    (S : Finset F) (hS : 2 ≤ S.card)
    (wit : W → LinearFusionWitness F U V) (μ : W → ℝ) (hμ : ∀ j, 0 ≤ μ j) :
    ∃ a : LinearFusionAtom F Party V,
      (∀ v, a.party ∈ y v → a.vec v = 0) ∧
      ((S.card - 1 : ℝ) / ((S.card : ℝ) * (Fintype.card Party : ℝ))) * (∑ j, μ j) ≤
        ∑ j, μ j *
          (letI := Classical.propDecidable
           if a.Defeats x (wit j) then (1 : ℝ) else 0) := by
  classical
  have hSne : Nonempty ↥S := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ⟨⟨a, ha⟩⟩
  have hpiNe : (Finset.univ : Finset (V → ↥S)).Nonempty :=
    ⟨fun _ => Classical.arbitrary ↥S, Finset.mem_univ _⟩
  let hit (i : Party) (b : V → ↥S) (j : W) : ℝ :=
    if i ∈ x (wit j).posIdx ∧
        dotProduct (fun v => if i ∉ y v then (b v).val else 0) (wit j).functional ≠ 0
      then 1 else 0
  have he :
      ((S.card - 1 : ℝ) / ((S.card : ℝ) * (Fintype.card Party : ℝ))) * (∑ j, μ j) ≤
        𝔼 i : Party, 𝔼 b : V → ↥S, ∑ j : W, μ j * hit i b j := by
    simp_rw [Finset.expect_sum_comm, ← Finset.mul_expect, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_comm _ (μ j)]
    exact mul_le_mul_of_nonneg_left
      (le_linearAtomSample_expect_finset x y hsep S hS (wit j)) (hμ j)
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty he
  obtain ⟨b, -, hb⟩ := Finset.exists_le_of_le_expect hpiNe hi
  refine ⟨⟨i, fun v => if i ∉ y v then (b v).val else 0⟩, fun v hv => by simp [hv], ?_⟩
  simpa [hit, LinearFusionAtom.Defeats] using hb

/-- Finite-subset fixed-distribution counting bound for single-witness linear fusion: over any
field `F` and any `S : Finset F` with `2 ≤ S.card`, the reciprocal capacity is bounded above by
`(S.card / (S.card - 1)) * Fintype.card Party`. -/
theorem fixedDistribution_linearFusion_counting_bound_finset
    {F Party U V W : Type*} [Field F] [Fintype Party] [Nonempty Party]
    [Fintype V] [Fintype W]
    (x : U → Finset Party) (y : V → Finset Party)
    (hsep : ∀ u v, ∃ i, i ∈ x u ∧ i ∉ y v)
    (S : Finset F) (hS : 2 ≤ S.card)
    (wit : W → LinearFusionWitness F U V) (μ : W → ℝ)
    (hμ : ∀ j, 0 ≤ μ j) (hprob : ∑ j, μ j = 1) {d : ℝ}
    (hd : ∀ a : LinearFusionAtom F Party V, (∀ v, a.party ∈ y v → a.vec v = 0) →
      ∑ j, μ j *
        (letI := Classical.propDecidable
         if a.Defeats x (wit j) then (1 : ℝ) else 0) ≤ d) :
    0 < d ∧ 1 / d ≤ ((S.card : ℝ) / (S.card - 1 : ℝ)) * (Fintype.card Party : ℝ) := by
  obtain ⟨a, hsupp, ha⟩ := exists_linearAtom_weight_ge_finset x y hsep S hS wit μ hμ
  rw [hprob, mul_one] at ha
  have hle : ((S.card - 1 : ℝ) / ((S.card : ℝ) * (Fintype.card Party : ℝ))) ≤ d :=
    ha.trans (hd a hsupp)
  have hS1 : (0 : ℝ) < S.card - 1 := by
    have : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
    linarith
  have hSpos : (0 : ℝ) < S.card := by linarith
  have hPpos : (0 : ℝ) < Fintype.card Party := by exact_mod_cast Fintype.card_pos (α := Party)
  have hdpos : 0 < d := lt_of_lt_of_le (by positivity) hle
  refine ⟨hdpos, (div_le_iff₀ hdpos).mpr ?_⟩
  have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (S.card : ℝ) * (Fintype.card Party : ℝ))).mp
    hle
  have hdiv : 1 ≤ ((S.card : ℝ) / (S.card - 1 : ℝ)) * (Fintype.card Party : ℝ) * d := by
    have h1 : (S.card - 1 : ℝ) ≤ (S.card : ℝ) * (Fintype.card Party : ℝ) * d := by linarith
    have h2 := div_le_div_of_nonneg_right h1 hS1.le
    rw [div_self hS1.ne'] at h2
    calc (1 : ℝ) ≤ (S.card : ℝ) * (Fintype.card Party : ℝ) * d / (S.card - 1 : ℝ) := h2
      _ = (S.card : ℝ) / (S.card - 1 : ℝ) * (Fintype.card Party : ℝ) * d := by ring
  exact hdiv

/-- Universal all-field fixed-distribution counting barrier (`≤ 2 * n`, requiring no `[Fintype F]`):
choosing `S = {0, 1}` caps any single-witness linear-fusion reciprocal capacity at
`2 * Fintype.card Party` over every field `F`, even for monotone functions. -/
theorem fixedDistribution_linearFusion_counting_bound
    {F Party U V W : Type*} [Field F] [Fintype Party] [Nonempty Party]
    [Fintype V] [Fintype W]
    (x : U → Finset Party) (y : V → Finset Party)
    (hsep : ∀ u v, ∃ i, i ∈ x u ∧ i ∉ y v)
    (wit : W → LinearFusionWitness F U V) (μ : W → ℝ)
    (hμ : ∀ j, 0 ≤ μ j) (hprob : ∑ j, μ j = 1) {d : ℝ}
    (hd : ∀ a : LinearFusionAtom F Party V, (∀ v, a.party ∈ y v → a.vec v = 0) →
      ∑ j, μ j *
        (letI := Classical.propDecidable
         if a.Defeats x (wit j) then (1 : ℝ) else 0) ≤ d) :
    0 < d ∧ 1 / d ≤ 2 * (Fintype.card Party : ℝ) := by
  classical
  let S : Finset F := {0, 1}
  have hS : S.card = 2 := Finset.card_pair zero_ne_one
  have hb := fixedDistribution_linearFusion_counting_bound_finset x y hsep S hS.ge wit μ hμ hprob
    hd
  refine ⟨hb.1, ?_⟩
  have h2 := hb.2
  rw [hS] at h2
  linarith

/-- Infinite-field fixed-distribution counting barrier (`≤ n`): over any infinite field `F`,
taking arbitrarily large finite subsets `S ⊆ F` forces the single-witness linear-fusion reciprocal
capacity down to at most `Fintype.card Party` (attained on `OR_n`). -/
theorem fixedDistribution_linearFusion_counting_bound_infinite
    {F Party U V W : Type*} [Field F] [Infinite F] [Fintype Party] [Nonempty Party]
    [Fintype V] [Fintype W]
    (x : U → Finset Party) (y : V → Finset Party)
    (hsep : ∀ u v, ∃ i, i ∈ x u ∧ i ∉ y v)
    (wit : W → LinearFusionWitness F U V) (μ : W → ℝ)
    (hμ : ∀ j, 0 ≤ μ j) (hprob : ∑ j, μ j = 1) {d : ℝ}
    (hd : ∀ a : LinearFusionAtom F Party V, (∀ v, a.party ∈ y v → a.vec v = 0) →
      ∑ j, μ j *
        (letI := Classical.propDecidable
         if a.Defeats x (wit j) then (1 : ℝ) else 0) ≤ d) :
    0 < d ∧ 1 / d ≤ (Fintype.card Party : ℝ) := by
  have hbase := fixedDistribution_linearFusion_counting_bound x y hsep wit μ hμ hprob hd
  refine ⟨hbase.1, ?_⟩
  by_contra hgt
  push Not at hgt
  let ε : ℝ := 1 / d - (Fintype.card Party : ℝ)
  have hε : 0 < ε := sub_pos.mpr hgt
  obtain ⟨m, hm⟩ := exists_nat_gt ((Fintype.card Party : ℝ) / ε + 1)
  have hm2 : 2 ≤ max m 2 := le_max_right m 2
  obtain ⟨S, hScard⟩ := Infinite.exists_subset_card_eq F (max m 2)
  have hbd := (fixedDistribution_linearFusion_counting_bound_finset x y hsep S (hScard ▸ hm2)
    wit μ hμ hprob hd).2
  rw [hScard] at hbd
  have hm_cast : (Fintype.card Party : ℝ) / ε + 1 < ((max m 2 : ℕ) : ℝ) :=
    lt_of_lt_of_le hm (by exact_mod_cast le_max_left m 2)
  have hsub_pos : (0 : ℝ) < ((max m 2 : ℕ) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ((max m 2 : ℕ) : ℝ) := by exact_mod_cast hm2
    linarith
  have hratio : ((max m 2 : ℕ) : ℝ) / (((max m 2 : ℕ) : ℝ) - 1) * (Fintype.card Party : ℝ) <
      1 / d := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hsub_pos]
    have hP_lt : (Fintype.card Party : ℝ) < ε * (((max m 2 : ℕ) : ℝ) - 1) := by
      have h1 : (Fintype.card Party : ℝ) / ε < ((max m 2 : ℕ) : ℝ) - 1 := by linarith
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    have hε_eq : ε = 1 / d - (Fintype.card Party : ℝ) := rfl
    nlinarith
  linarith

private theorem two_mul_cube_lt_two_pow_half_quarter {n : ℕ} (hn : 2 ^ 32 ≤ n) :
    2 * (n : ℝ) ^ 3 < (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let t : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have ht_ge : (256 : ℝ) ≤ t := by
    have h1 : ((2 ^ 32 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : ((2 ^ 32 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ t :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : ((2 ^ 32 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = (256 : ℝ) := by
      have heq : ((2 ^ 32 : ℕ) : ℝ) = (256 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [heq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hn_eq : (n : ℝ) = t ^ (4 : ℕ) := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hstep : ∀ k : ℕ, 128 ≤ k → (2 : ℝ) * (2 * ((k : ℝ) + 1)) ^ 12 < (2 : ℝ) ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have hbase : (2 : ℝ) * (2 * ((128 : ℝ) + 1)) ^ 12 < (2 : ℝ) ^ (128 : ℕ) := by norm_num
      simpa using hbase
    | succ m hm ih =>
      have h129 : (129 : ℝ) ≤ (m : ℝ) + 1 := by
        have : (128 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have hfrac : ((m : ℝ) + 2) ^ 12 ≤ 2 * ((m : ℝ) + 1) ^ 12 := by
        have hlin : (129 : ℝ) * ((m : ℝ) + 2) ≤ (130 : ℝ) * ((m : ℝ) + 1) := by linarith
        have hpow : ((129 : ℝ) * ((m : ℝ) + 2)) ^ 12 ≤ ((130 : ℝ) * ((m : ℝ) + 1)) ^ 12 :=
          pow_le_pow_left₀ (by positivity) hlin 12
        rw [mul_pow, mul_pow] at hpow
        have hnum : (130 : ℝ) ^ 12 ≤ 2 * (129 : ℝ) ^ 12 := by norm_num
        have hmul : (130 : ℝ) ^ 12 * ((m : ℝ) + 1) ^ 12 ≤
            (2 * (129 : ℝ) ^ 12) * ((m : ℝ) + 1) ^ 12 :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
        have hcomb : (129 : ℝ) ^ 12 * ((m : ℝ) + 2) ^ 12 ≤
            (129 : ℝ) ^ 12 * (2 * ((m : ℝ) + 1) ^ 12) := by linarith
        exact le_of_mul_le_mul_left hcomb (by positivity)
      calc (2 : ℝ) * (2 * (((m + 1 : ℕ) : ℝ) + 1)) ^ 12
          = (2 : ℝ) * (2 ^ 12 * ((m : ℝ) + 2) ^ 12) := by push_cast; ring
        _ ≤ (2 : ℝ) * (2 ^ 12 * (2 * ((m : ℝ) + 1) ^ 12)) := by
            gcongr
        _ = 2 * ((2 : ℝ) * (2 * ((m : ℝ) + 1)) ^ 12) := by ring
        _ < 2 * (2 : ℝ) ^ m := by linarith
        _ = (2 : ℝ) ^ (m + 1) := by rw [pow_succ']
  let k : ℕ := Nat.floor (t / 2)
  have hk_ge : 128 ≤ k := (Nat.le_floor_iff (by linarith)).mpr (by linarith)
  have ht_lt : t < 2 * ((k : ℝ) + 1) := by
    have := Nat.lt_floor_add_one (t / 2)
    linarith
  have hk_le : (k : ℝ) ≤ (1 / 2 : ℝ) * t := by
    have := Nat.floor_le (by linarith : 0 ≤ t / 2)
    linarith
  calc 2 * (n : ℝ) ^ 3
      = 2 * t ^ 12 := by rw [hn_eq]; ring
    _ < 2 * (2 * ((k : ℝ) + 1)) ^ 12 := by
        gcongr
    _ < (2 : ℝ) ^ k := hstep k hk_ge
    _ = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
    _ ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * t) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le

/-- Formal separation between single-witness linear-fusion counting and bilinear rank-partition
fusion on `GenReachable n` (`EqualityLifting`): for all `n ≥ 2 ^ 32` and every field `K`, every
fixed-distribution single-witness linear-fusion reciprocal capacity for `GenReachable n` is capped
at `2 * n ^ 3`, strictly below the unconditional monotone span program size lower bound
`2 ^ ((1 / 2) * n ^ (1 / 4)) ≤ P.size`. -/
theorem linearFusion_barrier_vs_gen_lowerBound
    {K : Type*} [Field K] {n : ℕ} (hn : 2 ^ 32 ≤ n) :
    (∀ {U V W : Type} [Fintype V] [Fintype W]
      (x : U → Finset (Fin n × Fin n × Fin n))
      (y : V → Finset (Fin n × Fin n × Fin n)),
      (∀ u, GenReachable n (x u)) → (∀ v, ¬ GenReachable n (y v)) →
      ∀ (wit : W → LinearFusionWitness K U V)
        (μ : W → ℝ), (∀ j, 0 ≤ μ j) → (∑ j, μ j = 1) →
      ∀ {d : ℝ},
        (∀ a : LinearFusionAtom K (Fin n × Fin n × Fin n) V,
          (∀ v, a.party ∈ y v → a.vec v = 0) →
          ∑ j, μ j *
            (letI := Classical.propDecidable
             if a.Defeats x (wit j) then (1 : ℝ) else 0) ≤ d) →
        0 < d ∧ 1 / d ≤ 2 * (n : ℝ) ^ 3) ∧
    (2 * (n : ℝ) ^ 3 < (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))) ∧
    (∀ P : MonotoneSpanProgram K (Fin n × Fin n × Fin n),
      (∀ S, P.Accepts S ↔ GenReachable n S) →
      (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤ (P.size : ℝ)) := by
  have hn_pos : 0 < n := by omega
  have : Nonempty (Fin n × Fin n × Fin n) := ⟨(⟨0, hn_pos⟩, ⟨0, hn_pos⟩, ⟨0, hn_pos⟩)⟩
  refine ⟨?_, two_mul_cube_lt_two_pow_half_quarter hn, fun P hP =>
    two_pow_half_rpow_quarter_le_size_gen (by omega) P hP⟩
  intro U V W _ _ x y hx hy wit μ hμ hprob d hd
  have hsep : ∀ u v, ∃ i, i ∈ x u ∧ i ∉ y v := by
    intro u v
    by_contra hno
    push Not at hno
    exact hy v (genReachable_mono n hno (hx u))
  have hbd := fixedDistribution_linearFusion_counting_bound x y hsep wit μ hμ hprob hd
  refine ⟨hbd.1, ?_⟩
  have hcard : (Fintype.card (Fin n × Fin n × Fin n) : ℝ) = (n : ℝ) ^ 3 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    ring
  simpa only [hcard] using hbd.2

end SingleWitnessBarrier

/-! ### Section 3: Two-element field (`|F| = 2` vs `|F| ≥ 3`) gap for `MAJ_3` -/

section Maj3FieldSizeGap

private theorem exists_third_fin3 {j k : Fin 3} (hjk : j ≠ k) :
    ∃ i : Fin 3, i ≠ j ∧ i ≠ k := by
  fin_cases j <;> fin_cases k
  all_goals first
    | exact absurd rfl hjk
    | exact ⟨0, by decide, by decide⟩
    | exact ⟨1, by decide, by decide⟩
    | exact ⟨2, by decide, by decide⟩

private theorem sum_pair_vecMul {F : Type*} [Field F]
    (P : MonotoneSpanProgram F (Fin 3)) (a b : Fin 3) (hab : a ≠ b)
    (w : (p : ↥({a, b} : Finset (Fin 3))) → Fin (P.rowDim p.val) → F) :
    (∑ p : ↥({a, b} : Finset (Fin 3)), Matrix.vecMul (w p) (P.matrix p.val)) =
      Matrix.vecMul (w ⟨a, Finset.mem_insert_self a {b}⟩) (P.matrix a) +
      Matrix.vecMul (w ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩)
        (P.matrix b) := by
  let sa : ↥({a, b} : Finset (Fin 3)) := ⟨a, Finset.mem_insert_self a {b}⟩
  let sb : ↥({a, b} : Finset (Fin 3)) :=
    ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
  have huniv : (Finset.univ : Finset ↥({a, b} : Finset (Fin 3))) = {sa, sb} := by
    ext ⟨p, hp⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff, sa, sb]
    exact (Finset.mem_insert.mp hp).imp id Finset.mem_singleton.mp
  rw [huniv, Finset.sum_pair (fun h => hab (congrArg Subtype.val h))]

private theorem accepts_singleton_of_vecMul {F : Type*} [Field F]
    (P : MonotoneSpanProgram F (Fin 3)) (t : Fin 3) (w : Fin (P.rowDim t) → F)
    (hw : Matrix.vecMul w (P.matrix t) = P.target) :
    P.Accepts ({t} : Finset (Fin 3)) := by
  rw [P.accepts_iff_exists_vecMul]
  refine ⟨fun p r => w (r.cast (congrArg P.rowDim (Finset.mem_singleton.mp p.property))), ?_⟩
  let st : ↥({t} : Finset (Fin 3)) := ⟨t, Finset.mem_singleton_self t⟩
  have huniv : (Finset.univ : Finset ↥({t} : Finset (Fin 3))) = {st} := by
    ext ⟨p, hp⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff, st]
    exact Finset.mem_singleton.mp hp
  rw [huniv, Finset.sum_singleton]
  exact hw

private theorem one_le_rowDim_of_maj3 {F : Type*} [Field F]
    (P : MonotoneSpanProgram F (Fin 3))
    (hP : ∀ s : Finset (Fin 3), P.Accepts s ↔ 2 ≤ s.card) (i : Fin 3) :
    1 ≤ P.rowDim i := by
  by_contra h0
  have hdim : P.rowDim i = 0 := by omega
  obtain ⟨j, hji⟩ : ∃ j : Fin 3, j ≠ i := by
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  have hij_card : ({i, j} : Finset (Fin 3)).card = 2 := Finset.card_pair hji.symm
  have hacc : P.Accepts ({i, j} : Finset (Fin 3)) := (hP {i, j}).mpr (by omega)
  obtain ⟨w, hw⟩ := (P.accepts_iff_exists_vecMul {i, j}).mp hacc
  rw [sum_pair_vecMul P i j hji.symm w] at hw
  have hi0 : Matrix.vecMul (w ⟨i, Finset.mem_insert_self i {j}⟩) (P.matrix i) = 0 := by
    ext c
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hr := r.isLt
    omega
  rw [hi0, zero_add] at hw
  have hacc_j := accepts_singleton_of_vecMul P j _ hw
  have hcard_j : 2 ≤ ({j} : Finset (Fin 3)).card := (hP {j}).mp hacc_j
  simp at hcard_j

private theorem not_both_rowDim_eq_one_maj3 {F : Type*} [Field F]
    (hF : ∀ a : F, a = 0 ∨ a = 1)
    (P : MonotoneSpanProgram F (Fin 3))
    (hP : ∀ s : Finset (Fin 3), P.Accepts s ↔ 2 ≤ s.card)
    {j k : Fin 3} (hjk : j ≠ k) (hj : P.rowDim j = 1) (hk : P.rowDim k = 1) :
    False := by
  obtain ⟨i, hij, hik⟩ := exists_third_fin3 hjk
  let rj : Fin (P.rowDim j) := ⟨0, by omega⟩
  let rk : Fin (P.rowDim k) := ⟨0, by omega⟩
  let vj : Fin (P.tailDim + 1) → F := P.matrix j rj
  let vk : Fin (P.tailDim + 1) → F := P.matrix k rk
  have hnot_sing (t : Fin 3) : ¬ P.Accepts ({t} : Finset (Fin 3)) := by
    intro ht
    have hcard := (hP {t}).mp ht
    simp at hcard
  have hvecMul_dim1 (t : Fin 3) (ht : P.rowDim t = 1) (w : Fin (P.rowDim t) → F) :
      Matrix.vecMul w (P.matrix t) = w ⟨0, by omega⟩ • P.matrix t ⟨0, by omega⟩ := by
    ext c
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · intro r _ hr
      exfalso
      exact hr (Fin.ext (by omega))
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Step 1: `{j, k}` accepts, forcing `vj + vk = P.target`.
  have hacc_jk : P.Accepts ({j, k} : Finset (Fin 3)) :=
    (hP {j, k}).mpr (by rw [Finset.card_pair hjk])
  obtain ⟨wjk, hwjk⟩ := (P.accepts_iff_exists_vecMul {j, k}).mp hacc_jk
  rw [sum_pair_vecMul P j k hjk wjk, hvecMul_dim1 j hj, hvecMul_dim1 k hk] at hwjk
  set aj : F := wjk ⟨j, Finset.mem_insert_self j {k}⟩ rj
  set ak : F := wjk ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩ rk
  have haj : aj = 1 := (hF aj).resolve_left fun h0 => by
    rw [h0, zero_smul, zero_add] at hwjk
    refine hnot_sing k (accepts_singleton_of_vecMul P k (fun _ => ak) ?_)
    rw [hvecMul_dim1 k hk]
    exact hwjk
  have hak : ak = 1 := (hF ak).resolve_left fun h0 => by
    rw [h0, zero_smul, add_zero] at hwjk
    refine hnot_sing j (accepts_singleton_of_vecMul P j (fun _ => aj) ?_)
    rw [hvecMul_dim1 j hj]
    exact hwjk
  have hvj_add_vk : vj + vk = P.target := by
    simpa only [haj, hak, one_smul] using hwjk
  -- Step 2: `{i, j}` accepts, producing `w₁` with `vecMul w₁ (P.matrix i) = vk`.
  have hacc_ij : P.Accepts ({i, j} : Finset (Fin 3)) :=
    (hP {i, j}).mpr (by rw [Finset.card_pair hij])
  obtain ⟨wij, hwij⟩ := (P.accepts_iff_exists_vecMul {i, j}).mp hacc_ij
  rw [sum_pair_vecMul P i j hij wij, hvecMul_dim1 j hj] at hwij
  set cj : F := wij ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩ rj
  have hcj : cj = 1 := (hF cj).resolve_left fun h0 => by
    rw [h0, zero_smul, add_zero] at hwij
    exact hnot_sing i (accepts_singleton_of_vecMul P i _ hwij)
  rw [hcj, one_smul, ← hvj_add_vk, add_comm vj vk] at hwij
  have hvk_eq : Matrix.vecMul (wij ⟨i, Finset.mem_insert_self i {j}⟩) (P.matrix i) = vk :=
    add_right_cancel hwij
  -- Step 3: `{i, k}` accepts, producing `w₂` with `vecMul w₂ (P.matrix i) = vj`.
  have hacc_ik : P.Accepts ({i, k} : Finset (Fin 3)) :=
    (hP {i, k}).mpr (by rw [Finset.card_pair hik])
  obtain ⟨wik, hwik⟩ := (P.accepts_iff_exists_vecMul {i, k}).mp hacc_ik
  rw [sum_pair_vecMul P i k hik wik, hvecMul_dim1 k hk] at hwik
  set ck : F := wik ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩ rk
  have hck : ck = 1 := (hF ck).resolve_left fun h0 => by
    rw [h0, zero_smul, add_zero] at hwik
    exact hnot_sing i (accepts_singleton_of_vecMul P i _ hwik)
  rw [hck, one_smul, ← hvj_add_vk] at hwik
  have hvj_eq : Matrix.vecMul (wik ⟨i, Finset.mem_insert_self i {k}⟩) (P.matrix i) = vj :=
    add_right_cancel hwik
  -- Step 4: Adding the two weights synthesizes `vj + vk = P.target` from party `i` alone.
  refine hnot_sing i (accepts_singleton_of_vecMul P i
    (wik ⟨i, Finset.mem_insert_self i {k}⟩ + wij ⟨i, Finset.mem_insert_self i {j}⟩) ?_)
  rw [Matrix.add_vecMul, hvj_eq, hvk_eq, hvj_add_vk]

/-- Over any two-element field `F` (`∀ a : F, a = 0 ∨ a = 1`), every monotone span program
computing `MAJ_3` has size at least `5` (contrasting with size `3` over any field of size `|F| ≥ 3`,
including `GF(4)` in characteristic `2`; cf. [Shamir1979], [BonehShoup2023], Section 22.5,
[KarchmerWigderson1993]). -/
theorem five_le_size_maj3_of_card_eq_two {F : Type*} [Field F]
    (hF : ∀ a : F, a = 0 ∨ a = 1)
    (P : MonotoneSpanProgram F (Fin 3))
    (hP : ∀ s : Finset (Fin 3), P.Accepts s ↔ 2 ≤ s.card) :
    5 ≤ P.size := by
  have h0 := one_le_rowDim_of_maj3 P hP 0
  have h1 := one_le_rowDim_of_maj3 P hP 1
  have h2 := one_le_rowDim_of_maj3 P hP 2
  have h01 : ¬ (P.rowDim 0 = 1 ∧ P.rowDim 1 = 1) :=
    fun ⟨a, b⟩ => not_both_rowDim_eq_one_maj3 hF P hP (by decide) a b
  have h02 : ¬ (P.rowDim 0 = 1 ∧ P.rowDim 2 = 1) :=
    fun ⟨a, b⟩ => not_both_rowDim_eq_one_maj3 hF P hP (by decide) a b
  have h12 : ¬ (P.rowDim 1 = 1 ∧ P.rowDim 2 = 1) :=
    fun ⟨a, b⟩ => not_both_rowDim_eq_one_maj3 hF P hP (by decide) a b
  have hsz : P.size = P.rowDim 0 + P.rowDim 1 + P.rowDim 2 := by
    simp [size, Fin.sum_univ_three]
  omega

/-- Over the two-element field `ZMod 2`, every monotone span program computing `MAJ_3` has size at
least `5` (attained by the 5-leaf monotone formula `(x₀ ∧ (x₁ ∨ x₂)) ∨ (x₁ ∧ x₂)`). -/
theorem five_le_size_maj3_zmod2
    (P : MonotoneSpanProgram (ZMod 2) (Fin 3))
    (hP : ∀ s : Finset (Fin 3), P.Accepts s ↔ 2 ≤ s.card) :
    5 ≤ P.size :=
  five_le_size_maj3_of_card_eq_two
    (fun a => by fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl) P hP

/-- Ideal `(2, 3)`-Shamir monotone span program ([Shamir1979], [BonehShoup2023], Section 22.5):
over any field `F` with an element `a ∉ {0, 1}` (i.e. `|F| ≥ 3`, including `ZMod 3` and `GF(4)`),
`MAJ_3` is computed by an explicit `MonotoneSpanProgram` of size `3` with rows `(1, 1)`, `(1, a)`,
and `(0, 1)`. -/
theorem exists_size_three_maj3_of_exists_ne_zero_ne_one {F : Type*} [Field F]
    (a : F) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    ∃ P : MonotoneSpanProgram F (Fin 3),
      P.size = 3 ∧ ∀ s : Finset (Fin 3), P.Accepts s ↔ 2 ≤ s.card := by
  let rows : Fin 3 → Fin 2 → F := ![![1, 1], ![1, a], ![0, 1]]
  let P : MonotoneSpanProgram F (Fin 3) :=
    { tailDim := 1
      rowDim := fun _ => 1
      matrix := fun i => Matrix.of fun _ j => rows i j }
  have hpair_01 : P.Accepts ({0, 1} : Finset (Fin 3)) := by
    rw [P.accepts_iff_exists_vecMul]
    have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
    refine ⟨fun i _ => if i.val = 0 then a / (a - 1) else -(1 / (a - 1)), ?_⟩
    rw [sum_pair_vecMul P 0 1 (by decide)]
    ext j
    rcases j with ⟨j, hj⟩
    dsimp only [P] at hj
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · have hval :
          ((fun _ : Fin 1 => if (0 : Fin 3) = 0 then a / (a - 1) else -(1 / (a - 1))) ᵥ*
              P.matrix 0 +
            (fun _ : Fin 1 => if (1 : Fin 3) = 0 then a / (a - 1) else -(1 / (a - 1))) ᵥ*
              P.matrix 1) ⟨0, hj⟩ =
          a / (a - 1) * 1 + -(1 / (a - 1)) * 1 := by
        simp [Matrix.vecMul, dotProduct, P, rows]
      have htgt : P.target ⟨0, hj⟩ = 1 := by
        simp [target]
      rw [hval, htgt]
      field_simp [ha1']
      ring
    · have hval :
          ((fun _ : Fin 1 => if (0 : Fin 3) = 0 then a / (a - 1) else -(1 / (a - 1))) ᵥ*
              P.matrix 0 +
            (fun _ : Fin 1 => if (1 : Fin 3) = 0 then a / (a - 1) else -(1 / (a - 1))) ᵥ*
              P.matrix 1) ⟨1, hj⟩ =
          a / (a - 1) * 1 + -(1 / (a - 1)) * a := by
        simp [Matrix.vecMul, dotProduct, P, rows]
      have htgt : P.target ⟨1, hj⟩ = 0 := by
        simp [target]
      rw [hval, htgt]
      field_simp [ha1']
      ring
  have hpair_02 : P.Accepts ({0, 2} : Finset (Fin 3)) := by
    rw [P.accepts_iff_exists_vecMul]
    refine ⟨fun i _ => if i.val = 0 then 1 else -1, ?_⟩
    rw [sum_pair_vecMul P 0 2 (by decide)]
    ext j
    fin_cases j <;> simp [Matrix.vecMul, dotProduct, P, rows, target]
  have hpair_12 : P.Accepts ({1, 2} : Finset (Fin 3)) := by
    rw [P.accepts_iff_exists_vecMul]
    refine ⟨fun i _ => if i.val = 1 then 1 else -a, ?_⟩
    rw [sum_pair_vecMul P 1 2 (by decide)]
    ext j
    fin_cases j <;> simp [Matrix.vecMul, dotProduct, P, rows, target]
  have hrej_0 : ¬ P.Accepts ({0} : Finset (Fin 3)) := by
    refine P.not_accepts_of_exists_nullVector ![1, -1] rfl fun i hi => ?_
    have hi0 : i = 0 := Finset.mem_singleton.mp hi
    subst hi0
    ext r
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, P, rows]
  have hrej_1 : ¬ P.Accepts ({1} : Finset (Fin 3)) := by
    refine P.not_accepts_of_exists_nullVector ![1, -a⁻¹] rfl fun i hi => ?_
    have hi1 : i = 1 := Finset.mem_singleton.mp hi
    subst hi1
    ext r
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, P, rows, mul_inv_cancel₀ ha0]
  have hrej_2 : ¬ P.Accepts ({2} : Finset (Fin 3)) := by
    refine P.not_accepts_of_exists_nullVector ![1, 0] rfl fun i hi => ?_
    have hi2 : i = 2 := Finset.mem_singleton.mp hi
    subst hi2
    ext r
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, P, rows]
  refine ⟨P, by simp [size, P], fun s => ⟨?_, ?_⟩⟩
  · intro hacc
    by_contra hlt
    have hle : s.card ≤ 1 := by omega
    rcases Finset.card_le_one_iff_subset_singleton.mp hle with ⟨i, hi⟩
    have hsi : P.Accepts ({i} : Finset (Fin 3)) := P.accepts_mono hi hacc
    fin_cases i
    · exact hrej_0 hsi
    · exact hrej_1 hsi
    · exact hrej_2 hsi
  · intro hcard
    by_cases h0 : (0 : Fin 3) ∈ s
    · by_cases h1 : (1 : Fin 3) ∈ s
      · exact P.accepts_mono (fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h0
          · rcases Finset.mem_singleton.mp hx' with rfl; exact h1) hpair_01
      · have h2 : (2 : Fin 3) ∈ s := by
          by_contra h2
          have hsub : s ⊆ {0} := fun x hx => by
            fin_cases x
            · exact Finset.mem_singleton_self 0
            · exact absurd hx h1
            · exact absurd hx h2
          have := Finset.card_le_card hsub
          simp at this
          omega
        exact P.accepts_mono (fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h0
          · rcases Finset.mem_singleton.mp hx' with rfl; exact h2) hpair_02
    · have hsub : ({1, 2} : Finset (Fin 3)) ⊆ s := by
        have hcompl : s ⊆ {1, 2} := fun x hx => by
          fin_cases x
          · exact absurd hx h0
          · decide
          · decide
        have hEq : s = {1, 2} := Finset.eq_of_subset_of_card_le hcompl (by
          have : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
          omega)
        rw [hEq]
      exact P.accepts_mono hsub hpair_12

private theorem rank_single_row_le_one {F U V : Type*} [Field F] [Finite V]
    (M : Matrix U V F) (u₀ : U) (hM : ∀ u v, u ≠ u₀ → M u v = 0) :
    M.rank ≤ 1 := by
  classical
  let A : Matrix U (Fin 1) F := Matrix.of fun u _ => if u = u₀ then 1 else 0
  let B : Matrix (Fin 1) V F := Matrix.of fun _ v => M u₀ v
  have hfac : M = A * B := by
    ext u v
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, A, B]
    by_cases hu : u = u₀
    · subst hu; simp
    · simp [hu, hM u v hu]
  rw [hfac]
  calc (A * B).rank ≤ B.rank := Matrix.rank_mul_le_right A B
    _ ≤ Fintype.card (Fin 1) := B.rank_le_card_height
    _ = 1 := Fintype.card_fin 1

private theorem rank_single_col_le_one {F U V : Type*} [Field F] [Finite U] [Finite V]
    (M : Matrix U V F) (v₀ : V) (hM : ∀ u v, v ≠ v₀ → M u v = 0) :
    M.rank ≤ 1 := by
  have : Fintype U := Fintype.ofFinite U
  rw [← Matrix.rank_transpose M]
  exact rank_single_row_le_one Mᵀ v₀ (fun v u hv => hM u v hv)

/-- On the canonical non-duplicated `MAJ_3` input sets `{s // 2 ≤ s.card} × {t // t.card ≤ 1}`,
Gál's rank ratio is at most `3` over every field `F` (strictly below `mSP_{𝔽₂}(MAJ_3) = 5`). -/
theorem gal_rank_ratio_maj3_le_three {F : Type*} [Field F]
    (A : Matrix {s : Finset (Fin 3) // 2 ≤ s.card} {t : Finset (Fin 3) // t.card ≤ 1} F) :
    A.rank ≤ 3 * Finset.univ.sup (fun i : Fin 3 =>
      (posWitnessSlice Subtype.val Subtype.val A i).rank) := by
  let M := Finset.univ.sup (fun i : Fin 3 => (posWitnessSlice Subtype.val Subtype.val A i).rank)
  have hcardU : Fintype.card {s : Finset (Fin 3) // 2 ≤ s.card} = 4 := by decide
  have hrk_le4 : A.rank ≤ 4 := by
    calc A.rank ≤ Fintype.card {s : Finset (Fin 3) // 2 ≤ s.card} := A.rank_le_card_height
      _ = 4 := hcardU
  rcases Nat.eq_zero_or_pos A.rank with hrk0 | hrk_pos
  · simp [hrk0]
  · rcases Nat.lt_or_eq_of_le hrk_le4 with hrk_lt4 | hrk_eq4
    · have hAne : A ≠ 0 := by
        intro h0
        rw [h0, Matrix.rank_zero] at hrk_pos
        exact Nat.lt_irrefl 0 hrk_pos
      have hex : ∃ u v, A u v ≠ 0 := by
        by_contra h
        push Not at h
        exact hAne (Matrix.ext h)
      obtain ⟨u, v, huv⟩ := hex
      have hsep : ∃ i : Fin 3, i ∈ u.val ∧ i ∉ v.val := by
        by_contra hsub
        push Not at hsub
        have hle := Finset.card_le_card hsub
        have hu := u.property
        have hv := v.property
        omega
      obtain ⟨i, hiu, hiv⟩ := hsep
      have hsl_ne : posWitnessSlice Subtype.val Subtype.val A i ≠ 0 := by
        intro h0
        have := congrFun (congrFun h0 u) v
        simp only [posWitnessSlice, witnessMatrix, Matrix.of_apply, Matrix.zero_apply,
          decide_eq_true_eq, decide_eq_false_iff_not, hiu, hiv, not_false_eq_true, and_self,
          ↓reduceIte] at this
        exact huv this
      have hsl_pos : 1 ≤ (posWitnessSlice Subtype.val Subtype.val A i).rank := by
        have hne0 : (posWitnessSlice Subtype.val Subtype.val A i).rank ≠ 0 :=
          Matrix.rank_eq_zero_iff.not.mpr hsl_ne
        omega
      have h1M : 1 ≤ M := hsl_pos.trans
        (Finset.le_sup (f := fun j : Fin 3 => (posWitnessSlice Subtype.val Subtype.val A j).rank)
          (Finset.mem_univ i))
      change A.rank ≤ 3 * M
      omega
    · let u₀ : {s : Finset (Fin 3) // 2 ≤ s.card} := ⟨{1, 2}, by decide⟩
      let v₀ : {t : Finset (Fin 3) // t.card ≤ 1} := ⟨{0}, by decide⟩
      let B₁ : Matrix {s : Finset (Fin 3) // 2 ≤ s.card} {t : Finset (Fin 3) // t.card ≤ 1} F :=
        Matrix.of fun u v => if u = u₀ then A u v else 0
      let B₂ : Matrix {s : Finset (Fin 3) // 2 ≤ s.card} {t : Finset (Fin 3) // t.card ≤ 1} F :=
        Matrix.of fun u v => if u ≠ u₀ ∧ v = v₀ then A u v else 0
      have hdecomp : A = posWitnessSlice Subtype.val Subtype.val A 0 + B₁ + B₂ := by
        ext u v
        simp only [Matrix.add_apply, posWitnessSlice, witnessMatrix, B₁, B₂, Matrix.of_apply,
          decide_eq_true_eq, decide_eq_false_iff_not]
        by_cases h0u : (0 : Fin 3) ∈ u.val
        · have hu_ne : u ≠ u₀ := by
            intro h
            subst h
            simp [u₀] at h0u
          by_cases h0v : (0 : Fin 3) ∈ v.val
          · have hv_eq : v = v₀ := by
              apply Subtype.ext
              have hsub : ({0} : Finset (Fin 3)) ⊆ v.val := Finset.singleton_subset_iff.mpr h0v
              have hv_card : v.val.card ≤ 1 := v.property
              have h0_card : ({0} : Finset (Fin 3)).card = 1 := Finset.card_singleton 0
              exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
            simp [h0u, hu_ne, hv_eq, v₀]
          · have hv_ne : v ≠ v₀ := by
              intro h
              subst h
              simp [v₀] at h0v
            simp [h0u, h0v, hu_ne, hv_ne]
        · have hu_eq : u = u₀ := by
            apply Subtype.ext
            have hsub : u.val ⊆ ({1, 2} : Finset (Fin 3)) := fun x hx => by
              fin_cases x
              · exact absurd hx h0u
              · decide
              · decide
            have hc : ({1, 2} : Finset (Fin 3)).card ≤ u.val.card := by
              change 2 ≤ u.val.card
              exact u.property
            exact Finset.eq_of_subset_of_card_le hsub hc
          simp [hu_eq, u₀]
      have hB₁ : B₁.rank ≤ 1 := rank_single_row_le_one B₁ u₀ (fun u v hu => by simp [B₁, hu])
      have hB₂ : B₂.rank ≤ 1 := rank_single_col_le_one B₂ v₀ (fun u v hv => by simp [B₂, hv])
      have hadd := (Matrix.rank_add_le (posWitnessSlice Subtype.val Subtype.val A 0 + B₁) B₂).trans
        (Nat.add_le_add_right
          (Matrix.rank_add_le (posWitnessSlice Subtype.val Subtype.val A 0) B₁) B₂.rank)
      rw [← hdecomp, hrk_eq4] at hadd
      have h0M : (posWitnessSlice Subtype.val Subtype.val A 0).rank ≤ M :=
        Finset.le_sup (f := fun j : Fin 3 => (posWitnessSlice Subtype.val Subtype.val A j).rank)
          (Finset.mem_univ 0)
      change A.rank ≤ 3 * M
      omega

end Maj3FieldSizeGap

/-! ### Section 4: Block composition, Kronecker multiplicativity, and negative-slice blowup -/

section BlockComposition

/-- Block composition `P.blockCompose Q` of monotone span programs over any scalar type `F` with
`0` and `*` (after [KarchmerWigderson1993]): substitutes `Q` into each row `(i, r)` of `P`,
attaching a fresh private copy of `Q`'s `Q.tailDim` auxiliary columns to each row of `P`. -/
def blockCompose {F : Type*} [Zero F] [Mul F] {m k : ℕ}
    (P : MonotoneSpanProgram F (Fin m)) (Q : MonotoneSpanProgram F (Fin k)) :
    MonotoneSpanProgram F (Fin (m * k)) where
  tailDim := P.tailDim + P.size * Q.tailDim
  rowDim idx :=
    let p := finProdFinEquiv.symm idx
    P.rowDim p.fst * Q.rowDim p.snd
  matrix idx :=
    let p := finProdFinEquiv.symm idx
    Matrix.of fun rq col =>
      let rp := finProdFinEquiv.symm rq
      Fin.cases (Q.matrix p.snd rp.snd 0 * P.matrix p.fst rp.fst 0)
        (Fin.addCases
          (fun cP => Q.matrix p.snd rp.snd 0 * P.matrix p.fst rp.fst cP.succ)
          (fun cAux =>
            let aux := finProdFinEquiv.symm cAux
            let rowIdx : (i : Fin m) × Fin (P.rowDim i) :=
              finSigmaFinEquiv.symm (aux.fst.cast (by simp [size]))
            if rowIdx = ⟨p.fst, rp.fst⟩ then Q.matrix p.snd rp.snd aux.snd.succ else 0))
        col

private theorem blockCompose_matrix_castAdd_succ {F : Type*} [Zero F] [Mul F] {m k : ℕ}
    (P : MonotoneSpanProgram F (Fin m)) (Q : MonotoneSpanProgram F (Fin k))
    (idx : Fin (m * k)) (rq : Fin ((P.blockCompose Q).rowDim idx)) (cP : Fin P.tailDim) :
    (P.blockCompose Q).matrix idx rq (Fin.castAdd (P.size * Q.tailDim) cP).succ =
      Q.matrix (finProdFinEquiv.symm idx).snd (finProdFinEquiv.symm rq).snd 0 *
        P.matrix (finProdFinEquiv.symm idx).fst (finProdFinEquiv.symm rq).fst cP.succ := by
  revert rq
  dsimp only [blockCompose]
  intro rq
  dsimp only [Matrix.of_apply]
  rw [Fin.cases_succ, Fin.addCases_left]

private theorem blockCompose_matrix_natAdd_succ {F : Type*} [Zero F] [Mul F] {m k : ℕ}
    (P : MonotoneSpanProgram F (Fin m)) (Q : MonotoneSpanProgram F (Fin k))
    (idx : Fin (m * k)) (rq : Fin ((P.blockCompose Q).rowDim idx))
    (cAux : Fin (P.size * Q.tailDim)) :
    (P.blockCompose Q).matrix idx rq (Fin.natAdd P.tailDim cAux).succ =
      let aux := finProdFinEquiv.symm cAux
      let rowIdx : (i : Fin m) × Fin (P.rowDim i) :=
        finSigmaFinEquiv.symm (aux.fst.cast rfl)
      if rowIdx = ⟨(finProdFinEquiv.symm idx).fst, (finProdFinEquiv.symm rq).fst⟩ then
        Q.matrix (finProdFinEquiv.symm idx).snd (finProdFinEquiv.symm rq).snd aux.snd.succ
      else 0 := by
  revert rq
  dsimp only [blockCompose]
  intro rq
  dsimp only [Matrix.of_apply]
  rw [Fin.cases_succ, Fin.addCases_right]
  rfl

/-- Exact multiplicative size law for block composition of monotone span programs:
`(P.blockCompose Q).size = P.size * Q.size`. -/
theorem size_blockCompose {F : Type*} [Zero F] [Mul F] {m k : ℕ}
    (P : MonotoneSpanProgram F (Fin m)) (Q : MonotoneSpanProgram F (Fin k)) :
    (P.blockCompose Q).size = P.size * Q.size := by
  simp only [size, blockCompose]
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
    (fun p : Fin m × Fin k => P.rowDim p.fst * Q.rowDim p.snd) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Exact coalition acceptance law for `P.blockCompose Q`. -/
theorem accepts_blockCompose_coalition {F : Type*} [Field F] {m k : ℕ}
    (P : MonotoneSpanProgram F (Fin m)) (Q : MonotoneSpanProgram F (Fin k))
    (s : Finset (Fin (m * k))) :
    (P.blockCompose Q).Accepts s ↔
      P.Accepts (@Finset.filter (Fin m)
        (fun i => Q.Accepts (Finset.univ.filter fun j : Fin k => finProdFinEquiv (i, j) ∈ s))
        (Classical.decPred _) Finset.univ) := by
  classical
  let blockCoal (i : Fin m) : Finset (Fin k) :=
    Finset.univ.filter fun j : Fin k => finProdFinEquiv (i, j) ∈ s
  let outerCoal : Finset (Fin m) := Finset.univ.filter fun i : Fin m => Q.Accepts (blockCoal i)
  have hcast_eq : P.size = ∑ i : Fin m, P.rowDim i := rfl
  constructor
  · intro hacc
    by_contra hnotP
    obtain ⟨vP, hvP0, hvP_null⟩ := P.exists_nullVector_of_not_accepts hnotP
    let vQ (i : Fin m) : Fin (Q.tailDim + 1) → F :=
      if h : Q.Accepts (blockCoal i) then 0
      else Classical.choose (Q.exists_nullVector_of_not_accepts h)
    have hvQ0 (i : Fin m) (h : ¬ Q.Accepts (blockCoal i)) : vQ i 0 = 1 := by
      simp only [vQ, h, ↓reduceDIte]
      exact (Classical.choose_spec (Q.exists_nullVector_of_not_accepts h)).1
    have hvQ_null (i : Fin m) (h : ¬ Q.Accepts (blockCoal i)) (j : Fin k)
        (hj : j ∈ blockCoal i) : Matrix.mulVec (Q.matrix j) (vQ i) = 0 := by
      simp only [vQ, h, ↓reduceDIte]
      exact (Classical.choose_spec (Q.exists_nullVector_of_not_accepts h)).2 j hj
    let nv : Fin (P.tailDim + P.size * Q.tailDim + 1) → F :=
      Fin.cases 1
        (Fin.addCases
          (fun cP => vP cP.succ)
          (fun cAux =>
            let aux := finProdFinEquiv.symm cAux
            let rowIdx : (i : Fin m) × Fin (P.rowDim i) :=
              finSigmaFinEquiv.symm (aux.fst.cast hcast_eq)
            if Q.Accepts (blockCoal rowIdx.fst) then 0
            else Matrix.mulVec (P.matrix rowIdx.fst) vP rowIdx.snd * vQ rowIdx.fst aux.snd.succ))
    refine (P.blockCompose Q).not_accepts_of_exists_nullVector nv rfl (fun idx hidx => ?_) hacc
    set p := finProdFinEquiv.symm idx with hp_def
    have hp_eq : finProdFinEquiv p = idx := finProdFinEquiv.apply_symm_apply idx
    have hj_mem : p.snd ∈ blockCoal p.fst := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa only [Prod.mk.eta, hp_eq] using hidx
    ext rq
    set rp := finProdFinEquiv.symm rq with hrp_def
    have hfirst :
        Q.matrix p.snd rp.snd 0 * P.matrix p.fst rp.fst 0 * 1 +
          ∑ cP : Fin P.tailDim,
            Q.matrix p.snd rp.snd 0 * P.matrix p.fst rp.fst cP.succ * vP cP.succ =
          Q.matrix p.snd rp.snd 0 * Matrix.mulVec (P.matrix p.fst) vP rp.fst := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hvP0, mul_one, mul_add,
        Finset.mul_sum, mul_assoc]
    have hsecond :
        (∑ cAux : Fin (P.size * Q.tailDim),
          (if finSigmaFinEquiv.symm ((finProdFinEquiv.symm cAux).fst.cast hcast_eq) =
              ⟨p.fst, rp.fst⟩
            then Q.matrix p.snd rp.snd (finProdFinEquiv.symm cAux).snd.succ else 0) *
          (if Q.Accepts (blockCoal
              (finSigmaFinEquiv.symm ((finProdFinEquiv.symm cAux).fst.cast hcast_eq)).fst)
            then 0
            else Matrix.mulVec (P.matrix
                (finSigmaFinEquiv.symm ((finProdFinEquiv.symm cAux).fst.cast hcast_eq)).fst) vP
                (finSigmaFinEquiv.symm ((finProdFinEquiv.symm cAux).fst.cast hcast_eq)).snd *
              vQ (finSigmaFinEquiv.symm ((finProdFinEquiv.symm cAux).fst.cast hcast_eq)).fst
                (finProdFinEquiv.symm cAux).snd.succ)) =
        if Q.Accepts (blockCoal p.fst) then 0
        else Matrix.mulVec (P.matrix p.fst) vP rp.fst *
          ∑ cQ : Fin Q.tailDim, Q.matrix p.snd rp.snd cQ.succ * vQ p.fst cQ.succ := by
      let rowEquiv : Fin P.size ≃ (i : Fin m) × Fin (P.rowDim i) :=
        (finCongr hcast_eq).trans finSigmaFinEquiv.symm
      have hbody :
          (∑ cAux : Fin (P.size * Q.tailDim),
            (if finSigmaFinEquiv.symm ((finProdFinEquiv.symm cAux).fst.cast hcast_eq) =
                ⟨p.fst, rp.fst⟩
              then Q.matrix p.snd rp.snd (finProdFinEquiv.symm cAux).snd.succ else 0) *
            (if Q.Accepts (blockCoal
                (finSigmaFinEquiv.symm ((finProdFinEquiv.symm cAux).fst.cast hcast_eq)).fst)
              then 0
              else Matrix.mulVec (P.matrix
                  (finSigmaFinEquiv.symm ((finProdFinEquiv.symm cAux).fst.cast hcast_eq)).fst) vP
                  (finSigmaFinEquiv.symm ((finProdFinEquiv.symm cAux).fst.cast hcast_eq)).snd *
                vQ (finSigmaFinEquiv.symm ((finProdFinEquiv.symm cAux).fst.cast hcast_eq)).fst
                  (finProdFinEquiv.symm cAux).snd.succ)) =
          ∑ aux : Fin P.size × Fin Q.tailDim,
            (if rowEquiv aux.fst = ⟨p.fst, rp.fst⟩
              then Q.matrix p.snd rp.snd aux.snd.succ else 0) *
            (if Q.Accepts (blockCoal (rowEquiv aux.fst).fst) then 0
              else Matrix.mulVec (P.matrix (rowEquiv aux.fst).fst) vP (rowEquiv aux.fst).snd *
                vQ (rowEquiv aux.fst).fst aux.snd.succ) :=
        Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
      rw [hbody, Fintype.sum_prod_type]
      rw [Fintype.sum_equiv rowEquiv _
        (fun row : (i : Fin m) × Fin (P.rowDim i) =>
          ∑ cQ : Fin Q.tailDim,
            (if row = ⟨p.fst, rp.fst⟩ then Q.matrix p.snd rp.snd cQ.succ else 0) *
            (if Q.Accepts (blockCoal row.fst) then 0
              else Matrix.mulVec (P.matrix row.fst) vP row.snd * vQ row.fst cQ.succ))
        (fun _ => rfl)]
      rw [Finset.sum_eq_single (⟨p.fst, rp.fst⟩ : (i : Fin m) × Fin (P.rowDim i))]
      · simp only [↓reduceIte]
        by_cases hQ : Q.Accepts (blockCoal p.fst)
        · simp [hQ]
        · simp only [hQ, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun cQ _ => by ring
      · intro row _ hne
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hexpand :
        Matrix.mulVec ((P.blockCompose Q).matrix idx) nv rq =
          (Q.matrix p.snd rp.snd 0 * P.matrix p.fst rp.fst 0 * 1 +
            ∑ cP : Fin P.tailDim,
              Q.matrix p.snd rp.snd 0 * P.matrix p.fst rp.fst cP.succ * vP cP.succ) +
          ∑ cAux : Fin (P.size * Q.tailDim),
            (if finSigmaFinEquiv.symm ((finProdFinEquiv.symm cAux).fst.cast hcast_eq) =
                ⟨p.fst, rp.fst⟩
              then Q.matrix p.snd rp.snd (finProdFinEquiv.symm cAux).snd.succ else 0) *
            (if Q.Accepts (blockCoal
                (finSigmaFinEquiv.symm ((finProdFinEquiv.symm cAux).fst.cast hcast_eq)).fst)
              then 0
              else Matrix.mulVec (P.matrix
                  (finSigmaFinEquiv.symm ((finProdFinEquiv.symm cAux).fst.cast hcast_eq)).fst) vP
                  (finSigmaFinEquiv.symm ((finProdFinEquiv.symm cAux).fst.cast hcast_eq)).snd *
                vQ (finSigmaFinEquiv.symm ((finProdFinEquiv.symm cAux).fst.cast hcast_eq)).fst
                  (finProdFinEquiv.symm cAux).snd.succ) := by
      change ∑ col : Fin (P.tailDim + P.size * Q.tailDim + 1),
        (P.blockCompose Q).matrix idx rq col * nv col = _
      rw [Fin.sum_univ_succ, Fin.sum_univ_add, ← add_assoc]
      have h0 : (P.blockCompose Q).matrix idx rq 0 * nv 0 =
          Q.matrix p.snd rp.snd 0 * P.matrix p.fst rp.fst 0 * 1 := rfl
      have hL : ∀ cP : Fin P.tailDim,
          (P.blockCompose Q).matrix idx rq (Fin.castAdd (P.size * Q.tailDim) cP).succ *
            nv (Fin.castAdd (P.size * Q.tailDim) cP).succ =
          Q.matrix p.snd rp.snd 0 * P.matrix p.fst rp.fst cP.succ * vP cP.succ := fun cP =>
        congrArg₂ (· * ·) (blockCompose_matrix_castAdd_succ P Q idx rq cP)
          (by dsimp only [nv]; rw [Fin.cases_succ, Fin.addCases_left])
      have hR : ∀ cAux : Fin (P.size * Q.tailDim),
          (P.blockCompose Q).matrix idx rq (Fin.natAdd P.tailDim cAux).succ *
            nv (Fin.natAdd P.tailDim cAux).succ =
          (if finSigmaFinEquiv.symm ((finProdFinEquiv.symm cAux).fst.cast hcast_eq) =
              ⟨p.fst, rp.fst⟩
            then Q.matrix p.snd rp.snd (finProdFinEquiv.symm cAux).snd.succ else 0) *
          (if Q.Accepts (blockCoal
              (finSigmaFinEquiv.symm ((finProdFinEquiv.symm cAux).fst.cast hcast_eq)).fst)
            then 0
            else Matrix.mulVec (P.matrix
                (finSigmaFinEquiv.symm ((finProdFinEquiv.symm cAux).fst.cast hcast_eq)).fst) vP
                (finSigmaFinEquiv.symm ((finProdFinEquiv.symm cAux).fst.cast hcast_eq)).snd *
              vQ (finSigmaFinEquiv.symm ((finProdFinEquiv.symm cAux).fst.cast hcast_eq)).fst
                (finProdFinEquiv.symm cAux).snd.succ) := fun cAux =>
        congrArg₂ (· * ·) (blockCompose_matrix_natAdd_succ P Q idx rq cAux)
          (by dsimp only [nv]; rw [Fin.cases_succ, Fin.addCases_right])
      exact congrArg₂ (· + ·)
        (congrArg₂ (· + ·) h0 (Finset.sum_congr rfl fun cP _ => hL cP))
        (Finset.sum_congr rfl fun cAux _ => hR cAux)
    rw [hexpand, hfirst, hsecond]
    by_cases hQ : Q.Accepts (blockCoal p.fst)
    · have hp_out : p.fst ∈ outerCoal := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩
      simp only [hQ, ↓reduceIte, add_zero, hvP_null p.fst hp_out, Pi.zero_apply, mul_zero]
    · simp only [hQ, ↓reduceIte]
      have hQrow :
          Q.matrix p.snd rp.snd 0 +
            ∑ cQ : Fin Q.tailDim, Q.matrix p.snd rp.snd cQ.succ * vQ p.fst cQ.succ = 0 := by
        have h := congrFun (hvQ_null p.fst hQ p.snd hj_mem) rp.snd
        simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hvQ0 p.fst hQ, mul_one,
          Pi.zero_apply] using h
      calc Q.matrix p.snd rp.snd 0 * Matrix.mulVec (P.matrix p.fst) vP rp.fst +
            Matrix.mulVec (P.matrix p.fst) vP rp.fst *
              ∑ cQ : Fin Q.tailDim, Q.matrix p.snd rp.snd cQ.succ * vQ p.fst cQ.succ
          = Matrix.mulVec (P.matrix p.fst) vP rp.fst *
              (Q.matrix p.snd rp.snd 0 +
                ∑ cQ : Fin Q.tailDim, Q.matrix p.snd rp.snd cQ.succ * vQ p.fst cQ.succ) := by ring
        _ = 0 := by rw [hQrow, mul_zero]
  · intro hP
    obtain ⟨wP, hwP⟩ := (P.accepts_iff_exists_vecMul outerCoal).mp hP
    choose wQ hwQ using fun (i : ↥outerCoal) =>
      (Q.accepts_iff_exists_vecMul (blockCoal i.val)).mp (Finset.mem_filter.mp i.property).2
    have hP0 : (∑ i : ↥outerCoal, ∑ r : Fin (P.rowDim i.val), wP i r * P.matrix i.val r 0) = 1 := by
      simpa only [Finset.sum_apply, Matrix.vecMul, dotProduct, target, Pi.single_eq_same] using
        congrFun hwP 0
    have hPsucc (cP : Fin P.tailDim) :
        (∑ i : ↥outerCoal, ∑ r : Fin (P.rowDim i.val), wP i r * P.matrix i.val r cP.succ) = 0 := by
      simpa only [Finset.sum_apply, Matrix.vecMul, dotProduct, target,
        Pi.single_eq_of_ne (Fin.succ_ne_zero cP)] using congrFun hwP cP.succ
    have hQ0 (i : ↥outerCoal) :
        (∑ j : ↥(blockCoal i.val), ∑ q : Fin (Q.rowDim j.val),
          wQ i j q * Q.matrix j.val q 0) = 1 := by
      simpa only [Finset.sum_apply, Matrix.vecMul, dotProduct, target, Pi.single_eq_same] using
        congrFun (hwQ i) 0
    have hQsucc (i : ↥outerCoal) (cQ : Fin Q.tailDim) :
        (∑ j : ↥(blockCoal i.val), ∑ q : Fin (Q.rowDim j.val),
          wQ i j q * Q.matrix j.val q cQ.succ) = 0 := by
      simpa only [Finset.sum_apply, Matrix.vecMul, dotProduct, target,
        Pi.single_eq_of_ne (Fin.succ_ne_zero cQ)] using congrFun (hwQ i) cQ.succ
    rw [(P.blockCompose Q).accepts_iff_exists_vecMul]
    have hmem_block (idx : ↥s) :
        (finProdFinEquiv.symm idx.val).snd ∈ blockCoal (finProdFinEquiv.symm idx.val).fst := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hpair :
          ((finProdFinEquiv.symm idx.val).fst, (finProdFinEquiv.symm idx.val).snd) =
            finProdFinEquiv.symm idx.val := Prod.mk.eta
      rw [hpair, Equiv.apply_symm_apply]
      exact idx.property
    let w (idx : ↥s) (rq : Fin ((P.blockCompose Q).rowDim idx.val)) : F :=
      let p := finProdFinEquiv.symm idx.val
      let rp := finProdFinEquiv.symm rq
      if hi : p.fst ∈ outerCoal then
        wP ⟨p.fst, hi⟩ rp.fst * wQ ⟨p.fst, hi⟩ ⟨p.snd, hmem_block idx⟩ rp.snd
      else 0
    refine ⟨w, ?_⟩
    have hsum_active (f : (i : ↥outerCoal) → (j : ↥(blockCoal i.val)) →
        Fin (P.rowDim i.val) → Fin (Q.rowDim j.val) → F) :
        (∑ idx : ↥s, ∑ rq : Fin ((P.blockCompose Q).rowDim idx.val),
          if hi : (finProdFinEquiv.symm idx.val).fst ∈ outerCoal then
            f ⟨(finProdFinEquiv.symm idx.val).fst, hi⟩
              ⟨(finProdFinEquiv.symm idx.val).snd, hmem_block idx⟩
              (finProdFinEquiv.symm rq).fst (finProdFinEquiv.symm rq).snd
          else 0) =
        ∑ i : ↥outerCoal, ∑ j : ↥(blockCoal i.val),
          ∑ r : Fin (P.rowDim i.val), ∑ q : Fin (Q.rowDim j.val), f i j r q := by
      let subS := {idx : ↥s // (finProdFinEquiv.symm idx.val).fst ∈ outerCoal}
      let eqv : subS ≃ (i : ↥outerCoal) × ↥(blockCoal i.val) :=
        { toFun := fun idx =>
            ⟨⟨(finProdFinEquiv.symm idx.val.val).fst, idx.property⟩,
              ⟨(finProdFinEquiv.symm idx.val.val).snd, hmem_block idx.val⟩⟩
          invFun := fun p =>
            ⟨⟨finProdFinEquiv (p.fst.val, p.snd.val),
              (Finset.mem_filter.mp p.snd.property).2⟩, by
              rw [Equiv.symm_apply_apply]
              exact p.fst.property⟩
          left_inv := fun ⟨⟨idx, hidx⟩, hi⟩ => by
            apply Subtype.ext; apply Subtype.ext
            simp only [Prod.mk.eta, Equiv.apply_symm_apply]
          right_inv := fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => by
            refine Sigma.ext (Subtype.ext (by simp)) ?_
            exact (Subtype.heq_iff_coe_eq (fun _ => by simp)).mpr (by simp) }
      let term (idx : ↥s) : F :=
        ∑ rq : Fin ((P.blockCompose Q).rowDim idx.val),
          if hi : (finProdFinEquiv.symm idx.val).fst ∈ outerCoal then
            f ⟨(finProdFinEquiv.symm idx.val).fst, hi⟩
              ⟨(finProdFinEquiv.symm idx.val).snd, hmem_block idx⟩
              (finProdFinEquiv.symm rq).fst (finProdFinEquiv.symm rq).snd
          else 0
      have hterm_eq (idx : subS) :
          term idx.val =
            ∑ r : Fin (P.rowDim (eqv idx).fst.val), ∑ q : Fin (Q.rowDim (eqv idx).snd.val),
              f (eqv idx).fst (eqv idx).snd r q := by
        dsimp only [term, eqv]
        simp only [idx.property, ↓reduceDIte]
        change (∑ rq : Fin (P.rowDim (finProdFinEquiv.symm idx.val.val).fst *
            Q.rowDim (finProdFinEquiv.symm idx.val.val).snd),
          f ⟨(finProdFinEquiv.symm idx.val.val).fst, idx.property⟩
            ⟨(finProdFinEquiv.symm idx.val.val).snd, hmem_block idx.val⟩
            (finProdFinEquiv.symm rq).fst (finProdFinEquiv.symm rq).snd) = _
        rw [Fintype.sum_equiv finProdFinEquiv.symm _
          (fun rp : Fin (P.rowDim (finProdFinEquiv.symm idx.val.val).fst) ×
              Fin (Q.rowDim (finProdFinEquiv.symm idx.val.val).snd) =>
            f ⟨(finProdFinEquiv.symm idx.val.val).fst, idx.property⟩
              ⟨(finProdFinEquiv.symm idx.val.val).snd, hmem_block idx.val⟩ rp.fst rp.snd)
          (fun _ => rfl)]
        exact Fintype.sum_prod_type _
      have h1 :
          (∑ idx : ↥s, term idx) = ∑ idx : subS, term idx.val := by
        have hfilt :
            (∑ idx : ↥s, term idx) =
              ∑ idx ∈ Finset.univ.filter (fun idx : ↥s =>
                (finProdFinEquiv.symm idx.val).fst ∈ outerCoal), term idx := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun idx _ => ?_
          by_cases hi : (finProdFinEquiv.symm idx.val).fst ∈ outerCoal
          · simp only [hi, ↓reduceIte]
          · simp only [hi, ↓reduceIte, term, ↓reduceDIte, Finset.sum_const_zero]
        rw [hfilt, ← Finset.sum_attach]
        refine Finset.sum_bij (fun idx _ => ⟨idx.val, (Finset.mem_filter.mp idx.property).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun idx _ => ⟨⟨idx.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.property⟩⟩,
            Finset.mem_attach _ _, rfl⟩)
          (fun _ _ => rfl)
      calc (∑ idx : ↥s, term idx)
          = ∑ idx : subS, term idx.val := h1
        _ = ∑ idx : subS,
              ∑ r : Fin (P.rowDim (eqv idx).fst.val), ∑ q : Fin (Q.rowDim (eqv idx).snd.val),
                f (eqv idx).fst (eqv idx).snd r q :=
            Finset.sum_congr rfl fun idx _ => hterm_eq idx
        _ = ∑ p : (i : ↥outerCoal) × ↥(blockCoal i.val),
              ∑ r : Fin (P.rowDim p.fst.val), ∑ q : Fin (Q.rowDim p.snd.val),
                f p.fst p.snd r q :=
            Fintype.sum_equiv eqv _ _ (fun _ => rfl)
        _ = ∑ i : ↥outerCoal, ∑ j : ↥(blockCoal i.val),
              ∑ r : Fin (P.rowDim i.val), ∑ q : Fin (Q.rowDim j.val), f i j r q :=
            Fintype.sum_sigma _
    ext col
    rw [Finset.sum_apply]
    simp_rw [Matrix.vecMul, dotProduct]
    refine Fin.cases ?_ (fun col' => ?_) col
    · rw [target, Pi.single_eq_same]
      calc (∑ idx : ↥s, ∑ rq : Fin ((P.blockCompose Q).rowDim idx.val),
              w idx rq * (P.blockCompose Q).matrix idx.val rq 0)
          = ∑ i : ↥outerCoal, ∑ j : ↥(blockCoal i.val),
              ∑ r : Fin (P.rowDim i.val), ∑ q : Fin (Q.rowDim j.val),
                (wP i r * wQ i j q) * (Q.matrix j.val q 0 * P.matrix i.val r 0) := by
            rw [← hsum_active fun i j r q =>
              (wP i r * wQ i j q) * (Q.matrix j.val q 0 * P.matrix i.val r 0)]
            refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun rq _ => ?_
            dsimp only [w, blockCompose, Matrix.of_apply]
            by_cases hi : (finProdFinEquiv.symm idx.val).fst ∈ outerCoal
            · simp only [hi, ↓reduceDIte]
              rfl
            · simp only [hi, ↓reduceDIte, zero_mul]
        _ = ∑ i : ↥outerCoal, ∑ r : Fin (P.rowDim i.val),
              (wP i r * P.matrix i.val r 0) *
                (∑ j : ↥(blockCoal i.val), ∑ q : Fin (Q.rowDim j.val),
                  wQ i j q * Q.matrix j.val q 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => by ring
        _ = 1 := by simp only [hQ0, mul_one, hP0]
    · rw [target, Pi.single_eq_of_ne (Fin.succ_ne_zero col')]
      refine Fin.addCases (fun cP => ?_) (fun cAux => ?_) col'
      · calc (∑ idx : ↥s, ∑ rq : Fin ((P.blockCompose Q).rowDim idx.val),
                w idx rq * (P.blockCompose Q).matrix idx.val rq (Fin.castAdd _ cP).succ)
            = ∑ i : ↥outerCoal, ∑ j : ↥(blockCoal i.val),
                ∑ r : Fin (P.rowDim i.val), ∑ q : Fin (Q.rowDim j.val),
                  (wP i r * wQ i j q) * (Q.matrix j.val q 0 * P.matrix i.val r cP.succ) := by
              rw [← hsum_active fun i j r q =>
                (wP i r * wQ i j q) * (Q.matrix j.val q 0 * P.matrix i.val r cP.succ)]
              refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun rq _ => ?_
              dsimp only [w, blockCompose, Matrix.of_apply]
              by_cases hi : (finProdFinEquiv.symm idx.val).fst ∈ outerCoal
              · simp only [hi, ↓reduceDIte, Fin.cases_succ, Fin.addCases_left]
              · simp only [hi, ↓reduceDIte, zero_mul]
          _ = ∑ i : ↥outerCoal, ∑ r : Fin (P.rowDim i.val),
                (wP i r * P.matrix i.val r cP.succ) *
                  (∑ j : ↥(blockCoal i.val), ∑ q : Fin (Q.rowDim j.val),
                    wQ i j q * Q.matrix j.val q 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => by ring
          _ = 0 := by simp only [hQ0, mul_one, hPsucc cP]
      · set aux := finProdFinEquiv.symm cAux
        set rowIdx : (i : Fin m) × Fin (P.rowDim i) :=
          finSigmaFinEquiv.symm (aux.fst.cast hcast_eq)
        calc (∑ idx : ↥s, ∑ rq : Fin ((P.blockCompose Q).rowDim idx.val),
                w idx rq * (P.blockCompose Q).matrix idx.val rq (Fin.natAdd _ cAux).succ)
            = ∑ i : ↥outerCoal, ∑ j : ↥(blockCoal i.val),
                ∑ r : Fin (P.rowDim i.val), ∑ q : Fin (Q.rowDim j.val),
                  (wP i r * wQ i j q) *
                    (if rowIdx = ⟨i.val, r⟩ then Q.matrix j.val q aux.snd.succ else 0) := by
              rw [← hsum_active fun i j r q =>
                (wP i r * wQ i j q) *
                  (if rowIdx = ⟨i.val, r⟩ then Q.matrix j.val q aux.snd.succ else 0)]
              refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun rq _ => ?_
              dsimp only [w, blockCompose, Matrix.of_apply]
              by_cases hi : (finProdFinEquiv.symm idx.val).fst ∈ outerCoal
              · simp only [hi, ↓reduceDIte, Fin.cases_succ, Fin.addCases_right]
                rfl
              · simp only [hi, ↓reduceDIte, zero_mul]
          _ = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun r _ => ?_
              by_cases hrow : rowIdx = ⟨i.val, r⟩
              · simp only [hrow, ↓reduceIte]
                calc (∑ j : ↥(blockCoal i.val), ∑ q : Fin (Q.rowDim j.val),
                        (wP i r * wQ i j q) * Q.matrix j.val q aux.snd.succ)
                    = wP i r * ∑ j : ↥(blockCoal i.val), ∑ q : Fin (Q.rowDim j.val),
                        wQ i j q * Q.matrix j.val q aux.snd.succ := by
                      simp only [Finset.mul_sum, mul_assoc]
                  _ = 0 := by rw [hQsucc i aux.snd, mul_zero]
              · simp [hrow]

/-- Bitstring acceptance law for `P.blockCompose Q`: `P.blockCompose Q` computes the block
composition of the Boolean functions computed by `P` and `Q`. -/
theorem accepts_blockCompose {F : Type*} [Field F] {m k : ℕ}
    (P : MonotoneSpanProgram F (Fin m)) (Q : MonotoneSpanProgram F (Fin k))
    (x : BitString (m * k)) :
    (P.blockCompose Q).Accepts (Finset.univ.filter fun idx => x idx = true) ↔
      P.Accepts (@Finset.filter (Fin m)
        (fun i => Q.Accepts (Finset.univ.filter fun j : Fin k => BitString.block x i j = true))
        (Classical.decPred _) Finset.univ) := by
  classical
  rw [accepts_blockCompose_coalition]
  refine Iff.of_eq (congrArg P.Accepts ?_)
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hblk :
      (Finset.univ.filter fun j : Fin k => x (finProdFinEquiv (i, j)) = true) =
      Finset.univ.filter fun j : Fin k => BitString.block x i j = true := rfl
  rw [hblk]

/-- Dummy-witness accepting coalition embedding for block composition: block `i` receives `x₂ a`
when `i ∈ x₁ u` and `∅` (the all-false dummy block) otherwise. -/
@[expose] def blockComposeAlice {U₁ U₂ : Type*} {m k : ℕ}
    (x₁ : U₁ → Finset (Fin m)) (x₂ : U₂ → Finset (Fin k)) :
    U₁ × U₂ → Finset (Fin (m * k)) :=
  fun p => Finset.univ.filter fun idx =>
    (finProdFinEquiv.symm idx).fst ∈ x₁ p.fst ∧ (finProdFinEquiv.symm idx).snd ∈ x₂ p.snd

/-- Dummy-witness rejecting coalition embedding for block composition: block `i` receives
`Finset.univ` (the all-true dummy block) when `i ∈ y₁ v` and `y₂ b` otherwise. -/
@[expose] def blockComposeBob {V₁ V₂ : Type*} {m k : ℕ}
    (y₁ : V₁ → Finset (Fin m)) (y₂ : V₂ → Finset (Fin k)) :
    V₁ × V₂ → Finset (Fin (m * k)) :=
  fun q => Finset.univ.filter fun idx =>
    (finProdFinEquiv.symm idx).fst ∈ y₁ q.fst ∨ (finProdFinEquiv.symm idx).snd ∈ y₂ q.snd

/-- Exact Kronecker factorization of positive witness slices under the dummy-witness block
composition embeddings over any commutative ring `F`. -/
theorem posWitnessSlice_blockCompose_kronecker
    {F U₁ V₁ U₂ V₂ : Type*} [CommRing F] {m k : ℕ}
    (x₁ : U₁ → Finset (Fin m)) (y₁ : V₁ → Finset (Fin m))
    (x₂ : U₂ → Finset (Fin k)) (y₂ : V₂ → Finset (Fin k))
    (A : Matrix U₁ V₁ F) (B : Matrix U₂ V₂ F) (i : Fin m) (j : Fin k) :
    posWitnessSlice (blockComposeAlice x₁ x₂) (blockComposeBob y₁ y₂)
      (A ⊗ₖ B) (finProdFinEquiv (i, j)) =
    posWitnessSlice x₁ y₁ A i ⊗ₖ posWitnessSlice x₂ y₂ B j := by
  ext ⟨u, a⟩ ⟨v, b⟩
  simp only [posWitnessSlice, witnessMatrix, blockComposeAlice, blockComposeBob,
    Matrix.kroneckerMap_apply, Matrix.of_apply, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.symm_apply_apply, decide_eq_true_eq, decide_eq_false_iff_not, not_or]
  by_cases h1 : i ∈ x₁ u <;> by_cases h2 : i ∈ y₁ v <;>
    by_cases h3 : j ∈ x₂ a <;> by_cases h4 : j ∈ y₂ b <;>
    simp [h1, h2, h3, h4]

/-- Exact Kronecker multiplicativity of Gál's rank lower bound under `BooleanFunction.blockCompose`
over every field `F`: any monotone span program computing `f ⋄ g` has size bounded below by the
product of the Gál rank ratios of `A` on `f` and `B` on `g`. -/
theorem rank_blockCompose_kronecker_multiplicative
    {F U₁ V₁ U₂ V₂ : Type*} [Field F] [Finite U₁] [Finite V₁] [Finite U₂] [Finite V₂] {m k : ℕ}
    {f : BooleanFunction m} {g : BooleanFunction k}
    (hg0 : g (fun _ => false) = false) (hg1 : g (fun _ => true) = true)
    (x₁ : U₁ → BitString m) (y₁ : V₁ → BitString m)
    (x₂ : U₂ → BitString k) (y₂ : V₂ → BitString k)
    (hx₁ : ∀ u, f (x₁ u) = true) (hy₁ : ∀ v, f (y₁ v) = false)
    (hx₂ : ∀ a, g (x₂ a) = true) (hy₂ : ∀ b, g (y₂ b) = false)
    (A : Matrix U₁ V₁ F) (B : Matrix U₂ V₂ F)
    (P : MonotoneSpanProgram F (Fin (m * k)))
    (hP : ∀ x : BitString (m * k),
      P.Accepts (Finset.univ.filter fun idx => x idx = true) ↔
        (BooleanFunction.blockCompose f g) x = true) :
    A.rank * B.rank ≤
      P.size *
        Finset.univ.sup (fun i : Fin m =>
          (posWitnessSlice (fun u => Finset.univ.filter fun i => x₁ u i = true)
            (fun v => Finset.univ.filter fun i => y₁ v i = true) A i).rank) *
        Finset.univ.sup (fun j : Fin k =>
          (posWitnessSlice (fun a => Finset.univ.filter fun j => x₂ a j = true)
            (fun b => Finset.univ.filter fun j => y₂ b j = true) B j).rank) := by
  let sx₁ (u : U₁) : Finset (Fin m) := Finset.univ.filter fun i => x₁ u i = true
  let sy₁ (v : V₁) : Finset (Fin m) := Finset.univ.filter fun i => y₁ v i = true
  let sx₂ (a : U₂) : Finset (Fin k) := Finset.univ.filter fun j => x₂ a j = true
  let sy₂ (b : V₂) : Finset (Fin k) := Finset.univ.filter fun j => y₂ b j = true
  have hacc : ∀ p : U₁ × U₂, P.Accepts (blockComposeAlice sx₁ sx₂ p) := by
    rintro ⟨u, a⟩
    let X : BitString (m * k) := fun idx =>
      x₁ u (finProdFinEquiv.symm idx).fst && x₂ a (finProdFinEquiv.symm idx).snd
    have hfilt : blockComposeAlice sx₁ sx₂ (u, a) = Finset.univ.filter fun idx => X idx = true := by
      ext idx
      simp [blockComposeAlice, sx₁, sx₂, X]
    rw [hfilt, hP X, BooleanFunction.blockCompose_apply]
    have hblk : (fun i : Fin m => g (BitString.block X i)) = x₁ u := by
      funext i
      cases hxi : x₁ u i
      · have hbi : BitString.block X i = fun _ => false := by
          funext j
          change (x₁ u (finProdFinEquiv.symm (finProdFinEquiv (i, j))).fst &&
            x₂ a (finProdFinEquiv.symm (finProdFinEquiv (i, j))).snd) = false
          simp [hxi]
        rw [hbi, hg0]
      · have hbi : BitString.block X i = x₂ a := by
          funext j
          change (x₁ u (finProdFinEquiv.symm (finProdFinEquiv (i, j))).fst &&
            x₂ a (finProdFinEquiv.symm (finProdFinEquiv (i, j))).snd) = x₂ a j
          simp [hxi]
        rw [hbi, hx₂ a]
    rw [hblk, hx₁ u]
  have hrej : ∀ q : V₁ × V₂, ¬ P.Accepts (blockComposeBob sy₁ sy₂ q) := by
    rintro ⟨v, b⟩
    let Y : BitString (m * k) := fun idx =>
      y₁ v (finProdFinEquiv.symm idx).fst || y₂ b (finProdFinEquiv.symm idx).snd
    have hfilt : blockComposeBob sy₁ sy₂ (v, b) = Finset.univ.filter fun idx => Y idx = true := by
      ext idx
      simp [blockComposeBob, sy₁, sy₂, Y]
    rw [hfilt, hP Y, BooleanFunction.blockCompose_apply]
    have hblk : (fun i : Fin m => g (BitString.block Y i)) = y₁ v := by
      funext i
      cases hyi : y₁ v i
      · have hbi : BitString.block Y i = y₂ b := by
          funext j
          change (y₁ v (finProdFinEquiv.symm (finProdFinEquiv (i, j))).fst ||
            y₂ b (finProdFinEquiv.symm (finProdFinEquiv (i, j))).snd) = y₂ b j
          simp [hyi]
        rw [hbi, hy₂ b]
      · have hbi : BitString.block Y i = fun _ => true := by
          funext j
          change (y₁ v (finProdFinEquiv.symm (finProdFinEquiv (i, j))).fst ||
            y₂ b (finProdFinEquiv.symm (finProdFinEquiv (i, j))).snd) = true
          simp [hyi]
        rw [hbi, hg1]
    rw [hblk, hy₁ v]
    decide
  have hgal := P.rank_le_size_mul_sup_rank_posWitnessSlice
    (blockComposeAlice sx₁ sx₂) (blockComposeBob sy₁ sy₂) hacc hrej (A ⊗ₖ B)
  rw [Matrix.rank_kronecker] at hgal
  have hsup :
      Finset.univ.sup (fun idx : Fin (m * k) =>
        (posWitnessSlice (blockComposeAlice sx₁ sx₂) (blockComposeBob sy₁ sy₂) (A ⊗ₖ B) idx).rank) ≤
      Finset.univ.sup (fun i : Fin m => (posWitnessSlice sx₁ sy₁ A i).rank) *
        Finset.univ.sup (fun j : Fin k => (posWitnessSlice sx₂ sy₂ B j).rank) := by
    refine Finset.sup_le fun idx _ => ?_
    set p := finProdFinEquiv.symm idx with hp
    have hidx : idx = finProdFinEquiv (p.fst, p.snd) := by
      rw [Prod.mk.eta, hp, Equiv.apply_symm_apply]
    rw [hidx, posWitnessSlice_blockCompose_kronecker, Matrix.rank_kronecker]
    exact Nat.mul_le_mul
      (Finset.le_sup (f := fun i : Fin m => (posWitnessSlice sx₁ sy₁ A i).rank)
        (Finset.mem_univ p.fst))
      (Finset.le_sup (f := fun j : Fin k => (posWitnessSlice sx₂ sy₂ B j).rank)
        (Finset.mem_univ p.snd))
  calc A.rank * B.rank
      ≤ P.size * Finset.univ.sup (fun idx : Fin (m * k) =>
          (posWitnessSlice (blockComposeAlice sx₁ sx₂) (blockComposeBob sy₁ sy₂)
            (A ⊗ₖ B) idx).rank) := hgal
    _ ≤ P.size * (Finset.univ.sup (fun i : Fin m => (posWitnessSlice sx₁ sy₁ A i).rank) *
          Finset.univ.sup (fun j : Fin k => (posWitnessSlice sx₂ sy₂ B j).rank)) :=
        Nat.mul_le_mul_left _ hsup
    _ = P.size * Finset.univ.sup (fun i : Fin m => (posWitnessSlice sx₁ sy₁ A i).rank) *
          Finset.univ.sup (fun j : Fin k => (posWitnessSlice sx₂ sy₂ B j).rank) := by
        rw [Nat.mul_assoc]

/-- Monotone formula depth transfer: any monotone span program size lower bound `R` for a Boolean
function `f` rejecting `0^n` implies `Nat.clog 2 R ≤ Monotone.eformulaDepth f`. -/
theorem clog_le_eformulaDepth_of_mSP_lowerBound (F : Type*) [Field F] {n R : ℕ}
    {f : BooleanFunction n} (h0 : f (fun _ => false) = false)
    (hlb : ∀ P : MonotoneSpanProgram F (Fin n),
      (∀ x, P.Accepts (Finset.univ.filter fun i => x i = true) ↔ f x = true) → R ≤ P.size) :
    ((Nat.clog 2 R : ℕ) : ℕ∞) ≤ Monotone.eformulaDepth f := by
  refine Formula.le_minDepthWith_iff.mpr fun φ hφ => ?_
  have hφ0 : φ.eval Monotone.interpretation (fun _ => false) = false := by
    rw [hφ, h0]
  obtain ⟨P, hPsize, hPacc⟩ := exists_monotoneSpanProgram_of_formula F φ hφ0
  have hR : R ≤ φ.leafSize :=
    (hlb P fun x => (hPacc x).trans (by rw [hφ])).trans hPsize
  have hleaf : φ.leafSize ≤ 2 ^ φ.depthWith Monotone.binaryCost := by
    have hmap := Boolean.leafSize_le_two_pow_depthWith_binaryCost (φ.mapOp Monotone.toDeMorgan)
    rw [Formula.leafSize_mapOp, Formula.depthWith_mapOp] at hmap
    simpa only [show Boolean.binaryCost ∘ Monotone.toDeMorgan = Monotone.binaryCost from
      funext Monotone.binaryCost_toDeMorgan] using hmap
  have hclog : Nat.clog 2 R ≤ φ.depthWith Monotone.binaryCost :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (hR.trans hleaf)
  exact_mod_cast hclog

/-- Minimal accepting coalitions of `MAJ_3`: `{1, 2}`, `{0, 2}`, `{0, 1}`. -/
@[expose] def maj3Alice : Fin 3 → Finset (Fin 3) :=
  fun a => Finset.univ.erase a

/-- Maximal rejecting coalitions of `MAJ_3`: `{0}`, `{1}`, `{2}`. -/
@[expose] def maj3Bob : Fin 3 → Finset (Fin 3) :=
  fun b => {b}

/-- Dummy-witness accepting coalitions for `MAJ_3 ⋄ MAJ_3`. -/
@[expose] def maj3CompAlice : Fin 3 × Fin 3 → Finset (Fin 9) :=
  blockComposeAlice maj3Alice maj3Alice

/-- Dummy-witness rejecting coalitions for `MAJ_3 ⋄ MAJ_3`. -/
@[expose] def maj3CompBob : Fin 3 × Fin 3 → Finset (Fin 9) :=
  blockComposeBob maj3Bob maj3Bob

private theorem rank_cycle3_and_posSlice {F : Type*} [Field F] :
    let P3 : Matrix (Fin 3) (Fin 3) F := Matrix.of fun a b => if b = a + 1 then 1 else 0
    P3.rank = 3 ∧
      ∀ i : Fin 3, (posWitnessSlice maj3Alice maj3Bob P3 i).rank = 1 := by
  intro P3
  have hP3_unit : IsUnit P3 := by
    let Q3 : Matrix (Fin 3) (Fin 3) F := Matrix.of fun a b => if a = b + 1 then 1 else 0
    refine isUnit_iff_exists_inv.mpr ⟨Q3, ?_⟩
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, P3, Q3]
    rw [Finset.sum_eq_single (a + 1)]
    · by_cases hab : a = b
      · subst hab; simp
      · have hne : a + 1 ≠ b + 1 := fun h => hab (add_right_cancel h)
        simp [hab, hne]
    · intro c _ hc
      simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP3_rank : P3.rank = 3 := by
    simpa using Matrix.rank_of_isUnit P3 hP3_unit
  refine ⟨hP3_rank, fun i => ?_⟩
  let a₀ : Fin 3 := i + 1
  let b₀ : Fin 3 := i + 2
  have ha₀_ne : a₀ ≠ i := by fin_cases i <;> decide
  have hb₀_ne : b₀ ≠ i := by fin_cases i <;> decide
  have hslice_eq :
      posWitnessSlice maj3Alice maj3Bob P3 i =
        Matrix.of fun a b => if a = a₀ ∧ b = b₀ then (1 : F) else 0 := by
    ext a b
    simp only [posWitnessSlice, witnessMatrix, maj3Alice, maj3Bob, P3, Matrix.of_apply,
      Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton, decide_eq_true_eq,
      decide_eq_false_iff_not]
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [a₀, b₀]
  have hle1 : (posWitnessSlice maj3Alice maj3Bob P3 i).rank ≤ 1 := by
    rw [hslice_eq]
    exact rank_single_row_le_one _ a₀ (fun a b ha => by simp [ha])
  have hne0 : posWitnessSlice maj3Alice maj3Bob P3 i ≠ 0 := by
    intro h0
    have hval := congrFun (congrFun h0 a₀) b₀
    rw [hslice_eq] at hval
    simp at hval
  have hge1 : 1 ≤ (posWitnessSlice maj3Alice maj3Bob P3 i).rank := by
    have := Matrix.rank_eq_zero_iff.not.mpr hne0
    omega
  omega

private theorem ite_nested_eq_of_iff {α : Type*} {P Q R : Prop}
    [instP : Decidable P] [instQ : Decidable Q] [instR : Decidable R]
    (x y : α) (h : P ∧ Q ↔ R) :
    (if P then if Q then x else y else y) = if R then x else y := by
  cases instP with
  | isFalse hP =>
    cases instR with
    | isFalse _ => rfl
    | isTrue hR => exact absurd (h.mpr hR).1 hP
  | isTrue hP =>
    cases instQ with
    | isFalse hQ =>
      cases instR with
      | isFalse _ => rfl
      | isTrue hR => exact absurd (h.mpr hR).2 hQ
    | isTrue hQ =>
      cases instR with
      | isFalse hR => exact absurd (h.mp ⟨hP, hQ⟩) hR
      | isTrue _ => rfl

private theorem ite_or_eq_add_of_disjoint {α : Type*} [AddZeroClass α] {P Q : Prop}
    [instPQ : Decidable (P ∨ Q)] [instP : Decidable P] [instQ : Decidable Q]
    (x : α) (h : ¬ (P ∧ Q)) :
    (if P ∨ Q then x else 0) = (if P then x else 0) + (if Q then x else 0) := by
  cases instP with
  | isTrue hP =>
    cases instQ with
    | isTrue hQ => exact absurd ⟨hP, hQ⟩ h
    | isFalse _ =>
      cases instPQ with
      | isTrue _ => exact (add_zero x).symm
      | isFalse hPQ => exact absurd (Or.inl hP) hPQ
  | isFalse hP =>
    cases instQ with
    | isTrue hQ =>
      cases instPQ with
      | isTrue _ => exact (zero_add x).symm
      | isFalse hPQ => exact absurd (Or.inr hQ) hPQ
    | isFalse hQ =>
      cases instPQ with
      | isTrue hPQ => exact absurd hPQ (not_or.mpr ⟨hP, hQ⟩)
      | isFalse _ => exact (add_zero 0).symm

/-- Explicit counterexample showing Kronecker dummy-witness lifting fails on `negWitnessSlice` over
every field `F`: for `P₃ ⊗ₖ P₃` on `MAJ_3 ⋄ MAJ_3`, the matrix has rank `9` and all nine positive
witness slices have rank `1`, whereas all nine negative witness slices blow up to rank `2`. -/
theorem negWitnessSlice_blockCompose_kronecker_blowup (F : Type*) [Field F] :
    ∃ A : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) F,
      A.rank = 9 ∧
      (∀ idx : Fin 9, (posWitnessSlice maj3CompAlice maj3CompBob A idx).rank = 1) ∧
      (∀ idx : Fin 9, (negWitnessSlice maj3CompAlice maj3CompBob A idx).rank = 2) := by
  let P3 : Matrix (Fin 3) (Fin 3) F := Matrix.of fun a b => if b = a + 1 then 1 else 0
  obtain ⟨hP3_rk, hP3_pos⟩ := rank_cycle3_and_posSlice (F := F)
  refine ⟨P3 ⊗ₖ P3, ?_, ?_, ?_⟩
  · rw [Matrix.rank_kronecker, hP3_rk]
  · intro idx
    set p : Fin 3 × Fin 3 := (finProdFinEquiv (m := 3) (n := 3)).symm idx with hp
    have hidx : idx = finProdFinEquiv (m := 3) (n := 3) (p.fst, p.snd) := by
      rw [Prod.mk.eta, hp, Equiv.apply_symm_apply]
    rw [hidx, maj3CompAlice, maj3CompBob, posWitnessSlice_blockCompose_kronecker,
      Matrix.rank_kronecker, hP3_pos p.fst, hP3_pos p.snd]
  · intro idx
    obtain ⟨⟨i, j⟩, hp⟩ : ∃ p : Fin 3 × Fin 3, (finProdFinEquiv (m := 3) (n := 3)).symm idx = p :=
      ⟨_, rfl⟩
    have hidx : idx = finProdFinEquiv (m := 3) (n := 3) (i, j) := by
      rw [← hp, Equiv.apply_symm_apply]
    let r₁ : Fin 3 × Fin 3 := (i, j + 2)
    let c₁ : Fin 3 × Fin 3 := (i + 1, j)
    let r₂ : Fin 3 × Fin 3 := (i + 2, j)
    let c₂ : Fin 3 × Fin 3 := (i, j + 1)
    have hsucc_ne : ∀ x : Fin 3, x + 1 ≠ x := by decide
    have hadd2_ne : ∀ x : Fin 3, x ≠ x + 2 := by decide
    have hsucc_eq : ∀ x y : Fin 3, x + 1 = y ↔ x = y + 2 := by decide
    have hr_ne : r₁ ≠ r₂ := fun h => hadd2_ne i (congrArg Prod.fst h)
    have hc_ne : c₁ ≠ c₂ := fun h => hsucc_ne i (congrArg Prod.fst h)
    let N := negWitnessSlice maj3CompAlice maj3CompBob (P3 ⊗ₖ P3) idx
    have hN_apply (r c : Fin 3 × Fin 3) :
        N r c = if (r = r₁ ∧ c = c₁) ∨ (r = r₂ ∧ c = c₂) then (1 : F) else 0 := by
      rcases r with ⟨u, a⟩
      rcases c with ⟨v, b⟩
      dsimp only [N]
      rw [hidx]
      simp only [negWitnessSlice, witnessMatrix, maj3CompAlice, maj3CompBob, blockComposeAlice,
        blockComposeBob, maj3Alice, maj3Bob, Matrix.kroneckerMap_apply, P3, Matrix.of_apply,
        Finset.mem_filter, Finset.mem_univ, true_and, and_true, Equiv.symm_apply_apply,
        Finset.mem_erase, Finset.mem_singleton, Bool.not_eq_true', Bool.not_eq_false',
        decide_eq_false_iff_not, decide_eq_true_eq]
      have hiff :
          (¬ (i ≠ u ∧ j ≠ a) ∧ (i = v ∨ j = b)) ∧ (v = u + 1 ∧ b = a + 1) ↔
            ((u, a) = r₁ ∧ (v, b) = c₁) ∨ ((u, a) = r₂ ∧ (v, b) = c₂) := by
        constructor
        · rintro ⟨⟨hna, hvb⟩, hv, hb⟩
          have hua : u = i ∨ a = j := by
            by_cases hu : u = i
            · exact Or.inl hu
            · exact Or.inr (by
                by_contra ha
                exact hna ⟨Ne.symm hu, Ne.symm ha⟩)
          rcases hua with rfl | rfl
          · have hbi : j = b := hvb.resolve_left fun h => hsucc_ne u (hv.symm.trans h.symm)
            have ha2 : a = j + 2 := (hsucc_eq a j).mp (hb.symm.trans hbi.symm)
            exact Or.inl ⟨Prod.ext rfl ha2, Prod.ext hv hbi.symm⟩
          · have hvi : i = v := hvb.resolve_right fun h => hsucc_ne a (hb.symm.trans h.symm)
            have hu2 : u = i + 2 := (hsucc_eq u i).mp (hv.symm.trans hvi.symm)
            exact Or.inr ⟨Prod.ext hu2 rfl, Prod.ext hvi.symm hb⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rcases Prod.mk.inj h1 with ⟨hu, ha⟩
            rcases Prod.mk.inj h2 with ⟨hv, hb⟩
            rw [hu, ha, hv, hb]
            exact ⟨⟨fun h => h.1 rfl, Or.inr rfl⟩, rfl, ((hsucc_eq (j + 2) j).mpr rfl).symm⟩
          · rcases Prod.mk.inj h1 with ⟨hu, ha⟩
            rcases Prod.mk.inj h2 with ⟨hv, hb⟩
            rw [hu, ha, hv, hb]
            exact ⟨⟨fun h => h.2 rfl, Or.inl rfl⟩, ((hsucc_eq (i + 2) i).mpr rfl).symm, rfl⟩
      have hprod : (if v = u + 1 then (1 : F) else 0) * (if b = a + 1 then 1 else 0) =
          if v = u + 1 ∧ b = a + 1 then 1 else 0 := by
        by_cases hv : v = u + 1 <;> by_cases hb : b = a + 1 <;> simp [hv, hb]
      rw [hprod]
      exact ite_nested_eq_of_iff 1 0 hiff
    -- Upper bound: `N = E₁ + E₂`, each supported on a single row.
    let E₁ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) F :=
      Matrix.of fun r c => if r = r₁ ∧ c = c₁ then 1 else 0
    let E₂ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) F :=
      Matrix.of fun r c => if r = r₂ ∧ c = c₂ then 1 else 0
    have hN_eq : N = E₁ + E₂ := by
      ext r c
      rw [hN_apply, Matrix.add_apply]
      simp only [E₁, E₂, Matrix.of_apply]
      exact ite_or_eq_add_of_disjoint 1 (fun ⟨h1, h2⟩ => hr_ne (h1.1.symm.trans h2.1))
    have hle2 : N.rank ≤ 2 := by
      rw [hN_eq]
      exact (Matrix.rank_add_le E₁ E₂).trans
        (Nat.add_le_add
          (rank_single_row_le_one E₁ r₁ (fun r c hr => by simp [E₁, hr]))
          (rank_single_row_le_one E₂ r₂ (fun r c hr => by simp [E₂, hr])))
    -- Lower bound: the `2 × 2` submatrix on `![r₁, r₂]` and `![c₁, c₂]` is the identity matrix.
    have hsub_id : N.submatrix ![r₁, r₂] ![c₁, c₂] = (1 : Matrix (Fin 2) (Fin 2) F) := by
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.one_apply]
      rw [hN_apply]
      fin_cases a <;> fin_cases b <;> simp [hr_ne, hr_ne.symm, hc_ne, hc_ne.symm]
    have hge2 : 2 ≤ N.rank := by
      have h1 : (N.submatrix ![r₁, r₂] ![c₁, c₂]).rank = 2 := by
        rw [hsub_id, Matrix.rank_one, Fintype.card_fin]
      exact h1 ▸ Matrix.rank_submatrix_le N ![r₁, r₂] ![c₁, c₂]
    exact le_antisymm hle2 hge2

end BlockComposition

/-! ### Section 5: Non-monotone span programs on `Fin n × Bool` and Razborov's `4 n` barrier -/

section NonMonotoneSpanPrograms

/-- The literal coalition of `x : BitString n`: all pairs `(i, x i)` in `Fin n × Bool`.
Evaluating a `MonotoneSpanProgram F (Fin n × Bool)` on `literalCoalition x` represents a general
(non-monotone) span program over `F` without introducing a parallel structure. -/
@[expose] def literalCoalition {n : ℕ} (x : BitString n) : Finset (Fin n × Bool) :=
  Finset.univ.image fun i : Fin n => (i, x i)

@[simp]
theorem mem_literalCoalition {n : ℕ} (x : BitString n) (p : Fin n × Bool) :
    p ∈ literalCoalition x ↔ x p.fst = p.snd := by
  simp only [literalCoalition, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    have h1 := congrArg Prod.fst hi
    have h2 := congrArg Prod.snd hi
    dsimp only at h1 h2
    subst h1
    exact h2
  · intro h
    exact ⟨p.fst, Prod.ext rfl h⟩

private def evalSigned {n : ℕ} (pol : Bool) (φ : Formula Boolean.signature n)
    (x : BitString n) : Bool :=
  if pol then φ.eval Boolean.interpretation x else !(φ.eval Boolean.interpretation x)

private theorem exists_spanProgram_of_signed_and (F : Type*) [Field F] {n L₀ L₁ : ℕ}
    {g g₀ g₁ : BitString n → Bool}
    (hg : ∀ x, g x = (g₀ x && g₁ x)) (hnc : ∃ y, g y = false)
    (ih₀ : (∃ y, g₀ y = false) →
      ∃ P₀ : MonotoneSpanProgram F (Fin n × Bool),
        P₀.size ≤ L₀ ∧ ∀ x, P₀.Accepts (literalCoalition x) ↔ g₀ x = true)
    (ih₁ : (∃ y, g₁ y = false) →
      ∃ P₁ : MonotoneSpanProgram F (Fin n × Bool),
        P₁.size ≤ L₁ ∧ ∀ x, P₁.Accepts (literalCoalition x) ↔ g₁ x = true) :
    ∃ P : MonotoneSpanProgram F (Fin n × Bool),
      P.size ≤ L₀ + L₁ ∧ ∀ x, P.Accepts (literalCoalition x) ↔ g x = true := by
  by_cases hall0 : ∀ x, g₀ x = true
  · have hnc1 : ∃ y, g₁ y = false := by
      obtain ⟨y, hy⟩ := hnc
      refine ⟨y, ?_⟩
      rw [hg y, hall0 y, Bool.true_and] at hy
      exact hy
    obtain ⟨P₁, hsz₁, hacc₁⟩ := ih₁ hnc1
    refine ⟨P₁, by omega, fun x => ?_⟩
    rw [hacc₁ x, hg x, hall0 x, Bool.true_and]
  · push Not at hall0
    obtain ⟨y₀, hy₀⟩ := hall0
    have hnc0 : ∃ y, g₀ y = false := ⟨y₀, Bool.eq_false_iff.mpr hy₀⟩
    by_cases hall1 : ∀ x, g₁ x = true
    · obtain ⟨P₀, hsz₀, hacc₀⟩ := ih₀ hnc0
      refine ⟨P₀, by omega, fun x => ?_⟩
      rw [hacc₀ x, hg x, hall1 x, Bool.and_true]
    · push Not at hall1
      obtain ⟨y₁, hy₁⟩ := hall1
      obtain ⟨P₀, hsz₀, hacc₀⟩ := ih₀ hnc0
      obtain ⟨P₁, hsz₁, hacc₁⟩ := ih₁ ⟨y₁, Bool.eq_false_iff.mpr hy₁⟩
      refine ⟨P₀.and P₁, (size_and P₀ P₁).trans_le (Nat.add_le_add hsz₀ hsz₁), fun x => ?_⟩
      simp [hacc₀, hacc₁, hg x]

private theorem exists_spanProgram_of_signed_or (F : Type*) [Field F] {n L₀ L₁ : ℕ}
    {g g₀ g₁ : BitString n → Bool}
    (hg : ∀ x, g x = (g₀ x || g₁ x)) (hnc : ∃ y, g y = false)
    (ih₀ : (∃ y, g₀ y = false) →
      ∃ P₀ : MonotoneSpanProgram F (Fin n × Bool),
        P₀.size ≤ L₀ ∧ ∀ x, P₀.Accepts (literalCoalition x) ↔ g₀ x = true)
    (ih₁ : (∃ y, g₁ y = false) →
      ∃ P₁ : MonotoneSpanProgram F (Fin n × Bool),
        P₁.size ≤ L₁ ∧ ∀ x, P₁.Accepts (literalCoalition x) ↔ g₁ x = true) :
    ∃ P : MonotoneSpanProgram F (Fin n × Bool),
      P.size ≤ L₀ + L₁ ∧ ∀ x, P.Accepts (literalCoalition x) ↔ g x = true := by
  obtain ⟨y, hy⟩ := hnc
  rw [hg y, Bool.or_eq_false_iff] at hy
  obtain ⟨P₀, hsz₀, hacc₀⟩ := ih₀ ⟨y, hy.1⟩
  obtain ⟨P₁, hsz₁, hacc₁⟩ := ih₁ ⟨y, hy.2⟩
  refine ⟨P₀.or P₁, (size_or P₀ P₁).trans_le (Nat.add_le_add hsz₀ hsz₁), fun x => ?_⟩
  simp [hacc₀, hacc₁, hg x]

private theorem exists_spanProgram_of_deMorganFormula_signed (F : Type*) [Field F] {n : ℕ}
    (φ : Formula Boolean.signature n) :
    ∀ (pol : Bool), (∃ y, evalSigned pol φ y = false) →
      ∃ P : MonotoneSpanProgram F (Fin n × Bool),
        P.size ≤ φ.leafSize ∧
        ∀ x : BitString n, P.Accepts (literalCoalition x) ↔ evalSigned pol φ x = true := by
  induction φ with
  | input i =>
    intro pol _
    let P : MonotoneSpanProgram F (Fin n × Bool) :=
      { tailDim := 0
        rowDim := fun p => if p = (i, pol) then 1 else 0
        matrix := fun _ => Matrix.of fun _ _ => 1 }
    refine ⟨P, by simp [size, P], fun x => ⟨?_, ?_⟩⟩
    · intro hacc
      by_contra hne
      have hxp : x i ≠ pol := by
        cases pol <;> cases hxi : x i <;> simp [evalSigned, hxi] at hne ⊢
      refine P.not_accepts_of_exists_nullVector (fun _ => 1) rfl (fun p hp => ?_) hacc
      have hp_ne : p ≠ (i, pol) := by
        intro heq
        subst heq
        exact hxp ((mem_literalCoalition x (i, pol)).mp hp)
      ext r
      have hr : r.val < 0 := by simpa [P, hp_ne] using r.isLt
      exact absurd hr (Nat.not_lt_zero _)
    · intro htrue
      have hxi : x i = pol := by
        cases pol <;> cases hx : x i <;> simp [evalSigned, hx] at htrue ⊢
      have hmem : (i, pol) ∈ literalCoalition x := (mem_literalCoalition x (i, pol)).mpr hxi
      rw [P.accepts_iff_exists_vecMul]
      refine ⟨fun p _ => if p.val = (i, pol) then 1 else 0, ?_⟩
      ext c
      have hc : c = 0 := Fin.ext (Nat.lt_one_iff.mp c.isLt)
      subst hc
      simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, P, Matrix.of_apply, target,
        Pi.single_eq_same]
      rw [Finset.sum_eq_single ⟨(i, pol), hmem⟩]
      · simp
      · intro p _ hp
        have hp' : p.val ≠ (i, pol) := fun h => hp (Subtype.ext h)
        simp [hp']
      · intro h; exact absurd (Finset.mem_univ _) h
  | gate op args ih =>
    intro pol hnc
    cases op with
    | const b =>
      have hfalse : (if pol then b else !b) = false := by
        obtain ⟨y, hy⟩ := hnc
        simpa [evalSigned, Boolean.interpretation] using hy
      let P : MonotoneSpanProgram F (Fin n × Bool) :=
        { tailDim := 0
          rowDim := fun _ => 0
          matrix := fun _ => Matrix.of fun r _ => Fin.elim0 r }
      refine ⟨P, by simp [size, P], fun x => ?_⟩
      simp only [evalSigned, Formula.eval_gate, Boolean.interpretation, hfalse, Bool.false_eq_true,
        iff_false]
      exact P.not_accepts_of_exists_nullVector (fun _ => 1) rfl fun _ _ => by
        ext r; exact Fin.elim0 r
    | not =>
      have hnc' : ∃ y, evalSigned (!pol) (args 0) y = false := by
        obtain ⟨y, hy⟩ := hnc
        refine ⟨y, ?_⟩
        cases pol <;> simpa [evalSigned, Boolean.interpretation] using hy
      obtain ⟨P, hPsize, hPacc⟩ := ih 0 (!pol) hnc'
      refine ⟨P, ?_, fun x => ?_⟩
      · simpa [Formula.leafSize_gate, Fin.sum_univ_one] using hPsize
      · rw [hPacc x]
        cases pol <;> simp [evalSigned, Boolean.interpretation]
    | and =>
      rw [Formula.leafSize_gate, Fin.sum_univ_two]
      cases pol with
      | true =>
        exact exists_spanProgram_of_signed_and F (fun _ => rfl) hnc (ih 0 true) (ih 1 true)
      | false =>
        exact exists_spanProgram_of_signed_or F
          (fun x => by simp [evalSigned, Boolean.interpretation, Bool.not_and])
          hnc (ih 0 false) (ih 1 false)
    | or =>
      rw [Formula.leafSize_gate, Fin.sum_univ_two]
      cases pol with
      | true =>
        exact exists_spanProgram_of_signed_or F (fun _ => rfl) hnc (ih 0 true) (ih 1 true)
      | false =>
        exact exists_spanProgram_of_signed_and F
          (fun x => by simp [evalSigned, Boolean.interpretation, Bool.not_or])
          hnc (ih 0 false) (ih 1 false)

/-- **De Morgan formula simulation by non-monotone span programs (`Formula ≤ SP`)** (after
[KarchmerWigderson1993], [Jukna2012], Chapter 8): over every field `F`, any De Morgan formula `φ`
that is not identically `true` compiles to a `MonotoneSpanProgram F (Fin n × Bool)` on
`literalCoalition` of size at most `φ.leafSize`. -/
theorem exists_spanProgram_of_deMorganFormula (F : Type*) [Field F] {n : ℕ}
    (φ : Formula Boolean.signature n) (hnc : ∃ y, φ.eval Boolean.interpretation y = false) :
    ∃ P : MonotoneSpanProgram F (Fin n × Bool),
      P.size ≤ φ.leafSize ∧
      ∀ x : BitString n, P.Accepts (literalCoalition x) ↔ φ.eval Boolean.interpretation x = true :=
  exists_spanProgram_of_deMorganFormula_signed F φ true hnc

/-- **Two-sided Hadamard-rank lower-bound criterion for non-monotone span programs** (after
[Gal2001], [Razborov1990], [Jukna2012], Chapter 8): closes the lower-bound half paired with
`rank_le_four_mul_card_mul_sup_witnessSlice`. -/
theorem rank_le_size_mul_sup_twoSided_witnessSlice
    {F U V : Type*} [Field F] [Finite V] {n : ℕ}
    (P : MonotoneSpanProgram F (Fin n × Bool))
    (x : U → BitString n) (y : V → BitString n)
    (hx : ∀ u, P.Accepts (literalCoalition (x u)))
    (hy : ∀ v, ¬ P.Accepts (literalCoalition (y v)))
    (A : Matrix U V F) :
    A.rank ≤ P.size * max
      (Finset.univ.sup fun i : Fin n =>
        (posWitnessSlice (fun u => Finset.univ.filter fun j => x u j = true)
          (fun v => Finset.univ.filter fun j => y v j = true) A i).rank)
      (Finset.univ.sup fun i : Fin n =>
        (negWitnessSlice (fun u => Finset.univ.filter fun j => x u j = true)
          (fun v => Finset.univ.filter fun j => y v j = true) A i).rank) := by
  have hgal := P.rank_le_size_mul_sup_rank_posWitnessSlice
    (fun u => literalCoalition (x u)) (fun v => literalCoalition (y v)) hx hy A
  have hsup :
      Finset.univ.sup (fun p : Fin n × Bool =>
        (posWitnessSlice (fun u => literalCoalition (x u))
          (fun v => literalCoalition (y v)) A p).rank) ≤
      max
        (Finset.univ.sup fun i : Fin n =>
          (posWitnessSlice (fun u => Finset.univ.filter fun j => x u j = true)
            (fun v => Finset.univ.filter fun j => y v j = true) A i).rank)
        (Finset.univ.sup fun i : Fin n =>
          (negWitnessSlice (fun u => Finset.univ.filter fun j => x u j = true)
            (fun v => Finset.univ.filter fun j => y v j = true) A i).rank) := by
    refine Finset.sup_le fun p _ => ?_
    rcases p with ⟨i, b⟩
    cases b with
    | true =>
      have heq :
          posWitnessSlice (fun u => literalCoalition (x u))
            (fun v => literalCoalition (y v)) A (i, true) =
          posWitnessSlice (fun u => Finset.univ.filter fun j => x u j = true)
            (fun v => Finset.univ.filter fun j => y v j = true) A i := by
        ext u v
        simp [posWitnessSlice, witnessMatrix]
      rw [heq]
      exact (Finset.le_sup
        (f := fun j : Fin n =>
          (posWitnessSlice (fun u => Finset.univ.filter fun k => x u k = true)
            (fun v => Finset.univ.filter fun k => y v k = true) A j).rank)
        (Finset.mem_univ i)).trans (le_max_left _ _)
    | false =>
      have heq :
          posWitnessSlice (fun u => literalCoalition (x u))
            (fun v => literalCoalition (y v)) A (i, false) =
          negWitnessSlice (fun u => Finset.univ.filter fun j => x u j = true)
            (fun v => Finset.univ.filter fun j => y v j = true) A i := by
        ext u v
        cases hxu : x u i <;> cases hyv : y v i <;>
          simp [posWitnessSlice, negWitnessSlice, witnessMatrix, hxu, hyv]
      rw [heq]
      exact (Finset.le_sup
        (f := fun j : Fin n =>
          (negWitnessSlice (fun u => Finset.univ.filter fun k => x u k = true)
            (fun v => Finset.univ.filter fun k => y v k = true) A j).rank)
        (Finset.mem_univ i)).trans (le_max_right _ _)
  exact hgal.trans (Nat.mul_le_mul_left P.size hsup)

/-- Complete two-sided Razborov rank bound and `4 n` ceiling for De Morgan formulas
([Razborov1990], [Razborov1992Submodular], [KarchmerWigderson1993], [Gal2001]): for any
`f : BooleanFunction n` and witness families `x`, `y` with `f (x u) = true`, `f (y v) = false`,
the two-sided rank ratio lower-bounds `Boolean.formulaSize f` and is simultaneously upper-bounded
by `4 * n`. -/
theorem rank_le_formulaSize_and_four_mul_card
    {F U V : Type*} [Field F] [Finite U] [Finite V] {n : ℕ}
    {f : BooleanFunction n}
    (x : U → BitString n) (y : V → BitString n)
    (hx : ∀ u, f (x u) = true) (hy : ∀ v, f (y v) = false)
    (A : Matrix U V F) :
    let M := max
      (Finset.univ.sup fun i : Fin n =>
        (posWitnessSlice (fun u => Finset.univ.filter fun j => x u j = true)
          (fun v => Finset.univ.filter fun j => y v j = true) A i).rank)
      (Finset.univ.sup fun i : Fin n =>
        (negWitnessSlice (fun u => Finset.univ.filter fun j => x u j = true)
          (fun v => Finset.univ.filter fun j => y v j = true) A i).rank)
    A.rank ≤ Boolean.formulaSize f * M ∧ A.rank ≤ 4 * n * M := by
  intro M
  constructor
  · by_cases hV : Nonempty V
    · obtain ⟨v₀⟩ := hV
      obtain ⟨φ, hφ, hφsz⟩ := Boolean.exists_computes_leafSize_eq f
      have hφnc : ∃ z, φ.eval Boolean.interpretation z = false :=
        ⟨y v₀, (hφ (y v₀)).trans (hy v₀)⟩
      obtain ⟨P, hPsize, hPacc⟩ := exists_spanProgram_of_deMorganFormula F φ hφnc
      have hPx : ∀ u, P.Accepts (literalCoalition (x u)) := fun u =>
        (hPacc (x u)).mpr ((hφ (x u)).trans (hx u))
      have hPy : ∀ v, ¬ P.Accepts (literalCoalition (y v)) := fun v h => by
        have ht := (hPacc (y v)).mp h
        rw [hφ (y v), hy v] at ht
        cases ht
      exact (rank_le_size_mul_sup_twoSided_witnessSlice P x y hPx hPy A).trans
        (Nat.mul_le_mul_right M (hPsize.trans hφsz.le))
    · have : IsEmpty V := not_nonempty_iff.mp hV
      have : Fintype V := Fintype.ofIsEmpty
      have hrk0 : A.rank = 0 := Nat.le_zero.mp (A.rank_le_card_width.trans (by simp))
      rw [hrk0]
      exact Nat.zero_le _
  · have hdisj :
        ∀ u v,
          (Finset.univ.filter fun j => x u j = true) ≠
            (Finset.univ.filter fun j => y v j = true) := by
      intro u v heq
      have hxy : x u = y v := by
        funext j
        have hj := Finset.ext_iff.mp heq j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        cases h1 : x u j <;> cases h2 : y v j <;> simp [h1, h2] at hj ⊢
      have hcontra := (hx u).symm.trans (congrArg f hxy |>.trans (hy v))
      cases hcontra
    have hraz := rank_le_four_mul_card_mul_sup_witnessSlice
      (fun u => Finset.univ.filter fun j => x u j = true)
      (fun v => Finset.univ.filter fun j => y v j = true) hdisj A
    rw [Fintype.card_fin] at hraz
    have hsup_le :
        Finset.univ.sup (fun i : Fin n =>
          max
            (posWitnessSlice (fun u => Finset.univ.filter fun j => x u j = true)
              (fun v => Finset.univ.filter fun j => y v j = true) A i).rank
            (negWitnessSlice (fun u => Finset.univ.filter fun j => x u j = true)
              (fun v => Finset.univ.filter fun j => y v j = true) A i).rank) ≤ M := by
      refine Finset.sup_le fun i _ => max_le ?_ ?_
      · exact (Finset.le_sup
          (f := fun j : Fin n =>
            (posWitnessSlice (fun u => Finset.univ.filter fun k => x u k = true)
              (fun v => Finset.univ.filter fun k => y v k = true) A j).rank)
          (Finset.mem_univ i)).trans (le_max_left _ _)
      · exact (Finset.le_sup
          (f := fun j : Fin n =>
            (negWitnessSlice (fun u => Finset.univ.filter fun k => x u k = true)
              (fun v => Finset.univ.filter fun k => y v k = true) A j).rank)
          (Finset.mem_univ i)).trans (le_max_right _ _)
    exact hraz.trans (Nat.mul_le_mul_left (4 * n) hsup_le)

end NonMonotoneSpanPrograms

end Cslib.Circuits.MonotoneSpanProgram
