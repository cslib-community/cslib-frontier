/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.SpanProgram.LinearFusionAndComposition
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Client tests for `Circuit.SpanProgram.LinearFusionAndComposition`

Strict-module client checks exercising:
1. Non-vacuous `LinearFusionCover`, `Fusion.Cover`, and `MonotoneSpanProgram` equivalence on `OR_2`
   over `ZMod 2` and `ℚ`;
2. Concrete witness distributions instantiating `le_linearAtomSample_expect_finset`,
   `fixedDistribution_linearFusion_counting_bound_finset`,
   `fixedDistribution_linearFusion_counting_bound`,
   `fixedDistribution_linearFusion_counting_bound_infinite`, and
   `linearFusion_barrier_vs_gen_lowerBound` (with non-vacuous positive and negative `GenReachable`
   witnesses at `n = 2 ^ 32`);
3. Exact tightness `P.size = 5` for `MAJ_3` over `ZMod 2` (`five_le_size_maj3_of_card_eq_two`,
   `five_le_size_maj3_zmod2` paired with the 5-leaf monotone formula compilation), `P.size = 3`
   over `ZMod 3` and `ℚ` (`exists_size_three_maj3_of_exists_ne_zero_ne_one`), and canonical Gál
   rank ratio `≤ 3` (`gal_rank_ratio_maj3_le_three`);
4. Block composition `blockCompose` on `MAJ_3 ⋄ MAJ_3`, Kronecker rank multiplicativity
   (`posWitnessSlice_blockCompose_kronecker`, `rank_blockCompose_kronecker_multiplicative`),
   monotone formula depth transfer (`clog_le_eformulaDepth_of_mSP_lowerBound`), and the
   negative-slice blowup counterexample (`negWitnessSlice_blockCompose_kronecker_blowup`);
5. Non-monotone span programs on `Fin n × Bool` for `XOR_2`
   (`exists_spanProgram_of_deMorganFormula`, `rank_le_size_mul_sup_twoSided_witnessSlice`,
   `rank_le_formulaSize_and_four_mul_card`);
6. `#guard_msgs #print axioms` guards on every headline theorem.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.SpanProgram.LinearFusionAndComposition

open scoped BigOperators Kronecker Matrix
open Cslib Cslib.Circuits Cslib.Circuits.MonotoneSpanProgram

/-! ### 1. Concrete `OR_2` linear-fusion cover and `Fusion.coverComplexity` checks -/

private def or2Alice : Fin 2 → Finset (Fin 2) := fun i => {i}
private def or2Bob : Unit → Finset (Fin 2) := fun _ => ∅

private def or2LinearCover (F : Type*) [Field F] :
    LinearFusionCover (F := F) or2Alice or2Bob where
  size := 2
  atoms k := ⟨k, fun _ => 1⟩
  supported _ _ hv := absurd hv (Finset.notMem_empty _)
  defeats w := by
    refine ⟨w.posIdx, Finset.mem_singleton_self w.posIdx, ?_⟩
    have h1 := w.sum_eq_one
    rw [Fintype.sum_unique] at h1
    simp [dotProduct, h1]

/-- Non-vacuous check of `exists_linearFusionCover_iff_exists_monotoneSpanProgram`,
`LinearFusionCover.toFusionCover`, `exists_linearFusionCover_of_fusionCover`, and
`coverComplexity_spanFusion_le_iff_exists_monotoneSpanProgram` on `OR_2` over `ZMod 2` and `ℚ`. -/
example :
    ((or2LinearCover (ZMod 2)).toFusionCover.cost SumOfTerms.termCost = 2) ∧
    (∃ P : MonotoneSpanProgram (ZMod 2) (Fin 2),
      P.size ≤ 2 ∧ (∀ u, P.Accepts (or2Alice u)) ∧ (∀ v, ¬ P.Accepts (or2Bob v))) ∧
    (∃ c : LinearFusionCover (F := ℚ) or2Alice or2Bob, c.size = 2) ∧
    (Fusion.coverComplexity (spanFusionInterpretation (F := ℚ) or2Alice or2Bob)
      (linearFusionInvariant (F := ℚ) (U := Fin 2)) SumOfTerms.termCost ≤ 2) := by
  have hcov2 : ∃ c : LinearFusionCover (F := ZMod 2) or2Alice or2Bob, c.size ≤ 2 :=
    ⟨or2LinearCover (ZMod 2), le_rfl⟩
  have hcovQ : ∃ c : LinearFusionCover (F := ℚ) or2Alice or2Bob, c.size ≤ 2 :=
    ⟨or2LinearCover ℚ, le_rfl⟩
  obtain ⟨cQ, hcQ⟩ := exists_linearFusionCover_of_fusionCover (or2LinearCover ℚ).toFusionCover
  rw [(or2LinearCover ℚ).cost_toFusionCover] at hcQ
  exact ⟨(or2LinearCover (ZMod 2)).cost_toFusionCover,
    (exists_linearFusionCover_iff_exists_monotoneSpanProgram or2Alice or2Bob 2).mp hcov2,
    ⟨cQ, hcQ⟩,
    (coverComplexity_spanFusion_le_iff_exists_monotoneSpanProgram or2Alice or2Bob 2).mpr
      ((exists_linearFusionCover_iff_exists_monotoneSpanProgram or2Alice or2Bob 2).mp hcovQ)⟩

/-! ### 2. Single-witness linear-fusion counting barrier checks -/

private def or2Witness (F : Type*) [Field F] (i : Fin 2) :
    LinearFusionWitness F (Fin 2) Unit where
  posIdx := i
  functional _ := 1
  sum_eq_one := by simp

private theorem or2_sep : ∀ (u : Fin 2) (v : Unit), ∃ i, i ∈ or2Alice u ∧ i ∉ or2Bob v :=
  fun u _ => ⟨u, Finset.mem_singleton_self u, Finset.notMem_empty u⟩

/-- Non-vacuous check of `le_linearAtomSample_expect_finset`,
`fixedDistribution_linearFusion_counting_bound_finset`,
`fixedDistribution_linearFusion_counting_bound`, and
`fixedDistribution_linearFusion_counting_bound_infinite` on `OR_2` with uniform witness weights
`μ = 1 / 2`. -/
example :
    ((1 : ℝ) / 4 ≤
      𝔼 i : Fin 2, 𝔼 b : Unit → ({0, 1} : Finset (ZMod 2)),
        if i ∈ or2Alice (or2Witness (ZMod 2) 0).posIdx ∧
            dotProduct (fun v => if i ∉ or2Bob v then (b v).val else 0)
              (or2Witness (ZMod 2) 0).functional ≠ 0
          then (1 : ℝ) else 0) ∧
    (∃ a : LinearFusionAtom (ZMod 3) (Fin 2) Unit,
      (∀ v, a.party ∈ or2Bob v → a.vec v = 0) ∧
      (1 : ℝ) / 3 ≤
        ∑ j : Fin 2, (1 / 2 : ℝ) *
          if a.party ∈ or2Alice (or2Witness (ZMod 3) j).posIdx ∧
              dotProduct a.vec (or2Witness (ZMod 3) j).functional ≠ 0
            then (1 : ℝ) else 0) ∧
    (∀ d : ℝ,
      (∀ a : LinearFusionAtom (ZMod 3) (Fin 2) Unit, (∀ v, a.party ∈ or2Bob v → a.vec v = 0) →
        ∑ j : Fin 2, (1 / 2 : ℝ) *
          (letI := Classical.propDecidable
           if a.Defeats or2Alice (or2Witness (ZMod 3) j) then (1 : ℝ) else 0) ≤ d) →
      0 < d ∧ 1 / d ≤ 3) ∧
    (∀ d : ℝ,
      (∀ a : LinearFusionAtom (ZMod 2) (Fin 2) Unit, (∀ v, a.party ∈ or2Bob v → a.vec v = 0) →
        ∑ j : Fin 2, (1 / 2 : ℝ) *
          (letI := Classical.propDecidable
           if a.Defeats or2Alice (or2Witness (ZMod 2) j) then (1 : ℝ) else 0) ≤ d) →
      0 < d ∧ 1 / d ≤ 4) ∧
    (∀ d : ℝ,
      (∀ a : LinearFusionAtom ℚ (Fin 2) Unit, (∀ v, a.party ∈ or2Bob v → a.vec v = 0) →
        ∑ j : Fin 2, (1 / 2 : ℝ) *
          (if a.party ∈ or2Alice (or2Witness ℚ j).posIdx ∧
              dotProduct a.vec (or2Witness ℚ j).functional ≠ 0
            then (1 : ℝ) else 0) ≤ d) →
      0 < d ∧ 1 / d ≤ 2) := by
  have hμ : ∀ _j : Fin 2, 0 ≤ (1 / 2 : ℝ) := fun _ => by norm_num
  have hprob : ∑ _j : Fin 2, (1 / 2 : ℝ) = 1 := by norm_num [Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hS : ({0, 1} : Finset (ZMod 2)).card = 2 := by decide
    have h := le_linearAtomSample_expect_finset or2Alice or2Bob or2_sep
      ({0, 1} : Finset (ZMod 2)) (by rw [hS]) (or2Witness (ZMod 2) 0)
    rw [hS, Fintype.card_fin] at h
    linarith
  · have hS3 : (Finset.univ : Finset (ZMod 3)).card = 3 := by decide
    obtain ⟨a, hsupp, ha⟩ := exists_linearAtom_weight_ge_finset or2Alice or2Bob or2_sep
      (Finset.univ : Finset (ZMod 3)) (by rw [hS3]; omega)
      (or2Witness (ZMod 3)) (fun _ => (1 / 2 : ℝ)) hμ
    refine ⟨a, hsupp, ?_⟩
    rw [hS3, Fintype.card_fin, Fin.sum_univ_two] at ha
    have hcoef : ((3 : ℕ) - 1 : ℝ) / ((3 : ℕ) * (2 : ℕ)) * ((1 / 2 : ℝ) + 1 / 2) = 1 / 3 := by
      norm_num
    rw [hcoef] at ha
    refine ha.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    exact congrArg ((1 / 2 : ℝ) * ·) (ite_congr rfl (fun _ => rfl) (fun _ => rfl))
  · intro d hd
    have hS3 : (Finset.univ : Finset (ZMod 3)).card = 3 := by decide
    obtain ⟨hd0, hle⟩ := fixedDistribution_linearFusion_counting_bound_finset
      or2Alice or2Bob or2_sep (Finset.univ : Finset (ZMod 3)) (by rw [hS3]; omega)
      (or2Witness (ZMod 3)) (fun _ => (1 / 2 : ℝ)) hμ hprob hd
    rw [hS3, Fintype.card_fin] at hle
    exact ⟨hd0, by linarith⟩
  · intro d hd
    obtain ⟨hd0, hle⟩ := fixedDistribution_linearFusion_counting_bound
      or2Alice or2Bob or2_sep (or2Witness (ZMod 2)) (fun _ => (1 / 2 : ℝ)) hμ hprob hd
    rw [Fintype.card_fin] at hle
    exact ⟨hd0, by linarith⟩
  · intro d hd
    obtain ⟨hd0, hle⟩ := fixedDistribution_linearFusion_counting_bound_infinite
      or2Alice or2Bob or2_sep (or2Witness ℚ) (fun _ => (1 / 2 : ℝ)) hμ hprob
      (fun a hsupp => by convert hd a hsupp; exact Iff.rfl)
    rw [Fintype.card_fin] at hle
    exact ⟨hd0, by simpa using hle⟩

/-- Non-vacuous check of all three conjuncts of `linearFusion_barrier_vs_gen_lowerBound` at
`n = 2 ^ 32`, instantiating the first conjunct on concrete positive and negative
`GenReachable (2 ^ 32)` coalitions. -/
example :
    let n := 2 ^ 32
    let sPos : Finset (Fin n × Fin n × Fin n) := {(0, 0, ⟨n - 1, by norm_num⟩)}
    let w₀ : LinearFusionWitness (ZMod 2) Unit Unit := ⟨(), fun _ => 1, by simp⟩
    GenReachable n sPos ∧
    ¬ GenReachable n ∅ ∧
    (∀ d : ℝ,
      (∀ a : LinearFusionAtom (ZMod 2) (Fin n × Fin n × Fin n) Unit,
        (∀ v : Unit, a.party ∈ (∅ : Finset (Fin n × Fin n × Fin n)) → a.vec v = 0) →
        (letI := Classical.propDecidable
         if a.Defeats (fun _ : Unit => sPos) w₀ then (1 : ℝ) else 0) ≤ d) →
      0 < d ∧ 1 / d ≤ 2 * (n : ℝ) ^ 3) ∧
    (2 * (n : ℝ) ^ 3 < (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))) ∧
    (∀ P : MonotoneSpanProgram (ZMod 2) (Fin n × Fin n × Fin n),
      (∀ S, P.Accepts S ↔ GenReachable n S) →
      (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤ (P.size : ℝ)) := by
  intro n sPos w₀
  have hpos : GenReachable n sPos := by
    refine ⟨by norm_num [n], fun C h0C hclosed => ?_⟩
    exact hclosed 0 0 ⟨n - 1, by norm_num [n]⟩ (Finset.mem_singleton_self _) h0C h0C
  have hneg : ¬ GenReachable n ∅ := not_genReachable_empty (by norm_num [n])
  rcases linearFusion_barrier_vs_gen_lowerBound (K := ZMod 2) (le_refl n) with ⟨hbar, hlt, hgen⟩
  refine ⟨hpos, hneg, fun d hd => ?_, hlt, hgen⟩
  exact hbar (fun _ : Unit => sPos) (fun _ : Unit => ∅) (fun _ => hpos) (fun _ => hneg)
    (fun _ : Unit => w₀) (fun _ : Unit => 1) (fun _ => by norm_num) (by simp)
    (fun a hsupp => by simpa using hd a hsupp)

/-! ### 3. Exact `MAJ_3` size `5` over `ZMod 2` vs size `3` over `ZMod 3` & Gál rank ceiling -/

private def maj3BoolFn : BooleanFunction 3 :=
  fun x => decide (2 ≤ (Finset.univ.filter fun i : Fin 3 => x i = true).card)

private def maj3Formula : Formula Monotone.signature 3 :=
  Monotone.or
    (Monotone.and (.input 0) (Monotone.or (.input 1) (.input 2)))
    (Monotone.and (.input 1) (.input 2))

private theorem maj3Formula_computes :
    maj3Formula.Computes Monotone.interpretation maj3BoolFn := by
  intro x
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2
  all_goals
    have hx : x = ![x 0, x 1, x 2] := by
      funext i; fin_cases i <;> rfl
    rw [hx, h0, h1, h2]
    decide

/-- Non-vacuous tightness check: `MAJ_3` has exact minimum `MonotoneSpanProgram` size `5` over
`ZMod 2` (`∃ P, P.size = 5`, combining the 5-leaf monotone formula upper bound with
`five_le_size_maj3_zmod2` and `five_le_size_maj3_of_card_eq_two`), size `3` over `ZMod 3` and `ℚ`
(`exists_size_three_maj3_of_exists_ne_zero_ne_one`), and canonical Gál rank ratio `≤ 3`
(`gal_rank_ratio_maj3_le_three`). -/
example :
    (∃ P : MonotoneSpanProgram (ZMod 2) (Fin 3),
      P.size = 5 ∧ ∀ s : Finset (Fin 3), P.Accepts s ↔ 2 ≤ s.card) ∧
    (∃ P : MonotoneSpanProgram (ZMod 3) (Fin 3),
      P.size = 3 ∧ ∀ s : Finset (Fin 3), P.Accepts s ↔ 2 ≤ s.card) ∧
    (∃ P : MonotoneSpanProgram ℚ (Fin 3),
      P.size = 3 ∧ ∀ s : Finset (Fin 3), P.Accepts s ↔ 2 ≤ s.card) ∧
    (∀ A : Matrix {s : Finset (Fin 3) // 2 ≤ s.card} {t : Finset (Fin 3) // t.card ≤ 1} (ZMod 2),
      A.rank ≤ 3 * Finset.univ.sup (fun i : Fin 3 =>
        (posWitnessSlice Subtype.val Subtype.val A i).rank)) := by
  refine ⟨?_,
    exists_size_three_maj3_of_exists_ne_zero_ne_one (2 : ZMod 3) (by decide) (by decide),
    exists_size_three_maj3_of_exists_ne_zero_ne_one (2 : ℚ) (by norm_num) (by norm_num),
    gal_rank_ratio_maj3_le_three⟩
  have h0 : maj3Formula.eval Monotone.interpretation (fun _ => false) = false := by decide
  obtain ⟨P, hPsize, hPacc⟩ := exists_monotoneSpanProgram_of_formula (ZMod 2) maj3Formula h0
  have hleaf : maj3Formula.leafSize = 5 := by rfl
  rw [hleaf] at hPsize
  have hPs : ∀ s : Finset (Fin 3), P.Accepts s ↔ 2 ≤ s.card := by
    intro s
    let xs : BitString 3 := fun i => decide (i ∈ s)
    have hfilt : (Finset.univ.filter fun i : Fin 3 => xs i = true) = s := by
      ext i; simp [xs]
    rw [← hfilt, hPacc xs, maj3Formula_computes xs]
    simp [maj3BoolFn, hfilt]
  have h5 : 5 ≤ P.size :=
    five_le_size_maj3_of_card_eq_two
      (fun a => by fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl) P hPs
  exact ⟨P, le_antisymm hPsize ((five_le_size_maj3_zmod2 P hPs).trans_eq (by omega)), hPs⟩

/-! ### 4. Block composition `MAJ_3 ⋄ MAJ_3`, Kronecker rank, depth transfer, and negSlice blowup -/

/-- Non-vacuous check of `blockCompose`, `size_blockCompose`, `accepts_blockCompose`,
`posWitnessSlice_blockCompose_kronecker`, `rank_blockCompose_kronecker_multiplicative`,
`clog_le_eformulaDepth_of_mSP_lowerBound`, and `negWitnessSlice_blockCompose_kronecker_blowup`. -/
example :
    (posWitnessSlice maj3CompAlice maj3CompBob
        ((1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)))
        (finProdFinEquiv (m := 3) (n := 3) (0, 0)) =
      posWitnessSlice maj3Alice maj3Bob (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 ⊗ₖ
        posWitnessSlice maj3Alice maj3Bob (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0) ∧
    (∃ Q : MonotoneSpanProgram (ZMod 3) (Fin 9),
      Q.size = 9 ∧
      (∀ x : BitString 9,
        Q.Accepts (Finset.univ.filter fun idx => x idx = true) ↔
          (BooleanFunction.blockCompose maj3BoolFn maj3BoolFn) x = true)) ∧
    ((4 : ℕ∞) ≤ Monotone.eformulaDepth (BooleanFunction.blockCompose maj3BoolFn maj3BoolFn)) ∧
    (∃ A : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) (ZMod 2),
      A.rank = 9 ∧
      (∀ idx : Fin 9, (posWitnessSlice maj3CompAlice maj3CompBob A idx).rank = 1) ∧
      (∀ idx : Fin 9, (negWitnessSlice maj3CompAlice maj3CompBob A idx).rank = 2)) := by
  refine ⟨posWitnessSlice_blockCompose_kronecker maj3Alice maj3Bob maj3Alice maj3Bob 1 1 0 0,
    ?_, ?_, negWitnessSlice_blockCompose_kronecker_blowup (ZMod 2)⟩
  · obtain ⟨P, hPsize, hPs⟩ :=
      exists_size_three_maj3_of_exists_ne_zero_ne_one (2 : ZMod 3) (by decide) (by decide)
    refine ⟨P.blockCompose P, by rw [size_blockCompose, hPsize], fun x => ?_⟩
    rw [accepts_blockCompose, hPs]
    simp only [BooleanFunction.blockCompose_apply, maj3BoolFn, decide_eq_true_eq]
    have hfilt :
        (@Finset.filter (Fin 3)
          (fun i => P.Accepts (Finset.univ.filter fun j : Fin 3 => BitString.block x i j = true))
          (Classical.decPred _) Finset.univ) =
        Finset.univ.filter fun i : Fin 3 =>
          2 ≤ (Finset.univ.filter fun j : Fin 3 => BitString.block x i j = true).card := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hPs]
    rw [hfilt]
  · have h0 : (BooleanFunction.blockCompose maj3BoolFn maj3BoolFn) (fun _ => false) = false := by
      decide
    have hlb : ∀ P : MonotoneSpanProgram (ZMod 2) (Fin (3 * 3)),
        (∀ x, P.Accepts (Finset.univ.filter fun i => x i = true) ↔
          (BooleanFunction.blockCompose maj3BoolFn maj3BoolFn) x = true) → 9 ≤ P.size := by
      intro P hP
      let x₁ : Fin 3 → BitString 3 := fun a i => decide (i ∈ maj3Alice a)
      let y₁ : Fin 3 → BitString 3 := fun b i => decide (i ∈ maj3Bob b)
      have hx₁ : ∀ a, maj3BoolFn (x₁ a) = true := by decide
      have hy₁ : ∀ b, maj3BoolFn (y₁ b) = false := by decide
      have hg0 : maj3BoolFn (fun _ => false) = false := by decide
      have hg1 : maj3BoolFn (fun _ => true) = true := by decide
      let P3 : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun a b => if b = a + 1 then 1 else 0
      have hmul := rank_blockCompose_kronecker_multiplicative hg0 hg1 x₁ y₁ x₁ y₁ hx₁ hy₁ hx₁ hy₁
        P3 P3 P hP
      have hP3_unit : IsUnit P3 := by
        refine isUnit_iff_exists_inv.mpr ⟨Matrix.of fun a b => if a = b + 1 then 1 else 0, ?_⟩
        decide
      have hrk : P3.rank = 3 := by simpa using Matrix.rank_of_isUnit P3 hP3_unit
      have hsup : Finset.univ.sup (fun i : Fin 3 =>
          (posWitnessSlice (fun u => Finset.univ.filter fun j => x₁ u j = true)
            (fun v => Finset.univ.filter fun j => y₁ v j = true) P3 i).rank) ≤ 1 := by
        refine Finset.sup_le fun i _ => ?_
        let u₀ : Fin 3 := i + 1
        let A₁ : Matrix (Fin 3) (Fin 1) (ZMod 2) := Matrix.of fun u _ => if u = u₀ then 1 else 0
        let B₁ : Matrix (Fin 1) (Fin 3) (ZMod 2) := Matrix.of fun _ v =>
          if v = i + 2 then 1 else 0
        have hfac : posWitnessSlice (fun u => Finset.univ.filter fun j => x₁ u j = true)
            (fun v => Finset.univ.filter fun j => y₁ v j = true) P3 i = A₁ * B₁ := by
          ext u v
          fin_cases i <;> fin_cases u <;> fin_cases v <;> decide
        rw [hfac]
        exact (Matrix.rank_mul_le_right A₁ B₁).trans
          (B₁.rank_le_card_height.trans_eq (Fintype.card_fin 1))
      rw [hrk] at hmul
      have h9 : 9 ≤ P.size * 1 * 1 :=
        hmul.trans (Nat.mul_le_mul (Nat.mul_le_mul_left P.size hsup) hsup)
      omega
    have hdepth := clog_le_eformulaDepth_of_mSP_lowerBound (ZMod 2) h0 hlb
    have hclog : Nat.clog 2 9 = 4 := by decide
    rw [hclog] at hdepth
    exact hdepth

/-! ### 5. Non-monotone span programs on `Fin n × Bool` and Razborov `4 n` ceiling on `XOR_2` -/

private def xor2Fn : BooleanFunction 2 := fun x => xor (x 0) (x 1)

/-- Non-vacuous check of `exists_spanProgram_of_deMorganFormula`,
`rank_le_size_mul_sup_twoSided_witnessSlice`, and `rank_le_formulaSize_and_four_mul_card` on
`XOR_2`. -/
example :
    (∃ P : MonotoneSpanProgram (ZMod 2) (Fin 2 × Bool),
      2 ≤ P.size ∧ P.size ≤ 4 ∧
      ∀ x : BitString 2, P.Accepts (literalCoalition x) ↔ xor2Fn x = true) ∧
    (2 ≤ Boolean.formulaSize xor2Fn) := by
  let φ : Formula Boolean.signature 2 := Formula.xor (.input 0) (.input 1)
  have hφ_eval : ∀ x : BitString 2, φ.eval Boolean.interpretation x = xor2Fn x := by
    intro x
    simp [φ, xor2Fn]
  have hnc : ∃ y : BitString 2, φ.eval Boolean.interpretation y = false :=
    ⟨![false, false], by decide⟩
  obtain ⟨P, hPsize, hPacc⟩ := exists_spanProgram_of_deMorganFormula (ZMod 2) φ hnc
  have hleaf : φ.leafSize = 4 := by simp [φ]
  rw [hleaf] at hPsize
  let xPos : Fin 2 → BitString 2 := ![![true, false], ![false, true]]
  let yNeg : Fin 2 → BitString 2 := ![![false, false], ![true, true]]
  have hx : ∀ u, xor2Fn (xPos u) = true := by decide
  have hy : ∀ v, xor2Fn (yNeg v) = false := by decide
  have hPx : ∀ u, P.Accepts (literalCoalition (xPos u)) :=
    fun u => (hPacc (xPos u)).mpr ((hφ_eval (xPos u)).trans (hx u))
  have hPy : ∀ v, ¬ P.Accepts (literalCoalition (yNeg v)) := fun v h => by
    have ht := (hPacc (yNeg v)).mp h
    rw [hφ_eval (yNeg v), hy v] at ht
    cases ht
  let I2 : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
  have hrkI : I2.rank = 2 := by simp [I2]
  have hsp := rank_le_size_mul_sup_twoSided_witnessSlice P xPos yNeg hPx hPy I2
  have hraz := rank_le_formulaSize_and_four_mul_card xPos yNeg hx hy I2
  have hpos_le : Finset.univ.sup (fun i : Fin 2 =>
      (posWitnessSlice (fun u => Finset.univ.filter fun j => xPos u j = true)
        (fun v => Finset.univ.filter fun j => yNeg v j = true) I2 i).rank) ≤ 1 := by
    refine Finset.sup_le fun i _ => ?_
    let A₁ : Matrix (Fin 2) (Fin 1) (ZMod 2) := Matrix.of fun u _ => if u = i then 1 else 0
    let B₁ : Matrix (Fin 1) (Fin 2) (ZMod 2) := Matrix.of fun _ v => if v = 0 then I2 i 0 else 0
    have hfac : posWitnessSlice (fun u => Finset.univ.filter fun j => xPos u j = true)
        (fun v => Finset.univ.filter fun j => yNeg v j = true) I2 i = A₁ * B₁ := by
      ext u v
      fin_cases i <;> fin_cases u <;> fin_cases v <;> decide
    rw [hfac]
    exact (Matrix.rank_mul_le_right A₁ B₁).trans
      (B₁.rank_le_card_height.trans_eq (Fintype.card_fin 1))
  have hneg_le : Finset.univ.sup (fun i : Fin 2 =>
      (negWitnessSlice (fun u => Finset.univ.filter fun j => xPos u j = true)
        (fun v => Finset.univ.filter fun j => yNeg v j = true) I2 i).rank) ≤ 1 := by
    refine Finset.sup_le fun i _ => ?_
    let A₁ : Matrix (Fin 2) (Fin 1) (ZMod 2) := Matrix.of fun u _ => if u = 1 - i then 1 else 0
    let B₁ : Matrix (Fin 1) (Fin 2) (ZMod 2) := Matrix.of fun _ v =>
      if v = 1 then I2 (1 - i) 1 else 0
    have hfac : negWitnessSlice (fun u => Finset.univ.filter fun j => xPos u j = true)
        (fun v => Finset.univ.filter fun j => yNeg v j = true) I2 i = A₁ * B₁ := by
      ext u v
      fin_cases i <;> fin_cases u <;> fin_cases v <;> decide
    rw [hfac]
    exact (Matrix.rank_mul_le_right A₁ B₁).trans
      (B₁.rank_le_card_height.trans_eq (Fintype.card_fin 1))
  rcases hraz with ⟨h1, _⟩
  rw [hrkI] at h1 hsp
  have hmax : max
      (Finset.univ.sup fun i : Fin 2 =>
        (posWitnessSlice (fun u => Finset.univ.filter fun j => xPos u j = true)
          (fun v => Finset.univ.filter fun j => yNeg v j = true) I2 i).rank)
      (Finset.univ.sup fun i : Fin 2 =>
        (negWitnessSlice (fun u => Finset.univ.filter fun j => xPos u j = true)
          (fun v => Finset.univ.filter fun j => yNeg v j = true) I2 i).rank) ≤ 1 :=
    max_le hpos_le hneg_le
  have hPsz2 : 2 ≤ P.size * 1 := hsp.trans (Nat.mul_le_mul_left _ hmax)
  have hfsz : 2 ≤ Boolean.formulaSize xor2Fn * 1 :=
    h1.trans (Nat.mul_le_mul_left _ hmax)
  exact ⟨⟨P, by omega, hPsize, fun x => (hPacc x).trans (by rw [hφ_eval])⟩, by omega⟩

/-! ### 6. Axiom hygiene guards on every headline theorem -/

/-- info: 'Cslib.Circuits.MonotoneSpanProgram.exists_linearFusionCover_iff_exists_monotoneSpanProgram'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_linearFusionCover_iff_exists_monotoneSpanProgram

/-- info: 'Cslib.Circuits.MonotoneSpanProgram.coverComplexity_spanFusion_le_iff_exists_monotoneSpanProgram'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coverComplexity_spanFusion_le_iff_exists_monotoneSpanProgram

/-- info: 'Cslib.Circuits.MonotoneSpanProgram.le_linearAtomSample_expect_finset'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms le_linearAtomSample_expect_finset

/-- info: 'Cslib.Circuits.MonotoneSpanProgram.exists_linearAtom_weight_ge_finset'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_linearAtom_weight_ge_finset

/-- info: 'Cslib.Circuits.MonotoneSpanProgram.fixedDistribution_linearFusion_counting_bound_finset'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedDistribution_linearFusion_counting_bound_finset

/-- info: 'Cslib.Circuits.MonotoneSpanProgram.fixedDistribution_linearFusion_counting_bound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedDistribution_linearFusion_counting_bound

/-- info: 'Cslib.Circuits.MonotoneSpanProgram.fixedDistribution_linearFusion_counting_bound_infinite'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedDistribution_linearFusion_counting_bound_infinite

/-- info: 'Cslib.Circuits.MonotoneSpanProgram.linearFusion_barrier_vs_gen_lowerBound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms linearFusion_barrier_vs_gen_lowerBound

/-- info: 'Cslib.Circuits.MonotoneSpanProgram.five_le_size_maj3_of_card_eq_two'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms five_le_size_maj3_of_card_eq_two

/-- info: 'Cslib.Circuits.MonotoneSpanProgram.five_le_size_maj3_zmod2'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms five_le_size_maj3_zmod2

/-- info: 'Cslib.Circuits.MonotoneSpanProgram.exists_size_three_maj3_of_exists_ne_zero_ne_one'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_size_three_maj3_of_exists_ne_zero_ne_one

/-- info: 'Cslib.Circuits.MonotoneSpanProgram.gal_rank_ratio_maj3_le_three'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gal_rank_ratio_maj3_le_three

/-- info: 'Cslib.Circuits.MonotoneSpanProgram.size_blockCompose'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms size_blockCompose

/-- info: 'Cslib.Circuits.MonotoneSpanProgram.accepts_blockCompose'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepts_blockCompose

/-- info: 'Cslib.Circuits.MonotoneSpanProgram.posWitnessSlice_blockCompose_kronecker'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms posWitnessSlice_blockCompose_kronecker

/-- info: 'Cslib.Circuits.MonotoneSpanProgram.rank_blockCompose_kronecker_multiplicative'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rank_blockCompose_kronecker_multiplicative

/-- info: 'Cslib.Circuits.MonotoneSpanProgram.clog_le_eformulaDepth_of_mSP_lowerBound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clog_le_eformulaDepth_of_mSP_lowerBound

/-- info: 'Cslib.Circuits.MonotoneSpanProgram.negWitnessSlice_blockCompose_kronecker_blowup'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms negWitnessSlice_blockCompose_kronecker_blowup

/-- info: 'Cslib.Circuits.MonotoneSpanProgram.exists_spanProgram_of_deMorganFormula'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_spanProgram_of_deMorganFormula

/-- info: 'Cslib.Circuits.MonotoneSpanProgram.rank_le_size_mul_sup_twoSided_witnessSlice'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rank_le_size_mul_sup_twoSided_witnessSlice

/-- info: 'Cslib.Circuits.MonotoneSpanProgram.rank_le_formulaSize_and_four_mul_card'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rank_le_formulaSize_and_four_mul_card

end CslibFrontierTests.Computability.Circuit.SpanProgram.LinearFusionAndComposition
