/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.WeilPaleySmallBias
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for Character Sums to Paley Pseudorandomness and Small-Bias Reductions

Client-test module for `CslibFrontier.Computability.Circuit.Boolean.WeilPaleySmallBias`
providing concrete finite-field non-vacuity, tightness, and opposite-side boundary witnesses
(including `ZMod 5`, `ZMod 13`, `ZMod 17`, `ZMod 19`, `ZMod 1009`, `ZMod 4513`,
`𝔽₉ = AdjoinRoot (X ^ 2 + 1 : (ZMod 3)[X])`, `GaloisField 5 110`, `GaloisField 5 160`,
`GaloisField 2 20`, `GaloisField 2 36`, and `BinaryField (16 * p)` via
`cauchyTraceKaneWilliamsRows`), an odd-characteristic Karatsuba + Stepanov asymmetric
barrier-break witness, a `d = 1` short-interval character-sum witness, conditional learner/circuit
lower-bound implication specializations (`GaloisField 5 110` clearing the trivial crossover on
both disjuncts, and `p = 26, ℓ = 600, n = 249600`), and standard-axiom guards on every public
headline theorem.
-/

section WeilPaleySmallBiasChecks

open Finset Matrix Polynomial Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open Cslib.BranchingPrograms Cslib.BranchingPrograms.Learning
open Cslib.Communication Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.WeightedThreshold Cslib.Circuits.Boolean.WeilPaleySmallBias

/-! ### 1. Concrete Paley graph witnesses on prime fields (`ZMod 5`, `ZMod 13`, `ZMod 17`) -/

example :
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    (paleyGraph (ZMod 5) (by decide)).IsRegularOfDegree 2 := by
  intro _
  simpa only [ZMod.card 5] using paleyGraph_isRegularOfDegree (F := ZMod 5) (by decide)

example :
    have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    (paleyGraph (ZMod 13) (by decide)).IsRegularOfDegree 6 := by
  intro _
  simpa only [ZMod.card 13] using paleyGraph_isRegularOfDegree (F := ZMod 13) (by decide)

example :
    have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    (paleyGraph (ZMod 17) (by decide)).IsRegularOfDegree 8 := by
  intro _
  simpa only [ZMod.card 17] using paleyGraph_isRegularOfDegree (F := ZMod 17) (by decide)

example :
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    paleySignMatrix (ZMod 5) * paleySignMatrix (ZMod 5) =
      (5 : ℝ) • (1 : Matrix (ZMod 5) (ZMod 5) ℝ) - Matrix.of (fun _ _ => (1 : ℝ)) := by
  intro _
  simpa only [ZMod.card 5, Nat.cast_ofNat] using paleySignMatrix_sq_eq (F := ZMod 5) (by decide)

example :
    have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    let K : Finset (ZMod 13) := {0, 1, 4}
    (paleyGraph (ZMod 13) (by decide)).IsClique (K : Set (ZMod 13)) ∧
      (K.card : ℝ) ≤ Real.sqrt (Fintype.card (ZMod 13)) := by
  intro _ K
  have hK : (paleyGraph (ZMod 13) (by decide)).IsClique (K : Set (ZMod 13)) := by
    intro u hu v hv huv
    simp only [K, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact ⟨huv, ⟨1, rfl⟩⟩
    · exact ⟨huv, ⟨2, rfl⟩⟩
    · exact ⟨huv, ⟨5, rfl⟩⟩
    · exact absurd rfl huv
    · exact ⟨huv, ⟨4, rfl⟩⟩
    · exact ⟨huv, ⟨3, rfl⟩⟩
    · exact ⟨huv, ⟨6, rfl⟩⟩
    · exact absurd rfl huv
  exact ⟨hK, paleyGraph_clique_card_le_sqrt (by decide) hK⟩

-- Opposite-side and model-boundary witnesses:
-- (a) Diagonal contrast: `paleyGraph` is loopless (`¬Adj a a`) whereas `paleyBool F a a = true`;
-- (b) Non-square difference (`2` in `ZMod 5`) gives both `¬Adj 0 2` and `paleyBool = false`;
-- (c) Pole `x = α i` (`0⁻¹ = 0`, `Tr(0) = 0 ≠ 1`) gives
--     `cauchyTraceSmallBiasGen α (α i) i = false`.
example {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) (a : F) :
    ¬(paleyGraph F hq).Adj a a ∧ paleyBool F a a = true :=
  ⟨(paleyGraph F hq).loopless.irrefl a, by simp [paleyBool, sub_self, IsSquare.zero]⟩

example :
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    ¬(paleyGraph (ZMod 5) (by decide)).Adj 0 0 ∧
      paleyBool (ZMod 5) 0 0 = true ∧
      (0 : ZMod 5) ≠ 2 ∧
      ¬(paleyGraph (ZMod 5) (by decide)).Adj 0 2 ∧
      paleyBool (ZMod 5) 0 2 = false := by
  intro _
  have hnsq : ¬IsSquare ((2 : ZMod 5) - 0) := by
    rintro ⟨r, hr⟩
    revert hr
    fin_cases r <;> decide
  refine ⟨(paleyGraph (ZMod 5) (by decide)).loopless.irrefl 0, by decide, by decide,
    fun hadj => hnsq hadj.right, ?_⟩
  simp only [paleyBool, decide_eq_false_iff_not]
  exact hnsq

example {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ} (α : Fin n ↪ F) (i : Fin n) :
    cauchyTraceSmallBiasGen α (α i) i = false := by
  simp only [cauchyTraceSmallBiasGen, sub_self, _root_.inv_zero, map_zero]
  decide

example :
    let α : Fin 2 ↪ GaloisField 2 20 :=
      ⟨fun i => ((i.val : ℕ) : GaloisField 2 20), by
        intro i j h
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd
            (by simpa only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] using h)
            zero_ne_one
        · exact absurd
            (by simpa only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] using h)
            one_ne_zero
        · rfl⟩
    cauchyTraceSmallBiasGen α 0 0 = false ∧ cauchyTraceSmallBiasGen α 1 1 = false := by
  intro α
  have h0 : (0 : GaloisField 2 20) = α 0 := Nat.cast_zero.symm
  have h1 : (1 : GaloisField 2 20) = α 1 := Nat.cast_one.symm
  refine ⟨?_, ?_⟩
  · rw [h0, cauchyTraceSmallBiasGen, sub_self, _root_.inv_zero, map_zero]
    decide
  · rw [h1, cauchyTraceSmallBiasGen, sub_self, _root_.inv_zero, map_zero]
    decide

/-! ### 2. Exact tightness witness for `paleyGraph_clique_card_le_sqrt` on `𝔽₉` (`3 = √9`) -/

example :
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    let f : (ZMod 3)[X] := X ^ 2 + 1
    have hdeg : f.natDegree = 2 := by dsimp only [f]; compute_degree!
    have hmon : f.Monic := by
      dsimp only [f]
      simpa only [C_1] using Polynomial.monic_X_pow_add_C (1 : ZMod 3) (by decide : 2 ≠ 0)
    have hirr : Irreducible f := by
      have hno_root : ∀ r : ZMod 3, f.eval r ≠ 0 := by
        intro r
        dsimp only [f]
        rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        fin_cases r <;> · intro h; cases h
      have hnu : ¬IsUnit f := fun hu => by
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      refine ⟨hnu, fun a b hab => ?_⟩
      have ha0 : a ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hab
        have : f.natDegree = 0 := by rw [hab]; simp
        omega
      have hb0 : b ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hab
        have : f.natDegree = 0 := by rw [hab]; simp
        omega
      have hsum : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
      have hcases : a.natDegree = 0 ∨ b.natDegree = 0 ∨ (a.natDegree = 1 ∧ b.natDegree = 1) := by
        omega
      rcases hcases with ha | hb | ⟨ha1, _⟩
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
        have hc0 : a.coeff 0 ≠ 0 := fun h0 => ha0 (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h0, map_zero])
        exact (Polynomial.isUnit_C).mpr (isUnit_iff_ne_zero.mpr hc0)
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        have hc0 : b.coeff 0 ≠ 0 := fun h0 => hb0 (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h0, map_zero])
        exact (Polynomial.isUnit_C).mpr (isUnit_iff_ne_zero.mpr hc0)
      · exfalso
        have hl0 : a.coeff 1 ≠ 0 := by
          intro h0
          have hlc : a.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, ha1, h0]
          exact ha0 (Polynomial.leadingCoeff_eq_zero.mp hlc)
        let r : ZMod 3 := -(a.coeff 0) * (a.coeff 1)⁻¹
        have ha_eq : a = C (a.coeff 1) * X + C (a.coeff 0) := by
          ext n
          rcases n with _ | _ | n
          · simp
          · simp
          · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
            simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
            have hlt : a.natDegree < n + 2 := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,
              ite_eq_right (by omega : n + 1 + 1 ≠ 1)]
        have har : a.eval r = 0 := by
          rw [ha_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            Polynomial.eval_C]
          dsimp only [r]
          have hmul : a.coeff 1 * (-(a.coeff 0) * (a.coeff 1)⁻¹) = -a.coeff 0 := by
            rw [mul_comm (-(a.coeff 0)), ← mul_assoc, mul_inv_cancel₀ hl0, one_mul]
          rw [hmul, neg_add_cancel]
        have hfr : f.eval r = 0 := by rw [hab, Polynomial.eval_mul, har, zero_mul]
        exact hno_root r hfr
    have : Fact (Irreducible f) := ⟨hirr⟩
    have : Fintype (AdjoinRoot f) :=
      Fintype.ofEquiv _ (AdjoinRoot.powerBasisAux' hmon).equivFun.toEquiv.symm
    have hcard : Fintype.card (AdjoinRoot f) = 9 := by
      rw [Fintype.card_congr (AdjoinRoot.powerBasisAux' hmon).equivFun.toEquiv,
        Fintype.card_fun, ZMod.card 3, Fintype.card_fin, hdeg]
      norm_num
    have hq : Fintype.card (AdjoinRoot f) % 4 = 1 := by rw [hcard]
    ∃ K : Finset (AdjoinRoot f),
      (paleyGraph (AdjoinRoot f) hq).IsClique (K : Set (AdjoinRoot f)) ∧
        (K.card : ℝ) = Real.sqrt (Fintype.card (AdjoinRoot f)) := by
  intro _ f hdeg hmon hirr hfact hfintype hcard hq
  classical
  let emb := algebraMap (ZMod 3) (AdjoinRoot f)
  let K : Finset (AdjoinRoot f) := (Finset.univ : Finset (ZMod 3)).image emb
  have hK_card : K.card = 3 := by
    rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, ZMod.card 3]
  have hneg1_sq : IsSquare (-1 : AdjoinRoot f) := by
    refine ⟨AdjoinRoot.root f, ?_⟩
    have hroot : AdjoinRoot.root f ^ 2 + 1 = 0 := by
      have h := AdjoinRoot.eval₂_root f
      simpa only [f, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] using h
    rw [← sq]
    exact (eq_neg_of_add_eq_zero_left hroot).symm
  refine ⟨K, ?_, ?_⟩
  · intro u hu v hv huv
    simp only [K, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    refine ⟨huv, ?_⟩
    have hab : b - a ≠ 0 := sub_ne_zero.mpr fun h => huv (congrArg emb h.symm)
    rw [← map_sub]
    have hcases : b - a = 1 ∨ b - a = -1 := by
      generalize b - a = d at hab ⊢
      fin_cases d
      · exact absurd rfl hab
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hcases with h1 | h2
    · rw [h1, map_one]; exact IsSquare.one
    · rw [h2, map_neg, map_one]; exact hneg1_sq
  · rw [hK_card, hcard]
    have h9 : (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
    rw [Nat.cast_ofNat, Nat.cast_ofNat, h9, Real.sqrt_sq (by norm_num)]

/-! ### 3. Unconditional Stepanov `k`-extension and Karatsuba barrier-break witnesses -/

-- Non-vacuous `k = 2` (`A = {0}`, `B = {1}`, both nonempty and disjoint) `k`-extension witness on
-- `ZMod 4513` (`4513 ≡ 1 [MOD 4]`): certifies both `paleyGraph_kExtension_abs_sub_le` and strict
-- nontriviality `RHS < (4513 - 2) / 4`, guaranteeing common neighbors of `A` non-adjacent to `B`.
example :
    have : Fact (Nat.Prime 4513) := ⟨by norm_num⟩
    have hq : Fintype.card (ZMod 4513) % 4 = 1 := by rw [ZMod.card 4513]
    let A : Finset (ZMod 4513) := {0}
    let B : Finset (ZMod 4513) := {1}
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      |((Finset.univ.filter fun x : ZMod 4513 => x ∉ A ∧ x ∉ B ∧
          (∀ a ∈ A, (paleyGraph (ZMod 4513) hq).Adj x a) ∧
            (∀ b ∈ B, ¬(paleyGraph (ZMod 4513) hq).Adj x b)).card : ℝ) -
        ((Fintype.card (ZMod 4513) : ℝ) - (A.card + B.card : ℝ)) / (2 : ℝ) ^ (A.card + B.card)| ≤
        (16 * ((A.card + B.card : ℝ) / 2)) * Real.sqrt (Fintype.card (ZMod 4513)) +
          (A.card + B.card : ℝ) / 2 ∧
      (16 * ((A.card + B.card : ℝ) / 2)) * Real.sqrt (Fintype.card (ZMod 4513)) +
          (A.card + B.card : ℝ) / 2 <
        ((Fintype.card (ZMod 4513) : ℝ) - (A.card + B.card : ℝ)) / (2 : ℝ) ^ (A.card + B.card) := by
  intro _ hq A B
  have hdisj : Disjoint A B := by decide
  have hchar : ringChar (ZMod 4513) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  refine ⟨⟨0, Finset.mem_singleton_self 0⟩, ⟨1, Finset.mem_singleton_self 1⟩, hdisj,
    paleyGraph_kExtension_abs_sub_le hq (weilSquarefreeCharBound_stepanov hchar) hdisj
      (by decide), ?_⟩
  have hA_card : A.card = 1 := Finset.card_singleton 0
  have hB_card : B.card = 1 := Finset.card_singleton 1
  rw [ZMod.card 4513, hA_card, hB_card]
  have hp2 : (2 : ℝ) ^ (1 + 1 : ℕ) = 4 := by norm_num
  have hsq : Real.sqrt 4513 < 68 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [hp2, Nat.cast_one, Nat.cast_ofNat]
  linarith

-- Concrete odd-characteristic asymmetric Karatsuba + Stepanov barrier-break witness on
-- `F = GaloisField 5 160` (`ringChar F = 5 ≠ 2`, `q = 5 ^ 160`, `|A| = 5 ^ 104`, `|B| = 5 ^ 40`,
-- `k = 3`): Lindsey / Chor–Goldreich fails (`|A| * |B| = 5 ^ 144 < 5 ^ 160 = q`), while
-- `weilSquarefreeCharBound_stepanov` (`C = 16`), `discrepancy_paleyBool_pow_le`, and
-- `paleyBool_asymmetric_publicCoin_comm_lower_bound_of_disjoint` certify concrete nonempty
-- disjoint subsets `A, B ⊆ F` with uniform rectangle discrepancy `< 1 / 50` and public-coin
-- `1 / 4`-error communication complexity strictly exceeding `7` bits.
example :
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have : Fintype (GaloisField 5 160) := Fintype.ofFinite (GaloisField 5 160)
    have : DecidableEq (GaloisField 5 160) := Classical.decEq (GaloisField 5 160)
    ∃ (A B : Finset (GaloisField 5 160)) (hA : A.Nonempty) (hB : B.Nonempty),
      A.card = 5 ^ 104 ∧
      B.card = 5 ^ 40 ∧
      Disjoint A B ∧
      A.card * B.card < Fintype.card (GaloisField 5 160) ∧
      discrepancy (PMF.uniformOfFinset (A ×ˢ B) (hA.product hB))
        (paleyBool (GaloisField 5 160)) < 1 / 50 ∧
      ¬PublicCoin.ecomplexity (1 / 4)
        (fun a b out => paleyBool (GaloisField 5 160) a b = out)
        (A : Set (GaloisField 5 160)) (B : Set (GaloisField 5 160)) ≤ (7 : ℕ) := by
  intro _ _ _
  have hcard : Fintype.card (GaloisField 5 160) = 5 ^ 160 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 5 160 (by decide)]
  have hchar : ringChar (GaloisField 5 160) ≠ 2 := by
    rw [ringChar.eq (GaloisField 5 160) 5]
    decide
  have hA_le : 5 ^ 104 ≤ (Finset.univ : Finset (GaloisField 5 160)).card := by
    rw [Finset.card_univ, hcard]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hA_le
  have hB_le : 5 ^ 40 ≤ (Finset.univ \ A).card := by
    rw [Finset.card_sdiff_of_subset hA_sub, Finset.card_univ, hcard, hA_card]
    have hsum : 5 ^ 40 + 5 ^ 104 ≤ 5 ^ 160 := by
      calc 5 ^ 40 + 5 ^ 104
          ≤ 5 ^ 104 + 5 ^ 104 :=
            Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by decide)) _
        _ = 2 * 5 ^ 104 := (two_mul _).symm
        _ ≤ 5 * 5 ^ 104 := Nat.mul_le_mul_right _ (by decide)
        _ = 5 ^ 105 := by rw [← pow_succ']
        _ ≤ 5 ^ 160 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hB_le
  have hdisj : Disjoint A B := disjoint_sdiff_self_right.mono_right hB_sub
  have hA : A.Nonempty := Finset.card_pos.mp (by rw [hA_card]; positivity)
  have hB : B.Nonempty := Finset.card_pos.mp (by rw [hB_card]; positivity)
  have hlindsey : A.card * B.card < Fintype.card (GaloisField 5 160) := by
    rw [hA_card, hB_card, hcard, ← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  have hcardR : (Fintype.card (GaloisField 5 160) : ℝ) = (5 : ℝ) ^ 160 := by
    rw [hcard]; norm_cast
  have hAR : (A.card : ℝ) = (5 : ℝ) ^ 104 := by rw [hA_card]; norm_cast
  have hBR : (B.card : ℝ) = (5 : ℝ) ^ 40 := by rw [hB_card]; norm_cast
  have hsqrt : Real.sqrt (Fintype.card (GaloisField 5 160)) = (5 : ℝ) ^ 80 := by
    rw [hcardR, show (5 : ℝ) ^ 160 = ((5 : ℝ) ^ 80) ^ 2 by rw [← pow_mul],
      Real.sqrt_sq (by positivity)]
  have h1 : (Nat.doubleFactorial 5 : ℝ) * (5 : ℝ) ^ 160 / ((5 : ℝ) ^ 104 * ((5 : ℝ) ^ 40) ^ 3) ≤
      1 / (5 : ℝ) ^ 24 := by
    have hden : (5 : ℝ) ^ 104 * ((5 : ℝ) ^ 40) ^ 3 =
        (5 : ℝ) ^ 160 * ((5 : ℝ) ^ 40 * (5 : ℝ) ^ 24) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    have h15 : (Nat.doubleFactorial 5 : ℝ) ≤ (5 : ℝ) ^ 40 := by
      calc (Nat.doubleFactorial 5 : ℝ) = 15 := by norm_num [Nat.doubleFactorial]
        _ ≤ (5 : ℝ) ^ 2 := by norm_num
        _ ≤ (5 : ℝ) ^ 40 := pow_le_pow_right₀ (by norm_num) (by decide)
    rw [hden, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (Nat.doubleFactorial 5 : ℝ) * (5 : ℝ) ^ 160 * (5 : ℝ) ^ 24
        ≤ (5 : ℝ) ^ 40 * (5 : ℝ) ^ 160 * (5 : ℝ) ^ 24 := by gcongr
      _ = (5 : ℝ) ^ 160 * ((5 : ℝ) ^ 40 * (5 : ℝ) ^ 24) := by ring
  have h2 : (2 * (3 : ℝ) * 16 * (5 : ℝ) ^ 80 + 3) / (5 : ℝ) ^ 104 ≤ 97 / (5 : ℝ) ^ 24 := by
    have h3le : (3 : ℝ) ≤ (5 : ℝ) ^ 80 :=
      le_trans (by norm_num : (3 : ℝ) ≤ (5 : ℝ) ^ 1)
        (pow_le_pow_right₀ (by norm_num) (by decide))
    have hnum : 2 * (3 : ℝ) * 16 * (5 : ℝ) ^ 80 + 3 ≤ 97 * (5 : ℝ) ^ 80 := by linarith
    have ha_split : (5 : ℝ) ^ 104 = (5 : ℝ) ^ 80 * (5 : ℝ) ^ 24 := by rw [← pow_add]
    rw [ha_split]
    calc (2 * (3 : ℝ) * 16 * (5 : ℝ) ^ 80 + 3) / ((5 : ℝ) ^ 80 * (5 : ℝ) ^ 24)
        ≤ (97 * (5 : ℝ) ^ 80) / ((5 : ℝ) ^ 80 * (5 : ℝ) ^ 24) := by gcongr
      _ = 97 / (5 : ℝ) ^ 24 := by field_simp
  have h3 : (1 / (5 : ℝ) ^ 104) ^ 6 ≤ 1 / (5 : ℝ) ^ 24 := by
    have hbase : (1 : ℝ) / (5 : ℝ) ^ 104 ≤ 1 / (5 : ℝ) ^ 4 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
    calc (1 / (5 : ℝ) ^ 104) ^ 6
        ≤ (1 / (5 : ℝ) ^ 4) ^ 6 := pow_le_pow_left₀ (by positivity) hbase 6
      _ = 1 / (5 : ℝ) ^ 24 := by rw [_root_.one_div_pow, ← pow_mul]
  have hW := weilSquarefreeCharBound_stepanov hchar
  refine ⟨A, B, hA, hB, hA_card, hB_card, hdisj, hlindsey, ?_, ?_⟩
  · have hdisc := discrepancy_paleyBool_pow_le (by norm_num) hW 3 (by decide) hA hB
    change discrepancy (PMF.uniformOfFinset (A ×ˢ B) (hA.product hB))
        (paleyBool (GaloisField 5 160)) ^ 6 ≤
      (2 : ℝ) ^ 6 *
        (((Nat.doubleFactorial 5 : ℝ) * (Fintype.card (GaloisField 5 160) : ℝ) /
            ((A.card : ℝ) * (B.card : ℝ) ^ 3)) +
          ((2 * (3 : ℝ) * 16 * Real.sqrt (Fintype.card (GaloisField 5 160)) + (3 : ℝ)) /
            (A.card : ℝ)) +
          (1 / (A.card : ℝ)) ^ 6) at hdisc
    rw [hsqrt, hcardR, hAR, hBR] at hdisc
    have hpow_lt : discrepancy (PMF.uniformOfFinset (A ×ˢ B) (hA.product hB))
        (paleyBool (GaloisField 5 160)) ^ 6 < (1 / 50 : ℝ) ^ 6 := by
      have htot : (2 : ℝ) ^ 6 * (1 / (5 : ℝ) ^ 24 + 97 / (5 : ℝ) ^ 24 + 1 / (5 : ℝ) ^ 24) <
          (1 / 50 : ℝ) ^ 6 := by norm_num
      exact hdisc.trans_lt <|
        lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) (by positivity)) htot
    by_contra hge
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 50) (not_lt.mp hge) 6]
  · intro hP
    have herr : (1 / 4 : ℝ) = 1 / 2 - 1 / 4 := by norm_num
    rw [herr] at hP
    have hcomm := paleyBool_asymmetric_publicCoin_comm_lower_bound_of_disjoint
      (by norm_num) hW 3 (by decide) hA hB hdisj (by norm_num : (0 : ℝ) ≤ 1 / 4) hP
    change (2 * (1 / 4 : ℝ)) ^ 6 ≤
      ((2 : ℝ) ^ 7) ^ 6 *
        (((Nat.doubleFactorial 5 : ℝ) * (Fintype.card (GaloisField 5 160) : ℝ) /
            ((A.card : ℝ) * (B.card : ℝ) ^ 3)) +
          ((2 * (3 : ℝ) * 16 * Real.sqrt (Fintype.card (GaloisField 5 160)) + (3 : ℝ)) /
            (A.card : ℝ))) at hcomm
    rw [hsqrt, hcardR, hAR, hBR] at hcomm
    have hrhs_le : ((2 : ℝ) ^ 7) ^ 6 *
          (((Nat.doubleFactorial 5 : ℝ) * (5 : ℝ) ^ 160 / ((5 : ℝ) ^ 104 * ((5 : ℝ) ^ 40) ^ 3)) +
            ((2 * (3 : ℝ) * 16 * (5 : ℝ) ^ 80 + 3) / (5 : ℝ) ^ 104)) ≤
        ((2 : ℝ) ^ 7) ^ 6 * (1 / (5 : ℝ) ^ 24 + 97 / (5 : ℝ) ^ 24) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    have hstrict : ((2 : ℝ) ^ 7) ^ 6 * (1 / (5 : ℝ) ^ 24 + 97 / (5 : ℝ) ^ 24) <
        (2 * (1 / 4 : ℝ)) ^ 6 := by norm_num
    linarith

/-! ### 4. Paley second-moment witness and conditional `ReadOnceProgram` learning specialization -/

example :
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    let q : ZMod 5 → ℝ := fun _ => (1 : ℝ) / 5
    ∑ a : ZMod 5, (∑ x : ZMod 5, q x * signVal (paleyBool (ZMod 5) a x)) ^ 2 ≤
      (Real.sqrt (Fintype.card (ZMod 5)) + 1) ^ 2 * (∑ x : ZMod 5, q x ^ 2) - 1 := by
  intro _
  refine paleyBool_secondMoment_le (by rw [ZMod.card 5]) (fun _ => (1 : ℝ) / 5) ?_
  simp [ZMod.card 5]

-- Conditional learner-implication specialization of `paleyLearning_memory_sample_lower_bound` on
-- `GaloisField 5 110`: discharges the concrete field side conditions (`|F| = 5 ^ 110 ≡ 1 [MOD 4]`
-- and `2 ^ 80 ≤ 5 ^ 110`, with `L = 110 * log₂ 5 > 255` clearing the trivial `(29 / 30) * L`
-- crossover on both disjuncts), so any learner `(P, guess)` exceeding success probability
-- `2 ^ (-L / 30)` obeys the memory-or-sample lower bound.
example :
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have : Fintype (GaloisField 5 110) := Fintype.ofFinite (GaloisField 5 110)
    have : DecidableEq (GaloisField 5 110) := Classical.decEq (GaloisField 5 110)
    ∀ {S : Type*} [Fintype S] {m : ℕ} (P : ReadOnceProgram m S (GaloisField 5 110 × Bool))
      (guess : S → GaloisField 5 110),
      (2 : ℝ) ^ (-Real.logb 2 (Fintype.card (GaloisField 5 110)) / 30) <
        learningSuccProb P guess (paleyBool (GaloisField 5 110)) →
      (2 : ℝ) ^ (Real.logb 2 (Fintype.card (GaloisField 5 110)) ^ 2 / 256) ≤
          (Fintype.card S : ℝ) ∨
        (2 : ℝ) ^ (Real.logb 2 (Fintype.card (GaloisField 5 110)) / 30) ≤ (m : ℝ) := by
  intro _ _ _ S _ m P guess hsucc
  have hcard : Fintype.card (GaloisField 5 110) = 5 ^ 110 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 5 110 (by decide)]
  have hq : Fintype.card (GaloisField 5 110) % 4 = 1 := by
    rw [hcard, Nat.pow_mod]
  have hge : (2 : ℝ) ^ 80 ≤ (Fintype.card (GaloisField 5 110) : ℝ) := by
    rw [hcard]
    have hnat : 2 ^ 80 ≤ 5 ^ 110 := by
      calc 2 ^ 80 = (2 ^ 2) ^ 40 := by rw [← pow_mul]
        _ ≤ 5 ^ 40 := Nat.pow_le_pow_left (by decide) 40
        _ ≤ 5 ^ 110 := Nat.pow_le_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  exact paleyLearning_memory_sample_lower_bound hq hge P guess hsucc

/-! ### 5. Concrete `d = 1` short-interval witness (`p = 19, |I| = 9`, bias `4 / 9 < 1 / 2`) -/

example :
    have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    let I : Finset (ZMod 19) := (Finset.range 9).image fun k : ℕ => (k : ZMod 19)
    have hI : I.Nonempty := ⟨0, Finset.mem_image.mpr ⟨0, by decide, rfl⟩⟩
    ShortIntervalSquarefreeCharBound 19 I 1 1 (1 / 2) ∧
      IsKWiseSmallBias 1 ((4 : ℝ) / 9)
        ((PMF.uniformOfFinset I hI).map (legendreSmallBiasGen 19 19)) := by
  intro _ I hI
  have hI_card : I.card = 9 := by
    dsimp only [I]
    clear * -
    decide
  have hburg : ShortIntervalSquarefreeCharBound 19 I 1 1 (1 / 2) := by
    intro U hU hU1
    have hU_eq : U.card = 1 := le_antisymm hU1 (Finset.card_pos.mpr hU)
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hU_eq
    have hpow : ((I.card : ℝ) ^ (1 - (1 / 2 : ℝ))) = 3 := by
      rw [hI_card]
      have h9 : ((9 : ℕ) : ℝ) = (3 : ℝ) ^ 2 := by norm_num
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, h9,
        Real.sqrt_sq (by norm_num)]
    rw [Finset.card_singleton, Nat.cast_one, mul_one, hpow, one_mul]
    have hchar : ringChar (ZMod 19) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
    have hleg : ∀ a : ZMod 19,
        quadraticChar (ZMod 19) a = if a = 0 then 0 else if a ^ 9 = 1 then 1 else -1 := by
      intro a
      by_cases ha : a = 0
      · subst ha; simp
      · rw [ite_eq_right ha, quadraticChar_eq_pow_of_char_ne_two hchar ha, ZMod.card 19]
    have hint : ∀ z : ZMod 19,
        |∑ x ∈ (Finset.range 9).image (fun k : ℕ => (k : ZMod 19)),
          (if x - z = 0 then (0 : ℤ) else if (x - z) ^ 9 = 1 then 1 else -1)| ≤ 3 := by
      clear * -
      decide
    have hprod :
        ∑ x ∈ I, (quadraticChar (ZMod 19) (∏ z ∈ ({y} : Finset (ZMod 19)), (x - z)) : ℝ) =
        ((∑ x ∈ I,
          (if x - y = 0 then (0 : ℤ) else if (x - y) ^ 9 = 1 then 1 else -1) : ℤ) : ℝ) := by
      simp only [Finset.prod_singleton, Int.cast_sum, hleg]
    rw [hprod, ← Int.cast_abs]
    exact_mod_cast hint y
  refine ⟨hburg, ?_⟩
  have hsb := isKWiseSmallBias_legendreShortIntervalGen (p := 19) (n := 19) (k := 1) le_rfl hI
    (by norm_num) hburg
  have hval : (1 * ((1 : ℕ) : ℝ) * (I.card : ℝ) ^ (1 - (1 / 2 : ℝ)) + ((1 : ℕ) : ℝ)) / I.card =
      (4 : ℝ) / 9 := by
    rw [hI_card]
    have h9 : ((9 : ℕ) : ℝ) = (3 : ℝ) ^ 2 := by norm_num
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, h9,
      Real.sqrt_sq (by norm_num)]
    norm_num
  simpa only [hval] using hsb

/-! ### 6. Unconditional Cauchy-trace ROBP, Legendre, and conditional Kane–Williams checks -/

example :
    have : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
    IsKWiseSmallBias 1 ((16 * 1 * Real.sqrt 1009 + 1) / 1009)
      ((PMF.uniformOfFintype (ZMod 1009)).map (legendreSmallBiasGen 1009 1009)) ∧
      (16 * 1 * Real.sqrt 1009 + 1) / 1009 < 1 := by
  intro _
  have hchar : ringChar (ZMod 1009) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  refine ⟨?_, ?_⟩
  · simpa only [Nat.cast_one, Nat.cast_ofNat] using
      isKWiseSmallBias_legendreSmallBiasGen (p := 1009) (n := 1009) (k := 1) le_rfl (by norm_num)
        (weilSquarefreeCharBound_stepanov hchar)
  · have hsq : Real.sqrt 1009 < 32 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith

-- Genuine PRG-stretch (`t = 36 < 37 = L`, nontrivial coordinate reordering `Equiv.Perm (Fin 37)`)
-- witness for `cauchyTraceSmallBiasGen_fools_widthTwo_robp` on `GaloisField 2 36` (error `< 1`).
example :
    have : Fintype (GaloisField 2 36) := Fintype.ofFinite (GaloisField 2 36)
    ∃ α : Fin 37 ↪ GaloisField 2 36,
      ∀ (P : ReadOnceProgram 37 (Fin 2) Bool) (π : Equiv.Perm (Fin 37)),
        |(∑ x : GaloisField 2 36, bitVal ℝ (P.evalPerm π (cauchyTraceSmallBiasGen α x))) /
            (2 ^ 36 : ℝ) -
          (∑ y : BitString 37, bitVal ℝ (P.evalPerm π y)) / (2 ^ 37 : ℝ)| ≤
          (37 : ℝ) * (128 * (37 : ℝ) * (Real.sqrt (2 ^ 36) + 1) / (2 ^ 36 : ℝ)) ∧
          (37 : ℝ) * (128 * (37 : ℝ) * (Real.sqrt (2 ^ 36) + 1) / (2 ^ 36 : ℝ)) < 1 := by
  intro _
  have hcard : Fintype.card (GaloisField 2 36) = 2 ^ 36 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 36 (by decide)]
  have hle : 37 ≤ Fintype.card (GaloisField 2 36) := by rw [hcard]; norm_num
  let α : Fin 37 ↪ GaloisField 2 36 :=
    Function.Embedding.trans ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
      (Fintype.equivFin (GaloisField 2 36)).symm.toEmbedding
  refine ⟨α, fun P π => ⟨?_, ?_⟩⟩
  · simpa only [Nat.cast_ofNat] using
      cauchyTraceSmallBiasGen_fools_widthTwo_robp (t := 36) (L := 37) (by decide) α (by simp) P π
  · have hsq : Real.sqrt ((2 : ℝ) ^ 36) = 2 ^ 18 := by
      rw [show (2 : ℝ) ^ 36 = ((2 : ℝ) ^ 18) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    rw [hsq]
    norm_num

-- Conditional circuit-implication specialization of
-- `size_ge_of_threshold_eval_eq_cauchyTraceKaneWilliamsB` in the concrete positive-LHS regime
-- (`p = 26, ℓ = 600, n = 249600`): discharges all parameter side conditions (`8 ≤ 26`,
-- `249600 = 16 * 26 * 600 ≤ 2 ^ (26 - 8)`, and `0 < LHS`), so any depth-`≤ 2` weighted threshold
-- circuit `c` computing `kaneWilliamsB` under a fan-in-`t` threshold gate (`4 * t ≤ n ^ 3`)
-- obeys the nontrivial size lower bound.
example : 8 ≤ 26 ∧ 249600 = 16 * 26 * 600 ∧ 249600 ≤ 2 ^ (26 - 8) := by decide

example :
    ∀ {p n ℓ t : ℕ} (_hp_eq : p = 26) (_hn_eq : n = 249600) (_hℓ_eq : ℓ = 600),
      4 * t ≤ n ^ 3 →
      ∀ (c : Circuit WeightedThreshold.signature (n + 16 * p * ℓ) t),
        c.depth ≤ 2 → ∀ (θ : ℕ) (hn : n ≤ 2 ^ (p - 8)),
          (∀ y, threshold t θ (c.eval WeightedThreshold.interpretation y) =
            kaneWilliamsB
              (cauchyTraceKaneWilliamsRows (by omega : 1 ≤ p)
                (hn.trans (Nat.pow_le_pow_right two_pos (by omega)))) ℓ y) →
          (0 : ℝ) < (n : ℝ) * ((n : ℝ) - (272 * (p : ℝ) ^ 2 + 54 * (p : ℝ) + 3)) ∧
            (n : ℝ) * ((n : ℝ) - (272 * (p : ℝ) ^ 2 + 54 * (p : ℝ) + 3)) ≤
              4864 * (p : ℝ) ^ 2 * c.size * Real.sqrt (2 * n) := by
  intro p n ℓ t hp_eq hn_eq hℓ_eq ht c hd θ hn hc
  refine ⟨by subst hp_eq hn_eq; norm_num, ?_⟩
  exact size_ge_of_threshold_eval_eq_cauchyTraceKaneWilliamsB (by omega)
    (by rw [hp_eq, hn_eq, hℓ_eq]) hn ht c hd θ hc

/-! ### 7. Strict standard-3 axiom guards on every public headline theorem -/

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.weilSquarefreeCharBound_stepanov'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weilSquarefreeCharBound_stepanov

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.shortIntervalSquarefreeCharBound_univ_stepanov'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shortIntervalSquarefreeCharBound_univ_stepanov

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.weilArtinSchreierBound_stepanov'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weilArtinSchreierBound_stepanov

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.paleyGraph_isRegularOfDegree'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms paleyGraph_isRegularOfDegree

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.paleyGraphIsoCompl'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms paleyGraphIsoCompl

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.paleySignMatrix_transpose'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms paleySignMatrix_transpose

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.paleySignMatrix_sq_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms paleySignMatrix_sq_eq

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.paleyGraph_clique_card_le_sqrt'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms paleyGraph_clique_card_le_sqrt

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.paleyGraph_indepSet_card_le_sqrt'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms paleyGraph_indepSet_card_le_sqrt

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.paleyGraph_kExtension_abs_sub_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms paleyGraph_kExtension_abs_sub_le

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.karatsuba_paley_bipartite_moment_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms karatsuba_paley_bipartite_moment_le

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.discrepancy_paleyBool_pow_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms discrepancy_paleyBool_pow_le

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.paleyBool_asymmetric_publicCoin_comm_lower_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms paleyBool_asymmetric_publicCoin_comm_lower_bound

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.paleyBool_asymmetric_publicCoin_comm_lower_bound_of_disjoint'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms paleyBool_asymmetric_publicCoin_comm_lower_bound_of_disjoint

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.paleyBool_secondMoment_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms paleyBool_secondMoment_eq

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.paleyBool_secondMoment_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms paleyBool_secondMoment_le

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.isSecondMomentExtractor_paleyBool'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isSecondMomentExtractor_paleyBool

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.paleyLearning_memory_sample_lower_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms paleyLearning_memory_sample_lower_bound

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.isKWiseSmallBias_legendreSmallBiasGen'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isKWiseSmallBias_legendreSmallBiasGen

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.isKWiseSmallBias_legendreShortIntervalGen'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isKWiseSmallBias_legendreShortIntervalGen

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.exists_isKWiseIndependent_dist_le_legendreShortIntervalGen'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_isKWiseIndependent_dist_le_legendreShortIntervalGen

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.isKWiseSmallBias_cauchyTraceSmallBiasGen'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isKWiseSmallBias_cauchyTraceSmallBiasGen

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.isSmallBias_cauchyTraceSmallBiasGen'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isSmallBias_cauchyTraceSmallBiasGen

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.cauchyTraceSmallBiasGen_fools_widthTwo_robp'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchyTraceSmallBiasGen_fools_widthTwo_robp

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.cauchyTraceSmallBiasGen_xor_fools_lowDegree'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchyTraceSmallBiasGen_xor_fools_lowDegree

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.isSmallBias_cauchyTraceKaneWilliamsRows_of_weil'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isSmallBias_cauchyTraceKaneWilliamsRows_of_weil

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.size_ge_of_threshold_eval_eq_cauchyTraceKaneWilliamsB'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms size_ge_of_threshold_eval_eq_cauchyTraceKaneWilliamsB

/--
info: 'Cslib.Circuits.Boolean.WeilPaleySmallBias.wireCount_ge_of_threshold_eval_eq_cauchyTraceKaneWilliamsB'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wireCount_ge_of_threshold_eval_eq_cauchyTraceKaneWilliamsB

end WeilPaleySmallBiasChecks
