/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.GenericGroup.Relabel
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Models.AGM
import CslibFrontier.Crypto.Computational.GenericGroup.LinearGame
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UniformRelabel

/-!
# Generic Group Model (GGM) DDH Lower Bounds and AGM Bridge

Extends the generic-group formalization in `CslibFrontier/Crypto/Computational/GenericGroup/`
(`Basic`, `LinearGame`) with:

1. **Decisional Diffie–Hellman in the GGM (`ggmDdhRealGame`, `ggmDdhRandomGame`,
   `advantage_ggmDdh_le_choose`, `advantage_ggmDdh_le`, `le_of_half_le_advantage_ggmDdh`,
   `indistinguishableWithError_ggmDdh`):** proves the Shoup/Maurer generic-group lower bound
   `3 * C(3T + 4, 2) / q ≤ 3 * (3T + 4)² / (2q)` for DDH via the general distribution-comparison
   bound `Cslib.Crypto.GenericGroup.advantage_distGame_le` (original formalization in this
   library's `GenericGroup` setting).
2. **Structural GGM-to-AGM bridge (`initRepTable`, `agmTrackStep`, `compileGGMToAGM`,
   `map_fst_compileGGMToAGM_eq_runGroupOracle`,
   `isValidAlgebraicRep_of_mem_support_compileGGMToAGM`,
   `evalLinearRep_agmLinearFormToCoeffs`):** compiles any `ProbOracleComp (GroupOracleSpec q G) G`
   running against `GenericGroup.groupAnswer q g` into a stateful representation-tracking execution
   with the exact same output distribution whose tracked table entries are all valid
   `AGM.IsValidAlgebraicRep` vectors, and establishes the exact algebraic correspondence between
   `GenericGroup.LinearGame` linear forms and `AGM` coefficient lists (motivated by
   [FuchsbauerKiltzLoss2018]; original formalization).

## Main definitions

* `Cslib.Crypto.Models.GGM.ggmDdhRealGame`, `Cslib.Crypto.Models.GGM.ggmDdhRandomGame`:
  generic-group Decisional Diffie–Hellman real and random games.
* `Cslib.Crypto.Models.GGM.linCombVec`, `Cslib.Crypto.Models.GGM.unitBasisVec`,
  `Cslib.Crypto.Models.GGM.initRepTable`, `Cslib.Crypto.Models.GGM.IsValidRepTable`,
  `Cslib.Crypto.Models.GGM.agmTrackStep`, `Cslib.Crypto.Models.GGM.runGroupOracle`,
  `Cslib.Crypto.Models.GGM.compileGGMToAGM`, `Cslib.Crypto.Models.GGM.agmLinearFormToCoeffs`:
  online GGM-to-AGM linear representation compiler and `LinearGame` linear-form conversion.

## Main results

* `Cslib.Crypto.Models.GGM.advantage_ggmDdh_le_choose`,
  `Cslib.Crypto.Models.GGM.advantage_ggmDdh_le`,
  `Cslib.Crypto.Models.GGM.le_of_half_le_advantage_ggmDdh`,
  `Cslib.Crypto.Models.GGM.indistinguishableWithError_ggmDdh`: sharp binomial, rounded quadratic,
  half-advantage order bound, and family `Game.IndistinguishableWithError` bound for GGM DDH.
* `Cslib.Crypto.Models.GGM.isValidRepTable_initRepTable`,
  `Cslib.Crypto.Models.GGM.isValidAlgebraicRep_linCombVec`,
  `Cslib.Crypto.Models.GGM.map_fst_compileGGMToAGM_eq_runGroupOracle`,
  `Cslib.Crypto.Models.GGM.isValidAlgebraicRep_of_mem_support_compileGGMToAGM`,
  `Cslib.Crypto.Models.GGM.evalDotRep_agmLinearFormToCoeffs`,
  `Cslib.Crypto.Models.GGM.evalLinearRep_agmLinearFormToCoeffs`: GGM-to-AGM transcript compilation
  and `LinearGame` linear-form correspondence theorems.

## References

* Background motivation for the GGM-to-AGM bridge (primary PDF not locally inspected for section
  locators): [G. Fuchsbauer, E. Kiltz, and J. Loss, *The Algebraic Group Model and its
  Applications*][FuchsbauerKiltzLoss2018], IACR ePrint 2017/620.
-/

public section

namespace Cslib.Crypto.Models.GGM

open Cslib Cslib.Crypto Cslib.Crypto.GenericGroup Cslib.Crypto.Models.AGM
open Cslib.Probability OracleComp
open scoped BigOperators ENNReal NNReal

/-! ### Decisional Diffie–Hellman (DDH) in the Generic Group Model -/

section DDH

variable {q : ℕ} {S : Type}

/-- The real-world DDH game in the generic group model: draws a uniform injective labeling `L` and
uniform `a, b : ZMod q`, gives `(L 1, L a, L b, L (a * b))` to the distinguisher `A`, runs it
against `answer L`, and returns its Boolean decision. -/
@[expose] noncomputable def ggmDdhRealGame [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (A : S → S → S → S → ProbOracleComp (GroupOracleSpec q S) Bool) : Game := do
  let L ← PMF.uniformOfFintype (ZMod q ↪ S)
  let a ← PMF.uniformOfFintype (ZMod q)
  let b ← PMF.uniformOfFintype (ZMod q)
  GenericGroup.runLabeled L (A (L 1) (L a) (L b) (L (a * b)))

/-- The random-world DDH game in the generic group model: draws a uniform injective labeling `L`
and independent uniform `a, b, c : ZMod q`, gives `(L 1, L a, L b, L c)` to the distinguisher `A`,
runs it against `answer L`, and returns its Boolean decision. -/
@[expose] noncomputable def ggmDdhRandomGame [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (A : S → S → S → S → ProbOracleComp (GroupOracleSpec q S) Bool) : Game := do
  let L ← PMF.uniformOfFintype (ZMod q ↪ S)
  let a ← PMF.uniformOfFintype (ZMod q)
  let b ← PMF.uniformOfFintype (ZMod q)
  let c ← PMF.uniformOfFintype (ZMod q)
  GenericGroup.runLabeled L (A (L 1) (L a) (L b) (L c))

private noncomputable def ddhRealLaw [NeZero q] : PMF (Fin 3 → ZMod q) :=
  (PMF.uniformOfFintype (ZMod q × ZMod q)).map fun p => ![p.1, p.2, p.1 * p.2]

private noncomputable def ddhRandomLaw [NeZero q] : PMF (Fin 3 → ZMod q) :=
  PMF.uniformOfFintype (Fin 3 → ZMod q)

private theorem ggmDdhRealGame_eq_distGame [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (A : S → S → S → S → ProbOracleComp (GroupOracleSpec q S) Bool) :
    ggmDdhRealGame A =
      GenericGroup.distGame ddhRealLaw fun g u => A g (u 0) (u 1) (u 2) := by
  unfold ggmDdhRealGame GenericGroup.distGame ddhRealLaw
  simp only [PMF.monad_bind_eq_bind, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun L => ?_)
  have hpair : (PMF.uniformOfFintype (ZMod q)).bind
      (fun a => (PMF.uniformOfFintype (ZMod q)).bind fun b =>
        GenericGroup.runLabeled L (A (L 1) (L a) (L b) (L (a * b)))) =
      (PMF.uniformOfFintype (ZMod q × ZMod q)).bind fun p =>
        GenericGroup.runLabeled L (A (L 1) (L p.1) (L p.2) (L (p.1 * p.2))) := by
    relabel_uniform (Equiv.refl (ZMod q × ZMod q))
  simpa only [Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
    hpair

private theorem ggmDdhRandomGame_eq_distGame [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (A : S → S → S → S → ProbOracleComp (GroupOracleSpec q S) Bool) :
    ggmDdhRandomGame A =
      GenericGroup.distGame ddhRandomLaw fun g u => A g (u 0) (u 1) (u 2) := by
  unfold ggmDdhRandomGame GenericGroup.distGame ddhRandomLaw
  simp only [PMF.monad_bind_eq_bind]
  refine congrArg (PMF.bind _) (funext fun L => ?_)
  let e : (ZMod q × ZMod q × ZMod q) ≃ (Fin 3 → ZMod q) :=
    { toFun := fun t => ![t.1, t.2.1, t.2.2]
      invFun := fun u => (u 0, u 1, u 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun u => by
        funext i
        fin_cases i <;> rfl }
  relabel_uniform e

private theorem card_filter_ddh_poly_eq_zero_le [Fact q.Prime]
    {d₀ d₁ d₂ d₃ : ZMod q} (hne : d₀ ≠ 0 ∨ d₁ ≠ 0 ∨ d₂ ≠ 0 ∨ d₃ ≠ 0) :
    (Finset.univ.filter fun p : ZMod q × ZMod q =>
      d₀ * p.1 + d₁ * p.2 + d₂ * (p.1 * p.2) + d₃ = 0).card ≤ 2 * q := by
  have hlin : ∀ {a b : ZMod q}, a ≠ 0 →
      (Finset.univ.filter fun x : ZMod q => a * x + b = 0).card ≤ 1 := fun ha =>
    Finset.card_le_one.mpr fun x hx y hy => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact mul_left_cancel₀ ha (by linear_combination hx - hy)
  by_cases h12 : d₁ = 0 ∧ d₂ = 0
  · rcases h12 with ⟨rfl, rfl⟩
    have hsub : (Finset.univ.filter fun p : ZMod q × ZMod q =>
        d₀ * p.1 + 0 * p.2 + 0 * (p.1 * p.2) + d₃ = 0) ⊆
        (Finset.univ.filter fun x : ZMod q => d₀ * x + d₃ = 0) ×ˢ Finset.univ := by
      rintro ⟨x, y⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_mul, add_zero] at hp
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp⟩, Finset.mem_univ y⟩
    have hx : (Finset.univ.filter fun x : ZMod q => d₀ * x + d₃ = 0).card ≤ 1 := by
      by_cases hd₀ : d₀ = 0
      · have hd₃ : d₃ ≠ 0 := by rcases hne with h | h | h | h <;> simp_all
        simp [hd₀, hd₃]
      · exact hlin hd₀
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_univ, ZMod.card] at hcard
    nlinarith
  · let badX : Finset (ZMod q) := Finset.univ.filter fun x => d₂ * x + d₁ = 0
    have hbad : badX.card ≤ 1 := by
      by_cases hd₂ : d₂ = 0
      · have hd₁ : d₁ ≠ 0 := fun h => h12 ⟨h, hd₂⟩
        simp [badX, hd₂, hd₁]
      · exact hlin hd₂
    have hsub : (Finset.univ.filter fun p : ZMod q × ZMod q =>
        d₀ * p.1 + d₁ * p.2 + d₂ * (p.1 * p.2) + d₃ = 0) ⊆
        (badX ×ˢ Finset.univ) ∪
          Finset.univ.image fun x => (x, -((d₂ * x + d₁)⁻¹ * (d₀ * x + d₃))) := by
      rintro ⟨x, y⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      by_cases ha : d₂ * x + d₁ = 0
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, ha⟩, Finset.mem_univ y⟩)
      · refine Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, Prod.ext rfl ?_⟩)
        dsimp only
        have hy : (d₂ * x + d₁) * y = -(d₀ * x + d₃) := by linear_combination hp
        rw [← mul_neg, ← hy, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h1 : (badX ×ˢ (Finset.univ : Finset (ZMod q))).card ≤ q := by
      rw [Finset.card_product, Finset.card_univ, ZMod.card]
      exact (Nat.mul_le_mul_right q hbad).trans_eq (one_mul q)
    have h2 : (Finset.univ.image
        fun x : ZMod q => (x, -((d₂ * x + d₁)⁻¹ * (d₀ * x + d₃)))).card ≤ q :=
      Finset.card_image_le.trans_eq (by simp [ZMod.card])
    omega

private theorem ddhRealLaw_collision_le [NeZero q] (hq : q.Prime)
    {K K' : (Fin 3 → ZMod q) × ZMod q} (hK : K ≠ K') :
    Game.succProbability (ddhRealLaw.bind fun x =>
      PMF.pure (decide (∑ i : Fin 3, K.1 i * x i + K.2 = ∑ i : Fin 3, K'.1 i * x i + K'.2))) ≤
      2 / (q : ℝ≥0) := by
  have : Fact q.Prime := ⟨hq⟩
  let d₀ := K.1 0 - K'.1 0
  let d₁ := K.1 1 - K'.1 1
  let d₂ := K.1 2 - K'.1 2
  let d₃ := K.2 - K'.2
  have hne : d₀ ≠ 0 ∨ d₁ ≠ 0 ∨ d₂ ≠ 0 ∨ d₃ ≠ 0 := by
    by_contra h
    push Not at h
    apply hK
    refine Prod.ext (funext fun i => ?_) (sub_eq_zero.mp h.2.2.2)
    fin_cases i
    · exact sub_eq_zero.mp h.1
    · exact sub_eq_zero.mp h.2.1
    · exact sub_eq_zero.mp h.2.2.1
  have hle : (ddhRealLaw.bind fun x =>
      PMF.pure (decide (∑ i : Fin 3, K.1 i * x i + K.2 = ∑ i : Fin 3, K'.1 i * x i + K'.2)))
      true ≤ (2 : ℝ≥0∞) / q := by
    unfold ddhRealLaw
    rw [PMF.bind_map, Function.comp_def, PMF.bind_pure_decide_apply_true,
      PMF.toOuterMeasure_uniformOfFintype, Fintype.card_prod, ZMod.card]
    simp only [Set.mem_ofPred_eq]
    have heq : (Finset.univ.filter fun p : ZMod q × ZMod q =>
        ∑ i : Fin 3, K.1 i * (![p.1, p.2, p.1 * p.2] : Fin 3 → ZMod q) i + K.2 =
          ∑ i : Fin 3, K'.1 i * (![p.1, p.2, p.1 * p.2] : Fin 3 → ZMod q) i + K'.2) =
        Finset.univ.filter fun p : ZMod q × ZMod q =>
          d₀ * p.1 + d₁ * p.2 + d₂ * (p.1 * p.2) + d₃ = 0 := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, d₀, d₁, d₂, d₃]
      constructor <;> intro hp <;> linear_combination hp
    rw [heq]
    have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    have hqt : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
    refine (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_filter_ddh_poly_eq_zero_le hne)) zero_le).trans_eq ?_
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl hq0) (Or.inl hqt),
      mul_assoc, ← mul_assoc (q : ℝ≥0∞), ENNReal.mul_inv_cancel hq0 hqt, one_mul, div_eq_mul_inv]
  ennreal_to_nnreal [Game.succProbability] using hle

/-- **Generic-group DDH lower bound, sharp binomial form**: for prime `q` and any distinguisher `A`
making at most `T` group oracle queries on every path,
`Game.advantage (ggmDdhRealGame A) (ggmDdhRandomGame A) ≤ 3 * (3T + 4).choose 2 / q`. -/
theorem advantage_ggmDdh_le_choose [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (hq : q.Prime) {T : ℕ}
    {A : S → S → S → S → ProbOracleComp (GroupOracleSpec q S) Bool}
    (hA : ∀ g u v w, (A g u v w).IsQueryBounded T) :
    Game.advantage (ggmDdhRealGame A) (ggmDdhRandomGame A) ≤
      (3 * ((3 * T + 4).choose 2 : ℕ) : ℝ≥0) / q := by
  rw [ggmDdhRealGame_eq_distGame, ggmDdhRandomGame_eq_distGame]
  have h := GenericGroup.advantage_distGame_le
    (A := fun g u => A g (u 0) (u 1) (u 2)) (fun g u => hA g (u 0) (u 1) (u 2))
    (fun _ _ hne => ddhRealLaw_collision_le hq hne)
    (fun _ _ hne => GenericGroup.succProbability_uniform_linearForm_eq_le hq hne)
  refine h.trans_eq ?_
  rw [Fintype.card_fin]
  have h21 : (2 : ℝ≥0) / q + 1 / q = 3 / q := by
    rw [← add_div]
    norm_num
  rw [h21]
  ring

/-- **Generic-group DDH lower bound, quadratic form**: for prime `q` and any `T`-query
distinguisher `A`, `Game.advantage (ggmDdhRealGame A) (ggmDdhRandomGame A) ≤ 3 * (3T + 4)² / (2q)`.
-/
theorem advantage_ggmDdh_le [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (hq : q.Prime) {T : ℕ}
    {A : S → S → S → S → ProbOracleComp (GroupOracleSpec q S) Bool}
    (hA : ∀ g u v w, (A g u v w).IsQueryBounded T) :
    Game.advantage (ggmDdhRealGame A) (ggmDdhRandomGame A) ≤
      3 * (3 * T + 4 : ℝ≥0) ^ 2 / (2 * q) := by
  refine (advantage_ggmDdh_le_choose hq hA).trans ?_
  have h := Nat.choose_le_pow_div (α := ℝ≥0) 2 (3 * T + 4)
  rw [Nat.factorial_two] at h
  push_cast at h ⊢
  calc 3 * ((3 * T + 4).choose 2 : ℝ≥0) / q
      ≤ 3 * ((3 * T + 4 : ℝ≥0) ^ 2 / 2) / q := by gcongr
    _ = 3 * (3 * T + 4 : ℝ≥0) ^ 2 / (2 * q) := by
        rw [mul_div_assoc, div_div, mul_comm (2 : ℝ≥0) (q : ℝ≥0)]
        ring

/-- **DDH half-advantage order bound**: achieving GGM DDH advantage at least `1 / 2` in `T` queries
requires `q ≤ 3 * (3T + 4)²`. -/
theorem le_of_half_le_advantage_ggmDdh [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (hq : q.Prime) {T : ℕ}
    {A : S → S → S → S → ProbOracleComp (GroupOracleSpec q S) Bool}
    (hA : ∀ g u v w, (A g u v w).IsQueryBounded T)
    (h : 1 / 2 ≤ Game.advantage (ggmDdhRealGame A) (ggmDdhRandomGame A)) :
    q ≤ 3 * (3 * T + 4) ^ 2 := by
  have hpos : (0 : ℝ≥0) < 2 * q := mul_pos two_pos (Nat.cast_pos.mpr hq.pos)
  have h' := (le_div_iff₀ hpos).mp (h.trans (advantage_ggmDdh_le hq hA))
  have h'' : ((1 / 2 * (2 * q) : ℝ≥0) : ℝ) ≤ ((3 * (3 * T + 4 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) := h'
  exact_mod_cast (by cast_linarith : (q : ℝ) ≤ (3 * (3 * T + 4) ^ 2 : ℕ))

/-- Family-indexed `Game.IndistinguishableWithError` packaging of the generic-group DDH lower
bound for query schedule `T : ℕ → ℕ`. -/
theorem indistinguishableWithError_ggmDdh (q : ℕ → ℕ) (S : ℕ → Type)
    [∀ n, NeZero (q n)] [∀ n, Fintype (S n)] [∀ n, Nonempty (ZMod (q n) ↪ S n)]
    (hq : ∀ n, (q n).Prime) (T : ℕ → ℕ) :
    Game.IndistinguishableWithError
      (fun (A : ∀ n, S n → S n → S n → S n → ProbOracleComp (GroupOracleSpec (q n) (S n)) Bool)
          n => ggmDdhRealGame (A n))
      (fun A n => ggmDdhRandomGame (A n))
      (fun A => ∀ n g u v w, (A n g u v w).IsQueryBounded (T n))
      (fun n => (3 * ((3 * T n + 4).choose 2 : ℕ) : ℝ≥0) / q n) :=
  fun _ hA n => advantage_ggmDdh_le_choose (hq n) (hA n)

end DDH

/-! ### Structural bridge: GGM query transcripts to AGM linear representations -/

section GGMToAGMBridge

variable {q : ℕ}

/-- Linear combination `κ₁ • v₁ + κ₂ • v₂` of two `ZMod q` coefficient vectors. -/
@[expose] def linCombVec (κ₁ : ZMod q) (v₁ : List (ZMod q)) (κ₂ : ZMod q)
    (v₂ : List (ZMod q)) : List (ZMod q) :=
  List.zipWith (fun a b => κ₁ * a + κ₂ * b) v₁ v₂

@[simp] theorem length_linCombVec (κ₁ : ZMod q) (v₁ : List (ZMod q)) (κ₂ : ZMod q)
    (v₂ : List (ZMod q)) :
    (linCombVec κ₁ v₁ κ₂ v₂).length = min v₁.length v₂.length := by
  simp [linCombVec]

/-- The `idx`-th standard unit basis vector of length `len` over `ZMod q`. -/
@[expose] def unitBasisVec (q len idx : ℕ) : List (ZMod q) :=
  (List.range len).map fun i => if i = idx then (1 : ZMod q) else 0

@[simp] theorem length_unitBasisVec (q len idx : ℕ) : (unitBasisVec q len idx).length = len := by
  simp [unitBasisVec]

/-- Initial GGM-to-AGM representation table mapping each received group element `basis[i]` to the
`i`-th unit basis vector of length `basis.length`. -/
@[expose] def initRepTable {G : Type} (basis : List G) : List (G × List (ZMod q)) :=
  (List.range basis.length).zipWith (fun i x => (x, unitBasisVec q basis.length i)) basis

/-- Invariant on a GGM representation table: every recorded `(elem, coeffs)` pair is a valid AGM
linear representation of `elem` over `basis`. -/
@[expose] def IsValidRepTable {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    (basis : List G) (tab : List (G × List (ZMod q))) : Prop :=
  ∀ p ∈ tab, AGM.IsValidAlgebraicRep p.2 basis p.1

/-- Combining two valid linear representations with scalars `(κ₁, κ₂)` yields a valid linear
representation of `κ₁ • elem₁ + κ₂ • elem₂`. -/
theorem isValidAlgebraicRep_linCombVec {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    {basis : List G} {v₁ v₂ : List (ZMod q)} {elem₁ elem₂ : G}
    (h₁ : AGM.IsValidAlgebraicRep v₁ basis elem₁) (h₂ : AGM.IsValidAlgebraicRep v₂ basis elem₂)
    (κ₁ κ₂ : ZMod q) :
    AGM.IsValidAlgebraicRep (linCombVec κ₁ v₁ κ₂ v₂) basis (κ₁ • elem₁ + κ₂ • elem₂) := by
  refine ⟨by simp [h₁.1, h₂.1], ?_⟩
  have hcomb : linCombVec κ₁ v₁ κ₂ v₂ =
      List.zipWith (· + ·) (v₁.map (κ₁ * ·)) (v₂.map (κ₂ * ·)) := by
    apply List.ext_getElem (by simp [linCombVec])
    intro i hi _
    simp only [linCombVec, List.length_zipWith] at hi
    simp [linCombVec]
  rw [hcomb, AGM.evalLinearRep_add (by simp [h₁.1]) (by simp [h₂.1]), AGM.evalLinearRep_smul,
    AGM.evalLinearRep_smul, h₁.2, h₂.2]

private theorem evalLinearRep_unitBasisVec_aux {G : Type} [AddCommGroup G] [Module (ZMod q) G] :
    ∀ (bs : List G) (offset idx : ℕ),
      AGM.evalLinearRep
        ((List.range bs.length).map fun i => if offset + i = idx then (1 : ZMod q) else 0) bs =
        if h : offset ≤ idx ∧ idx < offset + bs.length then bs[idx - offset]'(by omega) else 0
  | [], _, _ => by simp
  | b :: bs, offset, idx => by
    simp only [List.length_cons]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, AGM.evalLinearRep_cons]
    have htail : ((List.range bs.length).map
        ((fun i => if offset + i = idx then (1 : ZMod q) else 0) ∘ Nat.succ)) =
        (List.range bs.length).map fun i => if (offset + 1) + i = idx then (1 : ZMod q) else 0 := by
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, show offset + (i + 1) = offset + 1 + i by omega]
    rw [htail, evalLinearRep_unitBasisVec_aux bs (offset + 1) idx]
    by_cases h0 : offset = idx
    · subst h0
      simp
    · have h0' : ¬ offset + 0 = idx := by omega
      simp only [h0', ↓reduceIte, zero_smul, zero_add]
      by_cases hr : offset + 1 ≤ idx ∧ idx < offset + 1 + bs.length
      · have hr' : offset ≤ idx ∧ idx < offset + (bs.length + 1) := by omega
        have hidx : idx - offset = (idx - (offset + 1)) + 1 := by omega
        simp [hr, hr', hidx]
      · have hr' : ¬ (offset ≤ idx ∧ idx < offset + (bs.length + 1)) := by omega
        rw [dite_eq_right hr, dite_eq_right hr']

/-- Every entry of `initRepTable basis` is a valid AGM linear representation over `basis`. -/
theorem isValidRepTable_initRepTable {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    (basis : List G) :
    IsValidRepTable (q := q) basis (initRepTable basis) := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  simp only [initRepTable, List.length_zipWith, List.length_range, min_self] at hi
  simp only [initRepTable, List.getElem_zipWith, List.getElem_range]
  refine ⟨by simp, ?_⟩
  have h := evalLinearRep_unitBasisVec_aux (q := q) basis 0 i
  simp only [Nat.zero_add, Nat.zero_le, true_and, hi, ↓reduceDIte, Nat.sub_zero] at h
  exact h

/-- Evaluate a `ProbOracleComp (GroupOracleSpec q G)` against the concrete group oracle
`GenericGroup.groupAnswer q g`. -/
@[expose] noncomputable def runGroupOracle {G α : Type} [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (prog : ProbOracleComp (GroupOracleSpec q G) α) : PMF α :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun query =>
      PMF.pure (GenericGroup.groupAnswer q g query))
    prog

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α]
    {a : α} {b : β} {l : List (α × β)} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨before, after, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  simp

/-- Stateful GGM-to-AGM oracle step: answers every query identically to `groupAnswer q g`, while
extending the representation table with the exact AGM linear combination vector for every `.label`
query and every `.op` query on previously recorded elements. -/
@[expose] noncomputable def agmTrackStep {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (g : G) (rest : List G) :
    (query : GroupQuery q G) →
      StateT (List (G × List (ZMod q))) PMF (GroupOracleSpec q G query)
  | .label β => fun tab =>
      PMF.pure (β • g, (β • g, β :: List.replicate rest.length 0) :: tab)
  | .op ℓ₁ ℓ₂ κ₁ κ₂ => fun tab =>
      let res := κ₁ • ℓ₁ + κ₂ • ℓ₂
      let tab' :=
        match tab.lookup ℓ₁, tab.lookup ℓ₂ with
        | some v₁, some v₂ => (res, linCombVec κ₁ v₁ κ₂ v₂) :: tab
        | _, _ => tab
      PMF.pure (some res, tab')

private theorem evalLinearRep_replicate_zero {G : Type} [AddCommGroup G] [Module (ZMod q) G] :
    ∀ (bs : List G), AGM.evalLinearRep (List.replicate bs.length (0 : ZMod q)) bs = 0
  | [] => by simp
  | _ :: bs => by simp [List.replicate_succ, evalLinearRep_replicate_zero bs]

/-- Every step of `agmTrackStep` preserves `IsValidRepTable (g :: rest)`. -/
theorem isValidRepTable_agmTrackStep {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (g : G) (rest : List G) (query : GroupQuery q G)
    {tab tab' : List (G × List (ZMod q))} (htab : IsValidRepTable (g :: rest) tab)
    {res : GroupOracleSpec q G query}
    (hmem : (res, tab') ∈ (agmTrackStep g rest query tab).support) :
    IsValidRepTable (g :: rest) tab' := by
  cases query with
  | label β =>
    simp only [agmTrackStep, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨-, rfl⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · refine ⟨by simp, ?_⟩
      simp [evalLinearRep_replicate_zero]
    · exact htab p hp'
  | op ℓ₁ ℓ₂ κ₁ κ₂ =>
    simp only [agmTrackStep, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨-, rfl⟩
    cases h₁ : tab.lookup ℓ₁ with
    | none => exact htab
    | some v₁ =>
      cases h₂ : tab.lookup ℓ₂ with
      | none => exact htab
      | some v₂ =>
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact isValidAlgebraicRep_linCombVec
            (htab (ℓ₁, v₁) (mem_of_lookup_eq_some h₁))
            (htab (ℓ₂, v₂) (mem_of_lookup_eq_some h₂)) κ₁ κ₂
        · exact htab p hp'

/-- Online GGM-to-AGM compiler: executes `prog` against `agmTrackStep g rest` starting from
`initRepTable (g :: rest)`, returning its output group element `z` together with the tracked AGM
linear representation `tab.lookup z` over `g :: rest`. -/
@[expose] noncomputable def compileGGMToAGM {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (g : G) (rest : List G)
    (prog : ProbOracleComp (GroupOracleSpec q G) G) : PMF (G × Option (List (ZMod q))) :=
  ((OracleComp.interpret
      (OracleComp.sumHandler
        (fun i s => (ProbComp.unifOracle i).map fun r => (r, s))
        (agmTrackStep g rest))
      prog).run (initRepTable (g :: rest))).map fun r => (r.1, r.2.lookup r.1)

/-- **Distributional equivalence of GGM-to-AGM compilation**: forgetting the extracted
representation from `compileGGMToAGM g rest prog` yields the exact distribution of
`runGroupOracle g prog`. -/
theorem map_fst_compileGGMToAGM_eq_runGroupOracle {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (g : G) (rest : List G)
    (prog : ProbOracleComp (GroupOracleSpec q G) G) :
    (compileGGMToAGM g rest prog).map Prod.fst = runGroupOracle g prog := by
  unfold compileGGMToAGM runGroupOracle
  let oracle := OracleComp.sumHandler ProbComp.unifOracle
    fun query => PMF.pure (GenericGroup.groupAnswer q g query)
  have hmap := OracleComp.run_interpret_map_state
    (OracleComp.sumHandler
      (fun i s => (ProbComp.unifOracle i).map fun r => (r, s))
      (agmTrackStep g rest))
    (fun i () => (fun a => (a, ())) <$> oracle i)
    (fun _ => ())
    (fun i s => by
      cases i with
      | inl c =>
        simp [oracle, OracleComp.sumHandler, PMF.monad_map_eq_map, PMF.map_comp,
          Function.comp_def]
      | inr query =>
        cases query with
        | label β =>
          simp [oracle, OracleComp.sumHandler, agmTrackStep, GenericGroup.groupAnswer,
            PMF.monad_map_eq_map]
        | op ℓ₁ ℓ₂ κ₁ κ₂ =>
          simp [oracle, OracleComp.sumHandler, agmTrackStep, GenericGroup.groupAnswer,
            PMF.monad_map_eq_map])
    prog (initRepTable (g :: rest))
  have hstateless := OracleComp.run_interpret_stateless (State := Unit) oracle prog ()
  have hboth := congrArg (PMF.map Prod.fst) (hmap.trans hstateless)
  have hid : ((fun a => (a, ())) <$> OracleComp.interpret oracle prog).map Prod.fst =
      OracleComp.interpret oracle prog := by
    rw [PMF.monad_map_eq_map, PMF.map_comp]
    exact PMF.map_id _
  simpa [oracle, PMF.map_comp, Function.comp_def] using hboth.trans hid

/-- **Soundness of GGM-to-AGM compilation**: whenever `compileGGMToAGM g rest prog` outputs
`(z, some coeffs)` in its support, `coeffs` is a valid AGM linear representation of `z` over
`g :: rest`. -/
theorem isValidAlgebraicRep_of_mem_support_compileGGMToAGM {G : Type} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] (g : G) (rest : List G)
    (prog : ProbOracleComp (GroupOracleSpec q G) G) {z : G} {coeffs : List (ZMod q)}
    (hmem : (z, some coeffs) ∈ (compileGGMToAGM g rest prog).support) :
    AGM.IsValidAlgebraicRep coeffs (g :: rest) z := by
  unfold compileGGMToAGM at hmem
  rw [PMF.mem_support_map_iff] at hmem
  obtain ⟨⟨z', tab⟩, hrun, heq⟩ := hmem
  rcases Prod.mk.inj heq with ⟨rfl, hlook⟩
  have hpres : ∀ (i : ℕ ⊕ GroupQuery q G) (s : List (G × List (ZMod q))),
      IsValidRepTable (g :: rest) s →
      ∀ (a : probOracleSpec (GroupOracleSpec q G) i) (s' : List (G × List (ZMod q))),
        (a, s') ∈ (OracleComp.sumHandler
          (fun i s => (ProbComp.unifOracle i).map fun r => (r, s))
          (agmTrackStep g rest) i s).support →
        IsValidRepTable (g :: rest) s' := by
    intro i s hs a s' hsupp
    cases i with
    | inl c =>
      dsimp only [OracleComp.sumHandler] at hsupp
      rw [PMF.mem_support_map_iff] at hsupp
      obtain ⟨r, -, hr⟩ := hsupp
      rcases Prod.mk.inj hr with ⟨-, rfl⟩
      exact hs
    | inr query =>
      exact isValidRepTable_agmTrackStep g rest query hs hsupp
  have htab := OracleComp.run_interpret_invariant _ (IsValidRepTable (g :: rest)) hpres prog
    (initRepTable (g :: rest)) (isValidRepTable_initRepTable (g :: rest)) z' tab hrun
  exact htab (z', coeffs) (mem_of_lookup_eq_some hlook)

/-- Convert a `GenericGroup.LinearGame` linear form `F = (a, b) : (Fin k → ZMod q) × ZMod q`
(standing for `∑ i, a i * X i + b`) into the corresponding AGM coefficient list `b :: List.ofFn a`
over the basis `g :: List.ofFn (fun i => x i • g)`. -/
@[expose] def agmLinearFormToCoeffs {k : ℕ} (F : (Fin k → ZMod q) × ZMod q) : List (ZMod q) :=
  F.2 :: List.ofFn F.1

/-- `agmLinearFormToCoeffs` matches `LinearGame` scalar evaluation `∑ i, F.1 i * x i + F.2`. -/
theorem evalDotRep_agmLinearFormToCoeffs {k : ℕ} (F : (Fin k → ZMod q) × ZMod q)
    (x : Fin k → ZMod q) :
    AGM.evalDotRep (agmLinearFormToCoeffs F) (1 :: List.ofFn x) =
      ∑ i : Fin k, F.1 i * x i + F.2 := by
  have hzip : List.zipWith (· * ·) (List.ofFn F.1) (List.ofFn x) =
      List.ofFn fun i : Fin k => F.1 i * x i := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_zipWith, List.length_ofFn, min_self] at hi
    simp
  rw [agmLinearFormToCoeffs, AGM.evalDotRep_cons, mul_one, AGM.evalDotRep, hzip, List.sum_ofFn,
    add_comm]

/-- `agmLinearFormToCoeffs` evaluates over `g :: List.ofFn (fun i => x i • g)` to
`(∑ i, F.1 i * x i + F.2) • g`, establishing the exact algebraic correspondence between
`GenericGroup.LinearGame` linear forms and `AGM` linear representations. -/
theorem evalLinearRep_agmLinearFormToCoeffs {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    (g : G) {k : ℕ} (F : (Fin k → ZMod q) × ZMod q) (x : Fin k → ZMod q) :
    AGM.evalLinearRep (agmLinearFormToCoeffs F) (g :: List.ofFn fun i => x i • g) =
      (∑ i : Fin k, F.1 i * x i + F.2) • g := by
  have hbasis : (g :: List.ofFn fun i => x i • g) = (1 :: List.ofFn x).map (· • g) := by
    simp [List.ofFn_eq_map, List.map_map, Function.comp_def]
  rw [hbasis, AGM.evalLinearRep_map_smul, evalDotRep_agmLinearFormToCoeffs]

end GGMToAGMBridge

end Cslib.Crypto.Models.GGM
