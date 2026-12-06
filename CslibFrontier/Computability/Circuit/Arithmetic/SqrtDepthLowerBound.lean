/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.SemanticSetMultilinear
public import CslibFrontier.Computability.Circuit.Arithmetic.SetMultilinearize
import CslibFrontier.Computability.Circuit.Arithmetic.GeneralLowerBound
import CslibFrontier.Tactic.LinarithCast

/-!
# Sharp `√d` lower bounds at low product-depth over any field

Limaye, Srinivasan and Tavenas [LimayeSrinivasanTavenas2021] obtain an `n ^ Ω(√d)` lower bound for
product-depth-two set-multilinear circuits (and hence for general product-depth-one `ΣΠΣ` circuits
after set-multilinearization), improving the `d ^ (1 / 3)` exponent yielded by specializing the
general `RelativeRankUpper` bound to `Δ = 2`.

This module proves this sharp `√d` bound over every field `K` (all characteristics `p ≥ 0`), for
both syntactically and semantically set-multilinear product-depth-two formulas and circuits, and for
unrestricted product-depth-one (`ΣΠΣ`) formulas and simple circuits via Forbes's characteristic-free
set-multilinearization (`SPFormula.smPart`, [Forbes2024]):

* `SPFormula.IsSetMultilinear.two_rpow_sqrt_le_nodeCount_of_imm` and
  `SPFormula.IsSemSetMultilinear.two_rpow_sqrt_le_nodeCount_of_imm`: for `4 * Nat.sqrt d ≤ k`
  and `2 ^ k ≤ n`, every set-multilinear formula of product-depth at most `2` computing `IMM_{n,d}`
  has at least `2 ^ (k (√d / 24 - 1 / 2))` nodes.
* `SPFormula.two_rpow_sqrt_le_of_imm` and `SPCircuit.two_rpow_sqrt_le_of_imm`: for every general
  formula or simple circuit of product-depth at most `1` (`ΣΠΣ`) over any field `K` computing
  `IMM_{n,d}`, `2 ^ (k (√d / 24 - 1 / 2)) ≤ smCost d * F.nodeCount` and
  `2 ^ (k (√d / 24 - 1 / 2)) ≤ smCost d * (C.size + N + 1) ^ 3`.

**Proof method (step-word variant).** Set `t = Nat.sqrt d`, `r = k / (2 * t)`, and let
`w = sqrtStepWord k d` be the greedy `k`-unbiased word over `{k - r, -k}`. Every single block has
`|w i| ≥ k / 2`, giving relative rank at most `2 ^ (-|S| k / 4)` at product-depth `1`. For any set
`T` of at most `t` blocks with `p` positive and `q` negative letters,
`w_T = (p - q) k - p r` satisfies `|w_T| ≥ |T| r / 2` in both cases `p = q` and `p ≠ q` (since
`t r ≤ k / 2`), avoiding any Diophantine loss of a second factor of `t`. Balancing Type-1 factors
(`|T_j| > t`, exponent `t k / 4`) against Type-2 products (all `|T_j| ≤ t`, exponent `d r / 4`)
gives `min (t k / 4) (d r / 4) ≥ k √d / 24`.

## Main definitions

* `Cslib.Circuits.Arithmetic.sqrtStepWord`: the greedy `k`-unbiased word over `{k - r, -k}` with
  `r = k / (2 * Nat.sqrt d)`.

## Main results

* `Cslib.Circuits.Arithmetic.isUnbiased_sqrtStepWord`: `sqrtStepWord k d` is `k`-unbiased.
* `Cslib.Circuits.Arithmetic.SPFormula.IsSetMultilinear.relRank_polynomial_le_depthTwo`:
  relative-rank upper bound `nodeCount * 2 ^ (-(k √d / 24))` at product-depth `2`.
* `Cslib.Circuits.Arithmetic.SPFormula.IsSetMultilinear.two_rpow_sqrt_le_nodeCount_of_imm`,
  `Cslib.Circuits.Arithmetic.SPFormula.IsSemSetMultilinear.two_rpow_sqrt_le_nodeCount_of_imm`,
  `Cslib.Circuits.Arithmetic.SPCircuit.IsSemSetMultilinear.two_rpow_sqrt_le_of_imm`: sharp `√d`
  bounds for set-multilinear formulas and simple circuits of product-depth at most `2`.
* `Cslib.Circuits.Arithmetic.SPFormula.two_rpow_sqrt_le_of_imm`,
  `Cslib.Circuits.Arithmetic.SPCircuit.two_rpow_sqrt_le_of_imm`: sharp `√d` bounds for general
  product-depth-one (`ΣΠΣ`) formulas and simple circuits over every field.

## References

* [N. Limaye, S. Srinivasan, S. Tavenas, *Superpolynomial lower bounds against low-depth algebraic
  circuits*][LimayeSrinivasanTavenas2021]
* [M. A. Forbes, *Low-depth algebraic circuit lower bounds over any field*][Forbes2024]
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial

variable {K : Type*} {d : ℕ}

/-! ### The step word for product-depth two -/

section Word

/-- The greedy word of length `d` over `{k - r, -k}` with `r = k / (2 * Nat.sqrt d)`. -/
@[expose] def sqrtStepWord (k d : ℕ) : Fin d → ℤ :=
  greedyWord ((k - k / (2 * Nat.sqrt d) : ℕ) : ℤ) k d

/-- Every entry of `sqrtStepWord k d` is either `k - r` or `-k`. -/
theorem sqrtStepWord_eq_or (k : ℕ) (i : Fin d) :
    sqrtStepWord k d i = ((k - k / (2 * Nat.sqrt d) : ℕ) : ℤ) ∨ sqrtStepWord k d i = -k :=
  greedyWord_eq_or _ _ i

/-- `sqrtStepWord k d` is `k`-unbiased. -/
theorem isUnbiased_sqrtStepWord (k d : ℕ) : IsUnbiased (sqrtStepWord k d) k :=
  isUnbiased_greedyWord (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Nat.sub_le _ _))

/-- Elementary step-word imbalance: if every letter of `w` lies in `{k - r, -k}` with
`2 * t * r ≤ k` and `T.card ≤ t`, then `|∑ i ∈ T, w i| ≥ T.card * r / 2`. -/
private theorem div_two_le_abs_sum_step {k t r : ℕ} {w : Fin d → ℤ}
    (hw : ∀ i, w i = ((k - r : ℕ) : ℤ) ∨ w i = -k) (hrk : r ≤ k) (htr : 2 * t * r ≤ k)
    {T : Finset (Fin d)} (hTt : T.card ≤ t) :
    (T.card : ℝ) * (r : ℝ) / 2 ≤ |∑ i ∈ T, (w i : ℝ)| := by
  classical
  have hsum_eq : ∑ i ∈ T, (w i : ℝ) =
      ∑ i ∈ T, if w i = -k then (-(k : ℝ)) else ((k : ℝ) - (r : ℝ)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · simp [hi]
    · rw [(hw i).resolve_right hi, Int.cast_natCast, Nat.cast_sub hrk]
  have hab : (T.filter fun i => w i = -k).card + (T.filter fun i => ¬ w i = -k).card = T.card :=
    Finset.card_filter_add_card_filter_not _
  rw [hsum_eq, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  generalize (T.filter fun i => w i = -k).card = q at hab ⊢
  generalize (T.filter fun i => ¬ w i = -k).card = p at hab ⊢
  have hpt : p ≤ t := (Nat.le_add_left p q).trans (hab.trans_le hTt)
  have hrewrite : (q : ℝ) * -(k : ℝ) + (p : ℝ) * ((k : ℝ) - (r : ℝ)) =
      ((p : ℝ) - (q : ℝ)) * (k : ℝ) - (p : ℝ) * (r : ℝ) := by ring
  rw [hrewrite]
  by_cases hpq : p = q
  · subst hpq
    rw [sub_self, zero_mul, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have h2p : (T.card : ℝ) = 2 * (p : ℝ) := by cast_linarith [hab]
    rw [h2p]
    linarith
  · have hdiff_int : (1 : ℤ) ≤ |(p : ℤ) - (q : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hpq))
    have hdiff : (1 : ℝ) ≤ |(p : ℝ) - (q : ℝ)| := by exact_mod_cast hdiff_int
    have hbig : (k : ℝ) ≤ |((p : ℝ) - (q : ℝ)) * (k : ℝ)| := by
      rw [abs_mul, Nat.abs_cast]
      cast_nlinarith [hdiff]
    have hsmall : |(p : ℝ) * (r : ℝ)| ≤ (t : ℝ) * (r : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hpt) (Nat.cast_nonneg r)
    have hrev : |((p : ℝ) - (q : ℝ)) * (k : ℝ)| - |(p : ℝ) * (r : ℝ)| ≤
        |((p : ℝ) - (q : ℝ)) * (k : ℝ) - (p : ℝ) * (r : ℝ)| :=
      abs_sub_abs_le_abs_sub _ _
    have hTr : (T.card : ℝ) * (r : ℝ) / 2 ≤ (t : ℝ) * (r : ℝ) := by cast_nlinarith [hTt]
    cast_linarith [hbig, hsmall, hrev, hTr, htr]

end Word

/-! ### Relative-rank upper bound at product-depth two -/

namespace SPFormula

section Upper

variable [Field K] {n : ℕ} {blk : Fin n → Fin d}

/-- At product-depth `≤ 1`, a set-multilinear formula on `S` over a word with `|w i| ≥ k / 2` has
relative rank at most `nodeCount * 2 ^ (-(|S| * (k / 4)))`. -/
private theorem relRank_polynomial_le_depthOne {k : ℕ} {w : Fin d → ℤ}
    (hblk : ∀ i, Fintype.card {x : Fin n // blk x = i} = 2 ^ (w i).natAbs)
    (hw : ∀ i, (k : ℝ) / 2 ≤ |(w i : ℝ)|) {F : SPFormula K n} {S : Finset (Fin d)}
    (hF : F.IsSetMultilinear blk S) (hFΔ : F.productDepth ≤ 1) :
    relRank blk (wordPos w ∩ S) (wordNeg w ∩ S) F.polynomial ≤
      F.nodeCount * 2 ^ (-((S.card : ℝ) * ((k : ℝ) / 4))) := by
  have hsmall (U : Finset (Fin d)) (hU : U.card ≤ 1) (f : MvPolynomial (Fin n) K) :
      relRank blk (wordPos w ∩ U) (wordNeg w ∩ U) f ≤ 2 ^ (-((U.card : ℝ) * ((k : ℝ) / 4))) := by
    rcases U.eq_empty_or_nonempty with rfl | hne
    · simpa using relRank_le_one blk _ _ f
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hU hne.card_pos)
      refine (relRank_le_two_rpow_abs_sum w hblk {i} f).trans
        (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul]
      linarith [hw i]
  have hnode (G : SPFormula K n) : (1 : ℝ) ≤ G.nodeCount :=
    Nat.one_le_cast.2 (Formula.nodeCount_pos G)
  refine relRank_polynomial_le_nodeCount_mul _ _ 1
    (fun U => 2 ^ (-((U.card : ℝ) * ((k : ℝ) / 4)))) (fun _ => by positivity) hsmall ?_ hF hFΔ
  intro m G T hT hG hGΔ
  rw [polynomial_mul]
  refine (relRank_prod_le_two_rpow _ _ Finset.univ T _ (hT.set_pairwise _)
    (fun j _ => (hG j).isSetMultilinear_polynomial) ((k : ℝ) / 4) fun j _ => ?_).trans ?_
  · rcases (hG j).card_le_one_or_polynomial_eq_zero (Nat.lt_one_iff.mp (hGΔ j)) with h | h
    · exact hsmall _ h _
    · rw [h, relRank_zero]
      positivity
  · exact le_mul_of_one_le_left (by positivity) (hnode _)

/-- Arithmetic parameter bounds for `sqrtStepWord k d` when `1 ≤ d` and `4 * Nat.sqrt d ≤ k`. -/
private theorem sqrtStepWord_param_bounds {k : ℕ} (hd : 1 ≤ d) (hk : 4 * Nat.sqrt d ≤ k) :
    let t := Nat.sqrt d
    let r := k / (2 * t)
    let c₀ : ℝ := (k : ℝ) * √(d : ℝ) / 24
    r ≤ k ∧ 2 * t * r ≤ k ∧ (∀ i : Fin d, (k : ℝ) / 2 ≤ |(sqrtStepWord k d i : ℝ)|) ∧
      c₀ ≤ (t : ℝ) * ((k : ℝ) / 4) ∧ c₀ ≤ (d : ℝ) * ((r : ℝ) / 4) := by
  intro t r c₀
  have ht1 : 1 ≤ t := (by decide : 1 ≤ Nat.sqrt 1).trans (Nat.sqrt_le_sqrt hd)
  have ht2_le : t * t ≤ d := Nat.sqrt_le d
  have hsqrt_le : √(d : ℝ) ≤ 2 * (t : ℝ) := by
    have h4 : (d : ℝ) ≤ (2 * (t : ℝ)) ^ 2 := by
      have : d ≤ (2 * t) * (2 * t) :=
        (Nat.lt_succ_sqrt d).le.trans (Nat.mul_le_mul (by omega) (by omega))
      exact_mod_cast this.trans_eq (sq (2 * t)).symm
    exact (Real.sqrt_le_sqrt h4).trans_eq (Real.sqrt_sq (by positivity))
  have h2tr : 2 * t * r ≤ k := Nat.mul_div_le k (2 * t)
  have hr2 : 2 ≤ r := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * t)).mpr (by omega)
  have h2r_le : 2 * r ≤ k := (Nat.mul_le_mul_right r (by omega : 2 ≤ 2 * t)).trans h2tr
  have hrk : r ≤ k := by omega
  have hk_lt_3tr : k < 3 * t * r := by
    have hlt : k < 2 * t * (r + 1) := Nat.lt_mul_div_succ k (by omega : 0 < 2 * t)
    have hmul : 2 * t * (r + 1) ≤ 3 * t * r := by
      calc 2 * t * (r + 1) = t * (2 * (r + 1)) := by ring
        _ ≤ t * (3 * r) := Nat.mul_le_mul_left t (by omega)
        _ = 3 * t * r := by ring
    omega
  refine ⟨hrk, h2tr, fun i => ?_, ?_, ?_⟩
  · rcases sqrtStepWord_eq_or k i with hi | hi
    · rw [hi, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_sub hrk]
      cast_linarith [h2r_le]
    · rw [hi, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
  · dsimp only [c₀]
    cast_nlinarith [hsqrt_le]
  · have h1 : (t : ℝ) * (k : ℝ) ≤ 3 * (d : ℝ) * (r : ℝ) := by
      cast_nlinarith [hk_lt_3tr, ht2_le]
    have h2 : √(d : ℝ) * (k : ℝ) ≤ 6 * (d : ℝ) * (r : ℝ) := by
      cast_nlinarith [hsqrt_le, h1]
    dsimp only [c₀]
    linarith

/-- Product-gate induction step for `relRank_polynomial_le_depthTwo`: splits into Type-1
(some child covers `> t` blocks) and Type-2 (all children cover `≤ t` blocks). -/
private theorem relRank_depthTwo_mul_step {k m : ℕ}
    (hblk : ∀ i, Fintype.card {x : Fin n // blk x = i} = 2 ^ (sqrtStepWord k d i).natAbs)
    (hrk : k / (2 * Nat.sqrt d) ≤ k)
    (h2tr : 2 * Nat.sqrt d * (k / (2 * Nat.sqrt d)) ≤ k)
    (hw_abs : ∀ i : Fin d, (k : ℝ) / 2 ≤ |(sqrtStepWord k d i : ℝ)|)
    (hc1 : (k : ℝ) * √(d : ℝ) / 24 ≤ (Nat.sqrt d : ℝ) * ((k : ℝ) / 4))
    (hc2 : (k : ℝ) * √(d : ℝ) / 24 ≤ (d : ℝ) * (((k / (2 * Nat.sqrt d) : ℕ) : ℝ) / 4))
    (G : Fin m → SPFormula K n) (T : Fin m → Finset (Fin d))
    (hT : Pairwise fun j₁ j₂ => Disjoint (T j₁) (T j₂))
    (hG : ∀ j, (G j).IsSetMultilinear blk (T j))
    (hGΔ : ∀ j, (G j).productDepth < 2)
    (hUd : (Finset.univ.biUnion T).card = d) :
    relRank blk (wordPos (sqrtStepWord k d) ∩ Finset.univ.biUnion T)
        (wordNeg (sqrtStepWord k d) ∩ Finset.univ.biUnion T) (SPFormula.mul G).polynomial ≤
      (SPFormula.mul G).nodeCount * 2 ^ (-((k : ℝ) * √(d : ℝ) / 24)) := by
  set w := sqrtStepWord k d
  set t := Nat.sqrt d
  set r := k / (2 * t)
  rw [polynomial_mul]
  by_cases htype : ∃ j : Fin m, t < (T j).card
  · obtain ⟨j, hj⟩ := htype
    refine (relRank_prod_le_of_mem _ _ T _ (hT.set_pairwise _)
      (fun l _ => (hG l).isSetMultilinear_polynomial) (Finset.mem_univ j)).trans ?_
    refine (relRank_polynomial_le_depthOne hblk hw_abs (hG j)
      (Nat.lt_succ_iff.mp (hGΔ j))).trans ?_
    refine mul_le_mul (Nat.cast_le.2 (nodeCount_le_nodeCount_mul G j))
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity) (by positivity)
    cast_nlinarith [hj, hc1]
  · push Not at htype
    refine (relRank_prod_le_two_rpow _ _ Finset.univ T _ (hT.set_pairwise _)
      (fun l _ => (hG l).isSetMultilinear_polynomial) ((r : ℝ) / 4) fun l _ => ?_).trans ?_
    · refine (relRank_le_two_rpow_abs_sum w hblk (T l) _).trans
        (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      linarith [div_two_le_abs_sum_step (sqrtStepWord_eq_or k) hrk h2tr (htype l)]
    · refine (Real.rpow_le_rpow_of_exponent_le one_le_two ?_).trans
        (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (Formula.nodeCount_pos _)))
      rw [hUd]
      linarith

/-- **Relative-rank upper bound for product-depth-two set-multilinear formulas**
([LimayeSrinivasanTavenas2021], via `sqrtStepWord`): for `4 * Nat.sqrt d ≤ k`, every
syntactically set-multilinear formula on all `d` blocks of product-depth at most `2` has relative
rank at most `F.nodeCount * 2 ^ (-(k * √d / 24))`. -/
theorem IsSetMultilinear.relRank_polynomial_le_depthTwo {k : ℕ}
    (hk : 4 * Nat.sqrt d ≤ k)
    (hblk : ∀ i, Fintype.card {x : Fin n // blk x = i} = 2 ^ (sqrtStepWord k d i).natAbs)
    {F : SPFormula K n} (hF : F.IsSetMultilinear blk Finset.univ) (hFΔ : F.productDepth ≤ 2) :
    relRank blk (wordPos (sqrtStepWord k d)) (wordNeg (sqrtStepWord k d)) F.polynomial ≤
      F.nodeCount * 2 ^ (-((k : ℝ) * √(d : ℝ) / 24)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using (relRank_le_one blk _ _ F.polynomial).trans
      (Nat.one_le_cast.2 (Formula.nodeCount_pos F))
  obtain ⟨hrk, h2tr, hw_abs, hc1, hc2⟩ := sqrtStepWord_param_bounds hd hk
  set w := sqrtStepWord k d
  set c₀ : ℝ := (k : ℝ) * √(d : ℝ) / 24
  have hmain := relRank_polynomial_le_nodeCount_mul (blk := blk) (wordPos w) (wordNeg w) 2
    (fun U => if U.card = d then 2 ^ (-c₀) else 1)
    (fun U => by split_ifs <;> positivity)
    (fun U hU f => by
      split_ifs with hUd
      · have hd1 : d = 1 := by omega
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (hUd.trans hd1)
        refine (relRank_le_two_rpow_abs_sum w hblk {i} f).trans
          (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
        simp only [Finset.sum_singleton, c₀, hd1, Nat.cast_one, Real.sqrt_one, mul_one]
        linarith [hw_abs i, Nat.cast_nonneg (α := ℝ) k]
      · exact relRank_le_one blk _ _ f)
    (fun m G T hT hG hGΔ => by
      split_ifs with hUd
      · exact relRank_depthTwo_mul_step hblk hrk h2tr hw_abs hc1 hc2 G T hT hG hGΔ hUd
      · exact (relRank_le_one blk _ _ _).trans (by
          rw [mul_one]
          exact Nat.one_le_cast.2 (Formula.nodeCount_pos (SPFormula.mul G))))
    hF hFΔ
  simpa [Finset.inter_univ, Finset.card_univ] using hmain

end Upper

/-! ### Sharp `√d` lower bounds for `IMM_{n,d}` -/

section Lower

variable {n N : ℕ} [Field K] [NeZero n]

/-- **Sharp `√d` lower bound for syntactically set-multilinear formulas over any field**
([LimayeSrinivasanTavenas2021], explicit step-word form): for `4 * Nat.sqrt d ≤ k` and
`2 ^ k ≤ n`, every syntactically set-multilinear formula of product-depth at most `2` computing
`IMM_{n,d}` under renaming `e` has at least `2 ^ (k * (√d / 24 - 1 / 2))` nodes. -/
theorem IsSetMultilinear.two_rpow_sqrt_le_nodeCount_of_imm (e : Fin N → Fin d × Fin n × Fin n)
    {k : ℕ} (hk : 4 * Nat.sqrt d ≤ k) (hn : 2 ^ k ≤ n) {F : SPFormula K N}
    (hF : F.IsSetMultilinear (fun v => (e v).1) Finset.univ) (hFΔ : F.productDepth ≤ 2)
    (hFP : rename e F.polynomial = imm K n d) :
    (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 24 - 1 / 2)) ≤ F.nodeCount := by
  have h := hF.two_rpow_sub_le_nodeCount_of_imm (isUnbiased_sqrtStepWord k d) hn e hFP
    fun hblk hG hGΔ => hG.relRank_polynomial_le_depthTwo hk hblk (hGΔ.trans_le hFΔ)
  convert h using 2
  ring

/-- **Sharp `√d` lower bound for semantically set-multilinear formulas over any field**
([LimayeSrinivasanTavenas2021]): removes the syntactic hypothesis via
`IsSemSetMultilinear.exists_isSetMultilinear`. -/
theorem IsSemSetMultilinear.two_rpow_sqrt_le_nodeCount_of_imm (e : Fin N → Fin d × Fin n × Fin n)
    {k : ℕ} (hk : 4 * Nat.sqrt d ≤ k) (hn : 2 ^ k ≤ n) {F : SPFormula K N}
    (hF : F.IsSemSetMultilinear (fun v => (e v).1)) (hFΔ : F.productDepth ≤ 2)
    (hFP : rename e F.polynomial = imm K n d) :
    (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 24 - 1 / 2)) ≤ F.nodeCount := by
  obtain ⟨G, hGsm, hGp, hGn, hGd⟩ :=
    hF.exists_isSetMultilinear (hF.isSetMultilinear_univ_of_rename_eq_imm hFP)
  exact (hGsm.two_rpow_sqrt_le_nodeCount_of_imm e hk hn (hGd.trans hFΔ) (hGp.symm ▸ hFP)).trans
    (Nat.cast_le.2 hGn)

/-- **Sharp `√d` lower bound for general product-depth-one (`ΣΠΣ`) formulas over any field**
([LimayeSrinivasanTavenas2021], via Forbes's characteristic-free set-multilinearization `smPart`,
[Forbes2024]): for `4 * Nat.sqrt d ≤ k` and `2 ^ k ≤ n`, every formula `F` over `K` of
product-depth at most `1` computing `IMM_{n,d}` under renaming `e` satisfies
`2 ^ (k * (√d / 24 - 1 / 2)) ≤ smCost d * F.nodeCount`. -/
theorem two_rpow_sqrt_le_of_imm (e : Fin N → Fin d × Fin n × Fin n) {k : ℕ}
    (hk : 4 * Nat.sqrt d ≤ k) (hn : 2 ^ k ≤ n) {F : SPFormula K N}
    (hFΔ : F.productDepth ≤ 1) (hFP : rename e F.polynomial = imm K n d) :
    (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 24 - 1 / 2)) ≤ smCost d * F.nodeCount := by
  classical
  set blk : Fin N → Fin d := fun v => (e v).1
  set G := smPart blk Finset.univ F
  have hGΔ : G.productDepth ≤ 2 :=
    (productDepth_smPart_le _ F).trans (by omega)
  have hGP : rename e G.polynomial = imm K n d := by
    rw [polynomial_smPart, rename_smProj (blk' := Prod.fst) e (fun _ => rfl), hFP, smProj_imm]
  have h := (isSetMultilinear_smPart (blk := blk) Finset.univ F).two_rpow_sqrt_le_nodeCount_of_imm
    e hk hn hGΔ hGP
  refine h.trans ?_
  have hpow : smCost d ^ F.productDepth ≤ smCost d := by
    simpa only [pow_one] using Nat.pow_le_pow_right (one_le_smCost d) hFΔ
  exact_mod_cast (nodeCount_smPart_le _ F).trans (Nat.mul_le_mul_right _ hpow)

end Lower

end SPFormula

namespace SPCircuit

variable {n d N : ℕ} [Field K] [NeZero n]

/-- **Sharp `√d` lower bound for semantically set-multilinear simple circuits of product-depth at
most `2` over any field** ([LimayeSrinivasanTavenas2021]):
`2 ^ (k * (√d / 24 - 1 / 2)) ≤ (C.size + N + 1) ^ 5`. -/
theorem IsSemSetMultilinear.two_rpow_sqrt_le_of_imm (e : Fin N → Fin d × Fin n × Fin n) {k : ℕ}
    (hk : 4 * Nat.sqrt d ≤ k) (hn : 2 ^ k ≤ n) {C : SPCircuit K N} (hC : C.IsSimple)
    (hCsm : C.IsSemSetMultilinear (fun v => (e v).1)) (hCΔ : C.productDepth ≤ 2)
    (hCP : rename e C.polynomial = imm K n d) :
    (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 24 - 1 / 2)) ≤ (C.size + N + 1 : ℕ) ^ 5 := by
  refine (hCsm.toSPFormula.two_rpow_sqrt_le_nodeCount_of_imm e hk hn
    ((productDepth_toSPFormula_le C).trans hCΔ) (by rw [polynomial_toSPFormula, hCP])).trans ?_
  exact_mod_cast (nodeCount_toSPFormula_le hC).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))

/-- **Sharp `√d` lower bound for general product-depth-one (`ΣΠΣ`) simple circuits over any field**
([LimayeSrinivasanTavenas2021], via Forbes's characteristic-free set-multilinearization,
[Forbes2024]): `2 ^ (k * (√d / 24 - 1 / 2)) ≤ smCost d * (C.size + N + 1) ^ 3`. -/
theorem two_rpow_sqrt_le_of_imm (e : Fin N → Fin d × Fin n × Fin n) {k : ℕ}
    (hk : 4 * Nat.sqrt d ≤ k) (hn : 2 ^ k ≤ n) {C : SPCircuit K N} (hC : C.IsSimple)
    (hCΔ : C.productDepth ≤ 1) (hCP : rename e C.polynomial = imm K n d) :
    (2 : ℝ) ^ ((k : ℝ) * (√(d : ℝ) / 24 - 1 / 2)) ≤
      SPFormula.smCost d * (C.size + N + 1 : ℕ) ^ 3 := by
  refine (SPFormula.two_rpow_sqrt_le_of_imm e hk hn
    ((productDepth_toSPFormula_le C).trans hCΔ) (by rw [polynomial_toSPFormula, hCP])).trans ?_
  exact_mod_cast Nat.mul_le_mul_left (SPFormula.smCost d)
    ((nodeCount_toSPFormula_le hC).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))

end SPCircuit

end Cslib.Circuits.Arithmetic
