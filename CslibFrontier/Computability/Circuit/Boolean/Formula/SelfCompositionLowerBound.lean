/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.Circuit.Formula.Composition
public import CslibFrontier.Foundations.Data.BitString.Block
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Computability.Circuit.Boolean.Formula.Counting
import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage
import CslibFrontier.Computability.Circuit.Boolean.Spira
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Super-Linear De Morgan Lower Bounds and Cut-Sharing Bounds for Random Self-Composition

Motivated by Question 7.4 of [ChukhinKulikovMihajlinSmal2026], this module proves unconditional
super-`n` De Morgan formula lower bounds and conditional `17 * n / 16` cut-sharing bounds for
Boolean self-composition `f ⋄ g` (`BooleanFunction.blockCompose g g`).

* **Section 1** proves the original worst-case multiplicative leaf bound
  `n * formulaSize f ≤ formulaSize (f ⋄ g)` whenever `g` depends on all `n` coordinates
  (`Cslib.Circuits.Boolean.mul_formulaSize_le_formulaSize_blockCompose`).
* **Section 2** extracts a sensitive free edge per surviving block under arbitrary restrictions
  (`Cslib.Circuits.Boolean.formulaSize_le_formulaSize_blockCompose_comp_fill`) and bounds the
  average collapse probability `E_g[Pr_{R_p}[g|_{ρ₁} constant]]` over uniform `g`.
* **Section 3** combines all-row survival with Håstad quadratic formula shrinkage
  ([Hastad1998], via `Hastad.expected_formulaSize_restrict_le`) and direct formula counting
  (`card_formulaSize_le`) to prove that for any `ε > 0` and all sufficiently large `n`, at least a
  `1 - ε` fraction of `n`-bit Boolean functions `g` satisfy
  `formulaSize (g ⋄ g) ≥ n ^ 2 * 2 ^ n / (log₂ n) ^ 5` and
  `formulaDepth (g ⋄ g) ≥ n + 2 * log₂ n - 5 * log₂ (log₂ n)`.
* **Section 4** extends the outer-restriction argument to arbitrary cut decompositions
  `Φ_top.bind ψ` of depth `p_cut ≤ n - 10 * ⌈log₂ n⌉` into `S` distinct cut subformulas,
  showing `∑ r, (ψ r).leafSize ≥ n ^ 2 * 2 ^ n / (log₂ n) ^ 5` with density `1 - ε`, which forces
  depth `> 17 * n / 16` whenever `S ≤ 2 ^ (p_cut - n / 16)`.

**Scope note.** These results are original except where citing [Hastad1998] for `p^2` shrinkage.
The unrestricted linear-gap conjecture (`formulaDepth (g ⋄ g) ≥ (17 / 16) * n` without sharing or
prefix hypotheses) remains open and is not claimed here.

## Main definitions

* `Cslib.Circuits.Boolean.blockRestrict`: restricts a block-matrix partial assignment `ρ` on
  `Fin (m * n)` to block `i : Fin m`.

## Main results

* `Cslib.Circuits.Boolean.mul_formulaSize_le_formulaSize_blockCompose`: exact multiplicative
  composition lower bound `n * formulaSize f ≤ formulaSize (f ⋄ g)` when `g` depends on every
  coordinate.
* `Cslib.Circuits.Boolean.formulaSize_le_formulaSize_blockCompose_comp_fill`: outer projection
  under any restriction leaving all `m` inner blocks non-constant.
* `Cslib.Circuits.Boolean.selfComposition_formulaSize_lower_bound_density`,
  `Cslib.Circuits.Boolean.selfComposition_formulaDepth_lower_bound_density`: unconditional
  `1 - ε` density lower bounds on `formulaSize (g ⋄ g)` and `formulaDepth (g ⋄ g)`.
* `Cslib.Circuits.Boolean.selfComposition_cutSharing_leafSize_lower_bound_density`,
  `Cslib.Circuits.Boolean.selfComposition_cutSharing_depth_gt_seventeen_sixteenths`: cut-subformula
  leaf-sum lower bound and `> 17 * n / 16` depth consequence under `S ≤ 2 ^ (p_cut - n / 16)`.

## References

* [N. Chukhin, A. S. Kulikov, I. Mihajlin and A. V. Smal, *Solving One of Many Instances is
  Almost as Hard as Solving One*][ChukhinKulikovMihajlinSmal2026]
* [J. Håstad, *The shrinkage exponent of De Morgan formulas is 2*, SIAM J. Comput. 27(1),
  48–64 (1998)][Hastad1998]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Circuits Cslib.Circuits.Formula Cslib.Circuits.Formula.Hastad Cslib.BitString
open Finset Filter Function

/-! ### Section 1: Worst-case multiplicative leaf-size bound -/

private theorem eval_flip_edge {n : ℕ} (g : BooleanFunction n) (x₀ : BitString n) (j : Fin n)
    (hdiff : g (update x₀ j false) ≠ g (update x₀ j true)) (b : Bool) :
    g (update x₀ j (b ^^ g (update x₀ j false))) = b := by
  cases h0 : g (update x₀ j false) <;> cases h1 : g (update x₀ j true) <;> cases b <;>
    simp_all

private theorem leafSize_bind_le_leafSizeIn {σ : Signature} {m k : ℕ} (S : Finset (Fin m))
    (F : Formula σ m) (s : Fin m → Formula σ k)
    (h_in : ∀ i ∈ S, (s i).leafSize ≤ 1) (h_out : ∀ i ∉ S, (s i).leafSize = 0) :
    (F.bind s).leafSize ≤ F.leafSizeIn S := by
  induction F with
  | input i =>
    by_cases hi : i ∈ S
    · simpa [Formula.leafSizeIn_input, hi] using h_in i hi
    · simpa [Formula.leafSizeIn_input, hi] using (h_out i hi).le
  | gate op args ih =>
    simp only [Formula.gate_bind, Formula.leafSize_gate, Formula.leafSizeIn_gate]
    exact Finset.sum_le_sum fun j _ => ih j

/-- Exact multiplicative leaf-size lower bound `n * L(f) ≤ L(f ⋄ g)` whenever `g` depends on every
coordinate `j : Fin n`. -/
theorem mul_formulaSize_le_formulaSize_blockCompose {m n : ℕ}
    (f : BooleanFunction m) (g : BooleanFunction n)
    (hess : ∀ j : Fin n, ∃ x : BitString n, g (update x j false) ≠ g (update x j true)) :
    n * formulaSize f ≤ formulaSize (BooleanFunction.blockCompose f g) := by
  classical
  choose x hx using hess
  obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq (BooleanFunction.blockCompose f g)
  let colBits : Fin n → Finset (Fin (m * n)) := fun j =>
    Finset.univ.filter fun u => (finProdFinEquiv.symm u).2 = j
  have hcol_disj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint colBits :=
    fun j₁ _ j₂ _ hj => Finset.disjoint_left.mpr fun u hu₁ hu₂ =>
      hj (((Finset.mem_filter.mp hu₁).2).symm.trans (Finset.mem_filter.mp hu₂).2)
  have hcol_le (j : Fin n) : formulaSize f ≤ F.leafSizeIn (colBits j) := by
    let r := g (update (x j) j false)
    let σ : Fin (m * n) → Formula signature m := fun u =>
      let p := finProdFinEquiv.symm u
      if p.2 = j then (if r then (Formula.input p.1).not else Formula.input p.1)
      else Formula.const (x j p.2)
    have hcomp : (F.bind σ).Computes interpretation f := by
      intro z
      rw [Formula.eval_bind, hF, BooleanFunction.blockCompose_apply]
      congr 1 with i : 1
      have hblk : BitString.block (fun u => (σ u).eval interpretation z) i =
          update (x j) j (z i ^^ r) := by
        funext b
        simp only [BitString.block_apply, σ, Equiv.symm_apply_apply]
        by_cases hb : b = j
        · subst hb
          cases r <;> simp [update]
        · simp [hb, update]
      rw [hblk, eval_flip_edge g (x j) j (hx j) (z i)]
    refine (formulaSize_le hcomp).trans (leafSize_bind_le_leafSizeIn (colBits j) F σ ?_ ?_)
    · intro u _
      dsimp only [σ]
      split_ifs <;> simp [Formula.not, Formula.const, Formula.leafSize_gate]
    · intro u hu
      have hne : (finProdFinEquiv.symm u).2 ≠ j := by
        simpa [colBits, Finset.mem_filter] using hu
      have hdef : σ u = Formula.const (x j (finProdFinEquiv.symm u).2) := by
        change (if (finProdFinEquiv.symm u).2 = j then
          if r = true then (Formula.input (finProdFinEquiv.symm u).1).not
          else Formula.input (finProdFinEquiv.symm u).1
          else Formula.const (x j (finProdFinEquiv.symm u).2)) = _
        simp only [hne, ↓reduceIte]
      rw [hdef, Formula.const, Formula.leafSize_gate]
      simp
  calc
    n * formulaSize f = ∑ _j : Fin n, formulaSize f := by simp
    _ ≤ ∑ j : Fin n, F.leafSizeIn (colBits j) := Finset.sum_le_sum fun j _ => hcol_le j
    _ ≤ F.leafSize := F.sum_leafSizeIn_le_leafSize hcol_disj
    _ = formulaSize (BooleanFunction.blockCompose f g) := hFL

/-! ### Section 2: Block restrictions, sensitive edges, and row-survival expectation -/

/-- Restrict a matrix partial assignment on `Fin (m * n)` to block `i : Fin m`. -/
@[expose] def blockRestrict {m n : ℕ} (ρ : PartialAssignment (Fin (m * n))) (i : Fin m) :
    PartialAssignment (Fin n) :=
  BitString.block ρ i

private theorem block_fill_eq_fill_blockRestrict {m n : ℕ}
    (ρ : PartialAssignment (Fin (m * n))) (w : BitString (m * n)) (i : Fin m) :
    BitString.block (ρ.fill w) i = (blockRestrict ρ i).fill (BitString.block w i) := by
  funext j
  simp only [BitString.block_apply, blockRestrict, PartialAssignment.fill]

private theorem exists_sensitive_free_of_ne {n : ℕ} (g : BooleanFunction n)
    (ρ₁ : PartialAssignment (Fin n)) {u v : BitString n}
    (huv : g (ρ₁.fill u) ≠ g (ρ₁.fill v)) :
    ∃ (j : Fin n) (y₀ : BitString n),
      ρ₁ j = none ∧ g (ρ₁.fill (update y₀ j false)) ≠ g (ρ₁.fill (update y₀ j true)) := by
  let w : ℕ → BitString n := fun k t => if t.val < k then v t else u t
  have hw0 : w 0 = u := funext fun t => by simp [w]
  have hwn : w n = v := funext fun t => by simp [w, t.isLt]
  have hne : g (ρ₁.fill (w 0)) ≠ g (ρ₁.fill (w n)) := by simpa [hw0, hwn] using huv
  have hex : ∃ k < n, g (ρ₁.fill (w k)) ≠ g (ρ₁.fill (w (k + 1))) := by
    by_contra hcon
    push Not at hcon
    have heq : ∀ k ≤ n, g (ρ₁.fill (w k)) = g (ρ₁.fill (w 0)) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih => rw [← hcon k hk, ih (Nat.le_of_succ_le hk)]
    exact hne (heq n le_rfl).symm
  rcases hex with ⟨k, hk, hstep⟩
  let j : Fin n := ⟨k, hk⟩
  have hw_succ : w (k + 1) = update (w k) j (v j) := by
    funext t
    by_cases ht : t = j
    · subst ht; simp [w, j]
    · have hval : t.val ≠ k := fun h => ht (Fin.ext h)
      have hiff : t.val < k + 1 ↔ t.val < k := by omega
      simp [w, update, ht, hiff]
  rw [hw_succ] at hstep
  have hfree : ρ₁ j = none := by
    by_contra hsome
    cases hρj : ρ₁ j with
    | none => exact hsome hρj
    | some b =>
      have hfill : ρ₁.fill (w k) = ρ₁.fill (update (w k) j (v j)) := by
        funext t
        by_cases ht : t = j
        · subst ht; simp [PartialAssignment.fill, hρj]
        · simp [PartialAssignment.fill, ht, update]
      exact hstep (congrArg g hfill)
  refine ⟨j, w k, hfree, fun hft => ?_⟩
  cases hvj : v j <;> cases hwkj : w k j
  · exact hstep (congrArg g (congrArg ρ₁.fill (by simp [hwkj, hvj])))
  · have hup : update (w k) j false = update (w k) j (v j) := by simp [hvj]
    have hup2 : update (w k) j true = w k := by simp [hwkj]
    rw [hup, hup2] at hft
    exact hstep hft.symm
  · have hup : update (w k) j false = w k := by simp [hwkj]
    have hup2 : update (w k) j true = update (w k) j (v j) := by simp [hvj]
    rw [hup, hup2] at hft
    exact hstep hft
  · exact hstep (congrArg g (congrArg ρ₁.fill (by simp [hwkj, hvj])))

private theorem exists_blockCompose_edge_subst {m n : ℕ}
    (g : BooleanFunction n) (ρ : PartialAssignment (Fin (m * n)))
    (hsurv : ∀ i : Fin m, ∃ u v : BitString n,
      g ((blockRestrict ρ i).fill u) ≠ g ((blockRestrict ρ i).fill v)) :
    ∃ σ : Fin (m * n) → Formula signature m,
      (∀ u, (σ u).leafSize ≤ 1) ∧
      ∀ (f : BooleanFunction m) (z : BitString m),
        BooleanFunction.blockCompose f g (ρ.fill fun u => (σ u).eval interpretation z) = f z := by
  classical
  have hrow (i : Fin m) :
      ∃ (j : Fin n) (y₀ : BitString n),
        blockRestrict ρ i j = none ∧
        g ((blockRestrict ρ i).fill (update y₀ j false)) ≠
          g ((blockRestrict ρ i).fill (update y₀ j true)) :=
    let ⟨_u, _v, huv⟩ := hsurv i
    exists_sensitive_free_of_ne g (blockRestrict ρ i) huv
  choose j_fn y_fn _hj_free hy_diff using hrow
  let r : Fin m → Bool := fun i => g ((blockRestrict ρ i).fill (update (y_fn i) (j_fn i) false))
  let σ : Fin (m * n) → Formula signature m := fun u =>
    let p := finProdFinEquiv.symm u
    if p.2 = j_fn p.1 then (if r p.1 then (Formula.input p.1).not else Formula.input p.1)
    else Formula.const (y_fn p.1 p.2)
  refine ⟨σ, ?_, ?_⟩
  · intro u
    dsimp only [σ]
    split_ifs <;> simp [Formula.not, Formula.const]
  · intro f z
    rw [BooleanFunction.blockCompose_apply]
    congr 1 with i : 1
    rw [block_fill_eq_fill_blockRestrict]
    have hblk : BitString.block (fun u => (σ u).eval interpretation z) i =
        update (y_fn i) (j_fn i) (z i ^^ r i) := by
      funext b
      simp only [BitString.block_apply, σ, Equiv.symm_apply_apply]
      by_cases hb : b = j_fn i
      · subst hb
        cases r i <;> simp [update]
      · simp [hb, update]
    rw [hblk]
    exact eval_flip_edge (fun x => g ((blockRestrict ρ i).fill x)) (y_fn i) (j_fn i)
      (hy_diff i) (z i)

/-- Under any restriction `ρ` leaving all `m` inner blocks non-constant,
`L(f) ≤ L((f ⋄ g) ∘ ρ.fill)`. -/
theorem formulaSize_le_formulaSize_blockCompose_comp_fill {m n : ℕ}
    (f : BooleanFunction m) (g : BooleanFunction n) (ρ : PartialAssignment (Fin (m * n)))
    (hsurv : ∀ i : Fin m, ∃ u v : BitString n,
      g ((blockRestrict ρ i).fill u) ≠ g ((blockRestrict ρ i).fill v)) :
    formulaSize f ≤ formulaSize (BooleanFunction.blockCompose f g ∘ ρ.fill) := by
  obtain ⟨σ, hσ_leaf, hσ_eval⟩ := exists_blockCompose_edge_subst g ρ hsurv
  obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq (BooleanFunction.blockCompose f g ∘ ρ.fill)
  have hcomp : (F.bind σ).Computes interpretation f := fun z => by
    rw [Formula.eval_bind, hF, comp_apply, hσ_eval f z]
  exact (formulaSize_le hcomp).trans ((F.leafSize_bind_le hσ_leaf).trans hFL.le)

private def rowConst {n : ℕ} (g : BooleanFunction n) : Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun ρ₁ => ∀ u v : BitString n, g (ρ₁.fill u) = g (ρ₁.fill v)

private theorem rpProb_blockRestrict_mem {m n : ℕ} (p : ℝ) (i : Fin m)
    (E : Finset (PartialAssignment (Fin n))) :
    rpProb p (Finset.univ.filter fun ρ : PartialAssignment (Fin (m * n)) =>
      blockRestrict ρ i ∈ E) = rpProb p E := by
  classical
  let φ : PartialAssignment (Fin (m * n)) ≃ (Fin m → PartialAssignment (Fin n)) :=
    BitString.blocksEquiv
  have hwt : ∀ z : Fin m → PartialAssignment (Fin n),
      rpWeight p (φ.symm z) = ∏ j : Fin m, rpWeight p (z j) := by
    intro z
    unfold rpWeight
    rw [← Fintype.prod_equiv (finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n))
      (fun q => rpCoordWeight p (z q.1 q.2)) _
      (fun q => by
        change rpCoordWeight p (z q.1 q.2) =
          rpCoordWeight p (BitString.block (φ.symm z) q.1 q.2)
        rw [BitString.block_blocksEquiv_symm]),
      Fintype.prod_prod_type]
  have hsum :
      ∑ ρ ∈ Finset.univ.filter (fun ρ : PartialAssignment (Fin (m * n)) => blockRestrict ρ i ∈ E),
          rpWeight p ρ =
        ∑ z : Fin m → PartialAssignment (Fin n),
          (if z i ∈ E then (1 : ℝ) else 0) * ∏ j : Fin m, rpWeight p (z j) := by
    rw [Finset.sum_filter]
    refine (Equiv.sum_comp φ.symm _).symm.trans ?_
    refine Finset.sum_congr rfl fun z _ => ?_
    have hz : blockRestrict (φ.symm z) i = z i := by
      funext b
      change BitString.block (φ.symm z) i b = z i b
      rw [BitString.block_blocksEquiv_symm]
    rw [hwt z, hz]
    split_ifs <;> simp
  unfold rpProb
  rw [hsum]
  let factor : Fin m → PartialAssignment (Fin n) → ℝ := fun j w =>
    if j = i then (if w ∈ E then rpWeight p w else 0) else rpWeight p w
  have hprod : ∀ z : Fin m → PartialAssignment (Fin n),
      (if z i ∈ E then (1 : ℝ) else 0) * ∏ j : Fin m, rpWeight p (z j) =
        ∏ j : Fin m, factor j (z j) := by
    intro z
    by_cases hzi : z i ∈ E
    · simp only [hzi, ↓reduceIte, one_mul]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i <;> simp [factor, hj, hzi]
    · simp only [hzi, ↓reduceIte, zero_mul]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [factor, hzi])).symm
  simp_rw [hprod, ← Fintype.prod_sum factor]
  have hfactor : ∀ j : Fin m, ∑ w : PartialAssignment (Fin n), factor j w =
      if j = i then rpProb p E else 1 := fun j => by
    by_cases hj : j = i
    · subst hj
      simp only [factor, ↓reduceIte, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      rfl
    · simp only [factor, hj, ↓reduceIte]
      exact sum_rpWeight p
  simp only [hfactor, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

private theorem rpProb_exists_rowConst_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : BooleanFunction n) :
    rpProb p (Finset.univ.filter fun ρ : PartialAssignment (Fin (n * n)) =>
        ∃ i : Fin n, blockRestrict ρ i ∈ rowConst g) ≤
      (n : ℝ) * rpProb p (rowConst g) := by
  let ev : Fin n → Finset (PartialAssignment (Fin (n * n))) := fun i =>
    Finset.univ.filter fun ρ => blockRestrict ρ i ∈ rowConst g
  have hsub :
      (Finset.univ.filter fun ρ : PartialAssignment (Fin (n * n)) =>
          ∃ i : Fin n, blockRestrict ρ i ∈ rowConst g) ⊆ Finset.univ.biUnion ev := by
    intro ρ hρ
    rcases (Finset.mem_filter.mp hρ).2 with ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  calc
    rpProb p _ ≤ rpProb p (Finset.univ.biUnion ev) := rpProb_mono hp0 hp1 hsub
    _ ≤ ∑ i : Fin n, rpProb p (ev i) := rpProb_biUnion_le hp0 hp1 Finset.univ ev
    _ = ∑ _i : Fin n, rpProb p (rowConst g) :=
        Finset.sum_congr rfl fun i _ => rpProb_blockRestrict_mem p i (rowConst g)
    _ = (n : ℝ) * rpProb p (rowConst g) := by simp

private theorem rpExpect_half_pow_free {n : ℕ} (p : ℝ) :
    rpExpect (n := n) p (fun ρ₁ => (1 / 2 : ℝ) ^ ρ₁.free.card) = (1 - p / 2) ^ n := by
  have hprod : ∀ ρ₁ : PartialAssignment (Fin n),
      rpWeight p ρ₁ * (1 / 2 : ℝ) ^ ρ₁.free.card =
        ∏ j : Fin n, rpCoordWeight p (ρ₁ j) * (if ρ₁ j = none then (1 / 2 : ℝ) else 1) := by
    intro ρ₁
    have hfree : (1 / 2 : ℝ) ^ ρ₁.free.card =
        ∏ j : Fin n, if ρ₁ j = none then (1 / 2 : ℝ) else 1 := by
      have hc : ρ₁.free = Finset.univ.filter fun j : Fin n => ρ₁ j = none := by
        ext j; simp [PartialAssignment.mem_free]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hc]
    rw [hfree, rpWeight, ← Finset.prod_mul_distrib]
  unfold rpExpect
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun j o => rpCoordWeight p o * (if o = none then (1 / 2 : ℝ) else 1))]
  have hterm : ∀ j : Fin n,
      ∑ o : Option Bool, rpCoordWeight p o * (if o = none then (1 / 2 : ℝ) else 1) =
        1 - p / 2 := fun j => by
    rw [Fintype.sum_option, Fintype.sum_bool]
    simp only [rpCoordWeight, ↓reduceIte, Option.some_ne_none, mul_one]
    ring
  rw [Fintype.prod_congr _ _ fun j => hterm j, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private theorem card_filter_rowConst_le {n : ℕ} (ρ₁ : PartialAssignment (Fin n)) :
    (Finset.univ.filter fun g : BooleanFunction n => ρ₁ ∈ rowConst g).card ≤
      2 * 2 ^ (2 ^ n - 2 ^ ρ₁.free.card) := by
  classical
  let agreeSet : Finset (BitString n) := Finset.univ.filter fun x => ρ₁.Agrees x
  let equiv : {x : BitString n // ρ₁.Agrees x} ≃ (ρ₁.free → Bool) :=
    { toFun := fun x j => x.val j.val
      invFun := fun y =>
        ⟨fun i => if hi : ρ₁ i = none then y ⟨i, PartialAssignment.mem_free.mpr hi⟩
          else ρ₁.fill (fun _ => false) i, fun i b hρ => by
            simp [PartialAssignment.fill, hρ]⟩
      left_inv := fun ⟨x, hx⟩ => Subtype.ext <| funext fun i => by
        by_cases hi : ρ₁ i = none
        · simp [hi]
        · cases hρ : ρ₁ i with
          | none => exact absurd hρ hi
          | some b =>
            have hx_eq : x i = b := hx i b hρ
            simp [PartialAssignment.fill, hρ, hx_eq]
      right_inv := fun y => funext fun ⟨i, hi⟩ => by
        simp [PartialAssignment.mem_free.mp hi] }
  have hagree_card : agreeSet.card = 2 ^ ρ₁.free.card := by
    have h1 : agreeSet.card = Fintype.card {x : BitString n // ρ₁.Agrees x} := by
      simp [agreeSet, Fintype.card_subtype]
    rw [h1, Fintype.card_congr equiv, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hsub :
      (Finset.univ.filter fun g : BooleanFunction n => ρ₁ ∈ rowConst g) ⊆
        (Finset.univ : Finset (Bool × (↥agreeSetᶜ → Bool))).image
          fun pair : Bool × (↥agreeSetᶜ → Bool) => fun x =>
            if hx : x ∈ agreeSet then pair.1 else pair.2 ⟨x, Finset.mem_compl.mpr hx⟩ := by
    intro g hg
    have hconst : ∀ u v : BitString n, g (ρ₁.fill u) = g (ρ₁.fill v) := by
      simpa [rowConst, Finset.mem_filter] using hg
    refine Finset.mem_image.mpr ⟨(g (ρ₁.fill (fun _ => false)),
      fun x => g x.val), Finset.mem_univ _, funext fun x => ?_⟩
    by_cases hx : x ∈ agreeSet
    · have hfill : ρ₁.fill x = x := (ρ₁.agrees_iff_fill_eq).mp (Finset.mem_filter.mp hx).2
      simp only [hx, ↓reduceDIte]
      rw [← hfill, hconst x (fun _ => false)]
    · simp only [hx, ↓reduceDIte]
  refine (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans_eq ?_)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_coe, Finset.card_compl, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, hagree_card]

private theorem sum_rpProb_rowConst_le {n k₀ : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ g : BooleanFunction n, rpProb p (rowConst g)) / (2 : ℝ) ^ (2 ^ n) ≤
      (2 : ℝ) ^ (k₀ + 1) * (1 - p / 2) ^ n + 2 / (2 : ℝ) ^ (2 ^ k₀) := by
  have hswap :
      ∑ g : BooleanFunction n, rpProb p (rowConst g) =
        ∑ ρ₁ : PartialAssignment (Fin n), rpWeight p ρ₁ *
          ((Finset.univ.filter fun g : BooleanFunction n => ρ₁ ∈ rowConst g).card : ℝ) := by
    unfold rpProb
    have hrow : ∀ g : BooleanFunction n,
        ∑ ρ ∈ rowConst g, rpWeight p ρ =
          ∑ ρ : PartialAssignment (Fin n), if ρ ∈ rowConst g then rpWeight p ρ else 0 :=
      fun g => by rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [hrow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ₁ _ => ?_
    have hsum_ite : (∑ g : BooleanFunction n, if ρ₁ ∈ rowConst g then rpWeight p ρ₁ else 0) =
        rpWeight p ρ₁ * ∑ g : BooleanFunction n, if ρ₁ ∈ rowConst g then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs <;> ring
    rw [hsum_ite, Finset.sum_boole]
  have hpt (ρ₁ : PartialAssignment (Fin n)) :
      ((Finset.univ.filter fun g : BooleanFunction n => ρ₁ ∈ rowConst g).card : ℝ) /
          (2 : ℝ) ^ (2 ^ n) ≤
        (2 : ℝ) ^ (k₀ + 1) * (1 / 2 : ℝ) ^ ρ₁.free.card + 2 / (2 : ℝ) ^ (2 ^ k₀) := by
    have hcard : ((Finset.univ.filter fun g : BooleanFunction n => ρ₁ ∈ rowConst g).card : ℝ) ≤
        2 * (2 : ℝ) ^ (2 ^ n) / (2 : ℝ) ^ (2 ^ ρ₁.free.card) := by
      have hcNat := card_filter_rowConst_le ρ₁
      have hle_tot : 2 ^ ρ₁.free.card ≤ 2 ^ n :=
        Nat.pow_le_pow_right (by decide) (by simpa using Finset.card_le_univ ρ₁.free)
      have hpow : (2 : ℝ) ^ (2 ^ n - 2 ^ ρ₁.free.card) * (2 : ℝ) ^ (2 ^ ρ₁.free.card) =
          (2 : ℝ) ^ (2 ^ n) := by
        rw [← pow_add, Nat.sub_add_cancel hle_tot]
      rw [le_div_iff₀ (by positivity)]
      calc
        ((Finset.univ.filter fun g : BooleanFunction n => ρ₁ ∈ rowConst g).card : ℝ) *
            (2 : ℝ) ^ (2 ^ ρ₁.free.card)
            ≤ (2 * (2 : ℝ) ^ (2 ^ n - 2 ^ ρ₁.free.card)) * (2 : ℝ) ^ (2 ^ ρ₁.free.card) := by
              gcongr; exact_mod_cast hcNat
        _ = 2 * (2 : ℝ) ^ (2 ^ n) := by rw [mul_assoc, hpow]
    have hdiv : ((Finset.univ.filter fun g : BooleanFunction n => ρ₁ ∈ rowConst g).card : ℝ) /
        (2 : ℝ) ^ (2 ^ n) ≤ 2 / (2 : ℝ) ^ (2 ^ ρ₁.free.card) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 ^ ρ₁.free.card))).mp hcard
    refine hdiv.trans ?_
    by_cases hk : ρ₁.free.card ≤ k₀
    · have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k₀ + 1) * (1 / 2 : ℝ) ^ ρ₁.free.card := by
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        norm_cast
        have hp : 2 ^ (ρ₁.free.card + 1) ≤ 2 ^ (k₀ + 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        simpa [pow_succ, Nat.mul_comm] using hp
      have hle2 : 2 / (2 : ℝ) ^ (2 ^ ρ₁.free.card) ≤ 2 :=
        div_le_self (by norm_num) (by exact_mod_cast Nat.one_le_two_pow)
      linarith [hle2, h2, show (0 : ℝ) ≤ 2 / (2 : ℝ) ^ (2 ^ k₀) by positivity]
    · have hk' : k₀ ≤ ρ₁.free.card := Nat.le_of_not_ge hk
      have hmono : (2 : ℝ) ^ (2 ^ k₀) ≤ (2 : ℝ) ^ (2 ^ ρ₁.free.card) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hk')
      have h2 : 2 / (2 : ℝ) ^ (2 ^ ρ₁.free.card) ≤ 2 / (2 : ℝ) ^ (2 ^ k₀) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hmono
      linarith [h2, show (0 : ℝ) ≤ (2 : ℝ) ^ (k₀ + 1) * (1 / 2 : ℝ) ^ ρ₁.free.card by positivity]
  calc
    (∑ g : BooleanFunction n, rpProb p (rowConst g)) / (2 : ℝ) ^ (2 ^ n)
        = rpExpect p (fun ρ₁ =>
            ((Finset.univ.filter fun g : BooleanFunction n => ρ₁ ∈ rowConst g).card : ℝ) /
              (2 : ℝ) ^ (2 ^ n)) := by
          rw [hswap, div_eq_inv_mul, Finset.mul_sum, rpExpect]
          refine Finset.sum_congr rfl fun ρ₁ _ => by ring
    _ ≤ rpExpect p (fun ρ₁ => (2 : ℝ) ^ (k₀ + 1) * (1 / 2 : ℝ) ^ ρ₁.free.card +
          2 / (2 : ℝ) ^ (2 ^ k₀)) := rpExpect_mono hp0 hp1 hpt
    _ = (2 : ℝ) ^ (k₀ + 1) * (1 - p / 2) ^ n + 2 / (2 : ℝ) ^ (2 ^ k₀) := by
          rw [rpExpect_add, rpExpect_const_mul, rpExpect_half_pow_free, rpExpect_const]

/-! ### Section 3: Unconditional super-`n` De Morgan bounds for random self-composition -/

private theorem eventually_good_survival_count :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      let p := 4 * Real.log (n : ℝ) / (n : ℝ)
      0 < p ∧ p ≤ 1 / 5 ∧
      ((Finset.univ.filter fun g : BooleanFunction n =>
          (1 / 2 : ℝ) < (n : ℝ) * rpProb p (rowConst g)).card : ℝ) ≤
        (ε / 2) * (2 : ℝ) ^ (2 ^ n) := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (128 / ε)
  filter_upwards [eventually_ge_atTop 16,
    Nat.eventually_add_mul_log_le (a := 0) (c := 25) (b := 2) one_lt_two,
    Nat.eventually_add_mul_log_add_le (a := K) (c := K) (b := 2) 1 one_lt_two]
    with n hn16 hlog_le hlin_K
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let p : ℝ := 4 * Real.log (n : ℝ) / (n : ℝ)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hp0 : 0 < p := div_pos (by positivity) hn_pos
  have hlog_le_clog : Real.log (n : ℝ) ≤ (Nat.clog 2 n : ℝ) :=
    Real.log_le_of_le_two_pow hn_pos (by exact_mod_cast Nat.le_pow_clog one_lt_two n)
  have hclog_le : (Nat.clog 2 n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
    exact_mod_cast (Nat.clog_le_iff_le_pow one_lt_two).mpr
      (Nat.lt_pow_succ_log_self one_lt_two n).le
  have hlog4 : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 4 ≤ n)
  have hp15 : p ≤ 1 / 5 := by
    dsimp only [p]
    rw [div_le_iff₀ hn_pos]
    have hadd : (25 * (Nat.log 2 n : ℝ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : 25 * Nat.log 2 n ≤ n)
    nlinarith [hlog_le_clog, hclog_le, show (4 : ℝ) ≤ (Nat.log 2 n : ℝ) by exact_mod_cast hlog4]
  have hp1 : p ≤ 1 := by linarith
  let m0 := 4 * Nat.clog 2 n + 4
  let k0 := Nat.clog 2 m0
  have havg := sum_rpProb_rowConst_le (n := n) (k₀ := k0) hp0.le hp1
  have hm0_le : m0 ≤ 2 ^ k0 := Nat.le_pow_clog one_lt_two m0
  have hk0_le : 2 ^ k0 ≤ 2 * m0 := Nat.pow_clog_le_mul one_lt_two (by dsimp [m0]; omega)
  have hpow_n : (1 - p / 2) ^ n ≤ 1 / (n : ℝ) ^ 2 := by
    have hp2_le : p / 2 ≤ 1 := by linarith
    have hlog_eq : 2 * Real.log (n : ℝ) ≤ (n : ℝ) * (p / 2) := by
      dsimp [p]; field_simp; norm_num
    have hexp_le := Real.one_sub_pow_le_exp hp2_le hlog_eq
    calc (1 - p / 2) ^ n ≤ Real.exp (-(2 * Real.log (n : ℝ))) := hexp_le
      _ = 1 / (n : ℝ) ^ 2 := by
        rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hn_pos, one_div]
        ring
  have hpow_k0 : (n : ℝ) ^ 4 ≤ (2 : ℝ) ^ (2 ^ k0) := by
    have h1 : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by exact_mod_cast Nat.le_pow_clog one_lt_two n
    calc (n : ℝ) ^ 4 ≤ ((2 : ℝ) ^ Nat.clog 2 n) ^ 4 := by gcongr
      _ = (2 : ℝ) ^ (4 * Nat.clog 2 n) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ (2 : ℝ) ^ (2 ^ k0) := by gcongr <;> [norm_num; omega]
  have hn_avg : (n : ℝ) * ((∑ g : BooleanFunction n, rpProb p (rowConst g)) / (2 : ℝ) ^ (2 ^ n)) ≤
      (4 * (m0 : ℝ) + 2) / (n : ℝ) := by
    have hpow_nonneg : 0 ≤ (1 - p / 2) ^ n := pow_nonneg (by linarith) n
    have hk0_real : (2 : ℝ) ^ (k0 + 1) ≤ 4 * (m0 : ℝ) := by
      rw [pow_succ]; exact_mod_cast (by omega : 2 ^ k0 * 2 ≤ 4 * m0)
    have hmul_fst : (2 : ℝ) ^ (k0 + 1) * (1 - p / 2) ^ n ≤ (4 * (m0 : ℝ)) * (1 / (n : ℝ) ^ 2) :=
      mul_le_mul hk0_real hpow_n hpow_nonneg (by positivity)
    have hmul_snd : 2 / (2 : ℝ) ^ (2 ^ k0) ≤ 2 / (n : ℝ) ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_k0
    calc (n : ℝ) * _ ≤ (n : ℝ) * ((2 : ℝ) ^ (k0 + 1) * (1 - p / 2) ^ n + 2 / (2 : ℝ) ^ (2 ^ k0)) :=
          mul_le_mul_of_nonneg_left havg hn_pos.le
      _ ≤ (n : ℝ) * ((4 * (m0 : ℝ)) * (1 / (n : ℝ) ^ 2) + 2 / (n : ℝ) ^ 4) := by gcongr
      _ ≤ (4 * (m0 : ℝ) + 2) / (n : ℝ) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hsq : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
        have h3 : 2 / (n : ℝ) ^ 4 ≤ 2 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
        calc (n : ℝ) * ((4 * (m0 : ℝ)) * (1 / (n : ℝ) ^ 2) + 2 / (n : ℝ) ^ 4)
            ≤ (n : ℝ) * ((4 * (m0 : ℝ)) * (1 / (n : ℝ) ^ 2) + 2 / (n : ℝ) ^ 2) := by gcongr
          _ = (4 * (m0 : ℝ) + 2) / (n : ℝ) := by field_simp [hn_pos.ne']
  have hm0_bound : 4 * (m0 : ℝ) + 2 ≤ 32 * (1 + (Nat.log 2 (n + 1) : ℝ)) := by
    have h1 : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
      (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_pow_succ_log_self one_lt_two n).le
    have h2 : Nat.log 2 n ≤ Nat.log 2 (n + 1) := Nat.log_mono_right (Nat.le_succ n)
    exact_mod_cast (by dsimp [m0]; omega : 4 * m0 + 2 ≤ 32 * (1 + Nat.log 2 (n + 1)))
  have hK_eps : 2 * ((4 * (m0 : ℝ) + 2) / (n : ℝ)) ≤ ε / 2 := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := lt_trans (by positivity) hK
    have hK_le : (K : ℝ) * (1 + (Nat.log 2 (n + 1) : ℝ)) ≤ (n : ℝ) := by
      have hlin' : K * (1 + Nat.log 2 (n + 1)) ≤ n := by nlinarith
      exact_mod_cast hlin'
    have hdiv1 : 2 * ((4 * (m0 : ℝ) + 2) / (n : ℝ)) ≤ 64 / (K : ℝ) := by
      rw [mul_div_assoc', div_le_div_iff₀ hn_pos hK_pos]
      calc (2 * (4 * (m0 : ℝ) + 2)) * (K : ℝ)
          ≤ (2 * (32 * (1 + (Nat.log 2 (n + 1) : ℝ)))) * (K : ℝ) := by gcongr
        _ = 64 * ((K : ℝ) * (1 + (Nat.log 2 (n + 1) : ℝ))) := by ring
        _ ≤ 64 * (n : ℝ) := by gcongr
    have hKε : 128 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
    have hdiv2 : 64 / (K : ℝ) ≤ ε / 2 := by
      rw [div_le_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact hdiv1.trans hdiv2
  have hmarkov :
      ((Finset.univ.filter fun g : BooleanFunction n =>
          (1 / 2 : ℝ) < (n : ℝ) * rpProb p (rowConst g)).card : ℝ) * (1 / 2 : ℝ) ≤
        ∑ g : BooleanFunction n, (n : ℝ) * rpProb p (rowConst g) := by
    calc _ = ∑ _g ∈ Finset.univ.filter (fun g : BooleanFunction n =>
            (1 / 2 : ℝ) < (n : ℝ) * rpProb p (rowConst g)), (1 / 2 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ g ∈ Finset.univ.filter (fun g : BooleanFunction n =>
            (1 / 2 : ℝ) < (n : ℝ) * rpProb p (rowConst g)), (n : ℝ) * rpProb p (rowConst g) :=
          Finset.sum_le_sum fun g hg => (Finset.mem_filter.mp hg).2.le
      _ ≤ ∑ g : BooleanFunction n, (n : ℝ) * rpProb p (rowConst g) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun g _ _ =>
            mul_nonneg hn_pos.le (rpProb_nonneg hp0.le hp1 _)
  refine ⟨hp0, hp15, ?_⟩
  have hsum_eq : ∑ g : BooleanFunction n, (n : ℝ) * rpProb p (rowConst g) =
      (n : ℝ) * ∑ g : BooleanFunction n, rpProb p (rowConst g) := by rw [← Finset.mul_sum]
  rw [hsum_eq] at hmarkov
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
  calc ((Finset.univ.filter fun g : BooleanFunction n =>
          (1 / 2 : ℝ) < (n : ℝ) * rpProb p (rowConst g)).card : ℝ)
      ≤ 2 * ((n : ℝ) * ∑ g : BooleanFunction n, rpProb p (rowConst g)) := by linarith
    _ = (2 * ((n : ℝ) * ((∑ g : BooleanFunction n, rpProb p (rowConst g)) /
          (2 : ℝ) ^ (2 ^ n)))) * (2 : ℝ) ^ (2 ^ n) := by field_simp [h2n_pos.ne']
    _ ≤ (2 * ((4 * (m0 : ℝ) + 2) / (n : ℝ))) * (2 : ℝ) ^ (2 ^ n) := by gcongr
    _ ≤ (ε / 2) * (2 : ℝ) ^ (2 ^ n) := by gcongr

private def hardLeafThreshold (n : ℕ) : ℕ :=
  2 ^ n / (2 * (Nat.log 2 n + 4))

private theorem eventually_counting_threshold :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ((Finset.univ.filter fun g : BooleanFunction n =>
          formulaSize g ≤ hardLeafThreshold n).card : ℝ) ≤
        (ε / 2) * (2 : ℝ) ^ (2 ^ n) := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  filter_upwards [eventually_ge_atTop (max 16 (Nat.clog 2 K + 1)),
    Nat.eventually_mul_add_one_pow_le_pow 16 2 (by decide : 1 < 2)]
    with n hnK hpoly2
  have hn16 : 16 ≤ n := (le_max_left _ _).trans hnK
  have hK_le : K ≤ 2 ^ n := by
    have h1 : Nat.clog 2 K + 1 ≤ n := (le_max_right _ _).trans hnK
    exact (Nat.le_pow_clog one_lt_two K).trans (Nat.pow_le_pow_right (by decide) (by omega))
  let d := Nat.log 2 n + 3
  let k := 2 * d
  let s := hardLeafThreshold n
  have hlog_le : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have hnd : n * (2 * (d + 1)) ≤ 2 ^ n := by
    have hmul : 2 * (d + 1) ≤ 16 * (n + 1) := by dsimp [d]; omega
    have hlin : n * (2 * (d + 1)) ≤ 16 * (n + 1) ^ 2 := by
      have : n ≤ n + 1 := Nat.le_succ n
      nlinarith
    exact hlin.trans hpoly2
  have hs : 2 ≤ s := by
    dsimp only [s, hardLeafThreshold]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hks_le : k * s + n ≤ 2 ^ n := by
    let q := 2 ^ n / (d + 1)
    have h2s : 2 * s ≤ q := by
      dsimp only [s, hardLeafThreshold, q]
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc (2 * (2 ^ n / (2 * (d + 1)))) * (d + 1) = (2 ^ n / (2 * (d + 1))) * (2 * (d + 1)) := by
            ring
        _ ≤ 2 ^ n := Nat.div_mul_le_self _ _
    have hq : n ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    have hdiv : q * (d + 1) ≤ 2 ^ n := Nat.div_mul_le_self _ _
    have hks' : k * s ≤ d * q := by
      calc k * s = d * (2 * s) := by dsimp [k]; ring
        _ ≤ d * q := Nat.mul_le_mul_left d h2s
    linarith [hdiv, hks', hq]
  have halphabet : 2 * n + 3 ≤ 2 ^ d := by dsimp only [d]; nat_log
  have hcard := card_formulaSize_le n s (by omega) hs
  have hcount : (2 * n + 3) ^ (2 * s) ≤ 2 ^ (k * s) := by dsimp only [k]; nat_log
  have hsplit : 2 ^ (k * s) * 2 ^ n ≤ 2 ^ (2 ^ n) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hks_le
  have hreal : ((2 ^ (k * s) : ℕ) : ℝ) ≤ (ε / 2) * (2 : ℝ) ^ (2 ^ n) := by
    have h2n_le : 2 / ε ≤ (2 : ℝ) ^ n := hK.le.trans (by exact_mod_cast hK_le)
    have hprod : ((2 ^ (k * s) : ℕ) : ℝ) * (2 / ε) ≤ (2 : ℝ) ^ (2 ^ n) := by
      have hs' : ((2 ^ (k * s) : ℕ) : ℝ) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 ^ n) := by
        exact_mod_cast hsplit
      exact (mul_le_mul_of_nonneg_left h2n_le (Nat.cast_nonneg _)).trans hs'
    rw [← le_div_iff₀ (by positivity)] at hprod
    have hdiv_eq : (2 : ℝ) ^ (2 ^ n) / (2 / ε) = (ε / 2) * (2 : ℝ) ^ (2 ^ n) := by
      field_simp
    exact hprod.trans_eq hdiv_eq
  exact (show ((Finset.univ.filter fun g : BooleanFunction n => formulaSize g ≤ s).card : ℝ) ≤
      ((2 ^ (k * s) : ℕ) : ℝ) by exact_mod_cast (hcard.trans hcount)).trans hreal

private theorem div_logb_le_natDiv {n k : ℕ} (hk_pos : 0 < k) (hk8 : k ≤ 8)
    (hlog_lb : (10 ^ 14 : ℝ) ≤ Real.logb 2 (n : ℝ))
    (h2n_big : (1000 : ℝ) * ((Nat.log 2 n : ℝ) + 4) ≤ (2 : ℝ) ^ n) :
    (2 : ℝ) ^ n / (10 * Real.logb 2 (n : ℝ)) ≤
      ((2 ^ n / (k * (Nat.log 2 n + 4)) : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp at hlog_lb; norm_num at hlog_lb
    · exact_mod_cast Nat.pos_of_ne_zero hn0
  let a := Real.logb 2 (n : ℝ)
  have ha_pos : 0 < a := lt_of_lt_of_le (by norm_num) hlog_lb
  have hlog_nat : (Nat.log 2 n : ℝ) ≤ a := Real.natLog_le_logb n 2
  have ha_lt : a ≤ (Nat.log 2 n : ℝ) + 1 := by
    have hpow : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two n
    exact (Real.logb_le_logb_of_le one_lt_two hn_pos hpow.le).trans_eq <| by
      simpa [Nat.cast_add, Nat.cast_one] using Real.logb_two_pow (Nat.log 2 n + 1)
  let d := k * (Nat.log 2 n + 4)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_le : (d : ℝ) ≤ 9 * a := by
    dsimp only [d]
    have hk_real : (k : ℝ) ≤ 8 := by exact_mod_cast hk8
    have h4 : (Nat.log 2 n : ℝ) + 4 ≤ a + 4 := by linarith
    have hmul : (k : ℝ) * ((Nat.log 2 n : ℝ) + 4) ≤ 8 * (a + 4) :=
      mul_le_mul hk_real h4 (by positivity) (by norm_num)
    push_cast
    linarith [hmul, hlog_lb]
  have hlt_nat : 2 ^ n < (2 ^ n / d + 1) * d := by
    calc 2 ^ n < d * (2 ^ n / d + 1) := Nat.lt_mul_div_succ (2 ^ n) (by positivity)
      _ = (2 ^ n / d + 1) * d := Nat.mul_comm _ _
  have hlt_real : (2 ^ n : ℝ) < ((2 ^ n / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by
    have h1 : (2 ^ n : ℝ) < (((2 ^ n / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast hlt_nat
    push_cast at h1; linarith
  have hlt : (2 ^ n : ℝ) / (d : ℝ) - 1 < ((2 ^ n / d : ℕ) : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]; linarith
  have h1 : (2 ^ n : ℝ) / (9 * a) ≤ (2 ^ n : ℝ) / (d : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hd_pos hd_le
  have hdiff : (2 : ℝ) ^ n / (9 * a) - (2 : ℝ) ^ n / (10 * a) = (2 : ℝ) ^ n / (90 * a) := by
    field_simp; ring
  have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n / (90 * a) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    linarith [h2n_big, ha_lt, show (0 : ℝ) ≤ (Nat.log 2 n : ℝ) by positivity]
  linarith [hlt, h1, hdiff, hge1]

private theorem shrinkage_algebra_for_sum {n : ℕ} {p S_leaf S_cnt T_val : ℝ}
    (hp0 : 0 < p)
    (hlog_lb : (10 ^ 14 : ℝ) ≤ Real.logb 2 (n : ℝ))
    (hp_bound : p ≤ 4 * Real.logb 2 (n : ℝ) / (n : ℝ))
    (hT_ge : (2 : ℝ) ^ n / (10 * Real.logb 2 (n : ℝ)) ≤ T_val)
    (hSleaf_nonneg : 0 ≤ S_leaf) (hS_nonneg : 0 ≤ S_cnt)
    (hT_le_sum : T_val / 2 ≤
      12000 * p ^ 2 * S_leaf * Real.logb 2 (n : ℝ) * Real.sqrt (Real.logb 2 (n : ℝ)) +
      2 * p * Real.sqrt (S_cnt * S_leaf))
    (hS_small : S_cnt ≤ T_val / 4) :
    ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) / (Real.logb 2 (n : ℝ)) ^ 5 ≤ S_leaf := by
  let a := Real.logb 2 (n : ℝ)
  have ha1 : 1 ≤ a := le_trans (by norm_num) hlog_lb
  have ha_pos : 0 < a := by linarith
  have hsqrt_a : 1 ≤ Real.sqrt a := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ha1
  have habs : 2 * p * Real.sqrt (S_cnt * S_leaf) ≤ p ^ 2 * S_leaf + S_cnt := by
    have hsq : 0 ≤ (p * Real.sqrt S_leaf - Real.sqrt S_cnt) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt (S_cnt * S_leaf) = Real.sqrt S_cnt * Real.sqrt S_leaf :=
      Real.sqrt_mul hS_nonneg S_leaf
    nlinarith [hsq, hmul, Real.sq_sqrt hS_nonneg, Real.sq_sqrt hSleaf_nonneg]
  have hquad : p ^ 2 * S_leaf ≤ p ^ 2 * S_leaf * a * Real.sqrt a :=
    (le_mul_of_one_le_right (by positivity) ha1).trans
      (le_mul_of_one_le_right (by positivity) hsqrt_a)
  have hquarter : (2 : ℝ) ^ n / (40 * a) ≤ 12001 * p ^ 2 * S_leaf * a * Real.sqrt a := by
    have : (2 : ℝ) ^ n / (40 * a) = ((2 : ℝ) ^ n / (10 * a)) / 4 := by ring
    linarith [hT_le_sum, hS_small, habs, hquad, hT_ge, this]
  have hp_sq : 12001 * p ^ 2 * S_leaf * a * Real.sqrt a ≤
      192016 * a ^ 3 * Real.sqrt a * S_leaf / (n : ℝ) ^ 2 := by
    calc 12001 * p ^ 2 * S_leaf * a * Real.sqrt a
        ≤ 12001 * (4 * a / (n : ℝ)) ^ 2 * S_leaf * a * Real.sqrt a := by gcongr
      _ = 192016 * a ^ 3 * Real.sqrt a * S_leaf / (n : ℝ) ^ 2 := by ring
  have hsqrt_big : (10 ^ 7 : ℝ) ≤ Real.sqrt a := by
    have h14 : ((10 ^ 7 : ℝ)) ^ 2 ≤ a := by linarith [hlog_lb]
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 ^ 7)] using Real.sqrt_le_sqrt h14
  have hmul_big : 40 * 192016 * a ^ 4 * Real.sqrt a ≤ a ^ 5 := by
    have hprod : 40 * 192016 ≤ Real.sqrt a := le_trans (by norm_num) hsqrt_big
    calc 40 * 192016 * a ^ 4 * Real.sqrt a
        ≤ Real.sqrt a * a ^ 4 * Real.sqrt a := by gcongr
      _ = a ^ 4 * (Real.sqrt a * Real.sqrt a) := by ring
      _ = a ^ 4 * a := by rw [Real.mul_self_sqrt ha_pos.le]
      _ = a ^ 5 := by ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp at hlog_lb; norm_num at hlog_lb
    · exact_mod_cast Nat.pos_of_ne_zero hn0
  have hscaled : (n : ℝ) ^ 2 * (2 : ℝ) ^ n ≤ (40 * 192016 * a ^ 4 * Real.sqrt a) * S_leaf := by
    have hdiv_le := hquarter.trans hp_sq
    rw [div_le_div_iff₀ (mul_pos (by norm_num) ha_pos) (sq_pos_of_pos hn_pos)] at hdiv_le
    nlinarith [hdiv_le]
  rw [div_le_iff₀ (pow_pos ha_pos 5)]
  have hmul_comm : (40 * 192016 * a ^ 4 * Real.sqrt a) * S_leaf ≤ S_leaf * a ^ 5 := by
    rw [mul_comm S_leaf]
    exact mul_le_mul_of_nonneg_right hmul_big hSleaf_nonneg
  exact hscaled.trans hmul_comm

private theorem rpExpect_formulaSize_blockCompose_lb {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : BooleanFunction n) (hbad : (n : ℝ) * rpProb p (rowConst g) ≤ 1 / 2)
    (F : Formula signature (n * n))
    (hF : F.Computes interpretation (BooleanFunction.blockCompose g g)) :
    (1 / 2 : ℝ) * (formulaSize g : ℝ) ≤
      rpExpect p (fun ρ => (formulaSize ((F.eval interpretation) ∘ ρ.fill) : ℝ)) := by
  let bad := Finset.univ.filter fun ρ : PartialAssignment (Fin (n * n)) =>
    ∃ i : Fin n, blockRestrict ρ i ∈ rowConst g
  let good := badᶜ
  have hbad_prob : rpProb p bad ≤ 1 / 2 := (rpProb_exists_rowConst_le hp0 hp1 g).trans hbad
  have hsum1 : rpProb p good + rpProb p bad = 1 :=
    (Finset.sum_compl_add_sum bad (rpWeight p)).trans (sum_rpWeight p)
  have hgood_prob : (1 / 2 : ℝ) ≤ rpProb p good := by linarith
  have hF_eq : F.eval interpretation = BooleanFunction.blockCompose g g := funext hF
  have hgood_lb : ∀ ρ ∈ good,
      (formulaSize g : ℝ) ≤ (formulaSize ((F.eval interpretation) ∘ ρ.fill) : ℝ) := by
    intro ρ hρ
    have hnot : ρ ∉ bad := Finset.mem_compl.mp hρ
    have hsurv : ∀ i : Fin n, ∃ u v : BitString n,
        g ((blockRestrict ρ i).fill u) ≠ g ((blockRestrict ρ i).fill v) := by
      intro i
      by_contra hcon
      push Not at hcon
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon⟩⟩)
    rw [hF_eq]
    exact_mod_cast formulaSize_le_formulaSize_blockCompose_comp_fill g g ρ hsurv
  calc (1 / 2 : ℝ) * (formulaSize g : ℝ) ≤ (formulaSize g : ℝ) * rpProb p good := by
        rw [mul_comm (1 / 2 : ℝ)]; gcongr
    _ = rpExpect p (fun ρ => (formulaSize g : ℝ) * (if ρ ∈ good then 1 else 0)) := by
        rw [rpExpect_const_mul, rpExpect_indicator]
    _ ≤ rpExpect p (fun ρ => (formulaSize ((F.eval interpretation) ∘ ρ.fill) : ℝ)) :=
        rpExpect_mono hp0 hp1 fun ρ => by
          split_ifs with hρ
          · simpa only [mul_one] using hgood_lb ρ hρ
          · simp only [mul_zero, Nat.cast_nonneg]

private theorem expected_formulaSize_bound_clean {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {n : ℕ} (hn16 : 16 ≤ n) (hp_low : 1 ≤ p * (n : ℝ))
    (ψ : Formula signature m) :
    rpExpect p (fun ρ => (formulaSize (ψ.eval interpretation ∘ ρ.fill) : ℝ)) ≤
      12000 * p ^ 2 * (ψ.leafSize : ℝ) * Real.logb 2 (n : ℝ) *
        Real.sqrt (Real.logb 2 (n : ℝ)) +
      2 * p * Real.sqrt (ψ.leafSize : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1p_le : 1 / p ≤ (n : ℝ) := by
    rw [div_le_iff₀ hp0]; linarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hmax : max 2 (min (1 / p) (ψ.leafSize : ℝ)) ≤ (n : ℝ) :=
    max_le hn2 ((min_le_left _ _).trans h1p_le)
  have hM_bound : Real.logb 2 (max 2 (min (1 / p) (ψ.leafSize : ℝ))) ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_le_logb_of_le one_lt_two (by positivity) hmax
  have hM_nonneg : 0 ≤ Real.logb 2 (max 2 (min (1 / p) (ψ.leafSize : ℝ))) :=
    Real.logb_nonneg one_lt_two ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
  have hlogn_nonneg : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg one_lt_two (by linarith)
  refine (expected_formulaSize_restrict_le hp0 hp1 ψ).trans ?_
  have hsqrt_le : Real.sqrt (Real.logb 2 (max 2 (min (1 / p) (ψ.leafSize : ℝ)))) ≤
      Real.sqrt (Real.logb 2 (n : ℝ)) := Real.sqrt_le_sqrt hM_bound
  have hmul1 : 12000 * p ^ 2 * (ψ.leafSize : ℝ) *
        Real.logb 2 (max 2 (min (1 / p) (ψ.leafSize : ℝ))) *
        Real.sqrt (Real.logb 2 (max 2 (min (1 / p) (ψ.leafSize : ℝ)))) ≤
      12000 * p ^ 2 * (ψ.leafSize : ℝ) * Real.logb 2 (n : ℝ) *
        Real.sqrt (Real.logb 2 (n : ℝ)) := by
    have hcoeff : 0 ≤ 12000 * p ^ 2 * (ψ.leafSize : ℝ) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hM_bound hcoeff) hsqrt_le
      (Real.sqrt_nonneg _) (mul_nonneg hcoeff hlogn_nonneg)
  linarith [hmul1]

private theorem filter_compl_density_le {n : ℕ} {ε : ℝ}
    {bad1 bad2 target : Finset (BooleanFunction n)}
    (h1 : (bad1.card : ℝ) ≤ (ε / 2) * (2 : ℝ) ^ (2 ^ n))
    (h2 : (bad2.card : ℝ) ≤ (ε / 2) * (2 : ℝ) ^ (2 ^ n))
    (hcompl : (bad1 ∪ bad2)ᶜ ⊆ target) :
    (1 - ε) * (2 : ℝ) ^ (2 ^ n) ≤ (target.card : ℝ) := by
  have hbad : ((bad1 ∪ bad2).card : ℝ) ≤ ε * (2 : ℝ) ^ (2 ^ n) := by
    have hle : ((bad1 ∪ bad2).card : ℝ) ≤ (bad1.card : ℝ) + (bad2.card : ℝ) := by
      exact_mod_cast Finset.card_union_le bad1 bad2
    linarith
  have htot : ((bad1 ∪ bad2)ᶜ.card : ℝ) + ((bad1 ∪ bad2).card : ℝ) = (2 : ℝ) ^ (2 ^ n) := by
    have hnat : (bad1 ∪ bad2)ᶜ.card + (bad1 ∪ bad2).card = Fintype.card (BooleanFunction n) :=
      Finset.card_compl_add_card _
    exact_mod_cast hnat.trans (by simp [Fintype.card_bool])
  have hsub : ((bad1 ∪ bad2)ᶜ.card : ℝ) ≤ (target.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hcompl
  linarith

private theorem eventually_shrinkage_regime (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let p := 4 * Real.log (n : ℝ) / (n : ℝ)
      256 ≤ n ∧ 0 < p ∧ p ≤ 1 ∧
      (10 ^ 14 : ℝ) ≤ Real.logb 2 (n : ℝ) ∧
      p ≤ 4 * Real.logb 2 (n : ℝ) / (n : ℝ) ∧
      1 ≤ p * (n : ℝ) ∧
      1000 * (Nat.log 2 n + 4) ≤ 2 ^ n ∧
      ((Finset.univ.filter fun g : BooleanFunction n =>
          (1 / 2 : ℝ) < (n : ℝ) * rpProb p (rowConst g)).card : ℝ) ≤
        (ε / 2) * (2 : ℝ) ^ (2 ^ n) := by
  obtain ⟨K14, hK14⟩ := exists_nat_gt (10 ^ 14 : ℝ)
  filter_upwards [eventually_good_survival_count ε hε, eventually_ge_atTop 256,
    Nat.eventually_le_log K14 one_lt_two,
    Nat.eventually_add_mul_log_le (a := 4000) (c := 1000) (b := 2) one_lt_two]
    with n hsurv_all hn256 hlog_K14 h2n_log_le
  rcases hsurv_all with ⟨hp0, hp15, hsurv_bad⟩
  let p : ℝ := 4 * Real.log (n : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_lb : (10 ^ 14 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    hK14.le.trans ((by exact_mod_cast hlog_K14 : (K14 : ℝ) ≤ _).trans (Real.natLog_le_logb n 2))
  have hp_bound : p ≤ 4 * Real.logb 2 (n : ℝ) / (n : ℝ) := by
    dsimp only [p]
    rw [Real.logb]
    have hlog2 : Real.log 2 ≤ 1 := Real.log_two_lt_one.le
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hle : Real.log (n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
      le_div_self (Real.log_nonneg h1n) hlog2_pos hlog2
    gcongr
  have hp_low : 1 ≤ p * (n : ℝ) := by
    dsimp only [p]
    rw [div_mul_cancel₀ _ hn_pos.ne']
    have : (1 : ℝ) ≤ Real.log (n : ℝ) :=
      (_root_.Cslib.ForMathlib.Real.one_lt_log_of_three_le
        (by exact_mod_cast (by omega : 3 ≤ n))).le
    linarith
  have h2n_big : 1000 * (Nat.log 2 n + 4) ≤ 2 ^ n :=
    (by omega : 1000 * (Nat.log 2 n + 4) ≤ n).trans Nat.lt_two_pow_self.le
  exact ⟨hn256, hp0, by linarith, hlog_lb, hp_bound, hp_low, h2n_big, hsurv_bad⟩

/-- **Unconditional super-`n` De Morgan leaf-size lower bound for random self-composition.** For any
`ε > 0`, eventually a `≥ 1 - ε` fraction of `g : BooleanFunction n` satisfy
`L(g ⋄ g) ≥ n ^ 2 * 2 ^ n / (log₂ n) ^ 5`. -/
theorem selfComposition_formulaSize_lower_bound_density :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 - ε) * (2 : ℝ) ^ (2 ^ n) ≤
        ((Finset.univ.filter fun g : BooleanFunction n =>
            ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) / (Real.logb 2 (n : ℝ)) ^ 5 ≤
              (formulaSize (BooleanFunction.blockCompose g g) : ℝ)).card : ℝ) := by
  intro ε hε
  filter_upwards [eventually_shrinkage_regime ε hε, eventually_counting_threshold ε hε]
    with n hreg hcnt_all
  rcases hreg with ⟨hn256, hp0, hp1, hlog_lb, hp_bound, hp_low, h2n_big, hsurv_bad⟩
  let p : ℝ := 4 * Real.log (n : ℝ) / (n : ℝ)
  have h2n_big_real : (1000 : ℝ) * ((Nat.log 2 n : ℝ) + 4) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast h2n_big
  let bad1 := Finset.univ.filter fun g : BooleanFunction n =>
    (1 / 2 : ℝ) < (n : ℝ) * rpProb p (rowConst g)
  let bad2 := Finset.univ.filter fun g : BooleanFunction n => formulaSize g ≤ hardLeafThreshold n
  let target := Finset.univ.filter fun g : BooleanFunction n =>
    ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) / (Real.logb 2 (n : ℝ)) ^ 5 ≤
      (formulaSize (BooleanFunction.blockCompose g g) : ℝ)
  have hcompl : (bad1 ∪ bad2)ᶜ ⊆ target := by
    intro g hg
    rw [Finset.mem_compl, Finset.mem_union, not_or] at hg
    have hg1 : (n : ℝ) * rpProb p (rowConst g) ≤ 1 / 2 := by
      by_contra hlt
      push Not at hlt
      exact hg.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    have hg2 : hardLeafThreshold n < formulaSize g := by
      by_contra hle
      push Not at hle
      exact hg.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq (BooleanFunction.blockCompose g g)
    have hlb := rpExpect_formulaSize_blockCompose_lb hp0.le hp1 g hg1 F hF
    have hub := expected_formulaSize_bound_clean hp0 hp1 (by omega) hp_low F
    have hT_le : (hardLeafThreshold n : ℝ) / 2 ≤
        12000 * p ^ 2 * (F.leafSize : ℝ) * Real.logb 2 (n : ℝ) *
          Real.sqrt (Real.logb 2 (n : ℝ)) + 2 * p * Real.sqrt (1 * (F.leafSize : ℝ)) := by
      have hfg : (hardLeafThreshold n : ℝ) ≤ (formulaSize g : ℝ) := by exact_mod_cast hg2.le
      rw [one_mul]
      linarith [hlb, hub, hfg]
    have hS_small : (1 : ℝ) ≤ (hardLeafThreshold n : ℝ) / 4 := by
      have : 4 ≤ hardLeafThreshold n := by
        dsimp only [hardLeafThreshold]
        exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      rw [le_div_iff₀ (by norm_num), one_mul]
      exact_mod_cast this
    have hT_ge : (2 : ℝ) ^ n / (10 * Real.logb 2 (n : ℝ)) ≤ (hardLeafThreshold n : ℝ) :=
      div_logb_le_natDiv (by decide) (by decide) hlog_lb h2n_big_real
    have hres := shrinkage_algebra_for_sum hp0 hlog_lb hp_bound hT_ge
      (Nat.cast_nonneg _) (by positivity) hT_le hS_small
    rw [hFL] at hres
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hres⟩
  exact filter_compl_density_le hsurv_bad hcnt_all hcompl

/-- **Unconditional super-`n` De Morgan formula-depth lower bound for random self-composition.**
For any `ε > 0`, eventually a `≥ 1 - ε` fraction of `g : BooleanFunction n` satisfy
`formulaDepth (g ⋄ g) ≥ n + 2 * log₂ n - 5 * log₂ (log₂ n)`. -/
theorem selfComposition_formulaDepth_lower_bound_density :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 - ε) * (2 : ℝ) ^ (2 ^ n) ≤
        ((Finset.univ.filter fun g : BooleanFunction n =>
            (n : ℝ) + 2 * Real.logb 2 (n : ℝ) - 5 * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤
              (formulaDepth (BooleanFunction.blockCompose g g) : ℝ)).card : ℝ) := by
  intro ε hε
  filter_upwards [selfComposition_formulaSize_lower_bound_density ε hε, eventually_ge_atTop 4]
    with n hdens hn4
  have hcard_le :
      (Finset.univ.filter fun g : BooleanFunction n =>
          ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) / (Real.logb 2 (n : ℝ)) ^ 5 ≤
            (formulaSize (BooleanFunction.blockCompose g g) : ℝ)).card ≤
        (Finset.univ.filter fun g : BooleanFunction n =>
          (n : ℝ) + 2 * Real.logb 2 (n : ℝ) - 5 * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤
            (formulaDepth (BooleanFunction.blockCompose g g) : ℝ)).card := by
    refine Finset.card_le_card fun g hg => ?_
    rw [Finset.mem_filter] at hg ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < n))
    have hpow : (formulaSize (BooleanFunction.blockCompose g g) : ℝ) ≤
        (2 : ℝ) ^ formulaDepth (BooleanFunction.blockCompose g g) := by
      obtain ⟨F, hF, hFL⟩ :=
        exists_computes_leafSize_le_two_pow_formulaDepth (BooleanFunction.blockCompose g g)
      exact_mod_cast (formulaSize_le hF).trans hFL
    have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) (hg.2.trans hpow)
    rw [Real.logb_div (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_two_pow, Real.logb_pow, Real.logb_two_pow] at hlog
    push_cast at hlog
    linarith [hlog]
  exact hdens.trans (by exact_mod_cast hcard_le)

/-! ### Section 4: Cut-subformula sharing (`> 17 * n / 16` under `S ≤ 2 ^ (p_cut - n / 16)`) -/

private def usedInputs {σ : Signature} {n : ℕ} : Formula σ n → Finset (Fin n)
  | .input i => {i}
  | .gate _ args => Finset.univ.biUnion fun j => usedInputs (args j)

private theorem card_usedInputs_le_leafSize {σ : Signature} {n : ℕ} (F : Formula σ n) :
    (usedInputs F).card ≤ F.leafSize := by
  induction F with
  | input i => simp [usedInputs]
  | gate op args ih =>
    simp only [usedInputs, Formula.leafSize_gate]
    exact (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun j _ => ih j)

private def compressFormula {σ : Signature} {S S' : ℕ} {U : Finset (Fin S)} (e : U ≃ Fin S') :
    (F : Formula σ S) → (usedInputs F ⊆ U) → Formula σ S'
  | .input i, hU => .input (e ⟨i, hU (Finset.mem_singleton_self i)⟩)
  | .gate op args, hU =>
    .gate op fun j => compressFormula e (args j)
      (fun _x hx => hU (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩))

private theorem leafSize_compressFormula {σ : Signature} {S S' : ℕ} {U : Finset (Fin S)}
    (e : U ≃ Fin S') (F : Formula σ S) (hU : usedInputs F ⊆ U) :
    (compressFormula e F hU).leafSize = F.leafSize := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    simp only [compressFormula, Formula.leafSize_gate]
    exact Finset.sum_congr rfl fun j _ => ih j _

private theorem eval_compressFormula_bind {σ : Signature} {S S' m : ℕ} {U : Finset (Fin S)}
    (e : U ≃ Fin S') (I : Interpretation σ Bool) (F : Formula σ S) (hU : usedInputs F ⊆ U)
    (ψ : Fin S → Formula σ m) (x : Fin m → Bool) :
    ((compressFormula e F hU).bind fun r' => ψ (e.symm r').val).eval I x =
      (F.bind ψ).eval I x := by
  induction F with
  | input i => simp [compressFormula, e.symm_apply_apply]
  | gate op args ih =>
    simp only [compressFormula, Formula.gate_bind, Formula.eval_gate]
    congr 1; funext j; exact ih j _

private def cutThreshold (n : ℕ) : ℕ :=
  2 ^ n / (8 * (Nat.log 2 n + 4))

private def CutRepresentable (n T : ℕ) (g : BooleanFunction n) : Prop :=
  ∃ (p_cut S : ℕ) (f_top : BooleanFunction S) (ψ : Fin S → BooleanFunction n),
    p_cut ≤ n - 10 * Nat.clog 2 n ∧ S ≤ 2 ^ p_cut ∧ formulaSize f_top ≤ 2 ^ p_cut ∧
      (∑ r : Fin S, formulaSize (ψ r)) ≤ T ∧ g = fun z => f_top (fun r => ψ r z)

open Classical in
private theorem eventually_cut_counting_threshold :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ((Finset.univ.filter fun g : BooleanFunction n =>
          CutRepresentable n (cutThreshold n) g).card : ℝ) ≤
        (ε / 2) * (2 : ℝ) ^ (2 ^ n) := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε)
  filter_upwards [eventually_ge_atTop (max 256 (Nat.clog 2 K + 2)),
    Nat.eventually_add_mul_log_le (a := 0) (c := 20) (b := 2) one_lt_two]
    with n hnK hlog_le
  have hn256 : 256 ≤ n := (le_max_left _ _).trans hnK
  let P := n - 10 * Nat.clog 2 n
  let T := cutThreshold n
  have hclog_le_n : 10 * Nat.clog 2 n ≤ n := by
    have := (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_pow_succ_log_self one_lt_two n).le
    have := Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 4 ≤ n)
    omega
  have h2P_small : 100 * (n + 2) * 2 ^ P ≤ 2 ^ n := by
    have hn3 : 100 * (n + 2) ≤ 2 ^ (10 * Nat.clog 2 n) :=
      ((by nlinarith : 100 * (n + 2) ≤ n ^ 2).trans
        (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 2 ≤ 10))).trans
        ((Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two n) 10).trans_eq
          (by rw [← pow_mul, Nat.mul_comm]))
    calc 100 * (n + 2) * 2 ^ P = 2 ^ P * (100 * (n + 2)) := Nat.mul_comm _ _
      _ ≤ 2 ^ P * 2 ^ (10 * Nat.clog 2 n) := Nat.mul_le_mul_left _ hn3
      _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hclog_le_n]
  let g_of_S (S : ℕ) := Finset.univ.filter fun g : BooleanFunction n =>
    ∃ f_top : BooleanFunction S, ∃ ψ : Fin S → BooleanFunction n,
      formulaSize f_top ≤ 2 ^ P ∧ (∑ r : Fin S, formulaSize (ψ r)) ≤ T ∧
      g = fun z => f_top (fun r => ψ r z)
  let g_0 := Finset.univ.filter fun g : BooleanFunction n =>
    ∃ (p_cut : ℕ) (f_top : BooleanFunction 0) (ψ : Fin 0 → BooleanFunction n),
      p_cut ≤ P ∧ formulaSize f_top ≤ 2 ^ p_cut ∧ (∑ r : Fin 0, formulaSize (ψ r)) ≤ T ∧
      g = fun z => f_top (fun r => ψ r z)
  have hcard_S (S : ℕ) (hS1 : 1 ≤ S) (hSP : S ≤ 2 ^ P) :
      (g_of_S S).card ≤
        (2 * 2 ^ P + 3) ^ (2 * max 2 (2 ^ P)) * (T + 1) ^ S *
          (2 * n + 3) ^ (2 * T + 4 * S) := by
    let FtopFin := Finset.univ.filter fun f : BooleanFunction S => formulaSize f ≤ max 2 (2 ^ P)
    let SFin := Finset.univ.filter fun s : Fin S → Fin (T + 1) =>
      (∑ r : Fin S, (s r).val) ≤ T
    have hsub : g_of_S S ⊆ FtopFin.biUnion fun f_top => SFin.biUnion fun s =>
        (Fintype.piFinset fun r : Fin S =>
          Finset.univ.filter fun u : BooleanFunction n =>
            formulaSize u ≤ max 2 (s r).val).image fun ψ z => f_top (fun r => ψ r z) := by
      intro g hg
      rcases (Finset.mem_filter.mp hg).2 with ⟨f_top, ψ, hfP, hψT, rfl⟩
      let s : Fin S → Fin (T + 1) := fun r => ⟨formulaSize (ψ r), Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)).trans hψT)⟩
      exact Finset.mem_biUnion.mpr ⟨f_top, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hfP.trans (le_max_right _ _)⟩, Finset.mem_biUnion.mpr
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψT⟩, Finset.mem_image.mpr
          ⟨ψ, Fintype.mem_piFinset.mpr fun r => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, le_max_right _ _⟩, rfl⟩⟩⟩
    have hftop_card : FtopFin.card ≤ (2 * 2 ^ P + 3) ^ (2 * max 2 (2 ^ P)) :=
      (card_formulaSize_le S (max 2 (2 ^ P)) hS1 (le_max_left _ _)).trans
        (Nat.pow_le_pow_left (by omega) _)
    have hsfin_card : SFin.card ≤ (T + 1) ^ S := (Finset.card_le_univ SFin).trans_eq (by simp)
    have hinner (f_top : BooleanFunction S) :
        (SFin.biUnion fun s =>
          (Fintype.piFinset fun r : Fin S =>
            Finset.univ.filter fun u : BooleanFunction n =>
              formulaSize u ≤ max 2 (s r).val).image fun ψ z => f_top (fun r => ψ r z)).card ≤
          (T + 1) ^ S * (2 * n + 3) ^ (2 * T + 4 * S) := by
      refine (Finset.card_biUnion_le).trans ?_
      refine (Finset.sum_le_card_nsmul SFin _ ((2 * n + 3) ^ (2 * T + 4 * S)) fun s hs => ?_).trans
        (by simpa only [smul_eq_mul] using Nat.mul_le_mul_right _ hsfin_card)
      refine (Finset.card_image_le).trans ?_
      rw [Fintype.card_piFinset]
      calc ∏ r : Fin S, (Finset.univ.filter fun u : BooleanFunction n =>
              formulaSize u ≤ max 2 (s r).val).card
          ≤ ∏ r : Fin S, (2 * n + 3) ^ (2 * (s r).val + 4) :=
            Finset.prod_le_prod fun r _ =>
              (card_formulaSize_le n (max 2 (s r).val) (by omega) (le_max_left _ _)).trans
                (Nat.pow_le_pow_right (by omega) (by omega))
        _ = (2 * n + 3) ^ (∑ r : Fin S, (2 * (s r).val + 4)) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ (2 * n + 3) ^ (2 * T + 4 * S) := by
            refine Nat.pow_le_pow_right (by omega) ?_
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul, mul_comm S 4]
            have hs_sum : ∑ r : Fin S, (s r).val ≤ T := (Finset.mem_filter.mp hs).2
            omega
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    have houter := (Finset.sum_le_card_nsmul FtopFin _
      ((T + 1) ^ S * (2 * n + 3) ^ (2 * T + 4 * S)) fun f_top _ => hinner f_top).trans
      (by simpa only [smul_eq_mul] using Nat.mul_le_mul_right _ hftop_card)
    simpa only [Nat.mul_assoc] using houter
  have hS0 : g_0.card ≤ 2 := by
    refine (Finset.card_le_card
      (t := (Finset.univ : Finset Bool).image fun b (_ : BitString n) => b) fun g hg => ?_).trans
      (Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_bool]))
    rcases (Finset.mem_filter.mp hg).2 with ⟨_, f_top, _, _, _, _, rfl⟩
    refine Finset.mem_image.mpr ⟨f_top Fin.elim0, Finset.mem_univ _, funext fun _z => ?_⟩
    exact congrArg f_top (funext fun r => r.elim0)
  have htotal :
      (Finset.univ.filter fun g : BooleanFunction n => CutRepresentable n T g).card ≤
        2 + 2 ^ P * ((2 * 2 ^ P + 3) ^ (2 * max 2 (2 ^ P)) * (T + 1) ^ (2 ^ P) *
          (2 * n + 3) ^ (2 * T + 4 * 2 ^ P)) := by
    have hsub_tot :
        Finset.univ.filter (fun g : BooleanFunction n => CutRepresentable n T g) ⊆
          g_0 ∪ (Finset.Icc 1 (2 ^ P)).biUnion g_of_S := by
      intro g hg
      rcases (Finset.mem_filter.mp hg).2 with ⟨p_cut, S, f_top, ψ, hp, hS, hf, hψ, hgeq⟩
      rcases eq_or_ne S 0 with rfl | hSne
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p_cut, f_top, ψ, hp, hf, hψ, hgeq⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨S, Finset.mem_Icc.mpr ⟨by omega, hS.trans (Nat.pow_le_pow_right (by decide) hp)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, f_top, ψ,
            hf.trans (Nat.pow_le_pow_right (by decide) hp), hψ, hgeq⟩⟩)
    refine (Finset.card_le_card hsub_tot).trans ((Finset.card_union_le _ _).trans ?_)
    have hbi := Finset.card_biUnion_le (s := Finset.Icc 1 (2 ^ P)) (t := g_of_S)
    have hsum := Finset.sum_le_card_nsmul (Finset.Icc 1 (2 ^ P)) (fun S => (g_of_S S).card)
      ((2 * 2 ^ P + 3) ^ (2 * max 2 (2 ^ P)) * (T + 1) ^ (2 ^ P) *
        (2 * n + 3) ^ (2 * T + 4 * 2 ^ P)) fun S hS => by
      rw [Finset.mem_Icc] at hS
      refine (hcard_S S hS.1 hS.2).trans ?_
      gcongr
      · exact hS.2
      · exact hS.2
    have h2P_pos : 1 ≤ 2 ^ P := Nat.one_le_two_pow
    have hcard_Icc : (Finset.Icc 1 (2 ^ P)).card ≤ 2 ^ P := by
      rw [Nat.card_Icc]
      omega
    exact Nat.add_le_add hS0 (hbi.trans (hsum.trans (by
      simpa only [smul_eq_mul] using Nat.mul_le_mul_right _ hcard_Icc)))
  have halph1 : 2 * 2 ^ P + 3 ≤ 2 ^ (n + 2) := by
    have : 2 ^ P ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    have : 2 ^ 8 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    calc 2 * 2 ^ P + 3 ≤ 4 * 2 ^ n := by omega
      _ = 2 ^ (n + 2) := by rw [pow_add]; ring
  have halph2 : T + 1 ≤ 2 ^ (n + 1) := by
    have : T ≤ 2 ^ n := Nat.div_le_self _ _
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    calc T + 1 ≤ 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by rw [pow_succ']
  have halph3 : 2 * n + 3 ≤ 2 ^ (Nat.log 2 n + 3) := by nat_log
  have h2T_exp : (Nat.log 2 n + 3) * (2 * T) ≤ 2 ^ n / 4 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    calc (Nat.log 2 n + 3) * (2 * T) * 4
        ≤ (Nat.log 2 n + 4) * (2 * T) * 4 :=
          Nat.mul_le_mul_right 4 (Nat.mul_le_mul_right (2 * T) (by omega))
      _ = T * (8 * (Nat.log 2 n + 4)) := by ring
      _ ≤ 2 ^ n := by
          dsimp only [T, cutThreshold]
          exact Nat.div_mul_le_self _ _
  have hrem_exp : P + (n + 2) * (2 * max 2 (2 ^ P)) + (n + 1) * 2 ^ P +
      (Nat.log 2 n + 3) * (4 * 2 ^ P) ≤ 2 ^ n / 8 := by
    have hlog3 : Nat.log 2 n + 3 ≤ n + 2 := by
      have := Nat.log_le_self 2 n
      omega
    have hmax_le : 2 * max 2 (2 ^ P) ≤ 4 * 2 ^ P := by
      have : 1 ≤ 2 ^ P := Nat.one_le_two_pow
      omega
    have hP_le : P ≤ 2 ^ P := (Nat.lt_two_pow_self (n := P)).le
    rw [Nat.le_div_iff_mul_le (by decide)]
    have hbig : (P + (n + 2) * (2 * max 2 (2 ^ P)) + (n + 1) * 2 ^ P +
        (Nat.log 2 n + 3) * (4 * 2 ^ P)) * 8 ≤ 100 * (n + 2) * 2 ^ P := by
      have h1 : P ≤ (n + 2) * 2 ^ P := hP_le.trans (Nat.le_mul_of_pos_left _ (by omega))
      nlinarith
    exact hbig.trans h2P_small
  have hpow_tot :
      2 ^ P * ((2 * 2 ^ P + 3) ^ (2 * max 2 (2 ^ P)) * (T + 1) ^ (2 ^ P) *
        (2 * n + 3) ^ (2 * T + 4 * 2 ^ P)) ≤ 2 ^ (2 ^ n / 4 + 2 ^ n / 8) := by
    calc 2 ^ P * ((2 * 2 ^ P + 3) ^ (2 * max 2 (2 ^ P)) * (T + 1) ^ (2 ^ P) *
          (2 * n + 3) ^ (2 * T + 4 * 2 ^ P))
        ≤ 2 ^ P * ((2 ^ (n + 2)) ^ (2 * max 2 (2 ^ P)) * (2 ^ (n + 1)) ^ (2 ^ P) *
          (2 ^ (Nat.log 2 n + 3)) ^ (2 * T + 4 * 2 ^ P)) := by gcongr
      _ = 2 ^ ((P + (n + 2) * (2 * max 2 (2 ^ P)) + (n + 1) * 2 ^ P +
            (Nat.log 2 n + 3) * (4 * 2 ^ P)) + (Nat.log 2 n + 3) * (2 * T)) := by
          simp only [← pow_mul, ← pow_add]
          congr 1
          ring
      _ ≤ 2 ^ (2 ^ n / 4 + 2 ^ n / 8) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcard_le_2 : (Finset.univ.filter fun g : BooleanFunction n => CutRepresentable n T g).card ≤
      2 ^ (2 ^ n - (n - 1)) := by
    have h2n_big_n : 100 * (n + 2) ≤ 2 ^ n :=
      (Nat.le_mul_of_pos_right (100 * (n + 2)) (Nat.one_le_two_pow : 0 < 2 ^ P)).trans h2P_small
    have hpow_sub : 2 ^ (2 ^ n / 4 + 2 ^ n / 8) * 2 ≤ 2 ^ (2 ^ n - (n - 1)) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h2ge2 : 2 ≤ 2 ^ (2 ^ n / 4 + 2 ^ n / 8) :=
      Nat.le_self_pow (by
        have : 2 ^ 8 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        omega) 2
    exact (htotal.trans (Nat.add_le_add_left hpow_tot 2)).trans (by omega)
  have hK_pow : K ≤ 2 ^ (n - 1) :=
    (Nat.le_pow_clog one_lt_two K).trans (Nat.pow_le_pow_right (by decide)
      (by have := (le_max_right _ _).trans hnK; omega))
  have hprod : ((2 ^ (2 ^ n - (n - 1)) : ℕ) : ℝ) * (2 / ε) ≤ (2 : ℝ) ^ (2 ^ n) := by
    have h2e_le : 2 / ε ≤ (2 : ℝ) ^ (n - 1) :=
      ((by gcongr; norm_num : 2 / ε ≤ 4 / ε).trans hK.le).trans (by exact_mod_cast hK_pow)
    have hmul_eq : 2 ^ (2 ^ n - (n - 1)) * 2 ^ (n - 1) ≤ 2 ^ (2 ^ n) := by
      have : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (mul_le_mul_of_nonneg_left h2e_le (Nat.cast_nonneg _)).trans (by exact_mod_cast hmul_eq)
  rw [← le_div_iff₀ (by positivity)] at hprod
  exact (by exact_mod_cast hcard_le_2 : ((Finset.univ.filter fun g : BooleanFunction n =>
    CutRepresentable n T g).card : ℝ) ≤ _).trans (hprod.trans_eq (by field_simp))

private theorem rpExpect_cut_leafSum_lb {n S' : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : BooleanFunction n) (hbad : (n : ℝ) * rpProb p (rowConst g) ≤ 1 / 2)
    (hnot_cut : ¬ CutRepresentable n (cutThreshold n) g)
    {p_cut : ℕ} (hp_cut : p_cut ≤ n - 10 * Nat.clog 2 n) (hS' : S' ≤ 2 ^ p_cut)
    (Φ_top' : Formula signature S') (hltop : Φ_top'.leafSize ≤ 2 ^ p_cut)
    (ψ' : Fin S' → Formula signature (n * n))
    (hcomp : (Φ_top'.bind ψ').Computes interpretation (BooleanFunction.blockCompose g g)) :
    ((cutThreshold n : ℝ) / 2) ≤
      rpExpect p (fun ρ =>
        ∑ r' : Fin S', (formulaSize ((ψ' r').eval interpretation ∘ ρ.fill) : ℝ)) := by
  let bad := Finset.univ.filter fun ρ : PartialAssignment (Fin (n * n)) =>
    ∃ i : Fin n, blockRestrict ρ i ∈ rowConst g
  let good := badᶜ
  have hbad_prob : rpProb p bad ≤ 1 / 2 := (rpProb_exists_rowConst_le hp0 hp1 g).trans hbad
  have hsum1 : rpProb p good + rpProb p bad = 1 :=
    (Finset.sum_compl_add_sum bad (rpWeight p)).trans (sum_rpWeight p)
  have hgood_prob : (1 / 2 : ℝ) ≤ rpProb p good := by linarith
  have hgood_lb : ∀ ρ ∈ good,
      (cutThreshold n : ℝ) ≤
        ∑ r' : Fin S', (formulaSize ((ψ' r').eval interpretation ∘ ρ.fill) : ℝ) := by
    intro ρ hρ
    have hnot : ρ ∉ bad := Finset.mem_compl.mp hρ
    have hsurv : ∀ i : Fin n, ∃ u v : BitString n,
        g ((blockRestrict ρ i).fill u) ≠ g ((blockRestrict ρ i).fill v) := by
      intro i; by_contra hcon; push Not at hcon
      exact hnot (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon⟩⟩)
    obtain ⟨σ, hσ_leaf, hσ_eval⟩ := exists_blockCompose_edge_subst g ρ hsurv
    classical
    choose F_r hF_r hFL_r using fun r' : Fin S' =>
      exists_computes_leafSize_eq ((ψ' r').eval interpretation ∘ ρ.fill)
    let ψ_res : Fin S' → Formula signature n := fun r' => (F_r r').bind σ
    have htop_eval : g = fun z =>
        (Φ_top'.eval interpretation) (fun r' => (ψ_res r').eval interpretation z) := by
      funext z
      have hsub : ∀ r', (ψ_res r').eval interpretation z =
          (ψ' r').eval interpretation (ρ.fill fun u => (σ u).eval interpretation z) := by
        intro r'
        dsimp only [ψ_res]
        rw [Formula.eval_bind, hF_r]
        rfl
      simp_rw [hsub]
      rw [← Formula.eval_bind, hcomp, hσ_eval]
    have hle_sum : ∑ r' : Fin S', formulaSize ((ψ_res r').eval interpretation) ≤
        ∑ r' : Fin S', formulaSize ((ψ' r').eval interpretation ∘ ρ.fill) :=
      Finset.sum_le_sum fun r' _ =>
        (formulaSize_le (fun _ => rfl)).trans
          (((F_r r').leafSize_bind_le hσ_leaf).trans (hFL_r r').le)
    have hgt : cutThreshold n <
        ∑ r' : Fin S', formulaSize ((ψ' r').eval interpretation ∘ ρ.fill) := by
      by_contra hle; push Not at hle
      exact hnot_cut ⟨p_cut, S', Φ_top'.eval interpretation,
        fun r' => (ψ_res r').eval interpretation,
        hp_cut, hS', (formulaSize_le (fun _ => rfl)).trans hltop, hle_sum.trans hle, htop_eval⟩
    exact_mod_cast hgt.le
  calc (cutThreshold n : ℝ) / 2 ≤ (cutThreshold n : ℝ) * rpProb p good := by
        rw [div_eq_mul_inv, ← one_div]
        exact mul_le_mul_of_nonneg_left hgood_prob (Nat.cast_nonneg _)
    _ = rpExpect p (fun ρ => (cutThreshold n : ℝ) * (if ρ ∈ good then 1 else 0)) := by
        rw [rpExpect_const_mul, rpExpect_indicator]
    _ ≤ _ := rpExpect_mono hp0 hp1 fun ρ => by
        split_ifs with hρ
        · simpa only [mul_one] using hgood_lb ρ hρ
        · simp only [mul_zero]; positivity

open Classical in
/-- **Cut-subformula sharing leaf-sum lower bound for random self-composition.**
For any `ε > 0`, eventually at least a `1 - ε` fraction of `g : BooleanFunction n` satisfy:
for every cut depth `p_cut ≤ n - 10 * ⌈log₂ n⌉`, any top formula `Φ_top : Formula signature S`
with `Φ_top.depthWith binaryCost ≤ p_cut`, and any cut subformulas
`ψ : Fin S → Formula signature (n * n)`
such that `Φ_top.bind ψ` computes `g ⋄ g`, the sum of cut-subformula leaf sizes is at least
`n ^ 2 * 2 ^ n / (log₂ n) ^ 5`. -/
theorem selfComposition_cutSharing_leafSize_lower_bound_density :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 - ε) * (2 : ℝ) ^ (2 ^ n) ≤
        ((Finset.univ.filter fun g : BooleanFunction n =>
            ∀ (p_cut S : ℕ) (Φ_top : Formula signature S) (ψ : Fin S → Formula signature (n * n)),
              p_cut ≤ n - 10 * Nat.clog 2 n →
              Φ_top.depthWith binaryCost ≤ p_cut →
              (Φ_top.bind ψ).Computes interpretation (BooleanFunction.blockCompose g g) →
              ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) / (Real.logb 2 (n : ℝ)) ^ 5 ≤
                ∑ r : Fin S, ((ψ r).leafSize : ℝ)).card : ℝ) := by
  intro ε hε
  filter_upwards [eventually_shrinkage_regime ε hε, eventually_cut_counting_threshold ε hε,
    Nat.eventually_add_mul_log_le (a := 0) (c := 20) (b := 2) one_lt_two]
    with n hreg hcut_all hlog20
  rcases hreg with ⟨hn256, hp0, hp1, hlog_lb, hp_bound, hp_low, h2n_big, hsurv_bad⟩
  let p : ℝ := 4 * Real.log (n : ℝ) / (n : ℝ)
  have h2n_big_real : (1000 : ℝ) * ((Nat.log 2 n : ℝ) + 4) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast h2n_big
  let bad1 := Finset.univ.filter fun g : BooleanFunction n =>
    (1 / 2 : ℝ) < (n : ℝ) * rpProb p (rowConst g)
  let bad2 := Finset.univ.filter fun g : BooleanFunction n =>
    CutRepresentable n (cutThreshold n) g
  let target := Finset.univ.filter fun g : BooleanFunction n =>
    ∀ (p_cut S : ℕ) (Φ_top : Formula signature S) (ψ : Fin S → Formula signature (n * n)),
      p_cut ≤ n - 10 * Nat.clog 2 n → Φ_top.depthWith binaryCost ≤ p_cut →
      (Φ_top.bind ψ).Computes interpretation (BooleanFunction.blockCompose g g) →
      ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) / (Real.logb 2 (n : ℝ)) ^ 5 ≤
        ∑ r : Fin S, ((ψ r).leafSize : ℝ)
  have hcompl : (bad1 ∪ bad2)ᶜ ⊆ target := by
    intro g hg
    rw [Finset.mem_compl, Finset.mem_union, not_or] at hg
    have hg1 : (n : ℝ) * rpProb p (rowConst g) ≤ 1 / 2 := by
      by_contra hlt; push Not at hlt
      exact hg.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    have hg2 : ¬ CutRepresentable n (cutThreshold n) g := fun hc =>
      hg.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p_cut S Φ_top ψ hp_cut hd_top hcomp => ?_⟩
    let U := usedInputs Φ_top
    let S' := Fintype.card U
    let e := Fintype.equivFin U
    let Φ_top' := compressFormula e Φ_top (Finset.Subset.rfl)
    let ψ' : Fin S' → Formula signature (n * n) := fun r' => ψ (e.symm r').val
    have hltop : Φ_top.leafSize ≤ 2 ^ p_cut :=
      (leafSize_le_two_pow_depthWith_binaryCost Φ_top).trans
        (Nat.pow_le_pow_right (by decide) hd_top)
    have hS' : S' ≤ 2 ^ p_cut := by
      have hcard_eq : S' = U.card := Fintype.card_coe U
      exact hcard_eq ▸ (card_usedInputs_le_leafSize Φ_top).trans hltop
    have hltop' : Φ_top'.leafSize ≤ 2 ^ p_cut := (leafSize_compressFormula e Φ_top _).symm ▸ hltop
    have hcomp' : (Φ_top'.bind ψ').Computes interpretation (BooleanFunction.blockCompose g g) := by
      intro x
      rw [eval_compressFormula_bind]
      exact hcomp x
    have hlb := rpExpect_cut_leafSum_lb hp0.le hp1 g hg1 hg2 hp_cut hS' Φ_top' hltop' ψ' hcomp'
    have hsum_expect : rpExpect p (fun ρ => ∑ r' : Fin S',
          (formulaSize ((ψ' r').eval interpretation ∘ ρ.fill) : ℝ)) =
        ∑ r' : Fin S',
          rpExpect p (fun ρ => (formulaSize ((ψ' r').eval interpretation ∘ ρ.fill) : ℝ)) := by
      unfold rpExpect
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have hub_each : ∀ r' : Fin S',
        rpExpect p (fun ρ => (formulaSize ((ψ' r').eval interpretation ∘ ρ.fill) : ℝ)) ≤
          12000 * p ^ 2 * ((ψ' r').leafSize : ℝ) * Real.logb 2 (n : ℝ) *
            Real.sqrt (Real.logb 2 (n : ℝ)) + 2 * p * Real.sqrt ((ψ' r').leafSize : ℝ) :=
      fun r' => expected_formulaSize_bound_clean hp0 hp1 (by omega) hp_low (ψ' r')
    let sumLeaf' : ℝ := ∑ r' : Fin S', ((ψ' r').leafSize : ℝ)
    have hcs : (∑ r' : Fin S', Real.sqrt ((ψ' r').leafSize : ℝ)) ≤
        Real.sqrt ((S' : ℝ) * sumLeaf') := by
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin S')))
        (f := fun r' => Real.sqrt ((ψ' r').leafSize : ℝ))
      simpa only [Finset.card_univ, Fintype.card_fin, Real.sq_sqrt (Nat.cast_nonneg _)] using hsq
    have hT_le : (cutThreshold n : ℝ) / 2 ≤
        12000 * p ^ 2 * sumLeaf' * Real.logb 2 (n : ℝ) * Real.sqrt (Real.logb 2 (n : ℝ)) +
          2 * p * Real.sqrt ((S' : ℝ) * sumLeaf') := by
      have hub_tot :
          ∑ r' : Fin S',
              rpExpect p (fun ρ => (formulaSize ((ψ' r').eval interpretation ∘ ρ.fill) : ℝ)) ≤
            12000 * p ^ 2 * sumLeaf' * Real.logb 2 (n : ℝ) * Real.sqrt (Real.logb 2 (n : ℝ)) +
              2 * p * Real.sqrt ((S' : ℝ) * sumLeaf') := by
        calc ∑ r' : Fin S', _ ≤ ∑ r' : Fin S', _ := Finset.sum_le_sum fun r' _ => hub_each r'
          _ = 12000 * p ^ 2 * sumLeaf' * Real.logb 2 (n : ℝ) * Real.sqrt (Real.logb 2 (n : ℝ)) +
                2 * p * ∑ r' : Fin S', Real.sqrt ((ψ' r').leafSize : ℝ) := by
              have hsum1 : ∑ r' : Fin S',
                  12000 * p ^ 2 * ((ψ' r').leafSize : ℝ) * Real.logb 2 (n : ℝ) *
                    Real.sqrt (Real.logb 2 (n : ℝ)) =
                  12000 * p ^ 2 * sumLeaf' * Real.logb 2 (n : ℝ) *
                    Real.sqrt (Real.logb 2 (n : ℝ)) := by
                dsimp only [sumLeaf']
                simp_rw [Finset.mul_sum, Finset.sum_mul]
              have hsum2 : ∑ r' : Fin S', 2 * p * Real.sqrt ((ψ' r').leafSize : ℝ) =
                  2 * p * ∑ r' : Fin S', Real.sqrt ((ψ' r').leafSize : ℝ) := by
                rw [Finset.mul_sum]
              rw [Finset.sum_add_distrib, hsum1, hsum2]
          _ ≤ _ := by gcongr
      exact hlb.trans (hsum_expect ▸ hub_tot)
    have hS_small : (S' : ℝ) ≤ (cutThreshold n : ℝ) / 4 := by
      have h10clog : n ^ 10 ≤ 2 ^ (10 * Nat.clog 2 n) := by
        calc n ^ 10 ≤ (2 ^ Nat.clog 2 n) ^ 10 :=
              Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two n) 10
          _ = 2 ^ (10 * Nat.clog 2 n) := by rw [← pow_mul, Nat.mul_comm]
      have hclog_le : 10 * Nat.clog 2 n ≤ n := by
        have : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
          (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_pow_succ_log_self one_lt_two n).le
        have hlog4 : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 4 ≤ n)
        have hlog20_n : 20 * Nat.log 2 n ≤ n := by omega
        omega
      have hS'_le_div : S' * n ^ 10 ≤ 2 ^ n := by
        calc S' * n ^ 10 ≤ 2 ^ (n - 10 * Nat.clog 2 n) * 2 ^ (10 * Nat.clog 2 n) :=
              Nat.mul_le_mul (hS'.trans (Nat.pow_le_pow_right (by decide) hp_cut)) h10clog
          _ = 2 ^ n := by rw [← pow_add]; congr 1; omega
      have hdiv_le : 4 * S' ≤ cutThreshold n := by
        dsimp only [cutThreshold]
        refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
        have hmul : 4 * (8 * (Nat.log 2 n + 4)) ≤ n ^ 10 := by
          have hlog_n : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
          have hsq : 4 * (8 * (n + 4)) ≤ n ^ 2 := by nlinarith
          calc 4 * (8 * (Nat.log 2 n + 4)) ≤ 4 * (8 * (n + 4)) := by omega
            _ ≤ n ^ 2 := hsq
            _ ≤ n ^ 10 := Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 2 ≤ 10)
        calc 4 * S' * (8 * (Nat.log 2 n + 4)) = S' * (4 * (8 * (Nat.log 2 n + 4))) := by ring
          _ ≤ S' * n ^ 10 := Nat.mul_le_mul_left S' hmul
          _ ≤ 2 ^ n := hS'_le_div
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by linarith : S' * 4 ≤ cutThreshold n)
    have hT_ge : (2 : ℝ) ^ n / (10 * Real.logb 2 (n : ℝ)) ≤ (cutThreshold n : ℝ) :=
      div_logb_le_natDiv (by decide) (by decide) hlog_lb h2n_big_real
    have hSleaf_lb := shrinkage_algebra_for_sum
      (n := n) (p := p) (S_leaf := sumLeaf') (S_cnt := (S' : ℝ)) (T_val := (cutThreshold n : ℝ))
      hp0 hlog_lb hp_bound hT_ge
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _) hT_le hS_small
    have hsum_le_orig : sumLeaf' ≤ ∑ r : Fin S, ((ψ r).leafSize : ℝ) := by
      have heq_u : sumLeaf' = ∑ u ∈ U, ((ψ u).leafSize : ℝ) := by
        dsimp only [sumLeaf']
        refine Finset.sum_bij (fun r' _ => (e.symm r').val) (fun r' _ => (e.symm r').property)
          (fun a b _ _ h => e.symm.injective (Subtype.ext h))
          (fun u hu => ⟨e ⟨u, hu⟩, Finset.mem_univ _, by simp⟩) (fun r' _ => rfl)
      rw [heq_u]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
        fun r _ _ => Nat.cast_nonneg _
    exact hSleaf_lb.trans hsum_le_orig
  have htarget_le := filter_compl_density_le hsurv_bad hcut_all hcompl
  change _ ≤ ((Finset.univ.filter fun g : BooleanFunction n =>
      ∀ (p_cut S : ℕ) (Φ_top : Formula signature S) (ψ : Fin S → Formula signature (n * n)),
        p_cut ≤ n - 10 * Nat.clog 2 n → Φ_top.depthWith binaryCost ≤ p_cut →
        (Φ_top.bind ψ).Computes interpretation (BooleanFunction.blockCompose g g) →
        ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) / (Real.logb 2 (n : ℝ)) ^ 5 ≤
          ∑ r : Fin S, ((ψ r).leafSize : ℝ)).card : ℝ) at htarget_le
  exact htarget_le

open Classical in
/-- **Conditional `> 17 * n / 16` depth bound under `2 ^ (-n / 16)` cut sharing.**
Under the high-density event of `selfComposition_cutSharing_leafSize_lower_bound_density`, any
cut decomposition at depth `p_cut ∈ [n / 16, n - 10 * ⌈log₂ n⌉]` into `S ≤ 2 ^ (p_cut - n / 16)`
cut subformulas of depth at most `h` satisfies `17 * n / 16 < p_cut + h`. -/
theorem selfComposition_cutSharing_depth_gt_seventeen_sixteenths :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 - ε) * (2 : ℝ) ^ (2 ^ n) ≤
        ((Finset.univ.filter fun g : BooleanFunction n =>
            ∀ (p_cut h S : ℕ) (Φ_top : Formula signature S) (ψ : Fin S → Formula signature (n * n)),
              n / 16 ≤ p_cut → p_cut ≤ n - 10 * Nat.clog 2 n →
              S ≤ 2 ^ (p_cut - n / 16) →
              Φ_top.depthWith binaryCost ≤ p_cut →
              (∀ r : Fin S, (ψ r).depthWith binaryCost ≤ h) →
              (Φ_top.bind ψ).Computes interpretation (BooleanFunction.blockCompose g g) →
              17 * n / 16 < p_cut + h).card : ℝ) := by
  intro ε hε
  filter_upwards [selfComposition_cutSharing_leafSize_lower_bound_density ε hε,
    eventually_ge_atTop 16,
    (Nat.tendsto_log_atTop one_lt_two).eventually
      (eventually_mul_add_one_pow_lt_pow (1 : ℝ) 5 (by norm_num : (1 : ℝ) < 4))]
    with n hdens hn16 hlt_4
  have hcard_le :
      (Finset.univ.filter fun g : BooleanFunction n =>
          ∀ (p_cut S : ℕ) (Φ_top : Formula signature S) (ψ : Fin S → Formula signature (n * n)),
            p_cut ≤ n - 10 * Nat.clog 2 n → Φ_top.depthWith binaryCost ≤ p_cut →
            (Φ_top.bind ψ).Computes interpretation (BooleanFunction.blockCompose g g) →
            ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) / (Real.logb 2 (n : ℝ)) ^ 5 ≤
              ∑ r : Fin S, ((ψ r).leafSize : ℝ)).card ≤
        (Finset.univ.filter fun g : BooleanFunction n =>
          ∀ (p_cut h S : ℕ) (Φ_top : Formula signature S) (ψ : Fin S → Formula signature (n * n)),
            n / 16 ≤ p_cut → p_cut ≤ n - 10 * Nat.clog 2 n →
            S ≤ 2 ^ (p_cut - n / 16) →
            Φ_top.depthWith binaryCost ≤ p_cut →
            (∀ r : Fin S, (ψ r).depthWith binaryCost ≤ h) →
            (Φ_top.bind ψ).Computes interpretation (BooleanFunction.blockCompose g g) →
            17 * n / 16 < p_cut + h).card := by
    refine Finset.card_le_card fun g hg => ?_
    rw [Finset.mem_filter] at hg ⊢
    refine ⟨Finset.mem_univ _, fun p_cut h S Φ_top ψ hp_lo hp_hi hS hd_top hψd hcomp => ?_⟩
    have hsum_lb := hg.2 p_cut S Φ_top ψ hp_hi hd_top hcomp
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < n))
    have ha_lt : Real.logb 2 (n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
      have hpow : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two n
      exact (Real.logb_le_logb_of_le one_lt_two hn_pos hpow.le).trans_eq <| by
        simpa [Nat.cast_add, Nat.cast_one] using Real.logb_two_pow (Nat.log 2 n + 1)
    have hlog5_lt : (Real.logb 2 (n : ℝ)) ^ 5 < (n : ℝ) ^ 2 := by
      have h4 : ((Nat.log 2 n : ℝ) + 1) ^ 5 < (4 : ℝ) ^ (Nat.log 2 n) := by
        simpa only [one_mul] using hlt_4
      have h2sq : (4 : ℝ) ^ (Nat.log 2 n) = ((2 : ℝ) ^ (Nat.log 2 n)) ^ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      have h2le : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      calc (Real.logb 2 (n : ℝ)) ^ 5 ≤ ((Nat.log 2 n : ℝ) + 1) ^ 5 := by gcongr
        _ < (4 : ℝ) ^ (Nat.log 2 n) := h4
        _ = ((2 : ℝ) ^ (Nat.log 2 n)) ^ 2 := h2sq
        _ ≤ (n : ℝ) ^ 2 := by gcongr
    have h2n_lt : (2 : ℝ) ^ n < ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) / (Real.logb 2 (n : ℝ)) ^ 5 := by
      rw [lt_div_iff₀ (by positivity), mul_comm ((2 : ℝ) ^ n)]
      exact mul_lt_mul_of_pos_right hlog5_lt (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
    have hsum_le : ∑ r : Fin S, ((ψ r).leafSize : ℝ) ≤ (2 : ℝ) ^ (p_cut - n / 16 + h) := by
      have hleaf_r : ∀ r : Fin S, ((ψ r).leafSize : ℝ) ≤ (2 : ℝ) ^ h := fun r => by
        exact_mod_cast (leafSize_le_two_pow_depthWith_binaryCost (ψ r)).trans
          (Nat.pow_le_pow_right (by decide) (hψd r))
      calc ∑ r : Fin S, ((ψ r).leafSize : ℝ)
          ≤ ∑ _r : Fin S, (2 : ℝ) ^ h := Finset.sum_le_sum fun r _ => hleaf_r r
        _ = (S : ℝ) * (2 : ℝ) ^ h := by simp
        _ ≤ (2 : ℝ) ^ (p_cut - n / 16) * (2 : ℝ) ^ h := by gcongr; exact_mod_cast hS
        _ = (2 : ℝ) ^ (p_cut - n / 16 + h) := by rw [← pow_add]
    by_contra hle
    push Not at hle
    have hdiv17 : 17 * n / 16 = n + n / 16 := by
      rw [show 17 * n = n + 16 * n by ring, Nat.add_mul_div_left _ _ (by decide)]
      ring
    have hexp_le : p_cut - n / 16 + h ≤ n := by omega
    have hpow_le : (2 : ℝ) ^ (p_cut - n / 16 + h) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) hexp_le
    linarith [h2n_lt, hsum_lb, hsum_le, hpow_le]
  exact hdens.trans (by exact_mod_cast hcard_le)

private example : ∃ p_cut h S : ℕ, 16384 / 16 ≤ p_cut ∧ p_cut ≤ 16384 - 10 * Nat.clog 2 16384 ∧
    S ≤ 2 ^ (p_cut - 16384 / 16) ∧ 1 ≤ S ∧ 1 ≤ h :=
  ⟨16384 / 16, 16384, 1, le_rfl, by decide, by decide, le_rfl, by decide⟩

end Cslib.Circuits.Boolean
