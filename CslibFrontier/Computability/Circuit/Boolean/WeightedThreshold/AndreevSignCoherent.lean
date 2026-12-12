/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevLowerBound
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwoInputs
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.SplitCounting
public import CslibFrontier.Computability.Communication.SignRank
public import CslibFrontier.Foundations.Combinatorics.CubeSplitting
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Algebra.BigOperators.OneSubProd
import CslibFrontier.Foundations.Analysis.SpecialFunctions.FiberCount
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.Finset.CardFilter
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Sign-coherent depth-two threshold circuits for Andreev's function need near-quadratic size

Andreev's function `andreev b m` on `n = N + b m` bits, `N = 2 ^ b`, reads a truth table
`x : BitString N` at the parities of `b` address blocks of `m` bits. A bottom gate is
*sign-coherent* (`IsSignCoherent`) if inside every address block its weights are all `≥ 0` or all
`≤ 0`. Every depth-two weighted threshold circuit computing `andreev b m` whose `G` bottom gates are
sign-coherent satisfies, with
`D₀ = max 0 (N - b - 1 - log₂ (G + 1)) / (b + log₂ (G + 1))` (`andreevCubeSplitBound`),
$$m ^ b D₀ ≤ (m ^ b - (m - 1) ^ b) G, \qquad m D₀ ≤ b G,$$
hence `G ≥ min (N ^ 2) (m (N - 3 b - 1) / (3 b ^ 2))`, and `G ≥ N (N - 3 b - 1) / (3 b ^ 3)` when
`b m = N`. This is `Ω(n ^ 2 / log ^ 3 n)`.

## The cube restriction

For `s : Fin b → ℕ`, `andreevCubePoint b m x s` has table `x` and, in block `j`, ones exactly at
the first `s j` positions. A **cube** is `q : Fin b → Fin m`; the `2 ^ b` points `q + z`,
`z : BitString b`, form the subcube in which the positions `q j` are live
(`andreevCubePoint_add`). On it, `andreev` reads `x` at `(q mod 2) + z`, so the restricted function
determines the table (`eq_of_andreev_andreevCubePoint_add`).

* **Lemma 14** (`two_pow_mul_andreevCubeSplitBound_le`): for every circuit of depth at most two
  computing `andreev b m` and every cube `q`, the number of bottom gates splitting `q`
  (`andreevCubeSplitCount`) averages at least `D₀` over the tables. A restricted circuit is
  described by its splitting gates, their nonconstant threshold shifts and one level set of a
  fixed form (`card_image_eval_embedUpdate_le`); the entropy step is the fiber-counting form of
  Jensen's inequality (`Real.card_mul_log_sub_le_of_card_fiber_le`). No sign condition is needed.
* **Lemma 15** (`card_cubes_mem_circuitSplitGates_le`): along each cube, a sign-coherent gate is a
  threshold of a separable unate form, so for every table it splits at most `m ^ b - (m - 1) ^ b`
  cubes (`Cslib.Combinatorics.card_cubeSplits_le`).
* **Theorem 13** (`pow_mul_andreevCubeSplitBound_le`, `mul_andreevCubeSplitBound_le`,
  `min_le_card_outputBottomGates`, `le_card_outputBottomGates_of_balanced`): sum Lemma 14 over
  all cubes and compare with Lemma 15. For circuits built with `depthTwoInputs`, whose `G` is the
  constructor's bottom-gate count, `pow_mul_andreevCubeSplitBound_le_of_depthTwoInputs` and
  `le_of_balanced_of_depthTwoInputs` take sign coherence of each `argWeight (bottom j) (args j)`.

The circuits are arbitrary `Circuit signature n 1` of depth at most two, so the top gate may read
inputs; only the bottom gates (`outputBottomGates c 0`) are required to be sign-coherent.

## Mixed signs

An original extension, `pow_mul_andreevCubeSplitBound_le_of_signRuns`, permits both signs
within a block. Choose an arbitrary order and starting bit mask for each block, shared
across all gates. Flip its coordinates in order. Choose a weak sign for each increment of
the gate score, allowing either choice at zero. Let `r(k,j)` count the sign runs of gate `k`
on block `j`. For positive block length `m`, this theorem and
`mul_andreevCubeSplitBound_le_of_signRuns` give
$$m^b D₀ ≤ ∑_k (m^b - ∏_j (m - r(k,j))), \qquad m D₀ ≤ ∑_k \min(m, ∑_j r(k,j)).$$
The sign choices and run boundaries can differ between gates. A fully alternating row makes
that gate pay the full cube count, while constant signs recover the sign-coherent bound.

For a completion of the block signs of sign-rank at most two, the order and mask can be
chosen so each gate has at most two runs per block. Take a planar factorization, choose a
shear avoiding zero first coordinates and sort the columns by slope. The sign of the first
coordinate sets the initial bit. Every row then tests the sign of an affine function of slope.
With `e` exceptional gates, `mul_andreevCubeSplitBound_le_of_signRank_le_two` gives
`m D₀ ≤ e m + 2 b (G - e)`. With no exceptions,
`min_le_card_outputBottomGates_of_signRank_le_two` gives the explicit lower bound above with
denominator `6 b ^ 2` in place of `3 b ^ 2`.

## References

* Christian Reitwiessner, *Depth-Two Threshold Circuits for Andreev's Function* (preprint,
  November 2026), Theorem 13 and Lemmas 14 and 15.
* [Impagliazzo, Paturi and Saks, Lemma 2.1][ImpagliazzoPaturiSaks1997] for the classical fact
  behind Lemma 15.
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open BitString Finset

variable {b m : ℕ}

/-! ### The cube restriction -/

/-- The input with truth table `x` and, in every address block `j`, ones exactly at the first
`s j` positions. -/
def andreevCubePoint (b m : ℕ) (x : BitString (2 ^ b)) (s : Fin b → ℕ) :
    BitString (2 ^ b + b * m) :=
  Fin.append x fun v => decide (((finProdFinEquiv.symm v).2 : ℕ) < s (finProdFinEquiv.symm v).1)

@[simp] theorem andreevCubePoint_andreevTableIndex (x : BitString (2 ^ b)) (s : Fin b → ℕ)
    (idx : Fin (2 ^ b)) : andreevCubePoint b m x s (andreevTableIndex b m idx) = x idx :=
  Fin.append_left _ _ _

@[simp] theorem andreevCubePoint_andreevBlockVar (x : BitString (2 ^ b)) (s : Fin b → ℕ)
    (j : Fin b) (t : Fin m) :
    andreevCubePoint b m x s (andreevBlockVar b m j t) = decide ((t : ℕ) < s j) := by
  rw [andreevCubePoint, andreevBlockVar, Fin.append_right, Equiv.symm_apply_apply]

-- A common coordinate order and a common starting mask for each block. Both the step
-- number and the initial bit are indexed in traversal order.
private def walkPoint (σ : Fin b → Equiv.Perm (Fin m)) (μ : Fin b → Fin m → Bool)
    (x : BitString (2 ^ b)) (s : Fin b → ℕ) : BitString (2 ^ b + b * m) :=
  Fin.append x fun v =>
    let j := (finProdFinEquiv.symm v).1
    let t := (σ j).symm (finProdFinEquiv.symm v).2
    if μ j t then !decide ((t : ℕ) < s j) else decide ((t : ℕ) < s j)

private theorem walkPoint_block (σ : Fin b → Equiv.Perm (Fin m)) (μ : Fin b → Fin m → Bool)
    (x : BitString (2 ^ b)) (s : Fin b → ℕ) (j : Fin b) (t : Fin m) :
    walkPoint σ μ x s (andreevBlockVar b m j (σ j t)) =
      if μ j t then !decide ((t : ℕ) < s j) else decide ((t : ℕ) < s j) := by
  simp only [walkPoint, andreevBlockVar, Fin.append_right, Equiv.symm_apply_apply]

private theorem walkPoint_add (σ : Fin b → Equiv.Perm (Fin m)) (μ : Fin b → Fin m → Bool)
    (x : BitString (2 ^ b)) (q : Fin b → Fin m) (z : BitString b) :
    walkPoint σ μ x (fun j => q j + (if μ j (q j) then !(z j) else z j).toNat) =
      embedUpdate (andreevLiveVar b m fun j => σ j (q j)) (walkPoint σ μ x fun j => q j) z := by
  let v := fun j => σ j (q j)
  funext i
  refine Fin.addCases (fun idx => ?_) (fun u => ?_) i
  · change walkPoint σ μ x _ (andreevTableIndex b m idx) = embedUpdate _ _ _
      (andreevTableIndex b m idx)
    rw [embedUpdate_of_notMem _ _ (andreevTableIndex_notMem_image_andreevLiveVar b m v idx)]
    simp only [walkPoint, andreevTableIndex, Fin.append_left]
  · obtain ⟨⟨j, u'⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨t, rfl⟩ := (σ j).surjective u'
    change walkPoint σ μ x _ (andreevBlockVar b m j (σ j t)) = embedUpdate _ _ _
      (andreevBlockVar b m j (σ j t))
    by_cases ht : t = q j
    · subst t
      change _ = embedUpdate _ _ _ (andreevLiveVar b m v j)
      rw [embedUpdate_emb (andreevLiveVar_injective b m v), walkPoint_block]
      cases μ j (q j) <;> cases z j <;> simp
    · have hnot : andreevBlockVar b m j (σ j t) ∉ univ.image (andreevLiveVar b m v) :=
        fun h => by
          obtain ⟨j', -, hj'⟩ := mem_image.mp h
          obtain ⟨rfl, h'⟩ := andreevBlockVar_joint_injective b m j' (v j') j (σ j t) hj'
          exact ht ((σ _).injective h'.symm)
      rw [embedUpdate_of_notMem _ _ hnot, walkPoint_block, walkPoint_block]
      have : (t : ℕ) ≠ q j := fun h => ht (Fin.ext h)
      have he (d : Bool) : (t : ℕ) < q j + d.toNat ↔ (t : ℕ) < q j := by
        cases d <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
      simp only [he]

/-- **The cube restriction**: the points `q + z` of the cube `q` are the embedded updates of the
live positions `q j` of the corner `q`. -/
theorem andreevCubePoint_add (x : BitString (2 ^ b)) (q : Fin b → Fin m) (z : BitString b) :
    andreevCubePoint b m x (fun j => q j + (z j).toNat) =
      embedUpdate (andreevLiveVar b m q) (andreevCubePoint b m x fun j => q j) z :=
  walkPoint_add (fun _ => Equiv.refl _) (fun _ _ => false) x q z

/-- At a cube point, Andreev's function reads the table at the block counts modulo two. -/
theorem andreev_andreevCubePoint (x : BitString (2 ^ b)) {s : Fin b → ℕ} (hs : ∀ j, s j ≤ m) :
    andreev b m (andreevCubePoint b m x s) =
      x (BitString.equivFin b fun j => decide (s j % 2 = 1)) := by
  rw [andreev_eq_table_parities, andreevTable, andreevCubePoint_andreevTableIndex]
  congr 2 with j
  simp only [andreevParities, parity, parityOn, andreevCubePoint_andreevBlockVar,
    decide_eq_true_eq, Fin.card_filter_val_lt, min_eq_right (hs j)]

/-- On a cube, the values of Andreev's function determine the table. -/
theorem eq_of_andreev_andreevCubePoint_add {x x' : BitString (2 ^ b)} (q : Fin b → Fin m)
    (h : ∀ z : BitString b, andreev b m (andreevCubePoint b m x fun j => q j + (z j).toNat) =
      andreev b m (andreevCubePoint b m x' fun j => q j + (z j).toNat)) : x = x' := by
  have hs (z : BitString b) (j : Fin b) : q j + (z j).toNat ≤ m := by
    cases z j <;> simp [Nat.succ_le_of_lt (q j).isLt, (q j).isLt.le]
  funext idx
  set p := (BitString.equivFin b).symm idx
  let z : BitString b := fun j => p j ^^ decide ((q j : ℕ) % 2 = 1)
  have hpar (a : ℕ) (c : Bool) : decide ((a + (c ^^ decide (a % 2 = 1)).toNat) % 2 = 1) = c := by
    cases c <;> rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> simp [ha] <;> omega
  have hz : (fun j => decide ((q j + (z j).toNat) % 2 = 1)) = p := funext fun j => hpar _ _
  simpa only [andreev_andreevCubePoint x (hs z), andreev_andreevCubePoint x' (hs z), hz, p,
    Equiv.apply_symm_apply] using h z

/-! ### Lemma 14: many gates split each cube -/

/-- The number of bottom gates of `c` that split the cube `q` for the table `x`, i.e. are not
constant on the points `q + z`. -/
noncomputable def andreevCubeSplitCount (c : Circuit signature (2 ^ b + b * m) 1)
    (q : Fin b → Fin m) (x : BitString (2 ^ b)) : ℕ :=
  circuitUnforcedConstCount c 0 (univ.image (andreevLiveVar b m q))
    (andreevCubePoint b m x fun j => q j)

/-- The splitting bound `D₀ = max 0 (2 ^ b - b - 1 - log₂ (G + 1)) / (b + log₂ (G + 1))` of
Lemma 14, for `G` bottom gates (defined explicitly as `0` at `b = 0` so the denominator
`b + log₂ (G + 1)` is always at least `1` in the `else` branch). -/
@[expose] noncomputable def andreevCubeSplitBound (b G : ℕ) : ℝ :=
  if b = 0 then 0
  else max 0 ((2 : ℝ) ^ b - b - 1 - Real.logb 2 (G + 1)) / (b + Real.logb 2 (G + 1))

theorem andreevCubeSplitBound_nonneg (b G : ℕ) : 0 ≤ andreevCubeSplitBound b G := by
  unfold andreevCubeSplitBound
  split_ifs
  · exact le_rfl
  · exact div_nonneg (le_max_left _ _) (add_nonneg (Nat.cast_nonneg _)
      (Real.logb_nonneg one_lt_two (by have : (0 : ℝ) ≤ G := Nat.cast_nonneg G; linarith)))

/-- `D₀` is antitone in the number of gates. -/
theorem andreevCubeSplitBound_anti (b : ℕ) {G G' : ℕ} (h : G ≤ G') :
    andreevCubeSplitBound b G' ≤ andreevCubeSplitBound b G := by
  have hG : (G : ℝ) ≤ G' := Nat.cast_le.mpr h
  have hlog : Real.logb 2 (G + 1) ≤ Real.logb 2 (G' + 1) :=
    Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
  have hlog0 : 0 ≤ Real.logb 2 (G + 1) :=
    Real.logb_nonneg one_lt_two (by have : (0 : ℝ) ≤ G := Nat.cast_nonneg G; linarith)
  have hlog0' : 0 ≤ Real.logb 2 (G' + 1) := hlog0.trans hlog
  unfold andreevCubeSplitBound
  split_ifs with hb
  · exact le_rfl
  · have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hb)
    exact div_le_div₀ (le_max_left _ _) (max_le_max le_rfl (by linarith)) (by linarith)
      (by linarith)

private noncomputable def walkSplitCount (σ : Fin b → Equiv.Perm (Fin m))
    (μ : Fin b → Fin m → Bool) (c : Circuit signature (2 ^ b + b * m) 1)
    (q : Fin b → Fin m) (x : BitString (2 ^ b)) : ℕ :=
  circuitUnforcedConstCount c 0 (univ.image (andreevLiveVar b m fun j => σ j (q j)))
    (walkPoint σ μ x fun j => q j)

private theorem walkSplitCount_le
    (σ : Fin b → Equiv.Perm (Fin m)) (μ : Fin b → Fin m → Bool)
    (c : Circuit signature (2 ^ b + b * m) 1) (q : Fin b → Fin m)
    (x : BitString (2 ^ b)) : walkSplitCount σ μ c q x ≤ #(outputBottomGates c 0) := by
  rw [walkSplitCount, ← card_circuitSplitGates]
  exact card_le_card (circuitSplitGates_subset c 0 _ _)

/-- At most all bottom gates split a cube. -/
theorem andreevCubeSplitCount_le (c : Circuit signature (2 ^ b + b * m) 1) (q : Fin b → Fin m)
    (x : BitString (2 ^ b)) : andreevCubeSplitCount c q x ≤ #(outputBottomGates c 0) :=
  walkSplitCount_le (fun _ => Equiv.refl _) (fun _ _ => false) c q x

private theorem card_walkSplitCount_eq_le
    (σ : Fin b → Equiv.Perm (Fin m)) (μ : Fin b → Fin m → Bool)
    (c : Circuit signature (2 ^ b + b * m) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev b m)))
    (q : Fin b → Fin m) (D : ℕ) :
    #{x : BitString (2 ^ b) | walkSplitCount σ μ c q x = D} ≤
      (#(outputBottomGates c 0)).choose D * (2 ^ b - 1) ^ D * (2 ^ b + 1) := by
  classical
  set F := univ.filter fun x : BitString (2 ^ b) => walkSplitCount σ μ c q x = D
  let P : BitString (2 ^ b) → BitString (2 ^ b + b * m) := fun x =>
    walkPoint σ μ x fun j => q j
  let v := fun j => σ j (q j)
  let f : BitString (2 ^ b + b * m) → BitString b → Bool := fun w u =>
    c.eval interpretation (embedUpdate (andreevLiveVar b m v) w u) 0
  have hcomp' (w : BitString (2 ^ b + b * m)) : c.eval interpretation w 0 = andreev b m w :=
    congrFun (hcomp w) 0
  -- Flipping the live bits translates the address by the residual parities, independent of x.
  let d := andreevResidualParities b m v (P (fun _ => false))
  have hres (x : BitString (2 ^ b)) : andreevResidualParities b m v (P x) = d := by
    funext j
    simp only [andreevResidualParities, andreevBlockVar, P, d, walkPoint, Fin.append_right]
  have hinj : Set.InjOn (f ∘ P) ↑F := by
    intro x _ x' _ h
    funext idx
    have hv := congrFun h ((BitString.equivFin b).symm idx + d)
    simp only [Function.comp_apply, f, hcomp', andreev_embedUpdate_andreevLiveVar, hres,
      Cslib.BitString.add_cancel_right, andreevTable, Equiv.apply_symm_apply] at hv
    simpa only [P, walkPoint, andreevTableIndex, Fin.append_left] using hv
  calc #F = #(F.image (f ∘ P)) := (card_image_of_injOn hinj).symm
    _ = #((F.image P).image f) := by rw [image_image]
    _ ≤ (#(outputBottomGates c 0)).choose D * (2 ^ Fintype.card (Fin b) - 1) ^ D *
          (2 ^ Fintype.card (Fin b) + 1) :=
        card_image_eval_embedUpdate_le c hd 0 (andreevLiveVar b m v) _ D fun w hw => by
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
          exact (mem_filter.mp hx).2
    _ = _ := by rw [Fintype.card_fin]

/-- **Counting tables by splitting gates**: for a circuit of depth at most two computing
`andreev b m` with `G` bottom gates, at most `C(G, D) (2 ^ b - 1) ^ D (2 ^ b + 1)` tables have
exactly `D` bottom gates splitting the cube `q`. -/
theorem card_andreevCubeSplitCount_eq_le (c : Circuit signature (2 ^ b + b * m) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev b m)))
    (q : Fin b → Fin m) (D : ℕ) :
    #{x : BitString (2 ^ b) | andreevCubeSplitCount c q x = D} ≤
      (#(outputBottomGates c 0)).choose D * (2 ^ b - 1) ^ D * (2 ^ b + 1) :=
  card_walkSplitCount_eq_le (fun _ => Equiv.refl _) (fun _ _ => false) c hd hcomp q D

private theorem two_pow_mul_sub_le_mul_sum_walkSplitCount
    (σ : Fin b → Equiv.Perm (Fin m)) (μ : Fin b → Fin m → Bool)
    (c : Circuit signature (2 ^ b + b * m) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev b m)))
    (q : Fin b → Fin m) :
    (2 : ℝ) ^ 2 ^ b * ((2 : ℝ) ^ b - b - 1 - Real.logb 2 (#(outputBottomGates c 0) + 1)) ≤
      (b + Real.logb 2 (#(outputBottomGates c 0) + 1)) *
        ∑ x : BitString (2 ^ b), (walkSplitCount σ μ c q x : ℝ) := by
  set G := #(outputBottomGates c 0)
  have hfiber (D : ℕ) (_ : D ≤ G) :
      (#{x : BitString (2 ^ b) | walkSplitCount σ μ c q x = D} : ℝ) ≤
        (2 : ℝ) ^ (b + 1) * (((G : ℝ) + 1) * 2 ^ b) ^ D := by
    have hnat : #{x : BitString (2 ^ b) | walkSplitCount σ μ c q x = D} ≤
        2 ^ (b + 1) * ((G + 1) * 2 ^ b) ^ D := by
      refine (card_walkSplitCount_eq_le σ μ c hd hcomp q D).trans ?_
      calc G.choose D * (2 ^ b - 1) ^ D * (2 ^ b + 1)
          ≤ (G + 1) ^ D * (2 ^ b) ^ D * 2 ^ (b + 1) := by
            gcongr
            · exact (Nat.choose_le_pow G D).trans (Nat.pow_le_pow_left (Nat.le_succ G) D)
            · exact Nat.sub_le _ _
            · rw [pow_succ]; have := Nat.one_le_two_pow (n := b); omega
        _ = 2 ^ (b + 1) * ((G + 1) * 2 ^ b) ^ D := by rw [mul_pow]; ring
    exact_mod_cast hnat
  have key := Real.card_mul_log_sub_le_of_card_fiber_le (walkSplitCount σ μ c q)
    (walkSplitCount_le σ μ c q) (by positivity)
    (by have : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ one_le_two
        nlinarith [Nat.cast_nonneg (α := ℝ) G]) hfiber
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcard : (Fintype.card (BitString (2 ^ b)) : ℝ) = (2 : ℝ) ^ 2 ^ b := by simp [BitString]
  have hlogb : Real.log ((G : ℝ) + 1) = Real.logb 2 (G + 1) * Real.log 2 := by
    rw [Real.logb, div_mul_cancel₀ _ hl2.ne']
  rw [hcard, Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, hlogb] at key
  push_cast at key
  exact le_of_mul_le_mul_right (by nlinarith [key]) hl2

/-- **Lemma 14, multiplicative form**: for a circuit of depth at most two computing `andreev b m`
with `G` bottom gates and every cube `q`,
`2 ^ N (N - b - 1 - log₂ (G + 1)) ≤ (b + log₂ (G + 1)) ∑ₓ d_q(x)`, `N = 2 ^ b`. -/
theorem two_pow_mul_sub_le_mul_sum_andreevCubeSplitCount (c : Circuit signature (2 ^ b + b * m) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev b m)))
    (q : Fin b → Fin m) :
    (2 : ℝ) ^ 2 ^ b * ((2 : ℝ) ^ b - b - 1 - Real.logb 2 (#(outputBottomGates c 0) + 1)) ≤
      (b + Real.logb 2 (#(outputBottomGates c 0) + 1)) *
        ∑ x : BitString (2 ^ b), (andreevCubeSplitCount c q x : ℝ) :=
  two_pow_mul_sub_le_mul_sum_walkSplitCount (fun _ => Equiv.refl _) (fun _ _ => false) c hd hcomp q

private theorem two_pow_mul_andreevCubeSplitBound_le_walk
    (σ : Fin b → Equiv.Perm (Fin m)) (μ : Fin b → Fin m → Bool)
    (c : Circuit signature (2 ^ b + b * m) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev b m)))
    (q : Fin b → Fin m) :
    (2 : ℝ) ^ 2 ^ b * andreevCubeSplitBound b #(outputBottomGates c 0) ≤
      ∑ x : BitString (2 ^ b), (walkSplitCount σ μ c q x : ℝ) := by
  set G := #(outputBottomGates c 0)
  have hsum : 0 ≤ ∑ x : BitString (2 ^ b), (walkSplitCount σ μ c q x : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hL : 0 ≤ Real.logb 2 ((G : ℝ) + 1) :=
    Real.logb_nonneg one_lt_two (by have : (0 : ℝ) ≤ G := Nat.cast_nonneg G; linarith)
  have hmain := two_pow_mul_sub_le_mul_sum_walkSplitCount σ μ c hd hcomp q
  unfold andreevCubeSplitBound
  split_ifs with hb0
  · rwa [mul_zero]
  · have hb : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hb0)
    rcases le_or_gt ((2 : ℝ) ^ b - b - 1 - Real.logb 2 (G + 1)) 0 with hn | hn
    · rwa [max_eq_left hn, zero_div, mul_zero]
    · rwa [max_eq_right hn.le, ← mul_div_assoc, div_le_iff₀ (by linarith), mul_comm _ (_ + _)]

/-- **Lemma 14** (Reitwiessner, Lemma 14): for a circuit of depth at most two computing
`andreev b m` with `G` bottom gates and every cube `q`, the number of splitting bottom gates
averages at least `D₀ = andreevCubeSplitBound b G` over the `2 ^ N` tables. -/
theorem two_pow_mul_andreevCubeSplitBound_le (c : Circuit signature (2 ^ b + b * m) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev b m)))
    (q : Fin b → Fin m) :
    (2 : ℝ) ^ 2 ^ b * andreevCubeSplitBound b #(outputBottomGates c 0) ≤
      ∑ x : BitString (2 ^ b), (andreevCubeSplitCount c q x : ℝ) :=
  two_pow_mul_andreevCubeSplitBound_le_walk (fun _ => Equiv.refl _) (fun _ _ => false) c hd hcomp q

/-! ### Lemma 15: a sign-coherent gate splits few cubes -/

private noncomputable def walkTerm (neg : Bool) (a : ℝ) (t s : ℕ) : ℝ :=
  if neg then (if t < s then 0 else a) else (if t < s then a else 0)

private noncomputable def walkForm (σ : Fin b → Equiv.Perm (Fin m)) (μ : Fin b → Fin m → Bool)
    (a : Fin (2 ^ b + b * m) → ℝ) (j : Fin b) (s : ℕ) : ℝ :=
  ∑ t : Fin m, walkTerm (μ j t) (a (andreevBlockVar b m j (σ j t))) t s

private theorem sum_mul_walkPoint (σ : Fin b → Equiv.Perm (Fin m)) (μ : Fin b → Fin m → Bool)
    (a : Fin (2 ^ b + b * m) → ℝ) (x : BitString (2 ^ b)) (s : Fin b → ℕ) :
    ∑ i, a i * (walkPoint σ μ x s i).toNat =
      (∑ idx, a (andreevTableIndex b m idx) * (x idx).toNat) +
        ∑ j, walkForm σ μ a j (s j) := by
  rw [Fin.sum_univ_add]
  congr 1
  · simp only [walkPoint, andreevTableIndex, Fin.append_left]
  · rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [← Equiv.sum_comp (σ j)]
    refine sum_congr rfl fun t _ => ?_
    change a (andreevBlockVar b m j (σ j t)) *
      ((walkPoint σ μ x s (andreevBlockVar b m j (σ j t))).toNat : ℝ) = _
    rw [walkPoint_block]
    by_cases h : (t : ℕ) < s j <;> cases μ j t <;> simp [h, walkTerm]

/-- A gate's weighted sum at a cube point splits into its table part and the block forms
`s ↦ ∑ t < s, a (andreevBlockVar b m j t)`. -/
theorem sum_mul_andreevCubePoint (a : Fin (2 ^ b + b * m) → ℝ) (x : BitString (2 ^ b))
    (s : Fin b → ℕ) :
    ∑ i, a i * (andreevCubePoint b m x s i).toNat =
      (∑ idx, a (andreevTableIndex b m idx) * (x idx).toNat) +
        ∑ j, ∑ t : Fin m, if (t : ℕ) < s j then a (andreevBlockVar b m j t) else 0 :=
  sum_mul_walkPoint (fun _ => Equiv.refl _) (fun _ _ => false) a x s

/-- The block form of a block with nonnegative weights is monotone, and with nonpositive weights
antitone. -/
theorem monotone_or_antitone_blockForm {a : Fin (2 ^ b + b * m) → ℝ}
    (ha : IsSignCoherent (andreevBlockVar b m) a) (j : Fin b) :
    Monotone (fun s : ℕ => ∑ t : Fin m, if (t : ℕ) < s then a (andreevBlockVar b m j t) else 0) ∨
      Antitone fun s : ℕ =>
        ∑ t : Fin m, if (t : ℕ) < s then a (andreevBlockVar b m j t) else 0 := by
  rcases ha j with h | h
  · refine Or.inl fun s s' hs => sum_le_sum fun t _ => ?_
    split_ifs <;> first | exact le_rfl | exact h t | omega
  · refine Or.inr fun s s' hs => sum_le_sum fun t _ => ?_
    split_ifs <;> first | exact le_rfl | exact h t | omega

private theorem cubeSplits_of_mem_walk (σ : Fin b → Equiv.Perm (Fin m))
    (μ : Fin b → Fin m → Bool) {c : Circuit signature (2 ^ b + b * m) 1}
    {q : Fin b → Fin m} {x : BitString (2 ^ b)} {k : Fin c.size}
    (hk : k ∈ circuitSplitGates c 0 (univ.image (andreevLiveVar b m fun j => σ j (q j)))
      (walkPoint σ μ x fun j => q j)) :
    Cslib.Combinatorics.CubeSplits (walkForm σ μ (inputWeight c.program k))
      ((c.program.lines k).op.threshold -
        ∑ idx, inputWeight c.program k (andreevTableIndex b m idx) * (x idx).toNat) q := by
  let v := fun j => σ j (q j)
  have hnf := not_forcedToConst_of_mem_circuitSplitGates hk
  rw [forcedToConst_image_iff (andreevLiveVar_injective b m v)] at hnf
  push Not at hnf
  obtain ⟨u, u', huu'⟩ := hnf
  let θ := (c.program.lines k).op.threshold -
    ∑ idx, inputWeight c.program k (andreevTableIndex b m idx) * (x idx).toNat
  let Z (z : BitString b) : BitString b := fun j => if μ j (q j) then !(z j) else z j
  let S (z : BitString b) :=
    ∑ j, walkForm σ μ (inputWeight c.program k) j (q j + (Z z j).toNat)
  have hval (z : BitString b) :
      ltfEval (inputWeight c.program k) (c.program.lines k).op.threshold
        (embedUpdate (andreevLiveVar b m v) (walkPoint σ μ x fun j => q j) z) =
      decide (θ ≤ S z) := by
    rw [← walkPoint_add, ltfEval, sum_mul_walkPoint]
    simp only [← sub_le_iff_le_add', θ, S, Z]
  rw [hval, hval, ne_eq, decide_eq_decide] at huu'
  rw [Cslib.Combinatorics.cubeSplits_iff]
  by_cases hu : θ ≤ S u
  · exact ⟨Z u', Z u, not_le.mp fun hv => huu' (iff_of_true hu hv), hu⟩
  · exact ⟨Z u, Z u', not_le.mp hu, of_not_not fun hv => huu' (iff_of_false hu hv)⟩

/-- A gate that splits the cube `q` for the table `x` makes the threshold of its block forms split
`q`. -/
theorem cubeSplits_of_mem_circuitSplitGates {c : Circuit signature (2 ^ b + b * m) 1}
    {q : Fin b → Fin m} {x : BitString (2 ^ b)} {k : Fin c.size}
    (hk : k ∈ circuitSplitGates c 0 (univ.image (andreevLiveVar b m q))
      (andreevCubePoint b m x fun j => q j)) :
    Cslib.Combinatorics.CubeSplits
      (fun j s => ∑ t : Fin m,
        if (t : ℕ) < s then inputWeight c.program k (andreevBlockVar b m j t) else 0)
      ((c.program.lines k).op.threshold -
        ∑ idx, inputWeight c.program k (andreevTableIndex b m idx) * (x idx).toNat) q :=
  cubeSplits_of_mem_walk (fun _ => Equiv.refl _) (fun _ _ => false) hk

/-- **Lemma 15** (Reitwiessner, Lemma 15): for every table `x`, a sign-coherent gate splits at most
`m ^ b - (m - 1) ^ b` of the `m ^ b` cubes. -/
theorem card_cubes_mem_circuitSplitGates_le (c : Circuit signature (2 ^ b + b * m) 1)
    {k : Fin c.size} (hk : IsSignCoherent (andreevBlockVar b m) (inputWeight c.program k))
    (x : BitString (2 ^ b)) :
    #{q : Fin b → Fin m | k ∈ circuitSplitGates c 0 (univ.image (andreevLiveVar b m q))
      (andreevCubePoint b m x fun j => q j)} ≤ m ^ b - (m - 1) ^ b := by
  classical
  refine (card_le_card fun q hq => mem_filter.mpr ⟨mem_univ q,
    cubeSplits_of_mem_circuitSplitGates (mem_filter.mp hq).2⟩).trans ?_
  simpa only [Fintype.card_fin] using
    Cslib.Combinatorics.card_cubeSplits_le _ (monotone_or_antitone_blockForm hk) _

private theorem sum_andreevCubeSplitCount_le_of_card
    (σ : Fin b → Equiv.Perm (Fin m)) (μ : Fin b → Fin m → Bool)
    (c : Circuit signature (2 ^ b + b * m) 1) (x : BitString (2 ^ b)) (B : Fin c.size → ℕ)
    (hB : ∀ k ∈ outputBottomGates c 0,
      #{q : Fin b → Fin m | k ∈ circuitSplitGates c 0
        (univ.image (andreevLiveVar b m fun j => σ j (q j)))
        (walkPoint σ μ x fun j => q j)} ≤ B k) :
    ∑ q : Fin b → Fin m, walkSplitCount σ μ c q x ≤ ∑ k ∈ outputBottomGates c 0, B k := by
  classical
  set S : (Fin b → Fin m) → Finset (Fin c.size) := fun q =>
    circuitSplitGates c 0 (univ.image (andreevLiveVar b m fun j => σ j (q j)))
      (walkPoint σ μ x fun j => q j)
  have hcount (q : Fin b → Fin m) : walkSplitCount σ μ c q x =
      ∑ k ∈ outputBottomGates c 0, if k ∈ S q then 1 else 0 := by
    rw [walkSplitCount, ← card_circuitSplitGates, sum_boole, Nat.cast_id]
    congr 1
    exact (filter_mem_eq_inter.trans (inter_eq_right.mpr (circuitSplitGates_subset c 0 _ _))).symm
  simp_rw [hcount]
  rw [sum_comm]
  refine sum_le_sum fun k hk => ?_
  rw [sum_boole, Nat.cast_id]
  exact hB k hk

/-- Summed over all cubes, the splitting gates of a circuit with sign-coherent bottom gates number
at most `G (m ^ b - (m - 1) ^ b)` for every table. -/
theorem sum_andreevCubeSplitCount_le (c : Circuit signature (2 ^ b + b * m) 1)
    (hcoh : ∀ k ∈ outputBottomGates c 0,
      IsSignCoherent (andreevBlockVar b m) (inputWeight c.program k))
    (x : BitString (2 ^ b)) :
    ∑ q : Fin b → Fin m, andreevCubeSplitCount c q x ≤
      #(outputBottomGates c 0) * (m ^ b - (m - 1) ^ b) := by
  have h := sum_andreevCubeSplitCount_le_of_card
    (fun _ => Equiv.refl _) (fun _ _ => false) c x (fun _ => m ^ b - (m - 1) ^ b) fun k hk =>
    card_cubes_mem_circuitSplitGates_le c (hcoh k hk) x
  rw [sum_const, smul_eq_mul] at h
  exact h

/-! ### Theorem 13 -/

private theorem pow_mul_andreevCubeSplitBound_le_of_sum
    (σ : Fin b → Equiv.Perm (Fin m)) (μ : Fin b → Fin m → Bool)
    (c : Circuit signature (2 ^ b + b * m) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev b m))) (B : ℕ)
    (hB : ∀ x, ∑ q : Fin b → Fin m, walkSplitCount σ μ c q x ≤ B) :
    (m : ℝ) ^ b * andreevCubeSplitBound b #(outputBottomGates c 0) ≤ B := by
  set G := #(outputBottomGates c 0)
  have hlow : (m : ℝ) ^ b * ((2 : ℝ) ^ 2 ^ b * andreevCubeSplitBound b G) ≤
      ∑ q : Fin b → Fin m, ∑ x : BitString (2 ^ b), (walkSplitCount σ μ c q x : ℝ) := by
    have := sum_le_sum fun q (_ : q ∈ (univ : Finset (Fin b → Fin m))) =>
      two_pow_mul_andreevCubeSplitBound_le_walk σ μ c hd hcomp q
    rwa [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow] at this
  have hup : ∑ q : Fin b → Fin m, ∑ x : BitString (2 ^ b), (walkSplitCount σ μ c q x : ℝ) ≤
      (2 : ℝ) ^ 2 ^ b * B := by
    rw [sum_comm]
    have := sum_le_sum fun x (_ : x ∈ (univ : Finset (BitString (2 ^ b)))) =>
      (Nat.cast_le (α := ℝ)).mpr (hB x)
    simp only [Nat.cast_sum] at this
    refine this.trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    simp [BitString]
  have h2 : (0 : ℝ) < 2 ^ 2 ^ b := by positivity
  nlinarith [hlow.trans hup]

/-- **Mixed-sign extension.** For each gate and block choose weak signs `s` for the aggregated
increments along a walk. On step `t` of block `j` flip the coordinate `σ j t` from `μ j t` to its
complement. A true sign means a nonnegative increment, a false sign a nonpositive one.
Either sign is admissible at zero. If a sign row has `r` runs,
there are `m + 1 - r` equal adjacent pairs. A gate with large run counts only affects its own term.
This original bound permits the output gate to read inputs directly. -/
theorem pow_mul_andreevCubeSplitBound_le_of_signRuns
    (c : Circuit signature (2 ^ b + b * (m + 1)) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev b (m + 1))))
    (σ : Fin b → Equiv.Perm (Fin (m + 1))) (μ : Fin b → Fin (m + 1) → Bool)
    (s : Fin c.size → Fin b → Fin (m + 1) → Bool)
    (hs : ∀ k ∈ outputBottomGates c 0, ∀ j t, if s k j t = μ j t then
      inputWeight c.program k (andreevBlockVar b (m + 1) j (σ j t)) ≤ 0
      else 0 ≤ inputWeight c.program k (andreevBlockVar b (m + 1) j (σ j t))) :
    ((m + 1 : ℕ) : ℝ) ^ b * andreevCubeSplitBound b #(outputBottomGates c 0) ≤
      (↑(∑ k ∈ outputBottomGates c 0,
        ((m + 1) ^ b - ∏ j, #{t : Fin m | s k j t.castSucc = s k j t.succ} : ℕ)) : ℝ) := by
  refine pow_mul_andreevCubeSplitBound_le_of_sum σ μ c hd hcomp _ fun x =>
    sum_andreevCubeSplitCount_le_of_card σ μ c x _ fun k hk => ?_
  let F := walkForm σ μ (inputWeight c.program k)
  have hF (j : Fin b) (t : Fin (m + 1)) :
      if s k j t then F j t ≤ F j (t + 1) else F j (t + 1) ≤ F j t := by
    have h := hs k hk j t
    cases ht : s k j t <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      refine sum_le_sum fun u _ => ?_
    all_goals
      by_cases hu : u = t
      · subst u
        cases hm : μ j t <;> simpa [walkTerm, ht, hm] using h
      · have : (u : ℕ) ≠ t := fun he => hu (Fin.ext he)
        have hi : (u : ℕ) < t + 1 ↔ (u : ℕ) < t := by omega
        simp [walkTerm, hi]
  refine (card_le_card fun q hq => mem_filter.mpr ⟨mem_univ q,
    cubeSplits_of_mem_walk σ μ (c := c) (x := x) (mem_filter.mp hq).2⟩).trans ?_
  simpa only [Fintype.card_fin] using
    Cslib.Combinatorics.card_cubeSplits_le_of_signRuns F (s k) hF _

/-- **Theorem 13** (Reitwiessner, Theorem 13): a depth-two weighted threshold circuit computing
`andreev b m` whose `G` bottom gates are sign-coherent satisfies
`m ^ b D₀ ≤ (m ^ b - (m - 1) ^ b) G`, i.e. `G ≥ m ^ b / (m ^ b - (m - 1) ^ b) · D₀`. -/
theorem pow_mul_andreevCubeSplitBound_le (c : Circuit signature (2 ^ b + b * m) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev b m)))
    (hcoh : ∀ k ∈ outputBottomGates c 0,
      IsSignCoherent (andreevBlockVar b m) (inputWeight c.program k)) :
    (m : ℝ) ^ b * andreevCubeSplitBound b #(outputBottomGates c 0) ≤
      ((m ^ b - (m - 1) ^ b : ℕ) : ℝ) * #(outputBottomGates c 0) := by
  simpa only [Nat.cast_mul, mul_comm] using
    pow_mul_andreevCubeSplitBound_le_of_sum
      (fun _ => Equiv.refl _) (fun _ _ => false) c hd hcomp _ (sum_andreevCubeSplitCount_le c hcoh)

/-- Normalize each coordinate by the block length and apply the product union bound. -/
private theorem mul_le_of_pow_mul_le_sum {κ : Type*} (S : Finset κ) (a : κ → Fin b → ℕ) (D : ℝ)
    (ha : ∀ k j, a k j ≤ m)
    (h : (m : ℝ) ^ b * D ≤ (↑(∑ k ∈ S, (m ^ b - ∏ j, a k j : ℕ)) : ℝ)) :
    (m : ℝ) * D ≤ (↑(∑ k ∈ S, min m (∑ j, (m - a k j : ℕ))) : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_mul]; positivity
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [← le_div_iff₀' (pow_pos hm' b), Nat.cast_sum, sum_div] at h
  rw [← le_div_iff₀' hm', Nat.cast_sum, sum_div]
  refine h.trans (sum_le_sum fun k _ => ?_)
  have hp : ∏ j, a k j ≤ m ^ b := by
    calc ∏ j, a k j ≤ ∏ _ : Fin b, m := prod_le_prod fun j _ => ha k j
      _ = m ^ b := by simp
  have hprod := univ.one_sub_prod_le_sum_one_sub (b := fun j => (a k j : ℝ) / m)
    (fun _ _ => by positivity) (fun j _ => (div_le_one hm').mpr (Nat.cast_le.mpr (ha k j)))
  have hpoint (j : Fin b) : ((m - a k j : ℕ) : ℝ) / m = 1 - (a k j : ℝ) / m := by
    rw [Nat.cast_sub (ha k j), sub_div, div_self hm'.ne']
  rw [Nat.cast_sub hp, Nat.cast_pow, Nat.cast_prod, sub_div, div_self (pow_pos hm' b).ne',
    Nat.cast_min, ← min_div_div_right hm'.le, div_self hm'.ne', Nat.cast_sum, sum_div]
  refine le_min (sub_le_self _ (by positivity)) ?_
  simp_rw [hpoint]
  rwa [prod_div_distrib, prod_const, card_univ, Fintype.card_fin] at hprod

/-- **Total sign runs.** With positive block length, the number of runs in each row is the
block length minus the number of adjacent equal signs. Sum these over blocks, cap the result
at the block length per gate, then sum over bottom gates. This bounds the block length times
`D₀` from above. -/
theorem mul_andreevCubeSplitBound_le_of_signRuns
    (c : Circuit signature (2 ^ b + b * (m + 1)) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev b (m + 1))))
    (σ : Fin b → Equiv.Perm (Fin (m + 1))) (μ : Fin b → Fin (m + 1) → Bool)
    (s : Fin c.size → Fin b → Fin (m + 1) → Bool)
    (hs : ∀ k ∈ outputBottomGates c 0, ∀ j t, if s k j t = μ j t then
      inputWeight c.program k (andreevBlockVar b (m + 1) j (σ j t)) ≤ 0
      else 0 ≤ inputWeight c.program k (andreevBlockVar b (m + 1) j (σ j t))) :
    ((m + 1 : ℕ) : ℝ) * andreevCubeSplitBound b #(outputBottomGates c 0) ≤
      (↑(∑ k ∈ outputBottomGates c 0, min (m + 1) (∑ j, (m + 1 -
        #{t : Fin m | s k j t.castSucc = s k j t.succ} : ℕ))) : ℝ) := by
  refine mul_le_of_pow_mul_le_sum (m := m + 1) (outputBottomGates c 0)
    (fun k j => #{t : Fin m | s k j t.castSucc = s k j t.succ}) _
    (fun k j => ?_) (pow_mul_andreevCubeSplitBound_le_of_signRuns c hd hcomp σ μ s hs)
  exact (card_filter_le _ _).trans (by simp)

/-- **Theorem 13, `m / b` form**: `m D₀ ≤ b G`, i.e. `G ≥ (m / b) D₀`. -/
theorem mul_andreevCubeSplitBound_le (c : Circuit signature (2 ^ b + b * m) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev b m)))
    (hcoh : ∀ k ∈ outputBottomGates c 0,
      IsSignCoherent (andreevBlockVar b m) (inputWeight c.program k)) :
    (m : ℝ) * andreevCubeSplitBound b #(outputBottomGates c 0) ≤
      b * #(outputBottomGates c 0) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_mul]; positivity
  have hsub : m - (m - 1) = 1 := by omega
  have h := mul_le_of_pow_mul_le_sum (m := m) (outputBottomGates c 0) (fun _ (_ : Fin b) => m - 1)
    (andreevCubeSplitBound b #(outputBottomGates c 0)) (fun _ _ => Nat.sub_le _ _) (by
      simpa only [prod_const, card_univ, Fintype.card_fin, sum_const, smul_eq_mul, Nat.cast_mul,
        mul_comm] using pow_mul_andreevCubeSplitBound_le c hd hcomp hcoh)
  simpa only [hsub, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Nat.cast_mul,
    mul_comm] using h.trans (Nat.cast_le.mpr (sum_le_sum fun _ _ => min_le_right _ _))

private theorem min_le_of_mul_andreevCubeSplitBound_le {G : ℕ} {r : ℝ}
    (hr : 0 < r) (hmain : (m : ℝ) * andreevCubeSplitBound b G ≤ r * b * G) :
    min (((2 : ℝ) ^ b) ^ 2) ((m : ℝ) * ((2 : ℝ) ^ b - 3 * b - 1) /
      (3 * r * (b : ℝ) ^ 2)) ≤ G := by
  have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  by_cases hbig : ((2 : ℝ) ^ b) ^ 2 ≤ G
  · exact (min_le_left _ _).trans hbig
  refine (min_le_right _ _).trans ?_
  push Not at hbig
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; simp
  have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
  rcases le_or_gt ((2 : ℝ) ^ b - 3 * b - 1) 0 with hn | hn
  · exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hn)
      (by positivity)).trans hG
  -- `G < N ^ 2` gives `log₂ (G + 1) ≤ 2 b`.
  have hL0 : 0 ≤ Real.logb 2 ((G : ℝ) + 1) := Real.logb_nonneg one_lt_two (by linarith)
  have hL : Real.logb 2 ((G : ℝ) + 1) ≤ 2 * b := by
    have hlt : G < 2 ^ (2 * b) := by
      rw [Nat.mul_comm, pow_mul]
      exact_mod_cast hbig
    have hGN : (G : ℝ) + 1 ≤ 2 ^ (2 * b) := by exact_mod_cast hlt
    calc Real.logb 2 ((G : ℝ) + 1) ≤ Real.logb 2 ((2 : ℝ) ^ (2 * b)) :=
          Real.logb_le_logb_of_le one_lt_two (by linarith) hGN
      _ = 2 * b := by exact_mod_cast Real.logb_two_pow (2 * b)
  have hD : ((2 : ℝ) ^ b - 3 * b - 1) / (3 * b) ≤ andreevCubeSplitBound b G := by
    have hb0 : b ≠ 0 := by omega
    simp only [andreevCubeSplitBound, hb0, ↓reduceIte]
    exact div_le_div₀ (le_max_left _ _)
      ((show (2 : ℝ) ^ b - 3 * b - 1 ≤ (2 : ℝ) ^ b - b - 1 - Real.logb 2 (G + 1) by
        linarith).trans (le_max_right _ _)) (by linarith) (by linarith)
  have hstep := (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg m)).trans hmain
  rw [div_le_iff₀ (by positivity)]
  rw [mul_div_assoc', div_le_iff₀ (by positivity)] at hstep
  nlinarith

/-- **Theorem 13, explicit form**: `G ≥ min (N ^ 2) (m (N - 3 b - 1) / (3 b ^ 2))`, `N = 2 ^ b`. -/
theorem min_le_card_outputBottomGates (c : Circuit signature (2 ^ b + b * m) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev b m)))
    (hcoh : ∀ k ∈ outputBottomGates c 0,
      IsSignCoherent (andreevBlockVar b m) (inputWeight c.program k)) :
    min (((2 : ℝ) ^ b) ^ 2) ((m : ℝ) * ((2 : ℝ) ^ b - 3 * b - 1) / (3 * (b : ℝ) ^ 2)) ≤
      #(outputBottomGates c 0) := by
  have h := mul_andreevCubeSplitBound_le c hd hcomp hcoh
  simpa only [mul_one] using min_le_of_mul_andreevCubeSplitBound_le
    (b := b) (m := m) (G := #(outputBottomGates c 0)) (by norm_num : (0 : ℝ) < 1)
    (by simpa only [one_mul] using h)

/-- **Theorem 13, balanced form**: if `b m = N = 2 ^ b`, then `G ≥ N (N - 3 b - 1) / (3 b ^ 3)`,
which is `Ω(n ^ 2 / log ^ 3 n)` for `n = 2 N`. -/
theorem le_card_outputBottomGates_of_balanced (c : Circuit signature (2 ^ b + b * m) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev b m)))
    (hcoh : ∀ k ∈ outputBottomGates c 0,
      IsSignCoherent (andreevBlockVar b m) (inputWeight c.program k))
    (hbal : b * m = 2 ^ b) :
    (2 : ℝ) ^ b * ((2 : ℝ) ^ b - 3 * b - 1) / (3 * (b : ℝ) ^ 3) ≤ #(outputBottomGates c 0) := by
  have hmin := min_le_card_outputBottomGates c hd hcomp hcoh
  have hb : 0 < b := Nat.pos_of_ne_zero fun h => by simp [h] at hbal
  have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
  have hbalR : (m : ℝ) * b = (2 : ℝ) ^ b := by exact_mod_cast Nat.mul_comm m b ▸ hbal
  have heq : (m : ℝ) * ((2 : ℝ) ^ b - 3 * b - 1) / (3 * (b : ℝ) ^ 2) =
      (2 : ℝ) ^ b * ((2 : ℝ) ^ b - 3 * b - 1) / (3 * (b : ℝ) ^ 3) := by
    field_simp
    rw [hbalR]
  rw [heq] at hmin
  rcases le_or_gt ((2 : ℝ) ^ b - 3 * b - 1) 0 with hn | hn
  · exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)
      (by positivity)).trans (Nat.cast_nonneg _)
  refine le_trans (le_min ?_ le_rfl) hmin
  rw [div_le_iff₀ (by positivity)]
  have hb3 : (1 : ℝ) ≤ 3 * (b : ℝ) ^ 3 := by nlinarith [pow_le_pow_left₀ zero_le_one hb1 3]
  nlinarith [one_le_pow₀ (a := (2 : ℝ)) (n := b) one_le_two]

/-! ### Sign-rank two -/

open Cslib.Communication

-- Factor through the plane, padding a lower-dimensional representation by zero coordinates.
private theorem exists_planar_signs {X Y : Type*} [Finite Y] (f : X → Y → Bool)
    (hr : signRank f ≤ 2) :
    ∃ (u v : X → ℝ) (x y : Y → ℝ), ∀ k t,
      if f k t then u k * x t + v k * y t < 0 else 0 < u k * x t + v k * y t := by
  have h : ∃ r ≤ 2, ∃ (U : Matrix X (Fin r) ℝ) (V : Matrix (Fin r) Y ℝ),
      SignRepresents (U * V) f := ⟨_, hr, exists_mul_signRepresents f⟩
  obtain ⟨r, hr', U, V, hUV⟩ := h
  match r with
  | 0 =>
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun k t => ?_⟩
    simpa [Matrix.mul_apply] using SignRepresents.iff_lt.mp hUV k t
  | 1 =>
    refine ⟨fun k => U k 0, fun _ => 0, V 0, fun _ => 0, fun k t => ?_⟩
    simpa [Matrix.mul_apply] using SignRepresents.iff_lt.mp hUV k t
  | 2 =>
    refine ⟨fun k => U k 0, fun k => U k 1, V 0, V 1, fun k t => ?_⟩
    simpa only [Matrix.mul_apply, Fin.sum_univ_two] using SignRepresents.iff_lt.mp hUV k t
  | _ + 3 => omega

private theorem runs_le_two {s : Fin (m + 1) → Bool} (hs : Monotone s ∨ Antitone s) :
    m + 1 - #{t : Fin m | s t.castSucc = s t.succ} ≤ 2 := by
  have h : ∀ x y u v : Bool, (x ≤ y ∧ y ≤ u ∧ u ≤ v ∨ v ≤ u ∧ u ≤ y ∧ y ≤ x) →
      x ≠ y → u ≠ v → False := by decide
  have hne {i j : Fin m} (hij : i < j) :
      s i.castSucc ≠ s i.succ → s j.castSucc ≠ s j.succ → False :=
    h _ _ _ _ (hs.elim
      (fun hm => Or.inl ⟨hm i.castSucc_lt_succ.le, hm hij, hm j.castSucc_lt_succ.le⟩)
      (fun hm => Or.inr ⟨hm j.castSucc_lt_succ.le, hm hij, hm i.castSucc_lt_succ.le⟩))
  have hone : #{t : Fin m | ¬s t.castSucc = s t.succ} ≤ 1 :=
    card_le_one.mpr fun i hi j hj => le_antisymm
      (not_lt.mp fun hlt => hne hlt (mem_filter.mp hj).2 (mem_filter.mp hi).2)
      (not_lt.mp fun hlt => hne hlt (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  rw [card_filter_eq_sub, card_univ, Fintype.card_fin]
  omega

-- Shear by d so each nonzero column has nonzero first coordinate. Sorting the slopes
-- after this shear turns each row into a threshold of one real variable. The sign of the
-- denominator is the initial bit, shared by every gate using this column.
private theorem exists_two_runs_of_signRank_le_two {X : Type*} (f : X → Fin (m + 1) → Bool)
    (hr : signRank f ≤ 2) :
    ∃ (σ : Equiv.Perm (Fin (m + 1))) (μ : Fin (m + 1) → Bool) (s : X → Fin (m + 1) → Bool),
      (∀ k t, s k t = μ t ↔ f k (σ t) = true) ∧
      ∀ k, m + 1 - #{t : Fin m | s k t.castSucc = s k t.succ} ≤ 2 := by
  obtain ⟨u, v, x, y, hxy⟩ := exists_planar_signs f hr
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset (univ.image fun t => -x t / y t)
  let D t := x t + d * y t
  let slope t := y t / D t
  let a k := v k - u k * d
  have he (k : X) (t : Fin (m + 1)) :
      u k * x t + v k * y t = (u k + a k * slope t) * D t := by
    by_cases hy : y t = 0
    · simp [D, slope, hy]
    have hD : D t ≠ 0 := fun h => hd <|
      mem_image.mpr ⟨t, mem_univ _, (div_eq_iff hy).mpr (by dsimp only [D] at h; linarith)⟩
    dsimp only [slope]
    rw [add_mul, mul_assoc (a k), div_mul_cancel₀ _ hD]
    dsimp only [D, a]
    ring
  let σ := Tuple.sort slope
  let μ t := decide (D (σ t) < 0)
  let s k t := decide (0 < u k + a k * slope (σ t))
  refine ⟨σ, μ, s, ?_, fun k => runs_le_two ?_⟩
  · intro k t
    have h := he k (σ t) ▸ hxy k (σ t)
    cases hf : f k (σ t) <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    · rcases mul_pos_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · simp [s, μ, h₁, not_lt.mpr h₂.le]
      · simp [s, μ, not_lt.mpr h₁.le, h₂]
    · rcases mul_neg_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · simp [s, μ, h₁, h₂]
      · simp [s, μ, not_lt.mpr h₁.le, not_lt.mpr h₂.le]
  · rcases le_total 0 (a k) with ha | ha
    · exact Or.inl fun i j hij => Bool.le_iff_imp.mpr fun h => decide_eq_true <|
        lt_of_lt_of_le (of_decide_eq_true h)
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Tuple.monotone_sort slope hij) ha))
    · exact Or.inr fun i j hij => Bool.le_iff_imp.mpr fun h => decide_eq_true <|
        lt_of_lt_of_le (of_decide_eq_true h)
          (add_le_add le_rfl (mul_le_mul_of_nonpos_left (Tuple.monotone_sort slope hij) ha))

/-- **Sign-rank-two extension with exceptions.** Suppose the signs of the aggregated weights
in each block admit a sign-rank-at-most-two completion outside the exceptional set `E`. A true bit
of `f` denotes a nonpositive weight. Zero weights, rows outside the bottom gates and rows in `E`
can be completed freely. For block length `m` and `e = #(outputBottomGates c 0 ∩ E)`
exceptional bottom gates (with `G - e = #(outputBottomGates c 0 \ E)` remaining), we have
`m D₀ ≤ e m + (G - e) 2 b`. -/
theorem mul_andreevCubeSplitBound_le_of_signRank_le_two
    (c : Circuit signature (2 ^ b + b * m) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev b m)))
    (E : Finset (Fin c.size))
    (f : Fin b → Fin c.size → Fin m → Bool)
    (hr : ∀ j, signRank (f j) ≤ 2)
    (hf : ∀ k ∈ outputBottomGates c 0, k ∉ E → ∀ j t, if f j k t then
      inputWeight c.program k (andreevBlockVar b m j t) ≤ 0
      else 0 ≤ inputWeight c.program k (andreevBlockVar b m j t)) :
    (m : ℝ) * andreevCubeSplitBound b #(outputBottomGates c 0) ≤
      ((#(outputBottomGates c 0 ∩ E) * m +
        #(outputBottomGates c 0 \ E) * (2 * b) : ℕ) : ℝ) := by
  rcases m with _ | m
  · simp only [Nat.cast_zero, zero_mul]
    positivity
  choose σ μ s hsign hruns using fun j => exists_two_runs_of_signRank_le_two (f j) (hr j)
  let w k j t := inputWeight c.program k (andreevBlockVar b (m + 1) j (σ j t))
  let S k j t := if k ∈ E then (if w k j t ≤ 0 then μ j t else !(μ j t)) else s j k t
  have hS (k) (hk : k ∈ outputBottomGates c 0) (j t) :
      if S k j t = μ j t then w k j t ≤ 0 else 0 ≤ w k j t := by
    by_cases he : k ∈ E
    · by_cases hw : w k j t ≤ 0
      · simp [S, he, hw]
      · simpa [S, he, hw] using le_of_not_ge hw
    · simpa only [S, he, ↓reduceIte, hsign, w] using hf k hk he j (σ j t)
  refine (mul_andreevCubeSplitBound_le_of_signRuns c hd hcomp σ μ S hS).trans
    (Nat.cast_le.mpr ?_)
  refine (sum_le_sum (g := fun k => if k ∈ E then m + 1 else 2 * b) fun k _ => ?_).trans_eq (by
    rw [sum_ite, sum_const, sum_const, filter_mem_eq_inter, filter_notMem_eq_sdiff,
      smul_eq_mul, smul_eq_mul])
  by_cases he : k ∈ E
  · simpa only [he, ↓reduceIte] using min_le_left (m + 1) _
  · simp only [he, ↓reduceIte]
    exact (min_le_right _ _).trans ((sum_le_sum fun j _ => by
      simpa only [S, he, ↓reduceIte] using hruns j k).trans_eq (by simp [mul_comm]))

/-- **Explicit sign-rank-two bound.** With no exceptions, sign-rank at most two per block
loses a factor of two in the explicit sign-coherent gate bound. In particular at balance
`b m = N = 2 ^ b` the lower bound is `N (N - 3 b - 1) / (6 b ^ 3)`. -/
theorem min_le_card_outputBottomGates_of_signRank_le_two
    (c : Circuit signature (2 ^ b + b * m) 1)
    (hd : c.depth ≤ 2) (hcomp : c.Computes interpretation (single (andreev b m)))
    (f : Fin b → Fin c.size → Fin m → Bool)
    (hr : ∀ j, signRank (f j) ≤ 2)
    (hf : ∀ k ∈ outputBottomGates c 0, ∀ j t, if f j k t then
      inputWeight c.program k (andreevBlockVar b m j t) ≤ 0
      else 0 ≤ inputWeight c.program k (andreevBlockVar b m j t)) :
    min (((2 : ℝ) ^ b) ^ 2) ((m : ℝ) * ((2 : ℝ) ^ b - 3 * b - 1) /
      (6 * (b : ℝ) ^ 2)) ≤ #(outputBottomGates c 0) := by
  have h := mul_andreevCubeSplitBound_le_of_signRank_le_two c hd hcomp ∅ f hr
    (fun k hk _ => hf k hk)
  have h' : (m : ℝ) * andreevCubeSplitBound b #(outputBottomGates c 0) ≤
      (2 : ℝ) * b * #(outputBottomGates c 0) := by
    simpa only [inter_empty, card_empty, zero_mul, zero_add, sdiff_empty, Nat.cast_mul,
      Nat.cast_ofNat, mul_comm (#(outputBottomGates c 0) : ℝ)] using h
  simpa only [show (3 : ℝ) * 2 = 6 by norm_num] using
    min_le_of_mul_andreevCubeSplitBound_le (by norm_num : (0 : ℝ) < 2) h'

-- At b = 16 and m = 4096, the bound forces at least 174632 bottom gates.
private example : min (((2 : ℝ) ^ 16) ^ 2) ((4096 : ℝ) * (2 ^ 16 - 3 * 16 - 1) /
    (6 * 16 ^ 2)) = 174632 := by norm_num

/-! ### Theorem 13 for `depthTwoInputs` circuits -/

/-- **Theorem 13 for `depthTwoInputs`**: if a depth-two circuit `depthTwoInputs bottom args u v θ`
with `G` bottom gates computes `andreev b m` and every bottom gate is sign-coherent on the address
blocks, then `m ^ b D₀ ≤ (m ^ b - (m - 1) ^ b) G` with `D₀ = andreevCubeSplitBound b G`. -/
theorem pow_mul_andreevCubeSplitBound_le_of_depthTwoInputs {G : ℕ} (bottom : Fin G → Op)
    (args : ∀ j, Fin (bottom j).arity → Fin (2 ^ b + b * m)) (u : Fin G → ℝ)
    (v : Fin (2 ^ b + b * m) → ℝ) (θ : ℝ)
    (hcomp : (depthTwoInputs bottom args u v θ).Computes interpretation (single (andreev b m)))
    (hcoh : ∀ j, IsSignCoherent (andreevBlockVar b m) (argWeight (bottom j) (args j))) :
    (m : ℝ) ^ b * andreevCubeSplitBound b G ≤ ((m ^ b - (m - 1) ^ b : ℕ) : ℝ) * G := by
  set c := depthTwoInputs bottom args u v θ
  obtain ⟨top, htop⟩ : ∃ top, c.outputs 0 = .gate top := ⟨_, rfl⟩
  have hB : #(outputBottomGates c 0) ≤ G :=
    Nat.lt_succ_iff.mp ((card_outputBottomGates_lt_size htop).trans_eq (size_depthTwoInputs ..))
  have hmain := pow_mul_andreevCubeSplitBound_le c (depth_depthTwoInputs_le ..) hcomp
    fun k hk => isSignCoherent_inputWeight_depthTwoInputs bottom args u v θ hcoh htop
      (by rwa [outputBottomGates_of_gate htop] at hk)
  calc (m : ℝ) ^ b * andreevCubeSplitBound b G
      ≤ (m : ℝ) ^ b * andreevCubeSplitBound b #(outputBottomGates c 0) :=
        mul_le_mul_of_nonneg_left (andreevCubeSplitBound_anti b hB) (by positivity)
    _ ≤ ((m ^ b - (m - 1) ^ b : ℕ) : ℝ) * #(outputBottomGates c 0) := hmain
    _ ≤ ((m ^ b - (m - 1) ^ b : ℕ) : ℝ) * G :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hB) (Nat.cast_nonneg _)

/-- **Theorem 13 for `depthTwoInputs`, balanced form**: if `b m = N = 2 ^ b`, a sign-coherent
`depthTwoInputs` circuit computing `andreev b m` has `G ≥ N (N - 3 b - 1) / (3 b ^ 3)` bottom
gates. -/
theorem le_of_balanced_of_depthTwoInputs {G : ℕ} (bottom : Fin G → Op)
    (args : ∀ j, Fin (bottom j).arity → Fin (2 ^ b + b * m)) (u : Fin G → ℝ)
    (v : Fin (2 ^ b + b * m) → ℝ) (θ : ℝ)
    (hcomp : (depthTwoInputs bottom args u v θ).Computes interpretation (single (andreev b m)))
    (hcoh : ∀ j, IsSignCoherent (andreevBlockVar b m) (argWeight (bottom j) (args j)))
    (hbal : b * m = 2 ^ b) :
    (2 : ℝ) ^ b * ((2 : ℝ) ^ b - 3 * b - 1) / (3 * (b : ℝ) ^ 3) ≤ G := by
  set c := depthTwoInputs bottom args u v θ
  obtain ⟨top, htop⟩ : ∃ top, c.outputs 0 = .gate top := ⟨_, rfl⟩
  have hB : #(outputBottomGates c 0) ≤ G :=
    Nat.lt_succ_iff.mp ((card_outputBottomGates_lt_size htop).trans_eq (size_depthTwoInputs ..))
  exact (le_card_outputBottomGates_of_balanced c (depth_depthTwoInputs_le ..) hcomp
    (fun k hk => isSignCoherent_inputWeight_depthTwoInputs bottom args u v θ hcoh htop
      (by rwa [outputBottomGates_of_gate htop] at hk)) hbal).trans (Nat.cast_le.mpr hB)

end Cslib.Circuits.Boolean.WeightedThreshold
