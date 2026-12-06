/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Monotone.KarchmerWigderson
public import CslibFrontier.Computability.Pebbling.Search
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Computability.Circuit.Balanced
import CslibFrontier.Computability.Circuit.Monotone.Spira
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.Circuit.Unfolding
import CslibFrontier.Computability.Communication.Discrepancy
import CslibFrontier.Computability.Communication.Lifting.BitStringLifting
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifted monotone pyramid generation: linear circuits vs. polynomial depth

This module defines the monotone pyramid generation function `pyramidPebbleFn h b` on
`pyramidInputSize h b = pyramidVertexCount h * 8 ^ b + 2 ^ b` Boolean inputs (a lifted pebbling
generation function on the height-`h` pyramid `pyramid h` with alphabet `BitString b` of size
`2 ^ b`) and proves matching upper and lower bounds.

**Proof route and attribution.** [RazMcKenzie1999] (Combinatorica 19(3):403–435; exact theorem/page
locators unverified against the journal PDF) separates the monotone `NC` hierarchy (`i ≥ 1`) via
`DART`/`Gen` games with an index-style gadget, and [GoosPitassiWatson2018] (Theorem 3) gives a
clean index-gadget deterministic lifting theorem. This formalization instead lifts
`PebblingSearch (pyramid h)` with the inner-product modulo two low-discrepancy gadget
(`discrepancy_dotProduct_sq_mul_two_pow_le`) via `BitStringLifting`
(`exists_decisionTree_bitString`, following the low-discrepancy lifting framework of
[ChattopadhyayFilmusKorothMeirPitassi2021], arXiv:1904.13056v4, Lemma 3.9 and Section 4.1; exact
main-theorem locator unverified), combined with the monotone Karchmer–Wigderson game
[KarchmerWigderson1990] (`CslibFrontier/Computability/Circuit/Monotone/KarchmerWigderson.lean`),
Cook's pyramid pebbling lower bound ([Cook1974], locator unverified; [Nordstrom2015Survey],
Definition 4.5 and Theorem 4.8), and monotone Spira balancing
(`Cslib.Circuits.Monotone.eformulaDepth_le_four_mul_clog`):

1. **Monotonicity and explicit linear-size monotone circuit upper bound**
   (`monotone_pyramidPebbleFn`, `exists_monotoneCircuit_pyramidPebbleFn`): `pyramidPebbleFn h b`
   is monotone and computed by an explicit monotone circuit composed from `Circuit.balanced`,
   `Circuit.pi`, `Circuit.oneGate`, `Circuit.comp`, `Circuit.append`, and `Circuit.wiring` with at
   most `3 * pyramidInputSize h b` gates and depth at most `(2 * h + 1) * (b + 1)`.
2. **Unconditional monotone KW, formula-depth, and circuit-depth lower bounds**
   (`le_mul_depth_of_solves_exceedsAt_pyramidPebbleFn`, `le_mul_eformulaDepth_pyramidPebbleFn`,
   `le_mul_depth_of_computes_pyramidPebbleFn`): whenever `1 ≤ h` and
   `pyramidVertexCount h ^ 2048 ≤ 2 ^ b`, every monotone circuit `C` of arbitrary size computing
   `pyramidPebbleFn h b` satisfies `(h + 1) * b ≤ 768 * C.depth`.
3. **Exponential monotone formula leaf-size lower bound**
   (`two_pow_lt_leafSize_pyramidPebbleFn`): every monotone formula `F` computing
   `pyramidPebbleFn h b` satisfies `2 ^ ((h + 1) * b / 3072 - 1) < F.leafSize`.

## Main definitions

* `Cslib.Circuits.Monotone.pyramidVertexCount`: number of vertices `(h + 1) * (h + 2) / 2` in
  `pyramid h`.
* `Cslib.Circuits.Monotone.pyramidVertexIndex`: closed-form top-down triangular vertex index.
* `Cslib.Circuits.Monotone.PyramidInput`: input coordinates of the pyramid generation function.
* `Cslib.Circuits.Monotone.pyramidInputSize`: `pyramidVertexCount h * 8 ^ b + 2 ^ b`.
* `Cslib.Circuits.Monotone.pyramidInputEquiv`: computable bijection between `PyramidInput h b` and
  `Fin (pyramidInputSize h b)`.
* `Cslib.Circuits.Monotone.pyramidReachable`, `Cslib.Circuits.Monotone.pyramidEval`,
  `Cslib.Circuits.Monotone.pyramidPebbleFn`: the monotone pyramid generation Boolean function.

## Main results

* `Cslib.Circuits.Monotone.monotone_pyramidPebbleFn`: monotonicity of `pyramidPebbleFn h b`.
* `Cslib.Circuits.Monotone.exists_monotoneCircuit_pyramidPebbleFn`: explicit monotone circuit of
  size `≤ 3 * pyramidInputSize h b` and depth `≤ (2 * h + 1) * (b + 1)`.
* `Cslib.Circuits.Monotone.le_mul_depth_of_solves_exceedsAt_pyramidPebbleFn`:
  `(h + 1) * b ≤ 768 * p.depth` for every monotone KW protocol `p`.
* `Cslib.Circuits.Monotone.le_mul_eformulaDepth_pyramidPebbleFn`,
  `Cslib.Circuits.Monotone.le_mul_depth_of_computes_pyramidPebbleFn`: unconditional monotone
  formula- and circuit-depth lower bounds (valid for circuits of unbounded size).
* `Cslib.Circuits.Monotone.two_pow_lt_leafSize_pyramidPebbleFn`: exponential monotone formula
  leaf-size lower bound for `pyramidPebbleFn h b`.

## References

* [S. A. Cook, *An observation on time-storage trade off*][Cook1974] (locator unverified)
* [J. Nordström, *New wine into old wineskins*][Nordstrom2015Survey], Definition 4.5 and
  Theorem 4.8
* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*][KarchmerWigderson1990], SIAM J. Discrete Math. 3(2):255–265
* [R. Raz and P. McKenzie, *Separation of the Monotone NC Hierarchy*][RazMcKenzie1999] (locator
  unverified)
* [M. Göös, T. Pitassi, and T. Watson, *Deterministic Communication vs. Partition
  Number*][GoosPitassiWatson2018], Theorem 3
* [A. Chattopadhyay, Y. Filmus, S. Koroth, O. Meir, and T. Pitassi, *Query-to-Communication Lifting
  Using Low-Discrepancy Gadgets*][ChattopadhyayFilmusKorothMeirPitassi2021], arXiv:1904.13056v4,
  Lemma 3.9 and Section 4.1 (main theorem locator unverified)
-/

public section

namespace Cslib.Circuits.Monotone

open Cslib.BitString Cslib.Pebbling Cslib.Communication Cslib.Communication.Lifting
open Cslib.Probability Finset

/-! ## Pyramid vertex enumeration and input coordinates -/

/-- Number of vertices in the pyramid `Π_h` of height `h`. -/
@[expose] def pyramidVertexCount (h : ℕ) : ℕ :=
  (h + 1) * (h + 2) / 2

/-- Every pyramid of height at least `1` has at least `3` vertices. -/
theorem three_le_pyramidVertexCount {h : ℕ} (hh : 1 ≤ h) : 3 ≤ pyramidVertexCount h := by
  simp only [pyramidVertexCount]
  have hmul : 6 ≤ (h + 1) * (h + 2) := by nlinarith
  omega

private theorem tri_succ (r : ℕ) : (r + 1) * (r + 2) / 2 = r * (r + 1) / 2 + (r + 1) := by
  obtain ⟨q, hq⟩ := (Nat.even_mul_succ_self r).two_dvd
  have h1 : (r + 1) * (r + 2) = 2 * (q + (r + 1)) := by linarith
  omega

private theorem tri_mono {a b : ℕ} (hab : a ≤ b) : a * (a + 1) / 2 ≤ b * (b + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul hab (by omega))

private theorem sum_sub_eq_pyramidVertexCount (h : ℕ) :
    (∑ k : Fin (h + 1), (h + 1 - k.val)) = pyramidVertexCount h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih,
      pyramidVertexCount]
    rw [tri_succ (h + 1), add_comm]

/-- Closed-form top-down triangular index of a pyramid vertex `v`:
`(h - v.level) * (h - v.level + 1) / 2 + v.pos`. -/
@[expose] def pyramidVertexIndex (h : ℕ) (v : PyramidVertex h) : ℕ :=
  (h - v.level) * (h - v.level + 1) / 2 + v.pos

private theorem pyramidVertexIndex_lt (h : ℕ) (v : PyramidVertex h) :
    pyramidVertexIndex h v < pyramidVertexCount h := by
  set r := h - v.level
  have hpos : v.pos ≤ r := by have := v.le; omega
  have hr : r ≤ h := Nat.sub_le h v.level
  calc pyramidVertexIndex h v
      = r * (r + 1) / 2 + v.pos := rfl
    _ < r * (r + 1) / 2 + (r + 1) := by omega
    _ = (r + 1) * (r + 2) / 2 := (tri_succ r).symm
    _ ≤ (h + 1) * (h + 2) / 2 := tri_mono (by omega)

private theorem pyramidVertexIndex_injective (h : ℕ) :
    Function.Injective (pyramidVertexIndex h) := by
  intro v₁ v₂ heq
  set r₁ := h - v₁.level
  set r₂ := h - v₂.level
  have hp₁ : v₁.pos ≤ r₁ := by have := v₁.le; omega
  have hp₂ : v₂.pos ≤ r₂ := by have := v₂.le; omega
  have hlt_absurd : ∀ {a b p q : ℕ}, p ≤ a → a < b →
      a * (a + 1) / 2 + p ≠ b * (b + 1) / 2 + q := fun {a b p q} hp hab => by
    have h1 := tri_succ a
    have h2 : (a + 1) * (a + 2) / 2 ≤ b * (b + 1) / 2 := tri_mono hab
    omega
  have hr_eq : r₁ = r₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_absurd hp₁ hlt heq
    · exact hlt_absurd hp₂ hgt heq.symm
  have hpos_eq : v₁.pos = v₂.pos := by
    change r₁ * (r₁ + 1) / 2 + v₁.pos = r₂ * (r₂ + 1) / 2 + v₂.pos at heq
    rw [hr_eq] at heq
    omega
  have hlvl_eq : v₁.level = v₂.level := by
    have := v₁.le
    have := v₂.le
    omega
  exact PyramidVertex.ext hlvl_eq hpos_eq

/-- Explicit computable bijection between `PyramidVertex h` and `Fin (pyramidVertexCount h)`
ordered top-down by `pyramidVertexIndex`. -/
private def pyramidVertexEquiv (h : ℕ) : PyramidVertex h ≃ Fin (pyramidVertexCount h) where
  toFun v := ⟨pyramidVertexIndex h v, pyramidVertexIndex_lt h v⟩
  invFun m :=
    let r := Nat.findGreatest (fun r => r * (r + 1) / 2 ≤ m.val) h
    ⟨h - r, m.val - r * (r + 1) / 2, by
      have hr_le : r ≤ h := Nat.findGreatest_le h
      have hr_tri : r * (r + 1) / 2 ≤ m.val :=
        Nat.findGreatest_spec (P := fun r => r * (r + 1) / 2 ≤ m.val) (Nat.zero_le h)
          (Nat.zero_le m.val)
      have hr_lt : m.val < (r + 1) * (r + 2) / 2 := by
        by_cases hrh : r = h
        · simpa only [hrh, pyramidVertexCount] using m.isLt
        · exact Nat.lt_of_not_ge <|
            Nat.findGreatest_is_greatest (P := fun r => r * (r + 1) / 2 ≤ m.val)
              (n := h) (show r < r + 1 by omega) (by omega)
      have hsucc := tri_succ r
      omega⟩
  left_inv v := by
    refine pyramidVertexIndex_injective h ?_
    set m : Fin (pyramidVertexCount h) := ⟨pyramidVertexIndex h v, pyramidVertexIndex_lt h v⟩
    set r := Nat.findGreatest (fun r => r * (r + 1) / 2 ≤ m.val) h
    have hr_le : r ≤ h := Nat.findGreatest_le h
    have hr_tri : r * (r + 1) / 2 ≤ m.val :=
      Nat.findGreatest_spec (P := fun r => r * (r + 1) / 2 ≤ m.val) (Nat.zero_le h)
        (Nat.zero_le m.val)
    change (h - (h - r)) * (h - (h - r) + 1) / 2 + (m.val - r * (r + 1) / 2) = m.val
    rw [Nat.sub_sub_self hr_le]
    omega
  right_inv m := by
    apply Fin.ext
    set r := Nat.findGreatest (fun r => r * (r + 1) / 2 ≤ m.val) h
    have hr_le : r ≤ h := Nat.findGreatest_le h
    have hr_tri : r * (r + 1) / 2 ≤ m.val :=
      Nat.findGreatest_spec (P := fun r => r * (r + 1) / 2 ≤ m.val) (Nat.zero_le h)
        (Nat.zero_le m.val)
    change (h - (h - r)) * (h - (h - r) + 1) / 2 + (m.val - r * (r + 1) / 2) = m.val
    rw [Nat.sub_sub_self hr_le]
    omega

/-- Underlying natural index of a pyramid vertex under `pyramidVertexEquiv`. -/
private theorem val_pyramidVertexEquiv (h : ℕ) (v : PyramidVertex h) :
    (pyramidVertexEquiv h v).val = pyramidVertexIndex h v := by
  rw [pyramidVertexEquiv]
  rfl

/-- Input coordinates of the monotone pyramid generation function `pyramidPebbleFn h b`. -/
inductive PyramidInput (h b : ℕ) : Type where
  /-- Local consistency bit for vertex `v` and label triple `(a₁, a₂, a)`. -/
  | node (v : PyramidVertex h) (a₁ a₂ a : BitString b)
  /-- Sink acceptance bit for label `a` at `PyramidVertex.top h`. -/
  | sink (a : BitString b)
  deriving DecidableEq

/-- The underlying vertex of `pyramid h` associated with an input coordinate. -/
private def PyramidInput.vertex {h b : ℕ} : PyramidInput h b → PyramidVertex h
  | .node v _ _ _ => v
  | .sink _ => PyramidVertex.top h

/-- Number of Boolean inputs of `pyramidPebbleFn h b`. -/
@[expose] def pyramidInputSize (h b : ℕ) : ℕ :=
  pyramidVertexCount h * 8 ^ b + 2 ^ b

theorem pyramidInputSize_pos (h b : ℕ) : 0 < pyramidInputSize h b := by
  have : 0 < 2 ^ b := Nat.two_pow_pos b
  simp only [pyramidInputSize]
  omega

private instance instNeZeroPyramidInputSize (h b : ℕ) : NeZero (pyramidInputSize h b) :=
  ⟨(pyramidInputSize_pos h b).ne'⟩

private def pyramidInputSumEquiv (h b : ℕ) :
    PyramidInput h b ≃
      (PyramidVertex h × BitString b × BitString b × BitString b) ⊕ BitString b where
  toFun
    | .node v a₁ a₂ a => .inl (v, a₁, a₂, a)
    | .sink a => .inr a
  invFun
    | .inl (v, a₁, a₂, a) => .node v a₁ a₂ a
    | .inr a => .sink a
  left_inv c := by cases c <;> rfl
  right_inv c := by rcases c with ⟨v, a₁, a₂, a⟩ | a <;> rfl

/-- Explicit computable bijection between `PyramidInput h b` and `Fin (pyramidInputSize h b)`. -/
def pyramidInputEquiv (h b : ℕ) : PyramidInput h b ≃ Fin (pyramidInputSize h b) :=
  let eTriple : (BitString b × BitString b × BitString b) ≃ Fin (8 ^ b) :=
    ((Equiv.prodCongr (BitString.equivFin b)
      ((Equiv.prodCongr (BitString.equivFin b) (BitString.equivFin b)).trans
        finProdFinEquiv)).trans finProdFinEquiv).trans
      (finCongr (by rw [← mul_pow, ← mul_pow]; rfl))
  let eNode : (PyramidVertex h × BitString b × BitString b × BitString b) ≃
      Fin (pyramidVertexCount h * 8 ^ b) :=
    (Equiv.prodCongr (pyramidVertexEquiv h) eTriple).trans finProdFinEquiv
  (pyramidInputSumEquiv h b).trans
    ((Equiv.sumCongr eNode (BitString.equivFin b)).trans finSumFinEquiv)

/-- Underlying natural index of a `.node` coordinate under `pyramidInputEquiv`. -/
@[simp] theorem val_pyramidInputEquiv_node (h b : ℕ) (v : PyramidVertex h)
    (a₁ a₂ a : BitString b) :
    (pyramidInputEquiv h b (.node v a₁ a₂ a)).val =
      pyramidVertexIndex h v * 8 ^ b +
        ((BitString.equivFin b a₁).val * (2 ^ b * 2 ^ b) +
          ((BitString.equivFin b a₂).val * 2 ^ b + (BitString.equivFin b a).val)) := by
  change (((BitString.equivFin b a).val + 2 ^ b * (BitString.equivFin b a₂).val) +
      (2 ^ b * 2 ^ b) * (BitString.equivFin b a₁).val) +
    8 ^ b * (pyramidVertexEquiv h v).val = _
  rw [val_pyramidVertexEquiv]
  ring

/-- Underlying natural index of a `.sink` coordinate under `pyramidInputEquiv`. -/
@[simp] theorem val_pyramidInputEquiv_sink (h b : ℕ) (a : BitString b) :
    (pyramidInputEquiv h b (.sink a)).val =
      pyramidVertexCount h * 8 ^ b + (BitString.equivFin b a).val := by
  change pyramidVertexCount h * 8 ^ b + (BitString.equivFin b a).val = _
  rfl

/-! ## The monotone pyramid generation function -/

/-- Bottom-up monotone reachability predicate on `pyramid h` with label alphabet `BitString b`:
`pyramidReachable h b w k j hj a` holds iff label `a` can be generated at vertex `⟨k, j, hj⟩`. -/
@[expose] def pyramidReachable (h b : ℕ) (w : PyramidInput h b → Bool) :
    (k j : ℕ) → k + j ≤ h → BitString b → Bool
  | 0, j, hj, a => w (.node ⟨0, j, hj⟩ (fun _ => false) (fun _ => false) a)
  | k + 1, j, hj, a =>
    decide (∃ a₁ a₂ : BitString b,
      pyramidReachable h b w k j (by omega) a₁ = true ∧
      pyramidReachable h b w k (j + 1) (by omega) a₂ = true ∧
      w (.node ⟨k + 1, j, hj⟩ a₁ a₂ a) = true)

/-- Unindexed evaluation of the monotone pyramid generation function. -/
@[expose] def pyramidEval (h b : ℕ) (w : PyramidInput h b → Bool) : Bool :=
  decide (∃ a : BitString b,
    pyramidReachable h b w h 0 (by omega) a = true ∧ w (.sink a) = true)

/-- **The monotone pyramid generation function** (`Gen` on `Π_h` with `2 ^ b` labels per vertex),
indexed on `BitString (pyramidInputSize h b)`. -/
def pyramidPebbleFn (h b : ℕ) : BooleanFunction (pyramidInputSize h b) :=
  fun w => pyramidEval h b (w ∘ pyramidInputEquiv h b)

/-- Interface unfolding for `pyramidPebbleFn`. -/
@[simp] theorem pyramidPebbleFn_apply (h b : ℕ) (w : BitString (pyramidInputSize h b)) :
    pyramidPebbleFn h b w = pyramidEval h b (w ∘ pyramidInputEquiv h b) := by
  rfl

private theorem pyramidReachable_mono {h b : ℕ} {w w' : PyramidInput h b → Bool} (hww : w ≤ w') :
    ∀ (k j : ℕ) (hj : k + j ≤ h) (a : BitString b),
      pyramidReachable h b w k j hj a = true → pyramidReachable h b w' k j hj a = true
  | 0, j, hj, a, ha => Bool.eq_true_of_true_le (ha ▸ hww _)
  | k + 1, j, hj, a, ha => by
    simp only [pyramidReachable, decide_eq_true_eq] at ha ⊢
    obtain ⟨a₁, a₂, h₁, h₂, hw⟩ := ha
    exact ⟨a₁, a₂,
      pyramidReachable_mono hww k j (by omega) a₁ h₁,
      pyramidReachable_mono hww k (j + 1) (by omega) a₂ h₂,
      Bool.eq_true_of_true_le (hw ▸ hww _)⟩

/-- `pyramidPebbleFn h b` is monotone for all `h` and `b`. -/
theorem monotone_pyramidPebbleFn (h b : ℕ) : Monotone (pyramidPebbleFn h b) := by
  intro w w' hww
  by_cases h1 : pyramidPebbleFn h b w = true
  · have hww' : w ∘ pyramidInputEquiv h b ≤ w' ∘ pyramidInputEquiv h b := fun c => hww _
    have h1' : ∃ a : BitString b,
        pyramidReachable h b (w ∘ pyramidInputEquiv h b) h 0 (by omega) a = true ∧
        w (pyramidInputEquiv h b (.sink a)) = true := by
      simpa only [pyramidPebbleFn, pyramidEval, decide_eq_true_eq, Function.comp_apply] using h1
    obtain ⟨a, hr, hs⟩ := h1'
    have h2 : pyramidPebbleFn h b w' = true := by
      simp only [pyramidPebbleFn, pyramidEval, decide_eq_true_eq]
      exact ⟨a, pyramidReachable_mono hww' h 0 (by omega) a hr,
        Bool.eq_true_of_true_le (hs ▸ hww _)⟩
    rw [h1, h2]
  · rw [Bool.eq_false_iff.2 h1]
    exact Bool.false_le _

/-! ## Planted yes/no instances and monotone KW reduction -/

/-- Alice's planted yes-instance encoding a vertex labeling `x : PyramidVertex h → BitString b`. -/
private def pyramidAliceInput (h b : ℕ) (x : PyramidVertex h → BitString b) :
    PyramidInput h b → Bool
  | .node v a₁ a₂ a =>
    match hv : v.level with
    | 0 => decide (a₁ = (fun _ => false) ∧ a₂ = (fun _ => false) ∧ a = x v)
    | k + 1 =>
      decide (a₁ = x ⟨k, v.pos, by have := v.le; omega⟩ ∧
        a₂ = x ⟨k, v.pos + 1, by have := v.le; omega⟩ ∧
        a = x v)
  | .sink a => decide (a = x (PyramidVertex.top h))

/-- Bob's planted no-instance encoding `y : PyramidVertex h → BitString b` relative to a gadget
`g : BitString b → BitString b → Bool`. A coordinate is `false` exactly when the induced local
Boolean labeling falsifies the corresponding pebbling clause. -/
private def pyramidBobInput (h b : ℕ) (g : BitString b → BitString b → Bool)
    (y : PyramidVertex h → BitString b) : PyramidInput h b → Bool
  | .node v a₁ a₂ a =>
    match hv : v.level with
    | 0 => g a (y v)
    | k + 1 =>
      !(g a₁ (y ⟨k, v.pos, by have := v.le; omega⟩) &&
        g a₂ (y ⟨k, v.pos + 1, by have := v.le; omega⟩)) || g a (y v)
  | .sink a => !(g a (y (PyramidVertex.top h)))

private theorem pyramidReachable_aliceInput (h b : ℕ) (x : PyramidVertex h → BitString b) :
    ∀ (k j : ℕ) (hj : k + j ≤ h),
      pyramidReachable h b (pyramidAliceInput h b x) k j hj (x ⟨k, j, hj⟩) = true
  | 0, j, hj => by
    simp only [pyramidReachable, pyramidAliceInput, and_self, decide_true]
  | k + 1, j, hj => by
    simp only [pyramidReachable, decide_eq_true_eq]
    refine ⟨x ⟨k, j, by omega⟩, x ⟨k, j + 1, by omega⟩,
      pyramidReachable_aliceInput h b x k j (by omega),
      pyramidReachable_aliceInput h b x k (j + 1) (by omega), ?_⟩
    simp only [pyramidAliceInput, and_self, decide_true]

/-- Every Alice input evaluates to `true` under `pyramidEval h b`. -/
private theorem pyramidEval_aliceInput (h b : ℕ) (x : PyramidVertex h → BitString b) :
    pyramidEval h b (pyramidAliceInput h b x) = true := by
  simp only [pyramidEval, decide_eq_true_eq]
  exact ⟨x (PyramidVertex.top h),
    pyramidReachable_aliceInput h b x h 0 (by omega),
    by simp only [pyramidAliceInput, decide_true]⟩

private theorem gadget_true_of_pyramidReachable_bobInput (h b : ℕ)
    (g : BitString b → BitString b → Bool) (y : PyramidVertex h → BitString b) :
    ∀ (k j : ℕ) (hj : k + j ≤ h) (a : BitString b),
      pyramidReachable h b (pyramidBobInput h b g y) k j hj a = true →
      g a (y ⟨k, j, hj⟩) = true
  | 0, j, hj, a, ha => by
    simpa only [pyramidReachable, pyramidBobInput] using ha
  | k + 1, j, hj, a, ha => by
    simp only [pyramidReachable, decide_eq_true_eq] at ha
    obtain ⟨a₁, a₂, h₁, h₂, hnode⟩ := ha
    have hg₁ := gadget_true_of_pyramidReachable_bobInput h b g y k j (by omega) a₁ h₁
    have hg₂ := gadget_true_of_pyramidReachable_bobInput h b g y k (j + 1) (by omega) a₂ h₂
    simp only [pyramidBobInput, hg₁, hg₂, Bool.and_self, Bool.not_true, Bool.false_or] at hnode
    exact hnode

/-- Every Bob input evaluates to `false` under `pyramidEval h b`, regardless of the gadget `g`. -/
private theorem pyramidEval_bobInput (h b : ℕ) (g : BitString b → BitString b → Bool)
    (y : PyramidVertex h → BitString b) :
    pyramidEval h b (pyramidBobInput h b g y) = false := by
  rw [Bool.eq_false_iff]
  intro htrue
  simp only [pyramidEval, decide_eq_true_eq] at htrue
  obtain ⟨a, hr, hs⟩ := htrue
  have htop := gadget_true_of_pyramidReachable_bobInput h b g y h 0 (by omega) a hr
  simp only [pyramidBobInput] at hs
  change g a (y (PyramidVertex.top h)) = true at htop
  rw [htop] at hs
  cases hs

/-- Any coordinate witnessing `ExceedsAt` between `pyramidAliceInput` and `pyramidBobInput` yields
a valid answer to `PebblingSearch (pyramid h) (PyramidVertex.top h)` on the composed assignment
`fun v => g (x v) (y v)`. -/
private theorem pebblingSearch_of_exceedsAt {h b : ℕ} {g : BitString b → BitString b → Bool}
    {x y : PyramidVertex h → BitString b} {c : PyramidInput h b}
    (ha : pyramidAliceInput h b x c = true) (hb : pyramidBobInput h b g y c = false) :
    PebblingSearch (pyramid h) (PyramidVertex.top h) (fun v => g (x v) (y v)) c.vertex := by
  cases c with
  | sink a =>
    simp only [pyramidAliceInput, decide_eq_true_eq] at ha
    subst ha
    simp only [pyramidBobInput, Bool.not_eq_false'] at hb
    exact Or.inl ⟨rfl, hb⟩
  | node v a₁ a₂ a =>
    obtain ⟨k, j, hkj⟩ := v
    cases k with
    | zero =>
      simp only [pyramidAliceInput, decide_eq_true_eq] at ha
      obtain ⟨-, -, rfl⟩ := ha
      simp only [pyramidBobInput] at hb
      refine Or.inr ⟨hb, fun u huv => ?_⟩
      rw [pyramid_adj] at huv
      change 0 = u.level + 1 ∧ _ at huv
      omega
    | succ k =>
      simp only [pyramidAliceInput, decide_eq_true_eq] at ha
      obtain ⟨rfl, rfl, rfl⟩ := ha
      simp only [pyramidBobInput, Bool.or_eq_false_iff, Bool.not_eq_false',
        Bool.and_eq_true] at hb
      refine Or.inr ⟨hb.2, fun u huv => ?_⟩
      rw [pyramid_adj] at huv
      change k + 1 = u.level + 1 ∧ (u.pos = j ∨ u.pos = j + 1) at huv
      obtain ⟨hlvl, hpos | hpos⟩ := huv
      · have heq : u = ⟨k, j, by omega⟩ := PyramidVertex.ext (Nat.succ.inj hlvl.symm) hpos
        rw [heq]
        exact hb.1.1
      · have heq : u = ⟨k, j + 1, by omega⟩ := PyramidVertex.ext (Nat.succ.inj hlvl.symm) hpos
        rw [heq]
        exact hb.1.2

/-- A monotone KW protocol solving `ExceedsAt` for `pyramidPebbleFn h b` induces a deterministic
protocol of identical depth solving `PebblingSearch (pyramid h) (PyramidVertex.top h) ∘ g^n`. -/
private theorem solves_pebblingSearch_of_kwProtocol {h b : ℕ}
    (g : BitString b → BitString b → Bool)
    {p : KWProtocol (Fin (pyramidInputSize h b))}
    (hp : p.Solves ExceedsAt {w | pyramidPebbleFn h b w = true}
      {w | pyramidPebbleFn h b w = false}) :
    ∃ q : Protocol (Fin (pyramidVertexCount h) → BitString b)
        (Fin (pyramidVertexCount h) → BitString b) (PyramidVertex h),
      (∀ x y, PebblingSearch (pyramid h) (PyramidVertex.top h)
        (fun v => g (x (pyramidVertexEquiv h v)) (y (pyramidVertexEquiv h v)))
        (q.run x y)) ∧
      q.depth = p.depth := by
  let encA : (Fin (pyramidVertexCount h) → BitString b) → BitString (pyramidInputSize h b) :=
    fun x i =>
      pyramidAliceInput h b (x ∘ pyramidVertexEquiv h) ((pyramidInputEquiv h b).symm i)
  let encB : (Fin (pyramidVertexCount h) → BitString b) → BitString (pyramidInputSize h b) :=
    fun y i =>
      pyramidBobInput h b g (y ∘ pyramidVertexEquiv h) ((pyramidInputEquiv h b).symm i)
  refine ⟨(p.comap encA encB).map fun i => ((pyramidInputEquiv h b).symm i).vertex, ?_, ?_⟩
  · intro x y
    have hAx : pyramidPebbleFn h b (encA x) = true := by
      have hcomp : encA x ∘ pyramidInputEquiv h b =
          pyramidAliceInput h b (x ∘ pyramidVertexEquiv h) := by
        funext c
        simp only [Function.comp_apply, encA, Equiv.symm_apply_apply]
      rw [pyramidPebbleFn, hcomp]
      exact pyramidEval_aliceInput h b _
    have hBy : pyramidPebbleFn h b (encB y) = false := by
      have hcomp : encB y ∘ pyramidInputEquiv h b =
          pyramidBobInput h b g (y ∘ pyramidVertexEquiv h) := by
        funext c
        simp only [Function.comp_apply, encB, Equiv.symm_apply_apply]
      rw [pyramidPebbleFn, hcomp]
      exact pyramidEval_bobInput h b g _
    have hex := hp (encA x) hAx (encB y) hBy
    simp only [Protocol.run_map, Protocol.run_comap]
    exact pebblingSearch_of_exceedsAt hex.1 hex.2
  · simp only [Protocol.depth_map, Protocol.depth_comap]

/-! ## Discrepancy lifting lower bounds -/

private theorem discrepancy_dotProduct_le_rpow (b : ℕ) :
    discrepancy (PMF.uniformOfFintype (BitString b × BitString b))
      (fun x y : BitString b => x ⬝ᵥ y) ≤ ((2 : ℝ) ^ b) ^ (-(1 / 2 : ℝ)) := by
  have hsq := discrepancy_dotProduct_sq_mul_two_pow_le b
  have hd0 : 0 ≤ discrepancy (PMF.uniformOfFintype (BitString b × BitString b))
      (fun x y : BitString b => x ⬝ᵥ y) := discrepancy_nonneg
  have hrhs0 : 0 ≤ ((2 : ℝ) ^ b) ^ (-(1 / 2 : ℝ)) := by positivity
  have hrhs_sq : (((2 : ℝ) ^ b) ^ (-(1 / 2 : ℝ))) ^ 2 = ((2 : ℝ) ^ b)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_neg_one]
  refine (sq_le_sq₀ hd0 hrhs0).1 ?_
  rw [hrhs_sq, ← one_div, le_div_iff₀ (by positivity)]
  exact hsq

/-- **Monotone KW communication depth lower bound for `pyramidPebbleFn h b`**: whenever `1 ≤ h`
and `pyramidVertexCount h ^ 2048 ≤ 2 ^ b`, every monotone KW protocol solving `ExceedsAt` for
`pyramidPebbleFn h b` has depth at least `(h + 1) * b / 768`. -/
theorem le_mul_depth_of_solves_exceedsAt_pyramidPebbleFn {h b : ℕ}
    (hh : 1 ≤ h) (hb : pyramidVertexCount h ^ 2048 ≤ 2 ^ b)
    {p : KWProtocol (Fin (pyramidInputSize h b))}
    (hp : p.Solves ExceedsAt {w | pyramidPebbleFn h b w = true}
      {w | pyramidPebbleFn h b w = false}) :
    (h + 1) * b ≤ 768 * p.depth := by
  obtain ⟨q, hq, hqd⟩ := solves_pebblingSearch_of_kwProtocol (fun x y : BitString b => x ⬝ᵥ y) hp
  have hn2 : 2 ≤ pyramidVertexCount h :=
    le_trans (by decide : 2 ≤ 3) (three_le_pyramidVertexCount hh)
  let e : PyramidVertex h ≃ Fin (pyramidVertexCount h) := pyramidVertexEquiv h
  let R : (Fin (pyramidVertexCount h) → Bool) → PyramidVertex h → Prop :=
    fun z v => PebblingSearch (pyramid h) (PyramidVertex.top h) (z ∘ e) v
  obtain ⟨t, ht, hcost⟩ := exists_decisionTree_bitString (k := 1) (η := 1 / 2)
    le_rfl (by norm_num) hn2 (by simpa only [one_pow, mul_one] using hb)
    (fun x y : BitString b => x ⬝ᵥ y) (discrepancy_dotProduct_le_rpow b) R q hq
  let t' : DecisionTree (PyramidVertex h) (PyramidVertex h) :=
    t.mapQueries e.symm
  have ht' : ∀ z : PyramidVertex h → Bool,
      PebblingSearch (pyramid h) (PyramidVertex.top h) z (t'.eval z) := by
    intro z
    have h1 := ht (z ∘ e.symm)
    have hcomp : (z ∘ e.symm) ∘ e = z := by
      funext v
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    simpa only [t', DecisionTree.eval_mapQueries, R, hcomp] using h1
  have hdt : h + 1 ≤ t.depth := by
    have := le_depth_of_solves_pebblingSearch_pyramid (by omega : h ≠ 0) ht'
    simpa only [t', DecisionTree.depth_mapQueries] using this
  calc (h + 1) * b ≤ t.depth * b := Nat.mul_le_mul_right b hdt
    _ ≤ 768 * 1 * q.depth := hcost
    _ = 768 * p.depth := by rw [mul_one, hqd]

/-- **Unconditional monotone formula-depth lower bound for `pyramidPebbleFn h b`**. -/
theorem le_mul_eformulaDepth_pyramidPebbleFn {h b : ℕ}
    (hh : 1 ≤ h) (hb : pyramidVertexCount h ^ 2048 ≤ 2 ^ b) :
    (((h + 1) * b : ℕ) : ℕ∞) ≤ 768 * eformulaDepth (pyramidPebbleFn h b) := by
  rw [eformulaDepth_eq_ecomplexity]
  generalize he :
      Protocol.ecomplexity ExceedsAt {w | pyramidPebbleFn h b w = true}
        {w | pyramidPebbleFn h b w = false} = e
  induction e using ENat.recTopCoe with
  | top => simp
  | coe d =>
    obtain ⟨p, hp, hd⟩ := Protocol.ecomplexity_le_iff.1 he.le
    exact_mod_cast (le_mul_depth_of_solves_exceedsAt_pyramidPebbleFn hh hb hp).trans
      (Nat.mul_le_mul_left 768 hd)

/-- **Unconditional monotone circuit-depth lower bound for `pyramidPebbleFn h b`** (valid for
monotone circuits of arbitrary, even unbounded, size). -/
theorem le_mul_depth_of_computes_pyramidPebbleFn {h b : ℕ}
    (hh : 1 ≤ h) (hb : pyramidVertexCount h ^ 2048 ≤ 2 ^ b)
    (C : Circuit signature (pyramidInputSize h b) 1)
    (hC : C.Computes interpretation (single (pyramidPebbleFn h b))) :
    (h + 1) * b ≤ 768 * C.depth := by
  have hF : (C.toFormula 0).Computes interpretation (pyramidPebbleFn h b) := hC.toFormula 0
  obtain ⟨p, hp, hpd⟩ := exists_kwProtocol_of_computes hF
  have hle : (C.toFormula 0).depthWith binaryCost ≤ C.depth := by
    refine (C.depthWith_toFormula_le 0 binaryCost).trans ?_
    exact C.depthWith_le_depth fun op => by cases op <;> simp [binaryCost]
  exact (le_mul_depth_of_solves_exceedsAt_pyramidPebbleFn hh hb hp).trans
    (Nat.mul_le_mul_left 768 (hpd.trans hle))

/-! ## Exponential monotone formula leaf-size lower bound -/

/-- Logarithmic monotone formula leaf-size lower bound for `pyramidPebbleFn h b`. -/
private theorem le_mul_clog_leafSize_pyramidPebbleFn {h b : ℕ}
    (hh : 1 ≤ h) (hb : pyramidVertexCount h ^ 2048 ≤ 2 ^ b)
    {F : Formula signature (pyramidInputSize h b)}
    (hF : F.Computes interpretation (pyramidPebbleFn h b)) :
    (h + 1) * b ≤ 3072 * Nat.clog 2 F.leafSize := by
  have h1 := le_mul_eformulaDepth_pyramidPebbleFn hh hb
  have h2 := eformulaDepth_le_four_mul_clog hF
  have h3 : (((h + 1) * b : ℕ) : ℕ∞) ≤ 768 * ((4 * Nat.clog 2 F.leafSize : ℕ) : ℕ∞) := by
    refine h1.trans (mul_le_mul_right ?_ 768)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h2
  have hnat : (h + 1) * b ≤ 768 * (4 * Nat.clog 2 F.leafSize) := by exact_mod_cast h3
  omega

/-- **Exponential monotone formula leaf-size lower bound for `pyramidPebbleFn h b`**. -/
theorem two_pow_lt_leafSize_pyramidPebbleFn {h b : ℕ}
    (hh : 1 ≤ h) (hb : pyramidVertexCount h ^ 2048 ≤ 2 ^ b)
    {F : Formula signature (pyramidInputSize h b)}
    (hF : F.Computes interpretation (pyramidPebbleFn h b)) :
    2 ^ ((h + 1) * b / 3072 - 1) < F.leafSize := by
  have hclog := le_mul_clog_leafSize_pyramidPebbleFn hh hb hF
  have hb_pos : 1 ≤ b := by
    have h3 : 3 ≤ pyramidVertexCount h := three_le_pyramidVertexCount hh
    by_contra hb0
    have hbeq : b = 0 := by omega
    subst hbeq
    have hlt_gen : ∀ e : ℕ, e ≠ 0 → (1 : ℕ) < pyramidVertexCount h ^ e :=
      fun e he => Nat.one_lt_pow he (by omega)
    have hlt : (1 : ℕ) < pyramidVertexCount h ^ 2048 := hlt_gen 2048 (Nat.succ_ne_zero 2047)
    rw [pow_zero] at hb
    exact absurd hb (not_le_of_gt hlt)
  have hpos : 0 < (h + 1) * b := Nat.mul_pos (by omega) hb_pos
  have hclog_pos : 1 ≤ Nat.clog 2 F.leafSize := by omega
  have hq : (h + 1) * b / 3072 ≤ Nat.clog 2 F.leafSize := by omega
  calc 2 ^ ((h + 1) * b / 3072 - 1)
      ≤ 2 ^ (Nat.clog 2 F.leafSize - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    _ < F.leafSize := (Nat.lt_clog_iff_pow_lt (by omega)).1 (by omega)

/-! ## Explicit linear-size, low-depth monotone circuit upper bound -/

private def or2Circuit : Circuit signature (1 + 1) 1 :=
  Circuit.oneGate (σ := signature) .or fun i =>
    if i.val = 0 then Fin.castAdd 1 0 else Fin.natAdd 1 0

private theorem eval_or2Circuit (u v : Fin 1 → Bool) :
    or2Circuit.eval interpretation (Fin.append u v) 0 = (u 0 || v 0) := by
  simp only [or2Circuit, Circuit.eval_oneGate, interpretation_or, Fin.val_zero, ↓reduceIte,
    Fin.val_one, one_ne_zero, Fin.append_left, Fin.append_right]

private def orBalanced (n : ℕ) (l : List (Circuit signature n 1)) : Circuit signature n 1 :=
  Circuit.balanced or2Circuit (Circuit.oneGate (σ := signature) (.const false) Fin.elim0) l

private theorem eval_orBalanced {n : ℕ} (l : List (Circuit signature n 1)) (x : BitString n) :
    (orBalanced n l).eval interpretation x 0 = l.any fun c => c.eval interpretation x 0 := by
  rw [orBalanced, Circuit.eval_balanced]
  exact List.balancedFold_induction
    (op := fun u v => or2Circuit.eval interpretation (Fin.append u v))
    (e := (Circuit.oneGate (σ := signature) (.const false) Fin.elim0).eval interpretation x)
    (f := fun c => c.eval interpretation x)
    (p := fun l (u : Fin 1 → Bool) => u 0 = l.any fun c => c.eval interpretation x 0)
    rfl (fun c => by simp)
    (fun _ _ _ _ _ _ hu hv => by rw [eval_or2Circuit, hu, hv, List.any_append]) l

private theorem sum_map_size_le {n s : ℕ} :
    ∀ {l : List (Circuit signature n 1)}, (∀ c ∈ l, c.size ≤ s) →
      (l.map Circuit.size).sum ≤ l.length * s
  | [], _ => Nat.zero_le _
  | c :: cs, hs => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [add_comm (cs.length * s) s]
    exact Nat.add_le_add (hs c (List.mem_cons_self ..))
      (sum_map_size_le fun d hd => hs d (List.mem_cons_of_mem _ hd))

private theorem size_orBalanced_le {n s : ℕ} {l : List (Circuit signature n 1)} (hl : l ≠ [])
    (hs : ∀ c ∈ l, c.size ≤ s) :
    (orBalanced n l).size ≤ l.length * (s + 1) := by
  rw [orBalanced, Circuit.size_balanced or2Circuit _ hl, or2Circuit, Circuit.size_oneGate, mul_one]
  have hsum := sum_map_size_le hs
  have hsub : l.length - 1 ≤ l.length := Nat.sub_le _ _
  rw [Nat.mul_add, mul_one]
  omega

private theorem depth_orBalanced_le {n D : ℕ} {l : List (Circuit signature n 1)} (hl : l ≠ [])
    (hd : ∀ c ∈ l, c.depth ≤ D) :
    (orBalanced n l).depth ≤ D + Nat.clog 2 l.length := by
  simpa only [orBalanced, or2Circuit, Circuit.depth_oneGate, one_mul] using
    Circuit.depth_balanced_le or2Circuit _ hd (fun h => absurd h hl)

private def and2Circuit {n : ℕ} (a b : Fin n) : Circuit signature n 1 :=
  Circuit.oneGate (σ := signature) .and fun i => if i.val = 0 then a else b

private theorem eval_and2Circuit {n : ℕ} (a b : Fin n) (x : BitString n) :
    (and2Circuit a b).eval interpretation x 0 = (x a && x b) := by
  simp only [and2Circuit, Circuit.eval_oneGate, interpretation_and, Fin.val_zero, ↓reduceIte,
    Fin.val_one, one_ne_zero]

private def and3Circuit {n : ℕ} (a₁ a₂ a₃ : Fin n) : Circuit signature n 1 :=
  (and2Circuit (n := 1 + 1) (Fin.castAdd 1 0) (Fin.natAdd 1 0)).comp
    ((and2Circuit a₁ a₂).append (Circuit.wiring signature fun _ => a₃))

private theorem eval_and3Circuit {n : ℕ} (a₁ a₂ a₃ : Fin n) (x : BitString n) :
    (and3Circuit a₁ a₂ a₃).eval interpretation x 0 = ((x a₁ && x a₂) && x a₃) := by
  simp only [and3Circuit, Circuit.eval_comp, eval_and2Circuit, Circuit.eval_append,
    Fin.append_left, Fin.append_right, Circuit.eval_wiring, Function.comp_apply]

private theorem depth_and3Circuit_le {n : ℕ} (a₁ a₂ a₃ : Fin n) :
    (and3Circuit a₁ a₂ a₃).depth ≤ 2 := by
  refine (Circuit.depth_comp_le _ _).trans ?_
  have h1 : (and2Circuit (n := 1 + 1) (Fin.castAdd 1 0) (Fin.natAdd 1 0)).depth = 1 :=
    Circuit.depth_oneGate _ _
  have h2 : ((and2Circuit a₁ a₂).append (Circuit.wiring signature fun _ : Fin 1 => a₃)).depth ≤ 1 :=
    (Circuit.depth_append_le _ _).trans
      (max_le (Circuit.depth_oneGate _ _).le (by simp only [Circuit.depth_wiring, Nat.zero_le]))
  omega

private def levelIdx {w b : ℕ} (j : ℕ) (hj : j < w) (a : BitString b) : Fin (w * 2 ^ b) :=
  ⟨j * 2 ^ b + (BitString.equivFin b a).val, by
    have hlt := (BitString.equivFin b a).isLt
    have h1 : (j + 1) * 2 ^ b ≤ w * 2 ^ b := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at h1
    omega⟩

private def pyramidLevel0Circuit (h b : ℕ) :
    Circuit signature (pyramidInputSize h b) (pyramidInputSize h b + (h + 1) * 2 ^ b) :=
  Circuit.wiring signature <| Fin.append id fun p =>
    let j := p.val / 2 ^ b
    have hj : 0 + j ≤ h := by
      have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).2 p.isLt
      omega
    let a := (BitString.equivFin b).symm ⟨p.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩
    pyramidInputEquiv h b (.node ⟨0, j, hj⟩ (fun _ => false) (fun _ => false) a)

private def pyramidNodeTerms (h b k j : ℕ) (hkj : k + 1 + j ≤ h) (a : BitString b) :
    List (Circuit signature (pyramidInputSize h b + (h + 1 - k) * 2 ^ b) 1) :=
  List.ofFn fun q : Fin (2 ^ b * 2 ^ b) =>
    let a₁ := (BitString.equivFin b).symm
      ⟨q.val / 2 ^ b, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).2 q.isLt⟩
    let a₂ := (BitString.equivFin b).symm ⟨q.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩
    and3Circuit
      (Fin.natAdd (pyramidInputSize h b) (levelIdx j (by omega) a₁))
      (Fin.natAdd (pyramidInputSize h b) (levelIdx (j + 1) (by omega) a₂))
      (Fin.castAdd ((h + 1 - k) * 2 ^ b)
        (pyramidInputEquiv h b (.node ⟨k + 1, j, hkj⟩ a₁ a₂ a)))

private def pyramidNodeCircuit (h b k j : ℕ) (hkj : k + 1 + j ≤ h) (a : BitString b) :
    Circuit signature (pyramidInputSize h b + (h + 1 - k) * 2 ^ b) 1 :=
  orBalanced _ (pyramidNodeTerms h b k j hkj a)

private theorem size_pyramidNodeCircuit_le (h b k j : ℕ) (hkj : k + 1 + j ≤ h) (a : BitString b) :
    (pyramidNodeCircuit h b k j hkj a).size ≤ 3 * 4 ^ b := by
  have hlen : (pyramidNodeTerms h b k j hkj a).length = 4 ^ b := by
    rw [pyramidNodeTerms, List.length_ofFn, ← mul_pow]; rfl
  have hle := size_orBalanced_le (s := 2) (l := pyramidNodeTerms h b k j hkj a)
    (by rw [List.ne_nil_iff_length_pos, hlen]; exact Nat.pow_pos (by decide))
    (fun c hc => by rw [pyramidNodeTerms, List.mem_ofFn] at hc; obtain ⟨q, rfl⟩ := hc; rfl)
  rw [hlen] at hle
  exact hle.trans_eq (mul_comm _ _)

private theorem depth_pyramidNodeCircuit_le (h b k j : ℕ) (hkj : k + 1 + j ≤ h) (a : BitString b) :
    (pyramidNodeCircuit h b k j hkj a).depth ≤ 2 * b + 2 := by
  have hlen : (pyramidNodeTerms h b k j hkj a).length = 2 ^ (2 * b) := by
    rw [pyramidNodeTerms, List.length_ofFn, ← pow_add, ← two_mul]
  have hle := depth_orBalanced_le (D := 2) (l := pyramidNodeTerms h b k j hkj a)
    (by rw [List.ne_nil_iff_length_pos, hlen]; exact Nat.two_pow_pos _)
    (fun c hc => by
      rw [pyramidNodeTerms, List.mem_ofFn] at hc
      obtain ⟨q, rfl⟩ := hc
      exact depth_and3Circuit_le _ _ _)
  rw [hlen, Nat.clog_pow _ _ one_lt_two] at hle
  rw [pyramidNodeCircuit]
  omega

private theorem eval_pyramidNodeCircuit {h b k j : ℕ} (hkj : k + 1 + j ≤ h) (a : BitString b)
    (x : BitString (pyramidInputSize h b))
    (y : BitString (pyramidInputSize h b + (h + 1 - k) * 2 ^ b))
    (hyL : ∀ i, y (Fin.castAdd ((h + 1 - k) * 2 ^ b) i) = x i)
    (hyR : ∀ (j' : ℕ) (hj' : k + j' ≤ h) (a' : BitString b),
      y (Fin.natAdd (pyramidInputSize h b) (levelIdx j' (by omega) a')) =
        pyramidReachable h b (x ∘ pyramidInputEquiv h b) k j' hj' a') :
    (pyramidNodeCircuit h b k j hkj a).eval interpretation y 0 =
      pyramidReachable h b (x ∘ pyramidInputEquiv h b) (k + 1) j hkj a := by
  rw [pyramidNodeCircuit, eval_orBalanced, pyramidReachable, Bool.eq_iff_iff]
  simp only [List.any_eq_true, pyramidNodeTerms, List.mem_ofFn, exists_exists_eq_and,
    eval_and3Circuit, hyL, hyR j (by omega), hyR (j + 1) (by omega), decide_eq_true_eq,
    Bool.and_eq_true]
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, h3⟩
    exact ⟨_, _, h1, h2, h3⟩
  · rintro ⟨a₁, a₂, h1, h2, h3⟩
    let q := levelIdx (BitString.equivFin b a₁).val (BitString.equivFin b a₁).isLt a₂
    refine ⟨q, ?_⟩
    have hdiv := Nat.mul_add_div_of_lt (BitString.equivFin b a₁).val (BitString.equivFin b a₂).isLt
    have hmod := Nat.mul_add_mod_of_lt (a := (BitString.equivFin b a₁).val)
      (BitString.equivFin b a₂).isLt
    have ha₁ : (BitString.equivFin b).symm
        ⟨q.val / 2 ^ b, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).2 q.isLt⟩ = a₁ := by
      simp only [q, levelIdx, hdiv, Fin.eta, Equiv.symm_apply_apply]
    have ha₂ : (BitString.equivFin b).symm ⟨q.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩ =
        a₂ := by
      simp only [q, levelIdx, hmod, Fin.eta, Equiv.symm_apply_apply]
    simpa only [ha₁, ha₂, Function.comp_apply] using And.intro (And.intro h1 h2) h3

private def pyramidStepCircuit (h b k : ℕ) (hk : k + 1 ≤ h) :
    Circuit signature (pyramidInputSize h b + (h + 1 - k) * 2 ^ b)
      (pyramidInputSize h b + (h + 1 - (k + 1)) * 2 ^ b) :=
  (Circuit.wiring signature (Fin.castAdd ((h + 1 - k) * 2 ^ b))).append <|
    Circuit.pi fun p =>
      let j := p.val / 2 ^ b
      have hj : k + 1 + j ≤ h := by
        have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).2 p.isLt
        omega
      let a := (BitString.equivFin b).symm ⟨p.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩
      pyramidNodeCircuit h b k j hj a

private def pyramidLevelsCircuit (h b : ℕ) :
    (k : ℕ) → k ≤ h →
      Circuit signature (pyramidInputSize h b) (pyramidInputSize h b + (h + 1 - k) * 2 ^ b)
  | 0, _ => pyramidLevel0Circuit h b
  | k + 1, hk => (pyramidStepCircuit h b k hk).comp (pyramidLevelsCircuit h b k (by omega))

private theorem sum_range_sub_le_pyramidVertexCount (h : ℕ) :
    ∀ k ≤ h, (∑ r ∈ Finset.range k, (h - r)) ≤ pyramidVertexCount h := by
  intro k hk
  have h1 : (∑ r ∈ Finset.range k, (h - r)) ≤ ∑ r ∈ Finset.range (h + 1), (h + 1 - r) := by
    calc ∑ r ∈ Finset.range k, (h - r)
        ≤ ∑ r ∈ Finset.range k, (h + 1 - r) :=
          Finset.sum_le_sum fun r _ => by omega
      _ ≤ ∑ r ∈ Finset.range (h + 1), (h + 1 - r) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  rw [← Fin.sum_univ_eq_sum_range (fun r => h + 1 - r) (h + 1),
    sum_sub_eq_pyramidVertexCount h] at h1
  exact h1

private theorem pyramidLevelsCircuit_spec (h b : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ h),
      (pyramidLevelsCircuit h b k hk).size ≤ (∑ r ∈ Finset.range k, (h - r)) * (3 * 8 ^ b) ∧
      (pyramidLevelsCircuit h b k hk).depth ≤ k * (2 * b + 2) ∧
      (∀ x i,
        (pyramidLevelsCircuit h b k hk).eval interpretation x
          (Fin.castAdd ((h + 1 - k) * 2 ^ b) i) = x i) ∧
      (∀ x (j : ℕ) (hj : k + j ≤ h) (a : BitString b),
        (pyramidLevelsCircuit h b k hk).eval interpretation x
          (Fin.natAdd (pyramidInputSize h b) (levelIdx j (by omega) a)) =
            pyramidReachable h b (x ∘ pyramidInputEquiv h b) k j hj a)
  | 0, _ => by
    refine ⟨by simp only [pyramidLevelsCircuit, pyramidLevel0Circuit, Circuit.size_wiring,
        Nat.zero_le],
      by simp only [pyramidLevelsCircuit, pyramidLevel0Circuit, Circuit.depth_wiring, Nat.zero_le],
      fun x i => by
        simp only [pyramidLevelsCircuit, pyramidLevel0Circuit, Circuit.eval_wiring,
          Function.comp_apply, Nat.sub_zero, Fin.append_left, id_eq],
      fun x j hj a => ?_⟩
    have hdiv := Nat.mul_add_div_of_lt j (BitString.equivFin b a).isLt
    have hmod := Nat.mul_add_mod_of_lt (a := j) (BitString.equivFin b a).isLt
    simp only [pyramidLevelsCircuit, pyramidLevel0Circuit, Circuit.eval_wiring, Function.comp_apply,
      Nat.sub_zero, Fin.append_right, levelIdx, hdiv, hmod, Fin.eta, Equiv.symm_apply_apply,
      pyramidReachable]
  | k + 1, hk => by
    obtain ⟨hs, hd, hevL, hevR⟩ := pyramidLevelsCircuit_spec h b k (by omega)
    have hstep_s : (pyramidStepCircuit h b k hk).size ≤ (h - k) * (3 * 8 ^ b) := by
      simp only [pyramidStepCircuit, Circuit.size_append, Circuit.size_wiring, zero_add,
        Circuit.size_pi]
      calc ∑ p : Fin ((h + 1 - (k + 1)) * 2 ^ b), _
          ≤ ∑ _p : Fin ((h + 1 - (k + 1)) * 2 ^ b), (3 * 4 ^ b) :=
            Finset.sum_le_sum fun p _ => size_pyramidNodeCircuit_le h b k _ _ _
        _ = (h - k) * 2 ^ b * (3 * 4 ^ b) := by simp [Nat.succ_sub_succ]
        _ = (h - k) * (3 * 8 ^ b) := by
            have h8 : 2 ^ b * 4 ^ b = 8 ^ b := by rw [← mul_pow]; rfl
            nlinarith
    have hstep_d : (pyramidStepCircuit h b k hk).depth ≤ 2 * b + 2 := by
      refine (Circuit.depth_append_le _ _).trans
        (max_le (by simp only [Circuit.depth_wiring, Nat.zero_le]) ?_)
      exact Circuit.depth_pi_le _ fun p => depth_pyramidNodeCircuit_le h b k _ _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pyramidLevelsCircuit, Circuit.size_comp, Finset.sum_range_succ, Nat.add_mul]
      exact Nat.add_le_add hs hstep_s
    · refine (Circuit.depth_comp_le _ _).trans ?_
      rw [Nat.succ_mul]
      omega
    · intro x i
      simp only [pyramidLevelsCircuit, Circuit.eval_comp, pyramidStepCircuit, Circuit.eval_append,
        Fin.append_left, Circuit.eval_wiring, Function.comp_apply, hevL]
    · intro x j hj a
      have hdiv := Nat.mul_add_div_of_lt j (BitString.equivFin b a).isLt
      have hmod := Nat.mul_add_mod_of_lt (a := j) (BitString.equivFin b a).isLt
      simp only [pyramidLevelsCircuit, Circuit.eval_comp, pyramidStepCircuit, Circuit.eval_append,
        Fin.append_right, Circuit.eval_pi]
      dsimp only [levelIdx]
      simp only [hdiv, hmod, Fin.eta, Equiv.symm_apply_apply]
      exact eval_pyramidNodeCircuit hj a x _ (hevL x) (hevR x)

private def pyramidSinkTerms (h b : ℕ) :
    List (Circuit signature (pyramidInputSize h b + (h + 1 - h) * 2 ^ b) 1) :=
  List.ofFn fun i : Fin (2 ^ b) =>
    let a := (BitString.equivFin b).symm i
    and2Circuit
      (Fin.natAdd (pyramidInputSize h b) (levelIdx 0 (by omega) a))
      (Fin.castAdd ((h + 1 - h) * 2 ^ b) (pyramidInputEquiv h b (.sink a)))

private def pyramidSinkCircuit (h b : ℕ) :
    Circuit signature (pyramidInputSize h b + (h + 1 - h) * 2 ^ b) 1 :=
  orBalanced _ (pyramidSinkTerms h b)

/-- **Explicit linear-size, low-depth monotone circuit upper bound for `pyramidPebbleFn h b`**:
there is a monotone circuit over `Monotone.signature` computing `pyramidPebbleFn h b` with at most
`3 * pyramidInputSize h b` gates and depth at most `(2 * h + 1) * (b + 1)`. -/
theorem exists_monotoneCircuit_pyramidPebbleFn (h b : ℕ) :
    ∃ C : Circuit signature (pyramidInputSize h b) 1,
      C.Computes interpretation (single (pyramidPebbleFn h b)) ∧
      C.size ≤ 3 * pyramidInputSize h b ∧
      C.depth ≤ (2 * h + 1) * (b + 1) := by
  obtain ⟨hs, hd, hevL, hevR⟩ := pyramidLevelsCircuit_spec h b h le_rfl
  have hlen : (pyramidSinkTerms h b).length = 2 ^ b := by rw [pyramidSinkTerms, List.length_ofFn]
  have hne : pyramidSinkTerms h b ≠ [] := by
    rw [List.ne_nil_iff_length_pos, hlen]; exact Nat.two_pow_pos b
  have hsink_s : (pyramidSinkCircuit h b).size ≤ 2 * 2 ^ b := by
    have hle := size_orBalanced_le (s := 1) (l := pyramidSinkTerms h b) hne
      (fun c hc => by rw [pyramidSinkTerms, List.mem_ofFn] at hc; obtain ⟨i, rfl⟩ := hc; rfl)
    rw [hlen] at hle
    exact hle.trans_eq (mul_comm _ _)
  have hsink_d : (pyramidSinkCircuit h b).depth ≤ b + 1 := by
    have hle := depth_orBalanced_le (D := 1) (l := pyramidSinkTerms h b) hne
      (fun c hc => by
        rw [pyramidSinkTerms, List.mem_ofFn] at hc
        obtain ⟨i, rfl⟩ := hc
        exact (Circuit.depth_oneGate _ _).le)
    rw [hlen, Nat.clog_pow _ _ one_lt_two] at hle
    rw [pyramidSinkCircuit]
    omega
  refine ⟨(pyramidSinkCircuit h b).comp (pyramidLevelsCircuit h b h le_rfl), ?_, ?_, ?_⟩
  · intro x
    funext j
    rw [Fin.eq_zero j]
    simp only [Circuit.eval_comp, pyramidSinkCircuit, eval_orBalanced, single, pyramidPebbleFn,
      pyramidEval]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, pyramidSinkTerms, List.mem_ofFn, exists_exists_eq_and,
      eval_and2Circuit, hevL, hevR x 0 (by omega), decide_eq_true_eq, Bool.and_eq_true]
    refine ⟨fun ⟨i, h1, h2⟩ => ⟨_, h1, h2⟩, fun ⟨a, h1, h2⟩ => ⟨BitString.equivFin b a, ?_⟩⟩
    simpa only [Equiv.symm_apply_apply, Function.comp_apply] using And.intro h1 h2
  · rw [Circuit.size_comp]
    have hsum := sum_range_sub_le_pyramidVertexCount h h le_rfl
    have hs' : (pyramidLevelsCircuit h b h le_rfl).size ≤ pyramidVertexCount h * (3 * 8 ^ b) :=
      hs.trans (Nat.mul_le_mul_right _ hsum)
    simp only [pyramidInputSize]
    linarith
  · refine (Circuit.depth_comp_le _ _).trans ?_
    linarith

end Cslib.Circuits.Monotone
