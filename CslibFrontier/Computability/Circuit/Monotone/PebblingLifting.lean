/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.KarchmerWigderson
public import CslibFrontier.Computability.Circuit.Unfolding
public import CslibFrontier.Computability.Pebbling.Search
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Computability.Circuit.Boolean.Spira
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Computability.Communication.Discrepancy
import CslibFrontier.Computability.Communication.Lifting.BitStringLifting
import CslibFrontier.Computability.Communication.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifted monotone pyramid generation: linear circuits vs. polynomial depth

This module defines the monotone pyramid generation function `pyramidPebbleFn h b` on
`pyramidInputSize h b = pyramidVertexCount h * 8 ^ b + 2 ^ b` Boolean inputs (the Raz–McKenzie
`Gen` / Göös–Pitassi–Watson lifted-pebbling function on the height-`h` pyramid `pyramid h` with
alphabet `BitString b` of size `2 ^ b`) [RazMcKenzie1999], [GoosPitassiWatson2018],
[ChattopadhyayFilmusKorothMeirPitassi2021], and proves matching upper and lower bounds:

1. **Monotonicity and explicit linear-size monotone circuit upper bound**
   (`monotone_pyramidPebbleFn`, `exists_monotoneCircuit_pyramidPebbleFn`): `pyramidPebbleFn h b`
   is monotone and computed by an explicit monotone circuit over `Monotone.signature` with at most
   `3 * pyramidInputSize h b` gates and depth at most `(2 * h + 1) * (b + 1)`.
2. **Monotone Karchmer–Wigderson reduction to lifted pebbling search**
   (`solves_pebblingSearch_of_kwProtocol`): for any gadget `g : BitString b → BitString b → Bool`,
   every monotone KW protocol solving `ExceedsAt` for `pyramidPebbleFn h b` yields a deterministic
   protocol of the same depth solving `PebblingSearch (pyramid h) (PyramidVertex.top h) ∘ g^n`.
3. **Unconditional monotone formula- and circuit-depth lower bounds**
   (`le_mul_eformulaDepth_pyramidPebbleFn`, `le_mul_depth_of_computes_pyramidPebbleFn`):
   instantiating `g` with the inner product modulo two (`discrepancy_dotProduct_sq_mul_two_pow_le`)
   and applying deterministic discrepancy lifting (`exists_decisionTree_bitString`) together with
   `le_depth_of_solves_pebblingSearch_pyramid` proves `(h + 1) * b ≤ 768 * C.depth` for every
   monotone circuit `C` of arbitrary size computing `pyramidPebbleFn h b` whenever `1 ≤ h` and
   `pyramidVertexCount h ^ 2048 ≤ 2 ^ b`.
4. **Monotone formula balancing and exponential leaf-size lower bound**
   (`exists_monotoneFormula_depthWith_le_four_mul_clog`, `eformulaDepth_le_four_mul_clog`,
   `two_pow_lt_leafSize_pyramidPebbleFn`): balancing monotone formulas using `Formula.exists_split`
   and `C[G] ≡ (G ∧ C[true]) ∨ C[false]` gives `eformulaDepth f ≤ 4 * Nat.clog 2 F.leafSize`,
   yielding `(h + 1) * b ≤ 3072 * Nat.clog 2 F.leafSize` and
   `2 ^ ((h + 1) * b / 3072 - 1) < F.leafSize` for every monotone formula `F` computing
   `pyramidPebbleFn h b`.

## Main definitions

* `Cslib.Circuits.Monotone.pyramidVertexCount`: number of vertices `(h + 1) * (h + 2) / 2` in
  `pyramid h`.
* `Cslib.Circuits.Monotone.PyramidInput`: input coordinates of the pyramid generation function.
* `Cslib.Circuits.Monotone.pyramidInputSize`: `pyramidVertexCount h * 8 ^ b + 2 ^ b`.
* `Cslib.Circuits.Monotone.pyramidReachable`, `Cslib.Circuits.Monotone.pyramidEval`,
  `Cslib.Circuits.Monotone.pyramidPebbleFn`: the monotone pyramid generation Boolean function.
* `Cslib.Circuits.Monotone.pyramidAliceInput`, `Cslib.Circuits.Monotone.pyramidBobInput`: the
  planted yes- and no-instance embeddings for the monotone KW reduction.

## Main results

* `Cslib.Circuits.Monotone.monotone_pyramidPebbleFn`: monotonicity of `pyramidPebbleFn h b`.
* `Cslib.Circuits.Monotone.exists_monotoneCircuit_pyramidPebbleFn`: explicit monotone circuit of
  size `≤ 3 * pyramidInputSize h b` and depth `≤ (2 * h + 1) * (b + 1)`.
* `Cslib.Circuits.Monotone.le_mul_depth_of_solves_exceedsAt_pyramidPebbleFn`:
  `(h + 1) * b ≤ 768 * p.depth` for every monotone KW protocol `p`.
* `Cslib.Circuits.Monotone.le_mul_eformulaDepth_pyramidPebbleFn`,
  `Cslib.Circuits.Monotone.le_mul_depth_of_computes_pyramidPebbleFn`: unconditional monotone
  formula- and circuit-depth lower bounds (valid for circuits of unbounded size).
* `Cslib.Circuits.Monotone.eformulaDepth_le_four_mul_clog`: Spira-style depth balancing for
  monotone formulas.
* `Cslib.Circuits.Monotone.le_mul_clog_leafSize_pyramidPebbleFn`,
  `Cslib.Circuits.Monotone.two_pow_lt_leafSize_pyramidPebbleFn`: exponential monotone formula
  leaf-size lower bound for `pyramidPebbleFn h b`.

## References

* [S. A. Cook, *An observation on time-storage trade off*][Cook1974]
* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*][KarchmerWigderson1990]
* [R. Raz and P. McKenzie, *Separation of the Monotone NC Hierarchy*][RazMcKenzie1999]
* [M. Göös, T. Pitassi, and T. Watson, *Deterministic Communication vs. Partition
  Number*][GoosPitassiWatson2018]
* [A. Chattopadhyay, Y. Filmus, S. Koroth, O. Meir, and T. Pitassi, *Query-to-Communication Lifting
  Using Low-Discrepancy Gadgets*][ChattopadhyayFilmusKorothMeirPitassi2021]
-/

public section

namespace Cslib.Circuits.Monotone

open Cslib.BitString Cslib.Pebbling Cslib.Communication Cslib.Communication.Lifting
open Cslib.Probability Finset

/-! ## Pyramid vertex enumeration and input coordinates -/

/-- Number of vertices in the pyramid `Π_h` of height `h`. -/
@[expose] def pyramidVertexCount (h : ℕ) : ℕ :=
  (h + 1) * (h + 2) / 2

private theorem sum_sub_eq_pyramidVertexCount (h : ℕ) :
    (∑ k : Fin (h + 1), (h + 1 - k.val)) = pyramidVertexCount h := by
  have hlen := PyramidVertex.length_vertices h
  simp only [PyramidVertex.vertices, List.length_flatMap, List.length_map, List.length_attach,
    List.length_range] at hlen
  unfold pyramidVertexCount
  rw [← hlen, Fin.sum_univ_eq_sum_range (fun k => h + 1 - k), ← List.toFinset_range,
    List.sum_toFinset _ List.nodup_range]

/-- Closed-form top-down triangular index of a pyramid vertex `v`:
`(h - v.level) * (h - v.level + 1) / 2 + v.pos`. -/
@[expose] def pyramidVertexIndex (h : ℕ) (v : PyramidVertex h) : ℕ :=
  (h - v.level) * (h - v.level + 1) / 2 + v.pos

/-- Input coordinates of the monotone pyramid generation function `pyramidPebbleFn h b`. -/
inductive PyramidInput (h b : ℕ) : Type where
  /-- Local consistency bit for vertex `v` and label triple `(a₁, a₂, a)`. -/
  | node (v : PyramidVertex h) (a₁ a₂ a : BitString b)
  /-- Sink acceptance bit for label `a` at `PyramidVertex.top h`. -/
  | sink (a : BitString b)
  deriving DecidableEq

/-- The underlying vertex of `pyramid h` associated with an input coordinate. -/
@[expose] def PyramidInput.vertex {h b : ℕ} : PyramidInput h b → PyramidVertex h
  | .node v _ _ _ => v
  | .sink _ => PyramidVertex.top h

/-- Number of Boolean inputs of `pyramidPebbleFn h b`. -/
@[expose] def pyramidInputSize (h b : ℕ) : ℕ :=
  pyramidVertexCount h * 8 ^ b + 2 ^ b

theorem pyramidInputSize_pos (h b : ℕ) : 0 < pyramidInputSize h b := by
  have : 0 < 2 ^ b := Nat.two_pow_pos b
  simp only [pyramidInputSize]
  omega

instance instNeZeroPyramidInputSize (h b : ℕ) : NeZero (pyramidInputSize h b) :=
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

private theorem two_pow_mul_two_pow_mul_two_pow (b : ℕ) :
    2 ^ b * (2 ^ b * 2 ^ b) = 8 ^ b := by
  rw [show (8 : ℕ) = 2 * (2 * 2) by norm_num, mul_pow, mul_pow]

/-- Explicit computable bijection between `PyramidInput h b` and `Fin (pyramidInputSize h b)`. -/
def pyramidInputEquiv (h b : ℕ) : PyramidInput h b ≃ Fin (pyramidInputSize h b) :=
  let eTriple : (BitString b × BitString b × BitString b) ≃ Fin (8 ^ b) :=
    ((Equiv.prodCongr (BitString.equivFin b)
      ((Equiv.prodCongr (BitString.equivFin b) (BitString.equivFin b)).trans
        finProdFinEquiv)).trans finProdFinEquiv).trans
      (finCongr (two_pow_mul_two_pow_mul_two_pow b))
  let eNode : (PyramidVertex h × BitString b × BitString b × BitString b) ≃
      Fin (pyramidVertexCount h * 8 ^ b) :=
    (Equiv.prodCongr (PyramidVertex.equivFin h) eTriple).trans finProdFinEquiv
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
    8 ^ b * (PyramidVertex.equivFin h v).val = _
  rw [PyramidVertex.val_equivFin]
  change (((BitString.equivFin b a).val + 2 ^ b * (BitString.equivFin b a₂).val) +
      (2 ^ b * 2 ^ b) * (BitString.equivFin b a₁).val) +
    8 ^ b * pyramidVertexIndex h v = _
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
@[expose] def pyramidAliceInput (h b : ℕ) (x : PyramidVertex h → BitString b) :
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
@[expose] def pyramidBobInput (h b : ℕ) (g : BitString b → BitString b → Bool)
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
theorem pyramidEval_aliceInput (h b : ℕ) (x : PyramidVertex h → BitString b) :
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
theorem pyramidEval_bobInput (h b : ℕ) (g : BitString b → BitString b → Bool)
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
theorem pebblingSearch_of_exceedsAt {h b : ℕ} {g : BitString b → BitString b → Bool}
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
theorem solves_pebblingSearch_of_kwProtocol {h b : ℕ}
    (g : BitString b → BitString b → Bool)
    {p : KWProtocol (Fin (pyramidInputSize h b))}
    (hp : p.Solves ExceedsAt {w | pyramidPebbleFn h b w = true}
      {w | pyramidPebbleFn h b w = false}) :
    ∃ q : Protocol (Fin (pyramidVertexCount h) → BitString b)
        (Fin (pyramidVertexCount h) → BitString b) (PyramidVertex h),
      (∀ x y, PebblingSearch (pyramid h) (PyramidVertex.top h)
        (fun v => g (x (PyramidVertex.equivFin h v)) (y (PyramidVertex.equivFin h v)))
        (q.run x y)) ∧
      q.depth = p.depth := by
  let encA : (Fin (pyramidVertexCount h) → BitString b) → BitString (pyramidInputSize h b) :=
    fun x i =>
      pyramidAliceInput h b (x ∘ PyramidVertex.equivFin h) ((pyramidInputEquiv h b).symm i)
  let encB : (Fin (pyramidVertexCount h) → BitString b) → BitString (pyramidInputSize h b) :=
    fun y i =>
      pyramidBobInput h b g (y ∘ PyramidVertex.equivFin h) ((pyramidInputEquiv h b).symm i)
  refine ⟨(p.comap encA encB).map fun i => ((pyramidInputEquiv h b).symm i).vertex, ?_, ?_⟩
  · intro x y
    have hAx : pyramidPebbleFn h b (encA x) = true := by
      have hcomp : encA x ∘ pyramidInputEquiv h b =
          pyramidAliceInput h b (x ∘ PyramidVertex.equivFin h) := by
        funext c
        simp only [Function.comp_apply, encA, Equiv.symm_apply_apply]
      rw [pyramidPebbleFn, hcomp]
      exact pyramidEval_aliceInput h b _
    have hBy : pyramidPebbleFn h b (encB y) = false := by
      have hcomp : encB y ∘ pyramidInputEquiv h b =
          pyramidBobInput h b g (y ∘ PyramidVertex.equivFin h) := by
        funext c
        simp only [Function.comp_apply, encB, Equiv.symm_apply_apply]
      rw [pyramidPebbleFn, hcomp]
      exact pyramidEval_bobInput h b g _
    have hex := hp (encA x) hAx (encB y) hBy
    simp only [Protocol.run_map, Protocol.run_comap]
    exact pebblingSearch_of_exceedsAt hex.1 hex.2
  · simp only [Protocol.depth_map, Protocol.depth_comap]

/-! ## Discrepancy lifting lower bounds -/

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
    le_trans (by decide : 2 ≤ 3) (PyramidVertex.three_le_count hh)
  let e : PyramidVertex h ≃ Fin (pyramidVertexCount h) := PyramidVertex.equivFin h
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

/-! ## Monotone formula balancing and exponential leaf-size lower bound -/

private theorem monotone_arity_le_two (op : Op) : signature.Arity op ≤ 2 := by
  cases op <;> simp

private theorem exists_monotone_depthWith_eq_zero {n : ℕ} (F : Formula signature n)
    (hF : F.leafSize ≤ 1) :
    ∃ G : Formula signature n, (∀ x, G.eval interpretation x = F.eval interpretation x) ∧
      G.depthWith binaryCost = 0 := by
  induction F with
  | input i => exact ⟨.input i, fun _ => rfl, rfl⟩
  | gate op args ih =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hF with h₀ | h₁
    · exact ⟨const ((Formula.gate op args).eval interpretation fun _ => false),
        fun x => Formula.eval_eq_of_leafSize_eq_zero h₀ interpretation (fun _ => false) x,
        by simp only [depthWith_const, binaryCost_const]⟩
    · rw [Formula.leafSize_gate] at h₁
      obtain ⟨j₀, -, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h₁ ▸ one_ne_zero)
      rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j₀)] at h₁
      have hrest : ∑ k ∈ Finset.univ \ {j₀}, (args k).leafSize = 0 := by omega
      obtain ⟨G, hG, hGd⟩ := ih j₀ (by omega)
      let u : Bool → Bool := fun v => interpretation op
        (Function.update (fun j => (args j).eval interpretation fun _ => false) j₀ v)
      have hu_mono : Monotone u := by
        intro v₁ v₂ hv
        refine interpretation_mono op fun j => ?_
        by_cases hj : j = j₀
        · subst hj; simpa only [Function.update_self] using hv
        · simp only [Function.update_of_ne hj, le_rfl]
      have heval : ∀ x,
          (Formula.gate op args).eval interpretation x = u (G.eval interpretation x) := by
        intro x
        rw [Formula.eval_gate, hG]
        congr 1 with j : 1
        by_cases hj : j = j₀
        · subst hj; simp only [Function.update_self]
        · rw [Function.update_of_ne hj]
          exact (Formula.eval_eq_of_leafSize_eq_zero
            (Finset.sum_eq_zero_iff.1 hrest j (by simp [hj])) interpretation _ x).symm
      cases hu0 : u false <;> cases hu1 : u true
      · exact ⟨const false, fun x => by rw [eval_const, heval]; cases G.eval interpretation x <;>
          simp only [hu0, hu1], by simp only [depthWith_const, binaryCost_const]⟩
      · exact ⟨G, fun x => by rw [heval]; cases G.eval interpretation x <;> simp only [hu0, hu1],
          hGd⟩
      · have hle : true ≤ false := by
          have := hu_mono (Bool.false_le true)
          rwa [hu0, hu1] at this
        exact absurd hle (by decide)
      · exact ⟨const true, fun x => by rw [eval_const, heval]; cases G.eval interpretation x <;>
          simp only [hu0, hu1], by simp only [depthWith_const, binaryCost_const]⟩

private theorem exists_monotone_depthWith_le_two_mul {n : ℕ} :
    ∀ (k : ℕ) (F : Formula signature n),
      2 ^ k * F.leafSize ≤ 3 ^ k →
      ∃ G : Formula signature n, (∀ x, G.eval interpretation x = F.eval interpretation x) ∧
        G.depthWith binaryCost ≤ 2 * k
  | 0, F, hF =>
    (exists_monotone_depthWith_eq_zero F (by simpa only [pow_zero, one_mul] using hF)).imp
      fun _ ⟨hG, hd⟩ => ⟨hG, hd.le⟩
  | k + 1, F, hF => by
    by_cases hL : F.leafSize ≤ 1
    · exact (exists_monotone_depthWith_eq_zero F hL).imp fun _ ⟨hG, hd⟩ => ⟨hG, by omega⟩
    · obtain ⟨G, C, hC, h₁, h₂, hls⟩ := Formula.exists_split monotone_arity_le_two
        (L := F.leafSize) (by omega) F (by omega)
      have shrink (m : ℕ) (hm : 3 * m ≤ 2 * F.leafSize) : 2 ^ k * m ≤ 3 ^ k := by
        refine Nat.le_of_mul_le_mul_left (c := 3) ?_ (by decide)
        calc 3 * (2 ^ k * m) = 2 ^ k * (3 * m) := by ring
          _ ≤ 2 ^ k * (2 * F.leafSize) := Nat.mul_le_mul_left _ hm
          _ ≤ 3 * 3 ^ k := by simpa only [pow_succ', mul_assoc, mul_left_comm] using hF
      have hconstLeaf (c : Bool) : (const c : Formula signature n).leafSize = 0 := by
        simp only [const, Formula.leafSize_gate, Finset.univ_eq_empty, Finset.sum_empty]
      have hfill (c : Bool) : 2 ^ k * (C.substLast (const c)).leafSize ≤ 3 ^ k :=
        shrink _ (by have := hls (const c); rw [hconstLeaf c] at this; omega)
      obtain ⟨G', hG', hGd⟩ := exists_monotone_depthWith_le_two_mul k G (shrink _ h₂)
      obtain ⟨C₁, hC₁, hC₁d⟩ := exists_monotone_depthWith_le_two_mul k _ (hfill true)
      obtain ⟨C₀, hC₀, hC₀d⟩ := exists_monotone_depthWith_le_two_mul k _ (hfill false)
      refine ⟨or (and G' C₁) C₀, fun x => ?_, ?_⟩
      · rw [← hC, eval_or, eval_and, hG', hC₁, hC₀, Formula.eval_substLast,
          Formula.eval_substLast, Formula.eval_substLast, eval_const, eval_const]
        have hmonoC : C.eval interpretation (Fin.snoc x false) ≤
            C.eval interpretation (Fin.snoc x true) :=
          monotone_eval C (fun i => by
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp only [Fin.snoc_last, Bool.false_le]
            · simp only [Fin.snoc_castSucc, le_rfl])
        cases G.eval interpretation x
        · simp only [Bool.false_and, Bool.false_or]
        · simp only [Bool.true_and]
          cases hf0 : C.eval interpretation (Fin.snoc x false) <;>
            cases hf1 : C.eval interpretation (Fin.snoc x true)
          · rfl
          · rfl
          · rw [hf0, hf1] at hmonoC
            exact absurd hmonoC (by decide)
          · rfl
      · simp only [depthWith_or, depthWith_and, binaryCost_or, binaryCost_and]
        omega

/-- **Monotone Spira balancing**: every monotone formula with `L` leaves has an equivalent monotone
formula with AND/OR depth at most `4 * ⌈log₂ L⌉`. -/
theorem exists_monotoneFormula_depthWith_le_four_mul_clog {n : ℕ} (F : Formula signature n) :
    ∃ G : Formula signature n, (∀ x, G.eval interpretation x = F.eval interpretation x) ∧
      G.depthWith binaryCost ≤ 4 * Nat.clog 2 F.leafSize := by
  set j := Nat.clog 2 F.leafSize
  refine (exists_monotone_depthWith_le_two_mul (2 * j) F ?_).imp fun _ ⟨hG, hd⟩ => ⟨hG, by omega⟩
  calc 2 ^ (2 * j) * F.leafSize ≤ 2 ^ (2 * j) * 2 ^ j :=
        Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
    _ = 8 ^ j := by rw [← pow_add, show 2 * j + j = 3 * j by ring, pow_mul]; rfl
    _ ≤ 9 ^ j := Nat.pow_le_pow_left (by decide) j
    _ = 3 ^ (2 * j) := by rw [pow_mul]; rfl

/-- The monotone formula depth of `f` is at most `4 * ⌈log₂ F.leafSize⌉` for every monotone formula
`F` computing `f`. -/
theorem eformulaDepth_le_four_mul_clog {n : ℕ} {f : BooleanFunction n} {F : Formula signature n}
    (hF : F.Computes interpretation f) :
    eformulaDepth f ≤ ((4 * Nat.clog 2 F.leafSize : ℕ) : ℕ∞) := by
  obtain ⟨G, hG, hd⟩ := exists_monotoneFormula_depthWith_le_four_mul_clog F
  exact (Formula.minDepthWith_le (fun x => (hG x).trans (hF x))).trans (by exact_mod_cast hd)

/-- Logarithmic monotone formula leaf-size lower bound for `pyramidPebbleFn h b`. -/
theorem le_mul_clog_leafSize_pyramidPebbleFn {h b : ℕ}
    (hh : 1 ≤ h) (hb : pyramidVertexCount h ^ 2048 ≤ 2 ^ b)
    {F : Formula signature (pyramidInputSize h b)}
    (hF : F.Computes interpretation (pyramidPebbleFn h b)) :
    (h + 1) * b ≤ 3072 * Nat.clog 2 F.leafSize := by
  have h1 := le_mul_eformulaDepth_pyramidPebbleFn hh hb
  have h2 := eformulaDepth_le_four_mul_clog hF
  have h3 : (((h + 1) * b : ℕ) : ℕ∞) ≤ 768 * ((4 * Nat.clog 2 F.leafSize : ℕ) : ℕ∞) :=
    h1.trans (mul_le_mul_right h2 768)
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
    have h3 : 3 ≤ pyramidVertexCount h := PyramidVertex.three_le_count hh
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

private theorem exists_append_binary {N g : ℕ} (p : Program signature N g)
    (op : Op) (w₁ w₂ : Wire N g) :
    ∃ (p' : Program signature N (g + 1)) (emb : Wire N g → Wire N (g + 1))
      (out : Wire N (g + 1)),
      (∀ x w, p'.trace interpretation x (emb w) = p.trace interpretation x w) ∧
      (∀ w, p'.wireDepths (emb w) = p.wireDepths w) ∧
      (∀ x, p'.trace interpretation x out =
        interpretation op (fun i =>
          if i.val = 0 then p.trace interpretation x w₁ else p.trace interpretation x w₂)) ∧
      p'.wireDepths out ≤ max (p.wireDepths w₁) (p.wireDepths w₂) + 1 := by
  let line : Line signature N g := ⟨op, fun i => if i.val = 0 then w₁ else w₂⟩
  refine ⟨p.gate line, Wire.castSucc, .gate (Fin.last g), ?_, ?_, ?_, ?_⟩
  · intro x w
    cases w with
    | input i => rfl
    | gate k => exact Program.eval_gate_castSucc p line interpretation x k
  · intro w
    exact Program.wireDepths_gate_castSucc p line w
  · intro x
    rw [Program.trace_gate_last]
    congr 1 with i : 1
    simp only [line]
    split_ifs <;> rfl
  · rw [Program.wireDepths_gateWire, Program.depths_gate_last, Line.depth_le_add_one_iff]
    intro i
    simp only [line]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _

private theorem exists_append_and {N g : ℕ} (p : Program signature N g) (w₁ w₂ : Wire N g) :
    ∃ (p' : Program signature N (g + 1)) (emb : Wire N g → Wire N (g + 1))
      (out : Wire N (g + 1)),
      (∀ x w, p'.trace interpretation x (emb w) = p.trace interpretation x w) ∧
      (∀ w, p'.wireDepths (emb w) = p.wireDepths w) ∧
      (∀ x, p'.trace interpretation x out =
        (p.trace interpretation x w₁ && p.trace interpretation x w₂)) ∧
      p'.wireDepths out ≤ max (p.wireDepths w₁) (p.wireDepths w₂) + 1 := by
  obtain ⟨p', emb, out, htr, hdp, hlast, hdl⟩ := exists_append_binary p .and w₁ w₂
  refine ⟨p', emb, out, htr, hdp, fun x => ?_, hdl⟩
  simpa only [interpretation_and, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] using hlast x

private theorem exists_append_or {N g : ℕ} (p : Program signature N g) (w₁ w₂ : Wire N g) :
    ∃ (p' : Program signature N (g + 1)) (emb : Wire N g → Wire N (g + 1))
      (out : Wire N (g + 1)),
      (∀ x w, p'.trace interpretation x (emb w) = p.trace interpretation x w) ∧
      (∀ w, p'.wireDepths (emb w) = p.wireDepths w) ∧
      (∀ x, p'.trace interpretation x out =
        (p.trace interpretation x w₁ || p.trace interpretation x w₂)) ∧
      p'.wireDepths out ≤ max (p.wireDepths w₁) (p.wireDepths w₂) + 1 := by
  obtain ⟨p', emb, out, htr, hdp, hlast, hdl⟩ := exists_append_binary p .or w₁ w₂
  refine ⟨p', emb, out, htr, hdp, fun x => ?_, hdl⟩
  simpa only [interpretation_or, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] using hlast x

/-- Balanced binary OR tree over `2 ^ m` wires, adding at most `2 ^ m - 1` gates and depth `m`. -/
private theorem exists_append_orTree {N : ℕ} :
    ∀ (m g : ℕ) (p : Program signature N g) (ws : Fin (2 ^ m) → Wire N g) (d : ℕ),
      (∀ i, p.wireDepths (ws i) ≤ d) →
      ∃ (g' : ℕ) (p' : Program signature N g') (emb : Wire N g → Wire N g') (out : Wire N g'),
        g' ≤ g + (2 ^ m - 1) ∧
        (∀ x w, p'.trace interpretation x (emb w) = p.trace interpretation x w) ∧
        (∀ w, p'.wireDepths (emb w) = p.wireDepths w) ∧
        (∀ x, p'.trace interpretation x out =
          decide (∃ i : Fin (2 ^ m), p.trace interpretation x (ws i) = true)) ∧
        p'.wireDepths out ≤ d + m
  | 0, g, p, ws, d, hd =>
    ⟨g, p, id, ws 0, by omega, fun _ _ => rfl, fun _ => rfl,
      (fun x => by
        cases h0 : p.trace interpretation x (ws 0) with
        | true =>
          symm
          exact decide_eq_true ⟨0, h0⟩
        | false =>
          symm
          refine decide_eq_false fun ⟨i, hi⟩ => ?_
          rw [Fin.eq_zero i, h0] at hi
          cases hi),
      hd 0⟩
  | m + 1, g, p, ws, d, hd => by
    let wsL : Fin (2 ^ m) → Wire N g :=
      fun i => ws ⟨i.val, by have hi := i.isLt; rw [pow_succ]; omega⟩
    let wsR : Fin (2 ^ m) → Wire N g :=
      fun i => ws ⟨2 ^ m + i.val, by have hi := i.isLt; rw [pow_succ]; omega⟩
    obtain ⟨g₁, p₁, emb₁, outL, hg₁, htr₁, hdp₁, hev₁, hdl₁⟩ :=
      exists_append_orTree m g p wsL d fun i => hd _
    obtain ⟨g₂, p₂, emb₂, outR, hg₂, htr₂, hdp₂, hev₂, hdl₂⟩ :=
      exists_append_orTree m g₁ p₁ (fun i => emb₁ (wsR i)) d fun i => by
        rw [hdp₁]; exact hd _
    obtain ⟨p₃, emb₃, out, htr₃, hdp₃, hev₃, hdl₃⟩ := exists_append_or p₂ (emb₂ outL) outR
    refine ⟨g₂ + 1, p₃, emb₃ ∘ emb₂ ∘ emb₁, out, ?_, ?_, ?_, ?_, ?_⟩
    · have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    · intro x w
      simp only [Function.comp_apply, htr₃, htr₂, htr₁]
    · intro w
      simp only [Function.comp_apply, hdp₃, hdp₂, hdp₁]
    · intro x
      rw [hev₃, htr₂, hev₁, hev₂, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, htr₁]
      constructor
      · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · exact ⟨⟨i.val, by have hilt := i.isLt; rw [pow_succ]; omega⟩, hi⟩
        · exact ⟨⟨2 ^ m + i.val, by have hilt := i.isLt; rw [pow_succ]; omega⟩, hi⟩
      · rintro ⟨i, hi⟩
        have hilt_all : i.val < 2 ^ m * 2 := by simpa only [pow_succ] using i.isLt
        by_cases hilt : i.val < 2 ^ m
        · exact Or.inl ⟨⟨i.val, hilt⟩, hi⟩
        · refine Or.inr ⟨⟨i.val - 2 ^ m, by omega⟩, ?_⟩
          simpa only [wsR, Nat.add_sub_cancel' (by omega : 2 ^ m ≤ i.val)] using hi
    · refine hdl₃.trans ?_
      rw [hdp₂]
      have hmax : max (p₁.wireDepths outL) (p₂.wireDepths outR) ≤ d + m := max_le hdl₁ hdl₂
      omega

/-- Appending one triple-AND + OR-tree node for `(v, a)` at level `k + 1`, adding at most
`3 * 4 ^ b` gates and yielding output depth at most `d + 2 * b + 2`. -/
private theorem exists_append_node {h b g : ℕ}
    (p : Program signature (pyramidInputSize h b) g)
    (k j : ℕ) (hkj : k + 1 + j ≤ h) (a : BitString b) (d : ℕ)
    (wL wR : BitString b → Wire (pyramidInputSize h b) g)
    (hL_tr : ∀ x a₁, p.trace interpretation x (wL a₁) =
      pyramidReachable h b (x ∘ pyramidInputEquiv h b) k j (by omega) a₁)
    (hR_tr : ∀ x a₂, p.trace interpretation x (wR a₂) =
      pyramidReachable h b (x ∘ pyramidInputEquiv h b) k (j + 1) (by omega) a₂)
    (hL_dp : ∀ a₁, p.wireDepths (wL a₁) ≤ d)
    (hR_dp : ∀ a₂, p.wireDepths (wR a₂) ≤ d) :
    ∃ (g' : ℕ) (p' : Program signature (pyramidInputSize h b) g')
      (emb : Wire (pyramidInputSize h b) g → Wire (pyramidInputSize h b) g')
      (out : Wire (pyramidInputSize h b) g'),
      g' ≤ g + 3 * 4 ^ b ∧
      (∀ x w, p'.trace interpretation x (emb w) = p.trace interpretation x w) ∧
      (∀ w, p'.wireDepths (emb w) = p.wireDepths w) ∧
      (∀ x, p'.trace interpretation x out =
        pyramidReachable h b (x ∘ pyramidInputEquiv h b) (k + 1) j hkj a) ∧
      p'.wireDepths out ≤ d + 2 * b + 2 := by
  let pairEquiv : Fin (2 ^ (2 * b)) ≃ BitString b × BitString b :=
    (finCongr (by rw [two_mul, pow_add])).trans
      (finProdFinEquiv.symm.trans
        (Equiv.prodCongr (BitString.equivFin b).symm (BitString.equivFin b).symm))
  have hbuild : ∀ (m : ℕ) (hm : m ≤ 2 ^ (2 * b)),
      ∃ (g₁ : ℕ) (p₁ : Program signature (pyramidInputSize h b) g₁)
        (emb₁ : Wire (pyramidInputSize h b) g → Wire (pyramidInputSize h b) g₁)
        (terms : Fin m → Wire (pyramidInputSize h b) g₁),
        g₁ ≤ g + 2 * m ∧
        (∀ x w, p₁.trace interpretation x (emb₁ w) = p.trace interpretation x w) ∧
        (∀ w, p₁.wireDepths (emb₁ w) = p.wireDepths w) ∧
        (∀ x (i : Fin m),
          let pr := pairEquiv ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
          p₁.trace interpretation x (terms i) =
            (pyramidReachable h b (x ∘ pyramidInputEquiv h b) k j (by omega) pr.1 &&
             pyramidReachable h b (x ∘ pyramidInputEquiv h b) k (j + 1) (by omega) pr.2 &&
             x (pyramidInputEquiv h b (.node ⟨k + 1, j, hkj⟩ pr.1 pr.2 a)))) ∧
        (∀ i : Fin m, p₁.wireDepths (terms i) ≤ d + 2) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨g, p, id, Fin.elim0, by omega, fun _ _ => rfl, fun _ => rfl,
        fun _ i => i.elim0, fun i => i.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨g₁, p₁, emb₁, terms, hg₁, htr₁, hdp₁, hev₁, htd₁⟩ := ih (by omega)
      let pr := pairEquiv ⟨m, hm⟩
      obtain ⟨p₂, emb₂, w12, htr₂, hdp₂, hev₂, hdl₂⟩ :=
        exists_append_and p₁ (emb₁ (wL pr.1)) (emb₁ (wR pr.2))
      let inW : Wire (pyramidInputSize h b) (g₁ + 1) :=
        .input (pyramidInputEquiv h b (.node ⟨k + 1, j, hkj⟩ pr.1 pr.2 a))
      obtain ⟨p₃, emb₃, w123, htr₃, hdp₃, hev₃, hdl₃⟩ := exists_append_and p₂ w12 inW
      refine ⟨g₁ + 1 + 1, p₃, emb₃ ∘ emb₂ ∘ emb₁,
        Fin.snoc (fun i => emb₃ (emb₂ (terms i))) w123, by omega, ?_, ?_, ?_, ?_⟩
      · intro x w
        simp only [Function.comp_apply, htr₃, htr₂, htr₁]
      · intro w
        simp only [Function.comp_apply, hdp₃, hdp₂, hdp₁]
      · intro x i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [Fin.snoc_last, Fin.val_last]
          rw [hev₃, hev₂, htr₁, htr₁, hL_tr, hR_tr]
          rfl
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc, htr₃, htr₂]
          exact hev₁ x i'
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [Fin.snoc_last]
          refine hdl₃.trans ?_
          have h1 : p₂.wireDepths w12 ≤ d + 1 :=
            hdl₂.trans (by rw [hdp₁, hdp₁]; have := max_le (hL_dp pr.1) (hR_dp pr.2); omega)
          have h2 : p₂.wireDepths inW = 0 := rfl
          rw [h2]; omega
        · simp only [Fin.snoc_castSucc, hdp₃, hdp₂]
          exact htd₁ i'
  obtain ⟨g₁, p₁, emb₁, terms, hg₁, htr₁, hdp₁, hev₁, htd₁⟩ := hbuild (2 ^ (2 * b)) le_rfl
  obtain ⟨g₂, p₂, emb₂, out, hg₂, htr₂, hdp₂, hev₂, hdl₂⟩ :=
    exists_append_orTree (2 * b) g₁ p₁ terms (d + 2) htd₁
  refine ⟨g₂, p₂, emb₂ ∘ emb₁, out, ?_, ?_, ?_, ?_, by omega⟩
  · have h4 : 2 ^ (2 * b) = 4 ^ b := by rw [pow_mul]; rfl
    omega
  · intro x w
    simp only [Function.comp_apply, htr₂, htr₁]
  · intro w
    simp only [Function.comp_apply, hdp₂, hdp₁]
  · intro x
    rw [hev₂, pyramidReachable, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi⟩
      rw [hev₁ x i] at hi
      simp only [Bool.and_eq_true] at hi
      exact ⟨(pairEquiv i).1, (pairEquiv i).2, hi.1.1, hi.1.2, hi.2⟩
    · rintro ⟨a₁, a₂, h₁, h₂, hn⟩
      refine ⟨pairEquiv.symm (a₁, a₂), ?_⟩
      rw [hev₁]
      simp only [Fin.eta, Equiv.apply_symm_apply, Bool.and_eq_true]
      exact ⟨⟨h₁, h₂⟩, hn⟩

/-- Appending all `2 ^ b` label wires for a single vertex `⟨k + 1, j, hkj⟩`. -/
private theorem exists_append_vertex {h b g : ℕ}
    (p : Program signature (pyramidInputSize h b) g)
    (k j : ℕ) (hkj : k + 1 + j ≤ h) (d : ℕ)
    (wL wR : BitString b → Wire (pyramidInputSize h b) g)
    (hL_tr : ∀ x a₁, p.trace interpretation x (wL a₁) =
      pyramidReachable h b (x ∘ pyramidInputEquiv h b) k j (by omega) a₁)
    (hR_tr : ∀ x a₂, p.trace interpretation x (wR a₂) =
      pyramidReachable h b (x ∘ pyramidInputEquiv h b) k (j + 1) (by omega) a₂)
    (hL_dp : ∀ a₁, p.wireDepths (wL a₁) ≤ d)
    (hR_dp : ∀ a₂, p.wireDepths (wR a₂) ≤ d) :
    ∃ (g' : ℕ) (p' : Program signature (pyramidInputSize h b) g')
      (emb : Wire (pyramidInputSize h b) g → Wire (pyramidInputSize h b) g')
      (wOut : BitString b → Wire (pyramidInputSize h b) g'),
      g' ≤ g + 3 * 8 ^ b ∧
      (∀ x w, p'.trace interpretation x (emb w) = p.trace interpretation x w) ∧
      (∀ w, p'.wireDepths (emb w) = p.wireDepths w) ∧
      (∀ x a, p'.trace interpretation x (wOut a) =
        pyramidReachable h b (x ∘ pyramidInputEquiv h b) (k + 1) j hkj a) ∧
      (∀ a, p'.wireDepths (wOut a) ≤ d + 2 * b + 2) := by
  have hloop : ∀ (m : ℕ) (hm : m ≤ 2 ^ b),
      ∃ (g₁ : ℕ) (p₁ : Program signature (pyramidInputSize h b) g₁)
        (emb₁ : Wire (pyramidInputSize h b) g → Wire (pyramidInputSize h b) g₁)
        (outs : Fin m → Wire (pyramidInputSize h b) g₁),
        g₁ ≤ g + m * (3 * 4 ^ b) ∧
        (∀ x w, p₁.trace interpretation x (emb₁ w) = p.trace interpretation x w) ∧
        (∀ w, p₁.wireDepths (emb₁ w) = p.wireDepths w) ∧
        (∀ x (i : Fin m),
          p₁.trace interpretation x (outs i) =
            pyramidReachable h b (x ∘ pyramidInputEquiv h b) (k + 1) j hkj
              ((BitString.equivFin b).symm ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)) ∧
        (∀ i : Fin m, p₁.wireDepths (outs i) ≤ d + 2 * b + 2) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨g, p, id, Fin.elim0, by omega, fun _ _ => rfl, fun _ => rfl,
        fun _ i => i.elim0, fun i => i.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨g₁, p₁, emb₁, outs, hg₁, htr₁, hdp₁, hev₁, htd₁⟩ := ih (by omega)
      let a := (BitString.equivFin b).symm ⟨m, hm⟩
      obtain ⟨g₂, p₂, emb₂, out, hg₂, htr₂, hdp₂, hev₂, hdl₂⟩ :=
        exists_append_node p₁ k j hkj a d (fun a₁ => emb₁ (wL a₁)) (fun a₂ => emb₁ (wR a₂))
          (fun x a₁ => by rw [htr₁, hL_tr]) (fun x a₂ => by rw [htr₁, hR_tr])
          (fun a₁ => by rw [hdp₁]; exact hL_dp a₁) (fun a₂ => by rw [hdp₁]; exact hR_dp a₂)
      refine ⟨g₂, p₂, emb₂ ∘ emb₁, Fin.snoc (fun i => emb₂ (outs i)) out, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · intro x w
        simp only [Function.comp_apply, htr₂, htr₁]
      · intro w
        simp only [Function.comp_apply, hdp₂, hdp₁]
      · intro x i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [Fin.snoc_last, Fin.val_last]
          exact hev₂ x
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc, htr₂]
          exact hev₁ x i'
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [Fin.snoc_last]
          exact hdl₂
        · simp only [Fin.snoc_castSucc, hdp₂]
          exact htd₁ i'
  obtain ⟨g₁, p₁, emb₁, outs, hg₁, htr₁, hdp₁, hev₁, htd₁⟩ := hloop (2 ^ b) le_rfl
  refine ⟨g₁, p₁, emb₁, fun a => outs (BitString.equivFin b a), ?_, htr₁, hdp₁, ?_, fun a => htd₁ _⟩
  · have h8 : 2 ^ b * (3 * 4 ^ b) = 3 * 8 ^ b := by
      have : 2 ^ b * 4 ^ b = 8 ^ b := by rw [← mul_pow]; rfl
      linarith
    omega
  · intro x a
    simpa only [Fin.eta, Equiv.symm_apply_apply] using hev₁ x (BitString.equivFin b a)

/-- Appending an entire pyramid level `k + 1` (`h - k` vertices). -/
private theorem exists_append_level {h b g : ℕ}
    (p : Program signature (pyramidInputSize h b) g)
    (k : ℕ) (hk : k + 1 ≤ h) (d : ℕ)
    (wPrev : (j : ℕ) → k + j ≤ h → BitString b → Wire (pyramidInputSize h b) g)
    (hPrev_tr : ∀ x j hj a, p.trace interpretation x (wPrev j hj a) =
      pyramidReachable h b (x ∘ pyramidInputEquiv h b) k j hj a)
    (hPrev_dp : ∀ j hj a, p.wireDepths (wPrev j hj a) ≤ d) :
    ∃ (g' : ℕ) (p' : Program signature (pyramidInputSize h b) g')
      (wNext : (j : ℕ) → k + 1 + j ≤ h → BitString b → Wire (pyramidInputSize h b) g'),
      g' ≤ g + (h - k) * (3 * 8 ^ b) ∧
      (∀ x j hj a, p'.trace interpretation x (wNext j hj a) =
        pyramidReachable h b (x ∘ pyramidInputEquiv h b) (k + 1) j hj a) ∧
      (∀ j hj a, p'.wireDepths (wNext j hj a) ≤ d + 2 * b + 2) := by
  have hloop : ∀ (m : ℕ) (hm : m ≤ h - k),
      ∃ (g₁ : ℕ) (p₁ : Program signature (pyramidInputSize h b) g₁)
        (emb₁ : Wire (pyramidInputSize h b) g → Wire (pyramidInputSize h b) g₁)
        (outs : (j : ℕ) → j < m → BitString b → Wire (pyramidInputSize h b) g₁),
        g₁ ≤ g + m * (3 * 8 ^ b) ∧
        (∀ x w, p₁.trace interpretation x (emb₁ w) = p.trace interpretation x w) ∧
        (∀ w, p₁.wireDepths (emb₁ w) = p.wireDepths w) ∧
        (∀ x j (hj : j < m) a,
          p₁.trace interpretation x (outs j hj a) =
            pyramidReachable h b (x ∘ pyramidInputEquiv h b) (k + 1) j (by omega) a) ∧
        (∀ j (hj : j < m) a, p₁.wireDepths (outs j hj a) ≤ d + 2 * b + 2) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨g, p, id, fun _ hj _ => absurd hj (Nat.not_lt_zero _), by omega,
        fun _ _ => rfl, fun _ => rfl,
        fun _ _ hj _ => absurd hj (Nat.not_lt_zero _),
        fun _ hj _ => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨g₁, p₁, emb₁, outs, hg₁, htr₁, hdp₁, hev₁, htd₁⟩ := ih (by omega)
      obtain ⟨g₂, p₂, emb₂, wOut, hg₂, htr₂, hdp₂, hev₂, hdl₂⟩ :=
        exists_append_vertex p₁ k m (by omega) d
          (fun a₁ => emb₁ (wPrev m (by omega) a₁))
          (fun a₂ => emb₁ (wPrev (m + 1) (by omega) a₂))
          (fun x a₁ => by rw [htr₁, hPrev_tr])
          (fun x a₂ => by rw [htr₁, hPrev_tr])
          (fun a₁ => by rw [hdp₁]; exact hPrev_dp _ _ _)
          (fun a₂ => by rw [hdp₁]; exact hPrev_dp _ _ _)
      refine ⟨g₂, p₂, emb₂ ∘ emb₁,
        fun j hj a => if hjm : j < m then emb₂ (outs j hjm a) else wOut a,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · intro x w
        simp only [Function.comp_apply, htr₂, htr₁]
      · intro w
        simp only [Function.comp_apply, hdp₂, hdp₁]
      · intro x j hj a
        by_cases hjm : j < m
        · simp only [hjm, ↓reduceDIte, htr₂]
          exact hev₁ x j hjm a
        · simp only [hjm, ↓reduceDIte]
          have hjeq : j = m := by omega
          subst hjeq
          exact hev₂ x a
      · intro j hj a
        by_cases hjm : j < m
        · simp only [hjm, ↓reduceDIte, hdp₂]
          exact htd₁ j hjm a
        · simp only [hjm, ↓reduceDIte]
          exact hdl₂ a
  obtain ⟨g₁, p₁, -, outs, hg₁, -, -, hev₁, htd₁⟩ := hloop (h - k) le_rfl
  exact ⟨g₁, p₁, fun j hj a => outs j (by omega) a, hg₁,
    fun x j hj a => hev₁ x j (by omega) a,
    fun j hj a => htd₁ j (by omega) a⟩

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

/-- **Explicit linear-size, low-depth monotone circuit upper bound for `pyramidPebbleFn h b`**:
there is a monotone circuit over `Monotone.signature` computing `pyramidPebbleFn h b` with at most
`3 * pyramidInputSize h b` gates and depth at most `(2 * h + 1) * (b + 1)`. -/
theorem exists_monotoneCircuit_pyramidPebbleFn (h b : ℕ) :
    ∃ C : Circuit signature (pyramidInputSize h b) 1,
      C.Computes interpretation (single (pyramidPebbleFn h b)) ∧
      C.size ≤ 3 * pyramidInputSize h b ∧
      C.depth ≤ (2 * h + 1) * (b + 1) := by
  have hlevels : ∀ (k : ℕ) (hk : k ≤ h),
      ∃ (g : ℕ) (p : Program signature (pyramidInputSize h b) g)
        (wLvl : (j : ℕ) → k + j ≤ h → BitString b → Wire (pyramidInputSize h b) g),
        g ≤ (∑ r ∈ Finset.range k, (h - r)) * (3 * 8 ^ b) ∧
        (∀ x j hj a, p.trace interpretation x (wLvl j hj a) =
          pyramidReachable h b (x ∘ pyramidInputEquiv h b) k j hj a) ∧
        (∀ j hj a, p.wireDepths (wLvl j hj a) ≤ k * (2 * b + 2)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, .empty,
        fun j hj a =>
          .input (pyramidInputEquiv h b (.node ⟨0, j, hj⟩ (fun _ => false) (fun _ => false) a)),
        by simp only [Finset.range_zero, Finset.sum_empty, zero_mul, le_rfl],
        fun _ _ _ _ => rfl,
        fun _ _ _ => Nat.zero_le _⟩
    | succ k ih =>
      intro hk
      obtain ⟨g₁, p₁, wPrev, hg₁, htr₁, hdp₁⟩ := ih (by omega)
      obtain ⟨g₂, p₂, wNext, hg₂, htr₂, hdp₂⟩ :=
        exists_append_level p₁ k hk (k * (2 * b + 2)) wPrev htr₁ hdp₁
      refine ⟨g₂, p₂, wNext, ?_, htr₂, fun j hj a => ?_⟩
      · rw [Finset.sum_range_succ, Nat.add_mul]
        exact hg₂.trans (Nat.add_le_add_right hg₁ _)
      · exact (hdp₂ j hj a).trans (by rw [Nat.succ_mul]; linarith)
  obtain ⟨g, p, wTop, hg, htrTop, hdpTop⟩ := hlevels h le_rfl
  have hsinkAnd : ∀ (m : ℕ) (hm : m ≤ 2 ^ b),
      ∃ (g₁ : ℕ) (p₁ : Program signature (pyramidInputSize h b) g₁)
        (emb₁ : Wire (pyramidInputSize h b) g → Wire (pyramidInputSize h b) g₁)
        (terms : Fin m → Wire (pyramidInputSize h b) g₁),
        g₁ ≤ g + m ∧
        (∀ x w, p₁.trace interpretation x (emb₁ w) = p.trace interpretation x w) ∧
        (∀ w, p₁.wireDepths (emb₁ w) = p.wireDepths w) ∧
        (∀ x (i : Fin m),
          let a := (BitString.equivFin b).symm ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
          p₁.trace interpretation x (terms i) =
            (pyramidReachable h b (x ∘ pyramidInputEquiv h b) h 0 (by omega) a &&
             x (pyramidInputEquiv h b (.sink a)))) ∧
        (∀ i : Fin m, p₁.wireDepths (terms i) ≤ h * (2 * b + 2) + 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨g, p, id, Fin.elim0, by omega, fun _ _ => rfl, fun _ => rfl,
        fun _ i => i.elim0, fun i => i.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨g₁, p₁, emb₁, terms, hg₁, htr₁, hdp₁, hev₁, htd₁⟩ := ih (by omega)
      let a := (BitString.equivFin b).symm ⟨m, hm⟩
      obtain ⟨p₂, emb₂, wAnd, htr₂, hdp₂, hev₂, hdl₂⟩ :=
        exists_append_and p₁ (emb₁ (wTop 0 (by omega) a))
          (.input (pyramidInputEquiv h b (.sink a)))
      refine ⟨g₁ + 1, p₂, emb₂ ∘ emb₁, Fin.snoc (fun i => emb₂ (terms i)) wAnd, by omega,
        ?_, ?_, ?_, ?_⟩
      · intro x w
        simp only [Function.comp_apply, htr₂, htr₁]
      · intro w
        simp only [Function.comp_apply, hdp₂, hdp₁]
      · intro x i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [Fin.snoc_last, Fin.val_last]
          rw [hev₂, htr₁, htrTop]
          rfl
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc, htr₂]
          exact hev₁ x i'
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [Fin.snoc_last]
          refine hdl₂.trans ?_
          rw [hdp₁, Program.wireDepths_input]
          have := hdpTop 0 (by omega) a
          omega
        · simp only [Fin.snoc_castSucc, hdp₂]
          exact htd₁ i'
  obtain ⟨g₁, p₁, -, terms, hg₁, -, -, hev₁, htd₁⟩ := hsinkAnd (2 ^ b) le_rfl
  obtain ⟨g₂, p₂, -, out, hg₂, -, -, hev₂, hdl₂⟩ :=
    exists_append_orTree b g₁ p₁ terms (h * (2 * b + 2) + 1) htd₁
  refine ⟨{ program := p₂, outputs := fun _ => out }, ?_, ?_, ?_⟩
  · intro x
    funext j
    rw [Fin.eq_zero j]
    change p₂.trace interpretation x out = pyramidPebbleFn h b x
    rw [hev₂, pyramidPebbleFn, pyramidEval, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi⟩
      rw [hev₁ x i] at hi
      simp only [Bool.and_eq_true] at hi
      exact ⟨(BitString.equivFin b).symm i, hi.1, hi.2⟩
    · rintro ⟨a, hr, hs⟩
      refine ⟨BitString.equivFin b a, ?_⟩
      rw [hev₁]
      simp only [Fin.eta, Equiv.symm_apply_apply, Bool.and_eq_true]
      exact ⟨hr, hs⟩
  · change g₂ ≤ 3 * (pyramidVertexCount h * 8 ^ b + 2 ^ b)
    have hsum := sum_range_sub_le_pyramidVertexCount h h le_rfl
    have hg' : g ≤ pyramidVertexCount h * (3 * 8 ^ b) :=
      hg.trans (Nat.mul_le_mul_right _ hsum)
    linarith [Nat.sub_le (2 ^ b) 1]
  · rw [Circuit.depth_le_iff]
    intro j
    change p₂.wireDepths out ≤ (2 * h + 1) * (b + 1)
    linarith

end Cslib.Circuits.Monotone
