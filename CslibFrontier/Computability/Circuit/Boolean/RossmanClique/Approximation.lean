/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.GateStep
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bottom-up constant-depth `SignedPairDNF` circuit approximation

This module completes the bottom-up constant-depth circuit approximation engine for Rossman's
`k`-clique lower bound [Rossman2008], assembling `CleanDiff` and `GateStep` across `d` nested
vertex-subsampling layers `U_d ⊆ ... ⊆ U_0 = Finset.univ`:

1. **Nested layer expectation (`layerExpect`)**: threads an approximator state through `d` steps
   of Bernoulli(`q`) vertex subsampling and Bernoulli(`p`) exterior-edge sampling, with exact
   unplanted, planted, and vertex-only marginal identities (`layerExpect_unplanted`,
   `layerExpect_planted`, `layerExpect_vertexOnly`).
2. **Program-level layer transition (`extendNot`, `stepApproxState`)**: handles negation gates at
   zero AND/OR cost via `SignedPairDNF.not`, combines depth-`(ℓ + 1)` AND/OR gates via
   `approxAndRaw`, and restricts all active gates to `U'` via `restrictRawSigned`.
3. **Inductive error accumulation (`multiStep_unplanted_le`, `multiStep_planted_le`)**:
   accumulates per-layer unplanted and planted error bounds across `d` nested subsampling layers
   under `ParamsLayerBudget`, feeding directly into `LowerBound.lean`.

## Main definitions

* `Cslib.Circuits.Boolean.RossmanClique.layerExpect`.
* `Cslib.Circuits.Boolean.RossmanClique.widthAt`, `rRaw`, `rPosMax`.
* `Cslib.Circuits.Boolean.RossmanClique.ApproxParams`, `ApproxState`, `baseApproxState`,
  `stepApproxState`.

## Main results

* `Cslib.Circuits.Boolean.RossmanClique.bernExpect_comp`.
* `Cslib.Circuits.Boolean.RossmanClique.layerExpect_unplanted`, `layerExpect_planted`,
  `layerExpect_vertexOnly`.
* `Cslib.Circuits.Boolean.RossmanClique.multiStep_unplanted_le`, `multiStep_planted_le`.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/

public section

namespace Cslib.Circuits.Boolean.RossmanClique

open Finset Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset Cslib.Circuits
  Cslib.Circuits.Boolean

variable {n : ℕ}

/-! ### Section 1: Nested Bernoulli composition and `layerExpect` -/

/-- Composition of two nested Bernoulli subsamplings is a single Bernoulli(`q * q'`) sampling. -/
theorem bernExpect_comp {U : Type*} (s : Finset U) (q q' : ℝ) (f : Finset U → ℝ) :
    bernExpect s q (fun t => bernExpect t q' f) = bernExpect s (q * q') f := by
  classical
  induction s using Finset.induction generalizing f with
  | empty => simp
  | insert u s hu ih =>
    rw [bernExpect_insert hu, bernExpect_insert hu, ih]
    have h1 : bernExpect s q (fun t => bernExpect (insert u t) q' f) =
        (1 - q') * bernExpect s (q * q') f +
          q' * bernExpect s (q * q') (fun t => f (insert u t)) := by
      have hcongr : ∀ t, t ⊆ s →
          bernExpect (insert u t) q' f =
            (1 - q') * bernExpect t q' f + q' * bernExpect t q' (fun G => f (insert u G)) :=
        fun t ht => bernExpect_insert (fun hm => hu (ht hm)) q' f
      rw [bernExpect_congr hcongr, bernExpect_add, bernExpect_mul_const,
        bernExpect_mul_const, ih, ih]
    rw [h1]
    ring

/-- `d`-layer nested vertex-subsampling and exterior-edge expectation threading an arbitrary
approximator state `a : α` through `step U U' G_ext G_step a`. -/
@[expose] def layerExpect {α : Type*}
    (step : Finset (Fin n) → Finset (Fin n) → Finset (Edge n) → Finset (Edge n) → α → α) :
    ℕ → ℝ → ℝ → Finset (Fin n) → Finset (Edge n) → α →
      (Finset (Fin n) → Finset (Edge n) → α → ℝ) → ℝ
  | 0, _, _, U, G_ext, a, f => f U G_ext a
  | d + 1, p, q, U, G_ext, a, f =>
    bernExpect U q fun U' =>
      bernExpect (cliqueEdges U \ cliqueEdges U') p fun G_step =>
        layerExpect step d p q U' (G_ext ∪ G_step) (step U U' G_ext G_step a) f

theorem layerExpect_const {α : Type*}
    (step : Finset (Fin n) → Finset (Fin n) → Finset (Edge n) → Finset (Edge n) → α → α)
    (d : ℕ) (p q c : ℝ) (U : Finset (Fin n)) (G_ext : Finset (Edge n)) (a : α) :
    layerExpect step d p q U G_ext a (fun _ _ _ => c) = c := by
  induction d generalizing U G_ext a with
  | zero => rfl
  | succ d ih =>
    simp only [layerExpect, ih, bernExpect_const]

theorem layerExpect_add {α : Type*}
    (step : Finset (Fin n) → Finset (Fin n) → Finset (Edge n) → Finset (Edge n) → α → α)
    (d : ℕ) (p q : ℝ) (U : Finset (Fin n)) (G_ext : Finset (Edge n)) (a : α)
    (f g : Finset (Fin n) → Finset (Edge n) → α → ℝ) :
    layerExpect step d p q U G_ext a (fun U' G' a' => f U' G' a' + g U' G' a') =
      layerExpect step d p q U G_ext a f + layerExpect step d p q U G_ext a g := by
  induction d generalizing U G_ext a with
  | zero => rfl
  | succ d ih =>
    simp only [layerExpect, ih, bernExpect_add]

theorem layerExpect_mul_const {α : Type*}
    (step : Finset (Fin n) → Finset (Fin n) → Finset (Edge n) → Finset (Edge n) → α → α)
    (d : ℕ) (p q c : ℝ) (U : Finset (Fin n)) (G_ext : Finset (Edge n)) (a : α)
    (f : Finset (Fin n) → Finset (Edge n) → α → ℝ) :
    layerExpect step d p q U G_ext a (fun U' G' a' => c * f U' G' a') =
      c * layerExpect step d p q U G_ext a f := by
  induction d generalizing U G_ext a with
  | zero => rfl
  | succ d ih =>
    simp only [layerExpect, ih, bernExpect_mul_const]

theorem layerExpect_le {α : Type*}
    (step : Finset (Fin n) → Finset (Fin n) → Finset (Edge n) → Finset (Edge n) → α → α)
    (d : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {a : α}
    {f g : Finset (Fin n) → Finset (Edge n) → α → ℝ}
    (h : ∀ U' G' a', f U' G' a' ≤ g U' G' a') :
    layerExpect step d p q U G_ext a f ≤ layerExpect step d p q U G_ext a g := by
  induction d generalizing U G_ext a with
  | zero => exact h U G_ext a
  | succ d ih =>
    refine bernExpect_le_bernExpect hq0 hq1 fun U' _ => ?_
    exact bernExpect_le_bernExpect hp0 hp1 fun G_step _ => ih

theorem layerExpect_abs_sub_le {α : Type*}
    (step : Finset (Fin n) → Finset (Fin n) → Finset (Edge n) → Finset (Edge n) → α → α)
    (d : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (U : Finset (Fin n)) (G_ext : Finset (Edge n)) (a : α)
    (f g : Finset (Fin n) → Finset (Edge n) → α → ℝ) :
    |layerExpect step d p q U G_ext a f - layerExpect step d p q U G_ext a g| ≤
      layerExpect step d p q U G_ext a (fun U' G' a' => |f U' G' a' - g U' G' a'|) := by
  rw [abs_le]
  constructor
  · have h1 := layerExpect_le step d (U := U) (G_ext := G_ext) (a := a) hp0 hp1 hq0 hq1
      (f := g) (g := fun U' G' a' => f U' G' a' + |f U' G' a' - g U' G' a'|)
      (fun U' G' a' => by linarith [neg_abs_le (f U' G' a' - g U' G' a')])
    rw [layerExpect_add] at h1
    linarith
  · have h2 := layerExpect_le step d (U := U) (G_ext := G_ext) (a := a) hp0 hp1 hq0 hq1
      (f := f) (g := fun U' G' a' => g U' G' a' + |f U' G' a' - g U' G' a'|)
      (fun U' G' a' => by linarith [le_abs_self (f U' G' a' - g U' G' a')])
    rw [layerExpect_add] at h2
    linarith

/-- Exact unplanted marginal identity: integrating `G_in ⊆ cliqueEdges U_d` recovers
`bernExpect (cliqueEdges U) p` on `G_ext ∪ G_in`. -/
theorem layerExpect_unplanted {α : Type*}
    (step : Finset (Fin n) → Finset (Fin n) → Finset (Edge n) → Finset (Edge n) → α → α)
    (d : ℕ) (p q : ℝ) (U : Finset (Fin n)) (G_ext : Finset (Edge n)) (a : α)
    (g : Finset (Edge n) → ℝ) :
    layerExpect step d p q U G_ext a
        (fun U' G' _ => bernExpect (cliqueEdges U') p fun G_in => g (G' ∪ G_in)) =
      bernExpect (cliqueEdges U) p fun G_in => g (G_ext ∪ G_in) := by
  induction d generalizing U G_ext a with
  | zero => rfl
  | succ d ih =>
    simp only [layerExpect, ih]
    have hcongr : ∀ U', U' ⊆ U →
        bernExpect (cliqueEdges U \ cliqueEdges U') p (fun G_step =>
          bernExpect (cliqueEdges U') p (fun G_in => g (G_ext ∪ G_step ∪ G_in))) =
          bernExpect (cliqueEdges U) p (fun G_in => g (G_ext ∪ G_in)) := by
      intro U' hU'
      have hsub : cliqueEdges U' ⊆ cliqueEdges U := cliqueEdges_mono hU'
      have hsplit : cliqueEdges U = (cliqueEdges U \ cliqueEdges U') ∪ cliqueEdges U' :=
        (sdiff_union_of_subset hsub).symm
      conv_rhs => rw [hsplit]
      rw [bernExpect_union_of_disjoint disjoint_sdiff_self_left]
      exact bernExpect_congr fun G_step _ => bernExpect_congr fun G_in _ => by
        rw [union_assoc]
    rw [bernExpect_congr hcongr, bernExpect_const]

/-- Exact planted marginal identity: integrating `G_in` and summing over `X ∈ U_d.powersetCard k`
scales the ambient sum on `U` by `(q ^ k) ^ d`. -/
theorem layerExpect_planted {α : Type*}
    (step : Finset (Fin n) → Finset (Fin n) → Finset (Edge n) → Finset (Edge n) → α → α)
    (d k : ℕ) (p q : ℝ) (U : Finset (Fin n)) (G_ext : Finset (Edge n)) (a : α)
    (h : Finset (Edge n) → Finset (Fin n) → ℝ) :
    layerExpect step d p q U G_ext a (fun U' G' _ =>
        bernExpect (cliqueEdges U') p fun G_in =>
          ∑ X ∈ U'.powersetCard k, h (G' ∪ G_in) X) =
      (q ^ k) ^ d * bernExpect (cliqueEdges U) p (fun G_in =>
        ∑ X ∈ U.powersetCard k, h (G_ext ∪ G_in) X) := by
  induction d generalizing U G_ext a with
  | zero => simp [layerExpect]
  | succ d ih =>
    simp only [layerExpect, ih, bernExpect_mul_const]
    rw [pow_succ]
    have hcongr : ∀ U', U' ⊆ U →
        bernExpect (cliqueEdges U \ cliqueEdges U') p (fun G_step =>
          bernExpect (cliqueEdges U') p (fun G_in =>
            ∑ X ∈ U'.powersetCard k, h (G_ext ∪ G_step ∪ G_in) X)) =
        bernExpect (cliqueEdges U) p (fun G_in =>
          ∑ X ∈ U.powersetCard k, if X ⊆ U' then h (G_ext ∪ G_in) X else 0) := by
      intro U' hU'
      have hsub : cliqueEdges U' ⊆ cliqueEdges U := cliqueEdges_mono hU'
      have hsplit : cliqueEdges U = (cliqueEdges U \ cliqueEdges U') ∪ cliqueEdges U' :=
        (sdiff_union_of_subset hsub).symm
      conv_rhs => rw [hsplit]
      rw [bernExpect_union_of_disjoint disjoint_sdiff_self_left]
      refine bernExpect_congr fun G_step _ => bernExpect_congr fun G_in _ => ?_
      rw [← sum_filter]
      have hflt : (U.powersetCard k).filter (· ⊆ U') = U'.powersetCard k := by
        ext X
        simp only [mem_filter, mem_powersetCard]
        exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨hx.1.trans hU', hx.2⟩, hx.1⟩⟩
      rw [hflt]
      exact sum_congr rfl fun _ _ => by rw [union_assoc]
    rw [bernExpect_congr hcongr, mul_assoc]
    congr 1
    rw [bernExpect_congr fun U' _ => bernExpect_sum _ _ _ _, bernExpect_sum,
      bernExpect_sum]
    rw [mul_sum]
    refine sum_congr rfl fun X hX => ?_
    have hXU : X ⊆ U := (mem_powersetCard.mp hX).1
    have hXk : X.card = k := (mem_powersetCard.mp hX).2
    have hswap : ∀ U',
        bernExpect (cliqueEdges U) p (fun G_in => if X ⊆ U' then h (G_ext ∪ G_in) X else 0) =
        (if X ⊆ U' then (1 : ℝ) else 0) *
          bernExpect (cliqueEdges U) p (fun G_in => h (G_ext ∪ G_in) X) := by
      intro U'
      by_cases hU : X ⊆ U'
      · simp only [hU, ↓reduceIte, one_mul]
      · simp only [hU, ↓reduceIte, zero_mul, bernExpect_const]
    rw [bernExpect_congr fun U' _ => hswap U']
    have hpull : bernExpect U q (fun U' =>
        (if X ⊆ U' then (1 : ℝ) else 0) *
          bernExpect (cliqueEdges U) p (fun G_in => h (G_ext ∪ G_in) X)) =
        bernExpect (cliqueEdges U) p (fun G_in => h (G_ext ∪ G_in) X) *
          bernProb U q (fun U' => X ⊆ U') := by
      rw [bernProb, ← bernExpect_mul_const]
      exact bernExpect_congr fun U' _ => by by_cases hX' : X ⊆ U' <;> simp [hX']
    rw [hpull, bernProb_subset hXU, hXk, mul_comm]

/-- Exact vertex-set-only marginal identity: functions depending solely on `U_d` average under
`bernExpect U (q ^ d)`. -/
theorem layerExpect_vertexOnly {α : Type*}
    (step : Finset (Fin n) → Finset (Fin n) → Finset (Edge n) → Finset (Edge n) → α → α)
    (d : ℕ) (p q : ℝ) (U : Finset (Fin n)) (G_ext : Finset (Edge n)) (a : α)
    (φ : Finset (Fin n) → ℝ) :
    layerExpect step d p q U G_ext a (fun U' _ _ => φ U') = bernExpect U (q ^ d) φ := by
  induction d generalizing U G_ext a with
  | zero =>
    simp only [layerExpect, pow_zero]
    -- At `d = 0`, `q ^ 0 = 1`, so `bernExpect U 1 φ = φ U`
    classical
    induction U using Finset.induction generalizing φ with
    | empty => simp
    | insert u s hu ih =>
      rw [bernExpect_insert hu]
      simp only [sub_self, zero_mul, one_mul, zero_add]
      exact ih (fun G => φ (insert u G))
  | succ d ih =>
    simp only [layerExpect, ih, bernExpect_const, bernExpect_comp, pow_succ']

/-- `bernExpect U q (fun U' => U'.card.choose k) = q ^ k * U.card.choose k`. -/
theorem bernExpect_choose (U : Finset (Fin n)) (k : ℕ) (q : ℝ) :
    bernExpect U q (fun U' => (U'.card.choose k : ℝ)) = q ^ k * (U.card.choose k : ℝ) := by
  have h1 := layerExpect_planted (n := n) (α := Unit) (fun _ _ _ _ _ => ()) 1 k 0 q U ∅ ()
    (fun _ _ => 1)
  simp only [layerExpect, sum_const, card_powersetCard, nsmul_eq_mul, mul_one,
    bernExpect_const, pow_one] at h1
  exact h1

/-! ### Section 2: Width schedule, `extendNot`, and program-level layer transition -/

/-- Raw width after `approxAndRaw` with branching depth `s` and child width `r`. -/
@[expose] def rRaw (s r : ℕ) : ℕ :=
  s * r + s * ((s + 1) * r + r)

/-- Width schedule across depth layers `ℓ = 0, 1, ..., d`. -/
@[expose] def widthAt (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | ℓ + 1 => (s + 1) * (s * rRaw s (widthAt s ℓ))

theorem widthAt_pos {s : ℕ} (hs : 1 ≤ s) (ℓ : ℕ) : 1 ≤ widthAt s ℓ := by
  induction ℓ with
  | zero => exact le_rfl
  | succ ℓ ih =>
    unfold widthAt rRaw
    have h1 : 1 ≤ s * widthAt s ℓ := Nat.mul_pos hs ih
    have h2 : 1 ≤ s * (s * widthAt s ℓ + s * ((s + 1) * widthAt s ℓ + widthAt s ℓ)) :=
      Nat.mul_pos hs (by omega)
    exact Nat.mul_pos (Nat.succ_pos s) h2

private theorem r_le_rRaw {s r : ℕ} (hs : 1 ≤ s) : r ≤ rRaw s r := by
  unfold rRaw
  have : r ≤ s * r := Nat.le_mul_of_pos_left r hs
  omega

theorem widthAt_mono {s : ℕ} (hs : 1 ≤ s) {a b : ℕ} (h : a ≤ b) :
    widthAt s a ≤ widthAt s b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i m _
    refine ih.trans ?_
    change widthAt s m ≤ (s + 1) * (s * rRaw s (widthAt s m))
    have h1 : widthAt s m ≤ rRaw s (widthAt s m) := r_le_rRaw hs
    have h2 : rRaw s (widthAt s m) ≤ s * rRaw s (widthAt s m) :=
      Nat.le_mul_of_pos_left _ hs
    have h3 : s * rRaw s (widthAt s m) ≤ (s + 1) * (s * rRaw s (widthAt s m)) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
    omega

/-- Maximum `rPos` across all layers `0 .. d`. -/
@[expose] def rPosMax (s d : ℕ) : ℕ :=
  (s + 1) * widthAt s d

/-- Parameter bundle for a `d`-layer bottom-up approximation run on `n` vertices. -/
structure ApproxParams where
  /-- Clique size `k ≥ 3`. -/
  k : ℕ
  /-- Circuit AND/OR depth bound `d`. -/
  d : ℕ
  /-- Branching depth `s ≥ 1`. -/
  s : ℕ
  /-- Edge threshold probability `p = n ^ (-cliqueAlpha k)`. -/
  p : ℝ
  /-- Per-layer vertex retention probability `q = n ^ (-βStep)`. -/
  q : ℝ
  /-- Layer invariant spread `γ = n ^ (-ε_γ)`. -/
  γ : ℝ
  /-- Post-shrink spread `γShrunk = n ^ (-ε_sh)`. -/
  γShrunk : ℝ
  /-- Heavy-term fraction `τ = n ^ (-δ / 2)`. -/
  τ : ℝ
  /-- Threshold ratio `L = n ^ δ`. -/
  L : ℝ
  /-- Per-layer vertex subsampling exponent `βStep`. -/
  βStep : ℝ
  /-- Moment parameter `m`. -/
  m : ℕ

/-- Geometric `greedyClean` threshold schedule `thresh t = L ^ (rPosMax s d - t)`. -/
@[expose] def ApproxParams.thresh (P : ApproxParams) (t : ℕ) : ℝ :=
  P.L ^ (rPosMax P.s P.d - t)

/-- Vertex-size lower bound at layer `ℓ`: `(1 / 4) ^ ℓ * n ^ (1 - ℓ * βStep)`. -/
@[expose] noncomputable def sizeThresh (n : ℕ) (βStep : ℝ) (ℓ : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ ℓ * (n : ℝ) ^ (1 - (ℓ : ℝ) * βStep)

/-- Extend values on input wires and non-`.not` gates across `.not` gates in topological order. -/
private def extendNot {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    (inVal : Fin (edgeCount n) → SignedPairDNF n)
    (gateVal : Fin g → SignedPairDNF n) : Wire (edgeCount n) g → SignedPairDNF n :=
  let gateRec : ∀ j : ℕ, j < g → SignedPairDNF n :=
    Nat.strongRec fun j ih hj =>
      let k : Fin g := ⟨j, hj⟩
      if hop : (prog.lines k).op = .not then
        match hw : (prog.lines k).wires ⟨0, by simp [hop]⟩ with
        | .input i => (inVal i).not
        | .gate j' => (ih j'.val (prog.lt_of_lines_wires_eq_gate k _ j' hw) j'.isLt).not
      else
        gateVal k
  Wire.elim inVal fun k => gateRec k.val k.isLt

private theorem extendNot_input {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    (inVal : Fin (edgeCount n) → SignedPairDNF n)
    (gateVal : Fin g → SignedPairDNF n) (i : Fin (edgeCount n)) :
    extendNot prog inVal gateVal (.input i) = inVal i :=
  rfl

private theorem extendNot_gate_not {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    (inVal : Fin (edgeCount n) → SignedPairDNF n)
    (gateVal : Fin g → SignedPairDNF n) (k : Fin g) (hop : (prog.lines k).op = .not) :
    extendNot prog inVal gateVal (.gate k) =
      (extendNot prog inVal gateVal ((prog.lines k).wires ⟨0, by simp [hop]⟩)).not := by
  unfold extendNot
  dsimp only [Wire.elim]
  rw [Nat.strongRec]
  simp only [hop, ↓reduceDIte]
  cases hw : (prog.lines k).wires ⟨0, by simp [hop]⟩ with
  | input i => rfl
  | gate j' => rfl

private theorem extendNot_gate_ne_not {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    (inVal : Fin (edgeCount n) → SignedPairDNF n)
    (gateVal : Fin g → SignedPairDNF n) (k : Fin g) (hop : (prog.lines k).op ≠ .not) :
    extendNot prog inVal gateVal (.gate k) = gateVal k := by
  unfold extendNot
  dsimp only [Wire.elim]
  rw [Nat.strongRec]
  simp only [hop, ↓reduceDIte]

/-- Approximator state threaded through `layerExpect`. -/
structure ApproxState (n g : ℕ) where
  /-- Current depth layer `ℓ`. -/
  level : ℕ
  /-- Current `SignedPairDNF` approximator on every wire of depth `≤ level`. -/
  wireApprox : Wire (edgeCount n) g → SignedPairDNF n
  /-- Whether all subsampling/shrink invariants held up through `level`. -/
  allGood : Bool

/-- Initial layer-0 approximator state on `(univ, ∅)`: exact on all depth-0 wires. -/
noncomputable def baseApproxState {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g) : ApproxState n g where
  level := 0
  wireApprox := extendNot prog (fun i => SignedPairDNF.edgeLit ((edgeEquiv n).symm i))
    (fun _ => SignedPairDNF.const false)
  allGood := true

@[simp] theorem baseApproxState_level {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g) :
    (baseApproxState prog).level = 0 := by
  unfold baseApproxState; rfl

@[simp] theorem baseApproxState_allGood {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g) :
    (baseApproxState prog).allGood = true := by
  unfold baseApproxState; rfl

/-- Normalized child list for one line of a program (negating children for `.or`). -/
private def gateChildrenLine {g : ℕ} (prev : Wire (edgeCount n) g → SignedPairDNF n)
    (l : Line Unbounded.signature (edgeCount n) g) : List (SignedPairDNF n) :=
  match l with
  | ⟨.and _, wires⟩ => List.ofFn fun a => prev (wires a)
  | ⟨.or _, wires⟩ => List.ofFn fun a => (prev (wires a)).not
  | ⟨.not, _⟩ => []

/-- Normalized child list for an `.and` or `.or` gate (negating children for `.or`). -/
private def gateChildren {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    (prev : Wire (edgeCount n) g → SignedPairDNF n) (k : Fin g) : List (SignedPairDNF n) :=
  gateChildrenLine prev (prog.lines k)

private theorem mem_gateChildrenLine_exists {g : ℕ}
    (prev : Wire (edgeCount n) g → SignedPairDNF n)
    (l : Line Unbounded.signature (edgeCount n) g) {S : SignedPairDNF n}
    (hS : S ∈ gateChildrenLine prev l) :
    ∃ a : Fin (Unbounded.signature.Arity l.op),
      S = prev (l.wires a) ∨ S = (prev (l.wires a)).not := by
  rcases l with ⟨op, wires⟩
  cases op with
  | not => cases hS
  | and m =>
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hS
    exact ⟨a, Or.inl rfl⟩
  | or m =>
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hS
    exact ⟨a, Or.inr rfl⟩

private theorem mem_gateChildren_exists {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    (prev : Wire (edgeCount n) g → SignedPairDNF n) (k : Fin g) {S : SignedPairDNF n}
    (hS : S ∈ gateChildren prog prev k) :
    ∃ a : Fin (Unbounded.signature.Arity (prog.lines k).op),
      S = prev ((prog.lines k).wires a) ∨ S = (prev ((prog.lines k).wires a)).not :=
  mem_gateChildrenLine_exists prev (prog.lines k) hS

private theorem gateChildrenLine_eval_and {g : ℕ} (prev : Wire (edgeCount n) g → SignedPairDNF n)
    {l : Line Unbounded.signature (edgeCount n) g} {m : ℕ} (hop : l.op = .and m)
    (G : Finset (Edge n)) :
    (∀ S ∈ gateChildrenLine prev l, S.eval G = true) ↔
      ∀ a, (prev (l.wires a)).eval G = true := by
  rcases l with ⟨op, wires⟩
  cases hop
  simp only [gateChildrenLine, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]

private theorem gateChildrenLine_eval_or {g : ℕ} (prev : Wire (edgeCount n) g → SignedPairDNF n)
    {l : Line Unbounded.signature (edgeCount n) g} {m : ℕ} (hop : l.op = .or m)
    (G : Finset (Edge n)) :
    (∀ S ∈ gateChildrenLine prev l, S.eval G = true) ↔
      ∀ a, (prev (l.wires a)).eval G = false := by
  rcases l with ⟨op, wires⟩
  cases hop
  simp only [gateChildrenLine, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    SignedPairDNF.eval_not, Bool.not_eq_true']

/-- Unshrunk raw `SignedPairDNF` for a non-`.not` gate `k` at layer `ℓ → ℓ + 1`. -/
private noncomputable def rawGateAt {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    (P : ApproxParams) (U : Finset (Fin n)) (st : ApproxState n g) (k : Fin g) :
    SignedPairDNF n :=
  if prog.depthsWith Unbounded.andOrCost k ≤ st.level then
    st.wireApprox (.gate k)
  else if prog.depthsWith Unbounded.andOrCost k = st.level + 1 then
    match (prog.lines k).op with
    | .and _ =>
      ⟨false, approxAndRaw (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
        (gateChildren prog st.wireApprox k)⟩
    | .or _ =>
      ⟨true, approxAndRaw (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
        (gateChildren prog st.wireApprox k)⟩
    | .not => SignedPairDNF.const false
  else
    SignedPairDNF.const false

/-- Good subsampling/shrink event for stepping `(U, st) → (U', G_step)`. -/
private def StepGood {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    (P : ApproxParams) (U U' : Finset (Fin n)) (G_step : Finset (Edge n))
    (st : ApproxState n g) : Prop :=
  sizeThresh n P.βStep (st.level + 1) ≤ (U'.card : ℝ) ∧ P.k ≤ U'.card ∧
    ∀ k : Fin g, prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 →
      (prog.lines k).op ≠ .not →
      ShrinkGoodFor U' G_step P.p P.γShrunk (rawGateAt prog P U st k).body

/-- One-layer state transition `stepApproxState`. -/
noncomputable def stepApproxState {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    (P : ApproxParams) (U U' : Finset (Fin n)) (G_ext G_step : Finset (Edge n))
    (st : ApproxState n g) : ApproxState n g :=
  open scoped Classical in
  let inVal' : Fin (edgeCount n) → SignedPairDNF n := fun i =>
    let e := (edgeEquiv n).symm i
    if e ∈ cliqueEdges U' then SignedPairDNF.edgeLit e
    else SignedPairDNF.const (decide (e ∈ G_ext ∪ G_step))
  let gateVal' : Fin g → SignedPairDNF n := fun k =>
    if prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 then
      restrictRawSigned U' G_step P.s (rawGateAt prog P U st k)
    else SignedPairDNF.const false
  ⟨st.level + 1, extendNot prog inVal' gateVal',
   st.allGood && decide (StepGood prog P U U' G_step st)⟩

@[simp] theorem stepApproxState_level {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    (P : ApproxParams) (U U' : Finset (Fin n)) (G_ext G_step : Finset (Edge n))
    (st : ApproxState n g) :
    (stepApproxState prog P U U' G_ext G_step st).level = st.level + 1 := by
  unfold stepApproxState; rfl

/-! ### Section 3: Structural invariant, exact evaluation, and `SmallOn` step -/

/-- Structural well-formedness invariant on `(U, G_ext, st)`. -/
@[expose] def StateValid {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    (P : ApproxParams) (U : Finset (Fin n)) (G_ext : Finset (Edge n))
    (st : ApproxState n g) : Prop :=
  st.level ≤ P.d ∧ Disjoint G_ext (cliqueEdges U) ∧
    (∀ i : Fin (edgeCount n), (st.wireApprox (.input i)).body.hasNeg = false) ∧
    (st.allGood = true →
      sizeThresh n P.βStep st.level ≤ (U.card : ℝ) ∧ P.k ≤ U.card ∧
      ∀ w : Wire (edgeCount n) g, prog.wireDepthsWith Unbounded.andOrCost w ≤ st.level →
        (st.wireApprox w).body.WellFormed (cliqueEdges U) P.p P.γ (widthAt P.s st.level))

/-- Semantic agreement on every wire of depth `≤ st.level`. -/
@[expose] def AllAgree {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    (G_ext G_in E_X : Finset (Edge n)) (st : ApproxState n g) : Prop :=
  ∀ w : Wire (edgeCount n) g, prog.wireDepthsWith Unbounded.andOrCost w ≤ st.level →
    (st.wireApprox w).eval (G_in ∪ E_X) =
      prog.trace Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ E_X)) w

/-- `SmallOn` invariant across all wires of depth `≤ st.level`: `ChildSmallOrLit` on depth `0`,
and full `PairDNF.SmallOn` on every wire of depth `≥ 1`. -/
@[expose] def AllSmall {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    (k : ℕ) (G_in E_X : Finset (Edge n)) (st : ApproxState n g) : Prop :=
  ∀ w : Wire (edgeCount n) g, prog.wireDepthsWith Unbounded.andOrCost w ≤ st.level →
    ChildSmallOrLit k G_in E_X (st.wireApprox w) ∧
      (1 ≤ prog.wireDepthsWith Unbounded.andOrCost w →
        (st.wireApprox w).body.SmallOn k G_in E_X)

/-- Numeric conditions on `ApproxParams` guaranteeing `StateValid` preservation and clean bounds. -/
structure ParamsStepOK (n : ℕ) (P : ApproxParams) : Prop where
  hk : 3 ≤ P.k
  hs : 1 ≤ P.s
  hn : P.k ≤ n
  hp0 : 0 ≤ P.p
  hp1 : P.p ≤ 1
  hq0 : 0 ≤ P.q
  hq1 : P.q ≤ 1
  hγ0 : 0 ≤ P.γ
  hγ1 : P.γ ≤ 1
  hpγ : P.p ≤ P.γ
  hγsh0 : 0 < P.γShrunk
  hτ0 : 0 < P.τ
  hτ1 : P.τ ≤ 1
  hL1 : 1 ≤ P.L
  hβ0 : 0 ≤ P.βStep
  hγ_clean : ∀ ℓ < P.d,
    let r := widthAt P.s ℓ
    (2 : ℝ) ^ (P.s * r + P.s * ((P.s + 1) * r + r) + (P.s + 1) * r) * P.γ *
      P.τ⁻¹ ^ ((P.s + 1) * r) ≤ 1
  hγ_sh_sm : ∀ ℓ < P.d,
    let r' := rRaw P.s (widthAt P.s ℓ)
    P.γShrunk * ((2 : ℝ) ^ (2 * P.s * r' + 1)) ^ P.s ≤ 1
  hγ_sh_out : ∀ ℓ < P.d,
    let r' := rRaw P.s (widthAt P.s ℓ)
    P.γShrunk * ((2 : ℝ) ^ (2 * P.s * r' + 1)) ^ P.s *
      ((2 : ℝ) ^ (2 * ((P.s + 1) * (P.s * r')) + 2)) ^ (P.s + 1) ≤ P.γ

private theorem ApproxParams.thresh_antitone {P : ApproxParams} (hL : 1 ≤ P.L) :
    Antitone P.thresh := by
  intro a b hab
  exact pow_le_pow_right₀ hL (Nat.sub_le_sub_left hab _)

private theorem ApproxParams.thresh_one_le {P : ApproxParams} (hL : 1 ≤ P.L) (t : ℕ) :
    1 ≤ P.thresh t :=
  one_le_pow₀ hL

theorem ApproxParams.thresh_nonneg {P : ApproxParams} (hL : 1 ≤ P.L) (t : ℕ) :
    0 ≤ P.thresh t :=
  le_trans zero_le_one (one_le_pow₀ hL)

private theorem not_gate_child_depth_le {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    (k : Fin g) (hop : (prog.lines k).op = .not) :
    prog.wireDepthsWith Unbounded.andOrCost ((prog.lines k).wires ⟨0, by simp [hop]⟩) ≤
      prog.depthsWith Unbounded.andOrCost k := by
  have hc := prog.wireDepthsWith_lines_add_le Unbounded.andOrCost k ⟨0, by simp [hop]⟩
  simpa [hop, Unbounded.andOrCost] using hc

private theorem wire_induction_depth_zero {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    {Q : Wire (edgeCount n) g → Prop}
    (hin : ∀ i, Q (.input i))
    (hnot : ∀ k (hop : (prog.lines k).op = .not),
      Q ((prog.lines k).wires ⟨0, by simp [hop]⟩) → Q (.gate k))
    {w : Wire (edgeCount n) g} (hw : prog.wireDepthsWith Unbounded.andOrCost w ≤ 0) : Q w := by
  refine prog.wire_induction
    (P := fun w => prog.wireDepthsWith Unbounded.andOrCost w ≤ 0 → Q w) ?_ ?_ w hw
  · intro i _; exact hin i
  · intro k ih hk0
    by_cases hop : (prog.lines k).op = .not
    · exact hnot k hop (ih ⟨0, by simp [hop]⟩ ((not_gate_child_depth_le prog k hop).trans hk0))
    · have hc := prog.cost_le_depthsWith Unbounded.andOrCost k
      rw [Unbounded.andOrCost_eq_one_of_ne_not hop] at hc
      have : prog.depthsWith Unbounded.andOrCost k ≤ 0 := hk0
      omega

private theorem gateChildren_wellFormed {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hgood : st.allGood = true)
    {k : Fin g} (heq : prog.depthsWith Unbounded.andOrCost k = st.level + 1)
    (hne : (prog.lines k).op ≠ .not) :
    ∀ S ∈ gateChildren prog st.wireApprox k,
      S.body.WellFormed (cliqueEdges U) P.p P.γ (widthAt P.s st.level) := by
  intro S hS
  obtain ⟨a, rfl | rfl⟩ := mem_gateChildren_exists prog st.wireApprox k hS <;>
  · have hc := prog.wireDepthsWith_lines_add_le Unbounded.andOrCost k a
    rw [Unbounded.andOrCost_eq_one_of_ne_not hne] at hc
    exact (hval.2.2.2 hgood).2.2 _ (by omega)

private theorem rawGateAt_body_eq_approxAndRaw {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    (P : ApproxParams) (U : Finset (Fin n)) (st : ApproxState n g)
    {k : Fin g} (heq : prog.depthsWith Unbounded.andOrCost k = st.level + 1)
    (hne : (prog.lines k).op ≠ .not) :
    (rawGateAt prog P U st k).body =
      approxAndRaw (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
        (gateChildren prog st.wireApprox k) := by
  cases hop' : (prog.lines k).op with
  | not => exact absurd hop' hne
  | and _ => simp [rawGateAt, heq, hop']
  | or _ => simp [rawGateAt, heq, hop']

/-- Base layer `0` satisfies `StateValid`, `AllAgree`, and `AllSmall` deterministically. -/
theorem baseApproxState_valid_agree_small {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g) {P : ApproxParams}
    (hP : ParamsStepOK n P) (G_in E_X : Finset (Edge n)) :
    StateValid prog P univ ∅ (baseApproxState prog) ∧
      AllAgree prog ∅ G_in E_X (baseApproxState prog) ∧
      AllSmall prog P.k G_in E_X (baseApproxState prog) := by
  have hwf_lit : ∀ e : Edge n,
      (SignedPairDNF.edgeLit e).body.WellFormed (cliqueEdges (univ : Finset (Fin n)))
        P.p P.γ (widthAt P.s 0) := by
    intro e
    refine ⟨?_, isSpread_singleton hP.hp0 hP.hp1 hP.hpγ {e}, ?_⟩
    · intro A hA
      obtain rfl := mem_singleton.mp hA
      exact ⟨singleton_nonempty e, by simp [widthAt], by simp⟩
    · intro A _
      exact ⟨fun _ h => absurd h (notMem_empty _), isSpread_empty hP.hγ0,
        fun _ h => absurd h (notMem_empty _)⟩
  refine ⟨⟨Nat.zero_le _, disjoint_empty_left _, fun i => ?_, fun _ => ⟨?_, ?_, ?_⟩⟩, ?_, ?_⟩
  · exact PairDNF.hasNeg_eq_false_iff.mpr fun _ _ => rfl
  · simp [sizeThresh, baseApproxState]
  · simpa using hP.hn
  · intro w hw
    refine wire_induction_depth_zero prog
      (Q := fun w => ((baseApproxState prog).wireApprox w).body.WellFormed (cliqueEdges univ)
        P.p P.γ (widthAt P.s 0))
      (fun i => hwf_lit ((edgeEquiv n).symm i))
      (fun k hop ih => by
        dsimp only [baseApproxState]; rwa [extendNot_gate_not prog _ _ k hop]) hw
  · intro w hw
    refine wire_induction_depth_zero prog
      (Q := fun w => ((baseApproxState prog).wireApprox w).eval (G_in ∪ E_X) =
        prog.trace Unbounded.interpretation (toBitString (∅ ∪ G_in ∪ E_X)) w)
      (fun i => ?_) (fun k hop ih => ?_) hw
    · dsimp only [baseApproxState]
      have hi : i = edgeEquiv n ((edgeEquiv n).symm i) := ((edgeEquiv n).apply_symm_apply i).symm
      rw [extendNot_input, Program.trace_input, SignedPairDNF.eval_edgeLit]
      conv_rhs => rw [hi]
      rw [toBitString_edgeEquiv, empty_union]
    · dsimp only [baseApproxState]
      rw [extendNot_gate_not prog _ _ k hop, SignedPairDNF.eval_not,
        prog.trace_gate, Unbounded.interpretation_of_op_eq_not hop]
      exact congrArg (!·) ih
  · intro w hw
    have hw0 : prog.wireDepthsWith Unbounded.andOrCost w ≤ 0 := hw
    refine ⟨wire_induction_depth_zero prog
      (Q := fun w => ChildSmallOrLit P.k G_in E_X ((baseApproxState prog).wireApprox w))
      (fun i => ?_) (fun k hop ih => by
        dsimp only [baseApproxState]; rwa [extendNot_gate_not prog _ _ k hop]) hw0,
      fun hge => by omega⟩
    right
    intro A hA
    change A ∈ ({ {(edgeEquiv n).symm i} } : PosDNF n) at hA
    exact ⟨⟨(edgeEquiv n).symm i, mem_singleton.mp hA⟩, rfl⟩

/-- Raw well-formedness of `rawGateAt` for every non-`.not` gate of depth `≤ st.level + 1`. -/
private theorem rawGateAt_wellFormed {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} (hP : ParamsStepOK n P)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true)
    (k : Fin g) (hkd : prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1)
    (hop : (prog.lines k).op ≠ .not) :
    let r := widthAt P.s st.level
    let rPos := (P.s + 1) * r
    let rOut := rRaw P.s r
    let M := cleanSpreadBound rPos (P.thresh 0 + 1)
    let M_dom := max P.γ (((2 : ℝ) ^ (2 * (2 * rOut) + 2) * (1 + M)) ^ P.s *
      ((2 : ℝ) ^ rOut * (1 + P.γ * ((2 : ℝ) ^ (2 * P.s * r + 1)) ^ P.s)))
    let M_neg := max P.γ M
    RawPairDNF.WellFormed (cliqueEdges U) P.p M_dom M_neg rOut (rawGateAt prog P U st k).body := by
  intro r rPos rOut M M_dom M_neg
  have hwf_all := (hval.2.2.2 hgood).2.2
  have hM_ge : P.γ ≤ M_dom := le_max_left _ _
  have hMn_ge : P.γ ≤ M_neg := le_max_left _ _
  have hr_pos : 1 ≤ r := widthAt_pos hP.hs st.level
  by_cases hle : prog.depthsWith Unbounded.andOrCost k ≤ st.level
  · have hReq : (rawGateAt prog P U st k).body = (st.wireApprox (.gate k)).body := by
      simp [rawGateAt, hle]
    rw [hReq]
    have hwf := hwf_all (.gate k) hle
    have hrle : r ≤ rOut := r_le_rRaw hP.hs
    refine ⟨fun A hA => ⟨(hwf.1 A hA).2.1.trans hrle, (hwf.1 A hA).2.2⟩,
      hwf.2.1.mono_gamma hM_ge,
      fun A hA => ⟨fun B hB => ⟨((hwf.2.2 A hA).1 B hB).1, ((hwf.2.2 A hA).1 B hB).2.1.trans hrle,
          ((hwf.2.2 A hA).1 B hB).2.2⟩,
        (hwf.2.2 A hA).2.1.mono_gamma hMn_ge, (hwf.2.2 A hA).2.2⟩⟩
  · have heq : prog.depthsWith Unbounded.andOrCost k = st.level + 1 := by omega
    rw [rawGateAt_body_eq_approxAndRaw prog P U st heq hop]
    have hraw := approxAndRaw_wellFormed (V := cliqueEdges U) (p := P.p) (γ := P.γ) (τ := P.τ)
      (s := P.s) (r := r) (thresh := P.thresh) (children := gateChildren prog st.wireApprox k)
      hP.hp0 hP.hp1 hP.hγ0 hP.hγ1 hP.hτ0 hP.hτ1 hr_pos
      (P.thresh_antitone hP.hL1) (fun t _ => P.thresh_one_le hP.hL1 t)
      (P.thresh_nonneg hP.hL1) (gateChildren_wellFormed prog hval hgood heq hop)
      (hP.hγ_clean st.level hlt)
    have hM_ge2 : ((2 : ℝ) ^ (2 * (2 * rOut) + 2) * (1 + M)) ^ P.s *
        ((2 : ℝ) ^ rOut * (1 + P.γ * ((2 : ℝ) ^ (2 * P.s * r + 1)) ^ P.s)) ≤ M_dom :=
      le_max_right _ _
    have hMn_ge2 : M ≤ M_neg := le_max_right _ _
    exact ⟨hraw.1, hraw.2.1.mono_gamma hM_ge2, fun A hA =>
      ⟨(hraw.2.2 A hA).1, (hraw.2.2 A hA).2.1.mono_gamma hMn_ge2, (hraw.2.2 A hA).2.2⟩⟩

/-- `stepApproxState` preserves `StateValid`. -/
theorem stepApproxState_valid {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} (hP : ParamsStepOK n P)
    {U U' : Finset (Fin n)} {G_ext G_step : Finset (Edge n)} {st : ApproxState n g}
    (hU' : U' ⊆ U) (hGstep : G_step ⊆ cliqueEdges U \ cliqueEdges U')
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) :
    StateValid prog P U' (G_ext ∪ G_step) (stepApproxState prog P U U' G_ext G_step st) := by
  have hdisj : Disjoint (G_ext ∪ G_step) (cliqueEdges U') :=
    disjoint_union_left.mpr ⟨disjoint_of_subset_right (cliqueEdges_mono hU') hval.2.1,
      disjoint_of_subset_left hGstep disjoint_sdiff_self_left⟩
  refine ⟨by dsimp only [stepApproxState]; omega, hdisj, fun i => ?_, fun hgood' => ?_⟩
  · dsimp only [stepApproxState]
    rw [extendNot_input]
    split_ifs <;> exact PairDNF.hasNeg_eq_false_iff.mpr fun _ _ => rfl
  simp only [stepApproxState, Bool.and_eq_true, decide_eq_true_eq] at hgood'
  obtain ⟨hgood, hsz, hkU', hsh⟩ := hgood'
  refine ⟨hsz, hkU', fun w hw => ?_⟩
  refine prog.wire_induction
      (P := fun w => prog.wireDepthsWith Unbounded.andOrCost w ≤ st.level + 1 →
        ((stepApproxState prog P U U' G_ext G_step st).wireApprox w).body.WellFormed
          (cliqueEdges U') P.p P.γ (widthAt P.s (st.level + 1))) ?_ ?_ w hw
  · intro i _
    dsimp only [stepApproxState]
    rw [extendNot_input]
    split_ifs with he
    · refine ⟨?_, isSpread_singleton hP.hp0 hP.hp1 hP.hpγ _, ?_⟩
      · intro A hA
        obtain rfl := mem_singleton.mp hA
        exact ⟨singleton_nonempty _, by simpa using widthAt_pos hP.hs (st.level + 1),
          singleton_subset_iff.mpr he⟩
      · intro _ _
        exact ⟨fun _ h => absurd h (notMem_empty _), isSpread_empty hP.hγ0,
          fun _ h => absurd h (notMem_empty _)⟩
    · exact ⟨fun _ h => absurd h (notMem_empty _), isSpread_empty hP.hγ0,
        fun _ h => absurd h (notMem_empty _)⟩
  · intro k ih hkd
    have hkd' : prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 := hkd
    by_cases hop : (prog.lines k).op = .not
    · dsimp only [stepApproxState]
      rw [extendNot_gate_not prog _ _ k hop]
      exact ih ⟨0, by simp [hop]⟩ ((not_gate_child_depth_le prog k hop).trans hkd')
    · dsimp only [stepApproxState]
      rw [extendNot_gate_ne_not prog _ _ k hop]
      simp only [hkd', ↓reduceIte, restrictRawSigned]
      have hraw := rawGateAt_wellFormed prog hP hval hlt hgood k hkd' hop
      have hres := restrictRawPairDNF_wellFormed (U := U) (U' := U') (G_step := G_step)
        (p := P.p) (γ' := P.γShrunk) (s := P.s) (r := rRaw P.s (widthAt P.s st.level))
        hP.hp0 hP.hγsh0.le hP.hs (hP.hγ_sh_sm st.level hlt) hraw (hsh k hkd' hop)
      have hγle := hP.hγ_sh_out st.level hlt
      exact ⟨hres.1, hres.2.1.mono_gamma hγle, fun A hA =>
        ⟨(hres.2.2 A hA).1, (hres.2.2 A hA).2.1.mono_gamma hγle, (hres.2.2 A hA).2.2⟩⟩

/-! ### Section 4: Single-layer bad events and deterministic step reduction -/

/-- Bad evaluation events on `U` during `approxAndRaw` at layer `ℓ → ℓ + 1`. -/
private def RawBadEval {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    (P : ApproxParams) (U : Finset (Fin n)) (st : ApproxState n g)
    (G E_X : Finset (Edge n)) : Prop :=
  (∃ j : Fin g, prog.depthsWith Unbounded.andOrCost j ≤ st.level ∧
      (st.wireApprox (.gate j)).body.hasNeg = true ∧
      (diffExpand P.s (st.wireApprox (.gate j)).body.dom
        (st.wireApprox (.gate j)).body ∅).trunc.eval (G ∪ E_X)) ∨
  (∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k = st.level + 1 ∧
      (prog.lines k).op ≠ .not ∧
      let ch := gateChildren prog st.wireApprox k
      let r := widthAt P.s st.level
      (andRawPosList ch ≠ [] ∧ (posBranch P.s (andRawPosList ch)).trunc.eval (G ∪ E_X)) ∨
      (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).trunc.eval (G ∪ E_X) ∨
      (∃ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).nodes,
        ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ ((P.s + 1) * r) P.thresh
          (andRawItems P.s ch) x).batches, ¬b.GoodOn G E_X))

/-- Bad evaluation events on `(U', G_step)` during `restrictRawSigned` at layer `ℓ → ℓ + 1`. -/
private def RestrBadEval {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    (P : ApproxParams) (U U' : Finset (Fin n)) (G_step : Finset (Edge n))
    (st : ApproxState n g) (G_in E_X : Finset (Edge n)) : Prop :=
  ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧
    (prog.lines k).op ≠ .not ∧
    let F := (rawGateAt prog P U st k).body
    (restrictFiberTrunc U' G_step P.s F).eval (G_in ∪ E_X) ∨
    (restrictZeroA U' G_step F ≠ ∅ ∧
      (posBranch P.s (restrictZeroList U' G_step F)).trunc.eval (G_in ∪ E_X)) ∨
    (restrictZeroA U' G_step F ≠ ∅ ∧
      (diffExpand P.s (restrictDZero U' G_step P.s F)
        (restrictPosPair U' G_step P.s F) ∅).trunc.eval (G_in ∪ E_X))

/-- Bad high-potential `SmallOn` witness events on `U` during `approxAndRaw` at layer
`ℓ → ℓ + 1`. -/
private def RawBadSmall {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    (P : ApproxParams) (U : Finset (Fin n)) (st : ApproxState n g)
    (G E_X : Finset (Edge n)) : Prop :=
  (∃ j : Fin g, prog.depthsWith Unbounded.andOrCost j ≤ st.level ∧
      (st.wireApprox (.gate j)).body.hasNeg = true ∧
      ∃ y ∈ (diffExpand P.s (st.wireApprox (.gate j)).body.dom
        (st.wireApprox (.gate j)).body ∅).nodes,
        y ⊆ G ∪ E_X ∧ ((P.k : ℝ) + 1) / 4 ≤ potential P.k (y ∩ E_X)) ∨
  (∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k = st.level + 1 ∧
      (prog.lines k).op ≠ .not ∧
      let ch := gateChildren prog st.wireApprox k
      let r := widthAt P.s st.level
      (andRawPosList ch ≠ [] ∧
        ∃ y ∈ (posBranch P.s (andRawPosList ch)).nodes,
          y ⊆ G ∪ E_X ∧ ((P.k : ℝ) + 1) / 4 ≤ potential P.k (y ∩ E_X)) ∨
      (∃ y ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).nodes,
        y ⊆ G ∪ E_X ∧ ((P.k : ℝ) + 1) / 4 ≤ potential P.k (y ∩ E_X)))

/-- Bad high-potential `SmallOn` witness events on `(U', G_step)` during `restrictRawSigned`. -/
private def RestrBadSmall {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    (P : ApproxParams) (U U' : Finset (Fin n)) (G_step : Finset (Edge n))
    (st : ApproxState n g) (G_in E_X : Finset (Edge n)) : Prop :=
  ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧
    (prog.lines k).op ≠ .not ∧
    let F := (rawGateAt prog P U st k).body
    (∃ y ∈ restrictFiberNodes U' G_step P.s F,
      y ⊆ G_in ∪ E_X ∧ ((P.k : ℝ) + 1) / 4 ≤ potential P.k (y ∩ E_X)) ∨
    (restrictZeroA U' G_step F ≠ ∅ ∧
      ∃ y ∈ (posBranch P.s (restrictZeroList U' G_step F)).nodes,
        y ⊆ G_in ∪ E_X ∧ ((P.k : ℝ) + 1) / 4 ≤ potential P.k (y ∩ E_X)) ∨
    (restrictZeroA U' G_step F ≠ ∅ ∧
      ∃ y ∈ (diffExpand P.s (restrictDZero U' G_step P.s F)
        (restrictPosPair U' G_step P.s F) ∅).nodes,
        y ⊆ G_in ∪ E_X ∧ ((P.k : ℝ) + 1) / 4 ≤ potential P.k (y ∩ E_X))

/-- Any child of a depth-`(ℓ + 1)` non-`.not` gate with `hasNeg = true` comes from a gate wire
at depth `≤ ℓ`. -/
private theorem exists_gate_of_mem_gateChildren_hasNeg {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) {k : Fin g}
    (heq : prog.depthsWith Unbounded.andOrCost k = st.level + 1)
    (hne : (prog.lines k).op ≠ .not) {S : SignedPairDNF n}
    (hS : S ∈ gateChildren prog st.wireApprox k) (hneg : S.body.hasNeg = true) :
    ∃ j : Fin g, prog.depthsWith Unbounded.andOrCost j ≤ st.level ∧
      S.body = (st.wireApprox (.gate j)).body := by
  obtain ⟨a, hSa⟩ := mem_gateChildren_exists prog st.wireApprox k hS
  have hbody_eq : S.body = (st.wireApprox ((prog.lines k).wires a)).body := by
    rcases hSa with rfl | rfl <;> rfl
  have hc := prog.wireDepthsWith_lines_add_le Unbounded.andOrCost k a
  rw [Unbounded.andOrCost_eq_one_of_ne_not hne] at hc
  cases hw' : (prog.lines k).wires a with
  | input i => rw [hw'] at hbody_eq; rw [hbody_eq, hval.2.2.1 i] at hneg; cases hneg
  | gate j =>
    rw [hw'] at hbody_eq hc
    simp only [Program.wireDepthsWith_gateWire] at hc
    exact ⟨j, by omega, hbody_eq⟩

/-- Input-wire case of `step_allAgree_of_not_bad`. -/
private theorem step_allAgree_input {U' : Finset (Fin n)} {G_ext G_step G_in E_X : Finset (Edge n)}
    (hGin : G_in ⊆ cliqueEdges U') (hEX : E_X ⊆ cliqueEdges U')
    (hdisj_ext : Disjoint (G_ext ∪ G_step) (cliqueEdges U')) (i : Fin (edgeCount n)) :
    (if (edgeEquiv n).symm i ∈ cliqueEdges U' then SignedPairDNF.edgeLit ((edgeEquiv n).symm i)
      else SignedPairDNF.const (decide ((edgeEquiv n).symm i ∈ G_ext ∪ G_step))).eval (G_in ∪ E_X) =
      toBitString (G_ext ∪ G_step ∪ G_in ∪ E_X) i := by
  set e := (edgeEquiv n).symm i
  have hi : i = edgeEquiv n e := ((edgeEquiv n).apply_symm_apply i).symm
  conv_rhs => rw [hi]
  rw [toBitString_edgeEquiv]
  split_ifs with he
  · simp only [SignedPairDNF.eval_edgeLit]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · intro h
      exact mem_union.mpr ((mem_union.mp h).imp (fun h1 => mem_union_right _ h1) id)
    · intro h
      rcases mem_union.mp h with h1 | hE
      · rcases mem_union.mp h1 with hExt | hI
        · exact absurd he (disjoint_left.mp hdisj_ext hExt)
        · exact mem_union_left _ hI
      · exact mem_union_right _ hE
  · simp only [SignedPairDNF.eval_const]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · intro h
      exact mem_union_left _ (mem_union_left _ h)
    · intro h
      rcases mem_union.mp h with h1 | hE
      · rcases mem_union.mp h1 with hExt | hI
        · exact hExt
        · exact absurd (hGin hI) he
      · exact absurd (hEX hE) he

/-- Deterministic one-step preservation of `AllAgree` outside `RawBadEval` and `RestrBadEval`. -/
private theorem step_allAgree_of_not_bad {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} (hP : ParamsStepOK n P)
    {U U' : Finset (Fin n)} {G_ext G_step G_in E_X : Finset (Edge n)} {st : ApproxState n g}
    (hU' : U' ⊆ U) (hGstep : G_step ⊆ cliqueEdges U \ cliqueEdges U')
    (hGin : G_in ⊆ cliqueEdges U') (hEX : E_X ⊆ cliqueEdges U')
    (hval : StateValid prog P U G_ext st) (hgood : st.allGood = true)
    (hagree : AllAgree prog G_ext (G_step ∪ G_in) E_X st)
    (hnRaw : ¬RawBadEval prog P U st (G_step ∪ G_in) E_X)
    (hnRestr : ¬RestrBadEval prog P U U' G_step st G_in E_X) :
    AllAgree prog (G_ext ∪ G_step) G_in E_X (stepApproxState prog P U U' G_ext G_step st) := by
  have hdisj_step : Disjoint G_step (cliqueEdges U') :=
    disjoint_of_subset_left hGstep disjoint_sdiff_self_left
  have hdisj_ext : Disjoint (G_ext ∪ G_step) (cliqueEdges U') :=
    disjoint_union_left.mpr ⟨disjoint_of_subset_right (cliqueEdges_mono hU') hval.2.1, hdisj_step⟩
  have hGinEX : G_in ∪ E_X ⊆ cliqueEdges U' := union_subset hGin hEX
  have htot_eq : G_ext ∪ G_step ∪ G_in ∪ E_X = G_ext ∪ (G_step ∪ G_in) ∪ E_X := by
    simp only [union_assoc]
  have hr_pos : 1 ≤ widthAt P.s st.level := widthAt_pos hP.hs st.level
  intro w hw
  refine prog.wire_induction
      (P := fun w => prog.wireDepthsWith Unbounded.andOrCost w ≤ st.level + 1 →
        ((stepApproxState prog P U U' G_ext G_step st).wireApprox w).eval (G_in ∪ E_X) =
          prog.trace Unbounded.interpretation (toBitString (G_ext ∪ G_step ∪ G_in ∪ E_X)) w)
      ?_ ?_ w hw
  · intro i _
    dsimp only [stepApproxState]
    rw [extendNot_input, Program.trace_input]
    exact step_allAgree_input hGin hEX hdisj_ext i
  · intro k ih hkd
    have hkd' : prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 := hkd
    by_cases hop : (prog.lines k).op = .not
    · dsimp only [stepApproxState]
      rw [extendNot_gate_not prog _ _ k hop, SignedPairDNF.eval_not, prog.trace_gate,
        Unbounded.interpretation_of_op_eq_not hop]
      exact congrArg (!·) (ih ⟨0, by simp [hop]⟩ ((not_gate_child_depth_le prog k hop).trans hkd'))
    · have hne : (prog.lines k).op ≠ .not := hop
      dsimp only [stepApproxState]
      rw [extendNot_gate_ne_not prog _ _ k hne]
      simp only [hkd', ↓reduceIte]
      set R := rawGateAt prog P U st k
      have hrestr : (restrictRawSigned U' G_step P.s R).eval (G_in ∪ E_X) =
          R.eval ((G_step ∪ G_in) ∪ E_X) := by
        have hfib_tr : ∀ A' ∈ restrictPosDom U' G_step R.body, A' ⊆ G_in ∪ E_X →
            ¬(posBranch P.s (restrictFiber U' G_step R.body A')).trunc.eval (G_in ∪ E_X) := by
          intro A' hA' hA'G ⟨B, hB, hBG⟩
          exact hnRestr ⟨k, hkd', hne, Or.inl ⟨A' ∪ B,
            mem_biUnion.mpr ⟨A', hA', mem_image.mpr ⟨B, hB, rfl⟩⟩, union_subset hA'G hBG⟩⟩
        have heq := restrictRawPairDNF_eval_eq (s := P.s) hGinEX hdisj_step hfib_tr
          (fun hz htr => hnRestr ⟨k, hkd', hne, Or.inr (Or.inl ⟨hz, htr⟩)⟩)
          (fun hz htr => hnRestr ⟨k, hkd', hne, Or.inr (Or.inr ⟨hz, htr⟩)⟩)
        dsimp only [restrictRawSigned, SignedPairDNF.eval]
        rw [← Bool.xor_assoc, ← SignedPairDNF.eval, heq, union_assoc]
      rw [hrestr, htot_eq]
      by_cases hle : prog.depthsWith Unbounded.andOrCost k ≤ st.level
      · have hReq : R = st.wireApprox (.gate k) := by simp [R, rawGateAt, hle]
        rw [hReq]
        exact hagree (.gate k) hle
      · have heq : prog.depthsWith Unbounded.andOrCost k = st.level + 1 := by omega
        have hev := approxAndRaw_eval_iff (V := cliqueEdges U) (p := P.p) (γ := P.γ) (τ := P.τ)
          (s := P.s) (r := widthAt P.s st.level) (thresh := P.thresh)
          hP.hp0 hP.hp1 hP.hγ0 hP.hτ0 hP.hτ1 hr_pos (P.thresh_antitone hP.hL1)
          (fun t _ => P.thresh_one_le hP.hL1 t) (P.thresh_nonneg hP.hL1)
          (gateChildren_wellFormed prog hval hgood heq hne)
          (fun S hS _ hneg htr => by
            obtain ⟨j, hjd, hbe⟩ := exists_gate_of_mem_gateChildren_hasNeg prog hval heq hne hS hneg
            exact hnRaw (Or.inl ⟨j, hjd, hbe ▸ hneg, hbe ▸ htr⟩))
          (fun hne' htr => hnRaw (Or.inr ⟨k, heq, hne, Or.inl ⟨hne', htr⟩⟩))
          (fun htr => hnRaw (Or.inr ⟨k, heq, hne, Or.inr (Or.inl htr)⟩))
          (fun x hx b hb => by
            by_contra hnb
            exact hnRaw (Or.inr ⟨k, heq, hne, Or.inr (Or.inr ⟨x, hx, b, hb, hnb⟩)⟩))
        have hch_agree : ∀ a,
            (st.wireApprox ((prog.lines k).wires a)).eval ((G_step ∪ G_in) ∪ E_X) =
              prog.trace Unbounded.interpretation (toBitString (G_ext ∪ (G_step ∪ G_in) ∪ E_X))
                ((prog.lines k).wires a) := fun a => by
          have hc := prog.wireDepthsWith_lines_add_le Unbounded.andOrCost k a
          rw [Unbounded.andOrCost_eq_one_of_ne_not hne] at hc
          exact hagree ((prog.lines k).wires a) (by omega)
        cases hop' : (prog.lines k).op with
        | not => exact absurd hop' hne
        | and m =>
          have hReq : R = ⟨false, approxAndRaw (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level)
              P.thresh (gateChildren prog st.wireApprox k)⟩ := by simp [R, rawGateAt, heq, hop']
          rw [hReq, SignedPairDNF.eval, Bool.xor_false, prog.trace_gate, Bool.eq_iff_iff,
            decide_eq_true_iff, hev, Unbounded.interpretation_of_op_eq_and hop',
            gateChildren, gateChildrenLine_eval_and st.wireApprox hop']
          exact forall_congr' fun a => by rw [hch_agree a]
        | or m =>
          have hReq : R = ⟨true, approxAndRaw (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level)
              P.thresh (gateChildren prog st.wireApprox k)⟩ := by simp [R, rawGateAt, heq, hop']
          rw [hReq, SignedPairDNF.eval, Bool.xor_true, prog.trace_gate, Bool.eq_iff_iff,
            Bool.not_eq_true', decide_eq_false_iff_not, hev,
            Unbounded.interpretation_of_op_eq_or hop',
            gateChildren, gateChildrenLine_eval_or st.wireApprox hop']
          push Not
          exact exists_congr fun a => by rw [hch_agree a, Bool.ne_false_iff]

/-- Deterministic one-step preservation of `AllSmall` outside `RawBadEval`, `RawBadSmall`, and
`RestrBadSmall`. -/
private theorem step_allSmall_of_not_bad {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} (hP : ParamsStepOK n P)
    {U U' : Finset (Fin n)} {G_ext G_step G_in E_X : Finset (Edge n)} {st : ApproxState n g}
    (hEX : E_X ⊆ cliqueEdges U')
    (hval : StateValid prog P U G_ext st) (hgood : st.allGood = true)
    (hsmall : AllSmall prog P.k (G_step ∪ G_in) E_X st)
    (hnRaw : ¬RawBadEval prog P U st (G_step ∪ G_in) E_X)
    (hnRawSm : ¬RawBadSmall prog P U st (G_step ∪ G_in) E_X)
    (hnRestrSm : ¬RestrBadSmall prog P U U' G_step st G_in E_X) :
    AllSmall prog P.k G_in E_X (stepApproxState prog P U U' G_ext G_step st) := by
  have hr_pos : 1 ≤ widthAt P.s st.level := widthAt_pos hP.hs st.level
  intro w hw
  refine prog.wire_induction
      (P := fun w => prog.wireDepthsWith Unbounded.andOrCost w ≤ st.level + 1 →
        ChildSmallOrLit P.k G_in E_X
          ((stepApproxState prog P U U' G_ext G_step st).wireApprox w) ∧
        (1 ≤ prog.wireDepthsWith Unbounded.andOrCost w →
          ((stepApproxState prog P U U' G_ext G_step st).wireApprox w).body.SmallOn P.k G_in E_X))
      ?_ ?_ w hw
  · intro i _
    refine ⟨?_, fun h => by simp at h⟩
    dsimp only [stepApproxState]
    rw [extendNot_input]
    split_ifs with he
    · right
      intro A hA
      change A ∈ ({ {(edgeEquiv n).symm i} } : PosDNF n) at hA
      exact ⟨⟨(edgeEquiv n).symm i, mem_singleton.mp hA⟩, rfl⟩
    · left
      exact ⟨fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩
  · intro k ih hkd
    have hkd' : prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 := hkd
    by_cases hop : (prog.lines k).op = .not
    · dsimp only [stepApproxState]
      rw [extendNot_gate_not prog _ _ k hop]
      have hres := ih ⟨0, by simp [hop]⟩ ((not_gate_child_depth_le prog k hop).trans hkd')
      refine ⟨hres.1, fun hge => hres.2 ?_⟩
      have hdep : prog.depthsWith Unbounded.andOrCost k =
          prog.wireDepthsWith Unbounded.andOrCost ((prog.lines k).wires ⟨0, by simp [hop]⟩) := by
        rw [prog.depthsWith_eq_depthWith_lines, Line.depthWith_eq_sup,
          show Unbounded.andOrCost (prog.lines k).op = 0 by simp [hop], add_zero]
        have : ∀ a : Fin (Unbounded.signature.Arity (prog.lines k).op),
            a = ⟨0, by simp [hop]⟩ := fun a => by
          have ha : a.val < Unbounded.Op.arity (prog.lines k).op := a.isLt
          have h1 : Unbounded.Op.arity (prog.lines k).op = 1 := by simp [hop]
          exact Fin.ext (by change a.val = 0; omega)
        refine le_antisymm (Finset.sup_le fun a _ => by rw [this a]) ?_
        exact Finset.le_sup (f := fun a => prog.wireDepthsWith Unbounded.andOrCost
          ((prog.lines k).wires a)) (mem_univ _)
      have hge' : 1 ≤ prog.depthsWith Unbounded.andOrCost k := hge
      omega
    · have hne : (prog.lines k).op ≠ .not := hop
      have hsm_k : ((stepApproxState prog P U U' G_ext G_step st).wireApprox (.gate k)).body.SmallOn
          P.k G_in E_X := by
        dsimp only [stepApproxState]
        rw [extendNot_gate_ne_not prog _ _ k hne]
        simp only [hkd', ↓reduceIte, restrictRawSigned]
        set R := rawGateAt prog P U st k
        have hRsm : R.body.SmallOn P.k (G_step ∪ G_in) E_X := by
          by_cases hle : prog.depthsWith Unbounded.andOrCost k ≤ st.level
          · have hReq : R = st.wireApprox (.gate k) := by simp [R, rawGateAt, hle]
            rw [hReq]
            have hge1 : 1 ≤ prog.depthsWith Unbounded.andOrCost k := by
              have hc := prog.cost_le_depthsWith Unbounded.andOrCost k
              rw [Unbounded.andOrCost_eq_one_of_ne_not hne] at hc; exact hc
            exact (hsmall (.gate k) hle).2 hge1
          · have heq : prog.depthsWith Unbounded.andOrCost k = st.level + 1 := by omega
            rw [show R.body = _ from rawGateAt_body_eq_approxAndRaw prog P U st heq hne]
            have hch_sm : ∀ S ∈ gateChildren prog st.wireApprox k,
                ChildSmallOrLit P.k (G_step ∪ G_in) E_X S := by
              intro S hS
              obtain ⟨a, rfl | rfl⟩ := mem_gateChildren_exists prog st.wireApprox k hS <;>
              · have hc := prog.wireDepthsWith_lines_add_le Unbounded.andOrCost k a
                rw [Unbounded.andOrCost_eq_one_of_ne_not hne] at hc
                exact (hsmall _ (by omega)).1
            exact approxAndRaw_smallOn hP.hk hP.hp0 hP.hp1 hP.hγ0 hP.hτ0 hP.hτ1 hr_pos
              (P.thresh_antitone hP.hL1) (fun t _ => P.thresh_one_le hP.hL1 t)
              (P.thresh_nonneg hP.hL1) (gateChildren_wellFormed prog hval hgood heq hne) hch_sm
              (fun x hx b hb => by
                by_contra hnb
                exact hnRaw (Or.inr ⟨k, heq, hne, Or.inr (Or.inr ⟨x, hx, b, hb, hnb⟩)⟩))
              (fun S hS _ hneg y hy hyG => by
                by_contra! hge
                obtain ⟨j, hjd, hbe⟩ :=
                  exists_gate_of_mem_gateChildren_hasNeg prog hval heq hne hS hneg
                exact hnRawSm (Or.inl ⟨j, hjd, hbe ▸ hneg, y, hbe ▸ hy, hyG, hge⟩))
              (fun hne' y hy hyG => by
                by_contra! hge
                exact hnRawSm (Or.inr ⟨k, heq, hne, Or.inl ⟨hne', y, hy, hyG, hge⟩⟩))
              (fun y hy hyG => by
                by_contra! hge
                exact hnRawSm (Or.inr ⟨k, heq, hne, Or.inr ⟨y, hy, hyG, hge⟩⟩))
        refine restrictRawPairDNF_smallOn hP.hk hEX hRsm ?_ ?_ ?_
        · intro y hy hyG; by_contra! hge
          exact hnRestrSm ⟨k, hkd', hne, Or.inl ⟨y, hy, hyG, hge⟩⟩
        · intro hz y hy hyG; by_contra! hge
          exact hnRestrSm ⟨k, hkd', hne, Or.inr (Or.inl ⟨hz, y, hy, hyG, hge⟩)⟩
        · intro hz y hy hyG; by_contra! hge
          exact hnRestrSm ⟨k, hkd', hne, Or.inr (Or.inr ⟨hz, y, hy, hyG, hge⟩)⟩
      exact ⟨Or.inl hsm_k, fun _ => hsm_k⟩

/-! ### Section 5: Probabilistic per-layer bounds and `d`-layer induction -/

/-- Uniform per-layer numeric budget sufficient to bound every unplanted and planted error term
at every layer `ℓ < P.d` by `δ_layer / 12`. -/
structure ParamsLayerBudget (n g : ℕ) (P : ApproxParams) (δ_layer : ℝ) : Prop extends
    ParamsStepOK n P where
  hp_eq : P.p = (n : ℝ) ^ (-cliqueAlpha P.k)
  hq_eq : P.q = (n : ℝ) ^ (-P.βStep)
  hδ_pos : 0 < δ_layer
  hsize_beta : (2 : ℝ) * (4 : ℝ) ^ P.d ≤ (n : ℝ) ^ P.βStep
  hk_small : 4 * (P.k : ℝ) ≤ sizeThresh n P.βStep P.d
  hsize_tail : 8 / (sizeThresh n P.βStep P.d * P.q) ≤ δ_layer / 12
  hbatch_params : ∀ ℓ < P.d,
    let r := widthAt P.s ℓ
    let rPos := (P.s + 1) * r
    let rOut := rRaw P.s r
    (rPos : ℝ) ≤ P.τ * P.L ∧
      (2 : ℝ) ^ (rOut + rPos) * P.γ * P.τ⁻¹ ^ rPos ≤ P.τ
  hshrink_err : ∀ ℓ < P.d,
    let r := widthAt P.s ℓ
    let rPos := (P.s + 1) * r
    let rOut := rRaw P.s r
    let M := cleanSpreadBound rPos (P.thresh 0 + 1)
    let D0W := 1 + P.γ * ((2 : ℝ) ^ (2 * P.s * r + 1)) ^ P.s
    let M_both := max (max P.γ (((2 : ℝ) ^ (2 * (2 * rOut) + 2) * (1 + M)) ^ P.s *
      ((2 : ℝ) ^ rOut * D0W))) (max P.γ M)
    let shProb := (g : ℝ) * (1 + ((n ^ 2 + 1 : ℝ) ^ rOut)) * ((n ^ 2 + 1 : ℝ) ^ rOut) *
      (shrinkConst P.m rOut * (P.q * M_both + P.p * (1 + M_both)) / P.γShrunk) ^ P.m
    shProb ≤ δ_layer / 12 ∧
      (n : ℝ) ^ P.k * shProb ≤ (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ))
  hraw_eval_err : ∀ ℓ < P.d,
    let r := widthAt P.s ℓ
    let rPos := (P.s + 1) * r
    let rOut := rRaw P.s r
    let M := cleanSpreadBound rPos (P.thresh 0 + 1)
    let D0W := 1 + P.γ * ((2 : ℝ) ^ (2 * P.s * r + 1)) ^ P.s
    let W := (1 + M) * (2 : ℝ) ^ (P.s * r + P.s * (rPos + r) + rPos) * P.γ * P.τ⁻¹ ^ rPos
    let β_max := ((P.d + 1 : ℕ) : ℝ) * P.βStep
    let trW := P.γ * ((2 : ℝ) ^ ((P.s + 1) * r) * P.γ) ^ P.s +
      ((2 : ℝ) ^ (P.s * r) * P.γ) ^ P.s + D0W * W ^ P.s
    let bCnt := ((n ^ 2 + 1 : ℝ) ^ rOut) * ((n ^ 2 + 1 : ℝ) ^ rPos)
    let bErr := 2 * Real.exp (-P.L / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos))) +
      ((2 : ℝ) ^ (2 * (P.m * (rPos + r) + P.k.choose 2) + 4) * P.τ) ^ P.m +
      ((n ^ 2 + 1 : ℝ) ^ r) *
        Real.exp (-(P.τ * P.L) / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos)))
    (g : ℝ) * (2 : ℝ) ^ rOut * (2 * (P.k : ℝ)) ^ P.k * (n : ℝ) ^ (β_max * (P.k : ℝ)) * trW +
      (g : ℝ) * bCnt * bErr ≤ δ_layer / 12
  hrestr_eval_err : ∀ ℓ < P.d,
    let rOut := rRaw P.s (widthAt P.s ℓ)
    let rNext := widthAt P.s (ℓ + 1)
    let γ₁ := P.γShrunk * ((2 : ℝ) ^ (2 * P.s * rOut + 1)) ^ P.s
    let β_max := ((P.d + 1 : ℕ) : ℝ) * P.βStep
    let trW := P.γShrunk * ((2 : ℝ) ^ (P.s * rOut) * P.γShrunk) ^ P.s +
      ((2 : ℝ) ^ (P.s * rOut) * P.γShrunk) ^ P.s +
      γ₁ * ((2 : ℝ) ^ rNext * γ₁) ^ P.s
    (g : ℝ) * (2 : ℝ) ^ rNext * (2 * (P.k : ℝ)) ^ P.k * (n : ℝ) ^ (β_max * (P.k : ℝ)) * trW ≤
      δ_layer / 12
  hraw_small_err : ∀ ℓ < P.d,
    let r := widthAt P.s ℓ
    let rPos := (P.s + 1) * r
    let rOut := rRaw P.s r
    let M := cleanSpreadBound rPos (P.thresh 0 + 1)
    let D0W := 1 + P.γ * ((2 : ℝ) ^ (2 * P.s * r + 1)) ^ P.s
    let W := (1 + M) * (2 : ℝ) ^ (P.s * r + P.s * (rPos + r) + rPos) * P.γ * P.τ⁻¹ ^ rPos
    let β_max := ((P.d + 1 : ℕ) : ℝ) * P.βStep
    let ndW := P.γ * (1 + (2 : ℝ) ^ ((P.s + 1) * r) * P.γ) ^ P.s +
      (1 + (2 : ℝ) ^ (P.s * r) * P.γ) ^ P.s + D0W * ((1 + M) * (1 + W) ^ P.s)
    (g : ℝ) * (2 : ℝ) ^ rOut * (2 * (P.k : ℝ)) ^ P.k *
      (n : ℝ) ^ (β_max * (P.k : ℝ) - ((P.k : ℝ) + 1) / 4) * ndW ≤ δ_layer / 12
  hrestr_small_err : ∀ ℓ < P.d,
    let rOut := rRaw P.s (widthAt P.s ℓ)
    let rNext := widthAt P.s (ℓ + 1)
    let γ₁ := P.γShrunk * ((2 : ℝ) ^ (2 * P.s * rOut + 1)) ^ P.s
    let β_max := ((P.d + 1 : ℕ) : ℝ) * P.βStep
    let ndW := P.γShrunk * (1 + (2 : ℝ) ^ (P.s * rOut) * P.γShrunk) ^ P.s +
      (1 + (2 : ℝ) ^ (P.s * rOut) * P.γShrunk) ^ P.s +
      γ₁ * (1 + (2 : ℝ) ^ rNext * γ₁) ^ P.s
    (g : ℝ) * (2 : ℝ) ^ rNext * (2 * (P.k : ℝ)) ^ P.k *
      (n : ℝ) ^ (β_max * (P.k : ℝ) - ((P.k : ℝ) + 1) / 4) * ndW ≤ δ_layer / 12

/-- Helper: `#(cliqueEdges U) ≤ n ^ 2`. -/
private theorem card_cliqueEdges_le_sq (U : Finset (Fin n)) : (cliqueEdges U).card ≤ n ^ 2 := by
  rw [card_cliqueEdges]
  have hU : U.card ≤ n := by simpa using card_le_univ U
  calc U.card.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hU
    _ ≤ n * n := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    _ = n ^ 2 := (sq n).symm

/-- Any family of subsets of `cliqueEdges U` of size `≤ r` has cardinality `≤ (n ^ 2 + 1) ^ r`. -/
private theorem card_le_sq_add_one_pow {U : Finset (Fin n)} {S : Finset (Finset (Edge n))} {r : ℕ}
    (hS : ∀ A ∈ S, A.card ≤ r ∧ A ⊆ cliqueEdges U) : (S.card : ℝ) ≤ (n ^ 2 + 1 : ℝ) ^ r := by
  have hsub : S ⊆ (cliqueEdges U).powerset.filter fun A => A.card ≤ r := fun A hA =>
    mem_filter.mpr ⟨mem_powerset.mpr (hS A hA).2, (hS A hA).1⟩
  have h1 : (S.card : ℝ) ≤ ((cliqueEdges U).card + 1 : ℝ) ^ r := by
    exact_mod_cast (card_le_card hsub).trans (card_filter_card_le_pow _ _)
  have h2 : ((cliqueEdges U).card : ℝ) ≤ (n ^ 2 : ℝ) := by exact_mod_cast card_cliqueEdges_le_sq U
  exact h1.trans (by gcongr)

/-- Helper: `sizeThresh n βStep ℓ` is antitone in `ℓ` for `n ≥ 1` and `βStep ≥ 0`. -/
private theorem sizeThresh_antitone {n : ℕ} {βStep : ℝ} (hn : 1 ≤ n) (hβ : 0 ≤ βStep)
    {a b : ℕ} (hab : a ≤ b) : sizeThresh n βStep b ≤ sizeThresh n βStep a := by
  unfold sizeThresh
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 / 4 : ℝ) ^ b ≤ (1 / 4 : ℝ) ^ a :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
  have h2 : (n : ℝ) ^ (1 - (b : ℝ) * βStep) ≤ (n : ℝ) ^ (1 - (a : ℝ) * βStep) := by
    refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
    cast_nlinarith [hab]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- `(1 / 2) * n ^ (1 - (d + 1) * βStep) ≤ sizeThresh n βStep ℓ` for all `ℓ ≤ d`. -/
theorem half_rpow_le_sizeThresh {n d ℓ : ℕ} {βStep : ℝ}
    (hn : 1 ≤ n) (hβ : 0 ≤ βStep) (hℓ : ℓ ≤ d)
    (hsz : (2 : ℝ) * (4 : ℝ) ^ d ≤ (n : ℝ) ^ βStep) :
    (1 / 2 : ℝ) * (n : ℝ) ^ (1 - ((d + 1 : ℕ) : ℝ) * βStep) ≤ sizeThresh n βStep ℓ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hstep : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - ((d + 1 : ℕ) : ℝ) * βStep) ≤
      sizeThresh n βStep d := by
    unfold sizeThresh
    have hexp : 1 - ((d + 1 : ℕ) : ℝ) * βStep = (1 - (d : ℝ) * βStep) - βStep := by
      push_cast; ring
    rw [hexp, Real.rpow_sub hn_pos]
    have hinv : (1 / 2 : ℝ) * ((n : ℝ) ^ (1 - (d : ℝ) * βStep) / (n : ℝ) ^ βStep) =
        (1 / (2 * (n : ℝ) ^ βStep)) * (n : ℝ) ^ (1 - (d : ℝ) * βStep) := by ring
    rw [hinv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
    calc (4 : ℝ) ^ d ≤ (2 : ℝ) * (4 : ℝ) ^ d := by
          have : (0 : ℝ) ≤ (4 : ℝ) ^ d := by positivity
          linarith
      _ ≤ (n : ℝ) ^ βStep := hsz
      _ ≤ 2 * (n : ℝ) ^ βStep := by
          have : (0 : ℝ) ≤ (n : ℝ) ^ βStep := by positivity
          linarith
  exact hstep.trans (sizeThresh_antitone hn hβ hℓ)

/-- Helper: `sizeThresh n βStep (ℓ + 1) = (1 / 4) * sizeThresh n βStep ℓ * n ^ (-βStep)`. -/
private theorem sizeThresh_succ {n : ℕ} {βStep : ℝ} (hn : 1 ≤ n) (ℓ : ℕ) :
    sizeThresh n βStep (ℓ + 1) = (1 / 4 : ℝ) * sizeThresh n βStep ℓ * (n : ℝ) ^ (-βStep) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold sizeThresh
  rw [pow_succ', show 1 - ((ℓ + 1 : ℕ) : ℝ) * βStep = (1 - (ℓ : ℝ) * βStep) + (-βStep) by
    push_cast; ring, Real.rpow_add hn_pos]
  ring

/-- Helper: `1 ≤ 2 ^ R * (2 * k) ^ k * n ^ (β * k)` for `n ≥ 1`, `k ≥ 2`, `β ≥ 0`. -/
private theorem one_le_plantFactor {n k R : ℕ} {β : ℝ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hβ : 0 ≤ β) :
    (1 : ℝ) ≤ (2 : ℝ) ^ R * (2 * (k : ℝ)) ^ k * (n : ℝ) ^ (β * (k : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ R := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ (2 * (k : ℝ)) ^ k := by
    refine one_le_pow₀ ?_
    cast_linarith [hk]
  have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (β * (k : ℝ)) := Real.one_le_rpow hn1 (by positivity)
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ R by positivity)
    (show (0 : ℝ) ≤ (2 * (k : ℝ)) ^ k by positivity)]

private theorem bernExpect_ite_eq_bernProb {U : Type*} (s : Finset U) (p : ℝ)
    (P : Finset U → Prop) [DecidablePred P] :
    bernExpect s p (fun G => if P G then (1 : ℝ) else 0) = bernProb s p P := by
  unfold bernProb
  exact bernExpect_congr fun _ _ => by split_ifs <;> rfl

private theorem bernProb_or3_le {U : Type*} (s : Finset U) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P Q R : Finset U → Prop) :
    bernProb s p (fun G => P G ∨ Q G ∨ R G) ≤
      bernProb s p P + bernProb s p Q + bernProb s p R := by
  have h1 := bernProb_or_le s hp0 hp1 P (fun G => Q G ∨ R G)
  have h2 := bernProb_or_le s hp0 hp1 Q R
  linarith

private theorem bernProb_sdiff_eq {U U' : Finset (Fin n)} (hU' : U' ⊆ U) (p : ℝ)
    (P : Finset (Edge n) → Prop) :
    bernProb (cliqueEdges U \ cliqueEdges U') p P =
      bernProb (cliqueEdges U) p (fun G => P (G \ cliqueEdges U')) := by
  have hsub : cliqueEdges U' ⊆ cliqueEdges U := cliqueEdges_mono hU'
  have hsplit : cliqueEdges U = (cliqueEdges U \ cliqueEdges U') ∪ cliqueEdges U' :=
    (sdiff_union_of_subset hsub).symm
  unfold bernProb
  conv_rhs => rw [hsplit]
  rw [bernExpect_union_of_disjoint disjoint_sdiff_self_left]
  refine bernExpect_congr fun G_step hGstep => ?_
  have hcongr : ∀ G_in, G_in ⊆ cliqueEdges U' → (G_step ∪ G_in) \ cliqueEdges U' = G_step := by
    intro G_in hGin
    ext e
    simp only [mem_sdiff, mem_union]
    have h1 := fun (h : e ∈ G_step) => (mem_sdiff.mp (hGstep h)).2
    have h2 := fun (h : e ∈ G_in) => hGin h
    tauto
  refine (bernExpect_const (cliqueEdges U') p _).symm.trans ?_
  refine bernExpect_congr fun G_in hGin => ?_
  dsimp only
  by_cases h : P G_step <;> simp [hcongr G_in hGin, h]

/-- Single-gate shrink-failure probability bound at layer `ℓ`. -/
private theorem oneGate_shrinkBad_prob_le {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} {δ_layer : ℝ} (hB : ParamsLayerBudget n g P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true)
    (k : Fin g) (hkd : prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1)
    (hne : (prog.lines k).op ≠ .not) :
    let r := widthAt P.s st.level
    let rPos := (P.s + 1) * r
    let rOut := rRaw P.s r
    let M := cleanSpreadBound rPos (P.thresh 0 + 1)
    let D0W := 1 + P.γ * ((2 : ℝ) ^ (2 * P.s * r + 1)) ^ P.s
    let M_both := max (max P.γ (((2 : ℝ) ^ (2 * (2 * rOut) + 2) * (1 + M)) ^ P.s *
      ((2 : ℝ) ^ rOut * D0W))) (max P.γ M)
    bernExpect U P.q (fun U' => bernProb (cliqueEdges U \ cliqueEdges U') P.p
      (fun G_step => ¬ShrinkGoodFor U' G_step P.p P.γShrunk (rawGateAt prog P U st k).body)) ≤
      (1 + ((n ^ 2 + 1 : ℝ) ^ rOut)) * ((n ^ 2 + 1 : ℝ) ^ rOut) *
        (shrinkConst P.m rOut * (P.q * M_both + P.p * (1 + M_both)) / P.γShrunk) ^ P.m := by
  intro r rPos rOut M D0W M_both
  have hp0 := hB.hp0
  have hq0 := hB.hq0
  have hγsh0 := hB.hγsh0
  have hMboth0 : 0 ≤ M_both := le_trans hB.hγ0 ((le_max_left _ _).trans (le_max_left _ _))
  set shTerm : ℝ := (shrinkConst P.m rOut * (P.q * M_both + P.p * (1 + M_both)) / P.γShrunk) ^ P.m
  have hshTerm0 : 0 ≤ shTerm := by
    dsimp only [shTerm, shrinkConst]
    positivity
  have hUcard : ((cliqueEdges U).card + 1 : ℝ) ^ rOut ≤ (n ^ 2 + 1 : ℝ) ^ rOut := by
    have : ((cliqueEdges U).card : ℝ) ≤ (n ^ 2 : ℝ) := by exact_mod_cast card_cliqueEdges_le_sq U
    gcongr
  set F := (rawGateAt prog P U st k).body
  have hraw := rawGateAt_wellFormed prog hB.toParamsStepOK hval hlt hgood k hkd hne
  have hcov : ∀ U' ⊆ U, ∀ G_step ⊆ cliqueEdges U \ cliqueEdges U',
      ¬ShrinkGoodFor U' G_step P.p P.γShrunk F →
      ¬IsSpread P.p P.γShrunk (restrictPosDNF U' G_step F.dom) ∨
        ∃ A ∈ F.dom, ¬IsSpread P.p P.γShrunk (restrictPosDNF U' G_step (F.neg A)) := by
    intro U' _ G_step _ hng
    unfold ShrinkGoodFor at hng
    push Not at hng
    by_cases h1 : IsSpread P.p P.γShrunk (restrictPosDNF U' G_step F.dom)
    · exact Or.inr (hng h1)
    · exact Or.inl h1
  have hsplit : bernExpect U P.q (fun U' => bernProb (cliqueEdges U \ cliqueEdges U') P.p
      (fun G_step => ¬ShrinkGoodFor U' G_step P.p P.γShrunk F)) ≤
      bernExpect U P.q (fun U' => bernProb (cliqueEdges U) P.p (fun G =>
        ¬IsSpread P.p P.γShrunk (restrictPosDNF U' (G \ cliqueEdges U') F.dom))) +
      ∑ A ∈ F.dom, bernExpect U P.q (fun U' => bernProb (cliqueEdges U) P.p (fun G =>
        ¬IsSpread P.p P.γShrunk (restrictPosDNF U' (G \ cliqueEdges U') (F.neg A)))) := by
    rw [← bernExpect_sum, ← bernExpect_add]
    refine bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' hU' => ?_
    have h1 := bernProb_mono hB.hp0 hB.hp1 (hcov U' hU')
    have h2 := bernProb_or_le (cliqueEdges U \ cliqueEdges U') hB.hp0 hB.hp1
      (fun G_step => ¬IsSpread P.p P.γShrunk (restrictPosDNF U' G_step F.dom))
      (fun G_step => ∃ A ∈ F.dom, ¬IsSpread P.p P.γShrunk (restrictPosDNF U' G_step (F.neg A)))
    have h3 := bernProb_exists_le F.dom (cliqueEdges U \ cliqueEdges U') hB.hp0 hB.hp1
      (fun A G_step => ¬IsSpread P.p P.γShrunk (restrictPosDNF U' G_step (F.neg A)))
    have hdom_eq := bernProb_sdiff_eq hU' P.p
      (fun G_step => ¬IsSpread P.p P.γShrunk (restrictPosDNF U' G_step F.dom))
    have hneg_eq : ∀ A ∈ F.dom, bernProb (cliqueEdges U \ cliqueEdges U') P.p
        (fun G_step => ¬IsSpread P.p P.γShrunk (restrictPosDNF U' G_step (F.neg A))) =
        bernProb (cliqueEdges U) P.p (fun G =>
          ¬IsSpread P.p P.γShrunk (restrictPosDNF U' (G \ cliqueEdges U') (F.neg A))) :=
      fun A _ => bernProb_sdiff_eq hU' P.p _
    rw [← hdom_eq, ← sum_congr rfl hneg_eq]
    exact h1.trans (h2.trans (add_le_add le_rfl h3))
  have hdom_le : bernExpect U P.q (fun U' => bernProb (cliqueEdges U) P.p (fun G =>
      ¬IsSpread P.p P.γShrunk (restrictPosDNF U' (G \ cliqueEdges U') F.dom))) ≤
      ((n ^ 2 + 1 : ℝ) ^ rOut) * shTerm :=
    (bernExpect_not_isSpread_restrictPosDNF_le hB.hp0 hB.hp1 hB.hq0 hB.hq1 hMboth0
      hB.hγsh0 hraw.1 (hraw.2.1.mono_gamma (le_max_left _ _)) P.m).trans
      (mul_le_mul_of_nonneg_right hUcard hshTerm0)
  have hneg_le : ∑ A ∈ F.dom, bernExpect U P.q (fun U' => bernProb (cliqueEdges U) P.p
      (fun G => ¬IsSpread P.p P.γShrunk (restrictPosDNF U' (G \ cliqueEdges U') (F.neg A)))) ≤
      ((n ^ 2 + 1 : ℝ) ^ rOut) * (((n ^ 2 + 1 : ℝ) ^ rOut) * shTerm) := by
    calc _ ≤ ∑ _A ∈ F.dom, ((n ^ 2 + 1 : ℝ) ^ rOut) * shTerm := by
            refine sum_le_sum fun A hA => ?_
            have hAn := hraw.2.2 A hA
            exact (bernExpect_not_isSpread_restrictPosDNF_le hB.hp0 hB.hp1 hB.hq0 hB.hq1
              hMboth0 hB.hγsh0 (fun B hB' => ⟨(hAn.1 B hB').2.1, (hAn.1 B hB').2.2⟩)
              (hAn.2.1.mono_gamma (le_max_right _ _)) P.m).trans
              (mul_le_mul_of_nonneg_right hUcard hshTerm0)
      _ = (F.dom.card : ℝ) * (((n ^ 2 + 1 : ℝ) ^ rOut) * shTerm) := by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ ((n ^ 2 + 1 : ℝ) ^ rOut) * (((n ^ 2 + 1 : ℝ) ^ rOut) * shTerm) :=
            mul_le_mul_of_nonneg_right (card_le_sq_add_one_pow hraw.1) (by positivity)
  linarith

/-- Shared probability bound on the shrink-failure event across all active gates at layer `ℓ`. -/
private theorem oneStep_shrinkBad_prob_le {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} {δ_layer : ℝ} (hB : ParamsLayerBudget n g P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true) :
    let r := widthAt P.s st.level
    let rPos := (P.s + 1) * r
    let rOut := rRaw P.s r
    let M := cleanSpreadBound rPos (P.thresh 0 + 1)
    let D0W := 1 + P.γ * ((2 : ℝ) ^ (2 * P.s * r + 1)) ^ P.s
    let M_both := max (max P.γ (((2 : ℝ) ^ (2 * (2 * rOut) + 2) * (1 + M)) ^ P.s *
      ((2 : ℝ) ^ rOut * D0W))) (max P.γ M)
    bernExpect U P.q (fun U' => bernProb (cliqueEdges U \ cliqueEdges U') P.p
      (fun G_step => ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧
        (prog.lines k).op ≠ .not ∧
        ¬ShrinkGoodFor U' G_step P.p P.γShrunk (rawGateAt prog P U st k).body)) ≤
      (g : ℝ) * (1 + ((n ^ 2 + 1 : ℝ) ^ rOut)) * ((n ^ 2 + 1 : ℝ) ^ rOut) *
        (shrinkConst P.m rOut * (P.q * M_both + P.p * (1 + M_both)) / P.γShrunk) ^ P.m := by
  intro r rPos rOut M D0W M_both
  have hp0 := hB.hp0
  have hq0 := hB.hq0
  have hγsh0 := hB.hγsh0
  have hMboth0 : 0 ≤ M_both := le_trans hB.hγ0 ((le_max_left _ _).trans (le_max_left _ _))
  set shTerm : ℝ := (shrinkConst P.m rOut * (P.q * M_both + P.p * (1 + M_both)) / P.γShrunk) ^ P.m
  have hshTerm0 : 0 ≤ shTerm := by
    dsimp only [shTerm, shrinkConst]
    positivity
  set active := (univ : Finset (Fin g)).filter
    fun k => prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧ (prog.lines k).op ≠ .not
  calc bernExpect U P.q (fun U' => bernProb (cliqueEdges U \ cliqueEdges U') P.p
          (fun G_step => ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧
            (prog.lines k).op ≠ .not ∧
            ¬ShrinkGoodFor U' G_step P.p P.γShrunk (rawGateAt prog P U st k).body))
      ≤ bernExpect U P.q (fun U' => ∑ k ∈ active,
          bernProb (cliqueEdges U \ cliqueEdges U') P.p
            (fun G_step => ¬ShrinkGoodFor U' G_step P.p P.γShrunk
              (rawGateAt prog P U st k).body)) := by
          refine bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' _ => ?_
          have h1 := bernProb_mono hB.hp0 hB.hp1 (s := cliqueEdges U \ cliqueEdges U')
            (P := fun G_step => ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧
              (prog.lines k).op ≠ .not ∧
              ¬ShrinkGoodFor U' G_step P.p P.γShrunk (rawGateAt prog P U st k).body)
            (Q := fun G_step => ∃ k ∈ active,
              ¬ShrinkGoodFor U' G_step P.p P.γShrunk (rawGateAt prog P U st k).body)
            fun G_step _ ⟨k, hkd, hne, hns⟩ => ⟨k, mem_filter.mpr ⟨mem_univ k, hkd, hne⟩, hns⟩
          exact h1.trans (bernProb_exists_le active _ hB.hp0 hB.hp1 _)
    _ = ∑ k ∈ active, bernExpect U P.q (fun U' => bernProb (cliqueEdges U \ cliqueEdges U') P.p
          (fun G_step => ¬ShrinkGoodFor U' G_step P.p P.γShrunk
            (rawGateAt prog P U st k).body)) := bernExpect_sum active U P.q _
    _ ≤ ∑ _k ∈ active, ((1 + ((n ^ 2 + 1 : ℝ) ^ rOut)) * ((n ^ 2 + 1 : ℝ) ^ rOut) * shTerm) :=
          sum_le_sum fun k hk =>
            oneGate_shrinkBad_prob_le prog hB hval hlt hgood k
              (mem_filter.mp hk).2.1 (mem_filter.mp hk).2.2
    _ ≤ (g : ℝ) * (1 + ((n ^ 2 + 1 : ℝ) ^ rOut)) * ((n ^ 2 + 1 : ℝ) ^ rOut) * shTerm := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)) hshTerm0
          have hc : active.card ≤ g := by
            simpa [active] using card_filter_le (univ : Finset (Fin g)) _
          exact_mod_cast hc

open scoped Classical in
/-- Pointwise split of `¬StepGood` into vertex-size failure and gate-shrink failure. -/
private theorem bernProb_not_stepGood_split {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} (hp0 : 0 ≤ P.p) (hp1 : P.p ≤ 1)
    (U U' : Finset (Fin n)) (st : ApproxState n g) :
    bernProb (cliqueEdges U \ cliqueEdges U') P.p
        (fun G_step => ¬StepGood prog P U U' G_step st) ≤
      (if ¬(sizeThresh n P.βStep (st.level + 1) ≤ (U'.card : ℝ) ∧ P.k ≤ U'.card) then
        (1 : ℝ) else 0) +
      bernProb (cliqueEdges U \ cliqueEdges U') P.p
        (fun G_step => ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧
          (prog.lines k).op ≠ .not ∧
          ¬ShrinkGoodFor U' G_step P.p P.γShrunk (rawGateAt prog P U st k).body) := by
  let Psz : Prop := ¬(sizeThresh n P.βStep (st.level + 1) ≤ (U'.card : ℝ) ∧ P.k ≤ U'.card)
  let Psh : Finset (Edge n) → Prop := fun G_step =>
    ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧ (prog.lines k).op ≠ .not ∧
      ¬ShrinkGoodFor U' G_step P.p P.γShrunk (rawGateAt prog P U st k).body
  have hcov : ∀ G_step, G_step ⊆ cliqueEdges U \ cliqueEdges U' →
      ¬StepGood prog P U U' G_step st → Psz ∨ Psh G_step := by
    intro G_step _ hng
    by_cases h1 : Psz
    · exact Or.inl h1
    · right; push Not at h1; by_contra h2; apply hng
      refine ⟨h1.1, h1.2, fun k hkd hne => ?_⟩
      by_contra hns; exact h2 ⟨k, hkd, hne, hns⟩
  have h1 := bernProb_mono hp0 hp1 hcov
  have h2 := bernProb_or_le (cliqueEdges U \ cliqueEdges U') hp0 hp1 (fun _ => Psz) Psh
  have hconst : bernProb (cliqueEdges U \ cliqueEdges U') P.p (fun _ => Psz) =
      if Psz then 1 else 0 := by
    by_cases h : Psz <;> simp [bernProb, h, bernExpect_const]
  exact h1.trans (h2.trans (add_le_add (le_of_eq hconst) le_rfl))

open scoped Classical in
/-- Chebyshev size-tail bound shared by unplanted (`W = ∅`) and planted (`W = X`) layers. -/
private theorem bernProb_stepSize_bad_le {g : ℕ} {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n g P δ_layer) {ℓ : ℕ} (hlt : ℓ < P.d)
    {V W : Finset (Fin n)} (hV : (3 / 4 : ℝ) * sizeThresh n P.βStep ℓ ≤ (V.card : ℝ)) :
    bernProb V P.q (fun V' =>
      ¬(sizeThresh n P.βStep (ℓ + 1) ≤ ((W ∪ V').card : ℝ) ∧ P.k ≤ (W ∪ V').card)) ≤
      δ_layer / 12 := by
  have hn1 : 1 ≤ n := by have := hB.hk; have := hB.hn; omega
  have hsz_pos : 0 < sizeThresh n P.βStep P.d := by
    have : (0 : ℝ) < 4 * (P.k : ℝ) := by have := hB.hk; positivity
    linarith [hB.hk_small]
  have hsz_le : sizeThresh n P.βStep P.d ≤ sizeThresh n P.βStep ℓ :=
    sizeThresh_antitone hn1 hB.hβ0 hlt.le
  have hV_pos : 0 < V.card := Nat.cast_pos.mp (lt_of_lt_of_le (by linarith) hV)
  have hq_pos : 0 < P.q := by rw [hB.hq_eq]; exact Real.rpow_pos_of_pos (by exact_mod_cast hn1) _
  have hmono : bernProb V P.q (fun V' =>
      ¬(sizeThresh n P.βStep (ℓ + 1) ≤ ((W ∪ V').card : ℝ) ∧ P.k ≤ (W ∪ V').card)) ≤
      bernProb V P.q (fun V' => (V'.card : ℝ) < (V.card : ℝ) * P.q / 2) := by
    refine bernProb_mono hB.hq0 hB.hq1 fun V' _ hng => ?_
    have hle : sizeThresh n P.βStep (ℓ + 1) ≤ (V.card : ℝ) * P.q / 2 := by
      rw [sizeThresh_succ hn1 ℓ, ← hB.hq_eq]
      have : 0 ≤ P.q := hB.hq0
      nlinarith
    have hkle : (P.k : ℝ) ≤ sizeThresh n P.βStep (ℓ + 1) := by
      have := sizeThresh_antitone hn1 hB.hβ0 hlt
      linarith [hB.hk_small]
    by_contra! hge
    have hv_le : (V'.card : ℝ) ≤ ((W ∪ V').card : ℝ) := by
      exact_mod_cast card_le_card subset_union_right
    have hge' : sizeThresh n P.βStep (ℓ + 1) ≤ ((W ∪ V').card : ℝ) := hle.trans (hge.trans hv_le)
    exact hng ⟨hge', by exact_mod_cast hkle.trans hge'⟩
  refine hmono.trans ((bernProb_card_lt_half V hq_pos hB.hq1 hV_pos).trans ?_)
  have hden : (1 / 2 : ℝ) * (sizeThresh n P.βStep P.d * P.q) ≤ (V.card : ℝ) * P.q := by nlinarith
  calc 4 / ((V.card : ℝ) * P.q)
      ≤ 4 / ((1 / 2 : ℝ) * (sizeThresh n P.βStep P.d * P.q)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ = 8 / (sizeThresh n P.βStep P.d * P.q) := by ring
    _ ≤ δ_layer / 12 := hB.hsize_tail

open scoped Classical in
/-- Unplanted failure bound for `StepGood` (vertex size + shrink) at one layer `ℓ < P.d`. -/
private theorem oneStep_not_stepGood_prob_le {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} {δ_layer : ℝ} (hB : ParamsLayerBudget n g P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true) :
    bernExpect U P.q (fun U' => bernProb (cliqueEdges U \ cliqueEdges U') P.p
      (fun G_step => ¬StepGood prog P U U' G_step st)) ≤ δ_layer / 6 := by
  have hsplit : bernExpect U P.q (fun U' => bernProb (cliqueEdges U \ cliqueEdges U') P.p
      (fun G_step => ¬StepGood prog P U U' G_step st)) ≤
      bernExpect U P.q (fun U' =>
        if ¬(sizeThresh n P.βStep (st.level + 1) ≤ (U'.card : ℝ) ∧ P.k ≤ U'.card) then
          (1 : ℝ) else 0) +
      bernExpect U P.q (fun U' => bernProb (cliqueEdges U \ cliqueEdges U') P.p
        (fun G_step => ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧
          (prog.lines k).op ≠ .not ∧
          ¬ShrinkGoodFor U' G_step P.p P.γShrunk (rawGateAt prog P U st k).body)) := by
    rw [← bernExpect_add]
    exact bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' _ =>
      bernProb_not_stepGood_split prog hB.hp0 hB.hp1 U U' st
  have hPart1 : bernExpect U P.q (fun U' =>
      if ¬(sizeThresh n P.βStep (st.level + 1) ≤ (U'.card : ℝ) ∧ P.k ≤ U'.card) then
        (1 : ℝ) else 0) ≤ δ_layer / 12 := by
    have hV : (3 / 4 : ℝ) * sizeThresh n P.βStep st.level ≤ (U.card : ℝ) := by
      have hszU := (hval.2.2.2 hgood).1
      have hsz0 : 0 ≤ sizeThresh n P.βStep st.level := by unfold sizeThresh; positivity
      linarith
    rw [bernExpect_ite_eq_bernProb]
    simpa only [empty_union] using bernProb_stepSize_bad_le hB hlt (W := ∅) hV
  have hPart2 := (oneStep_shrinkBad_prob_le prog hB hval hlt hgood).trans
    (hB.hshrink_err st.level hlt).1
  linarith

open scoped Classical in
/-- Planted-weighted failure bound for `StepGood` at one layer `ℓ < P.d`. -/
private theorem oneStep_not_stepGood_plant_le {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} {δ_layer : ℝ} (hB : ParamsLayerBudget n g P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true) :
    bernExpect U P.q (fun U' => (U'.card.choose P.k : ℝ) *
      bernProb (cliqueEdges U \ cliqueEdges U') P.p
        (fun G_step => ¬StepGood prog P U U' G_step st)) ≤
      (δ_layer / 12) * (P.q ^ P.k * (U.card.choose P.k : ℝ)) +
        (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ)) := by
  have hn1 : 1 ≤ n := by have := hB.hk; have := hB.hn; omega
  have hszU : sizeThresh n P.βStep st.level ≤ (U.card : ℝ) := (hval.2.2.2 hgood).1
  let Psz : Finset (Fin n) → Prop := fun U' =>
    ¬(sizeThresh n P.βStep (st.level + 1) ≤ (U'.card : ℝ) ∧ P.k ≤ U'.card)
  let Psh : Finset (Fin n) → Finset (Edge n) → Prop := fun U' G_step =>
    ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧
      (prog.lines k).op ≠ .not ∧
      ¬ShrinkGoodFor U' G_step P.p P.γShrunk (rawGateAt prog P U st k).body
  have hsplit : bernExpect U P.q (fun U' => (U'.card.choose P.k : ℝ) *
      bernProb (cliqueEdges U \ cliqueEdges U') P.p
        (fun G_step => ¬StepGood prog P U U' G_step st)) ≤
      bernExpect U P.q (fun U' => (U'.card.choose P.k : ℝ) * (if Psz U' then 1 else 0)) +
      bernExpect U P.q (fun U' => (U'.card.choose P.k : ℝ) *
        bernProb (cliqueEdges U \ cliqueEdges U') P.p (Psh U')) := by
    rw [← bernExpect_add]
    refine bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (bernProb_not_stepGood_split prog hB.hp0 hB.hp1 U U' st) (Nat.cast_nonneg _)
  have hPart1 : bernExpect U P.q (fun U' => (U'.card.choose P.k : ℝ) *
      (if Psz U' then 1 else 0)) ≤ (δ_layer / 12) * (P.q ^ P.k * (U.card.choose P.k : ℝ)) := by
    have hrew : ∀ U', U' ⊆ U → (U'.card.choose P.k : ℝ) * (if Psz U' then 1 else 0) =
        ∑ X ∈ U.powersetCard P.k, if X ⊆ U' then (if Psz U' then (1 : ℝ) else 0) else 0 := by
      intro U' hU'
      rw [← sum_filter]
      have hflt : (U.powersetCard P.k).filter (· ⊆ U') = U'.powersetCard P.k := by
        ext X; simp only [mem_filter, mem_powersetCard]
        exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨hx.1.trans hU', hx.2⟩, hx.1⟩⟩
      rw [hflt, sum_const, card_powersetCard, nsmul_eq_mul]
    rw [bernExpect_congr hrew, bernExpect_sum]
    calc ∑ X ∈ U.powersetCard P.k,
            bernExpect U P.q (fun U' => if X ⊆ U' then (if Psz U' then (1 : ℝ) else 0) else 0)
        ≤ ∑ _X ∈ U.powersetCard P.k, (P.q ^ P.k * (δ_layer / 12)) := by
            refine sum_le_sum fun X hX => ?_
            have hXU : X ⊆ U := (mem_powersetCard.mp hX).1
            have hXk : X.card = P.k := (mem_powersetCard.mp hX).2
            rw [bernExpect_mul_ind_subset hXU, hXk]
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hB.hq0 _)
            have hUX_card : ((U \ X).card : ℝ) = (U.card : ℝ) - (P.k : ℝ) := by
              rw [card_sdiff_of_subset hXU, hXk, Nat.cast_sub (hXk ▸ card_le_card hXU)]
            have hsz_le := sizeThresh_antitone hn1 hB.hβ0 hlt.le
            have hUX_ge : (3 / 4 : ℝ) * sizeThresh n P.βStep st.level ≤ ((U \ X).card : ℝ) := by
              rw [hUX_card]; linarith [hB.hk_small]
            rw [bernExpect_ite_eq_bernProb]
            exact bernProb_stepSize_bad_le hB hlt (W := X) hUX_ge
      _ = (δ_layer / 12) * (P.q ^ P.k * (U.card.choose P.k : ℝ)) := by
            rw [sum_const, card_powersetCard, nsmul_eq_mul]; ring
  have hPart2 : bernExpect U P.q (fun U' => (U'.card.choose P.k : ℝ) *
      bernProb (cliqueEdges U \ cliqueEdges U') P.p (Psh U')) ≤
      (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ)) := by
    have hch_le : ∀ U' : Finset (Fin n), (U'.card.choose P.k : ℝ) ≤ (n : ℝ) ^ P.k := by
      intro U'
      have h1 : U'.card.choose P.k ≤ n.choose P.k :=
        Nat.choose_le_choose P.k (by simpa using card_le_univ U')
      have h2 : n.choose P.k ≤ n ^ P.k := by
        calc n.choose P.k ≤ n.choose P.k * P.k.factorial :=
              Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
          _ = n.descFactorial P.k := by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          _ ≤ n ^ P.k := Nat.descFactorial_le_pow n P.k
      exact_mod_cast h1.trans h2
    calc bernExpect U P.q (fun U' => (U'.card.choose P.k : ℝ) *
            bernProb (cliqueEdges U \ cliqueEdges U') P.p (Psh U'))
        ≤ bernExpect U P.q (fun U' => (n : ℝ) ^ P.k *
            bernProb (cliqueEdges U \ cliqueEdges U') P.p (Psh U')) :=
            bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' _ =>
              mul_le_mul_of_nonneg_right (hch_le U') (bernProb_nonneg _ hB.hp0 hB.hp1 _)
      _ = (n : ℝ) ^ P.k * bernExpect U P.q (fun U' =>
            bernProb (cliqueEdges U \ cliqueEdges U') P.p (Psh U')) := bernExpect_mul_const _ _ _ _
      _ ≤ (n : ℝ) ^ P.k * _ := mul_le_mul_of_nonneg_left
            (oneStep_shrinkBad_prob_le prog hB hval hlt hgood) (by positivity)
      _ ≤ (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ)) :=
            (hB.hshrink_err st.level hlt).2
  linarith

/-- Shared support, width, and weight bounds for `posBranch P.s (andRawPosList ch)`. -/
private theorem posBranch_andRawPosList_props_weights {P : ApproxParams}
    {U : Finset (Fin n)} {r : ℕ} {ch : List (SignedPairDNF n)}
    (hp0 : 0 ≤ P.p) (hγ0 : 0 ≤ P.γ)
    (hch_wf : ∀ S ∈ ch, S.body.WellFormed (cliqueEdges U) P.p P.γ r) :
    (∀ F ∈ (posBranch P.s (andRawPosList ch)).nodes, F.card ≤ P.s * r ∧ F ⊆ cliqueEdges U) ∧
    weightSum P.p (posBranch P.s (andRawPosList ch)).trunc ≤ ((2 : ℝ) ^ (P.s * r) * P.γ) ^ P.s ∧
    weightSum P.p (posBranch P.s (andRawPosList ch)).nodes ≤
      (1 + (2 : ℝ) ^ (P.s * r) * P.γ) ^ P.s := by
  have hmem : ∀ D ∈ andRawPosList ch,
      IsSpread P.p P.γ D ∧ ∀ A ∈ D, A.card ≤ r ∧ A ⊆ cliqueEdges U := by
    intro D hD
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hD
    have hwf := hch_wf S (List.mem_filter.mp hS).1
    exact ⟨hwf.2.1, fun A hA => ⟨(hwf.1 A hA).2.1, (hwf.1 A hA).2.2⟩⟩
  exact ⟨fun F hF => posBranch_nodes_props (fun D hD => (hmem D hD).2) F hF,
    posBranch_trunc_weight_le hp0 hγ0 fun D hD =>
      ⟨(hmem D hD).1, fun A hA => ((hmem D hD).2 A hA).1⟩,
    posBranch_nodes_weight_le hp0 hγ0 fun D hD =>
      ⟨(hmem D hD).1, fun A hA => ((hmem D hD).2 A hA).1⟩⟩

/-- Shared node-size, support, and truncation-inclusion bounds for `approxAndRawOut`. -/
private theorem approxAndRawOut_nodes_props {P : ApproxParams} (hP : ParamsStepOK n P)
    {U : Finset (Fin n)} {r : ℕ} (hr_pos : 1 ≤ r) {ch : List (SignedPairDNF n)}
    (hch_wf : ∀ S ∈ ch, S.body.WellFormed (cliqueEdges U) P.p P.γ r) :
    (∀ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).nodes,
      x.card ≤ rRaw P.s r ∧ x ⊆ cliqueEdges U) ∧
    (∀ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).trunc,
      x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).nodes) := by
  have hitems := andRawItems_valid (s := P.s) hP.hp0 hP.hγ0 hch_wf
  have hpb := (posBranch_andRawPosList_props_weights hP.hp0 hP.hγ0 hch_wf).1
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨B, hB0, hxB⟩ := mem_biUnion.mp hx
    have hBp : B.card ≤ P.s * r ∧ B ⊆ cliqueEdges U := by
      unfold andRawD0 at hB0
      split_ifs at hB0 with h1 h2
      · cases hB0
      · obtain rfl := mem_singleton.mp hB0; exact ⟨Nat.zero_le _, empty_subset _⟩
      · exact hpb B (posBranch_accept_subset_nodes P.s _ hB0)
    have hnp := cleanDiffAux_nodes_props hP.hp0 hP.hp1 (by have := hP.hγ0; positivity)
      hP.hτ0 hP.hτ1 (Nat.mul_pos (Nat.succ_pos P.s) hr_pos)
      (P.thresh_antitone hP.hL1) (fun t _ => P.thresh_one_le hP.hL1 t)
      (P.thresh_nonneg hP.hL1) hitems hBp.2 x hxB
    exact ⟨hnp.2.1.trans (Nat.add_le_add_right hBp.1 _), hnp.2.2⟩
  · obtain ⟨B, hB0, hxB⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨B, hB0, cleanDiffAux_trunc_subset_nodes _ _ _ _ _ _ _ _ hxB⟩

open scoped Classical in
/-- Single-batch failure probability bound for a valid `CleanBatch` at a node `x` of
`approxAndRawOut`. -/
private theorem oneBatch_bad_prob_le {g : ℕ}
    {P : ApproxParams} {δ_layer : ℝ} (hB : ParamsLayerBudget n g P δ_layer)
    {U : Finset (Fin n)} {ℓ : ℕ} (hlt : ℓ < P.d)
    {E_X : Finset (Edge n)} (hEX : E_X.card ≤ P.k.choose 2)
    {x : Finset (Edge n)} (hxcard : x.card ≤ rRaw P.s (widthAt P.s ℓ))
    {b : CleanBatch n}
    (hbv : b.Valid (cliqueEdges U \ x) P.p
      ((2 : ℝ) ^ x.card * ((2 : ℝ) ^ ((P.s + 1) * widthAt P.s ℓ) * P.γ)) P.τ
      ((P.s + 1) * widthAt P.s ℓ) (widthAt P.s ℓ) P.thresh) :
    let r := widthAt P.s ℓ
    let rPos := (P.s + 1) * r
    bernProb (cliqueEdges U) P.p (fun G => ¬b.GoodOn G E_X) ≤
      2 * Real.exp (-P.L / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos))) +
        ((2 : ℝ) ^ (2 * (P.m * (rPos + r) + P.k.choose 2) + 4) * P.τ) ^ P.m +
        ((n ^ 2 + 1 : ℝ) ^ r) *
          Real.exp (-(P.τ * P.L) / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos))) := by
  intro r rPos
  set rOut := rRaw P.s r
  have hp0 := hB.hp0
  have hγ0 := hB.hγ0
  have hτ0 := hB.hτ0
  have hL0 : 0 ≤ P.L := le_trans zero_le_one hB.hL1
  have hrPos_pos : 1 ≤ rPos := Nat.mul_pos (Nat.succ_pos P.s) (widthAt_pos hB.hs ℓ)
  have hbparams := hB.hbatch_params ℓ hlt
  have hcore_lt : b.core.card < rPos := hbv.core_card_lt
  have hrPos_le_max : rPos ≤ rPosMax P.s P.d :=
    Nat.mul_le_mul_left (P.s + 1) (widthAt_mono hB.hs hlt.le)
  have hth_eq : P.thresh b.core.card = P.L * P.thresh (b.core.card + 1) := by
    unfold ApproxParams.thresh
    rw [show rPosMax P.s P.d - b.core.card = (rPosMax P.s P.d - (b.core.card + 1)) + 1 by omega,
      pow_succ']
  set μ : ℝ := (b.petals.card : ℝ) * P.p ^ b.petalSize
  set M_lo : ℝ := P.thresh (b.core.card + 1)
  have hM_lo1 : 1 ≤ M_lo := P.thresh_one_le hB.hL1 _
  have hμ_gt : P.L * M_lo / (rPos : ℝ) < μ := by
    rw [← hth_eq]
    exact hbv.petals_weight_gt
  have hμ_pos : 0 < μ := lt_of_le_of_lt (by positivity) hμ_gt
  have hM_ratio : M_lo ≤ P.τ * μ := by
    have h1 : (rPos : ℝ) * M_lo ≤ P.τ * (P.L * M_lo) := by
      have := hbparams.1
      nlinarith
    have h2 : (P.τ * (P.L * M_lo)) / (rPos : ℝ) ≤ P.τ * μ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hμ_gt.le hB.hτ0.le
    have h3 : M_lo ≤ (P.τ * (P.L * M_lo)) / (rPos : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (rPos : ℝ))]
      linarith
    exact h3.trans h2
  have hγθ : ((2 : ℝ) ^ x.card * ((2 : ℝ) ^ rPos * P.γ)) * P.τ⁻¹ ^ rPos ≤ P.τ := by
    rw [show ((2 : ℝ) ^ x.card * ((2 : ℝ) ^ rPos * P.γ)) * P.τ⁻¹ ^ rPos =
        (2 : ℝ) ^ (x.card + rPos) * P.γ * P.τ⁻¹ ^ rPos by rw [pow_add]; ring]
    refine le_trans ?_ hbparams.2
    have h2p : (2 : ℝ) ^ (x.card + rPos) ≤ (2 : ℝ) ^ (rOut + rPos) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    gcongr
  have h1 := bernProb_cleanBatch_not_goodOn_le (U := U) (E_X := E_X) sdiff_subset
    hB.hp0 hB.hp1 (by positivity) hB.hτ0 hB.hτ1 hB.hτ0.le hB.hτ1
    (P.thresh_nonneg hB.hL1) hbv hμ_pos (hM_lo1.trans hM_ratio) hM_ratio hγθ le_rfl P.m
  have hpet_le : b.petalSize ≤ rPos := hbv.petalSize_le
  have hden_le : 1 + (2 : ℝ) ^ b.petalSize * M_lo ≤ (1 + (2 : ℝ) ^ rPos) * M_lo := by
    have h2p : (2 : ℝ) ^ b.petalSize ≤ (2 : ℝ) ^ rPos := pow_le_pow_right₀ (by norm_num) hpet_le
    nlinarith
  have hratio1 : P.L / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos)) ≤
      μ / (8 * (1 + (2 : ℝ) ^ b.petalSize * M_lo)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : P.L * M_lo ≤ μ * (rPos : ℝ) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < (rPos : ℝ))).mp hμ_gt.le
    calc P.L * (8 * (1 + (2 : ℝ) ^ b.petalSize * M_lo))
        ≤ P.L * (8 * ((1 + (2 : ℝ) ^ rPos) * M_lo)) := by gcongr
      _ = (P.L * M_lo) * (8 * (1 + (2 : ℝ) ^ rPos)) := by ring
      _ ≤ (μ * (rPos : ℝ)) * (8 * (1 + (2 : ℝ) ^ rPos)) := by gcongr
      _ = μ * (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos)) := by ring
  have hexp1 : Real.exp (-μ / (8 * (1 + (2 : ℝ) ^ b.petalSize * M_lo))) ≤
      Real.exp (-P.L / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div]
    exact neg_le_neg hratio1
  have hexp2 : Real.exp (-(P.τ * μ) / (8 * (1 + (2 : ℝ) ^ b.petalSize * M_lo))) ≤
      Real.exp (-(P.τ * P.L) / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div]
    refine neg_le_neg ?_
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hratio1 hB.hτ0.le
  have hpow_m : ((2 : ℝ) ^ (2 * (P.m * (b.petalSize + r) + E_X.card) + 4) * P.τ) ^ P.m ≤
      ((2 : ℝ) ^ (2 * (P.m * (rPos + r) + P.k.choose 2) + 4) * P.τ) ^ P.m := by
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) ?_) hB.hτ0.le) P.m
    have : P.m * (b.petalSize + r) ≤ P.m * (rPos + r) := Nat.mul_le_mul_left P.m (by omega)
    omega
  have hVcard : (((cliqueEdges U \ x).card + 1 : ℝ) ^ r) ≤ (n ^ 2 + 1 : ℝ) ^ r := by
    have hc : ((cliqueEdges U \ x).card : ℝ) ≤ (n ^ 2 : ℝ) := by
      exact_mod_cast (card_le_card sdiff_subset).trans (card_cliqueEdges_le_sq U)
    gcongr
  have h3 := mul_le_mul hVcard hexp2 (Real.exp_pos _).le (by positivity)
  linarith

open scoped Classical in
/-- Uniform batch failure bound for `cleanAt` at any `x ∈ (approxAndRawOut ...).nodes` and fixed
`E_X` with `E_X.card ≤ P.k.choose 2`. -/
private theorem oneGate_batches_bad_prob_le {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} {δ_layer : ℝ} (hB : ParamsLayerBudget n g P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true)
    (k : Fin g) (heq : prog.depthsWith Unbounded.andOrCost k = st.level + 1)
    (hne : (prog.lines k).op ≠ .not) {E_X : Finset (Edge n)} (hEX : E_X.card ≤ P.k.choose 2) :
    let r := widthAt P.s st.level
    let rPos := (P.s + 1) * r
    let rOut := rRaw P.s r
    let ch := gateChildren prog st.wireApprox k
    let bCnt := ((n ^ 2 + 1 : ℝ) ^ rOut) * ((n ^ 2 + 1 : ℝ) ^ rPos)
    let bErr := 2 * Real.exp (-P.L / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos))) +
      ((2 : ℝ) ^ (2 * (P.m * (rPos + r) + P.k.choose 2) + 4) * P.τ) ^ P.m +
      ((n ^ 2 + 1 : ℝ) ^ r) *
        Real.exp (-(P.τ * P.L) / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos)))
    bernProb (cliqueEdges U) P.p (fun G =>
      ∃ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).nodes,
        ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ rPos P.thresh (andRawItems P.s ch) x).batches,
          ¬b.GoodOn G E_X) ≤ bCnt * bErr := by
  intro r rPos rOut ch bCnt bErr
  have hp0 := hB.hp0
  have hγ0 := hB.hγ0
  have hτ0 := hB.hτ0
  have hr_pos : 1 ≤ r := widthAt_pos hB.hs st.level
  have hrPos_pos : 1 ≤ rPos := Nat.mul_pos (Nat.succ_pos P.s) hr_pos
  have hch_wf := gateChildren_wellFormed prog hval hgood heq hne
  have hitems := andRawItems_valid (s := P.s) hB.hp0 hB.hγ0 hch_wf
  have hnodes_props := (approxAndRawOut_nodes_props hB.toParamsStepOK hr_pos hch_wf).1
  have hbErr0 : 0 ≤ bErr := by
    dsimp only [bErr]
    positivity
  have hcov : bernProb (cliqueEdges U) P.p (fun G =>
      ∃ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).nodes,
        ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ rPos P.thresh (andRawItems P.s ch) x).batches,
          ¬b.GoodOn G E_X) ≤
      ∑ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).nodes,
        ∑ b ∈ (cleanAt (cliqueEdges U) P.p P.τ rPos P.thresh
            (andRawItems P.s ch) x).batches.toFinset,
          bernProb (cliqueEdges U) P.p (fun G => ¬b.GoodOn G E_X) := by
    refine (bernProb_exists_le _ _ hB.hp0 hB.hp1
      (fun x G => ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ rPos P.thresh
        (andRawItems P.s ch) x).batches, ¬b.GoodOn G E_X)).trans (sum_le_sum fun x _ => ?_)
    have h1 := bernProb_mono hB.hp0 hB.hp1 (s := cliqueEdges U)
      (P := fun G => ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ rPos P.thresh
        (andRawItems P.s ch) x).batches, ¬b.GoodOn G E_X)
      (Q := fun G => ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ rPos P.thresh
        (andRawItems P.s ch) x).batches.toFinset, ¬b.GoodOn G E_X)
      (fun G _ ⟨b, hb, hng⟩ => ⟨b, List.mem_toFinset.mpr hb, hng⟩)
    exact h1.trans
      (bernProb_exists_le _ _ hB.hp0 hB.hp1 fun (b : CleanBatch n) G => ¬b.GoodOn G E_X)
  refine hcov.trans ?_
  calc _ ≤ ∑ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).nodes,
            (((n ^ 2 + 1 : ℝ) ^ rPos) * bErr) := by
          refine sum_le_sum fun x hx => ?_
          have hinv := cleanAt_inv hB.hp0 hB.hp1 (by positivity) hB.hτ0 hB.hτ1 hrPos_pos
            (P.thresh_antitone hB.hL1) (fun t _ => P.thresh_one_le hB.hL1 t)
            (P.thresh_nonneg hB.hL1) hitems x
          calc _ ≤ ∑ _b ∈ (cleanAt (cliqueEdges U) P.p P.τ rPos P.thresh
                    (andRawItems P.s ch) x).batches.toFinset, bErr :=
                  sum_le_sum fun b hb =>
                    oneBatch_bad_prob_le hB hlt hEX (hnodes_props x hx).1
                      (hinv.batches_valid b (List.mem_toFinset.mp hb)).2.2.2.2
            _ = ((cleanAt (cliqueEdges U) P.p P.τ rPos P.thresh
                  (andRawItems P.s ch) x).batches.toFinset.card : ℝ) * bErr := by
                  rw [sum_const, nsmul_eq_mul]
            _ ≤ ((n ^ 2 + 1 : ℝ) ^ rPos) * bErr := by
                  refine mul_le_mul_of_nonneg_right ?_ hbErr0
                  set bs := (cleanAt (cliqueEdges U) P.p P.τ rPos P.thresh
                    (andRawItems P.s ch) x).batches
                  have hinj : Set.InjOn CleanBatch.core (bs.toFinset : Set (CleanBatch n)) :=
                    fun b₁ hb₁ b₂ hb₂ hce =>
                      (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hinv.batches_nodup)).mp
                        hinv.batches_nodup _ (List.mem_toFinset.mp hb₁) _
                        (List.mem_toFinset.mp hb₂) hce
                  rw [← card_image_of_injOn hinj]
                  exact card_le_sq_add_one_pow fun C hC => by
                    obtain ⟨b, hb, rfl⟩ := mem_image.mp hC
                    have hbv := (hinv.batches_valid b (List.mem_toFinset.mp hb)).2.2.2.2
                    exact ⟨hbv.core_card_lt.le, hbv.core_sub.trans sdiff_subset⟩
    _ = ((approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).nodes.card : ℝ) *
          (((n ^ 2 + 1 : ℝ) ^ rPos) * bErr) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ bCnt * bErr := by
          dsimp only [bCnt]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (card_le_sq_add_one_pow hnodes_props) (by positivity)

/-- Classical-decidability wrapper around `sliceProb` avoiding `DecidablePred` overhead. -/
private noncomputable def cUProb (U : Finset (Fin n)) (k : ℕ) (P : Finset (Fin n) → Prop) : ℝ :=
  @sliceProb (Fin n) U k P (fun X => Classical.propDecidable (P X))

private theorem cUProb_eq_sliceProb (U : Finset (Fin n)) (k : ℕ)
    (P : Finset (Fin n) → Prop) [DecidablePred P] :
    cUProb U k P = sliceProb U k P := by
  unfold cUProb sliceProb
  congr 3
  ext X
  simp only [mem_filter]

open scoped Classical in
private theorem cUProb_eq_zero_of_false (U : Finset (Fin n)) (k : ℕ) {P : Finset (Fin n) → Prop}
    (h : ∀ X ∈ U.powersetCard k, ¬P X) : cUProb U k P = 0 := by
  rw [cUProb_eq_sliceProb, sliceProb, filter_eq_empty_iff.mpr h, card_empty,
    Nat.cast_zero, zero_div]

open scoped Classical in
private theorem cUProb_mono (U : Finset (Fin n)) (k : ℕ) {P Q : Finset (Fin n) → Prop}
    (h : ∀ X ∈ U.powersetCard k, P X → Q X) : cUProb U k P ≤ cUProb U k Q := by
  rw [cUProb_eq_sliceProb, cUProb_eq_sliceProb]
  exact sliceProb_mono U k h

open scoped Classical in
private theorem cUProb_or_le (U : Finset (Fin n)) (k : ℕ) (P Q : Finset (Fin n) → Prop) :
    cUProb U k (fun X => P X ∨ Q X) ≤ cUProb U k P + cUProb U k Q := by
  rw [cUProb_eq_sliceProb, cUProb_eq_sliceProb, cUProb_eq_sliceProb]
  exact sliceProb_or_le U k P Q

open scoped Classical in
private theorem cUProb_exists_le {ι : Type*} (I : Finset ι) (U : Finset (Fin n)) (k : ℕ)
    (P : ι → Finset (Fin n) → Prop) :
    cUProb U k (fun X => ∃ i ∈ I, P i X) ≤ ∑ i ∈ I, cUProb U k (P i) := by
  rw [cUProb_eq_sliceProb,
    sum_congr rfl fun i _ => cUProb_eq_sliceProb U k (P i)]
  exact sliceProb_exists_le I U k P

open scoped Classical in
private theorem cUProb_mul_choose_eq (U : Finset (Fin n)) (k : ℕ) (P : Finset (Fin n) → Prop) :
    (U.card.choose k : ℝ) * cUProb U k P =
      ∑ X ∈ U.powersetCard k, if P X then (1 : ℝ) else 0 := by
  by_cases hch : U.card.choose k = 0
  · have hemp : U.powersetCard k = ∅ := by
      rw [← card_eq_zero, card_powersetCard]; exact hch
    simp [hch, hemp]
  · have hpos : (U.card.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hch
    rw [cUProb_eq_sliceProb, sliceProb, mul_div_cancel₀ _ hpos, card_filter,
      Nat.cast_sum]
    exact sum_congr rfl fun _ _ => by split_ifs <;> simp

/-- Planted average of `oneGate_batches_bad_prob_le` over uniform `X ∈ U.powersetCard P.k`. -/
private theorem oneGate_batches_bad_planted_le {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} {δ_layer : ℝ} (hB : ParamsLayerBudget n g P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true)
    (k : Fin g) (heq : prog.depthsWith Unbounded.andOrCost k = st.level + 1)
    (hne : (prog.lines k).op ≠ .not) :
    let r := widthAt P.s st.level
    let rPos := (P.s + 1) * r
    let rOut := rRaw P.s r
    let ch := gateChildren prog st.wireApprox k
    let bCnt := ((n ^ 2 + 1 : ℝ) ^ rOut) * ((n ^ 2 + 1 : ℝ) ^ rPos)
    let bErr := 2 * Real.exp (-P.L / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos))) +
      ((2 : ℝ) ^ (2 * (P.m * (rPos + r) + P.k.choose 2) + 4) * P.τ) ^ P.m +
      ((n ^ 2 + 1 : ℝ) ^ r) *
        Real.exp (-(P.τ * P.L) / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos)))
    bernExpect (cliqueEdges U) P.p (fun G => cUProb U P.k fun X =>
      ∃ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).nodes,
        ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ rPos P.thresh (andRawItems P.s ch) x).batches,
          ¬b.GoodOn G (cliqueEdges X)) ≤ bCnt * bErr := by
  intro r rPos rOut ch bCnt bErr
  have hkU : P.k ≤ U.card := (hval.2.2.2 hgood).2.1
  have hch_pos : (0 : ℝ) < (U.card.choose P.k : ℝ) := by exact_mod_cast Nat.choose_pos hkU
  rw [← mul_le_mul_iff_right₀ hch_pos, ← bernExpect_mul_const]
  rw [bernExpect_congr fun G _ => cUProb_mul_choose_eq U P.k _, bernExpect_sum]
  calc ∑ X ∈ U.powersetCard P.k, bernExpect (cliqueEdges U) P.p (fun G =>
          @ite ℝ (∃ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).nodes,
            ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ rPos P.thresh
              (andRawItems P.s ch) x).batches, ¬b.GoodOn G (cliqueEdges X))
            (Classical.propDecidable _) 1 0)
      ≤ ∑ _X ∈ U.powersetCard P.k, (bCnt * bErr) := by
          refine sum_le_sum fun X hX => ?_
          have hEXc : (cliqueEdges X).card ≤ P.k.choose 2 := by
            rw [card_cliqueEdges, (mem_powersetCard.mp hX).2]
          exact (@bernExpect_ite_eq_bernProb _ (cliqueEdges U) P.p _
            (fun G => Classical.propDecidable _)).trans_le
            (oneGate_batches_bad_prob_le prog hB hval hlt hgood k heq hne hEXc)
    _ = (U.card.choose P.k : ℝ) * (bCnt * bErr) := by
          rw [sum_const, card_powersetCard, nsmul_eq_mul]

/-- Shared node-size and weight bounds for `diffExpand` of a gate at depth `≤ st.level`. -/
private theorem diffGate_props_weights {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} (hP : ParamsStepOK n P)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hgood : st.allGood = true)
    (j : Fin g) (hjd : prog.depthsWith Unbounded.andOrCost j ≤ st.level) :
    let r := widthAt P.s st.level
    let rOut := rRaw P.s r
    let F := (st.wireApprox (.gate j)).body
    (∀ x ∈ (diffExpand P.s F.dom F ∅).nodes, x.card ≤ rOut ∧ x ⊆ cliqueEdges U) ∧
    weightSum P.p (diffExpand P.s F.dom F ∅).trunc ≤
      P.γ * ((2 : ℝ) ^ ((P.s + 1) * r) * P.γ) ^ P.s ∧
    weightSum P.p (diffExpand P.s F.dom F ∅).nodes ≤
      P.γ * (1 + (2 : ℝ) ^ ((P.s + 1) * r) * P.γ) ^ P.s := by
  intro r rOut F
  have hp0 := hP.hp0; have hγ0 := hP.hγ0
  have hwf := (hval.2.2.2 hgood).2.2 (.gate j) hjd
  have hrle1 : (P.s + 1) * r ≤ rOut := by
    have : rOut = P.s * r + P.s * ((P.s + 1) * r + r) := rfl
    have h1 : (P.s + 1) * r ≤ P.s * ((P.s + 1) * r + r) := by
      calc (P.s + 1) * r ≤ (P.s + 1) * r + r := Nat.le_add_right _ _
        _ = 1 * ((P.s + 1) * r + r) := (one_mul _).symm
        _ ≤ P.s * ((P.s + 1) * r + r) := Nat.mul_le_mul_right _ hP.hs
    omega
  have hF_sp : IsSpread P.p P.γ F.dom ∧ (∀ A ∈ F.dom, A.card ≤ r) ∧
      ∀ A ∈ F.dom, IsSpread P.p P.γ (F.neg A) ∧ ∀ C ∈ F.neg A, C.card ≤ r :=
    ⟨hwf.2.1, fun A hA => (hwf.1 A hA).2.1,
     fun A hA => ⟨(hwf.2.2 A hA).2.1, fun C hC => ((hwf.2.2 A hA).1 C hC).2.1⟩⟩
  have hadd : r + P.s * r = (P.s + 1) * r := by ring
  have hdom : weightSum P.p F.dom ≤ P.γ :=
    weightSum_le_of_isSpread (fun A hA => (hwf.1 A hA).1) hwf.2.1
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hp := diffExpand_nodes_props (V := cliqueEdges U) (r₀ := r) (r := r)
      (fun B hB => ⟨(hwf.1 B hB).2.1, (hwf.1 B hB).2.2⟩)
      ⟨fun A hA => ⟨(hwf.1 A hA).2.1, (hwf.1 A hA).2.2⟩,
       fun A hA C hC => ⟨((hwf.2.2 A hA).1 C hC).2.1, ((hwf.2.2 A hA).1 C hC).2.2⟩⟩ x hx
    exact ⟨by omega, hp.2.2⟩
  · exact (hadd ▸ diffExpand_trunc_weight_le (s := P.s) (r₀ := r) (r := r) hp0 hγ0
      (fun B hB => (hwf.1 B hB).2.1) hF_sp).trans (mul_le_mul_of_nonneg_right hdom (by positivity))
  · exact (hadd ▸ diffExpand_nodes_weight_le (s := P.s) (r₀ := r) (r := r) hp0 hγ0
      (fun B hB => (hwf.1 B hB).2.1) hF_sp).trans (mul_le_mul_of_nonneg_right hdom (by positivity))

/-- Shared node-size and support bounds for the three restriction DNFs of a non-NOT gate. -/
private theorem restrGate_nodes_props {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} (hP : ParamsStepOK n P)
    {U U' : Finset (Fin n)} {G_ext G_step : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true)
    (k : Fin g) (hkd : prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1)
    (hne : (prog.lines k).op ≠ .not) :
    let rNext := widthAt P.s (st.level + 1)
    let F := (rawGateAt prog P U st k).body
    (∀ y ∈ restrictFiberNodes U' G_step P.s F, y.card ≤ rNext ∧ y ⊆ cliqueEdges U') ∧
    (∀ y ∈ (posBranch P.s (restrictZeroList U' G_step F)).nodes,
      y.card ≤ rNext ∧ y ⊆ cliqueEdges U') ∧
    (∀ y ∈ (diffExpand P.s (restrictDZero U' G_step P.s F)
      (restrictPosPair U' G_step P.s F) ∅).nodes, y.card ≤ rNext ∧ y ⊆ cliqueEdges U') := by
  intro rNext F
  set rOut := rRaw P.s (widthAt P.s st.level)
  have hraw := rawGateAt_wellFormed prog hP hval hlt hgood k hkd hne
  have h1r : (P.s + 1) * rOut ≤ rNext := by
    have : rNext = (P.s + 1) * (P.s * rOut) := rfl
    rw [this]; exact Nat.mul_le_mul_left (P.s + 1) (Nat.le_mul_of_pos_left rOut hP.hs)
  have h2r : P.s * rOut ≤ rNext := by
    have : rNext = (P.s + 1) * (P.s * rOut) := rfl
    rw [this]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos P.s)
  have h3r : P.s * rOut + P.s * (P.s * rOut) = rNext := by
    have : rNext = (P.s + 1) * (P.s * rOut) := rfl; rw [this]; ring
  have hneg_props : ∀ {A₀}, A₀ ∈ F.dom → ∀ C ∈ restrictPosDNF U' G_step (F.neg A₀),
      C.card ≤ rOut ∧ C ⊆ cliqueEdges U' := by
    intro A₀ hA₀ C hC
    obtain ⟨B₀, hB₀, rfl⟩ := mem_image.mp hC
    exact ⟨(card_le_card inter_subset_left).trans
      ((hraw.2.2 A₀ hA₀).1 B₀ (mem_filter.mp hB₀).1).2.1, inter_subset_right⟩
  have hfib_props : ∀ A', ∀ D ∈ restrictFiber U' G_step F A',
      ∀ C ∈ D, C.card ≤ rOut ∧ C ⊆ cliqueEdges U' := by
    intro A' D hD
    obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hD
    exact hneg_props (mem_filter.mp (mem_filter.mp (mem_toList.mp hA₀)).1).1
  have hzero_props : ∀ D ∈ restrictZeroList U' G_step F,
      ∀ C ∈ D, C.card ≤ rOut ∧ C ⊆ cliqueEdges U' := by
    intro D hD
    obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hD
    exact hneg_props (mem_filter.mp (mem_filter.mp (mem_toList.mp hA₀)).1).1
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨A', hA', hyA⟩ := mem_biUnion.mp hy
    obtain ⟨B, hB0, rfl⟩ := mem_image.mp hyA
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
    have hAs := (mem_filter.mp (mem_filter.mp hA).1).1
    have hA'c : (A ∩ cliqueEdges U').card ≤ rOut :=
      (card_le_card inter_subset_left).trans (hraw.1 A hAs).1
    have hp := posBranch_nodes_props (V := cliqueEdges U') (r := rOut) (hfib_props _) B hB0
    have hcu := card_union_le (A ∩ cliqueEdges U') B
    have : (P.s + 1) * rOut = rOut + P.s * rOut := by ring
    exact ⟨by omega, union_subset inter_subset_right hp.2⟩
  · intro y hy
    have hp := posBranch_nodes_props (V := cliqueEdges U') (r := rOut) hzero_props y hy
    exact ⟨hp.1.trans h2r, hp.2⟩
  · intro y hy
    have hp := diffExpand_nodes_props (V := cliqueEdges U') (r₀ := P.s * rOut) (r := P.s * rOut)
      (fun B hB0 => posBranch_nodes_props (V := cliqueEdges U') (r := rOut) hzero_props B
        (posBranch_accept_subset_nodes P.s _ hB0))
      ⟨fun A' hA' => by
          obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
          have hAs := (mem_filter.mp (mem_filter.mp hA).1).1
          exact ⟨(card_le_card inter_subset_left).trans
            ((hraw.1 A hAs).1.trans (Nat.le_mul_of_pos_left rOut hP.hs)), inter_subset_right⟩,
       fun A' _ C hC => posBranch_nodes_props (V := cliqueEdges U') (r := rOut) (hfib_props A') C
          (posBranch_accept_subset_nodes P.s _ hC)⟩ y hy
    exact ⟨by omega, hp.2.2⟩

/-- Subadditive measure on graph/clique events `(G, E_X) ↦ Prop` unifying unplanted (`bernProb`) and
planted (`bernExpect ∘ cUProb`) one-layer error bounds. -/
private structure EventMeasure (n : ℕ) where
  eval : (Finset (Edge n) → Finset (Edge n) → Prop) → ℝ
  mono : ∀ {P Q}, (∀ G E_X, P G E_X → Q G E_X) → eval P ≤ eval Q
  or_le : ∀ P Q, eval (fun G E_X => P G E_X ∨ Q G E_X) ≤ eval P + eval Q
  exists_le : ∀ {ι : Type} (I : Finset ι) (P : ι → Finset (Edge n) → Finset (Edge n) → Prop),
    eval (fun G E_X => ∃ i ∈ I, P i G E_X) ≤ ∑ i ∈ I, eval (P i)
  eq_zero : ∀ {P}, (∀ G E_X, ¬P G E_X) → eval P = 0

private theorem EventMeasure.or3_le (μ : EventMeasure n)
    (P Q R : Finset (Edge n) → Finset (Edge n) → Prop) :
    μ.eval (fun G E_X => P G E_X ∨ Q G E_X ∨ R G E_X) ≤ μ.eval P + μ.eval Q + μ.eval R := by
  have h1 := μ.or_le P (fun G E_X => Q G E_X ∨ R G E_X)
  have h2 := μ.or_le Q R
  linarith

private theorem EventMeasure.or_guard_left_le (μ : EventMeasure n) (c : Prop)
    (P Q : Finset (Edge n) → Finset (Edge n) → Prop) :
    μ.eval (fun G E_X => (c ∧ P G E_X) ∨ Q G E_X) ≤ μ.eval P + μ.eval Q :=
  (μ.mono fun _ _ h => h.imp And.right id).trans (μ.or_le P Q)

private theorem EventMeasure.or3_guard_mid_le (μ : EventMeasure n) (c : Prop)
    (P Q R : Finset (Edge n) → Finset (Edge n) → Prop) :
    μ.eval (fun G E_X => P G E_X ∨ (c ∧ Q G E_X) ∨ R G E_X) ≤ μ.eval P + μ.eval Q + μ.eval R :=
  (μ.mono fun _ _ h => h.imp id (fun h' => h'.imp And.right id)).trans (μ.or3_le P Q R)

private theorem EventMeasure.exists_fin_guarded_le {g : ℕ} (μ : EventMeasure n)
    {cond : Fin g → Prop} {Q : Fin g → Finset (Edge n) → Finset (Edge n) → Prop}
    {B : ℝ} (hB0 : 0 ≤ B) (hbound : ∀ k, cond k → μ.eval (Q k) ≤ B) :
    μ.eval (fun G E_X => ∃ k : Fin g, cond k ∧ Q k G E_X) ≤ (g : ℝ) * B := by
  have h1 : μ.eval (fun G E_X => ∃ k : Fin g, cond k ∧ Q k G E_X) ≤
      μ.eval (fun G E_X => ∃ k ∈ (univ : Finset (Fin g)), cond k ∧ Q k G E_X) :=
    μ.mono fun _ _ ⟨k, hc, hq⟩ => ⟨k, mem_univ k, hc, hq⟩
  refine h1.trans ((μ.exists_le univ _).trans ?_)
  calc ∑ k ∈ (univ : Finset (Fin g)), μ.eval (fun G E_X => cond k ∧ Q k G E_X)
      ≤ ∑ _k ∈ (univ : Finset (Fin g)), B := by
        refine sum_le_sum fun k _ => ?_
        by_cases hc : cond k
        · exact (μ.mono fun _ _ h => h.2).trans (hbound k hc)
        · rw [μ.eq_zero fun _ _ h => hc h.1]; exact hB0
    _ = (g : ℝ) * B := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem EventMeasure.exists_fin_guarded2_le {g : ℕ} (μ : EventMeasure n)
    {c₁ c₂ : Fin g → Prop} {Q : Fin g → Finset (Edge n) → Finset (Edge n) → Prop}
    {B : ℝ} (hB0 : 0 ≤ B) (hbound : ∀ k, c₁ k → c₂ k → μ.eval (Q k) ≤ B) :
    μ.eval (fun G E_X => ∃ k : Fin g, c₁ k ∧ c₂ k ∧ Q k G E_X) ≤ (g : ℝ) * B :=
  (μ.mono (Q := fun G E_X => ∃ k : Fin g, (c₁ k ∧ c₂ k) ∧ Q k G E_X)
    fun _ _ ⟨k, h1, h2, hq⟩ => ⟨k, ⟨h1, h2⟩, hq⟩).trans
    (μ.exists_fin_guarded_le hB0 fun k ⟨h1, h2⟩ => hbound k h1 h2)

private noncomputable def unpMeas (U : Finset (Fin n)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    EventMeasure n where
  eval Q := bernProb (cliqueEdges U) p (fun G => Q G ∅)
  mono h := bernProb_mono hp0 hp1 fun G _ hG => h G ∅ hG
  or_le P Q := bernProb_or_le (cliqueEdges U) hp0 hp1 (fun G => P G ∅) (fun G => Q G ∅)
  exists_le I Q := bernProb_exists_le I (cliqueEdges U) hp0 hp1 (fun i G => Q i G ∅)
  eq_zero h := by
    unfold bernProb
    rw [bernExpect_congr (g := fun _ => 0) fun G _ => by simp [h G ∅], bernExpect_const]

private noncomputable def plMeas (U : Finset (Fin n)) (k : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : EventMeasure n where
  eval Q := bernExpect (cliqueEdges U) p (fun G => cUProb U k (fun X => Q G (cliqueEdges X)))
  mono h := bernExpect_le_bernExpect hp0 hp1 fun G _ => cUProb_mono U k fun X _ hX => h G _ hX
  or_le P Q := by
    rw [← bernExpect_add]
    exact bernExpect_le_bernExpect hp0 hp1 fun G _ => cUProb_or_le U k _ _
  exists_le I Q := by
    rw [← bernExpect_sum]
    exact bernExpect_le_bernExpect hp0 hp1 fun G _ => cUProb_exists_le I U k _
  eq_zero h := by
    rw [bernExpect_congr (g := fun _ => 0) fun G _ =>
      cUProb_eq_zero_of_false U k fun X _ => h G _, bernExpect_const]

private def dnfEvalEv (D : PosDNF n) (G E_X : Finset (Edge n)) : Prop :=
  D.eval (G ∪ E_X)

private def dnfHighPotEv (k : ℕ) (D : PosDNF n) (G E_X : Finset (Edge n)) : Prop :=
  ∃ y ∈ D, y ⊆ G ∪ E_X ∧ ((k : ℝ) + 1) / 4 ≤ potential k (y ∩ E_X)

open scoped Classical in
private theorem unpMeas_eval_le {U : Finset (Fin n)} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {R : ℕ} {D : PosDNF n} (hD : ∀ F ∈ D, F.card ≤ R ∧ F ⊆ cliqueEdges U) :
    (unpMeas U hp0 hp1).eval (dnfEvalEv D) ≤ 1 * weightSum p D := by
  dsimp only [unpMeas, dnfEvalEv]
  rw [one_mul]
  simpa only [union_empty] using bernProb_posDNF_eval_le hp0 hp1 fun F hF => (hD F hF).2

private theorem plMeas_dnf_le {g : ℕ} {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n g P δ_layer) {U : Finset (Fin n)} {ℓ R : ℕ}
    (hℓ : ℓ ≤ P.d) (hkU : P.k ≤ U.card) (hsz : sizeThresh n P.βStep ℓ ≤ (U.card : ℝ))
    (useHP : Bool) {D : PosDNF n} (hD : ∀ F ∈ D, F.card ≤ R ∧ F ⊆ cliqueEdges U) :
    (plMeas U P.k hB.hp0 hB.hp1).eval (cond useHP (dnfHighPotEv P.k D) (dnfEvalEv D)) ≤
      ((2 : ℝ) ^ R * (2 * (P.k : ℝ)) ^ P.k *
        (n : ℝ) ^ (cond useHP (((P.d + 1 : ℕ) : ℝ) * P.βStep * (P.k : ℝ) - ((P.k : ℝ) + 1) / 4)
          (((P.d + 1 : ℕ) : ℝ) * P.βStep * (P.k : ℝ)))) * weightSum P.p D := by
  have hn1 : 1 ≤ n := by have := hB.hk; have := hB.hn; omega
  have hk2 : 2 ≤ P.k := by have := hB.hk; omega
  have hβ0 : 0 ≤ ((P.d + 1 : ℕ) : ℝ) * P.βStep := mul_nonneg (Nat.cast_nonneg _) hB.hβ0
  have hU_ge := (half_rpow_le_sizeThresh hn1 hB.hβ0 hℓ hB.hsize_beta).trans hsz
  cases useHP <;> dsimp only [plMeas, cond, dnfEvalEv, dnfHighPotEv] <;>
    rw [bernExpect_congr fun G _ => cUProb_eq_sliceProb _ _ _, hB.hp_eq]
  · exact bernExpect_plant_posDNF_eval_le hn1 hk2 hβ0 hkU hU_ge hD
  · exact bernExpect_plant_highPotential_le hn1 hk2 hβ0 hkU hU_ge hD

/-- Unified one-layer DNF bound for `RawBadEval` (`useNodes = false`) and `RawBadSmall`
(`useNodes = true`) under any subadditive event measure `μ` with linear weight factor `C`. -/
private theorem oneStep_rawDNF_le {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} (hP : ParamsStepOK n P)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hgood : st.allGood = true)
    (μ : EventMeasure n) (ev : PosDNF n → Finset (Edge n) → Finset (Edge n) → Prop)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ {D : PosDNF n},
      (∀ F ∈ D, F.card ≤ rRaw P.s (widthAt P.s st.level) ∧ F ⊆ cliqueEdges U) →
      μ.eval (ev D) ≤ C * weightSum P.p D)
    (useNodes : Bool) :
    let r := widthAt P.s st.level
    let rPos := (P.s + 1) * r
    let M := cleanSpreadBound rPos (P.thresh 0 + 1)
    let D0W := 1 + P.γ * ((2 : ℝ) ^ (2 * P.s * r + 1)) ^ P.s
    let W := (1 + M) * (2 : ℝ) ^ (P.s * r + P.s * (rPos + r) + rPos) * P.γ * P.τ⁻¹ ^ rPos
    let rawW := cond useNodes
      (P.γ * (1 + (2 : ℝ) ^ ((P.s + 1) * r) * P.γ) ^ P.s +
        (1 + (2 : ℝ) ^ (P.s * r) * P.γ) ^ P.s + D0W * ((1 + M) * (1 + W) ^ P.s))
      (P.γ * ((2 : ℝ) ^ ((P.s + 1) * r) * P.γ) ^ P.s +
        ((2 : ℝ) ^ (P.s * r) * P.γ) ^ P.s + D0W * W ^ P.s)
    μ.eval (fun G E_X =>
      (∃ j : Fin g, prog.depthsWith Unbounded.andOrCost j ≤ st.level ∧
        (st.wireApprox (.gate j)).body.hasNeg = true ∧
        ev (cond useNodes
          (diffExpand P.s (st.wireApprox (.gate j)).body.dom
            (st.wireApprox (.gate j)).body ∅).nodes
          (diffExpand P.s (st.wireApprox (.gate j)).body.dom
            (st.wireApprox (.gate j)).body ∅).trunc) G E_X) ∨
      (∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k = st.level + 1 ∧
        (prog.lines k).op ≠ .not ∧
        let ch := gateChildren prog st.wireApprox k
        (andRawPosList ch ≠ [] ∧
          ev (cond useNodes (posBranch P.s (andRawPosList ch)).nodes
            (posBranch P.s (andRawPosList ch)).trunc) G E_X) ∨
        ev (cond useNodes
          (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).nodes
          (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).trunc) G E_X)) ≤
      (g : ℝ) * (C * rawW) := by
  intro r rPos M D0W W rawW
  have hp0 := hP.hp0
  have hγ0 := hP.hγ0
  have hτ0 := hP.hτ0
  have hr_pos : 1 ≤ r := widthAt_pos hP.hs st.level
  have hrle2 : P.s * r ≤ rRaw P.s r := Nat.le_add_right _ _
  have hM0 : 0 ≤ M := cleanSpreadBound_nonneg rPos (by linarith [P.thresh_nonneg hP.hL1 0])
  have hdiffW0 : 0 ≤ C * cond useNodes (P.γ * (1 + (2 : ℝ) ^ ((P.s + 1) * r) * P.γ) ^ P.s)
      (P.γ * ((2 : ℝ) ^ ((P.s + 1) * r) * P.γ) ^ P.s) := by
    cases useNodes <;> exact mul_nonneg hC0 (by dsimp only [cond]; positivity)
  have hgateW0 : 0 ≤ C * cond useNodes
      ((1 + (2 : ℝ) ^ (P.s * r) * P.γ) ^ P.s + D0W * ((1 + M) * (1 + W) ^ P.s))
      (((2 : ℝ) ^ (P.s * r) * P.γ) ^ P.s + D0W * W ^ P.s) := by
    cases useNodes <;> dsimp only [cond, D0W, W] <;> positivity
  have hA : μ.eval (fun G E_X => ∃ j : Fin g, prog.depthsWith Unbounded.andOrCost j ≤ st.level ∧
      (st.wireApprox (.gate j)).body.hasNeg = true ∧
      ev (cond useNodes
        (diffExpand P.s (st.wireApprox (.gate j)).body.dom (st.wireApprox (.gate j)).body ∅).nodes
        (diffExpand P.s (st.wireApprox (.gate j)).body.dom
          (st.wireApprox (.gate j)).body ∅).trunc) G E_X) ≤
      (g : ℝ) * (C * cond useNodes (P.γ * (1 + (2 : ℝ) ^ ((P.s + 1) * r) * P.γ) ^ P.s)
        (P.γ * ((2 : ℝ) ^ ((P.s + 1) * r) * P.γ) ^ P.s)) := by
    refine μ.exists_fin_guarded2_le hdiffW0 fun j hjd _ => ?_
    have hd := diffGate_props_weights prog hP hval hgood j hjd
    cases useNodes
    · exact (hC fun x hx => hd.1 x (diffExpand_trunc_subset_nodes P.s _ _ ∅ hx)).trans
        (mul_le_mul_of_nonneg_left hd.2.1 hC0)
    · exact (hC hd.1).trans (mul_le_mul_of_nonneg_left hd.2.2 hC0)
  have hB : μ.eval (fun G E_X => ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k = st.level + 1 ∧
      (prog.lines k).op ≠ .not ∧
      let ch := gateChildren prog st.wireApprox k
      (andRawPosList ch ≠ [] ∧
        ev (cond useNodes (posBranch P.s (andRawPosList ch)).nodes
          (posBranch P.s (andRawPosList ch)).trunc) G E_X) ∨
      ev (cond useNodes
        (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).nodes
        (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).trunc) G E_X) ≤
      (g : ℝ) * (C * cond useNodes
        ((1 + (2 : ℝ) ^ (P.s * r) * P.γ) ^ P.s + D0W * ((1 + M) * (1 + W) ^ P.s))
        (((2 : ℝ) ^ (P.s * r) * P.γ) ^ P.s + D0W * W ^ P.s)) := by
    refine μ.exists_fin_guarded2_le hgateW0 fun k hke hne => ?_
    set ch := gateChildren prog st.wireApprox k
    have hch_wf := gateChildren_wellFormed prog hval hgood hke hne
    have hpb := posBranch_andRawPosList_props_weights hp0 hγ0 hch_wf
    have hcd_p := approxAndRawOut_nodes_props hP hr_pos hch_wf
    have hcd_w := approxAndRawOut_weights_le (s := P.s) hp0 hP.hp1 hγ0 hP.hγ1 hτ0 hP.hτ1 hr_pos
      (P.thresh_antitone hP.hL1) (fun t _ => P.thresh_one_le hP.hL1 t)
      (P.thresh_nonneg hP.hL1) hch_wf
    refine (μ.or_guard_left_le (andRawPosList ch ≠ []) _ _).trans ?_
    cases useNodes
    · have h1 := (hC fun F hF =>
        let hp := hpb.1 F (posBranch_trunc_subset_nodes P.s _ hF)
        ⟨hp.1.trans hrle2, hp.2⟩).trans (mul_le_mul_of_nonneg_left hpb.2.1 hC0)
      have h2 := (hC fun x hx => hcd_p.1 x (hcd_p.2 x hx)).trans
        (mul_le_mul_of_nonneg_left hcd_w.1 hC0)
      dsimp only [cond] at *; linarith
    · have h1 := (hC fun F hF => ⟨(hpb.1 F hF).1.trans hrle2, (hpb.1 F hF).2⟩).trans
        (mul_le_mul_of_nonneg_left hpb.2.2 hC0)
      have h2 := (hC hcd_p.1).trans (mul_le_mul_of_nonneg_left hcd_w.2 hC0)
      dsimp only [cond] at *; linarith
  refine (μ.or_le _ _).trans ((add_le_add hA hB).trans_eq ?_)
  cases useNodes <;> dsimp only [rawW, cond] <;> ring

/-- Unified one-layer bound for `RawBadEval` combining `oneStep_rawDNF_le` with a per-gate batch
failure bound under any subadditive event measure `μ`. -/
private theorem oneStep_rawBadEval_le {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} (hP : ParamsStepOK n P)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hgood : st.allGood = true)
    (μ : EventMeasure n) {C B_batch : ℝ} (hC0 : 0 ≤ C) (hB0 : 0 ≤ B_batch)
    (hC : ∀ {D : PosDNF n},
      (∀ F ∈ D, F.card ≤ rRaw P.s (widthAt P.s st.level) ∧ F ⊆ cliqueEdges U) →
      μ.eval (dnfEvalEv D) ≤ C * weightSum P.p D)
    (hbatch : ∀ k : Fin g, prog.depthsWith Unbounded.andOrCost k = st.level + 1 →
      (prog.lines k).op ≠ .not →
      μ.eval (fun G E_X =>
        ∃ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
          (gateChildren prog st.wireApprox k)).nodes,
          ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ ((P.s + 1) * widthAt P.s st.level) P.thresh
            (andRawItems P.s (gateChildren prog st.wireApprox k)) x).batches,
            ¬b.GoodOn G E_X) ≤ B_batch) :
    let r := widthAt P.s st.level
    let rPos := (P.s + 1) * r
    let M := cleanSpreadBound rPos (P.thresh 0 + 1)
    let D0W := 1 + P.γ * ((2 : ℝ) ^ (2 * P.s * r + 1)) ^ P.s
    let W := (1 + M) * (2 : ℝ) ^ (P.s * r + P.s * (rPos + r) + rPos) * P.γ * P.τ⁻¹ ^ rPos
    let trW := P.γ * ((2 : ℝ) ^ ((P.s + 1) * r) * P.γ) ^ P.s +
      ((2 : ℝ) ^ (P.s * r) * P.γ) ^ P.s + D0W * W ^ P.s
    μ.eval (RawBadEval prog P U st) ≤ (g : ℝ) * (C * trW) + (g : ℝ) * B_batch := by
  intro r rPos M D0W W trW
  let DNFPart : Finset (Edge n) → Finset (Edge n) → Prop := fun G E_X =>
    (∃ j : Fin g, prog.depthsWith Unbounded.andOrCost j ≤ st.level ∧
      (st.wireApprox (.gate j)).body.hasNeg = true ∧
      dnfEvalEv (diffExpand P.s (st.wireApprox (.gate j)).body.dom
        (st.wireApprox (.gate j)).body ∅).trunc G E_X) ∨
    (∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k = st.level + 1 ∧ (prog.lines k).op ≠ .not ∧
      let ch := gateChildren prog st.wireApprox k
      (andRawPosList ch ≠ [] ∧ dnfEvalEv (posBranch P.s (andRawPosList ch)).trunc G E_X) ∨
      dnfEvalEv (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).trunc G E_X)
  let BatPart : Finset (Edge n) → Finset (Edge n) → Prop := fun G E_X =>
    ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k = st.level + 1 ∧ (prog.lines k).op ≠ .not ∧
      let ch := gateChildren prog st.wireApprox k
      ∃ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).nodes,
        ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ rPos P.thresh (andRawItems P.s ch) x).batches,
          ¬b.GoodOn G E_X
  have hsplit : μ.eval (RawBadEval prog P U st) ≤ μ.eval DNFPart + μ.eval BatPart :=
    (μ.mono (Q := fun G E_X => DNFPart G E_X ∨ BatPart G E_X) fun _ _ h => by
      rcases h with h1 | ⟨k, hke, hne, h2 | h3 | h4⟩
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr ⟨k, hke, hne, Or.inl h2⟩)
      · exact Or.inl (Or.inr ⟨k, hke, hne, Or.inr h3⟩)
      · exact Or.inr ⟨k, hke, hne, h4⟩).trans (μ.or_le DNFPart BatPart)
  have hdnf : μ.eval DNFPart ≤ (g : ℝ) * (C * trW) :=
    oneStep_rawDNF_le prog hP hval hgood μ dnfEvalEv hC0 hC false
  have hbat : μ.eval BatPart ≤ (g : ℝ) * B_batch :=
    μ.exists_fin_guarded2_le hB0 hbatch
  exact hsplit.trans (add_le_add hdnf hbat)

/-- Unified one-layer bound for `RestrBadEval` (`useNodes = false`) and `RestrBadSmall`
(`useNodes = true`) under any subadditive event measure `μ` with linear weight factor `C`. -/
private theorem oneStep_restrBad_le {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} (hP : ParamsStepOK n P)
    {U U' : Finset (Fin n)} {G_ext G_step : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true)
    (hstep : StepGood prog P U U' G_step st)
    (μ : EventMeasure n) (ev : PosDNF n → Finset (Edge n) → Finset (Edge n) → Prop)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ {D : PosDNF n},
      (∀ F ∈ D, F.card ≤ widthAt P.s (st.level + 1) ∧ F ⊆ cliqueEdges U') →
      μ.eval (ev D) ≤ C * weightSum P.p D)
    (useNodes : Bool) :
    let rOut := rRaw P.s (widthAt P.s st.level)
    let rNext := widthAt P.s (st.level + 1)
    let γ₁ := P.γShrunk * ((2 : ℝ) ^ (2 * P.s * rOut + 1)) ^ P.s
    let restrW := cond useNodes
      (P.γShrunk * (1 + (2 : ℝ) ^ (P.s * rOut) * P.γShrunk) ^ P.s +
        (1 + (2 : ℝ) ^ (P.s * rOut) * P.γShrunk) ^ P.s +
        γ₁ * (1 + (2 : ℝ) ^ rNext * γ₁) ^ P.s)
      (P.γShrunk * ((2 : ℝ) ^ (P.s * rOut) * P.γShrunk) ^ P.s +
        ((2 : ℝ) ^ (P.s * rOut) * P.γShrunk) ^ P.s +
        γ₁ * ((2 : ℝ) ^ rNext * γ₁) ^ P.s)
    μ.eval (fun G_in E_X => ∃ k : Fin g,
      prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧ (prog.lines k).op ≠ .not ∧
      let F := (rawGateAt prog P U st k).body
      ev (cond useNodes (restrictFiberNodes U' G_step P.s F)
        (restrictFiberTrunc U' G_step P.s F)) G_in E_X ∨
      (restrictZeroA U' G_step F ≠ ∅ ∧
        ev (cond useNodes (posBranch P.s (restrictZeroList U' G_step F)).nodes
          (posBranch P.s (restrictZeroList U' G_step F)).trunc) G_in E_X) ∨
      (restrictZeroA U' G_step F ≠ ∅ ∧
        ev (cond useNodes
          (diffExpand P.s (restrictDZero U' G_step P.s F)
            (restrictPosPair U' G_step P.s F) ∅).nodes
          (diffExpand P.s (restrictDZero U' G_step P.s F)
            (restrictPosPair U' G_step P.s F) ∅).trunc) G_in E_X)) ≤
      (g : ℝ) * (C * restrW) := by
  intro rOut rNext γ₁ restrW
  have hp0 := hP.hp0; have hγsh0 := hP.hγsh0
  have hW0 : 0 ≤ C * restrW := by cases useNodes <;> dsimp only [restrW, cond, γ₁] <;> positivity
  refine μ.exists_fin_guarded2_le hW0 fun k hkd hne => ?_
  set F := (rawGateAt prog P U st k).body
  have hraw := rawGateAt_wellFormed prog hP hval hlt hgood k hkd hne
  have hw := restrictRawPairDNF_weights_le hp0 hγsh0.le hP.hs
    (hP.hγ_sh_sm st.level hlt) hraw (hstep.2.2 k hkd hne)
  have hgp := restrGate_nodes_props (U' := U') (G_step := G_step) prog hP hval hlt hgood k hkd hne
  refine (μ.or3_guard_mid_le (restrictZeroA U' G_step F ≠ ∅) _ _ _).trans ?_
  have h3_le : μ.eval (fun G_in E_X => restrictZeroA U' G_step F ≠ ∅ ∧
      ev (cond useNodes
        (diffExpand P.s (restrictDZero U' G_step P.s F) (restrictPosPair U' G_step P.s F) ∅).nodes
        (diffExpand P.s (restrictDZero U' G_step P.s F)
          (restrictPosPair U' G_step P.s F) ∅).trunc) G_in E_X) ≤
      C * cond useNodes (γ₁ * (1 + (2 : ℝ) ^ rNext * γ₁) ^ P.s)
        (γ₁ * ((2 : ℝ) ^ rNext * γ₁) ^ P.s) := by
    by_cases hz : restrictZeroA U' G_step F ≠ ∅
    · refine (μ.mono fun _ _ h => h.2).trans ?_
      cases useNodes
      · exact (hC fun y hy => hgp.2.2 y (diffExpand_trunc_subset_nodes P.s _ _ ∅ hy)).trans
          (mul_le_mul_of_nonneg_left (hw.2 hz).1 hC0)
      · exact (hC hgp.2.2).trans (mul_le_mul_of_nonneg_left (hw.2 hz).2 hC0)
    · rw [μ.eq_zero fun _ _ h => hz h.1]
      cases useNodes <;> dsimp only [cond, γ₁] <;> positivity
  cases useNodes
  · have h1 := (hC fun y hy => hgp.1 y (by
      obtain ⟨A', hA', hyA⟩ := mem_biUnion.mp hy
      obtain ⟨B, hB0, rfl⟩ := mem_image.mp hyA
      exact mem_biUnion.mpr ⟨A', hA', mem_image.mpr
        ⟨B, posBranch_trunc_subset_nodes P.s _ hB0, rfl⟩⟩)).trans
      (mul_le_mul_of_nonneg_left hw.1.1 hC0)
    have h2 := (hC fun y hy => hgp.2.1 y (posBranch_trunc_subset_nodes P.s _ hy)).trans
      (mul_le_mul_of_nonneg_left hw.1.2.2.1 hC0)
    dsimp only [restrW, cond] at *; linarith
  · have h1 := (hC hgp.1).trans (mul_le_mul_of_nonneg_left hw.1.2.1 hC0)
    have h2 := (hC hgp.2.1).trans (mul_le_mul_of_nonneg_left hw.1.2.2.2 hC0)
    dsimp only [restrW, cond] at *; linarith

/-- Helper: `bernProb` bound for `RawBadEval` in the unplanted case (`E_X = ∅`). -/
private theorem oneStep_rawBadEval_unplanted_le {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} {δ_layer : ℝ} (hB : ParamsLayerBudget n g P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true) :
    bernProb (cliqueEdges U) P.p (fun G => RawBadEval prog P U st G ∅) ≤ δ_layer / 12 := by
  have hn1 : 1 ≤ n := by have := hB.hk; have := hB.hn; omega
  have hL0 : 0 ≤ P.L := le_trans zero_le_one hB.hL1
  let r := widthAt P.s st.level
  let rPos := (P.s + 1) * r
  let bTerm := (((n ^ 2 + 1 : ℝ) ^ rRaw P.s r) * ((n ^ 2 + 1 : ℝ) ^ rPos)) *
    (2 * Real.exp (-P.L / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos))) +
      ((2 : ℝ) ^ (2 * (P.m * (rPos + r) + P.k.choose 2) + 4) * P.τ) ^ P.m +
      ((n ^ 2 + 1 : ℝ) ^ r) *
        Real.exp (-(P.τ * P.L) / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos))))
  have hbound := oneStep_rawBadEval_le prog hB.toParamsStepOK hval hgood
    (unpMeas U hB.hp0 hB.hp1) (B_batch := bTerm) zero_le_one (by have := hB.hτ0; positivity)
    (fun hD => unpMeas_eval_le hB.hp0 hB.hp1 hD)
    (fun k hke hne => by
      dsimp only [unpMeas]
      exact oneGate_batches_bad_prob_le prog hB hval hlt hgood k hke hne
        (by simp : (∅ : Finset (Edge n)).card ≤ P.k.choose 2))
  have hpf := one_le_plantFactor (n := n) (k := P.k) (R := rRaw P.s r)
    (β := ((P.d + 1 : ℕ) : ℝ) * P.βStep) hn1 (by have := hB.hk; omega)
    (mul_nonneg (Nat.cast_nonneg _) hB.hβ0)
  have hM0 : 0 ≤ cleanSpreadBound rPos (P.thresh 0 + 1) :=
    cleanSpreadBound_nonneg _ (by linarith [P.thresh_nonneg hB.hL1 0])
  let trW := P.γ * ((2 : ℝ) ^ ((P.s + 1) * r) * P.γ) ^ P.s +
    ((2 : ℝ) ^ (P.s * r) * P.γ) ^ P.s +
    (1 + P.γ * ((2 : ℝ) ^ (2 * P.s * r + 1)) ^ P.s) *
      ((1 + cleanSpreadBound rPos (P.thresh 0 + 1)) *
        (2 : ℝ) ^ (P.s * r + P.s * (rPos + r) + rPos) * P.γ * P.τ⁻¹ ^ rPos) ^ P.s
  have htrW0 : 0 ≤ trW := by have := hB.hγ0; have := hB.hτ0; dsimp only [trW]; positivity
  have htr_le := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left htrW0 hpf) (Nat.cast_nonneg g)
  have hbud := hB.hraw_eval_err st.level hlt
  dsimp only [unpMeas, bTerm, trW, r, rPos] at hbound htr_le
  simp only [one_mul, mul_assoc] at hbound htr_le hbud
  linarith

/-- Unplanted bound for `RestrBadEval` at one layer `ℓ < P.d` when `StepGood` holds. -/
private theorem oneStep_restrBadEval_unplanted_le {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} {δ_layer : ℝ} (hB : ParamsLayerBudget n g P δ_layer)
    {U U' : Finset (Fin n)} {G_ext G_step : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true)
    (hstep : StepGood prog P U U' G_step st) :
    bernProb (cliqueEdges U') P.p (fun G_in => RestrBadEval prog P U U' G_step st G_in ∅) ≤
      δ_layer / 12 := by
  have hn1 : 1 ≤ n := by have := hB.hk; have := hB.hn; omega
  have hbound := oneStep_restrBad_le prog hB.toParamsStepOK hval hlt hgood hstep
    (unpMeas U' hB.hp0 hB.hp1) dnfEvalEv zero_le_one
    (fun hD => unpMeas_eval_le hB.hp0 hB.hp1 hD) false
  have hpf := one_le_plantFactor (n := n) (k := P.k) (R := widthAt P.s (st.level + 1))
    (β := ((P.d + 1 : ℕ) : ℝ) * P.βStep) hn1 (by have := hB.hk; omega)
    (mul_nonneg (Nat.cast_nonneg _) hB.hβ0)
  let rOut := rRaw P.s (widthAt P.s st.level)
  let γ₁ := P.γShrunk * ((2 : ℝ) ^ (2 * P.s * rOut + 1)) ^ P.s
  let trW := P.γShrunk * ((2 : ℝ) ^ (P.s * rOut) * P.γShrunk) ^ P.s +
    ((2 : ℝ) ^ (P.s * rOut) * P.γShrunk) ^ P.s +
    γ₁ * ((2 : ℝ) ^ widthAt P.s (st.level + 1) * γ₁) ^ P.s
  have htrW0 : 0 ≤ trW := by have := hB.hγsh0; dsimp only [trW, γ₁]; positivity
  have htr_le := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left htrW0 hpf) (Nat.cast_nonneg g)
  have hbud := hB.hrestr_eval_err st.level hlt
  dsimp only [unpMeas, dnfEvalEv, cond] at hbound
  dsimp only [trW, γ₁, rOut] at htr_le
  change bernProb (cliqueEdges U') P.p (fun G_in => RestrBadEval prog P U U' G_step st G_in ∅) ≤ _
    at hbound
  simp only [one_mul, mul_assoc] at hbound htr_le hbud
  linarith

/-- Combined planted bound for `RawBadEval ∨ RawBadSmall` on `U` at one layer `ℓ < P.d`. -/
private theorem oneStep_rawBad_planted_le {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} {δ_layer : ℝ} (hB : ParamsLayerBudget n g P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true) :
    bernExpect (cliqueEdges U) P.p (fun G => cUProb U P.k (fun X =>
      RawBadEval prog P U st G (cliqueEdges X) ∨
        RawBadSmall prog P U st G (cliqueEdges X))) ≤ δ_layer / 6 := by
  have hL0 : 0 ≤ P.L := le_trans zero_le_one hB.hL1
  have hE := oneStep_rawBadEval_le prog hB.toParamsStepOK hval hgood
    (plMeas U P.k hB.hp0 hB.hp1) (by positivity) (by have := hB.hτ0; positivity)
    (fun hD => plMeas_dnf_le hB hlt.le (hval.2.2.2 hgood).2.1 (hval.2.2.2 hgood).1 false hD)
    (fun k hke hne => oneGate_batches_bad_planted_le prog hB hval hlt hgood k hke hne)
  have hS := oneStep_rawDNF_le prog hB.toParamsStepOK hval hgood
    (plMeas U P.k hB.hp0 hB.hp1) (dnfHighPotEv P.k) (by positivity)
    (fun hD => plMeas_dnf_le hB hlt.le (hval.2.2.2 hgood).2.1 (hval.2.2.2 hgood).1 true hD) true
  have hbudE := hB.hraw_eval_err st.level hlt
  have hbudS := hB.hraw_small_err st.level hlt
  have hsplit := (plMeas U P.k hB.hp0 hB.hp1).or_le
    (RawBadEval prog P U st) (RawBadSmall prog P U st)
  dsimp only [plMeas, cond, dnfHighPotEv] at hE hS hsplit
  change _ ≤ _ at hE
  have hS' : bernExpect (cliqueEdges U) P.p (fun G => cUProb U P.k (fun X =>
      RawBadSmall prog P U st G (cliqueEdges X))) ≤ _ := hS
  simp only [mul_assoc] at hE hS' hbudE hbudS
  linarith

/-- Combined planted bound for `RestrBadEval ∨ RestrBadSmall` on `(U', G_step)`. -/
private theorem oneStep_restrBad_planted_le {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} {δ_layer : ℝ} (hB : ParamsLayerBudget n g P δ_layer)
    {U U' : Finset (Fin n)} {G_ext G_step : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true)
    (hstep : StepGood prog P U U' G_step st) :
    bernExpect (cliqueEdges U') P.p (fun G_in => cUProb U' P.k (fun X =>
      RestrBadEval prog P U U' G_step st G_in (cliqueEdges X) ∨
        RestrBadSmall prog P U U' G_step st G_in (cliqueEdges X))) ≤ δ_layer / 6 := by
  have hE := oneStep_restrBad_le prog hB.toParamsStepOK hval hlt hgood hstep
    (plMeas U' P.k hB.hp0 hB.hp1) dnfEvalEv (by positivity)
    (fun hD => plMeas_dnf_le hB hlt hstep.2.1 hstep.1 false hD) false
  have hS := oneStep_restrBad_le prog hB.toParamsStepOK hval hlt hgood hstep
    (plMeas U' P.k hB.hp0 hB.hp1) (dnfHighPotEv P.k) (by positivity)
    (fun hD => plMeas_dnf_le hB hlt hstep.2.1 hstep.1 true hD) true
  have hbudE := hB.hrestr_eval_err st.level hlt
  have hbudS := hB.hrestr_small_err st.level hlt
  have hsplit := (plMeas U' P.k hB.hp0 hB.hp1).or_le
    (RestrBadEval prog P U U' G_step st) (RestrBadSmall prog P U U' G_step st)
  dsimp only [plMeas, cond, dnfEvalEv, dnfHighPotEv] at hE hS hsplit
  have hE' : bernExpect (cliqueEdges U') P.p (fun G_in => cUProb U' P.k (fun X =>
      RestrBadEval prog P U U' G_step st G_in (cliqueEdges X))) ≤ _ := hE
  have hS' : bernExpect (cliqueEdges U') P.p (fun G_in => cUProb U' P.k (fun X =>
      RestrBadSmall prog P U U' G_step st G_in (cliqueEdges X))) ≤ _ := hS
  simp only [mul_assoc] at hE' hS' hbudE hbudS
  linarith

open scoped Classical in
/-- Trivial upper bound on a `0`/`1` indicator sum over `U'.powersetCard k`. -/
private theorem bernExpect_sum_ind_powersetCard_le_choose (U' : Finset (Fin n)) (k : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Q : Finset (Edge n) → Finset (Fin n) → Prop) :
    bernExpect (cliqueEdges U') p (fun G_in =>
      ∑ X ∈ U'.powersetCard k, if Q G_in X then (1 : ℝ) else 0) ≤ (U'.card.choose k : ℝ) := by
  calc _ ≤ bernExpect (cliqueEdges U') p (fun _ => (U'.card.choose k : ℝ)) :=
        bernExpect_le_bernExpect hp0 hp1 fun G_in _ =>
          (sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num).trans_eq
            (by rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_one])
    _ = (U'.card.choose k : ℝ) := bernExpect_const _ _ _

/-- Combined unplanted error predicate on `(G_ext, G_in, st)`. -/
@[expose] def BadUnplanted {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    (G_ext G_in : Finset (Edge n)) (st : ApproxState n g) : Prop :=
  st.allGood = false ∨ ¬AllAgree prog G_ext G_in ∅ st

/-- Combined planted error predicate on `(G_ext, G_in, X, st)`. -/
@[expose] def BadPlanted {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g) (k : ℕ)
    (G_ext G_in : Finset (Edge n)) (X : Finset (Fin n)) (st : ApproxState n g) : Prop :=
  st.allGood = false ∨ ¬AllAgree prog G_ext G_in (cliqueEdges X) st ∨
    ¬AllSmall prog k G_in (cliqueEdges X) st

open scoped Classical in
/-- Single-layer unplanted error bound for `multiStep_unplanted_le`. -/
private theorem oneStep_unplanted_le {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} {δ_layer : ℝ} (hB : ParamsLayerBudget n g P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) :
    bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p
      (fun G_step => bernProb (cliqueEdges U') P.p
        (fun G_in => BadUnplanted prog (G_ext ∪ G_step) G_in
          (stepApproxState prog P U U' G_ext G_step st)))) ≤
      bernProb (cliqueEdges U) P.p (fun G_in => BadUnplanted prog G_ext G_in st) +
        δ_layer / 3 := by
  by_cases hgood : st.allGood = true
  · have hcov : ∀ U' ⊆ U, ∀ G_step ⊆ cliqueEdges U \ cliqueEdges U',
        bernProb (cliqueEdges U') P.p (fun G_in =>
          BadUnplanted prog (G_ext ∪ G_step) G_in (stepApproxState prog P U U' G_ext G_step st)) ≤
        (if ¬StepGood prog P U U' G_step st then (1 : ℝ) else 0) +
        bernProb (cliqueEdges U') P.p (fun G_in => BadUnplanted prog G_ext (G_step ∪ G_in) st) +
        bernProb (cliqueEdges U') P.p (fun G_in => RawBadEval prog P U st (G_step ∪ G_in) ∅) +
        (if StepGood prog P U U' G_step st then
          bernProb (cliqueEdges U') P.p (fun G_in =>
            RestrBadEval prog P U U' G_step st G_in ∅) else 0) := by
      intro U' hU' G_step hGstep
      by_cases hsg : StepGood prog P U U' G_step st
      · simp only [hsg, not_true_eq_false, ↓reduceIte, zero_add]
        have hinc : ∀ G_in ⊆ cliqueEdges U',
            BadUnplanted prog (G_ext ∪ G_step) G_in (stepApproxState prog P U U' G_ext G_step st) →
            BadUnplanted prog G_ext (G_step ∪ G_in) st ∨
              (RawBadEval prog P U st (G_step ∪ G_in) ∅ ∨
                RestrBadEval prog P U U' G_step st G_in ∅) := by
          intro G_in hGin hbad
          rcases hbad with hf | hna
          · simp [stepApproxState, hgood, hsg] at hf
          · by_cases ha : AllAgree prog G_ext (G_step ∪ G_in) ∅ st
            · by_cases hr : RawBadEval prog P U st (G_step ∪ G_in) ∅
              · exact Or.inr (Or.inl hr)
              · by_cases hre : RestrBadEval prog P U U' G_step st G_in ∅
                · exact Or.inr (Or.inr hre)
                · exact absurd (step_allAgree_of_not_bad prog hB.toParamsStepOK hU' hGstep hGin
                    (empty_subset _) hval hgood ha hr hre) hna
            · exact Or.inl (Or.inr ha)
        have h1' := bernProb_mono hB.hp0 hB.hp1 hinc
        have h2' := bernProb_or3_le (cliqueEdges U') hB.hp0 hB.hp1
          (fun G_in => BadUnplanted prog G_ext (G_step ∪ G_in) st)
          (fun G_in => RawBadEval prog P U st (G_step ∪ G_in) ∅)
          (fun G_in => RestrBadEval prog P U U' G_step st G_in ∅)
        linarith
      · simp only [hsg, not_false_eq_true, ↓reduceIte, add_zero]
        have hle1 := bernProb_le_one (cliqueEdges U') hB.hp0 hB.hp1
          (fun G_in => BadUnplanted prog (G_ext ∪ G_step) G_in
            (stepApproxState prog P U U' G_ext G_step st))
        have hnn1 := bernProb_nonneg (cliqueEdges U') hB.hp0 hB.hp1
          (fun G_in => BadUnplanted prog G_ext (G_step ∪ G_in) st)
        have hnn2 := bernProb_nonneg (cliqueEdges U') hB.hp0 hB.hp1
          (fun G_in => RawBadEval prog P U st (G_step ∪ G_in) ∅)
        linarith
    have hm1 := bernExpect_le_bernExpect hB.hq0 hB.hq1 (s := U) fun U' hU' =>
      bernExpect_le_bernExpect hB.hp0 hB.hp1 (s := cliqueEdges U \ cliqueEdges U')
        fun G_step hGstep => hcov U' hU' G_step hGstep
    simp_rw [bernExpect_add] at hm1
    have hcollapse : ∀ Q : Finset (Edge n) → Prop,
        bernExpect U P.q (fun U' =>
          bernExpect (cliqueEdges U \ cliqueEdges U') P.p (fun G_step =>
            bernProb (cliqueEdges U') P.p (fun G_in => Q (G_step ∪ G_in)))) =
        bernProb (cliqueEdges U) P.p Q := fun Q => by
      have := layerExpect_unplanted (stepApproxState prog P) 1 P.p P.q U ∅ st
        (fun G => if Q G then (1 : ℝ) else 0)
      simp only [layerExpect, empty_union] at this
      rw [← bernExpect_ite_eq_bernProb]
      exact (bernExpect_congr fun U' _ => bernExpect_congr fun G_step _ =>
        (bernExpect_ite_eq_bernProb _ _ _).symm).trans this
    have hrestr_b : bernExpect U P.q (fun U' =>
        bernExpect (cliqueEdges U \ cliqueEdges U') P.p (fun G_step =>
          if StepGood prog P U U' G_step st then
            bernProb (cliqueEdges U') P.p (fun G_in =>
              RestrBadEval prog P U U' G_step st G_in ∅) else 0)) ≤ δ_layer / 12 :=
      (bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' _ =>
        (bernExpect_le_bernExpect hB.hp0 hB.hp1 fun G_step _ => by
          split_ifs with hsg
          · exact oneStep_restrBadEval_unplanted_le prog hB hval hlt hgood hsg
          · linarith [hB.hδ_pos]).trans_eq (bernExpect_const _ _ _)).trans_eq
        (bernExpect_const _ _ _)
    have hsg_b := oneStep_not_stepGood_prob_le prog hB hval hlt hgood
    have hraw_b := oneStep_rawBadEval_unplanted_le prog hB hval hlt hgood
    rw [hcollapse (fun G => BadUnplanted prog G_ext G st),
      hcollapse (fun G => RawBadEval prog P U st G ∅)] at hm1
    simp_rw [bernExpect_ite_eq_bernProb] at hm1
    linarith
  · have hst1 : bernProb (cliqueEdges U) P.p (fun G_in => BadUnplanted prog G_ext G_in st) = 1 := by
      dsimp only [bernProb]
      rw [bernExpect_congr (g := fun _ => 1) fun _ _ => by
        simp [BadUnplanted, Bool.eq_false_iff.mpr hgood], bernExpect_const]
    rw [hst1]
    have hle1 : bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p
        (fun G_step => bernProb (cliqueEdges U') P.p (fun G_in =>
          BadUnplanted prog (G_ext ∪ G_step) G_in
            (stepApproxState prog P U U' G_ext G_step st)))) ≤ 1 :=
      (bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' _ =>
        (bernExpect_le_bernExpect hB.hp0 hB.hp1 fun G_step _ =>
          bernProb_le_one _ hB.hp0 hB.hp1 _).trans_eq (bernExpect_const _ _ _)).trans_eq
        (bernExpect_const _ _ _)
    linarith [hB.hδ_pos]

open scoped Classical in
/-- Multi-layer unplanted error accumulation over `m` steps starting from `(U, G_ext, st)`. -/
theorem multiStep_unplanted_le {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} {δ_layer : ℝ} (hB : ParamsLayerBudget n g P δ_layer)
    (m : ℕ) {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hm : st.level + m ≤ P.d) :
    layerExpect (stepApproxState prog P) m P.p P.q U G_ext st
        (fun U_f G_f st_f => bernProb (cliqueEdges U_f) P.p
          (fun G_in => BadUnplanted prog G_f G_in st_f)) ≤
      bernProb (cliqueEdges U) P.p (fun G_in => BadUnplanted prog G_ext G_in st) +
        (m : ℝ) * (δ_layer / 3) := by
  let badUnp : Finset (Fin n) → Finset (Edge n) → ApproxState n g → ℝ := fun U' G' st' =>
    bernProb (cliqueEdges U') P.p (fun G_in => BadUnplanted prog G' G_in st')
  change layerExpect (stepApproxState prog P) m P.p P.q U G_ext st badUnp ≤
    badUnp U G_ext st + (m : ℝ) * (δ_layer / 3)
  induction m generalizing U G_ext st with
  | zero => simp [layerExpect]
  | succ m ih =>
    have hlt : st.level < P.d := by omega
    simp only [layerExpect]
    have h1 : bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p
        (fun G_step => layerExpect (stepApproxState prog P) m P.p P.q U' (G_ext ∪ G_step)
          (stepApproxState prog P U U' G_ext G_step st) badUnp)) ≤
        bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p
          (fun G_step => badUnp U' (G_ext ∪ G_step)
            (stepApproxState prog P U U' G_ext G_step st))) +
        (m : ℝ) * (δ_layer / 3) := by
      have hconst : (m : ℝ) * (δ_layer / 3) =
          bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p
            (fun _ => (m : ℝ) * (δ_layer / 3))) := by simp only [bernExpect_const]
      rw [hconst, ← bernExpect_add]
      refine bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' hU' => ?_
      rw [← bernExpect_add]
      exact bernExpect_le_bernExpect hB.hp0 hB.hp1 fun G_step hGstep =>
        ih (stepApproxState_valid prog hB.toParamsStepOK hU' hGstep hval hlt)
          (by dsimp only [stepApproxState]; omega)
    have hstep_le := oneStep_unplanted_le prog hB hval hlt
    cast_linarith

open scoped Classical in
/-- Pointwise one-step coverage bound for `BadPlanted` at fixed `(U', G_step)`. -/
private theorem oneStep_planted_cov {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} {δ_layer : ℝ} (hB : ParamsLayerBudget n g P δ_layer)
    {U U' : Finset (Fin n)} {G_ext G_step : Finset (Edge n)} {st : ApproxState n g}
    (hU' : U' ⊆ U) (hGstep : G_step ⊆ cliqueEdges U \ cliqueEdges U')
    (hval : StateValid prog P U G_ext st) (hgood : st.allGood = true) :
    bernExpect (cliqueEdges U') P.p (fun G_in => ∑ X ∈ U'.powersetCard P.k,
        if BadPlanted prog P.k (G_ext ∪ G_step) G_in X
          (stepApproxState prog P U U' G_ext G_step st) then (1 : ℝ) else 0) ≤
      (U'.card.choose P.k : ℝ) * (if ¬StepGood prog P U U' G_step st then (1 : ℝ) else 0) +
      bernExpect (cliqueEdges U') P.p (fun G_in => ∑ X ∈ U'.powersetCard P.k,
        if BadPlanted prog P.k G_ext (G_step ∪ G_in) X st then (1 : ℝ) else 0) +
      bernExpect (cliqueEdges U') P.p (fun G_in => ∑ X ∈ U'.powersetCard P.k,
        if RawBadEval prog P U st (G_step ∪ G_in) (cliqueEdges X) ∨
          RawBadSmall prog P U st (G_step ∪ G_in) (cliqueEdges X) then (1 : ℝ) else 0) +
      (if StepGood prog P U U' G_step st then
        (U'.card.choose P.k : ℝ) * bernExpect (cliqueEdges U') P.p (fun G_in =>
          cUProb U' P.k fun X =>
            RestrBadEval prog P U U' G_step st G_in (cliqueEdges X) ∨
              RestrBadSmall prog P U U' G_step st G_in (cliqueEdges X)) else 0) := by
  by_cases hsg : StepGood prog P U U' G_step st
  · simp only [hsg, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
    rw [← bernExpect_mul_const,
      bernExpect_congr fun G_in _ => cUProb_mul_choose_eq U' P.k _,
      ← bernExpect_add, ← bernExpect_add]
    refine bernExpect_le_bernExpect hB.hp0 hB.hp1 fun G_in hGin => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun X hX => ?_
    have hEX : cliqueEdges X ⊆ cliqueEdges U' := cliqueEdges_mono (mem_powersetCard.mp hX).1
    by_cases h1 : BadPlanted prog P.k (G_ext ∪ G_step) G_in X
        (stepApproxState prog P U U' G_ext G_step st) <;>
    by_cases h2 : BadPlanted prog P.k G_ext (G_step ∪ G_in) X st <;>
    by_cases h3 : RawBadEval prog P U st (G_step ∪ G_in) (cliqueEdges X) ∨
        RawBadSmall prog P U st (G_step ∪ G_in) (cliqueEdges X) <;>
    by_cases h4 : RestrBadEval prog P U U' G_step st G_in (cliqueEdges X) ∨
        RestrBadSmall prog P U U' G_step st G_in (cliqueEdges X) <;>
    simp only [h1, h2, h3, h4, ↓reduceIte] <;> norm_num
    exfalso
    push Not at h3 h4
    rcases h1 with hf | hna | hns
    · simp [stepApproxState, hgood, hsg] at hf
    · exact hna (step_allAgree_of_not_bad prog hB.toParamsStepOK hU' hGstep hGin
        hEX hval hgood (by by_contra h; exact h2 (Or.inr (Or.inl h))) h3.1 h4.1)
    · exact hns (step_allSmall_of_not_bad prog hB.toParamsStepOK hEX hval hgood
        (by by_contra h; exact h2 (Or.inr (Or.inr h))) h3.1 h3.2 h4.2)
  · simp only [hsg, not_false_eq_true, ↓reduceIte, mul_one, add_zero]
    have hle_ch := bernExpect_sum_ind_powersetCard_le_choose U' P.k hB.hp0 hB.hp1
      (fun G_in X => BadPlanted prog P.k (G_ext ∪ G_step) G_in X
        (stepApproxState prog P U U' G_ext G_step st))
    have hnn1 : 0 ≤ bernExpect (cliqueEdges U') P.p (fun G_in =>
        ∑ X ∈ U'.powersetCard P.k,
          if BadPlanted prog P.k G_ext (G_step ∪ G_in) X st then (1 : ℝ) else 0) :=
      bernExpect_nonneg hB.hp0 hB.hp1 fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hnn2 : 0 ≤ bernExpect (cliqueEdges U') P.p (fun G_in =>
        ∑ X ∈ U'.powersetCard P.k,
          if RawBadEval prog P U st (G_step ∪ G_in) (cliqueEdges X) ∨
            RawBadSmall prog P U st (G_step ∪ G_in) (cliqueEdges X) then (1 : ℝ) else 0) :=
      bernExpect_nonneg hB.hp0 hB.hp1 fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
    linarith

open scoped Classical in
/-- Single-layer planted error bound for `multiStep_planted_le`. -/
private theorem oneStep_planted_le {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} {δ_layer : ℝ} (hB : ParamsLayerBudget n g P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) :
    bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p
      (fun G_step => bernExpect (cliqueEdges U') P.p (fun G_in =>
        ∑ X ∈ U'.powersetCard P.k,
          if BadPlanted prog P.k (G_ext ∪ G_step) G_in X
            (stepApproxState prog P U U' G_ext G_step st) then (1 : ℝ) else 0))) ≤
      P.q ^ P.k * bernExpect (cliqueEdges U) P.p (fun G_in =>
          ∑ X ∈ U.powersetCard P.k,
            if BadPlanted prog P.k G_ext G_in X st then (1 : ℝ) else 0) +
        (5 / 12 * δ_layer) * (P.q ^ P.k * (U.card.choose P.k : ℝ)) +
        (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ)) := by
  by_cases hgood : st.allGood = true
  · have hm1 := bernExpect_le_bernExpect hB.hq0 hB.hq1 (s := U) fun U' hU' =>
      bernExpect_le_bernExpect hB.hp0 hB.hp1 (s := cliqueEdges U \ cliqueEdges U')
        fun G_step hGstep => oneStep_planted_cov prog hB hU' hGstep hval hgood
    simp_rw [bernExpect_add, bernExpect_mul_const] at hm1
    have hcol1 : bernExpect U P.q (fun U' =>
        bernExpect (cliqueEdges U \ cliqueEdges U') P.p (fun G_step =>
          bernExpect (cliqueEdges U') P.p (fun G_in =>
            ∑ X ∈ U'.powersetCard P.k,
              if BadPlanted prog P.k G_ext (G_step ∪ G_in) X st then (1 : ℝ) else 0))) =
        P.q ^ P.k * bernExpect (cliqueEdges U) P.p (fun G_in =>
          ∑ X ∈ U.powersetCard P.k,
            if BadPlanted prog P.k G_ext G_in X st then (1 : ℝ) else 0) := by
      have := layerExpect_planted (stepApproxState prog P) 1 P.k P.p P.q U ∅ st
        (fun G X => if BadPlanted prog P.k G_ext G X st then (1 : ℝ) else 0)
      simpa only [layerExpect, empty_union, pow_one] using this
    have hcol2 : bernExpect U P.q (fun U' =>
        bernExpect (cliqueEdges U \ cliqueEdges U') P.p (fun G_step =>
          bernExpect (cliqueEdges U') P.p (fun G_in =>
            ∑ X ∈ U'.powersetCard P.k,
              if RawBadEval prog P U st (G_step ∪ G_in) (cliqueEdges X) ∨
                RawBadSmall prog P U st (G_step ∪ G_in) (cliqueEdges X) then (1 : ℝ) else 0))) =
        P.q ^ P.k * ((U.card.choose P.k : ℝ) * bernExpect (cliqueEdges U) P.p (fun G =>
          cUProb U P.k fun X =>
            RawBadEval prog P U st G (cliqueEdges X) ∨
              RawBadSmall prog P U st G (cliqueEdges X))) := by
      have hpl := layerExpect_planted (stepApproxState prog P) 1 P.k P.p P.q U ∅ st
        (fun G X => if RawBadEval prog P U st G (cliqueEdges X) ∨
          RawBadSmall prog P U st G (cliqueEdges X) then (1 : ℝ) else 0)
      simp only [layerExpect, empty_union, pow_one] at hpl
      rw [hpl]
      congr 1
      rw [← bernExpect_mul_const]
      exact bernExpect_congr fun G _ =>
        (sum_congr rfl fun _ _ => by split_ifs <;> rfl).trans
          (cUProb_mul_choose_eq U P.k _).symm
    have hraw_b : P.q ^ P.k * ((U.card.choose P.k : ℝ) * bernExpect (cliqueEdges U) P.p
        (fun G => cUProb U P.k fun X =>
          RawBadEval prog P U st G (cliqueEdges X) ∨
            RawBadSmall prog P U st G (cliqueEdges X))) ≤
        (δ_layer / 6) * (P.q ^ P.k * (U.card.choose P.k : ℝ)) := by
      have hrb := oneStep_rawBad_planted_le prog hB hval hlt hgood
      rw [show (δ_layer / 6) * (P.q ^ P.k * (U.card.choose P.k : ℝ)) =
          P.q ^ P.k * ((U.card.choose P.k : ℝ) * (δ_layer / 6)) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrb (Nat.cast_nonneg _))
        (pow_nonneg hB.hq0 _)
    have hrestr_b : bernExpect U P.q (fun U' =>
        bernExpect (cliqueEdges U \ cliqueEdges U') P.p (fun G_step =>
          if StepGood prog P U U' G_step st then
            (U'.card.choose P.k : ℝ) * bernExpect (cliqueEdges U') P.p (fun G_in =>
              cUProb U' P.k fun X =>
                RestrBadEval prog P U U' G_step st G_in (cliqueEdges X) ∨
                  RestrBadSmall prog P U U' G_step st G_in (cliqueEdges X))
          else 0)) ≤ (δ_layer / 6) * (P.q ^ P.k * (U.card.choose P.k : ℝ)) :=
      (bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' _ =>
        (bernExpect_le_bernExpect hB.hp0 hB.hp1 fun G_step _ => by
          split_ifs with hsg
          · rw [mul_comm]
            exact mul_le_mul_of_nonneg_right
              (oneStep_restrBad_planted_le prog hB hval hlt hgood hsg) (Nat.cast_nonneg _)
          · exact mul_nonneg (by linarith [hB.hδ_pos]) (Nat.cast_nonneg _)).trans_eq
          (bernExpect_const _ _ _)).trans_eq
        (by rw [bernExpect_mul_const, bernExpect_choose])
    have hsg_b := oneStep_not_stepGood_plant_le prog hB hval hlt hgood
    rw [hcol1, hcol2] at hm1
    simp_rw [bernExpect_ite_eq_bernProb] at hm1
    linarith
  · have h1' : bernExpect (cliqueEdges U) P.p (fun G_in => ∑ X ∈ U.powersetCard P.k,
        if BadPlanted prog P.k G_ext G_in X st then (1 : ℝ) else 0) = (U.card.choose P.k : ℝ) :=
      (bernExpect_congr (g := fun _ => (U.card.choose P.k : ℝ)) fun _ _ => by
        simp [BadPlanted, Bool.eq_false_iff.mpr hgood]).trans (bernExpect_const _ _ _)
    rw [h1']
    have hle_ch : bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p
        (fun G_step => bernExpect (cliqueEdges U') P.p (fun G_in => ∑ X ∈ U'.powersetCard P.k,
          if BadPlanted prog P.k (G_ext ∪ G_step) G_in X
            (stepApproxState prog P U U' G_ext G_step st) then (1 : ℝ) else 0))) ≤
        P.q ^ P.k * (U.card.choose P.k : ℝ) :=
      (bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' _ =>
        (bernExpect_le_bernExpect hB.hp0 hB.hp1 fun G_step _ =>
          bernExpect_sum_ind_powersetCard_le_choose U' P.k hB.hp0 hB.hp1 _).trans_eq
          (bernExpect_const _ _ _)).trans_eq (bernExpect_choose U P.k P.q)
    have hδ0 := hB.hδ_pos
    have hq0 := hB.hq0
    have hnn1 : 0 ≤ (5 / 12 * δ_layer) * (P.q ^ P.k * (U.card.choose P.k : ℝ)) := by positivity
    have hnn2 : 0 ≤ (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ)) := by positivity
    linarith

open scoped Classical in
/-- Multi-layer planted error accumulation over `m` steps starting from `(U, G_ext, st)`. -/
theorem multiStep_planted_le {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
    {P : ApproxParams} {δ_layer : ℝ} (hB : ParamsLayerBudget n g P δ_layer)
    (m : ℕ) {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hm : st.level + m ≤ P.d) :
    layerExpect (stepApproxState prog P) m P.p P.q U G_ext st
        (fun U_f G_f st_f => bernExpect (cliqueEdges U_f) P.p (fun G_in =>
          ∑ X ∈ U_f.powersetCard P.k,
            if BadPlanted prog P.k G_f G_in X st_f then (1 : ℝ) else 0)) ≤
      (P.q ^ P.k) ^ m * bernExpect (cliqueEdges U) P.p (fun G_in =>
          ∑ X ∈ U.powersetCard P.k,
            if BadPlanted prog P.k G_ext G_in X st then (1 : ℝ) else 0) +
        (m : ℝ) * ((5 / 12 * δ_layer) * ((P.q ^ P.k) ^ m * (U.card.choose P.k : ℝ)) +
          (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ))) := by
  let badPl : Finset (Fin n) → Finset (Edge n) → ApproxState n g → ℝ := fun U' G' st' =>
    bernExpect (cliqueEdges U') P.p (fun G_in =>
      ∑ X ∈ U'.powersetCard P.k, if BadPlanted prog P.k G' G_in X st' then (1 : ℝ) else 0)
  change layerExpect (stepApproxState prog P) m P.p P.q U G_ext st badPl ≤
    (P.q ^ P.k) ^ m * badPl U G_ext st +
      (m : ℝ) * ((5 / 12 * δ_layer) * ((P.q ^ P.k) ^ m * (U.card.choose P.k : ℝ)) +
        (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ)))
  induction m generalizing U G_ext st with
  | zero => simp [layerExpect]
  | succ m ih =>
    have hlt : st.level < P.d := by omega
    have hqk_le1 : (P.q ^ P.k) ^ m ≤ 1 :=
      pow_le_one₀ (pow_nonneg hB.hq0 _) (pow_le_one₀ hB.hq0 hB.hq1)
    simp only [layerExpect]
    have h1 : bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p
        (fun G_step => layerExpect (stepApproxState prog P) m P.p P.q U' (G_ext ∪ G_step)
          (stepApproxState prog P U U' G_ext G_step st) badPl)) ≤
        (P.q ^ P.k) ^ m * bernExpect U P.q (fun U' =>
          bernExpect (cliqueEdges U \ cliqueEdges U') P.p (fun G_step =>
            badPl U' (G_ext ∪ G_step) (stepApproxState prog P U U' G_ext G_step st))) +
        (m : ℝ) * ((5 / 12 * δ_layer) * ((P.q ^ P.k) ^ (m + 1) * (U.card.choose P.k : ℝ)) +
          (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ))) := by
      refine (bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' hU' =>
        bernExpect_le_bernExpect hB.hp0 hB.hp1 fun G_step hGstep =>
          ih (stepApproxState_valid prog hB.toParamsStepOK hU' hGstep hval hlt)
            (by dsimp only [stepApproxState]; omega)).trans (le_of_eq ?_)
      simp_rw [bernExpect_add, bernExpect_mul_const, bernExpect_const]
      rw [bernExpect_add, bernExpect_mul_const, bernExpect_mul_const, bernExpect_const,
        bernExpect_choose, pow_succ']
      ring
    have hmul := mul_le_mul_of_nonneg_left (oneStep_planted_le prog hB hval hlt)
      (pow_nonneg (pow_nonneg hB.hq0 P.k) m)
    have hδ0 := hB.hδ_pos
    have hq0 := hB.hq0
    have hshrink_le : (P.q ^ P.k) ^ m *
        ((δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ))) ≤
        (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ)) := by
      have hnn : 0 ≤ (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ)) := by positivity
      nlinarith
    have hpow_eq : (P.q ^ P.k) ^ m * P.q ^ P.k = (P.q ^ P.k) ^ (m + 1) := (pow_succ _ _).symm
    rw [mul_add, mul_add, ← mul_assoc, hpow_eq,
      show (P.q ^ P.k) ^ m * (5 / 12 * δ_layer * (P.q ^ P.k * (U.card.choose P.k : ℝ))) =
        5 / 12 * δ_layer * ((P.q ^ P.k) ^ (m + 1) * (U.card.choose P.k : ℝ)) by
          rw [← hpow_eq]
          ring] at hmul
    cast_linarith

end Cslib.Circuits.Boolean.RossmanClique
